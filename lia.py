#!/usr/bin/env python3
"""lean-input-audit (lia) — inspect what a Lean theorem actually rests on.

It does NOT check whether your theorem is true. It reports what the theorem
leans on, and flags the ways an input can be worth nothing while the kernel
still says yes:

  reach    the target resolves, and the names in its statement resolve
  shell    a definition named in the statement(s) is a degenerate constant
           (:= 0, := True, trivial ...) — a placeholder posing as a structure
  holes    axioms stand in for proofs, listed by name
  unpinned holes that declare an object (a function, an operator, a value) and
           that no equation anywhere in the environment fixes — a theorem about
           such a name is a theorem about an arbitrary symbol
  native   how much is `native_decide` (computational trust, not assumption)
  logic    propext / Classical.choice / Quot.sound, reported apart from holes

Usage:
    python lia.py                      # reads ./targets.txt
    python lia.py -t path/to/targets.txt -o audit
    python lia.py --emit-axioms .      # whole-tree inventory -> AXIOMS.md (no build)
    python lia.py --self-test          # build a throwaway shell project and audit it

Requires Python 3.10+ and `lake` on PATH. Build the project first: `lake build`.
`--emit-axioms` is the exception: it only reads `.lean` sources, so it works on a
tree that has never been built.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TEMPLATE = os.path.join(HERE, "probe.lean.tmpl")

LOGIC = {"propext", "Classical.choice", "Quot.sound"}

DEGENERATE = {"0", "1", "0.0", "1.0", "true", "false", "True", "False",
              "trivial", "default", "()"}
DEGENERATE_HEADS = ("Zero.zero", "One.one", "True.intro", "False.elim",
                    "PUnit.unit", "default", "Inhabited.default")

# `OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)` — only the numerals 0 and 1 are
# degenerate; `:= 759291598` is a legitimate anchor value, not a placeholder.
OFNAT = re.compile(r"OfNat\.ofNat(?:\.\{\d+\})?\s+\S+\s+(\d+)")

# `native_decide` shows up under several spellings depending on how the
# definition was written: `Lean.ofReduceBool`, and — in projects that name their
# native checks by hand — `…_native.native_decide.ax_1_7`. All of them are
# evaluation, not proof.
NATIVE_MARKERS = ("ofReduceBool", "ofReduceNat", "nativeDecide", "native_decide")

DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.33.1"

# Source-level fixture for --emit-axioms. Every line is chosen because a naive
# `grep` gets it wrong: `sorry` and `axiom` inside comments must vanish, `:= 42`
# must not be called a degenerate definition, and a bodiless `opaque` must be
# counted as a declared axiom.
AXIOM_SAMPLE = """\
/-! a docstring that says sorry and axiom fake_ax : Nat and := 0 -/
-- line comment: sorry, axiom, native_decide
axiom Real_Ax : True

/-- pinned value -/
def real_def : Nat := 42

/-- this one is a placeholder -/
def shell_def : Nat := 0

theorem t_native : True := by native_decide

theorem t_sorry : True := by
  sorry
"""

# The accident this tool exists to catch. Kept here so `--self-test` never
# depends on the files in examples/.
SHELL_SRC = """\
def OmegaReg : Nat := 0
def Reg389 : Nat := 759291598

axiom omega_reg_min_bound : 759291598 ≤ OmegaReg * Reg389

theorem main_result : False := by
  have h : 759291598 ≤ 0 := by simpa [OmegaReg, Reg389] using omega_reg_min_bound
  omega

theorem healthy : 2 + 2 = 4 := rfl

theorem native_case : 123456789 * 987654321 = 121932631112635269 := by native_decide

-- An object declaration that nothing pins down: no axiom states an equation
-- about `Bare`, so every theorem about it is a theorem about an arbitrary
-- function. This is the shape of a stand-in L-function.
axiom Bare : Nat → Nat
axiom Bare_ne_zero : Bare 1 ≠ 0

theorem bare_case : Bare 1 ≠ 0 := Bare_ne_zero

-- The control: same shape, but an equation fixes it.
axiom Pinned : Nat → Nat
axiom Pinned_eq (n : Nat) : Pinned n = n

theorem pinned_case : Pinned 1 = 1 := Pinned_eq 1
"""

# Objects nothing pins down: an axiom that declares a function, an operator or a
# value, with no equation anywhere in the environment fixing it. Reported but not
# graded — a target whose closure contains one is already `open`, and this says
# why that hole is worse than a citation.
UNPINNED_KINDS = ("fn", "obj")


def parse_targets(path):
    imports, targets = [], []
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if line.startswith("import "):
                imp = line[len("import "):].strip()
                if imp and imp not in imports:
                    imports.append(imp)
            elif line not in targets:
                targets.append(line)
    return imports, targets


def build_probe(imports, targets):
    with open(TEMPLATE, encoding="utf-8") as fh:
        body = fh.read()
    body = body.replace("{{TARGETS}}", ", ".join("`" + t for t in targets))
    return "".join("import %s\n" % m for m in imports) + "\n" + body


def run_probe(probe_path, cwd="."):
    try:
        proc = subprocess.run(["lake", "env", "lean", os.path.basename(probe_path)],
                              cwd=cwd, capture_output=True, text=True, timeout=1800)
    except FileNotFoundError:
        sys.exit("error: `lake` not found on PATH — install elan: "
                 "https://github.com/leanprover/elan")
    except subprocess.TimeoutExpired:
        sys.exit("error: probe timed out after 30 min")
    return proc.returncode, proc.stdout, proc.stderr


def split_rec(parts):
    """`LIA|tag|target|name|kind|len|body` -> (name, kind, len, body)."""
    name = parts[3] if len(parts) > 3 else ""
    kind = parts[4] if len(parts) > 4 else ""
    length = int(parts[5]) if len(parts) > 5 and parts[5].isdigit() else 0
    body = "|".join(parts[6:]) if len(parts) > 6 else ""
    return (name, kind, length, body)


def parse_probe(stdout):
    out, unpinned, cur = {}, {}, None
    for line in stdout.splitlines():
        if not line.startswith("LIA|"):
            continue
        parts = line.split("|")
        tag = parts[1] if len(parts) > 1 else ""
        if tag == "UNPINNED":
            unpinned[parts[2]] = parts[3] if len(parts) > 3 else "obj"
        elif tag == "T":
            cur = parts[2]
            out.setdefault(cur, {"missing": False, "axioms": [], "consts": []})
        elif tag == "MISSING":
            cur = parts[2]
            rec = out.setdefault(cur, {"missing": False, "axioms": [], "consts": []})
            rec["missing"] = True
        elif tag in ("AX", "S") and cur:
            out[cur]["axioms" if tag == "AX" else "consts"].append(split_rec(parts))
    return out, unpinned


def norm(body):
    return re.sub(r"\s+", "", body)


def is_degenerate(length, body):
    if length == 0:
        return False
    m = OFNAT.match(body.strip())          # needs the raw spacing of `… Nat 0 (…)`
    if m:
        return m.group(1) in ("0", "1")
    b = norm(body)
    if not b:
        return False
    if b in DEGENERATE or b.lower() in DEGENERATE:
        return True
    return any(b.startswith(h) for h in DEGENERATE_HEADS)


def grade(rec, unpinned_map=None):
    if rec["missing"]:
        return "fail", ["target does not resolve in this environment "
                        "(wrong name, or the module was not built)"]

    uniq = {c[0]: c for c in rec["consts"]}
    axs = {a[0]: a for a in rec["axioms"]}

    logic = [a for a in axs if a in LOGIC]
    native = [a for a, v in axs.items() if any(m in a for m in NATIVE_MARKERS)]
    holes = [a for a in axs if a not in LOGIC and a not in native]
    shells = [c for c in uniq.values()
              if c[1] in ("def", "opaque") and is_degenerate(c[2], c[3])]
    unpinned_map = unpinned_map or {}
    # Two ways an unpinned object reaches a target: through the proof closure, or
    # because the statement itself names it. Both are reported — a statement that
    # names an arbitrary function is the case this category exists for.
    unpinned = [[a, unpinned_map[a]] for a in holes if a in unpinned_map]
    for c in uniq.values():
        if c[1] == "axiom" and c[0] in unpinned_map and [c[0], unpinned_map[c[0]]] not in unpinned:
            unpinned.append([c[0], unpinned_map[c[0]]])
    rec["unpinned"] = unpinned

    notes = []
    if shells:
        notes.append("%d degenerate definition(s) named in the statement(s)" % len(shells))
    if holes:
        notes.append("%d axiom hole(s)" % len(holes))
    if unpinned:
        notes.append("%d hole(s) declare an object that no equation in this "
                     "environment pins down" % len(unpinned))
    if native:
        notes.append("%d native_decide item(s)" % len(native))
    if not notes:
        notes.append("no axiom holes, no degenerate definitions in the statement")

    verdict = "suspicious" if shells else ("open" if holes else "trusted")
    rec.update(logic=sorted(logic), holes=sorted(holes), native=sorted(native),
               shells=sorted(shells), stmt_consts=len(uniq))
    return verdict, notes


def write_report(rep, base):
    with open(base + ".json", "w", encoding="utf-8") as fh:
        json.dump(rep, fh, ensure_ascii=False, indent=2)

    L = ["# lean-input-audit report", "",
         "Generated %s · %d target(s) · `lia.py` v%s" %
         (rep["generated"], len(rep["targets"]), rep["tool_version"]), "",
         "> This report says what a theorem **rests on**. It does not say whether the",
         "> theorem is true. `trusted` means only: no axiom holes, no degenerate",
         "> definition named in the statement.", "",
         "| target | verdict | holes | unpinned | logic | native | degenerate defs |",
         "|---|---|---|---|---|---|---|"]
    order = {"fail": 0, "suspicious": 1, "open": 2, "trusted": 3}
    for t in sorted(rep["targets"], key=lambda x: (order.get(x["verdict"], 9), x["name"])):
        L.append("| `%s` | **%s** | %d | %d | %d | %d | %d |" %
                 (t["name"], t["verdict"], len(t.get("holes", [])),
                  len(t.get("unpinned", [])), len(t.get("logic", [])),
                  len(t.get("native", [])), len(t.get("shells", []))))
    L.append("")

    for t in rep["targets"]:
        L += ["## `%s` — %s" % (t["name"], t["verdict"]), ""]
        L += ["- " + n for n in t["notes"]]
        if t.get("shells"):
            L += ["", "**Degenerate definitions** — a constant where a structure was expected.", ""]
            for (n, k, _l, b) in t["shells"]:
                L.append("- `%s` (%s) contains `%s`" % (n, k, b[:140] or "<empty>"))
        if t.get("unpinned"):
            L += ["", "**Unpinned objects** — declared by an axiom, with no equation anywhere "
                  "fixing what they are. A theorem about such a name is a theorem about an "
                  "arbitrary symbol.", ""]
            for (n, k) in t["unpinned"]:
                L.append("- `%s` (%s)" % (n, "function / operator" if k == "fn" else "value"))
        if t.get("holes"):
            L += ["", "**Axiom holes** — each is a theorem not proved in this project.", ""]
            L += ["- `%s`" % n for n in t["holes"]]
        if t.get("native"):
            L += ["", "**Computational trust** — accepted by evaluation, not by proof.", ""]
            L.append("- %d `native_decide` item(s)" % len(t["native"]))
        if t.get("logic"):
            L += ["", "**Logic axioms** (expected, not counted as holes): "
                  + ", ".join("`%s`" % n for n in t["logic"])]
        L.append("")

    with open(base + ".md", "w", encoding="utf-8") as fh:
        fh.write("\n".join(L) + "\n")


def audit(targets_path, out_base, keep=False, cwd="."):
    """Run the whole pipeline in `cwd` and return the report dict."""
    imports, targets = parse_targets(targets_path)
    probe_name = "_lia_probe.lean"
    probe_path = os.path.join(cwd, probe_name)
    with open(probe_path, "w", encoding="utf-8") as fh:
        fh.write(build_probe(imports, targets))

    code, out, err = run_probe(probe_path, cwd)
    if "LIA|END" not in out:
        sys.stderr.write((err or out)[-4000:])
        sys.exit("error: probe failed (exit %d) — is the project built? (`lake build`)" % code)

    parsed, unpinned = parse_probe(out)
    rep = {"schema": "lia-report/0.2", "tool_version": "0.2",
           "generated": time.strftime("%Y-%m-%dT%H:%M:%S"), "targets": []}
    for t in targets:
        rec = parsed.get(t, {"missing": True, "axioms": [], "consts": []})
        verdict, notes = grade(rec, unpinned)
        rep["targets"].append({
            "name": t, "verdict": verdict, "notes": notes,
            "shells": rec.get("shells", []), "holes": rec.get("holes", []),
            "unpinned": rec.get("unpinned", []),
            "native": rec.get("native", []), "logic": rec.get("logic", []),
            "stmt_consts": rec.get("stmt_consts", 0),
        })

    write_report(rep, os.path.join(cwd, out_base))
    if not keep and os.path.exists(probe_path):
        os.remove(probe_path)
    return rep


# --------------------------------------------------------------------------
# Axioms mode: inventory the whole source tree, not one target closure.
#
# Why source-level and not elaboration: the point of AXIOMS.md is that a
# stranger can regenerate it from the sources alone — no Mathlib build, no
# oleans, no toolchain guess. That buys reproducibility at the cost of
# per-declaration precision: `sorry` inside a term is caught, `sorry` hidden
# behind a macro is not. The closure numbers (`#print axioms` on a theorem) are
# a different, stronger measurement and stay in `-t targets.txt`.
#
# The two numbers will not agree, and pretending they should is how a ledger
# starts lying. AXIOMS.md says which one it is.
# --------------------------------------------------------------------------

SCAN_SKIP_DIRS = {".lake", ".git", "lake-packages", "mathlib4-master",
                  "__pycache__", "node_modules", ".idea", ".vscode"}

# `axiom` declares; `constant` is its deprecated spelling; `opaque` declares
# only when it carries no `:=`.
AXIOM_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(axiom|constant|opaque)\s+([^\s:({]+)")

# Only the numerals and the one-element constructors. `:= 759291598` is a real
# constant, not a placeholder — same line lia.py draws for shells.
SHELL_DEF = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|nonrec)\s+)*def\s+([^\s:({]+)[^=]*:=\s*"
    r"(0|1|0\.0|1\.0|true|false|True|False|trivial|default|\(\)|"
    r"PUnit\.unit|Inhabited\.default|Zero\.zero|One\.one)\s*$")

SORRY_RE = re.compile(r"\b(sorry|admit)\b")
NATIVE_SCAN = ("native_decide", "ofReduceBool", "ofReduceNat", "nativeDecide")

BUCKETS = [
    ("declared", "手写假设", "`axiom` / `constant`（无 `:=` 的 `opaque`）——把命题当输入收下"),
    ("native", "编译期计算", "`native_decide` 一族——信任编译器，不是信任证明"),
    ("sorry", "退化证明", "`sorry` / `admit`——命题没被证，只被跳过"),
    ("shell", "退化定义", "`:= 0 / True / trivial …` 常量冒充结构（启发式，需 elaboration 确认）"),
]


def strip_lean_comments(text):
    """Blank out comments and string literals, keeping every offset and newline.

    A raw `grep sorry` hits docstrings — and this project's docstrings are
    Chinese prose that talks about `sorry`. Without this pass the ledger would
    count its own commentary.
    """
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    out[i] = out[i + 1] = " "
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    out[i] = out[i + 1] = " "
                    i += 2
                else:
                    if text[i] != "\n":
                        out[i] = " "
                    i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
        elif text[i] == '"':
            out[i] = " "
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    out[i] = " "
                    if text[i + 1] != "\n":
                        out[i + 1] = " "
                    i += 2
                elif text[i] == '"':
                    out[i] = " "
                    i += 1
                    break
                else:
                    if text[i] != "\n":
                        out[i] = " "
                    i += 1
        else:
            i += 1
    return "".join(out)


VARIANT_STEM = re.compile(r"_(before|bak|backup|copy|old|tmp)[^/]*$|_v\d+$")


def is_snapshot_path(rel):
    """True for dated whole-tree copies and for in-place variant files.

    Two different inflations, one rule:
    * dated copies — `archive/`, `_old_scratch_*/`, `BSD/20261007_…/`, `QRH/2026-12-15/`;
    * variant files — `stage_4_before_h821.lean`, `stage_4_v10.lean`, `foo_bak.lean`.

    Without this the same `sorry` is counted 12 times under 12 filenames and the
    headline number measures how often we edited, not what is owed. Every
    excluded file is listed with its counts in Appendix B — nothing is hidden,
    it is only kept out of the headline.
    """
    parts = rel.split("/")
    for part in parts[:-1]:
        if (part.startswith("archive") or part.startswith("_old_scratch")
                or re.fullmatch(r"\d{8}_.*", part)
                or re.fullmatch(r"\d{4}-\d{2}-\d{2}", part)):
            return True
    stem = parts[-1][:-5] if parts[-1].endswith(".lean") else parts[-1]
    return bool(VARIANT_STEM.search(stem))


def _docstring(raw_lines, idx, span=220):
    """The `/-- … -/` block immediately above line `idx`, flattened.

    Kept because a generated ledger that drops the author's own note invites the
    wrong reading: `def prodC389 : ℝ := 1` looks like a fake until you read
    "389 半稳定：c₃₈₉ = 1，其余无". The tool records the claim; it does not judge it.
    """
    j = idx - 2
    while j >= 0 and not raw_lines[j].strip():
        j -= 1
    if j < 0 or not raw_lines[j].strip().endswith("-/"):
        return ""
    end = j
    while j >= 0 and "/-" not in raw_lines[j]:
        j -= 1
    if j < 0 or idx - j > 18:
        return ""
    block = " ".join(raw_lines[j:end + 1])
    block = block.replace("/--", " ").replace("/-", " ").replace("-/", " ")
    block = re.sub(r"^\s*\*?", " ", block)
    return " ".join(block.split())[:span]


def _preview(clean_lines, idx, start, span=200):
    """Signature text for the declaration on line `idx` (1-based).

    Pulls in up to two continuation lines while the statement is visibly
    unfinished (opens a bracket, ends on `:` / `→` / `|`). Without this the
    table shows `axiom Curve389a1` and hides the only interesting part.
    """
    parts = [clean_lines[idx - 1][start:].strip()]
    j = idx
    while j < len(clean_lines) and j - idx < 3:
        cur = " ".join(parts)
        depth = (cur.count("(") + cur.count("[") + cur.count("{")
                 - cur.count(")") - cur.count("]") - cur.count("}"))
        if cur.rstrip()[-1:] in (":", "→", "|", ",", "(", "[", "{") or depth > 0:
            parts.append(clean_lines[j].strip())
            j += 1
        else:
            break
    return " ".join(p for p in parts if p)[:span]


def scan_lean_tree(root):
    """Inventory every trust-bearing construct under `root`.

    Returns (entries, files) where `files` is [(relpath, sha256, line_count)]
    for every .lean file actually scanned.
    """
    entries, files = [], []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SCAN_SKIP_DIRS)
        for fn in sorted(filenames):
            if not fn.endswith(".lean") or fn.startswith("_lia_probe"):
                continue
            path = os.path.join(dirpath, fn)
            rel = os.path.relpath(path, root).replace("\\", "/")
            try:
                with open(path, "r", encoding="utf-8", errors="replace") as fh:
                    raw = fh.read()
            except OSError:
                continue
            files.append((rel, hashlib.sha256(raw.encode("utf-8")).hexdigest(),
                          raw.count("\n") + 1))
            clean = strip_lean_comments(raw)
            lines = clean.split("\n")
            raw_lines = raw.split("\n")

            for idx, line in enumerate(lines, start=1):
                m = AXIOM_DECL.match(line)
                if m:
                    kind, name = m.group(1), m.group(2)
                    if kind == "opaque":
                        # Opaque carries a body when the statement block has `:=`.
                        block, j = [], idx
                        while j < len(lines) and (j == idx or lines[j][:1] in ("", " ")):
                            block.append(lines[j])
                            j += 1
                            if j - idx > 60:
                                break
                        if any(":=" in b for b in block):
                            continue
                    entries.append({"bucket": "declared", "kind": kind, "name": name,
                                    "file": rel, "line": idx, "snap": is_snapshot_path(rel),
                                    "text": _preview(lines, idx, m.start(2), span=200),
                                    "doc": _docstring(raw_lines, idx)})
                sh = SHELL_DEF.match(line)
                if sh:
                    entries.append({"bucket": "shell", "kind": "def", "name": sh.group(1),
                                    "file": rel, "line": idx, "snap": is_snapshot_path(rel),
                                    "text": _preview(lines, idx, sh.start(1), span=120),
                                    "doc": _docstring(raw_lines, idx)})

            for marker in NATIVE_SCAN:
                for m in re.finditer(re.escape(marker), clean):
                    entries.append({"bucket": "native", "kind": marker, "name": marker,
                                    "file": rel, "line": clean.count("\n", 0, m.start()) + 1, "snap": is_snapshot_path(rel),
                                    "text": lines[clean.count("\n", 0, m.start())].strip()[:120]})
            for m in SORRY_RE.finditer(clean):
                ln = clean.count("\n", 0, m.start()) + 1
                entries.append({"bucket": "sorry", "kind": m.group(1), "name": m.group(1),
                                "file": rel, "line": ln, "snap": is_snapshot_path(rel),
                                "text": lines[ln - 1].strip()[:120]})
    return entries, files


def emit_axioms(root=".", out_base="AXIOMS", history=True, quiet=False):
    """Write AXIOMS.md: the whole tree's trust inventory, with a source hash."""
    entries, files = scan_lean_tree(root)

    def topkey(rel):
        return rel.split("/")[0] if "/" in rel else "(root)"

    dirs = sorted({topkey(f[0]) for f in files} | {topkey(e["file"]) for e in entries})

    def tally(rows):
        return {b: sum(1 for e in rows if e["bucket"] == b) for b, _l, _d in BUCKETS}

    total = tally(entries)
    live_all = [e for e in entries if not e["snap"]]
    snap_all = [e for e in entries if e["snap"]]
    tl = tally(live_all)
    manifest = hashlib.sha256("".join("%s %s\n" % (r, h) for r, h, _c in
                                     sorted(files)).encode("utf-8")).hexdigest()

    rev = "n/a (not a git work tree)"
    try:
        rev = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=root,
                             capture_output=True, text=True, timeout=30).stdout.strip() \
              or rev
    except Exception:
        pass

    L = []
    L.append("# AXIOMS — 全库信任账（源码级）")
    L.append("")
    L.append("**欠账 %d 条**：手写假设 %d / 编译期计算 %d / 退化证明 %d / 退化定义 %d"
             "（不含 %d 个快照与变体文件里的 %d 条）。"
             % (sum(tl.values()), tl["declared"], tl["native"], tl["sorry"], tl["shell"],
                sum(1 for f in files if is_snapshot_path(f[0])), len(snap_all)))
    L.append("")
    L.append("生成命令：`python lia.py --emit-axioms .`　生成时 HEAD：`%s`" % rev)
    L.append("（HEAD 只是地点标记：本文件自身不在那个提交里，认源码以清单 sha256 为准）")
    L.append("扫描：%d 个 `.lean` 文件，清单 sha256 `%s`" % (len(files), manifest))
    L.append("生成时间：%s" % time.strftime("%Y-%m-%dT%H:%M:%S"))
    L.append("")
    L.append("## 这张表是什么，不是什么")
    L.append("")
    L.append("它是**源码级文本扫描**：去掉注释与字符串字面量之后，逐行数四类结构。"
             "不跑 `lake`、不需要 Mathlib 的 oleans、不需要知道你的 toolchain——"
             "拿到源码的人都能复算出同样的数字。")
    L.append("")
    L.append("它**不是**命题的真假检查，也**不是** `#print axioms` 的闭包计数。"
             "闭包要看某条定理实际依赖了哪些公理，那是另一个更强的测量：`python lia.py -t targets.txt`。"
             "两套数字不必相等，相等才该怀疑。")
    L.append("")
    L.append("四档的定义：")
    L.append("")
    for _b, label, desc in BUCKETS:
        L.append("- **%s**：%s" % (label, desc))
    L.append("")
    L.append("另有 `propext` / `Classical.choice` / `Quot.sound` 三条标准逻辑公理，"
             "凡用了经典逻辑的命题都带它们，不计入下表，也不值得逐条列。")
    L.append("")
    L.append("## 汇总")
    L.append("")
    L.append("最后一列是快照与变体：`archive/`、`_old_scratch_*/`、`20261007_*/`、`2026-12-15/` "
             "这类整树副本，加上 `_before_*`、`_v10` 这类同名变体文件。本仓库两者都留了很多，"
             "所以同一行公理会在多个文件名下各数一次；**读欠账只看前五列**，"
             "最后一列只说明为什么总数比欠账大。每个被排除的文件连同它的条数都列在附录 B 里——"
             "没有藏东西，只是不放进头条数字。")
    L.append("")
    L.append("| 目录 | 文件 | " + " | ".join(lbl for _b, lbl, _d in BUCKETS) +
             " | 快照（文件/条） |")
    L.append("|---|---|" + "---|" * len(BUCKETS) + "---|")
    for d in dirs:
        live = [e for e in entries if topkey(e["file"]) == d and not e["snap"]]
        snap = [e for e in entries if topkey(e["file"]) == d and e["snap"]]
        t = tally(live)
        nf = sum(1 for f in files if topkey(f[0]) == d and not is_snapshot_path(f[0]))
        nfs = sum(1 for f in files if topkey(f[0]) == d and is_snapshot_path(f[0]))
        L.append("| `%s/` | %d | " % (d, nf) +
                 " | ".join(str(t[b]) for b, _l, _d in BUCKETS) +
                 " | %s |" % ("%d / %d" % (nfs, len(snap)) if snap else "—"))
    live_all = [e for e in entries if not e["snap"]]
    snap_all = [e for e in entries if e["snap"]]
    tl = tally(live_all)
    live_all = [e for e in entries if not e["snap"]]
    snap_all = [e for e in entries if e["snap"]]
    tl = tally(live_all)
    L.append("| **合计** | **%d** | " % (len(files) - sum(
        1 for f in files if is_snapshot_path(f[0]))) +
        " | ".join("**%d**" % tl[b] for b, _l, _d in BUCKETS) +
        " | **%d / %d** |" % (sum(1 for f in files if is_snapshot_path(f[0])),
                              len(snap_all)))
    L.append("")
    L.append("**欠账 = %d 条**（%d 个现行文件）。含历史快照共 %d 条 / %d 个文件。"
             % (sum(tl.values()), len(files) - sum(1 for f in files if is_snapshot_path(f[0])),
                len(entries), len(files)))
    L.append("")

    for b, label, desc in BUCKETS:
        rows = [e for e in entries if e["bucket"] == b and not e["snap"]]
        snapn = sum(1 for e in entries if e["bucket"] == b and e["snap"])
        L.append("## %s（%d）" % (label, len(rows)))
        L.append("")
        L.append("> %s" % desc)
        if snapn:
            L.append(">")
            L.append("> 另有 %d 条位于历史快照中，不计入本表，见附录 B。" % snapn)
        L.append("")
        if not rows:
            L.append("现行树中无。")
            L.append("")
            continue
        has_doc = any(e.get("doc") for e in rows)
        L.append("| 位置 | 名称 | 内容 |" + (" 作者注释 |" if has_doc else ""))
        L.append("|---|---|---|" + ("---|" if has_doc else ""))
        for e in sorted(rows, key=lambda x: (x["file"], x["line"])):
            txt = e["text"].replace("|", "\\|")
            line = "| `%s:%d` | `%s` | %s |" % (e["file"], e["line"], e["name"], txt)
            if has_doc:
                line += " %s |" % (e.get("doc", "").replace("|", "\\|") or "—")
            L.append(line)
        L.append("")

    snap_entries = [e for e in entries if e["snap"]]
    if snap_entries:
        L.append("## 附录 B — 历史快照（不计入欠账）")
        L.append("")
        L.append("按文件计数。这些是过去的整树副本与同名变体，逐行列出只会让同一行源文本出现三次；"
                 "给出文件名和条数，足够回答「这个旧副本里有什么」，也足够把它们加回头条。")
        L.append("")
        L.append("| 文件 | " + " | ".join(lbl for _b, lbl, _d in BUCKETS) + " | 合计 |")
        L.append("|---|" + "---|" * len(BUCKETS) + "---|")
        byfile = {}
        for e in snap_entries:
            byfile.setdefault(e["file"], []).append(e)
        for f in sorted(byfile):
            rows = byfile[f]
            L.append("| `%s` | " % f +
                     " | ".join(str(sum(1 for e in rows if e["bucket"] == b))
                                for b, _l, _d in BUCKETS) +
                     " | %d |" % len(rows))
        L.append("")

    L.append("## 附录 A — 参与扫描的文件（sha256）")
    L.append("")
    L.append("表里的每个位置都可以按这列哈希核回源码；`清单 sha256` 是这些行拼接后的哈希，"
             "一个数字钉住整份快照。")
    L.append("")
    L.append("| 文件 | 行数 | sha256 |")
    L.append("|---|---|---|")
    for rel, h, count in sorted(files):
        L.append("| `%s` | %d | `%s` |" % (rel, count, h[:16]))
    L.append("")
    L.append("（sha256 列只显示前 16 位；全值由 `清单 sha256` 覆盖，不需要逐行核对。）")
    L.append("")

    path = out_base + ".md"
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(L) + "\n")

    if history:
        hist = out_base + ".history.jsonl"
        with open(hist, "a", encoding="utf-8") as fh:
            fh.write(json.dumps({"ts": time.strftime("%Y-%m-%dT%H:%M:%S"),
                                 "rev": rev, "files": len(files),
                                 "manifest": manifest,
                                 "counts": tl,               # live tree only
                                 "total": sum(tl.values()),
                                 "counts_with_snapshots": total,
                                 "total_with_snapshots": sum(total.values())},
                                ensure_ascii=False) + "\n")
    if not quiet:
        print("wrote %s (%d file(s), %d live entries, manifest %s)"
              % (path, len(files), sum(tl.values()), manifest[:16]))
        for b, label, _d in BUCKETS:
            print("  %-10s %5d" % (label, tl[b]))
        print("  %-10s %5d" % ("(欠账合计)", sum(tl.values())))
    return {"path": path, "files": len(files), "manifest": manifest, "counts": tl,
            "entries": sum(tl.values())}


def axioms_self_check():
    """Source-only check: a fixture whose every line a naive grep misreads."""
    tmp = tempfile.mkdtemp(prefix="lia-axioms-")
    ok = True
    try:
        os.makedirs(os.path.join(tmp, "Sub"))
        with open(os.path.join(tmp, "Sub", "A.lean"), "w", encoding="utf-8") as fh:
            fh.write(AXIOM_SAMPLE)
        with open(os.path.join(tmp, "B.lean"), "w", encoding="utf-8") as fh:
            fh.write("opaque Bodiless : Nat\n")
        entries, files = scan_lean_tree(tmp)
        got = {b: sum(1 for e in entries if e["bucket"] == b) for b, _l, _d in BUCKETS}
        names = {e["name"] for e in entries if e["bucket"] == "declared"}
        checks = [
            ("files scanned      2 .lean files", len(files) == 2),
            ("comment stripping  no fake_ax / no sorry from comments",
             "fake_ax" not in names and got["sorry"] == 1),
            ("declared           2 axioms (Real_Ax, Bodiless)",
             got["declared"] == 2 and {"Real_Ax", "Bodiless"} <= names),
            ("native             1 native_decide", got["native"] == 1),
            ("shell              shell_def only, real_def spared",
             got["shell"] == 1 and any(e["name"] == "shell_def" for e in entries)),
            ("docstring kept     the /-- … -/ above shell_def survives",
             any(e["name"] == "shell_def" and "placeholder" in e.get("doc", "")
                 for e in entries)),
            ("subdir path        Sub/A.lean, not A.lean",
             any(e["file"] == "Sub/A.lean" for e in entries)),
        ]
        print("\n--emit-axioms self-check (source only, no build)")
        for label, good in checks:
            print("  [%s] %s" % ("PASS" if good else "FAIL", label))
            ok = ok and good
        return 0 if ok else 1
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def detect_toolchain():
    env = os.environ.get("LIA_TOOLCHAIN")
    if env:
        return env
    try:
        out = subprocess.run(["lean", "--version"], capture_output=True,
                             text=True, timeout=120).stdout
        m = re.search(r"version (\d+\.\d+\.\d+(?:-[\w.]+)?)", out)
        if m:
            return "leanprover/lean4:v" + m.group(1)
    except Exception:
        pass
    return DEFAULT_TOOLCHAIN


def self_test():
    """Build a throwaway project containing a known shell, audit it, judge it.

    Proves the toolchain works end to end on *this* machine, without needing a
    Lean project of your own. Exit 0 = the tool can see; exit 1 = it cannot.
    """
    print("lean-input-audit self-test")
    toolchain = detect_toolchain()
    print("  toolchain: %s" % toolchain)

    tmp = tempfile.mkdtemp(prefix="lia-selftest-")
    try:
        with open(os.path.join(tmp, "lean-toolchain"), "w", encoding="utf-8") as fh:
            fh.write(toolchain)
        with open(os.path.join(tmp, "lakefile.toml"), "w", encoding="utf-8") as fh:
            fh.write('name = "selftest"\ndefaultTargets = ["Shell"]\n\n'
                     '[[lean_lib]]\nname = "Shell"\n')
        with open(os.path.join(tmp, "Shell.lean"), "w", encoding="utf-8") as fh:
            fh.write(SHELL_SRC)
        with open(os.path.join(tmp, "targets.txt"), "w", encoding="utf-8") as fh:
            fh.write("import Shell\n\nmain_result\nhealthy\ndefinitely_not_a_name\n"
                     "native_case\nbare_case\npinned_case\n")

        t0 = time.time()
        proc = subprocess.run(["lake", "build"], cwd=tmp, capture_output=True,
                              text=True, timeout=1800)
        if proc.returncode != 0:
            sys.stderr.write((proc.stdout + proc.stderr)[-3000:])
            print("\nFAIL: `lake build` failed in a scratch project")
            return 1
        print("  built scratch shell project in %.1fs" % (time.time() - t0))

        try:
            rep = audit(os.path.join(tmp, "targets.txt"), "selftest-report", cwd=tmp)
        except SystemExit as exc:                     # probe itself failed to run
            print("\nFAIL: %s" % exc)
            return 1

        by = {t["name"]: t for t in rep["targets"]}
        checks = []

        shell_hit = any(s[0].endswith("OmegaReg") for s in by["main_result"]["shells"])
        checks.append(("shell detected  main_result -> suspicious",
                       by["main_result"]["verdict"] == "suspicious" and shell_hit))
        checks.append(("hole detached   main_result lists omega_reg_min_bound",
                       "omega_reg_min_bound" in by["main_result"]["holes"]))
        checks.append(("healthy clean   healthy -> trusted",
                       by["healthy"]["verdict"] == "trusted"))
        checks.append(("reach gate      bogus name -> fail",
                       by["definitely_not_a_name"]["verdict"] == "fail"))
        checks.append(("native counted  native_decide -> native, not a hole",
                       by["native_case"]["verdict"] == "trusted"
                       and len(by["native_case"]["native"]) > 0
                       and not by["native_case"]["holes"]))
        checks.append(("unpinned seen   bare_case lists Bare (no equation fixes it)",
                       any(n.endswith("Bare") for n, _k in by["bare_case"]["unpinned"])))
        checks.append(("pinned control  pinned_case does not list Pinned",
                       by["pinned_case"]["verdict"] == "open"
                       and not any(n.endswith("Pinned") for n, _k in by["pinned_case"]["unpinned"])))

        print()
        for label, ok in checks:
            print("  [%s] %s" % ("PASS" if ok else "FAIL", label))
        bad = [c for c in checks if not c[1]]
        if bad:
            print("\nFAIL: %d check(s) did not hold — the tool is not seeing what it claims."
                  % len(bad))
            return 1
        print("\nPASS: %d/%d checks — the tool builds a probe, audits it, and reports "
              "the shell it should." % (len(checks), len(checks)))
        return 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser(
        description="Audit what Lean theorems rest on. Does not check truth.")
    ap.add_argument("-t", "--targets", default="targets.txt")
    ap.add_argument("-o", "--out", default="audit-report")
    ap.add_argument("--keep", action="store_true", help="keep the generated probe file")
    ap.add_argument("--self-test", action="store_true",
                    help="build a scratch shell project and audit it (no project needed)")
    ap.add_argument("--emit-axioms", nargs="?", const=".", default=None,
                    metavar="ROOT",
                    help="inventory the whole source tree into AXIOMS.md "
                         "(source-level, needs no build; default root: .)")
    ap.add_argument("--axioms-out", default="AXIOMS",
                    help="output stem for --emit-axioms (default: AXIOMS)")
    ap.add_argument("--no-history", action="store_true",
                    help="do not append to AXIOMS.history.jsonl")
    args = ap.parse_args()

    if args.self_test:
        rc = axioms_self_check()
        sys.exit(self_test() or rc)

    if args.emit_axioms is not None:
        root = args.emit_axioms
        if not os.path.isdir(root):
            sys.exit("error: --emit-axioms root '%s' is not a directory" % root)
        emit_axioms(root, out_base=args.axioms_out, history=not args.no_history)
        sys.exit(0)

    if not os.path.exists(args.targets):
        sys.exit("error: %s not found" % args.targets)
    rep = audit(args.targets, args.out, keep=args.keep)

    print("wrote %s.md / %s.json" % (args.out, args.out))
    for t in rep["targets"]:
        print("  %-44s %s" % (t["name"], t["verdict"]))
    sys.exit(2 if any(t["verdict"] == "fail" for t in rep["targets"]) else 0)


if __name__ == "__main__":
    main()
