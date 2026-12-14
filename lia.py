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
    python lia.py --self-test          # build a throwaway shell project and audit it

Requires Python 3.10+ and `lake` on PATH. Build the project first: `lake build`.
"""

import argparse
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
    args = ap.parse_args()

    if args.self_test:
        sys.exit(self_test())

    if not os.path.exists(args.targets):
        sys.exit("error: %s not found" % args.targets)
    rep = audit(args.targets, args.out, keep=args.keep)

    print("wrote %s.md / %s.json" % (args.out, args.out))
    for t in rep["targets"]:
        print("  %-44s %s" % (t["name"], t["verdict"]))
    sys.exit(2 if any(t["verdict"] == "fail" for t in rep["targets"]) else 0)


if __name__ == "__main__":
    main()
