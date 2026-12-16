"""Build certs/SEL2-389.json (schema 0.3) from the audit run."""
import hashlib
import json
import os

here = os.path.dirname(os.path.abspath(__file__))
body = json.load(open(os.path.join(here, "_audit_out.json"), encoding="utf-8"))

cert = {
    "schema": "bsd-sel2-2descent/0.3",
    "curve": body["curve"],
    "model": body["model"],
    "ainvs": body["ainvs"],
    "conductor": body["conductor"],
    "c4": body["c4"],
    "c6": body["c6"],
    "selmer": {
        "order": 4,
        "dim_over_F2": 2,
        "primary_argument": "route A: ellrank(E,2) = [r1,r2,s,L] with r1 = r2 = 2; rank <= dim Sel_2 <= r2 gives dim Sel_2 = 2",
        "corroborating": "route B: #ell2cover = 2 and Sel_2 = 2^2",
        "sha_input_needed": False,
        "implied_rank_bound": 2,
    },
    "route_A_rank_window": body["route_A_rank_window"],
    "route_B_covers": {"basis_size": body["gp"]["raw"].split("covers_len=")[1].split("\n")[0] if body["gp"].get("raw") else None,
                        "covers": body["covers"]},
    "route_C_invariants": body["route_C_invariants"],
    "route_D_locality": body["route_D_locality"],
    "calibration": body.get("calibration"),
    "gp": body["gp"],
    "audit_script": "certs/audit_sel2_389.py",
    "falsifier": "python certs/audit_sel2_389.py   (exit 0 且末行为 \"status\": \"PASS\"；任一条 assert 失败即本证书作废)",
    "lean": {
        "axiom_pinned": "BSD.Sha11_389.sel2_order_four_389 : SelPOrder Curve389a1 2 = 4",
        "lean_checkable_part": "BSD/Sel2Audit389.lean（四次型不变量与局部见证的整数算术）",
        "not_lean_internal": [
            "SelPOrder 是不透明公理函数，其取值只能在 Lean 外部钉住",
            "dim Sel_2 <= 2（2-下降上界）需要 Selmer 群的群结构与局部条件，Mathlib 无",
            "rank <= dim Sel_2 需要 Kummer 单射 + 正合列，Mathlib 无 profinite Galois 上同调",
        ],
    },
    "history": {
        "v0.1": "已撤回：把候选集写成 d | 2N 的 8 个 Q*/Q*^2 类（那是 E[2] ≠ 0 的 2-同源下降模型）。",
        "v0.2": "已撤回：twist 族的 families 表（8 个族、covers 计数）描述的是扭曲线的 Selmer 集，不是 389a1 本身的 Sel_2；且把 #Sel_2 写成 2^#basis 时未说明这依赖 Sha[2] = 1。",
        "v0.3": "本版：改为 rank-window 论证（r1 = r2 = 2），不需要 Sha 输入；并补上不变量审计（Jac(C) ≅ E）与局部见证；ell2cover 的语义用 37a1 / 5077a1 校准。",
    },
}

payload = {k: v for k, v in cert.items() if k != "sha256_of_body"}
blob = json.dumps(payload, sort_keys=True, indent=2, ensure_ascii=False)
cert["sha256_of_body"] = hashlib.sha256(blob.encode("utf-8")).hexdigest()
out = json.dumps(cert, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
open(os.path.join(here, "SEL2-389.json"), "w", encoding="utf-8", newline="\n").write(out)
print("wrote SEL2-389.json  sha256_of_body =", cert["sha256_of_body"])
