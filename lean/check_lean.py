#!/usr/bin/env python3
"""6-stage end-to-end verification script for the CFJM Lean 4 formalization.

Stages:
  1. Source audit (0 sorry/admit/native_decide/sorryAx/unsafe/axiom/implemented_by/extern).
  2. `lake --wfail build CFJM CFJM.FinalTheorem` (exit 0, zero warnings).
  3. `#print axioms` audit across all 14 main theorems + all `CFJM.*` declarations
     strictly within `[propext, Classical.choice, Quot.sound]`.
  4. `leanexport` of all exported main theorems + `rfl` Spec-Gate locks (size, decl count, SHA-256).
  5. `leanchecker --from-export` + `leanchecker-paranoid --from-export` +
     `leanchecker --fresh CFJM.FinalTheorem`.
  6. Rust `nanoda_bin` external kernel verification (`unpermitted_axiom_hard_error = true`).
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent
CFJM_DIR = ROOT / "CFJM"

MAIN_DECLS = [
    "CFJM.theorem1_meta",
    "CFJM.theorem2_list_acyclic",
    "CFJM.theorem2_ordinary_acyclic_edge",
    "CFJM.corollary1_cutoff_girth",
    "CFJM.corollary1_girth_empty_host",
    "CFJM.corollary9_compatible_root",
    "CFJM.corollary9_simultaneous",
    "CFJM.proposition7_pruning",
    "CFJM.proposition8_cayley",
    "CFJM.theorem3_total_acyclic",
    "CFJM.theorem4a_berge_lower",
    "CFJM.theorem4b_berge_upper",
    "CFJM.theorem5a_designs",
    "CFJM.corollary8_log_conf",
    "CFJM.theorem5b_partial_list",
    "CFJM.theorem5b_partial_latin",
    "CFJM.section10_prop6_cover",
    "CFJM.section10_prop7_star",
    "CFJM.section10_prop8_tree",
    "CFJM.all_main_theorems",
    "CFJM.spec_gate_rfl_theorem2_ordinary",
    "CFJM.spec_gate_rfl_theorem2_list",
    "CFJM.spec_gate_rfl_theorem3_total",
    "CFJM.spec_gate_rfl_all",
]


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            elif src[i] == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                out.append(src[i])
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def run_cmd(cmd: list[str], *, stdin_text: str | None = None, capture: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return subprocess.run(
        cmd,
        cwd=str(ROOT),
        env=env,
        input=stdin_text,
        text=True,
        check=True,
        capture_output=capture,
    )


def stage1_source_audit() -> dict:
    print("=== Stage 1: Source audit ===")
    lean_files = sorted([ROOT / "CFJM.lean", *CFJM_DIR.rglob("*.lean")])
    forbid_pat = re.compile(
        r"\b(sorry|admit|native_decide|sorryAx|unsafe|axiom|implemented_by|extern)\b"
    )

    forbid_hits = []
    total_lines = 0
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        total_lines += len(lines)
        code = strip_lean_comments(text)
        for lineno, line in enumerate(code.splitlines(), 1):
            m = forbid_pat.search(line)
            if m:
                forbid_hits.append((str(path.relative_to(ROOT)), lineno, m.group(0), line.strip()))

    print(f"Scanned {len(lean_files)} Lean files ({total_lines:,} lines).")
    print(f"Forbidden token code hits: {len(forbid_hits)}")
    if forbid_hits:
        for h in forbid_hits[:20]:
            print("  FORBIDDEN:", h)
        sys.exit(1)
    return {"lean_files": len(lean_files), "total_lines": total_lines, "forbid_hits": 0}


def stage2_build() -> dict:
    print("=== Stage 2: lake --wfail build CFJM CFJM.FinalTheorem ===")
    t0 = time.time()
    run_cmd(["lake", "--wfail", "build", "CFJM", "CFJM.FinalTheorem"])
    elapsed = round(time.time() - t0, 2)
    print(f"Build passed in {elapsed}s (exit 0, 0 warnings).")
    return {"build_seconds": elapsed}


def stage3_axioms() -> dict:
    print("=== Stage 3: Axiom audit across all main theorems and all CFJM.* declarations ===")
    t0 = time.time()
    print_lines = "\n".join(f"#print axioms {d}" for d in MAIN_DECLS)
    script = f"""import CFJM.FinalTheorem
import Lean

{print_lines}

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut allAxioms : Std.HashSet Name := {{}}
  for (name, _) in env.constants.map₁.toList do
    if name.getRoot == `CFJM then
      checked := checked + 1
      let axioms ← Lean.collectAxioms name
      let nonAllowed := axioms.filter (fun a => !allowed.contains a)
      for a in axioms do
        allAxioms := allAxioms.insert a
      if !nonAllowed.isEmpty then
        bad := bad.push (name, nonAllowed)
  IO.println s!"CFJM_DECL_COUNT={{checked}}"
  IO.println s!"CFJM_ALL_AXIOMS={{allAxioms.toList}}"
  if !bad.isEmpty then
    IO.println s!"AXIOM_FAIL={{bad}}"
    throwError "Forbidden axioms detected"
"""
    res = run_cmd(["lake", "env", "lean", "--stdin"], stdin_text=script, capture=True)
    print(res.stdout.strip())
    if res.stderr.strip():
        print(res.stderr.strip())
    decl_count = 0
    for line in res.stdout.splitlines():
        if line.startswith("CFJM_DECL_COUNT="):
            decl_count = int(line.split("=", 1)[1].strip())
    elapsed = round(time.time() - t0, 2)
    print(f"Axiom audit passed in {elapsed}s ({decl_count} CFJM.* declarations checked).")
    return {"cfjm_decl_count": decl_count, "axiom_seconds": elapsed}


def stage4_5_6_kernel_checks() -> dict:
    with tempfile.TemporaryDirectory(prefix="cfjm-final-cert-") as tmp:
        tmp_path = pathlib.Path(tmp)
        export_file = tmp_path / "cfjm_final.ndjson"

        print("=== Stage 4: leanexport ===")
        t0 = time.time()
        res = run_cmd(["lake", "env", "leanexport", "CFJM.FinalTheorem", "--", *MAIN_DECLS], capture=True)
        export_file.write_text(res.stdout, encoding="utf-8")
        export_elapsed = round(time.time() - t0, 2)
        raw_bytes = export_file.read_bytes()
        export_bytes = len(raw_bytes)
        export_lines = res.stdout.count("\n")
        export_sha256 = hashlib.sha256(raw_bytes).hexdigest()
        print(
            f"Exported {export_lines:,} lines ({export_bytes:,} bytes) in {export_elapsed}s; "
            f"SHA-256={export_sha256}"
        )

        print("=== Stage 5a: leanchecker --from-export ===")
        t1 = time.time()
        r_lc = run_cmd(["lake", "env", "leanchecker", "--from-export", str(export_file)], capture=True)
        lc_elapsed = round(time.time() - t1, 2)
        print(f"{r_lc.stdout.strip()} ({lc_elapsed}s)")

        print("=== Stage 5b: leanchecker-paranoid --from-export ===")
        t2 = time.time()
        r_lcp = run_cmd(
            ["lake", "env", "leanchecker-paranoid", "--from-export", str(export_file)],
            capture=True,
        )
        lcp_elapsed = round(time.time() - t2, 2)
        print(f"{r_lcp.stdout.strip()} ({lcp_elapsed}s)")

        print("=== Stage 5c: lake env leanchecker --fresh CFJM.FinalTheorem ===")
        t3 = time.time()
        run_cmd(["lake", "env", "leanchecker", "--fresh", "CFJM.FinalTheorem"])
        lcf_elapsed = round(time.time() - t3, 2)
        print(f"leanchecker --fresh CFJM.FinalTheorem passed in {lcf_elapsed}s.")

        print("=== Stage 6: Rust nanoda_bin external kernel ===")
        nanoda_cfg = tmp_path / "nanoda_config.json"
        nanoda_cfg.write_text(
            json.dumps(
                {
                    "export_file_path": str(export_file),
                    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                    "num_threads": 4,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        t4 = time.time()
        r_nanoda = run_cmd(["lake", "env", "nanoda_bin", str(nanoda_cfg)], capture=True)
        nanoda_elapsed = round(time.time() - t4, 2)
        nanoda_out = (r_nanoda.stdout + "\n" + r_nanoda.stderr).strip()
        print(nanoda_out)
        print(f"nanoda_bin passed in {nanoda_elapsed}s.")
        m = re.search(r"Checked\s+(\d+)\s+declarations\s+with\s+no\s+typechecker\s+errors", nanoda_out)
        if not m:
            print("ERROR: nanoda_bin output did not confirm 0 typechecker errors!")
            sys.exit(1)
        nanoda_decls = int(m.group(1))

        return {
            "export_bytes": export_bytes,
            "export_lines": export_lines,
            "export_sha256": export_sha256,
            "export_seconds": export_elapsed,
            "leanchecker_from_export_seconds": lc_elapsed,
            "leanchecker_paranoid_seconds": lcp_elapsed,
            "leanchecker_fresh_seconds": lcf_elapsed,
            "nanoda_decls": nanoda_decls,
            "nanoda_seconds": nanoda_elapsed,
        }


def main() -> None:
    summary = {}
    summary.update(stage1_source_audit())
    summary.update(stage2_build())
    summary.update(stage3_axioms())
    summary.update(stage4_5_6_kernel_checks())
    out_path = ROOT / "lean_verification_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"=== ALL 6 STAGES PASSED! Summary written to {out_path} ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
