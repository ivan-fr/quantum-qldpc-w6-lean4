#!/usr/bin/env python3
"""
Automated Negative Tamper Test Suite for the Hardened Python 3 Verifier (v1.2.0).

Tests 8 adversarial mutations on temporary copies of the repository WITH
recomputed SHA-256 manifests (so SHA-256 checks pass and the mathematical/
structural/orbit/girth/paper invariants themselves MUST catch every tamper!):
  1. Artificial single orbit `orbit_reps = [0]` (valid SHA-256) -> MUST REJECT
  2. Fictitious `girth_X = 123` (valid SHA-256) -> MUST REJECT
  3. Invalid automorphism generator breaking row(H_X) invariance (valid SHA-256) -> MUST REJECT
  4. Wrong `num_components` / false connectedness claim (valid SHA-256) -> MUST REJECT
  5. Wrong paper girth table entry in `--check-paper` -> MUST REJECT
  6. Broken CSS orthogonality synchronized across JSON + Alist + Lean (valid SHA-256) -> MUST REJECT
  7. Mutated direct-sum gain `+2` -> `+99` on `[[210,30,10]]` in `--check-paper` -> MUST REJECT
  8. Mutated `kd^2/n` `14.29` -> `99.99` on `[[210,30,10]]` in `--check-paper` -> MUST REJECT
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile


def recompute_sha256(folder, ext):
    files = sorted(fn for fn in os.listdir(folder) if fn.endswith(ext))
    lines = []
    for fn in files:
        h = hashlib.sha256(open(os.path.join(folder, fn), "rb").read()).hexdigest()
        lines.append(f"{h}  {fn}")
    with open(os.path.join(folder, "SHA256SUMS.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")


def write_alist_from_rows(path, rows, n):
    m = len(rows)
    cols = [[] for _ in range(n)]
    for i, r in enumerate(rows):
        for c in sorted(r):
            cols[c].append(i + 1)
    max_col = max(len(c) for c in cols)
    max_row = max(len(r) for r in rows)
    lines = [
        f"{n} {m}",
        f"{max_col} {max_row}",
        " ".join(str(len(c)) for c in cols),
        " ".join(str(len(r)) for r in rows),
    ]
    for c in cols:
        lines.append(" ".join(str(x) for x in c + [0] * (max_col - len(c))))
    for r in rows:
        sr = sorted(x + 1 for x in r)
        lines.append(" ".join(str(x) for x in sr + [0] * (max_row - len(sr))))
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def make_repo_copy(src_repo, dst_repo):
    for sub in ("data", "alist", "python"):
        shutil.copytree(os.path.join(src_repo, sub), os.path.join(dst_repo, sub))
    os.makedirs(os.path.join(dst_repo, "QLDPC", "Records"), exist_ok=True)
    for fn in os.listdir(os.path.join(src_repo, "QLDPC", "Records")):
        if fn.endswith(".lean"):
            shutil.copy2(
                os.path.join(src_repo, "QLDPC", "Records", fn),
                os.path.join(dst_repo, "QLDPC", "Records", fn),
            )
    os.makedirs(os.path.join(dst_repo, "paper"), exist_ok=True)
    shutil.copy2(
        os.path.join(src_repo, "paper", "Hardware_QLDPC_W6_Lean4.tex"),
        os.path.join(dst_repo, "paper", "Hardware_QLDPC_W6_Lean4.tex"),
    )


def run_verifier(verifier_script, repo_dir, check_paper=False):
    cmd = [sys.executable, verifier_script, "--repo", repo_dir]
    if check_paper:
        cmd += ["--check-paper", os.path.join(repo_dir, "paper", "Hardware_QLDPC_W6_Lean4.tex")]
    res = subprocess.run(cmd, capture_output=True, text=True)
    return res.returncode, (res.stdout + "\n" + res.stderr).strip()


def main():
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    verifier = os.path.join(repo, "python", "verify_qldpc_json.py")

    print("=== Python Verifier Negative Tamper Test Suite (8 adversarial mutations + 1 control) ===")

    # Control: untampered repo MUST pass (without --check-paper first? run with --check-paper if tex synced)
    rc_ctrl, out_ctrl = run_verifier(verifier, repo, check_paper=True)
    if rc_ctrl != 0:
        print(f"[FAIL] Untampered control failed unexpectedly (rc={rc_ctrl}):\n{out_ctrl}")
        sys.exit(1)
    print("[PASS] Control (untampered repo + --check-paper): accepted (rc=0)")

    target_json = "15_pp_70_14_5.json"

    def run_case(idx, label, mutate_fn, check_paper=False):
        with tempfile.TemporaryDirectory(prefix=f"qldpc_pytamper_{idx}_") as tmp:
            dst = os.path.join(tmp, "repo")
            make_repo_copy(repo, dst)
            mutate_fn(dst)
            recompute_sha256(os.path.join(dst, "data"), ".json")
            recompute_sha256(os.path.join(dst, "alist"), ".alist")
            rc, out = run_verifier(verifier, dst, check_paper=check_paper)
            if rc == 0:
                print(f"[FAIL] Case {idx} ({label}) was WRONGLY ACCEPTED (rc=0)!")
                sys.exit(1)
            err_lines = [l for l in out.splitlines() if "AssertionError" in l or "Error" in l or "FAIL" in l]
            summary = err_lines[-1] if err_lines else out.splitlines()[-1]
            print(f"[PASS] Case {idx}/8 rejected (rc={rc}): {label} -> {summary}")

    # Case 1: Artificial single orbit (orbit_reps = [0], orbits = [list(range(n))], verified_orbits = 1)
    def mut_single_orbit(dst):
        jp = os.path.join(dst, "data", target_json)
        rec = json.load(open(jp))
        n = rec["n"]
        rec["orbit_reps"] = [0]
        rec["orbits"] = [list(range(n))]
        rec["verified_orbits"] = 1
        json.dump(rec, open(jp, "w"), indent=2)
        # Also sync Lean orbits so it doesn't just fail on Lean sync!
        lp = os.path.join(dst, "QLDPC", "Records", "Code_15_70_14_5.lean")
        ltxt = open(lp).read()
        import re
        ltxt = re.sub(r"def orbits : List \(List Nat\) := \[[\s\S]*?\]\n\n",
                      f"def orbits : List (List Nat) := [{list(range(n))}]\n\n", ltxt)
        open(lp, "w").write(ltxt)

    run_case(1, "Artificial single orbit_reps = [0] (with valid SHA-256)", mut_single_orbit)

    # Case 2: Fictitious girth_X = 123 (with valid SHA-256 in both JSON and manifest)
    def mut_fake_girth(dst):
        jp = os.path.join(dst, "data", target_json)
        rec = json.load(open(jp))
        rec["girth_X"] = 123
        json.dump(rec, open(jp, "w"), indent=2)
        mp = os.path.join(dst, "data", "manifest.json")
        man = json.load(open(mp))
        for e in man["codes"]:
            if e["json_file"] == target_json:
                e["girth_X"] = 123
        json.dump(man, open(mp, "w"), indent=2)

    run_case(2, "Fictitious girth_X = 123 (with valid SHA-256)", mut_fake_girth)

    # Case 3: Invalid automorphism generator (swap qubits 0 and 1 breaking row(H_X) invariance)
    def mut_bad_aut(dst):
        jp = os.path.join(dst, "data", target_json)
        rec = json.load(open(jp))
        g = list(rec["aut_generators"][0])
        g[0], g[1] = g[1], g[0]
        rec["aut_generators"][0] = g
        json.dump(rec, open(jp, "w"), indent=2)

    run_case(3, "Invalid automorphism generator breaking H_X invariance (valid SHA-256)", mut_bad_aut)

    # Case 4: Wrong num_components / false connected claim on [[90,24,4]]
    def mut_bad_components(dst):
        jp = os.path.join(dst, "data", "16_bga_90_24_4.json")
        rec = json.load(open(jp))
        rec["num_components"] = 1
        rec["category"] = "connected_frontier_code"
        json.dump(rec, open(jp, "w"), indent=2)
        mp = os.path.join(dst, "data", "manifest.json")
        man = json.load(open(mp))
        for e in man["codes"]:
            if e["id"] == "16_bga_90_24_4":
                e["num_components"] = 1
                e["category"] = "connected_frontier_code"
        json.dump(man, open(mp, "w"), indent=2)

    run_case(4, "False num_components = 1 on disconnected [[90,24,4]] (valid SHA-256)", mut_bad_components)

    # Case 5: Wrong paper table entry in --check-paper (corrupt [[192,12,14]] girth from (8,8) back to (6,6))
    def mut_bad_paper(dst):
        tp = os.path.join(dst, "paper", "Hardware_QLDPC_W6_Lean4.tex")
        txt = open(tp).read()
        txt = txt.replace("(8,8)", "(6,6)")
        open(tp, "w").write(txt)

    run_case(5, "Stale paper table entry ([[192,12,14]] girth (8,8) -> (6,6)) in --check-paper", mut_bad_paper, check_paper=True)

    # Case 6: Broken CSS orthogonality synchronized across JSON, Alist, and Lean (valid SHA-256)
    def mut_bad_orth(dst):
        jp = os.path.join(dst, "data", target_json)
        rec = json.load(open(jp))
        n = rec["n"]
        hx = [list(r) for r in rec["H_X"]]
        hz = rec["H_Z"]
        orig = set(hx[0])
        for cand in range(n):
            if cand not in orig:
                trial = sorted(hx[0][:-1] + [cand])
                if any(len(set(trial) & set(rz)) % 2 == 1 for rz in hz):
                    hx[0] = trial
                    break
        rec["H_X"] = hx
        json.dump(rec, open(jp, "w"), indent=2)
        write_alist_from_rows(os.path.join(dst, "alist", "15_pp_70_14_5_hx.alist"), hx, n)
        lp = os.path.join(dst, "QLDPC", "Records", "Code_15_70_14_5.lean")
        ltxt = open(lp).read()
        import re
        ltxt = re.sub(r"def hxSupps : List \(List Nat\) := \[[\s\S]*?\]\n\n",
                      f"def hxSupps : List (List Nat) := {hx}\n\n", ltxt)
        open(lp, "w").write(ltxt)

    run_case(6, "Broken CSS orthogonality (H_X * H_Z^T != 0, 3-way synced, valid SHA-256)", mut_bad_orth)

    # Case 7: Mutate direct-sum gain +2 -> +99 on [[210,30,10]] in paper table
    def mut_bad_paper_gain(dst):
        tp = os.path.join(dst, "paper", "Hardware_QLDPC_W6_Lean4.tex")
        txt = open(tp).read()
        old = "$+2$ log.\\ vs.\\ $[[196,28,10]]$"
        new = "$+99$ log.\\ vs.\\ $[[196,28,10]]$"
        assert old in txt, "Expected [[210,30,10]] +2 gain string not found in paper"
        open(tp, "w").write(txt.replace(old, new, 1))

    run_case(7, "Mutated paper gain (+2 -> +99 on [[210,30,10]]) in --check-paper", mut_bad_paper_gain, check_paper=True)

    # Case 8: Mutate kd^2/n 14.29 -> 99.99 on [[210,30,10]] in paper table (even while 14.29 remains on [[196,28,10]]!)
    def mut_bad_paper_kd2(dst):
        tp = os.path.join(dst, "paper", "Hardware_QLDPC_W6_Lean4.tex")
        txt = open(tp).read()
        old = "1 & $[[210,30,10]]$ & 14.29 &"
        new = "1 & $[[210,30,10]]$ & 99.99 &"
        assert old in txt, "Expected [[210,30,10]] 14.29 row prefix not found in paper"
        open(tp, "w").write(txt.replace(old, new, 1))

    run_case(8, "Mutated paper kd^2/n (14.29 -> 99.99 on [[210,30,10]]) in --check-paper", mut_bad_paper_kd2, check_paper=True)

    print("=== ALL 8/8 PYTHON NEGATIVE TAMPER TESTS PASSED (100% REJECTION) ===")


if __name__ == "__main__":
    main()
