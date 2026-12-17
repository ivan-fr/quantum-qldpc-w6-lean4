#!/usr/bin/env python3
"""
Automated Negative Tamper Test Suite for the Strict C99 Alist Verifier.

Generates 8 genuinely corrupted temporary MacKay Alist inputs in a temporary
directory and asserts that `c99/verify_qldpc_alist` rejects EVERY SINGLE ONE
with a non-zero exit code (while accepting the untampered control code).
"""

import os
import subprocess
import sys
import tempfile


def parse_alist_simple(path):
    tokens = open(path).read().split()
    it = iter(int(t) for t in tokens)
    n, m = next(it), next(it)
    max_col, max_row = next(it), next(it)
    col_deg = [next(it) for _ in range(n)]
    row_deg = [next(it) for _ in range(m)]
    cols = [[next(it) for _ in range(max_col)] for _ in range(n)]
    rows = [[next(it) for _ in range(max_row)] for _ in range(m)]
    row_sets = [[x - 1 for x in r if x > 0] for r in rows]
    return n, m, row_sets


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


def run_c99(binary, hx_path, hz_path, n, k, dx, dz):
    res = subprocess.run(
        [binary, "--single", hx_path, hz_path, str(n), str(k), str(dx), str(dz)],
        capture_output=True,
        text=True,
    )
    return res.returncode, res.stdout + res.stderr


def main():
    if len(sys.argv) < 2:
        print("Usage: test_c99_negative.py <path_to_verify_qldpc_alist_binary> [alist_dir]")
        sys.exit(2)

    binary = sys.argv[1]
    alist_dir = sys.argv[2] if len(sys.argv) >= 3 else "alist"
    ctrl_hx = os.path.join(alist_dir, "15_pp_70_14_5_hx.alist")
    ctrl_hz = os.path.join(alist_dir, "15_pp_70_14_5_hz.alist")
    n, k, dx, dz = 70, 14, 5, 5

    print("=== C99 Negative Tamper Test Suite (8 adversarial mutations + 1 control) ===")

    # Control: untampered code MUST pass
    rc, out = run_c99(binary, ctrl_hx, ctrl_hz, n, k, dx, dz)
    if rc != 0:
        print(f"[FAIL] Untampered control failed unexpectedly (rc={rc}): {out}")
        sys.exit(1)
    print("[PASS] Control (untampered [[70,14,5]]): accepted (rc=0)")

    _, _, hx_rows = parse_alist_simple(ctrl_hx)
    _, _, hz_rows = parse_alist_simple(ctrl_hz)

    with tempfile.TemporaryDirectory(prefix="qldpc_tamper_") as tmp:
        cases = []

        # Case 1: Broken CSS orthogonality H_X * H_Z^T != 0 (valid Alist, w=6, but non-orthogonal)
        hx_bad_orth = [list(r) for r in hx_rows]
        # Replace one qubit in row 0 with another qubit not in row 0 that breaks orthogonality
        orig_set = set(hx_bad_orth[0])
        for cand in range(n):
            if cand not in orig_set:
                trial = sorted(hx_bad_orth[0][:-1] + [cand])
                if any(len(set(trial) & set(rz)) % 2 == 1 for rz in hz_rows):
                    hx_bad_orth[0] = trial
                    break
        p1 = os.path.join(tmp, "t1_hx.alist")
        write_alist_from_rows(p1, hx_bad_orth, n)
        cases.append(("Broken CSS orthogonality (H_X * H_Z^T != 0)", p1, ctrl_hz, n, k, dx, dz))

        # Case 2: Wrong check weight (w = 7 on row 0)
        hx_w7 = [list(r) for r in hx_rows]
        for cand in range(n):
            if cand not in hx_w7[0]:
                hx_w7[0] = sorted(hx_w7[0] + [cand])
                break
        p2 = os.path.join(tmp, "t2_hx.alist")
        write_alist_from_rows(p2, hx_w7, n)
        cases.append(("Wrong check weight (w = 7 != 6)", p2, ctrl_hz, n, k, dx, dz))

        # Case 3: Out-of-bounds qubit index (n + 1 = 71) in row incidence line
        lines3 = open(ctrl_hx).read().splitlines()
        last_parts = lines3[-1].split()
        last_parts[0] = str(n + 1)
        lines3[-1] = " ".join(last_parts)
        p3 = os.path.join(tmp, "t3_hx.alist")
        open(p3, "w").write("\n".join(lines3) + "\n")
        cases.append(("Out-of-bounds qubit index (n + 1)", p3, ctrl_hz, n, k, dx, dz))

        # Case 4: Inconsistent row vs. column incidence table
        lines4 = open(ctrl_hx).read().splitlines()
        # Swap one index in the last row line without updating column lines
        last_row_nums = [int(x) for x in lines4[-1].split()]
        for cand1 in range(1, n + 1):
            if cand1 not in last_row_nums:
                last_row_nums[0] = cand1
                break
        lines4[-1] = " ".join(str(x) for x in last_row_nums)
        p4 = os.path.join(tmp, "t4_hx.alist")
        open(p4, "w").write("\n".join(lines4) + "\n")
        cases.append(("Inconsistent row/column incidence table", p4, ctrl_hz, n, k, dx, dz))

        # Case 5: Wrong claimed logical dimension k (k + 1 = 15)
        cases.append(("Wrong claimed dimension (k + 1 = 15)", ctrl_hx, ctrl_hz, n, k + 1, dx, dz))

        # Case 6: Overclaimed X-distance (d_X + 1 = 6; must detect actual weight-5 logical!)
        cases.append(("Overclaimed X-distance (d_X + 1 = 6)", ctrl_hx, ctrl_hz, n, k, dx + 1, dz))

        # Case 7: Underclaimed Z-distance (d_Z - 1 = 4; must reject missing weight-4 witness!)
        cases.append(("Underclaimed Z-distance (d_Z - 1 = 4)", ctrl_hx, ctrl_hz, n, k, dx, dz - 1))

        # Case 8: Malformed Alist file (corrupted non-integer token)
        lines8 = open(ctrl_hx).read().splitlines()
        lines8[4] = "CORRUPT " + lines8[4]
        p8 = os.path.join(tmp, "t8_hx.alist")
        open(p8, "w").write("\n".join(lines8) + "\n")
        cases.append(("Malformed Alist token", p8, ctrl_hz, n, k, dx, dz))

        for idx, (label, hxp, hzp, cn, ck, cdx, cdz) in enumerate(cases, 1):
            rc, out = run_c99(binary, hxp, hzp, cn, ck, cdx, cdz)
            if rc == 0:
                print(f"[FAIL] Case {idx} ({label}) was WRONGLY ACCEPTED (rc=0)!")
                sys.exit(1)
            first_err = out.strip().splitlines()[0] if out.strip() else "(no output)"
            print(f"[PASS] Case {idx}/8 rejected (rc={rc}): {label} -> {first_err}")

    print("=== ALL 8/8 NEGATIVE TAMPER TESTS PASSED (100% REJECTION) ===")


if __name__ == "__main__":
    main()
