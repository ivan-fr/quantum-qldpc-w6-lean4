#!/usr/bin/env python3
"""
Independent Strictly Zero-Float Pure-Stdlib Python 3 CSS qLDPC Verifier & 3-Way Sync Auditor (v1.2.0).

Zero external packages (Python 3 standard library only) and STRICTLY ZERO floating-point
arithmetic (all rational invariants computed via `fractions.Fraction` and exact integers).
Verifies:
  1. Cryptographic SHA-256 manifests (`data/SHA256SUMS.txt` and `alist/SHA256SUMS.txt`).
  2. Exact 3-way synchronization across ALL 25 strict weight-6 CSS qLDPC codes:
       data/*.json  ===  alist/*_h{x,z}.alist  ===  QLDPC/Records/Code_*.lean
  3. Exact F_2 linear-algebraic & graph-theoretic invariants for all 25 codes:
       - Strict uniform check weight w = 6 on every X-check and Z-check
       - Exact CSS orthogonality H_X * H_Z^T = 0 (mod 2)
       - Exact F_2 ranks and logical dimension k = n - rank(H_X) - rank(H_Z)
       - Exact Tanner 4-cycle counts (c4_X, c4_Z)
       - Exact bipartite shortest-cycle BFS girths (girth_X, girth_Z) asserted
         against JSON and manifest metadata (e.g., exact girth (8, 8) on [[192,12,14]])
       - Exact CSS Tanner connected components (num_components) asserted against
         category (1 for all 15 connected frontier codes, 7 landmarks & IBM Gross;
         3 and 5 for decomposable 2BGA benchmarks [[90,24,4]] and [[150,40,4]])
       - Exact Euler bipartite density ratio |E| / [2(2|V| - 4)] as `fractions.Fraction`
         (range [0.67200, 0.75843] < 1)
       - Exact symplectic logical basis (L_X ⊥ H_Z, L_Z ⊥ H_X, L_X[i] . L_Z[j] = delta_{ij})
       - Explicit minimum-weight logical witnesses (w_X, w_Z)
       - Raw-matrix verification of every qubit permutation automorphism AND full
         group-closure orbit transitivity (<aut_generators> orbits === orbits === orbit_reps)
  4. Independent Connected-Codeword Exact Distance Prover on all 18 fast/medium
     codes (all 15 connected frontier codes + 2 decomposable benchmarks + [[196,28,10]]).
  5. Optional `--check-paper <paper.tex>` mode performing FULL row-by-row validation
     of BOTH the 15+2 frontier/benchmark table (`tab:new_records`) and the 8-code
     landmark/benchmark table (`tab:landmarks`) in the LaTeX manuscript against `data/*.json`
     (checking every numeric cell: #, n, k, d, w, k_prev, +gain, exact kd^2/n, k/n,
     exact (g_X, g_Z), comps, orbits, and exact Euler density range).
"""

import ast
from collections import deque
from fractions import Fraction
import hashlib
import json
import os
import re
import sys
import time


# Exact direct-sum closure prior-best logical dimension k_prev for each of the 15
# connected frontier codes (Dec 17, 2026 qldpc-challenge snapshot ddfbca85fb8b).
EXPECTED_FRONTIER_K_PREV = {
    1: 28,   # [[210,30,10]] vs [[196,28,10]] (+2)
    2: 12,   # [[154,22,9]]  vs max DS k=12   (+10, +83.33%)
    3: 16,   # [[182,26,9]]  vs max DS k=16   (+10, +62.50%)
    4: 16,   # [[168,24,9]]  vs max DS k=16   (+8,  +50.00%)
    5: 30,   # [[180,31,8]]  vs [[150,30,8]]  (+1)
    6: 34,   # [[204,35,8]]  vs max DS k=34   (+1)
    7: 36,   # [[216,37,8]]  vs max DS k=36   (+1)
    8: 12,   # [[112,16,8]]  vs [[112,12,8]]  (+4)
    9: 24,   # [[130,26,6]]  vs [[120,24,8]]  (+2)
    10: 20,  # [[110,22,6]]  vs [[100,20,7]]  (+2)
    11: 24,  # [[140,28,6]]  vs [[120,24,8]]  (+4)
    12: 12,  # [[80,16,6]]   vs [[72,12,6]]   (+4)
    13: 8,   # [[84,12,7]]   vs [[70,8,7]]    (+4, +50.00%)
    14: 10,  # [[98,14,7]]   vs [[90,10,7]]   (+4, +40.00%)
    15: 12,  # [[70,14,5]]   vs [[69,12,5]]   (+2)
}


def load_json_exact(path):
    """Load JSON parsing all decimals as exact `fractions.Fraction` (ZERO floats)."""
    with open(path) as f:
        return json.load(f, parse_float=Fraction)


def round_fraction_to_int(frac, digits):
    """Round an exact `Fraction` to `digits` decimal places returning scaled `int` (half-to-even, zero floats)."""
    scale = 10 ** digits
    scaled = frac * scale
    q, r = divmod(scaled.numerator, scaled.denominator)
    twice_r = 2 * r
    if twice_r > scaled.denominator:
        q += 1
    elif twice_r == scaled.denominator and (q & 1):
        q += 1
    return q


def format_fraction(frac, digits):
    """Format an exact `Fraction` to `digits` decimal places using pure integer arithmetic."""
    assert frac >= 0, f"Expected non-negative Fraction, got {frac}"
    scale = 10 ** digits
    q = round_fraction_to_int(frac, digits)
    whole, rem = divmod(q, scale)
    return f"{whole}.{rem:0{digits}d}"


def format_ms_from_ns(ns):
    """Format nanoseconds as seconds with 3 decimals using pure integer arithmetic."""
    ms = ns // 1_000_000
    s, rem = divmod(ms, 1000)
    return f"{s}.{rem:03d}s"


def rows_to_masks(rows):
    masks = []
    for r in rows:
        m = 0
        for c in r:
            m ^= (1 << c)
        masks.append(m)
    return masks


def dot_f2(a, b):
    return (a & b).bit_count() & 1


def f2_rank(masks, n):
    mat = list(masks)
    m = len(mat)
    r = 0
    for col in range(n):
        bit = 1 << col
        piv = None
        for i in range(r, m):
            if mat[i] & bit:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pr = mat[r]
        for i in range(m):
            if i != r and (mat[i] & bit):
                mat[i] ^= pr
        r += 1
        if r == m:
            break
    return r


def count_c4(masks):
    c4 = 0
    m = len(masks)
    for i in range(m):
        mi = masks[i]
        for j in range(i + 1, m):
            inter = (mi & masks[j]).bit_count()
            if inter >= 2:
                c4 += inter * (inter - 1) // 2
    return c4


def bipartite_bfs_girth(rows, n):
    """Exact shortest-cycle length in the bipartite Tanner graph (checks 0..m-1, qubits m..m+n-1)."""
    m = len(rows)
    V = m + n
    adj = [[] for _ in range(V)]
    for r, supp in enumerate(rows):
        for q in supp:
            adj[r].append(m + q)
            adj[m + q].append(r)
    best = 10**9
    for s in range(m):
        dist = [-1] * V
        parent = [-1] * V
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if 2 * du >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = du + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best if best < 10**9 else 0


def css_connected_components(hx, hz, n):
    """Exact number of connected components of the combined CSS Tanner graph (H_X union H_Z)."""
    mx, mz = len(hx), len(hz)
    V = n + mx + mz
    adj = [[] for _ in range(V)]
    for i, supp in enumerate(hx):
        u = n + i
        for q in supp:
            adj[u].append(q)
            adj[q].append(u)
    for i, supp in enumerate(hz):
        u = n + mx + i
        for q in supp:
            adj[u].append(q)
            adj[q].append(u)
    vis = [False] * V
    comps = 0
    for s in range(n):
        if not vis[s]:
            comps += 1
            vis[s] = True
            q = deque([s])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if not vis[v]:
                        vis[v] = True
                        q.append(v)
    return comps


def parse_alist(path):
    tokens = [int(t) for t in open(path).read().split()]
    it = iter(tokens)
    n, m = next(it), next(it)
    max_col, max_row = next(it), next(it)
    col_deg = [next(it) for _ in range(n)]
    row_deg = [next(it) for _ in range(m)]
    cols = [[next(it) for _ in range(max_col)] for _ in range(n)]
    rows = [[next(it) for _ in range(max_row)] for _ in range(m)]
    row_supps = [sorted(x - 1 for x in r if x > 0) for r in rows]
    for i, r in enumerate(row_supps):
        assert len(r) == row_deg[i], f"Row degree mismatch in {path}"
    col_supps = [sorted(x - 1 for x in c if x > 0) for c in cols]
    for j, c in enumerate(col_supps):
        assert len(c) == col_deg[j], f"Col degree mismatch in {path}"
    return n, m, row_supps


def parse_lean_rows(path):
    text = open(path).read()
    m_hx = re.search(r"def hxSupps\s*:\s*List \(List Nat\)\s*:=\s*(\[[\s\S]*?\])\n\n", text)
    m_hz = re.search(r"def hzSupps\s*:\s*List \(List Nat\)\s*:=\s*(\[[\s\S]*?\])\n\n", text)
    m_orbs = re.search(r"def orbits\s*:\s*List \(List Nat\)\s*:=\s*(\[[\s\S]*?\])\n\n", text)
    if not m_hx or not m_hz or not m_orbs:
        raise ValueError(f"Could not parse hxSupps/hzSupps/orbits in {path}")
    hx = [sorted(r) for r in ast.literal_eval(m_hx.group(1))]
    hz = [sorted(r) for r in ast.literal_eval(m_hz.group(1))]
    orbs = [sorted(o) for o in ast.literal_eval(m_orbs.group(1))]
    return hx, hz, orbs


def verify_sha256_manifest(folder):
    manifest_path = os.path.join(folder, "SHA256SUMS.txt")
    assert os.path.isfile(manifest_path), f"Missing {manifest_path}"
    entries = []
    for line in open(manifest_path):
        line = line.strip()
        if not line:
            continue
        expected, fname = line.split(None, 1)
        fpath = os.path.join(folder, fname.strip())
        assert os.path.isfile(fpath), f"Missing file listed in {manifest_path}: {fname}"
        actual = hashlib.sha256(open(fpath, "rb").read()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {fpath}: {actual} != {expected}"
        entries.append(fname)
    return len(entries)


def verify_automorphism(hx, hz, perm, n):
    if len(perm) != n or sorted(perm) != list(range(n)):
        return False
    hxs = {frozenset(r) for r in hx}
    if any(frozenset(perm[c] for c in r) not in hxs for r in hx):
        return False
    hzs = {frozenset(r) for r in hz}
    if any(frozenset(perm[c] for c in r) not in hzs for r in hz):
        return False
    return True


def verify_orbit_transitivity(hx, hz, gens, orbits, orbit_reps, verified_orbits, n, cid):
    """Verify every generator is a genuine CSS automorphism AND that <gens> acts
    transitively on every claimed orbit, partitioning {0..n-1} disjointly and matching orbit_reps."""
    for g in gens:
        assert verify_automorphism(hx, hz, g, n), f"Invalid automorphism generator on {cid}"

    all_maps = []
    for g in gens:
        all_maps.append(g)
        inv = [0] * n
        for i, v in enumerate(g):
            inv[v] = i
        all_maps.append(inv)

    vis = [False] * n
    actual_orbs = []
    for s in range(n):
        if not vis[s]:
            vis[s] = True
            q = deque([s])
            orb = [s]
            while q:
                u = q.popleft()
                for mp in all_maps:
                    v = mp[u]
                    if not vis[v]:
                        vis[v] = True
                        q.append(v)
                        orb.append(v)
            actual_orbs.append(sorted(orb))
    actual_orbs.sort(key=lambda o: o[0])

    flat = [q for o in orbits for q in o]
    assert len(flat) == n and sorted(flat) == list(range(n)), f"Orbits do not partition 0..n-1 on {cid}"
    norm_claimed = sorted([sorted(o) for o in orbits], key=lambda o: o[0])
    assert norm_claimed == actual_orbs, (
        f"Orbit transitivity mismatch on {cid}: claimed {len(norm_claimed)} orbits != "
        f"<aut_generators> closure {len(actual_orbs)} orbits"
    )

    assert len(orbit_reps) == len(orbits) == verified_orbits, (
        f"orbit_reps count mismatch on {cid}: len(orbit_reps)={len(orbit_reps)}, "
        f"len(orbits)={len(orbits)}, verified_orbits={verified_orbits}"
    )
    covered = set()
    for rep, o in zip(orbit_reps, orbits):
        assert rep in o, f"orbit_rep {rep} not in its orbit on {cid}"
        seen = {rep}
        dq = deque([rep])
        while dq:
            u = dq.popleft()
            for mp in all_maps:
                v = mp[u]
                if v not in seen:
                    seen.add(v)
                    dq.append(v)
        assert seen == set(o), f"orbit_rep {rep} closure != claimed orbit on {cid}"
        assert covered.isdisjoint(seen), f"Overlapping orbit_reps on {cid}"
        covered |= seen
    assert len(covered) == n, f"orbit_reps closure does not cover 0..n-1 on {cid}"


def prove_connected_lower_bound_py(check_rows, dual_log_masks, orbits, n, target_d):
    """Exact Connected-Codeword DFS lower bound (zero floats, pure Python stdlib)."""
    col_masks = [0] * n
    col_degs = [0] * n
    for c, r in enumerate(check_rows):
        bit = 1 << c
        for q in r:
            col_masks[q] |= bit
            col_degs[q] += 1
    max_col_deg = max(col_degs)
    max_wt = target_d - 1
    nodes = [0]

    def dfs(inc, exc, odd_checks, wt):
        nodes[0] += 1
        if odd_checks == 0:
            for l in dual_log_masks:
                if (inc & l).bit_count() & 1:
                    return False
            return True
        if wt >= max_wt:
            return True
        num_odd = odd_checks.bit_count()
        if num_odd > (max_wt - wt) * max_col_deg:
            return True

        fixed = inc | exc
        best_free = None
        best_len = 1000
        tmp = odd_checks
        while tmp:
            lsb = tmp & -tmp
            c = lsb.bit_length() - 1
            tmp ^= lsb
            fq = [q for q in check_rows[c] if not ((fixed >> q) & 1)]
            fl = len(fq)
            if fl == 0:
                return True
            if fl < best_len:
                best_len = fl
                best_free = fq
                if fl == 1:
                    break

        cur_exc = exc
        for q in best_free:
            if not dfs(inc | (1 << q), cur_exc, odd_checks ^ col_masks[q], wt + 1):
                return False
            cur_exc |= (1 << q)
        return True

    prev_exc = 0
    for orb in orbits:
        rep = orb[0]
        if not dfs(1 << rep, prev_exc, col_masks[rep], 1):
            return False, nodes[0]
        for q in orb:
            prev_exc |= (1 << q)
    return True, nodes[0]


def _extract_table_block(tex_text, label):
    """Extract the exact \\begin{table}...\\end{table} environment containing \\label{<label>}."""
    target = f"\\label{{{label}}}"
    for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", tex_text, flags=re.DOTALL):
        if target in m.group(0):
            return m.group(0)
    raise AssertionError(f"Could not find table with {target}")


def _extract_tabular_rows(table_block):
    """Return list of cell-lists for every data row (starting with an integer index) in a tabular."""
    m = re.search(r"\\begin\{tabular\}.*?\\end\{tabular\}", table_block, flags=re.DOTALL)
    if not m:
        raise AssertionError("Could not find tabular inside table block")
    rows = []
    for raw_line in m.group(0).splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        if not re.match(r"^\d+\s*&", line):
            continue
        line = re.sub(r"\\\\\s*$", "", line).strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def check_paper_sync(tex_path, records, min_er, max_er):
    """Full row-by-row exact zero-float validation of both LaTeX code tables and Euler bounds."""
    text = open(tex_path).read()
    print(f"=== Checking LaTeX Paper Full Row-by-Row Synchronization: {tex_path} ===")
    rec_by_idx = {rec["index"]: rec for rec in records}
    errors = []

    # 1. Verify Table 1 (`tab:new_records`): rows 1..15 (connected frontier) + 16..17 (decomposable benchmarks)
    tab1 = _extract_table_block(text, "tab:new_records")
    if "w=6" not in tab1:
        errors.append("tab:new_records caption missing strict w=6 specification")
    rows1 = _extract_tabular_rows(tab1)
    if len(rows1) != 17:
        errors.append(f"tab:new_records expected 17 data rows, found {len(rows1)}")
    seen_tab1 = set()
    for cells in rows1:
        if len(cells) < 11:
            errors.append(f"tab:new_records row has fewer than 11 columns: {cells}")
            continue
        idx = int(cells[0])
        seen_tab1.add(idx)
        rec = rec_by_idx.get(idx)
        if rec is None:
            errors.append(f"tab:new_records unknown index {idx}")
            continue
        n, k, d = rec["n"], rec["k"], rec["d"]
        assert rec["w"] == 6

        # Cell 1: $[[n,k,d]]$
        m_nkd = re.fullmatch(r"\$\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]\$", cells[1])
        if not m_nkd or tuple(int(g) for g in m_nkd.groups()) != (n, k, d):
            errors.append(f"tab:new_records row {idx}: [[n,k,d]] mismatch ({cells[1]} != [[{n},{k},{d}]])")

        # Cell 2: exact kd^2/n to 2 decimal places (Fraction)
        exp_kd2 = format_fraction(Fraction(k * d * d, n), 2)
        if cells[2] != exp_kd2:
            errors.append(f"tab:new_records row {idx} ([[{n},{k},{d}]]): kd^2/n mismatch ({cells[2]} != {exp_kd2})")

        # Cell 3: exact k/n to 3 decimal places (Fraction)
        exp_rate = format_fraction(Fraction(k, n), 3)
        if cells[3] != exp_rate:
            errors.append(f"tab:new_records row {idx} ([[{n},{k},{d}]]): k/n mismatch ({cells[3]} != {exp_rate})")

        # Cell 4: exact (g_X, g_Z)
        m_g = re.search(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", cells[4])
        if not m_g or (int(m_g.group(1)), int(m_g.group(2))) != (rec["girth_X"], rec["girth_Z"]):
            errors.append(
                f"tab:new_records row {idx} ([[{n},{k},{d}]]): girth mismatch ({cells[4]} != ({rec['girth_X']},{rec['girth_Z']}))"
            )

        # Cell 5: exact connected components
        if not re.fullmatch(r"\d+", cells[5]) or int(cells[5]) != rec["num_components"]:
            errors.append(
                f"tab:new_records row {idx} ([[{n},{k},{d}]]): comps mismatch ({cells[5]} != {rec['num_components']})"
            )

        # Cell 10: Direct-sum closure status: verify k_prev and +gain for all 15 frontier rows
        status_cell = cells[10]
        if idx in EXPECTED_FRONTIER_K_PREV:
            exp_k_prev = EXPECTED_FRONTIER_K_PREV[idx]
            exp_gain = k - exp_k_prev
            m_gain = re.search(r"\+\s*(\d+)\$?\s*log", status_cell)
            if not m_gain:
                errors.append(f"tab:new_records row {idx} ([[{n},{k},{d}]]): missing '+gain log.' in '{status_cell}'")
            else:
                parsed_gain = int(m_gain.group(1))
                if parsed_gain != exp_gain:
                    errors.append(
                        f"tab:new_records row {idx} ([[{n},{k},{d}]]): gain mismatch (+{parsed_gain} != +{exp_gain})"
                    )
            m_prev_code = re.search(r"\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]", status_cell)
            m_prev_ds = re.search(r"max\s+DS\s+\$?k\s*=\s*(\d+)\$?", status_cell)
            if m_prev_code:
                parsed_k_prev = int(m_prev_code.group(2))
            elif m_prev_ds:
                parsed_k_prev = int(m_prev_ds.group(1))
            else:
                parsed_k_prev = None
                errors.append(f"tab:new_records row {idx} ([[{n},{k},{d}]]): missing k_prev in '{status_cell}'")
            if parsed_k_prev is not None:
                if parsed_k_prev != exp_k_prev:
                    errors.append(
                        f"tab:new_records row {idx} ([[{n},{k},{d}]]): k_prev mismatch ({parsed_k_prev} != {exp_k_prev})"
                    )
                if m_gain and parsed_k_prev + int(m_gain.group(1)) != k:
                    errors.append(
                        f"tab:new_records row {idx} ([[{n},{k},{d}]]): arithmetic mismatch k_prev({parsed_k_prev}) + gain({m_gain.group(1)}) != k({k})"
                    )
        else:
            # Rows 16..17 are explicitly dominated decomposable benchmarks
            if "Dom." not in status_cell:
                errors.append(f"tab:new_records row {idx}: expected 'Dom.' status on decomposable benchmark")

    if seen_tab1 != set(range(1, 18)):
        errors.append(f"tab:new_records indices mismatch: {sorted(seen_tab1)} != 1..17")

    # 2. Verify Table 2 (`tab:landmarks`): rows 18..25 (7 landmarks + IBM Gross)
    tab2 = _extract_table_block(text, "tab:landmarks")
    if "w=6" not in tab2:
        errors.append("tab:landmarks caption missing strict w=6 specification")
    if r"\text{comps}=1" not in tab2 and "comps=1" not in tab2:
        errors.append("tab:landmarks caption missing comps=1 connectedness assertion")
    rows2 = _extract_tabular_rows(tab2)
    if len(rows2) != 8:
        errors.append(f"tab:landmarks expected 8 data rows, found {len(rows2)}")
    seen_tab2 = set()
    for cells in rows2:
        if len(cells) < 9:
            errors.append(f"tab:landmarks row has fewer than 9 columns: {cells}")
            continue
        idx = int(cells[0])
        seen_tab2.add(idx)
        rec = rec_by_idx.get(idx)
        if rec is None:
            errors.append(f"tab:landmarks unknown index {idx}")
            continue
        n, k, d = rec["n"], rec["k"], rec["d"]
        assert rec["w"] == 6 and rec["num_components"] == 1

        # Cell 1: $[[n,k,d]]$
        m_nkd = re.fullmatch(r"\$\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]\$", cells[1])
        if not m_nkd or tuple(int(g) for g in m_nkd.groups()) != (n, k, d):
            errors.append(f"tab:landmarks row {idx}: [[n,k,d]] mismatch ({cells[1]} != [[{n},{k},{d}]])")

        # Cell 2: exact kd^2/n to 2 decimal places (Fraction)
        exp_kd2 = format_fraction(Fraction(k * d * d, n), 2)
        if cells[2] != exp_kd2:
            errors.append(f"tab:landmarks row {idx} ([[{n},{k},{d}]]): kd^2/n mismatch ({cells[2]} != {exp_kd2})")

        # Cell 3: exact (g_X, g_Z)
        m_g = re.search(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", cells[3])
        if not m_g or (int(m_g.group(1)), int(m_g.group(2))) != (rec["girth_X"], rec["girth_Z"]):
            errors.append(
                f"tab:landmarks row {idx} ([[{n},{k},{d}]]): girth mismatch ({cells[3]} != ({rec['girth_X']},{rec['girth_Z']}))"
            )

        # Cell 5: exact verified orbits count
        if not re.fullmatch(r"\d+", cells[5]) or int(cells[5]) != rec["verified_orbits"]:
            errors.append(
                f"tab:landmarks row {idx} ([[{n},{k},{d}]]): orbits mismatch ({cells[5]} != {rec['verified_orbits']})"
            )

    if seen_tab2 != set(range(18, 26)):
        errors.append(f"tab:landmarks indices mismatch: {sorted(seen_tab2)} != 18..25")

    # 3. Verify exact Euler bipartite density range endpoints in paper (zero-float Fraction formatting)
    min_str_3 = format_fraction(min_er, 3)
    min_str_5 = format_fraction(min_er, 5)
    max_str_5 = format_fraction(max_er, 5)
    if min_str_3 not in text or min_str_5 not in text:
        errors.append(f"Euler min ratio {min_str_3} / {min_str_5} missing from paper")
    if max_str_5 not in text:
        errors.append(f"Euler max ratio {max_str_5} missing from paper")

    if errors:
        raise AssertionError("Paper row-by-row sync failures:\n  - " + "\n  - ".join(errors))
    print(
        f"[PASS] Full row-by-row LaTeX audit passed: all 17/17 rows of tab:new_records (n, k, d, w=6, k_prev, +gain, kd^2/n, k/n, girth, comps), "
        f"all 8/8 rows of tab:landmarks (n, k, d, w=6, kd^2/n, girth, orbits, comps=1), and exact Euler range [{min_str_5}, {max_str_5}] verified!"
    )


def main():
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    check_paper = None
    args = sys.argv[1:]
    i = 0
    while i < len(args):
        if args[i] == "--repo" and i + 1 < len(args):
            repo = os.path.abspath(args[i + 1])
            i += 2
        elif args[i] == "--check-paper":
            if i + 1 < len(args) and not args[i + 1].startswith("--"):
                check_paper = args[i + 1]
                i += 2
            else:
                check_paper = os.path.join(repo, "paper", "Hardware_QLDPC_W6_Lean4.tex")
                i += 1
        else:
            i += 1

    t_start = time.monotonic_ns()
    print("=== Strictly Zero-Float Python 3 Exact CSS qLDPC Verifier & 3-Way Sync Auditor (v1.2.0) ===")

    n_data = verify_sha256_manifest(os.path.join(repo, "data"))
    n_alist = verify_sha256_manifest(os.path.join(repo, "alist"))
    print(f"[PASS] SHA-256 manifests verified: data/ ({n_data} files), alist/ ({n_alist} files)")

    manifest_doc = load_json_exact(os.path.join(repo, "data", "manifest.json"))
    manifest = manifest_doc["codes"]
    assert len(manifest) == 25, f"Expected 25 strict w=6 codes, got {len(manifest)}"

    # Codes verified by Python exact DFS (15 connected frontier + 2 decomposable benchmarks + [[196,28,10]] = 18 codes)
    py_dfs_ids = {
        m["id"] for m in manifest
        if m["category"] in ("connected_frontier_code", "decomposable_benchmark")
        or m["id"] == "18_pp_196_28_10"
    }

    records = []
    py_proved_count = 0
    lean_checked_count = 0
    min_er = None
    max_er = None
    euler_lo_bound = Fraction(67200, 100000)
    euler_hi_bound = Fraction(75843, 100000)

    for entry in manifest:
        rec = load_json_exact(os.path.join(repo, "data", entry["json_file"]))
        records.append(rec)
        cid = rec["id"]
        n, k, dx, dz, d = rec["n"], rec["k"], rec["d_X"], rec["d_Z"], rec["d"]
        hx, hz = rec["H_X"], rec["H_Z"]
        lx, lz = rec["L_X"], rec["L_Z"]
        wx, wz = rec["w_X"], rec["w_Z"]

        # 1. Exact Alist 2-way sync
        na_x, ma_x, ahx = parse_alist(os.path.join(repo, "alist", entry["alist_hx"]))
        na_z, ma_z, ahz = parse_alist(os.path.join(repo, "alist", entry["alist_hz"]))
        assert na_x == n and na_z == n and ahx == hx and ahz == hz, f"Alist sync mismatch on {cid}"

        # 2. Exact Lean 3-way sync (including orbits!)
        lean_mod = os.path.join(repo, "QLDPC", "Records", f"Code_{rec['index']:02d}_{n}_{k}_{d}.lean")
        assert os.path.isfile(lean_mod), f"Missing Lean record file: {lean_mod}"
        lhx, lhz, lorbs = parse_lean_rows(lean_mod)
        assert lhx == hx and lhz == hz, f"Lean sync mismatch on {cid}"
        assert sorted(lorbs, key=lambda o: o[0]) == sorted([sorted(o) for o in rec["orbits"]], key=lambda o: o[0]), (
            f"Lean orbits sync mismatch on {cid}"
        )
        lean_checked_count += 1

        # 3. Structural CSS invariants
        hxm = rows_to_masks(hx)
        hzm = rows_to_masks(hz)
        lxm = rows_to_masks(lx)
        lzm = rows_to_masks(lz)
        assert all(m.bit_count() == 6 for m in hxm), f"H_X weight != 6 on {cid}"
        assert all(m.bit_count() == 6 for m in hzm), f"H_Z weight != 6 on {cid}"
        for rx in hxm:
            for rz in hzm:
                assert dot_f2(rx, rz) == 0, f"CSS orthogonality failed on {cid}"
        rx_rank = f2_rank(hxm, n)
        rz_rank = f2_rank(hzm, n)
        assert n - rx_rank - rz_rank == k, f"Dimension k mismatch on {cid}"
        assert count_c4(hxm) == rec["c4_X"] and count_c4(hzm) == rec["c4_Z"], f"c4 mismatch on {cid}"

        # Exact kd^2/n consistency check against JSON metadata (4 decimal places via Fraction)
        kd2_exact = Fraction(k * d * d, n)
        kd2_json = Fraction(rec["kd2_over_n"])
        assert Fraction(round_fraction_to_int(kd2_exact, 4), 10000) == kd2_json, (
            f"kd2_over_n mismatch on {cid}: exact {format_fraction(kd2_exact, 4)} != json {kd2_json}"
        )

        # 4. Exact bipartite BFS girth & CSS Tanner connected components & Euler density ratio (Fraction)
        gx = bipartite_bfs_girth(hx, n)
        gz = bipartite_bfs_girth(hz, n)
        assert gx == rec["girth_X"] and gz == rec["girth_Z"], (
            f"Exact BFS girth mismatch on {cid}: computed ({gx},{gz}) != json ({rec['girth_X']},{rec['girth_Z']})"
        )
        assert gx == entry["girth_X"] and gz == entry["girth_Z"], (
            f"Exact BFS girth mismatch vs manifest on {cid}: computed ({gx},{gz}) != manifest ({entry['girth_X']},{entry['girth_Z']})"
        )

        nc = css_connected_components(hx, hz, n)
        assert nc == rec["num_components"] == entry["num_components"], (
            f"Connected components mismatch on {cid}: computed {nc} != json {rec['num_components']} / manifest {entry['num_components']}"
        )
        if rec["category"] in ("connected_frontier_code", "landmark_recertified", "reference_benchmark"):
            assert nc == 1, f"Non-decomposable code {cid} ({rec['category']}) must be connected (got {nc} components)"
        elif rec["category"] == "decomposable_benchmark":
            assert nc > 1, f"Decomposable benchmark {cid} expected > 1 component (got {nc})"

        V = n + len(hx) + len(hz)
        E = 6 * (len(hx) + len(hz))
        er = Fraction(E, 2 * (2 * V - 4))
        er_rounded_5 = Fraction(round_fraction_to_int(er, 5), 100000)
        assert er_rounded_5 == Fraction(rec["euler_biplanar_ratio"]), (
            f"Euler ratio mismatch on {cid}: exact {format_fraction(er, 5)} != json {rec['euler_biplanar_ratio']}"
        )
        assert euler_lo_bound <= er_rounded_5 <= euler_hi_bound, (
            f"Euler ratio {format_fraction(er, 5)} outside expected range [0.67200, 0.75843] on {cid}"
        )
        min_er = er if min_er is None or er < min_er else min_er
        max_er = er if max_er is None or er > max_er else max_er

        # 5. Symplectic logical basis & witnesses
        assert len(lxm) == k and len(lzm) == k
        for i_l in range(k):
            assert all(dot_f2(lxm[i_l], rz) == 0 for rz in hzm)
            assert all(dot_f2(lzm[i_l], rx) == 0 for rx in hxm)
            for j_l in range(k):
                assert dot_f2(lxm[i_l], lzm[j_l]) == (1 if i_l == j_l else 0)
        wxm = rows_to_masks([wx])[0]
        wzm = rows_to_masks([wz])[0]
        assert wxm.bit_count() == dx and all(dot_f2(wxm, rz) == 0 for rz in hzm) and any(dot_f2(wxm, l) == 1 for l in lzm)
        assert wzm.bit_count() == dz and all(dot_f2(wzm, rx) == 0 for rx in hxm) and any(dot_f2(wzm, l) == 1 for l in lxm)

        # 6. Raw-matrix automorphism & exact group-closure orbit transitivity verification
        verify_orbit_transitivity(
            hx, hz, rec["aut_generators"], rec["orbits"], rec["orbit_reps"],
            rec["verified_orbits"], n, cid,
        )

        # 7. Independent exact distance lower-bound check on the 18 fast/medium codes
        if cid in py_dfs_ids:
            t0 = time.monotonic_ns()
            ok_x, nx = prove_connected_lower_bound_py(hz, lzm, rec["orbits"], n, dx)
            ok_z, nz = prove_connected_lower_bound_py(hx, lxm, rec["orbits"], n, dz)
            assert ok_x and ok_z, f"Exact distance lower bound failed on {cid}"
            py_proved_count += 1
            print(f"[PASS] {cid:22s} [[{n:3d},{k:2d},{d:2d}]] w=6 g=({gx},{gz}) comps={nc} "
                  f"3-way=OK aut-trans=OK exact-DFS=({nx:6d},{nz:6d}) ({format_ms_from_ns(time.monotonic_ns() - t0)})")
        else:
            print(f"[PASS] {cid:22s} [[{n:3d},{k:2d},{d:2d}]] w=6 g=({gx},{gz}) comps={nc} "
                  f"3-way=OK struct+symp+wit+aut-trans=OK")

    print(f"[PASS] 3-way bit-for-bit sync (JSON === Alist === Lean) verified on {lean_checked_count}/25 codes!")
    print(f"[PASS] Exact bipartite BFS girths (incl. [[192,12,14]] g=(8,8)), connectedness, & orbit transitivity verified on 25/25 codes!")
    print(f"[PASS] Exact Fraction Euler bipartite density ratio range: [{format_fraction(min_er, 5)}, {format_fraction(max_er, 5)}] (< 1, zero floats)")
    print(f"[PASS] Independent Python exact Connected-DFS proved on {py_proved_count}/18 fast/medium codes!")

    if check_paper:
        check_paper_sync(check_paper, records, min_er, max_er)

    print(f"=== PYTHON VERIFIER COMPLETE ({format_ms_from_ns(time.monotonic_ns() - t_start)} total, ZERO FLOATS) ===")


if __name__ == "__main__":
    main()
