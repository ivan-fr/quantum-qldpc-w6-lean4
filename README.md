# Pure-Kernel Lean 4 Certification & Exact-Distance Strict Weight-6 CSS Quantum LDPC Codes (v1.2.0)

**Author:** Ivan Bešević (Independent Researcher) · ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465) · Contact: `b.ivan.fr@gmail.com`

Building on the pair-partition circulant construction of **Okada & Kasai** (`arXiv:2607.14091`), two-block group algebra (2BGA) codes, and generalized lifted products ($\mathrm{LP}_{2\times 2}$), this repository provides a self-contained, **zero-Mathlib, 100% pure-kernel Lean 4.37.0** formalization (**196 audited theorems**), **four genuinely decoupled strictly zero-float exact verification chains** (with **16 automated adversarial tamper tests** across C99 and Python), a **three-format bit-for-bit synchronized dataset**, and an **AMS LaTeX paper** certifying **25 strict stabilizer check weight $w = 6$ CSS quantum LDPC codes** on $n \in [70, 216]$ physical qubits:

- **15 connected strict $w = 6$ CSS frontier codes** strictly non-dominated against the live December 17, 2026 [`unitaryfoundation/qldpc-challenge`](https://github.com/unitaryfoundation/qldpc-challenge) database (`ddfbca85fb8b`, 1,675 CSS $w \le 6$ codes) **and its entire direct-sum closure** (`[[210,30,10]]`, `[[154,22,9]]`, `[[168,24,9]]`, `[[182,26,9]]`, `[[180,31,8]]`, `[[204,35,8]]`, `[[216,37,8]]`, `[[112,16,8]]`, `[[130,26,6]]`, `[[110,22,6]]`, `[[140,28,6]]`, `[[80,16,6]]`, `[[84,12,7]]`, `[[98,14,7]]`, `[[70,14,5]]`). Every one of these 15 codes is verified single-component connected (indecomposable) and strictly exceeds the maximum achievable direct-sum $k$ in `qldpc-challenge` for $n' \le n, d' \ge d, w' \le 6$ by $+1$ to $+10$ logical qubits:
  - **Headline relative logical-capacity gains:** **`[[154,22,9]]`** delivers **`+83.33%`** logical capacity (`+10` logical qubits over prior best direct-sum $k = 12$ at $n \le 154, d \ge 9, w \le 6$), followed by **`[[182,26,9]]`** (**`+62.50%`**, $+10$ over $k=16$), **`[[168,24,9]]`** (**`+50.00%`**, $+8$ over $k=16$), **`[[84,12,7]]`** (**`+50.00%`**, $+4$ over $k=8$), and **`[[98,14,7]]`** (**`+40.00%`**, $+4$ over $k=10$).
  - **Highest $kd^2/n$ frontier code:** **`[[210,30,10]]`** achieves $kd^2/n = 14.29$ (`+2` logical qubits over `[[196,28,10]]`, exact girth `(6,6)`). *(Relative to IBM Gross `[[144,12,12]]`: `+19.05%` higher $kd^2/n$ at `14.29` vs. `12.00` and $2.5\times$ logical capacity, but lower distance $10 < 12$, so no general physical superiority is claimed.)*
- **2 decomposable 2BGA exact-distance Lean 4 benchmarks**: `[[90,24,4]]` ($3 \times [[30,8,4]]$, 3 connected components) and `[[150,40,4]]` ($5 \times [[30,8,4]]$, 5 connected components). These are **not** frontier records: direct sums of the December 12, 2026 `qldpc-challenge` code `[[36,14,4]]` (such as `[[72,28,4]]`, `[[90,34,4]]`, `[[108,42,4]]`, and `[[144,56,4]]`) strictly dominate them. They are retained as fast pure-kernel Lean 4 exact-distance verification benchmarks (18 proof-tree nodes each).
- **7 independently re-certified landmark $w = 6$ parameter triples + IBM Gross (`[[144,12,12]]`)**: all 8 parameter triples already carry prior `d_exact: true` certificates in `unitaryfoundation/qldpc-challenge/certs/` (via Tropidist, `exactA+exactB`, CryptoMiniSat/Kissat+`drat-trim`, or QEDist; among the 103 live $36 \le n \le 216, d \ge 4$ CSS $w \le 6$ Pareto triples in `qldpc-challenge`, `81/103` carry exact `certs/` certificates). **CSS permutation-equivalence classification** against `qldpc-challenge`:
  - **2 strictly CSS permutation-inequivalent codes:** **`[[196,28,10]]`** (distinguished by combined CSS Tanner length-8 closed-walk count $\operatorname{tr}((H_{\mathrm{CSS}} H_{\mathrm{CSS}}^\top)^4) = 4{,}056{,}976$ vs. $4{,}064{,}480$) and **`[[210,10,16]]`** (distinguished by length-10 closed-walk count $\operatorname{tr}((H_{\mathrm{CSS}} H_{\mathrm{CSS}}^\top)^5) = 167{,}854{,}260$ vs. $167{,}579{,}160$); local-Clifford equivalence remains open.
  - **6 CSS permutation-equivalent codes:** `[[192,12,14]]`, `[[192,16,12]]`, `[[168,10,14]]`, `[[124,10,12]]`, `[[180,8,16]]`, and `[[144,12,12]]` are CSS permutation-equivalent to the corresponding `qldpc-challenge` codes. In particular, our non-abelian $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_4 \rtimes_3 \mathbb{Z}_{12}$) realization of `[[192,12,14]]` is an **alternative algebraic presentation** (not a permutation-inequivalent code), for which we prove **exact Tanner girth equality `g_X = g_Z = 8` (`GirthEq8`) directly inside Lean 4.37.0's pure kernel** (zero 4-cycles, zero 6-cycles, and explicit verified 8-cycle witnesses).

---

## Formal Verification Coverage Matrix

Every code is archived in three bit-for-bit synchronized formats (`data/*.json` $\equiv$ `alist/*_h{x,z}.alist` $\equiv$ `QLDPC/Records/Code_*.lean`) with SHA-256 manifests and verified independently by four strictly zero-float chains with **zero shared JSON bottleneck**:

| Verification Chain | Direct Input Format | Codes | Structural + Exact $k$ + BFS Girth + Witnesses | Exact Minimum Distance $(d_X, d_Z)$ | Tamper Suite / Runtime |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Chain 1: Pure-Kernel Lean 4.37.0** | `QLDPC/Records/*.lean` | 25/25 | 25/25 (incl. 22 `girth >= 6` + **`[[192,12,14]]` exact `g = 8`**) | **13/25** (11 connected $d \le 8$ + 2 decomposable $d = 4$) | `lake build` (**196** audited thms) |
| **Chain 2: Strict C99 (`-Werror`)** | `alist/*_h{x,z}.alist` | 25/25 | 25/25 (exact BFS girth + connected components) | **25/25** (22 zero-sym + 3 self-verified aut) | **8/8** tamper rejections / 10.8 s orb |
| **Chain 3: Pure-Stdlib Julia** | `QLDPC/Records/*.lean` | 25/25 | 25/25 (exact BFS girth + comps + orbit match) | **25/25** (verified orbits, zero JSON) | 12–15 s total |
| **Chain 4: Zero-Float Python 3 (`Fraction`)** | `data/*.json` + SHA-256 | 25/25 | 25/25 + 3-way sync + orbit transitivity + row-by-row `--check-paper` | **18/25** (all $d \le 10$ codes) | **8/8** tamper rejections / 0.8 s |

### Lean 4.37.0 Guarantees
- **Zero Mathlib** (`leanprover/lean4:v4.37.0` core only).
- **Zero forbidden escapes**: zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `set_option maxHeartbeats`, `set_option maxRecDepth`, and zero compiler warnings.
- **Standard axioms only**: all **196 audited theorems** in `QLDPC/Audit.lean` pass `#print axioms` depending strictly on `[propext, Classical.choice, Quot.sound]` (including `Code_19_192_12_14.girth_X_ge_8`, `Code_19_192_12_14.girth_Z_ge_8`, **`Code_19_192_12_14.girth_X_eq_8`**, and **`Code_19_192_12_14.girth_Z_eq_8`**).
- **13 Pure-Kernel Exact-Distance-Proved Codes** (`QLDPC/ExactProofs/Exact_05..17.lean`, proving BOTH $d_X = d$ and $d_Z = d$ directly inside Lean's kernel):
  - **11 connected frontier codes ($d \le 8$)**: `[[180,31,8]]`, `[[204,35,8]]`, `[[216,37,8]]`, `[[112,16,8]]`, `[[130,26,6]]`, `[[110,22,6]]`, `[[140,28,6]]`, `[[80,16,6]]`, `[[84,12,7]]`, `[[98,14,7]]`, `[[70,14,5]]`.
  - **2 decomposable 2BGA benchmarks ($d = 4$)**: `[[90,24,4]]`, `[[150,40,4]]`.

---

## Catalogue of All 25 Exact-Certified Strict $w = 6$ CSS Codes

### 15 Connected Strict Weight-6 Frontier Codes (Non-Dominated vs. `qldpc-challenge` + Direct-Sum Closure)

| # | `[[n, k, d]]` | $k d^2 / n$ | Rate $k/n$ | Exact BFS Girth | Comps | Construction | Lean $d$ | Direct-Sum Gain |
|---:|:---:|---:|---:|:---:|:---:|:---|:---:|:---|
| 1 | `[[210, 30, 10]]` | 14.29 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{15}$ (`6x14`) | Struct+Dim+Wit | `+2` vs. `[[196,28,10]]` (`+7.14%`) |
| 2 | `[[154, 22, 9]]` | 11.57 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{11}$ (`6x14`) | Struct+Dim+Wit | **`+10` vs. max DS `k=12` (`+83.33%`)** |
| 3 | `[[182, 26, 9]]` | 11.57 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{13}$ (`6x14`) | Struct+Dim+Wit | **`+10` vs. max DS `k=16` (`+62.50%`)** |
| 4 | `[[168, 24, 9]]` | 11.57 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{12}$ (`6x14`) | Struct+Dim+Wit | **`+8` vs. max DS `k=16` (`+50.00%`)** |
| 5 | `[[180, 31, 8]]` | 11.02 | 0.1722 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{15}$ (`5x12`) | **Exact (Kernel)** | `+1` vs. `[[150,30,8]]` (`+3.33%`) |
| 6 | `[[204, 35, 8]]` | 10.98 | 0.1716 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{17}$ (`5x12`) | **Exact (Kernel)** | `+1` vs. max DS `k=34` (`+2.94%`) |
| 7 | `[[216, 37, 8]]` | 10.96 | 0.1713 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{18}$ (`5x12`) | **Exact (Kernel)** | `+1` vs. max DS `k=36` (`+2.78%`) |
| 8 | `[[112, 16, 8]]` | 9.14 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{8}$ (`6x14`) | **Exact (Kernel)** | `+4` vs. `[[112,12,8]]` (`+33.33%`) |
| 9 | `[[130, 26, 6]]` | 7.20 | 0.2000 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{13}$ (`4x10`) | **Exact (Kernel)** | `+2` vs. `[[120,24,8]]` (`+8.33%`) |
| 10 | `[[110, 22, 6]]` | 7.20 | 0.2000 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{11}$ (`4x10`) | **Exact (Kernel)** | `+2` vs. `[[100,20,7]]` (`+10.00%`) |
| 11 | `[[140, 28, 6]]` | 7.20 | 0.2000 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{14}$ (`4x10`) | **Exact (Kernel)** | `+4` vs. `[[120,24,8]]` (`+16.67%`) |
| 12 | `[[80, 16, 6]]` | 7.20 | 0.2000 | `(4, 4)` | 1 | PairPart $\mathbb{Z}_{8}$ (`4x10`) | **Exact (Kernel)** | `+4` vs. `[[72,12,6]]` (`+33.33%`) |
| 13 | `[[84, 12, 7]]` | 7.00 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{6}$ (`6x14`) | **Exact (Kernel)** | **`+4` vs. `[[70,8,7]]` (`+50.00%`)** |
| 14 | `[[98, 14, 7]]` | 7.00 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{7}$ (`6x14`) | **Exact (Kernel)** | **`+4` vs. `[[90,10,7]]` (`+40.00%`)** |
| 15 | `[[70, 14, 5]]` | 5.00 | 0.2000 | `(6, 4)` | 1 | PairPart $\mathbb{Z}_{7}$ (`4x10`) | **Exact (Kernel)** | `+2` vs. `[[69,12,5]]` (`+16.67%`) |

### 2 Decomposable 2BGA Exact-Distance Lean 4 Benchmarks (Not Frontier Records)

| # | `[[n, k, d]]` | $k d^2 / n$ | Exact BFS Girth | Comps | Decomposition & Direct-Sum Note | Lean $d$ |
|---:|:---:|---:|:---:|:---:|:---|:---:|
| 16 | `[[90, 24, 4]]` | 4.27 | `(6, 6)` | 3 | $3 \times [[30,8,4]]$ (2BGA $C_{45}$); dominated by `2×[[36,14,4]] = [[72,28,4]]` | **Exact (Kernel)** |
| 17 | `[[150, 40, 4]]` | 4.27 | `(6, 6)` | 5 | $5 \times [[30,8,4]]$ (2BGA $C_{75}$); dominated by `3×[[36,14,4]] = [[108,42,4]]` | **Exact (Kernel)** |

### 7 Independently Re-Certified Landmark Parameter Triples + IBM Gross Benchmark

| # | `[[n, k, d]]` | $k d^2 / n$ | Exact BFS Girth | Construction (Group) | CSS Equivalence vs. `qldpc-challenge` | Prior `certs/` | C99 (orb) | Julia |
|---:|:---:|---:|:---:|:---|:---|:---|---:|---:|
| 18 | `[[196, 28, 10]]` | 14.29 | `(6, 6)` | PairPart $\mathbb{Z}_{14}$ (`6x14`) | **CSS perm-inequiv** ($W_8 = 4{,}056{,}976$ vs. $4{,}064{,}480$) | Tropidist | 12 ms | 10 ms |
| 19 | `[[192, 12, 14]]` | 12.25 | **`(8, 8)`** *(Lean `GirthEq8`!)* | Alt. $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_4 \rtimes_3 \mathbb{Z}_{12}$) | CSS perm-equiv (alt. presentation) | `exactA+exactB` | 689 ms | 428 ms |
| 20 | `[[210, 10, 16]]` | 12.19 | `(6, 6)` | 2BGA ($C_{105}$) | **CSS perm-inequiv** ($W_{10} = 167{,}854{,}260$ vs. $167{,}579{,}160$) | Tropidist | 3,286 ms | 4,116 ms |
| 21 | `[[192, 16, 12]]` | 12.00 | `(6, 6)` | Alt. $\mathrm{LP}_{2\times 2}$ ($C_4 \times C_{12}$) | CSS perm-equiv (alt. presentation) | CMS+`drat-trim` | 21 ms | 88 ms |
| 22 | `[[168, 10, 14]]` | 11.67 | `(4, 4)` | Alt. $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_{21} \rtimes_8 \mathbb{Z}_2$) | CSS perm-equiv (alt. presentation) | QEDist | 3,002 ms | 3,372 ms |
| 23 | `[[124, 10, 12]]` | 11.61 | `(6, 6)` | $\mathrm{LP}_{2\times 2}$ ($C_{31}$) | CSS perm-equiv | QEDist | 27 ms | 24 ms |
| 24 | `[[180, 8, 16]]` | 11.38 | `(6, 6)` | 2BGA ($C_3 \times C_{30}$) | CSS perm-equiv | Tropidist | 3,676 ms | 6,517 ms |
| 25 | `[[144, 12, 12]]` | 12.00 | `(6, 6)` | IBM *Nature* 2024 Gross ($C_6 \times C_{12}$) | CSS perm-equiv (canonical ref.) | CMS+`drat-trim` | 32 ms | 20 ms |

*(Here $W_{2m} = \operatorname{tr}((H_{\mathrm{CSS}} H_{\mathrm{CSS}}^\top)^m)$ is the exact integer count of closed walks of length $2m$ starting at check vertices in the combined CSS Tanner graph $H_{\mathrm{CSS}} = [H_X; H_Z]$; local-Clifford equivalence on `[[196,28,10]]` and `[[210,10,16]]` remains open.)*

---

## Independent Reproduction Commands

### 1. Pure-Kernel Lean 4.37.0 Verification (196 Audited Theorems)
```bash
lake build
lake env lean QLDPC/Audit.lean
```

### 2. Strict C99 Exact Alist Prover + 8-Case Negative Tamper Suite
```bash
gcc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_qldpc_alist.c -o /tmp/verify_qldpc_alist
/tmp/verify_qldpc_alist --all alist
/tmp/verify_qldpc_alist --all alist --orbits
python3 python/test_c99_negative.py /tmp/verify_qldpc_alist alist
rm -f /tmp/verify_qldpc_alist
```

### 3. Pure-Stdlib Julia Direct-Lean Verifier (Zero JSON)
```bash
julia --startup-file=no julia/verify_qldpc_lean.jl
```

### 4. Strictly Zero-Float Python 3 Verifier, SHA-256, 3-Way Sync, Row-by-Row Paper Audit & 8-Case Tamper Suite
```bash
python3 python/verify_qldpc_json.py --check-paper paper/Hardware_QLDPC_W6_Lean4.tex
python3 python/test_python_negative.py
```

### 5. Paper & Figures
```bash
python3 paper/generate_figures.py
cd paper && pdflatex Hardware_QLDPC_W6_Lean4.tex && pdflatex Hardware_QLDPC_W6_Lean4.tex
```

---

## Hardware Realizability Note

Strict check weight $w = 6$, girth $\ge 6$ 4-cycle freedom ($22/25$ codes, including exact girth `8` proved in Lean 4 on `[[192,12,14]]`), and Euler bipartite biplanarity edge slack ($|E| / [2(2|V| - 4)] \in [0.67200, 0.75843] < 1.0$ across all 25 codes; $[0.67200, 0.75610]$ across the 23 connected codes) are favorable structural prerequisites for sparse quantum hardware, **not** a physical circuit-level noise threshold simulation (which additionally depends on syndrome-extraction scheduling, hook errors, decoder implementation, and physical noise models).

## License & Citation

Released under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
