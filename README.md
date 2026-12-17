# Pure-Kernel Lean 4 Certification & Exact-Distance Strict Weight-6 CSS Quantum LDPC Codes (v1.1.0)

**Author:** Ivan Bešević (Independent Researcher) · ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465) · Contact: `b.ivan.fr@gmail.com`

This repository provides a self-contained, **zero-Mathlib, 100% pure-kernel Lean 4.37.0** formalization, **four genuinely decoupled zero-float exact verification chains** (with **14 automated adversarial tamper tests** across C99 and Python), a **three-format bit-for-bit synchronized dataset**, and an **AMS LaTeX paper** certifying **25 strict stabilizer check weight $w = 6$ CSS quantum LDPC codes** on $n \in [70, 216]$ physical qubits:

- **15 connected strict $w = 6$ CSS frontier codes** strictly non-dominated against the live December 17, 2026 [`unitaryfoundation/qldpc-challenge`](https://github.com/unitaryfoundation/qldpc-challenge) database (`ddfbca85fb8b`, 1,675 CSS $w \le 6$ codes) **and its entire direct-sum closure** (`[[210,30,10]]`, `[[154,22,9]]`, `[[168,24,9]]`, `[[182,26,9]]`, `[[180,31,8]]`, `[[204,35,8]]`, `[[216,37,8]]`, `[[112,16,8]]`, `[[130,26,6]]`, `[[110,22,6]]`, `[[140,28,6]]`, `[[80,16,6]]`, `[[84,12,7]]`, `[[98,14,7]]`, `[[70,14,5]]`). Every one of these 15 codes is verified single-component connected (indecomposable) and strictly exceeds the maximum achievable direct-sum $k$ in `qldpc-challenge` for $n' \le n, d' \ge d, w' \le 6$ by $+1$ to $+10$ logical qubits. *(Note on `[[210,30,10]]` vs. IBM Gross `[[144,12,12]]`: `+19.05%` higher $kd^2/n$ at `14.29` vs. `12.00` and $2.5\times$ logical capacity, but lower distance $10 < 12$, so no general physical superiority is claimed.)*
- **2 decomposable 2BGA exact-distance Lean 4 benchmarks**: `[[90,24,4]]` ($3 \times [[30,8,4]]$, 3 connected components) and `[[150,40,4]]` ($5 \times [[30,8,4]]$, 5 connected components). These are **not** frontier records: direct sums of the December 12, 2026 `qldpc-challenge` code `[[36,14,4]]` (such as `[[72,28,4]]`, `[[90,34,4]]`, `[[108,42,4]]`, and `[[144,56,4]]`) strictly dominate them. They are retained as fast pure-kernel Lean 4 exact-distance verification benchmarks (18 proof-tree nodes each).
- **7 independently re-certified landmark $w = 6$ parameter triples** (`[[196,28,10]]`, `[[192,12,14]]`, `[[210,10,16]]`, `[[192,16,12]]`, `[[168,10,14]]`, `[[124,10,12]]`, `[[180,8,16]]`), all of which already carry prior `d_exact: true` certificates in `unitaryfoundation/qldpc-challenge/certs/` (via Tropidist, `exactA+exactB`, CryptoMiniSat/Kissat+`drat-trim`, or QEDist; among the 103 live $36 \le n \le 216, d \ge 4$ CSS $w \le 6$ Pareto triples in `qldpc-challenge`, `81/103` carry exact `certs/` certificates: 40 proof logs, 39 solver certs, 2 formal proofs). Our contribution here is (i) independent multi-language re-certification + Lean 4 structural/quotient-dimension formalization, and (ii) explicit novel $(3,6)$-regular $\mathrm{LP}_{2\times 2}$ constructions—highlighted by our **non-abelian $\mathbb{Z}_4 \rtimes_3 \mathbb{Z}_{12}$ `[[192,12,14]]` code with exact Tanner girth `g_X = g_Z = 8` formally proved inside Lean 4.37.0's pure kernel** (`GirthGe8`, zero 4-cycles and zero 6-cycles; we note transparently that permutation-equivalence to `qldpc-challenge`'s `2BGA` `[[192,12,14]]`—which also has BFS girth `(8,8)`—is not claimed unless tested).
- **1 canonical reference benchmark**: IBM's *Nature* 2024 Gross code `[[144,12,12]]` (prior `certs/144-12-12.json` CryptoMiniSat+`drat-trim` proof log; independently exact-certified in **32 ms** in C99 and **20 ms** in Julia).

---

## Formal Verification Coverage Matrix

Every code is archived in three bit-for-bit synchronized formats (`data/*.json` $\equiv$ `alist/*_h{x,z}.alist` $\equiv$ `QLDPC/Records/Code_*.lean`) with SHA-256 manifests and verified independently by four zero-float chains with **zero shared JSON bottleneck**:

| Verification Chain | Direct Input Format | Codes | Structural + Exact $k$ + BFS Girth + Witnesses | Exact Minimum Distance $(d_X, d_Z)$ | Tamper Suite / Runtime |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Chain 1: Pure-Kernel Lean 4.37.0** | `QLDPC/Records/*.lean` | 25/25 | 25/25 (incl. 22 `girth >= 6` + **`[[192,12,14]]` `girth >= 8`**) | **13/25** (11 connected $d \le 8$ + 2 decomposable $d = 4$) | `lake build` (**194** audited thms) |
| **Chain 2: Strict C99 (`-Werror`)** | `alist/*_h{x,z}.alist` | 25/25 | 25/25 (exact BFS girth + connected components) | **25/25** (22 zero-sym + 3 self-verified aut) | **8/8** tamper rejections / 10.8 s orb |
| **Chain 3: Pure-Stdlib Julia** | `QLDPC/Records/*.lean` | 25/25 | 25/25 (exact BFS girth + comps + orbit match) | **25/25** (verified orbits, zero JSON) | 12–15 s total |
| **Chain 4: Python 3 Stdlib** | `data/*.json` + SHA-256 | 25/25 | 25/25 + 3-way sync + orbit transitivity + `--check-paper` | **18/25** (all $d \le 10$ codes) | **6/6** tamper rejections / 0.84 s |

### Lean 4.37.0 Guarantees
- **Zero Mathlib** (`leanprover/lean4:v4.37.0` core only).
- **Zero forbidden escapes**: zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `set_option maxHeartbeats`, `set_option maxRecDepth`, and zero compiler warnings.
- **Standard axioms only**: all **194 audited theorems** in `QLDPC/Audit.lean` pass `#print axioms` depending strictly on `[propext, Classical.choice, Quot.sound]` (including `Code_19_192_12_14.girth_X_ge_8` and `Code_19_192_12_14.girth_Z_ge_8`).
- **13 Pure-Kernel Exact-Distance-Proved Codes** (`QLDPC/ExactProofs/Exact_05..17.lean`, proving BOTH $d_X = d$ and $d_Z = d$ directly inside Lean's kernel):
  - **11 connected frontier codes ($d \le 8$)**: `[[180,31,8]]`, `[[204,35,8]]`, `[[216,37,8]]`, `[[112,16,8]]`, `[[130,26,6]]`, `[[110,22,6]]`, `[[140,28,6]]`, `[[80,16,6]]`, `[[84,12,7]]`, `[[98,14,7]]`, `[[70,14,5]]`.
  - **2 decomposable 2BGA benchmarks ($d = 4$)**: `[[90,24,4]]`, `[[150,40,4]]`.

---

## Catalogue of All 25 Exact-Certified Strict $w = 6$ CSS Codes

### 15 Connected Strict Weight-6 Frontier Codes (Non-Dominated vs. `qldpc-challenge` + Direct-Sum Closure)

| # | `[[n, k, d]]` | $k d^2 / n$ | Rate $k/n$ | Exact BFS Girth | Comps | Construction | Lean $d$ | C99 (orb / nosym) |
|---:|:---:|---:|---:|:---:|:---:|:---|:---:|:---:|
| 1 | `[[210, 30, 10]]` | 14.29 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{15}$ (`6x14`) | Struct+Dim+Wit | 9 ms / 157 ms |
| 2 | `[[154, 22, 9]]` | 11.57 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{11}$ (`6x14`) | Struct+Dim+Wit | 4 ms / 40 ms |
| 3 | `[[182, 26, 9]]` | 11.57 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{13}$ (`6x14`) | Struct+Dim+Wit | 3 ms / 43 ms |
| 4 | `[[168, 24, 9]]` | 11.57 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{12}$ (`6x14`) | Struct+Dim+Wit | 4 ms / 43 ms |
| 5 | `[[180, 31, 8]]` | 11.02 | 0.1722 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{15}$ (`5x12`) | **Exact (Kernel)** | <1 ms / 12 ms |
| 6 | `[[204, 35, 8]]` | 10.98 | 0.1716 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{17}$ (`5x12`) | **Exact (Kernel)** | <1 ms / 13 ms |
| 7 | `[[216, 37, 8]]` | 10.96 | 0.1713 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{18}$ (`5x12`) | **Exact (Kernel)** | <1 ms / 17 ms |
| 8 | `[[112, 16, 8]]` | 9.14 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{8}$ (`6x14`) | **Exact (Kernel)** | <1 ms / 9 ms |
| 9 | `[[130, 26, 6]]` | 7.20 | 0.2000 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{13}$ (`4x10`) | **Exact (Kernel)** | <1 ms / 1 ms |
| 10 | `[[110, 22, 6]]` | 7.20 | 0.2000 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{11}$ (`4x10`) | **Exact (Kernel)** | <1 ms / <1 ms |
| 11 | `[[140, 28, 6]]` | 7.20 | 0.2000 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{14}$ (`4x10`) | **Exact (Kernel)** | <1 ms / 2 ms |
| 12 | `[[80, 16, 6]]` | 7.20 | 0.2000 | `(4, 4)` | 1 | PairPart $\mathbb{Z}_{8}$ (`4x10`) | **Exact (Kernel)** | <1 ms / <1 ms |
| 13 | `[[84, 12, 7]]` | 7.00 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{6}$ (`6x14`) | **Exact (Kernel)** | <1 ms / 2 ms |
| 14 | `[[98, 14, 7]]` | 7.00 | 0.1429 | `(6, 6)` | 1 | PairPart $\mathbb{Z}_{7}$ (`6x14`) | **Exact (Kernel)** | <1 ms / 2 ms |
| 15 | `[[70, 14, 5]]` | 5.00 | 0.2000 | `(6, 4)` | 1 | PairPart $\mathbb{Z}_{7}$ (`4x10`) | **Exact (Kernel)** | <1 ms / <1 ms |

### 2 Decomposable 2BGA Exact-Distance Lean 4 Benchmarks (Not Frontier Records)

| # | `[[n, k, d]]` | $k d^2 / n$ | Exact BFS Girth | Comps | Decomposition & Direct-Sum Note | Lean $d$ |
|---:|:---:|---:|:---:|:---:|:---|:---:|
| 16 | `[[90, 24, 4]]` | 4.27 | `(6, 6)` | 3 | $3 \times [[30,8,4]]$ (2BGA $C_{45}$); dominated by `2×[[36,14,4]] = [[72,28,4]]` | **Exact (Kernel)** |
| 17 | `[[150, 40, 4]]` | 4.27 | `(6, 6)` | 5 | $5 \times [[30,8,4]]$ (2BGA $C_{75}$); dominated by `3×[[36,14,4]] = [[108,42,4]]` | **Exact (Kernel)** |

### 7 Independently Re-Certified Landmark Parameter Triples + IBM Gross Benchmark

| # | `[[n, k, d]]` | $k d^2 / n$ | Exact BFS Girth | Construction (Group) | Prior `qldpc-challenge/certs/` | C99 (orb) | Julia |
|---:|:---:|---:|:---:|:---|:---|---:|---:|
| 18 | `[[196, 28, 10]]` | 14.29 | `(6, 6)` | PairPart $\mathbb{Z}_{14}$ (`6x14`) | Tropidist (`solver`) | 12 ms | 10 ms |
| 19 | `[[192, 12, 14]]` | 12.25 | **`(8, 8)`** *(Lean `GirthGe8`!)* | Novel non-abelian $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_4 \rtimes_3 \mathbb{Z}_{12}$) | `exactA+exactB` (`solver`, 2BGA) | 689 ms | 428 ms |
| 20 | `[[210, 10, 16]]` | 12.19 | `(6, 6)` | 2BGA ($C_{105}$) | Tropidist (`solver`) | 3,286 ms | 4,116 ms |
| 21 | `[[192, 16, 12]]` | 12.00 | `(6, 6)` | Novel `(3,6)`-reg. $\mathrm{LP}_{2\times 2}$ ($C_4 \times C_{12}$) | CryptoMiniSat+`drat-trim` (`proof_log`) | 21 ms | 88 ms |
| 22 | `[[168, 10, 14]]` | 11.67 | `(4, 4)` | Novel non-abelian $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_{21} \rtimes_8 \mathbb{Z}_2$) | QEDist (`solver`, CLP) | 3,002 ms | 3,372 ms |
| 23 | `[[124, 10, 12]]` | 11.61 | `(6, 6)` | $\mathrm{LP}_{2\times 2}$ ($C_{31}$) | QEDist (`solver`, $\mathrm{LP}_{2\times 2}$) | 27 ms | 24 ms |
| 24 | `[[180, 8, 16]]` | 11.38 | `(6, 6)` | 2BGA ($C_3 \times C_{30}$) | Tropidist (`solver`) | 3,676 ms | 6,517 ms |
| 25 | `[[144, 12, 12]]` | 12.00 | `(6, 6)` | IBM *Nature* 2024 Gross ($C_6 \times C_{12}$) | CryptoMiniSat+`drat-trim` (`proof_log`) | 32 ms | 20 ms |

---

## Independent Reproduction Commands

### 1. Pure-Kernel Lean 4.37.0 Verification (194 Audited Theorems)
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

### 4. Python 3 Stdlib Verifier, SHA-256, 3-Way Sync, Paper Audit & 6-Case Tamper Suite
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

Strict check weight $w = 6$, girth $\ge 6$ 4-cycle freedom ($22/25$ codes, including exact girth `8` on `[[192,12,14]]`), and Euler bipartite biplanarity edge slack ($|E| / [2(2|V| - 4)] \in [0.672, 0.75843] < 1.0$ across all 25 codes; $[0.672, 0.75610]$ across the 23 connected codes) are favorable structural prerequisites for sparse quantum hardware, **not** a physical circuit-level noise threshold simulation (which additionally depends on syndrome-extraction scheduling, hook errors, decoder implementation, and physical noise models).

## License & Citation

Released under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
