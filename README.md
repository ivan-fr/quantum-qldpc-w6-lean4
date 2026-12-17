# Pure-Kernel Lean 4 Certification & Exact Minimum-Distance World Records for Strict Weight-6 CSS Quantum LDPC Codes

**Author:** Ivan Bešević (Independent Researcher) · ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465) · Contact: `b.ivan.fr@gmail.com`

This repository provides a self-contained, **zero-Mathlib, 100% pure-kernel Lean 4.37.0** formalization, **four genuinely decoupled zero-float exact verification chains**, a **three-format bit-for-bit synchronized dataset**, and a **publication-grade 10-page AMS LaTeX paper** certifying **25 strict stabilizer check weight $w = 6$ CSS quantum LDPC codes** on $n \in [70, 216]$ physical qubits:

- **17 strictly new, mutually non-dominated world-record $w = 6$ CSS qLDPC codes** strictly entering or dominating the December 17, 2026 global CSS $w \le 6$ Pareto frontier (`[[210,30,10]]`, `[[154,22,9]]`, `[[168,24,9]]`, `[[182,26,9]]`, `[[180,31,8]]`, `[[204,35,8]]`, `[[216,37,8]]`, `[[112,16,8]]`, `[[130,26,6]]`, `[[110,22,6]]`, `[[140,28,6]]`, `[[80,16,6]]`, `[[84,12,7]]`, `[[98,14,7]]`, `[[70,14,5]]`, `[[90,24,4]]`, `[[150,40,4]]`).
- **7 first-exact-distance-certified landmark $w = 6$ frontier codes** (previously listed solely as uncertified `upper_bound` estimates in `unitaryfoundation/qldpc-challenge`), including three new $(3,6)$-regular abelian and non-abelian $\mathrm{LP}_{2\times 2}$ lifts (`[[192,12,14]]`, `[[192,16,12]]`, `[[168,10,14]]`) plus `[[196,28,10]]`, `[[210,10,16]]`, `[[124,10,12]]`, and `[[180,8,16]]`.
- **1 canonical reference benchmark**: IBM's *Nature* 2024 Gross code `[[144,12,12]]` (exact-certified in **32 ms** in C99 and **20 ms** in Julia).

---

## Formal Verification Coverage Matrix

Every code is archived in three bit-for-bit synchronized formats (`data/*.json` $\equiv$ `alist/*_h{x,z}.alist` $\equiv$ `QLDPC/Records/Code_*.lean`) with SHA-256 manifests and verified independently by four zero-float chains with **zero shared JSON bottleneck**:

| Verification Chain | Direct Input Format | Codes | Structural + Exact $k$ + Witnesses | Exact Minimum Distance $(d_X, d_Z)$ | Runtime |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Chain 1: Pure-Kernel Lean 4.37.0** | `QLDPC/Records/*.lean` | 25/25 | 25/25 (incl. 22 girth-6 theorems) | **13/25** (all $d \le 8$ new records, both $d_X$ & $d_Z$) | `lake build` |
| **Chain 2: Strict C99 (`-Werror`)** | `alist/*_h{x,z}.alist` | 25/25 | 25/25 | **25/25** (22 zero-symmetry + 3 self-verified aut) | 10.8 s (orb) / 15.5 s (def) |
| **Chain 3: Pure-Stdlib Julia** | `QLDPC/Records/*.lean` | 25/25 | 25/25 | **25/25** (verified orbits, zero JSON) | 14.9 s total |
| **Chain 4: Python 3 Stdlib** | `data/*.json` + SHA-256 | 25/25 | 25/25 + 3-way sync + `--check-paper` | **18/25** (all $d \le 10$ codes) | 0.92 s total |

### Lean 4.37.0 Guarantees
- **Zero Mathlib** (`leanprover/lean4:v4.37.0` core only).
- **Zero forbidden escapes**: zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `set_option maxHeartbeats`, `set_option maxRecDepth`, and zero compiler warnings.
- **Standard axioms only**: all **192 audited theorems** in `QLDPC/Audit.lean` pass `#print axioms` depending strictly on `[propext, Classical.choice, Quot.sound]`.
- **13 Pure-Kernel Exact-Distance-Proved World Records** (`QLDPC/ExactProofs/Exact_05..17.lean`, proving BOTH $d_X = d$ and $d_Z = d$ directly inside Lean's kernel):
  `[[180,31,8]]`, `[[204,35,8]]`, `[[216,37,8]]`, `[[112,16,8]]`, `[[130,26,6]]`, `[[110,22,6]]`, `[[140,28,6]]`, `[[80,16,6]]`, `[[84,12,7]]`, `[[98,14,7]]`, `[[70,14,5]]`, `[[90,24,4]]`, and `[[150,40,4]]`.

---

## Catalogue of All 25 Exact-Certified Strict $w = 6$ CSS Codes

### 17 Strictly New Weight-6 World Records

| # | `[[n, k, d]]` | $k d^2 / n$ | Rate $k/n$ | Girth $(g_X, g_Z)$ | Construction | Lean $d$ | C99 (orb / nosym) |
|---:|:---:|---:|---:|:---:|:---|:---:|:---:|
| 1 | `[[210, 30, 10]]` | 14.29 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{15}$ (`6x14`) | Struct+Dim+Wit | 9 ms / 157 ms |
| 2 | `[[154, 22, 9]]` | 11.57 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{11}$ (`6x14`) | Struct+Dim+Wit | 4 ms / 40 ms |
| 3 | `[[182, 26, 9]]` | 11.57 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{13}$ (`6x14`) | Struct+Dim+Wit | 3 ms / 43 ms |
| 4 | `[[168, 24, 9]]` | 11.57 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{12}$ (`6x14`) | Struct+Dim+Wit | 4 ms / 43 ms |
| 5 | `[[180, 31, 8]]` | 11.02 | 0.1722 | `(6, 6)` | PairPart $\mathbb{Z}_{15}$ (`5x12`) | **Exact (Kernel)** | <1 ms / 12 ms |
| 6 | `[[204, 35, 8]]` | 10.98 | 0.1716 | `(6, 6)` | PairPart $\mathbb{Z}_{17}$ (`5x12`) | **Exact (Kernel)** | <1 ms / 13 ms |
| 7 | `[[216, 37, 8]]` | 10.96 | 0.1713 | `(6, 6)` | PairPart $\mathbb{Z}_{18}$ (`5x12`) | **Exact (Kernel)** | <1 ms / 17 ms |
| 8 | `[[112, 16, 8]]` | 9.14 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{8}$ (`6x14`) | **Exact (Kernel)** | <1 ms / 9 ms |
| 9 | `[[130, 26, 6]]` | 7.20 | 0.2000 | `(6, 6)` | PairPart $\mathbb{Z}_{13}$ (`4x10`) | **Exact (Kernel)** | <1 ms / 1 ms |
| 10 | `[[110, 22, 6]]` | 7.20 | 0.2000 | `(6, 6)` | PairPart $\mathbb{Z}_{11}$ (`4x10`) | **Exact (Kernel)** | <1 ms / <1 ms |
| 11 | `[[140, 28, 6]]` | 7.20 | 0.2000 | `(6, 6)` | PairPart $\mathbb{Z}_{14}$ (`4x10`) | **Exact (Kernel)** | <1 ms / 2 ms |
| 12 | `[[80, 16, 6]]` | 7.20 | 0.2000 | `(4, 4)` | PairPart $\mathbb{Z}_{8}$ (`4x10`) | **Exact (Kernel)** | <1 ms / <1 ms |
| 13 | `[[84, 12, 7]]` | 7.00 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{6}$ (`6x14`) | **Exact (Kernel)** | <1 ms / 2 ms |
| 14 | `[[98, 14, 7]]` | 7.00 | 0.1429 | `(6, 6)` | PairPart $\mathbb{Z}_{7}$ (`6x14`) | **Exact (Kernel)** | <1 ms / 2 ms |
| 15 | `[[70, 14, 5]]` | 5.00 | 0.2000 | `(6, 4)` | PairPart $\mathbb{Z}_{7}$ (`4x10`) | **Exact (Kernel)** | <1 ms / <1 ms |
| 16 | `[[90, 24, 4]]` | 4.27 | 0.2667 | `(6, 6)` | 2BGA $C_{45}$ (`(3,6)`-regular) | **Exact (Kernel)** | <1 ms / <1 ms |
| 17 | `[[150, 40, 4]]` | 4.27 | 0.2667 | `(6, 6)` | 2BGA $C_{75}$ (`(3,6)`-regular) | **Exact (Kernel)** | <1 ms / <1 ms |

### 7 First-Exact-Distance-Certified Landmark Codes + IBM Gross Benchmark

| # | `[[n, k, d]]` | $k d^2 / n$ | Girth $(g_X, g_Z)$ | Construction | Orbits | C99 (orb) | Julia (direct-Lean) |
|---:|:---:|---:|:---:|:---|---:|---:|---:|
| 18 | `[[196, 28, 10]]` | 14.29 | `(6, 6)` | PairPart $\mathbb{Z}_{14}$ (`6x14`) | 14 | 12 ms | 10 ms |
| 19 | `[[192, 12, 14]]` | 12.25 | `(6, 6)` | New non-abelian $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_4 \rtimes_3 \mathbb{Z}_{12}$) | 32 | 689 ms | 579 ms |
| 20 | `[[210, 10, 16]]` | 12.19 | `(6, 6)` | 2BGA ($C_{105}$) | 2 | 3,286 ms | 4,116 ms |
| 21 | `[[192, 16, 12]]` | 12.00 | `(6, 6)` | New `(3,6)`-regular $\mathrm{LP}_{2\times 2}$ ($C_4 \times C_{12}$) | 4 | 21 ms | 88 ms |
| 22 | `[[168, 10, 14]]` | 11.67 | `(4, 4)` | New non-abelian $\mathrm{LP}_{2\times 2}$ ($\mathbb{Z}_{21} \rtimes_8 \mathbb{Z}_2$) | 168 | 3,002 ms | 3,372 ms |
| 23 | `[[124, 10, 12]]` | 11.61 | `(6, 6)` | $\mathrm{LP}_{2\times 2}$ ($C_{31}$) | 4 | 27 ms | 24 ms |
| 24 | `[[180, 8, 16]]` | 11.38 | `(6, 6)` | 2BGA ($C_3 \times C_{30}$) | 2 | 3,676 ms | 6,517 ms |
| 25 | `[[144, 12, 12]]` | 12.00 | `(6, 6)` | IBM *Nature* 2024 Gross code ($C_6 \times C_{12}$) | 2 | 32 ms | 20 ms |

---

## Independent Reproduction Commands

### 1. Pure-Kernel Lean 4.37.0 Verification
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
julia julia/verify_qldpc_lean.jl
```

### 4. Python 3 Stdlib Verifier, SHA-256, 3-Way Sync & Paper Audit
```bash
python3 python/verify_qldpc_json.py --check-paper paper/Hardware_QLDPC_W6_Lean4.tex
```

### 5. Paper & Figures
```bash
python3 paper/generate_figures.py
cd paper && pdflatex Hardware_QLDPC_W6_Lean4.tex && pdflatex Hardware_QLDPC_W6_Lean4.tex
```

---

## Hardware Realizability Note

Strict check weight $w = 6$, girth-$6$ 4-cycle freedom ($22/25$ codes), and Euler bipartite biplanarity edge slack ($|E| / [2(2|V| - 4)] \in [0.68, 0.76] < 1.0$ across all 25 codes) are favorable structural prerequisites for sparse quantum hardware, **not** a physical circuit-level noise threshold simulation (which additionally depends on syndrome-extraction scheduling, hook errors, decoder implementation, and physical noise models).

## License & Citation

Released under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
