/-
  QLDPC.ExactProofs.Exact_08_112_16_8
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[112, 16, 8]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: PairPart over Z_8)

  Proves BOTH:
    - Exact X-distance: `d_X = 8` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 8` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_08_112_16_8

namespace QLDPC.ExactProofs.Exact_08_112_16_8

open QLDPC
open QLDPC.Records.Code_08_112_16_8

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8], [17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24], [33, 34, 35, 36, 37, 38, 39, 32, 41, 42, 43, 44, 45, 46, 47, 40], [49, 50, 51, 52, 53, 54, 55, 48, 57, 58, 59, 60, 61, 62, 63, 56], [65, 66, 67, 68, 69, 70, 71, 64, 73, 74, 75, 76, 77, 78, 79, 72], [81, 82, 83, 84, 85, 86, 87, 80, 89, 90, 91, 92, 93, 94, 95, 88], [97, 98, 99, 100, 101, 102, 103, 96, 105, 106, 107, 108, 109, 110, 111, 104]], [[7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14], [23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30], [39, 32, 33, 34, 35, 36, 37, 38, 47, 40, 41, 42, 43, 44, 45, 46], [55, 48, 49, 50, 51, 52, 53, 54, 63, 56, 57, 58, 59, 60, 61, 62], [71, 64, 65, 66, 67, 68, 69, 70, 79, 72, 73, 74, 75, 76, 77, 78], [87, 80, 81, 82, 83, 84, 85, 86, 95, 88, 89, 90, 91, 92, 93, 94], [103, 96, 97, 98, 99, 100, 101, 102, 111, 104, 105, 106, 107, 108, 109, 110]])
]

def wordChunks : List (List (List Nat)) := [[[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[0, 14, 16], [1, 15, 17], [2, 8, 18], [3, 9, 19], [4, 10, 20], [5, 11, 21], [6, 12, 22], [7, 13, 23], [5, 24], [6, 25], [7, 26], [0, 27], [1, 28], [2, 29], [3, 30], [4, 31]], [[1, 8], [2, 9], [3, 10], [4, 11], [5, 12], [6, 13], [7, 14], [0, 15], [3, 8, 16], [4, 9, 17], [5, 10, 18], [6, 11, 19], [7, 12, 20], [0, 13, 21], [1, 14, 22], [2, 15, 23]], [[21, 28, 32], [22, 29, 33], [23, 30, 34], [16, 31, 35], [17, 24, 36], [18, 25, 37], [19, 26, 38], [20, 27, 39], [4, 28, 40], [5, 29, 41], [6, 30, 42], [7, 31, 43], [0, 24, 44], [1, 25, 45], [2, 26, 46], [3, 27, 47]], [[0, 26, 32], [1, 27, 33], [2, 28, 34], [3, 29, 35], [4, 30, 36], [5, 31, 37], [6, 24, 38], [7, 25, 39], [12, 18, 40], [13, 19, 41], [14, 20, 42], [15, 21, 43], [8, 22, 44], [9, 23, 45], [10, 16, 46], [11, 17, 47]], [[9, 33, 40], [10, 34, 41], [11, 35, 42], [12, 36, 43], [13, 37, 44], [14, 38, 45], [15, 39, 46], [8, 32, 47], [23, 32], [16, 33], [17, 34], [18, 35], [19, 36], [20, 37], [21, 38], [22, 39]], [[39, 40], [32, 41], [33, 42], [34, 43], [35, 44], [36, 45], [37, 46], [38, 47], [8, 40], [9, 41], [10, 42], [11, 43], [12, 44], [13, 45], [14, 46], [15, 47]], [[24, 32, 40], [25, 33, 41], [26, 34, 42], [27, 35, 43], [28, 36, 44], [29, 37, 45], [30, 38, 46], [31, 39, 47], [16, 24], [17, 25], [18, 26], [19, 27], [20, 28], [21, 29], [22, 30], [23, 31]]]

def colXChunks : List (List (List Nat)) := [[[3, 8], [4, 9], [5, 10], [6, 11], [7, 12], [0, 13], [1, 14], [2, 15], [0, 19], [1, 20], [2, 21], [3, 22], [4, 23], [5, 16], [6, 17], [7, 18]], [[5, 8, 23], [6, 9, 16], [7, 10, 17], [0, 11, 18], [1, 12, 19], [2, 13, 20], [3, 14, 21], [4, 15, 22], [10, 28], [11, 29], [12, 30], [13, 31], [14, 24], [15, 25], [8, 26], [9, 27]], [[0, 23, 27], [1, 16, 28], [2, 17, 29], [3, 18, 30], [4, 19, 31], [5, 20, 24], [6, 21, 25], [7, 22, 26], [0, 12, 38], [1, 13, 39], [2, 14, 32], [3, 15, 33], [4, 8, 34], [5, 9, 35], [6, 10, 36], [7, 11, 37]], [[25, 34], [26, 35], [27, 36], [28, 37], [29, 38], [30, 39], [31, 32], [24, 33], [12, 24, 34], [13, 25, 35], [14, 26, 36], [15, 27, 37], [8, 28, 38], [9, 29, 39], [10, 30, 32], [11, 31, 33]], [[16, 40], [17, 41], [18, 42], [19, 43], [20, 44], [21, 45], [22, 46], [23, 47], [17, 27, 47], [18, 28, 40], [19, 29, 41], [20, 30, 42], [21, 31, 43], [22, 24, 44], [23, 25, 45], [16, 26, 46]], [[16, 24, 47], [17, 25, 40], [18, 26, 41], [19, 27, 42], [20, 28, 43], [21, 29, 44], [22, 30, 45], [23, 31, 46], [38, 47], [39, 40], [32, 41], [33, 42], [34, 43], [35, 44], [36, 45], [37, 46]], [[0, 34, 40], [1, 35, 41], [2, 36, 42], [3, 37, 43], [4, 38, 44], [5, 39, 45], [6, 32, 46], [7, 33, 47], [8, 32, 40], [9, 33, 41], [10, 34, 42], [11, 35, 43], [12, 36, 44], [13, 37, 45], [14, 38, 46], [15, 39, 47]]]

private theorem check_sparse_Z : checkSparseMatch n 3 hz hzSupps colZChunks = true := by decide

private theorem check_sparse_X : checkSparseMatch n 3 hx hxSupps colXChunks = true := by decide

private theorem check_orbits_X : checkOrbitDecomposition n hx hz autGens orbits wordChunks = true := by decide

private theorem check_orbits_Z : checkOrbitDecomposition n hz hx autGens orbits wordChunks = true := by decide

private theorem check_dfs_X : checkConnectedDFSOrbits dX 3 lz hzSupps colZChunks orbits = true := by decide

private theorem check_dfs_Z : checkConnectedDFSOrbits dZ 3 lx hxSupps colXChunks orbits = true := by decide

private theorem orth_zx : ∀ rz ∈ hz, ∀ rx ∈ hx, dotF2 n rz rx = false :=
  fun rz hrz rx hrx => by rw [dotF2_comm]; exact css_orthogonal rx hrx rz hrz

/-- **Pure-Kernel Exact X-Distance Lower Bound**: every nontrivial X-logical has weight `>= 8`. -/
theorem dist_X_ge : ∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u :=
  connectedLowerBound_of_parts
    (allBounded_of_validSupports check_vx)
    (allBounded_of_validSupports check_vz)
    css_orthogonal
    (orth_xlz_of_symplecticSparse check_vx check_symp)
    check_dual
    check_sparse_Z
    check_orbits_X
    check_dfs_X

/-- **Pure-Kernel Exact Z-Distance Lower Bound**: every nontrivial Z-logical has weight `>= 8`. -/
theorem dist_Z_ge : ∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u :=
  connectedLowerBound_of_parts
    (allBounded_of_validSupports check_vz)
    (allBounded_of_validSupports check_vx)
    orth_zx
    (orth_zlx_of_symplecticSparse check_vz check_symp)
    check_dualZ_side
    check_sparse_X
    check_orbits_Z
    check_dfs_Z

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[112, 16, 8]]`**:
    Proves BOTH `d_X = 8` AND `d_Z = 8` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_08_112_16_8
