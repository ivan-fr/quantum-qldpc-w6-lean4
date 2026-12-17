/-
  QLDPC.ExactProofs.Exact_16_90_24_4
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[90, 24, 4]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: 2BGA over C45)

  Proves BOTH:
    - Exact X-distance: `d_X = 4` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 4` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_16_90_24_4

namespace QLDPC.ExactProofs.Exact_16_90_24_4

open QLDPC
open QLDPC.Records.Code_16_90_24_4

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 0, 46, 47, 48], [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80], [81, 82, 83, 84, 85, 86, 87, 88, 89, 45]], [[44, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 89, 45, 46], [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62], [63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78], [79, 80, 81, 82, 83, 84, 85, 86, 87, 88]]),
  ([[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [39, 40, 41, 42, 43, 44, 0, 1, 2, 3, 4, 5, 6, 52, 53, 54], [55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70], [71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86], [87, 88, 89, 45, 46, 47, 48, 49, 50, 51]], [[38, 39, 40, 41, 42, 43, 44, 0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 83, 84, 85], [86, 87, 88, 89, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], [57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72], [73, 74, 75, 76, 77, 78, 79, 80, 81, 82]])
]

def wordChunks : List (List (List Nat)) := [[[], [1, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0]], [[1, 1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 0], [1, 1]], [[1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0], [1, 0], [1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [1, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0]], [[1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 0, 0, 0, 0, 0, 0]], [[1, 1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 0], [1, 1], [1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0]], [[1, 0, 0, 0], [1, 0, 0], [1, 0], [1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[0, 21, 39], [1, 22, 40], [2, 23, 41], [3, 24, 42], [4, 25, 43], [5, 26, 44], [0, 6, 27], [1, 7, 28], [2, 8, 29], [3, 9, 30], [4, 10, 31], [5, 11, 32], [6, 12, 33], [7, 13, 34], [8, 14, 35], [9, 15, 36]], [[10, 16, 37], [11, 17, 38], [12, 18, 39], [13, 19, 40], [14, 20, 41], [15, 21, 42], [16, 22, 43], [17, 23, 44], [0, 18, 24], [1, 19, 25], [2, 20, 26], [3, 21, 27], [4, 22, 28], [5, 23, 29], [6, 24, 30], [7, 25, 31]], [[8, 26, 32], [9, 27, 33], [10, 28, 34], [11, 29, 35], [12, 30, 36], [13, 31, 37], [14, 32, 38], [15, 33, 39], [16, 34, 40], [17, 35, 41], [18, 36, 42], [19, 37, 43], [20, 38, 44], [0, 33, 42], [1, 34, 43], [2, 35, 44]], [[0, 3, 36], [1, 4, 37], [2, 5, 38], [3, 6, 39], [4, 7, 40], [5, 8, 41], [6, 9, 42], [7, 10, 43], [8, 11, 44], [0, 9, 12], [1, 10, 13], [2, 11, 14], [3, 12, 15], [4, 13, 16], [5, 14, 17], [6, 15, 18]], [[7, 16, 19], [8, 17, 20], [9, 18, 21], [10, 19, 22], [11, 20, 23], [12, 21, 24], [13, 22, 25], [14, 23, 26], [15, 24, 27], [16, 25, 28], [17, 26, 29], [18, 27, 30], [19, 28, 31], [20, 29, 32], [21, 30, 33], [22, 31, 34]], [[23, 32, 35], [24, 33, 36], [25, 34, 37], [26, 35, 38], [27, 36, 39], [28, 37, 40], [29, 38, 41], [30, 39, 42], [31, 40, 43], [32, 41, 44]]]

def colXChunks : List (List (List Nat)) := [[[0, 3, 12], [1, 4, 13], [2, 5, 14], [3, 6, 15], [4, 7, 16], [5, 8, 17], [6, 9, 18], [7, 10, 19], [8, 11, 20], [9, 12, 21], [10, 13, 22], [11, 14, 23], [12, 15, 24], [13, 16, 25], [14, 17, 26], [15, 18, 27]], [[16, 19, 28], [17, 20, 29], [18, 21, 30], [19, 22, 31], [20, 23, 32], [21, 24, 33], [22, 25, 34], [23, 26, 35], [24, 27, 36], [25, 28, 37], [26, 29, 38], [27, 30, 39], [28, 31, 40], [29, 32, 41], [30, 33, 42], [31, 34, 43]], [[32, 35, 44], [0, 33, 36], [1, 34, 37], [2, 35, 38], [3, 36, 39], [4, 37, 40], [5, 38, 41], [6, 39, 42], [7, 40, 43], [8, 41, 44], [0, 9, 42], [1, 10, 43], [2, 11, 44], [0, 6, 24], [1, 7, 25], [2, 8, 26]], [[3, 9, 27], [4, 10, 28], [5, 11, 29], [6, 12, 30], [7, 13, 31], [8, 14, 32], [9, 15, 33], [10, 16, 34], [11, 17, 35], [12, 18, 36], [13, 19, 37], [14, 20, 38], [15, 21, 39], [16, 22, 40], [17, 23, 41], [18, 24, 42]], [[19, 25, 43], [20, 26, 44], [0, 21, 27], [1, 22, 28], [2, 23, 29], [3, 24, 30], [4, 25, 31], [5, 26, 32], [6, 27, 33], [7, 28, 34], [8, 29, 35], [9, 30, 36], [10, 31, 37], [11, 32, 38], [12, 33, 39], [13, 34, 40]], [[14, 35, 41], [15, 36, 42], [16, 37, 43], [17, 38, 44], [0, 18, 39], [1, 19, 40], [2, 20, 41], [3, 21, 42], [4, 22, 43], [5, 23, 44]]]

private theorem check_sparse_Z : checkSparseMatch n 3 hz hzSupps colZChunks = true := by decide

private theorem check_sparse_X : checkSparseMatch n 3 hx hxSupps colXChunks = true := by decide

private theorem check_orbits_X : checkOrbitDecomposition n hx hz autGens orbits wordChunks = true := by decide

private theorem check_orbits_Z : checkOrbitDecomposition n hz hx autGens orbits wordChunks = true := by decide

private theorem check_dfs_X : checkConnectedDFSOrbits dX 3 lz hzSupps colZChunks orbits = true := by decide

private theorem check_dfs_Z : checkConnectedDFSOrbits dZ 3 lx hxSupps colXChunks orbits = true := by decide

private theorem orth_zx : ∀ rz ∈ hz, ∀ rx ∈ hx, dotF2 n rz rx = false :=
  fun rz hrz rx hrx => by rw [dotF2_comm]; exact css_orthogonal rx hrx rz hrz

/-- **Pure-Kernel Exact X-Distance Lower Bound**: every nontrivial X-logical has weight `>= 4`. -/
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

/-- **Pure-Kernel Exact Z-Distance Lower Bound**: every nontrivial Z-logical has weight `>= 4`. -/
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

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[90, 24, 4]]`**:
    Proves BOTH `d_X = 4` AND `d_Z = 4` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_16_90_24_4
