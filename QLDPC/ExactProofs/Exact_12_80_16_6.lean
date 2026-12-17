/-
  QLDPC.ExactProofs.Exact_12_80_16_6
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[80, 16, 6]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: PairPart over Z_8)

  Proves BOTH:
    - Exact X-distance: `d_X = 6` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 6` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_12_80_16_6

namespace QLDPC.ExactProofs.Exact_12_80_16_6

open QLDPC
open QLDPC.Records.Code_12_80_16_6

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8], [17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24], [33, 34, 35, 36, 37, 38, 39, 32, 41, 42, 43, 44, 45, 46, 47, 40], [49, 50, 51, 52, 53, 54, 55, 48, 57, 58, 59, 60, 61, 62, 63, 56], [65, 66, 67, 68, 69, 70, 71, 64, 73, 74, 75, 76, 77, 78, 79, 72]], [[7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14], [23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30], [39, 32, 33, 34, 35, 36, 37, 38, 47, 40, 41, 42, 43, 44, 45, 46], [55, 48, 49, 50, 51, 52, 53, 54, 63, 56, 57, 58, 59, 60, 61, 62], [71, 64, 65, 66, 67, 68, 69, 70, 79, 72, 73, 74, 75, 76, 77, 78]])
]

def wordChunks : List (List (List Nat)) := [[[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[18, 24], [19, 25], [20, 26], [21, 27], [22, 28], [23, 29], [16, 30], [17, 31], [7, 8], [0, 9], [1, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 15]], [[5, 16], [6, 17], [7, 18], [0, 19], [1, 20], [2, 21], [3, 22], [4, 23], [6, 13, 24], [7, 14, 25], [0, 15, 26], [1, 8, 27], [2, 9, 28], [3, 10, 29], [4, 11, 30], [5, 12, 31]], [[13, 20, 24], [14, 21, 25], [15, 22, 26], [8, 23, 27], [9, 16, 28], [10, 17, 29], [11, 18, 30], [12, 19, 31], [6, 16], [7, 17], [0, 18], [1, 19], [2, 20], [3, 21], [4, 22], [5, 23]], [[10, 22, 24], [11, 23, 25], [12, 16, 26], [13, 17, 27], [14, 18, 28], [15, 19, 29], [8, 20, 30], [9, 21, 31], [5, 8, 24], [6, 9, 25], [7, 10, 26], [0, 11, 27], [1, 12, 28], [2, 13, 29], [3, 14, 30], [4, 15, 31]], [[0, 16, 24], [1, 17, 25], [2, 18, 26], [3, 19, 27], [4, 20, 28], [5, 21, 29], [6, 22, 30], [7, 23, 31], [8], [9], [10], [11], [12], [13], [14], [15]]]

def colXChunks : List (List (List Nat)) := [[[15, 22, 30], [8, 23, 31], [9, 16, 24], [10, 17, 25], [11, 18, 26], [12, 19, 27], [13, 20, 28], [14, 21, 29], [16, 25], [17, 26], [18, 27], [19, 28], [20, 29], [21, 30], [22, 31], [23, 24]], [[7, 13, 22], [0, 14, 23], [1, 15, 16], [2, 8, 17], [3, 9, 18], [4, 10, 19], [5, 11, 20], [6, 12, 21], [0], [1], [2], [3], [4], [5], [6], [7]], [[5, 13, 30], [6, 14, 31], [7, 15, 24], [0, 8, 25], [1, 9, 26], [2, 10, 27], [3, 11, 28], [4, 12, 29], [1, 20], [2, 21], [3, 22], [4, 23], [5, 16], [6, 17], [7, 18], [0, 19]], [[5, 15, 26], [6, 8, 27], [7, 9, 28], [0, 10, 29], [1, 11, 30], [2, 12, 31], [3, 13, 24], [4, 14, 25], [0, 13], [1, 14], [2, 15], [3, 8], [4, 9], [5, 10], [6, 11], [7, 12]], [[22, 26], [23, 27], [16, 28], [17, 29], [18, 30], [19, 31], [20, 24], [21, 25], [8, 16, 24], [9, 17, 25], [10, 18, 26], [11, 19, 27], [12, 20, 28], [13, 21, 29], [14, 22, 30], [15, 23, 31]]]

private theorem check_sparse_Z : checkSparseMatch n 3 hz hzSupps colZChunks = true := by decide

private theorem check_sparse_X : checkSparseMatch n 3 hx hxSupps colXChunks = true := by decide

private theorem check_orbits_X : checkOrbitDecomposition n hx hz autGens orbits wordChunks = true := by decide

private theorem check_orbits_Z : checkOrbitDecomposition n hz hx autGens orbits wordChunks = true := by decide

private theorem check_dfs_X : checkConnectedDFSOrbits dX 3 lz hzSupps colZChunks orbits = true := by decide

private theorem check_dfs_Z : checkConnectedDFSOrbits dZ 3 lx hxSupps colXChunks orbits = true := by decide

private theorem orth_zx : ∀ rz ∈ hz, ∀ rx ∈ hx, dotF2 n rz rx = false :=
  fun rz hrz rx hrx => by rw [dotF2_comm]; exact css_orthogonal rx hrx rz hrz

/-- **Pure-Kernel Exact X-Distance Lower Bound**: every nontrivial X-logical has weight `>= 6`. -/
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

/-- **Pure-Kernel Exact Z-Distance Lower Bound**: every nontrivial Z-logical has weight `>= 6`. -/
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

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[80, 16, 6]]`**:
    Proves BOTH `d_X = 6` AND `d_Z = 6` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_12_80_16_6
