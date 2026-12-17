/-
  QLDPC.ExactProofs.Exact_13_84_12_7
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[84, 12, 7]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: PairPart over Z_6)

  Proves BOTH:
    - Exact X-distance: `d_X = 7` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 7` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_13_84_12_7

namespace QLDPC.ExactProofs.Exact_13_84_12_7

open QLDPC
open QLDPC.Records.Code_13_84_12_7

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16], [17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24, 31, 32], [33, 34, 35, 30, 37, 38, 39, 40, 41, 36, 43, 44, 45, 46, 47, 42], [49, 50, 51, 52, 53, 48, 55, 56, 57, 58, 59, 54, 61, 62, 63, 64], [65, 60, 67, 68, 69, 70, 71, 66, 73, 74, 75, 76, 77, 72, 79, 80], [81, 82, 83, 78]], [[5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14], [15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 35, 30], [31, 32, 33, 34, 41, 36, 37, 38, 39, 40, 47, 42, 43, 44, 45, 46], [53, 48, 49, 50, 51, 52, 59, 54, 55, 56, 57, 58, 65, 60, 61, 62], [63, 64, 71, 66, 67, 68, 69, 70, 77, 72, 73, 74, 75, 76, 83, 78], [79, 80, 81, 82]])
]

def wordChunks : List (List (List Nat)) := [[[], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0]], [[0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]], [[], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0]], [[0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[0, 9, 12], [1, 10, 13], [2, 11, 14], [3, 6, 15], [4, 7, 16], [5, 8, 17], [3, 18], [4, 19], [5, 20], [0, 21], [1, 22], [2, 23], [2, 6], [3, 7], [4, 8], [5, 9]], [[0, 10], [1, 11], [1, 6, 12], [2, 7, 13], [3, 8, 14], [4, 9, 15], [5, 10, 16], [0, 11, 17], [15, 20, 24], [16, 21, 25], [17, 22, 26], [12, 23, 27], [13, 18, 28], [14, 19, 29], [2, 20, 30], [3, 21, 31]], [[4, 22, 32], [5, 23, 33], [0, 18, 34], [1, 19, 35], [0, 23, 24], [1, 18, 25], [2, 19, 26], [3, 20, 27], [4, 21, 28], [5, 22, 29], [10, 17, 30], [11, 12, 31], [6, 13, 32], [7, 14, 33], [8, 15, 34], [9, 16, 35]], [[7, 28, 30], [8, 29, 31], [9, 24, 32], [10, 25, 33], [11, 26, 34], [6, 27, 35], [14, 24], [15, 25], [16, 26], [17, 27], [12, 28], [13, 29], [29, 30], [24, 31], [25, 32], [26, 33]], [[27, 34], [28, 35], [6, 30], [7, 31], [8, 32], [9, 33], [10, 34], [11, 35], [18, 24, 30], [19, 25, 31], [20, 26, 32], [21, 27, 33], [22, 28, 34], [23, 29, 35], [12, 18], [13, 19]], [[14, 20], [15, 21], [16, 22], [17, 23]]]

def colXChunks : List (List (List Nat)) := [[[3, 6], [4, 7], [5, 8], [0, 9], [1, 10], [2, 11], [0, 12], [1, 13], [2, 14], [3, 15], [4, 16], [5, 17], [0, 10, 17], [1, 11, 12], [2, 6, 13], [3, 7, 14]], [[4, 8, 15], [5, 9, 16], [9, 20], [10, 21], [11, 22], [6, 23], [7, 18], [8, 19], [0, 14, 22], [1, 15, 23], [2, 16, 18], [3, 17, 19], [4, 12, 20], [5, 13, 21], [0, 8, 25], [1, 9, 26]], [[2, 10, 27], [3, 11, 28], [4, 6, 29], [5, 7, 24], [19, 29], [20, 24], [21, 25], [22, 26], [23, 27], [18, 28], [8, 18, 29], [9, 19, 24], [10, 20, 25], [11, 21, 26], [6, 22, 27], [7, 23, 28]], [[12, 30], [13, 31], [14, 32], [15, 33], [16, 34], [17, 35], [13, 22, 32], [14, 23, 33], [15, 18, 34], [16, 19, 35], [17, 20, 30], [12, 21, 31], [12, 18, 35], [13, 19, 30], [14, 20, 31], [15, 21, 32]], [[16, 22, 33], [17, 23, 34], [25, 35], [26, 30], [27, 31], [28, 32], [29, 33], [24, 34], [0, 29, 30], [1, 24, 31], [2, 25, 32], [3, 26, 33], [4, 27, 34], [5, 28, 35], [6, 24, 30], [7, 25, 31]], [[8, 26, 32], [9, 27, 33], [10, 28, 34], [11, 29, 35]]]

private theorem check_sparse_Z : checkSparseMatch n 3 hz hzSupps colZChunks = true := by decide

private theorem check_sparse_X : checkSparseMatch n 3 hx hxSupps colXChunks = true := by decide

private theorem check_orbits_X : checkOrbitDecomposition n hx hz autGens orbits wordChunks = true := by decide

private theorem check_orbits_Z : checkOrbitDecomposition n hz hx autGens orbits wordChunks = true := by decide

private theorem check_dfs_X : checkConnectedDFSOrbits dX 3 lz hzSupps colZChunks orbits = true := by decide

private theorem check_dfs_Z : checkConnectedDFSOrbits dZ 3 lx hxSupps colXChunks orbits = true := by decide

private theorem orth_zx : ∀ rz ∈ hz, ∀ rx ∈ hx, dotF2 n rz rx = false :=
  fun rz hrz rx hrx => by rw [dotF2_comm]; exact css_orthogonal rx hrx rz hrz

/-- **Pure-Kernel Exact X-Distance Lower Bound**: every nontrivial X-logical has weight `>= 7`. -/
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

/-- **Pure-Kernel Exact Z-Distance Lower Bound**: every nontrivial Z-logical has weight `>= 7`. -/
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

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[84, 12, 7]]`**:
    Proves BOTH `d_X = 7` AND `d_Z = 7` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_13_84_12_7
