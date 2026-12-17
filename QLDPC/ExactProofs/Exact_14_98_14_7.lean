/-
  QLDPC.ExactProofs.Exact_14_98_14_7
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[98, 14, 7]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: PairPart over Z_7)

  Proves BOTH:
    - Exact X-distance: `d_X = 7` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 7` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_14_98_14_7

namespace QLDPC.ExactProofs.Exact_14_98_14_7

open QLDPC
open QLDPC.Records.Code_14_98_14_7

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16], [17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32], [33, 34, 28, 36, 37, 38, 39, 40, 41, 35, 43, 44, 45, 46, 47, 48], [42, 50, 51, 52, 53, 54, 55, 49, 57, 58, 59, 60, 61, 62, 56, 64], [65, 66, 67, 68, 69, 63, 71, 72, 73, 74, 75, 76, 70, 78, 79, 80], [81, 82, 83, 77, 85, 86, 87, 88, 89, 90, 84, 92, 93, 94, 95, 96], [97, 91]], [[6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14], [15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30], [31, 32, 33, 41, 35, 36, 37, 38, 39, 40, 48, 42, 43, 44, 45, 46], [47, 55, 49, 50, 51, 52, 53, 54, 62, 56, 57, 58, 59, 60, 61, 69], [63, 64, 65, 66, 67, 68, 76, 70, 71, 72, 73, 74, 75, 83, 77, 78], [79, 80, 81, 82, 90, 84, 85, 86, 87, 88, 89, 97, 91, 92, 93, 94], [95, 96]])
]

def wordChunks : List (List (List Nat)) := [[[], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0]], [[0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], []], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0]], [[0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[0, 11, 14], [1, 12, 15], [2, 13, 16], [3, 7, 17], [4, 8, 18], [5, 9, 19], [6, 10, 20], [3, 21], [4, 22], [5, 23], [6, 24], [0, 25], [1, 26], [2, 27], [2, 7], [3, 8]], [[4, 9], [5, 10], [6, 11], [0, 12], [1, 13], [1, 7, 14], [2, 8, 15], [3, 9, 16], [4, 10, 17], [5, 11, 18], [6, 12, 19], [0, 13, 20], [17, 23, 28], [18, 24, 29], [19, 25, 30], [20, 26, 31]], [[14, 27, 32], [15, 21, 33], [16, 22, 34], [2, 23, 35], [3, 24, 36], [4, 25, 37], [5, 26, 38], [6, 27, 39], [0, 21, 40], [1, 22, 41], [0, 27, 28], [1, 21, 29], [2, 22, 30], [3, 23, 31], [4, 24, 32], [5, 25, 33]], [[6, 26, 34], [12, 20, 35], [13, 14, 36], [7, 15, 37], [8, 16, 38], [9, 17, 39], [10, 18, 40], [11, 19, 41], [8, 33, 35], [9, 34, 36], [10, 28, 37], [11, 29, 38], [12, 30, 39], [13, 31, 40], [7, 32, 41], [16, 28]], [[17, 29], [18, 30], [19, 31], [20, 32], [14, 33], [15, 34], [34, 35], [28, 36], [29, 37], [30, 38], [31, 39], [32, 40], [33, 41], [7, 35], [8, 36], [9, 37]], [[10, 38], [11, 39], [12, 40], [13, 41], [21, 28, 35], [22, 29, 36], [23, 30, 37], [24, 31, 38], [25, 32, 39], [26, 33, 40], [27, 34, 41], [14, 21], [15, 22], [16, 23], [17, 24], [18, 25]], [[19, 26], [20, 27]]]

def colXChunks : List (List (List Nat)) := [[[4, 7], [5, 8], [6, 9], [0, 10], [1, 11], [2, 12], [3, 13], [0, 14], [1, 15], [2, 16], [3, 17], [4, 18], [5, 19], [6, 20], [0, 11, 20], [1, 12, 14]], [[2, 13, 15], [3, 7, 16], [4, 8, 17], [5, 9, 18], [6, 10, 19], [10, 23], [11, 24], [12, 25], [13, 26], [7, 27], [8, 21], [9, 22], [0, 16, 25], [1, 17, 26], [2, 18, 27], [3, 19, 21]], [[4, 20, 22], [5, 14, 23], [6, 15, 24], [0, 9, 29], [1, 10, 30], [2, 11, 31], [3, 12, 32], [4, 13, 33], [5, 7, 34], [6, 8, 28], [22, 34], [23, 28], [24, 29], [25, 30], [26, 31], [27, 32]], [[21, 33], [9, 21, 34], [10, 22, 28], [11, 23, 29], [12, 24, 30], [13, 25, 31], [7, 26, 32], [8, 27, 33], [14, 35], [15, 36], [16, 37], [17, 38], [18, 39], [19, 40], [20, 41], [15, 25, 37]], [[16, 26, 38], [17, 27, 39], [18, 21, 40], [19, 22, 41], [20, 23, 35], [14, 24, 36], [14, 21, 41], [15, 22, 35], [16, 23, 36], [17, 24, 37], [18, 25, 38], [19, 26, 39], [20, 27, 40], [29, 41], [30, 35], [31, 36]], [[32, 37], [33, 38], [34, 39], [28, 40], [0, 34, 35], [1, 28, 36], [2, 29, 37], [3, 30, 38], [4, 31, 39], [5, 32, 40], [6, 33, 41], [7, 28, 35], [8, 29, 36], [9, 30, 37], [10, 31, 38], [11, 32, 39]], [[12, 33, 40], [13, 34, 41]]]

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

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[98, 14, 7]]`**:
    Proves BOTH `d_X = 7` AND `d_Z = 7` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_14_98_14_7
