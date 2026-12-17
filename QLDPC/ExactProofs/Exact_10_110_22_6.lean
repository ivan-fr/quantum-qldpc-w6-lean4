/-
  QLDPC.ExactProofs.Exact_10_110_22_6
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[110, 22, 6]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: PairPart over Z_11)

  Proves BOTH:
    - Exact X-distance: `d_X = 6` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 6` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_10_110_22_6

namespace QLDPC.ExactProofs.Exact_10_110_22_6

open QLDPC
open QLDPC.Records.Code_10_110_22_6

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 45, 46, 47, 48], [49, 50, 51, 52, 53, 54, 44, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 66, 78, 79, 80], [81, 82, 83, 84, 85, 86, 87, 77, 89, 90, 91, 92, 93, 94, 95, 96], [97, 98, 88, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 99]], [[10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 54, 44, 45, 46], [47, 48, 49, 50, 51, 52, 53, 65, 55, 56, 57, 58, 59, 60, 61, 62], [63, 64, 76, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 87, 77, 78], [79, 80, 81, 82, 83, 84, 85, 86, 98, 88, 89, 90, 91, 92, 93, 94], [95, 96, 97, 109, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108]])
]

def wordChunks : List (List (List Nat)) := [[[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0]], [[0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0]], [[0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[28, 33], [29, 34], [30, 35], [31, 36], [32, 37], [22, 38], [23, 39], [24, 40], [25, 41], [26, 42], [27, 43], [1, 11], [2, 12], [3, 13], [4, 14], [5, 15]], [[6, 16], [7, 17], [8, 18], [9, 19], [10, 20], [0, 21], [3, 22], [4, 23], [5, 24], [6, 25], [7, 26], [8, 27], [9, 28], [10, 29], [0, 30], [1, 31]], [[2, 32], [7, 19, 33], [8, 20, 34], [9, 21, 35], [10, 11, 36], [0, 12, 37], [1, 13, 38], [2, 14, 39], [3, 15, 40], [4, 16, 41], [5, 17, 42], [6, 18, 43], [17, 29, 33], [18, 30, 34], [19, 31, 35], [20, 32, 36]], [[21, 22, 37], [11, 23, 38], [12, 24, 39], [13, 25, 40], [14, 26, 41], [15, 27, 42], [16, 28, 43], [5, 22], [6, 23], [7, 24], [8, 25], [9, 26], [10, 27], [0, 28], [1, 29], [2, 30]], [[3, 31], [4, 32], [14, 32, 33], [15, 22, 34], [16, 23, 35], [17, 24, 36], [18, 25, 37], [19, 26, 38], [20, 27, 39], [21, 28, 40], [11, 29, 41], [12, 30, 42], [13, 31, 43], [6, 11, 33], [7, 12, 34], [8, 13, 35]], [[9, 14, 36], [10, 15, 37], [0, 16, 38], [1, 17, 39], [2, 18, 40], [3, 19, 41], [4, 20, 42], [5, 21, 43], [0, 22, 33], [1, 23, 34], [2, 24, 35], [3, 25, 36], [4, 26, 37], [5, 27, 38], [6, 28, 39], [7, 29, 40]], [[8, 30, 41], [9, 31, 42], [10, 32, 43], [11], [12], [13], [14], [15], [16], [17], [18], [19], [20], [21]]]

def colXChunks : List (List (List Nat)) := [[[20, 24, 43], [21, 25, 33], [11, 26, 34], [12, 27, 35], [13, 28, 36], [14, 29, 37], [15, 30, 38], [16, 31, 39], [17, 32, 40], [18, 22, 41], [19, 23, 42], [22, 37], [23, 38], [24, 39], [25, 40], [26, 41]], [[27, 42], [28, 43], [29, 33], [30, 34], [31, 35], [32, 36], [7, 14, 24], [8, 15, 25], [9, 16, 26], [10, 17, 27], [0, 18, 28], [1, 19, 29], [2, 20, 30], [3, 21, 31], [4, 11, 32], [5, 12, 22]], [[6, 13, 23], [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [6, 17, 43], [7, 18, 33], [8, 19, 34], [9, 20, 35]], [[10, 21, 36], [0, 11, 37], [1, 12, 38], [2, 13, 39], [3, 14, 40], [4, 15, 41], [5, 16, 42], [10, 29], [0, 30], [1, 31], [2, 32], [3, 22], [4, 23], [5, 24], [6, 25], [7, 26]], [[8, 27], [9, 28], [6, 20, 36], [7, 21, 37], [8, 11, 38], [9, 12, 39], [10, 13, 40], [0, 14, 41], [1, 15, 42], [2, 16, 43], [3, 17, 33], [4, 18, 34], [5, 19, 35], [0, 17], [1, 18], [2, 19]], [[3, 20], [4, 21], [5, 11], [6, 12], [7, 13], [8, 14], [9, 15], [10, 16], [24, 36], [25, 37], [26, 38], [27, 39], [28, 40], [29, 41], [30, 42], [31, 43]], [[32, 33], [22, 34], [23, 35], [11, 22, 33], [12, 23, 34], [13, 24, 35], [14, 25, 36], [15, 26, 37], [16, 27, 38], [17, 28, 39], [18, 29, 40], [19, 30, 41], [20, 31, 42], [21, 32, 43]]]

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

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[110, 22, 6]]`**:
    Proves BOTH `d_X = 6` AND `d_Z = 6` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_10_110_22_6
