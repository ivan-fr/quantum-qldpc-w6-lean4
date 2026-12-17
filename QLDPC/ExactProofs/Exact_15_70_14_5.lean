/-
  QLDPC.ExactProofs.Exact_15_70_14_5
  100% Pure-Kernel Lean 4.37.0 Exact Minimum-Distance Proof for [[70, 14, 5]]
  (STRICT NEW WEIGHT-6 WORLD RECORD: PairPart over Z_7)

  Proves BOTH:
    - Exact X-distance: `d_X = 5` (lower bound via Connected-Codeword DFS + upper bound witness)
    - Exact Z-distance: `d_Z = 5` (lower bound via Connected-Codeword DFS + upper bound witness)
  using ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms!
-/

import QLDPC.ConnectedDistance
import QLDPC.Records.Code_15_70_14_5

namespace QLDPC.ExactProofs.Exact_15_70_14_5

open QLDPC
open QLDPC.Records.Code_15_70_14_5

def autGens : List AutGen := [
  ([[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16], [17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32], [33, 34, 28, 36, 37, 38, 39, 40, 41, 35, 43, 44, 45, 46, 47, 48], [42, 50, 51, 52, 53, 54, 55, 49, 57, 58, 59, 60, 61, 62, 56, 64], [65, 66, 67, 68, 69, 63]], [[6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14], [15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30], [31, 32, 33, 41, 35, 36, 37, 38, 39, 40, 48, 42, 43, 44, 45, 46], [47, 55, 49, 50, 51, 52, 53, 54, 62, 56, 57, 58, 59, 60, 61, 69], [63, 64, 65, 66, 67, 68]])
]

def wordChunks : List (List (List Nat)) := [[[], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0]], [[0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], [], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0], []], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]]

def colZChunks : List (List (List Nat)) := [[[18, 21], [19, 22], [20, 23], [14, 24], [15, 25], [16, 26], [17, 27], [1, 7], [2, 8], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 14], [2, 15]], [[3, 16], [4, 17], [5, 18], [6, 19], [0, 20], [3, 11, 21], [4, 12, 22], [5, 13, 23], [6, 7, 24], [0, 8, 25], [1, 9, 26], [2, 10, 27], [11, 19, 21], [12, 20, 22], [13, 14, 23], [7, 15, 24]], [[8, 16, 25], [9, 17, 26], [10, 18, 27], [3, 14], [4, 15], [5, 16], [6, 17], [0, 18], [1, 19], [2, 20], [8, 20, 21], [9, 14, 22], [10, 15, 23], [11, 16, 24], [12, 17, 25], [13, 18, 26]], [[7, 19, 27], [4, 7, 21], [5, 8, 22], [6, 9, 23], [0, 10, 24], [1, 11, 25], [2, 12, 26], [3, 13, 27], [0, 14, 21], [1, 15, 22], [2, 16, 23], [3, 17, 24], [4, 18, 25], [5, 19, 26], [6, 20, 27], [7]], [[8], [9], [10], [11], [12], [13]]]

def colXChunks : List (List (List Nat)) := [[[12, 14, 27], [13, 15, 21], [7, 16, 22], [8, 17, 23], [9, 18, 24], [10, 19, 25], [11, 20, 26], [14, 23], [15, 24], [16, 25], [17, 26], [18, 27], [19, 21], [20, 22], [5, 8, 14], [6, 9, 15]], [[0, 10, 16], [1, 11, 17], [2, 12, 18], [3, 13, 19], [4, 7, 20], [0], [1], [2], [3], [4], [5], [6], [4, 11, 27], [5, 12, 21], [6, 13, 22], [0, 7, 23]], [[1, 8, 24], [2, 9, 25], [3, 10, 26], [6, 17], [0, 18], [1, 19], [2, 20], [3, 14], [4, 15], [5, 16], [4, 12, 22], [5, 13, 23], [6, 7, 24], [0, 8, 25], [1, 9, 26], [2, 10, 27]], [[3, 11, 21], [0, 11], [1, 12], [2, 13], [3, 7], [4, 8], [5, 9], [6, 10], [14, 22], [15, 23], [16, 24], [17, 25], [18, 26], [19, 27], [20, 21], [7, 14, 21]], [[8, 15, 22], [9, 16, 23], [10, 17, 24], [11, 18, 25], [12, 19, 26], [13, 20, 27]]]

private theorem check_sparse_Z : checkSparseMatch n 3 hz hzSupps colZChunks = true := by decide

private theorem check_sparse_X : checkSparseMatch n 3 hx hxSupps colXChunks = true := by decide

private theorem check_orbits_X : checkOrbitDecomposition n hx hz autGens orbits wordChunks = true := by decide

private theorem check_orbits_Z : checkOrbitDecomposition n hz hx autGens orbits wordChunks = true := by decide

private theorem check_dfs_X : checkConnectedDFSOrbits dX 3 lz hzSupps colZChunks orbits = true := by decide

private theorem check_dfs_Z : checkConnectedDFSOrbits dZ 3 lx hxSupps colXChunks orbits = true := by decide

private theorem orth_zx : ∀ rz ∈ hz, ∀ rx ∈ hx, dotF2 n rz rx = false :=
  fun rz hrz rx hrx => by rw [dotF2_comm]; exact css_orthogonal rx hrx rz hrz

/-- **Pure-Kernel Exact X-Distance Lower Bound**: every nontrivial X-logical has weight `>= 5`. -/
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

/-- **Pure-Kernel Exact Z-Distance Lower Bound**: every nontrivial Z-logical has weight `>= 5`. -/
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

/-- **Complete Pure-Kernel Exact Distance Theorem for `[[70, 14, 5]]`**:
    Proves BOTH `d_X = 5` AND `d_Z = 5` (exact lower bounds AND exact witnesses)
    entirely inside Lean 4.37.0's pure kernel! -/
theorem exact_distance :
    (∀ u, IsNontrivialLogical n hx hz u → dX ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hx hz w ∧ popcount n w = dX) ∧
    (∀ u, IsNontrivialLogical n hz hx u → dZ ≤ popcount n u) ∧
    (∃ w, IsNontrivialLogical n hz hx w ∧ popcount n w = dZ) :=
  ⟨dist_X_ge, ⟨bitMask wxSupp, witness_X_upper_bound⟩,
   dist_Z_ge, ⟨bitMask wzSupp, witness_Z_upper_bound⟩⟩

end QLDPC.ExactProofs.Exact_15_70_14_5
