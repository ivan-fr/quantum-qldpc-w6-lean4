/-
  QLDPC.ConnectedDistance
  =======================
  100% Pure-Kernel Lean 4.37.0 (ZERO Mathlib, ZERO external axioms) formalization
  of exact minimum-distance certification for CSS quantum LDPC codes:
    1. Connected-Codeword Exact Distance Theorem (`min_nontrivial_no_proper_subcodeword`):
       No minimum-weight nontrivial logical operator contains a proper nonempty
       sub-codeword in ker(H_Z).
    2. Automorphism Orbit-Reduction Theorem (`aut_orbit_reduction`):
       Given raw-matrix-verified qubit permutation automorphisms and orbit
       decomposition, proving no minimal nontrivial logical of weight < d
       intersects each orbit representative (excluding earlier orbits) proves
       d_X >= d globally over all 2^n vectors in F_2^n.
    3. Pure-Kernel Exact Connected-DFS Lower-Bound Prover (`checkConnectedLowerBound`,
       `connectedLowerBound_sound`) with proved soundness for:
         - Connectedness cut (closed trivial sub-codeword in ker(H_Z))
         - Exact pigeonhole odd-check lower bound (`oddList.length > remBudget * maxColDeg`)
         - Dead odd-check pruning & MRV branching on active odd checks
         - O(log n) kernel binary-trie lookup (`BTree`)
-/

import QLDPC.CSSCore

namespace QLDPC

/-! ### 1. Connected-Codeword Exact Distance Theorem -/

/-- **Connected-Codeword Exact Distance Theorem**:
    If `v` is a minimum-weight nontrivial logical operator in `ker(H_Z) \ rowSpan(H_X)`,
    then NO proper nonempty submask `u ⊂neq v` can lie in `ker(H_Z)`.
    In particular, the induced Tanner subgraph on `supp(v)` has no disconnected
    zero-syndrome component. -/
theorem min_nontrivial_no_proper_subcodeword {n : Nat} {hx hz : List Nat} {v u : Nat}
    (hmin : IsMinNontrivial n hx hz v)
    (hsub : u &&& v = u)
    (hne0 : u ≠ 0)
    (hnev : u ≠ v) :
    ¬ InKernel n hz u := by
  intro hku
  rcases hmin with ⟨⟨hv_bnd, hv_kz, hv_nspan⟩, hleast⟩
  have hu_bnd : BoundedMask n u := by
    rw [← hsub]
    intro i hi
    rw [Nat.testBit_and, hv_bnd i hi]
    exact Bool.and_false _
  have hsplit : popcount n v = popcount n u + popcount n (v ^^^ u) :=
    popcount_submask_split hsub
  have hu_pos : 1 ≤ popcount n u := by
    apply Classical.byContradiction
    intro h0
    have hz0 : popcount n u = 0 := by omega
    exact hne0 ((popcount_eq_zero_iff hu_bnd).mp hz0)
  have hdiff_ne0 : v ^^^ u ≠ 0 := by
    intro h0
    apply hnev
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : Nat.testBit (v ^^^ u) i = false := by rw [h0]; exact Nat.zero_testBit i
    rw [Nat.testBit_xor] at hi
    cases hu_b : Nat.testBit u i <;> cases hv_b : Nat.testBit v i <;> simp_all
  have hdiff_bnd : BoundedMask n (v ^^^ u) := boundedMask_xor hv_bnd hu_bnd
  have hdiff_pos : 1 ≤ popcount n (v ^^^ u) := by
    apply Classical.byContradiction
    intro h0
    have hz0 : popcount n (v ^^^ u) = 0 := by omega
    exact hdiff_ne0 ((popcount_eq_zero_iff hdiff_bnd).mp hz0)
  by_cases huspan : InRowSpan hx u
  · have hdiff_nspan : ¬ InRowSpan hx (v ^^^ u) := by
      intro hdspan
      apply hv_nspan
      have hv_eq : v = u ^^^ (v ^^^ u) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_xor]
        cases Nat.testBit u i <;> cases Nat.testBit v i <;> rfl
      rw [hv_eq]
      exact inRowSpan_xor huspan hdspan
    have hdiff_nt : IsNontrivialLogical n hx hz (v ^^^ u) :=
      ⟨hdiff_bnd, inKernel_xor hv_kz hku, hdiff_nspan⟩
    have hle := hleast (v ^^^ u) hdiff_nt
    omega
  · have hu_nt : IsNontrivialLogical n hx hz u := ⟨hu_bnd, hku, huspan⟩
    have hle := hleast u hu_nt
    omega

/-- Existence of a minimum-weight nontrivial logical operator whenever any nontrivial
    logical operator of weight `< d` exists (strong induction on `popcount`). -/
theorem exists_min_nontrivial_lt {n d : Nat} {hx hz : List Nat}
    (hex : ∃ u, IsNontrivialLogical n hx hz u ∧ popcount n u < d) :
    ∃ v, IsMinNontrivial n hx hz v ∧ popcount n v < d := by
  have aux : ∀ w, (∃ u, IsNontrivialLogical n hx hz u ∧ popcount n u ≤ w) →
      ∃ v, IsMinNontrivial n hx hz v ∧ popcount n v ≤ w := by
    intro w
    induction w with
    | zero =>
      rintro ⟨u, hu, hle⟩
      refine ⟨u, ⟨hu, fun z _ => ?_⟩, hle⟩
      omega
    | succ m ih =>
      rintro ⟨u, hu, hle⟩
      by_cases hexm : ∃ z, IsNontrivialLogical n hx hz z ∧ popcount n z ≤ m
      · obtain ⟨v, hv, hvm⟩ := ih hexm
        exact ⟨v, hv, by omega⟩
      · refine ⟨u, ⟨hu, fun z hz => ?_⟩, hle⟩
        apply Classical.byContradiction
        intro hlt
        apply hexm
        exact ⟨z, hz, by omega⟩
  rcases hex with ⟨u, hu, hlt⟩
  have hpos : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rcases hpos with ⟨m, rfl⟩
  obtain ⟨v, hv, hvm⟩ := aux m ⟨u, hu, by omega⟩
  exact ⟨v, hv, by omega⟩

/-! ### 2. Qubit Permutation Automorphisms & Orbit-Reduction Theorem -/

/-- Apply qubit permutation function `p : Nat → Nat` (sending qubit `i ↦ p i`) to bitmask `v`. -/
def applyPerm : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 0
  | k + 1, p, v =>
    let rest := applyPerm k p v
    if Nat.testBit v k then rest ||| (1 <<< p k) else rest

/-- Divide-and-conquer `applyPerm` over `[lo, hi)` with O(log(hi - lo)) kernel recursion depth. -/
def applyPermRange : Nat → Nat → Nat → (Nat → Nat) → Nat → Nat
  | 0, lo, hi, p, v => if lo < hi then (if Nat.testBit v lo then 1 <<< p lo else 0) else 0
  | k + 1, lo, hi, p, v =>
    if lo ≥ hi then 0
    else if lo + 1 == hi then (if Nat.testBit v lo then 1 <<< p lo else 0)
    else
      let mid := (lo + hi) / 2
      applyPermRange k lo mid p v ||| applyPermRange k mid hi p v

/-- Fast O(log n)-depth permutation application for `n ≤ 256`, provably equal to `applyPerm`. -/
def applyPermFast (n : Nat) (p : Nat → Nat) (v : Nat) : Nat :=
  applyPermRange 8 0 n p v

theorem applyPermRange_eq {k lo hi : Nat} {p : Nat → Nat} {v : Nat}
    (hspan : hi - lo ≤ 2 ^ k) (hle : lo ≤ hi) :
    applyPerm lo p v ||| applyPermRange k lo hi p v = applyPerm hi p v := by
  induction k generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at hspan
    by_cases heq : lo = hi
    · subst heq
      simp only [applyPermRange, Nat.lt_irrefl, ↓reduceIte, Nat.or_zero]
    · have hhi : hi = lo + 1 := by omega
      subst hhi
      have hlt : lo < lo + 1 := Nat.lt_succ_self lo
      simp only [applyPermRange, hlt, ↓reduceIte, applyPerm]
      cases Nat.testBit v lo <;> simp
  | succ m ih =>
    by_cases hge : lo ≥ hi
    · have heq : lo = hi := by omega
      subst heq
      simp only [applyPermRange, Nat.le_refl, ↓reduceIte, Nat.or_zero]
    · simp only [applyPermRange, hge, ↓reduceIte]
      by_cases hone : (lo + 1 == hi) = true
      · simp only [hone, ↓reduceIte]
        have hhi : hi = lo + 1 := (beq_iff_eq.mp hone).symm
        subst hhi
        simp only [applyPerm]
        cases Nat.testBit v lo <;> simp
      · simp only [hone, Bool.false_eq_true, ↓reduceIte]
        have hne : lo + 1 ≠ hi := fun h => hone (beq_iff_eq.mpr h)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by omega
        have h1 := ih (lo := lo) (hi := (lo + hi) / 2) (by omega) (by omega)
        have h2 := ih (lo := (lo + hi) / 2) (hi := hi) (by omega) (by omega)
        rw [← Nat.or_assoc, h1, h2]

theorem applyPermFast_eq {n : Nat} {p : Nat → Nat} {v : Nat} (hn : n ≤ 256) :
    applyPermFast n p v = applyPerm n p v := by
  have h := applyPermRange_eq (k := 8) (lo := 0) (hi := n) (p := p) (v := v) (by omega) (Nat.zero_le n)
  simpa [applyPermFast, applyPerm] using h

/-- Explicit bidirectional automorphism generator stored as 16-element chunks `(permChunks, invChunks)`. -/
abbrev AutGen := List (List Nat) × List (List Nat)

/-- Check that `p` and `q` are mutual inverse bijections on `0 .. n-1` (depth <= 40 for n <= 256). -/
def checkPermInvFn (n : Nat) (p q : Nat → Nat) : Bool :=
  (n ≤ 256) &&
  allRange 8 0 n fun i =>
    let pi := p i
    let qi := q i
    (pi < n) && (qi < n) && (q pi == i) && (p qi == i)

/-- Check that `g = (permChunks, invChunks)` is a genuine CSS automorphism:
    both `perm` and `inv` map `hx` into `hx` and `hz` into `hz`. -/
def checkAutGen (n : Nat) (hx hz : List Nat) (g : AutGen) : Bool :=
  let p := chunkGet g.1 0
  let q := chunkGet g.2 0
  checkPermInvFn n p q &&
  (hx.all fun r => hx.contains (applyPermFast n p r)) &&
  (hx.all fun r => hx.contains (applyPermFast n q r)) &&
  (hz.all fun r => hz.contains (applyPermFast n p r)) &&
  (hz.all fun r => hz.contains (applyPermFast n q r))

theorem testBit_applyPerm_aux {n k : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    (hk : k ≤ n) (v j : Nat) :
    Nat.testBit (applyPerm k p v) j =
      if j < n ∧ q j < k then Nat.testBit v (q j) else false := by
  induction k with
  | zero =>
    simp only [applyPerm, Nat.zero_testBit, Nat.not_lt_zero, and_false, ↓reduceIte]
  | succ m ih =>
    have hih := ih (by omega)
    simp only [applyPerm]
    by_cases hbit : Nat.testBit v m = true
    · simp only [hbit, ↓reduceIte, Nat.testBit_or, hih, testBit_one_shiftLeft]
      by_cases hj : j < n
      · have hpi := hpinv m (by omega)
        have hqi := hpinv j hj
        by_cases hlt : q j < m
        · have hne : j ≠ p m := by
            intro heq
            have : q j = m := by rw [heq]; exact hpi.2.2.1
            omega
          have hlt' : q j < m + 1 := by omega
          simp only [hj, hlt, hlt', and_self, ↓reduceIte, decide_eq_false hne, Bool.or_false]
        · by_cases heq : q j = m
          · have hjeq : j = p m := by
              rw [← heq, hqi.2.2.2]
            have hlt' : m < m + 1 := Nat.lt_succ_self m
            rw [heq]
            simp only [hj, hlt', and_self, ↓reduceIte, decide_eq_true hjeq, Bool.or_true, hbit]
          · have hne : j ≠ p m := by
              intro hjeq
              apply heq
              rw [hjeq]; exact hpi.2.2.1
            have hlt' : ¬ (q j < m + 1) := by omega
            simp only [hj, hlt, hlt', and_false, ↓reduceIte, decide_eq_false hne, Bool.or_false]
      · have hne : j ≠ p m := by
          have := (hpinv m (by omega)).1
          omega
        simp only [hj, false_and, ↓reduceIte, decide_eq_false hne, Bool.or_false]
    · have hbf : Nat.testBit v m = false := Bool.eq_false_iff.mpr hbit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hih]
      by_cases hj : j < n
      · by_cases hlt : q j < m
        · have hlt' : q j < m + 1 := by omega
          simp only [hj, hlt, hlt', and_self, ↓reduceIte]
        · by_cases heq : q j = m
          · have hlt' : m < m + 1 := Nat.lt_succ_self m
            have hnotlt : ¬ (m < m) := Nat.lt_irrefl m
            rw [heq]
            simp only [hj, hlt', hnotlt, and_false, and_self, ↓reduceIte, hbf]
          · have hlt' : ¬ (q j < m + 1) := by omega
            simp only [hj, hlt, hlt', and_false, ↓reduceIte]
      · simp only [hj, false_and, ↓reduceIte]

theorem testBit_applyPerm {n : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    (v j : Nat) :
    Nat.testBit (applyPerm n p v) j =
      if j < n then Nat.testBit v (q j) else false := by
  rw [testBit_applyPerm_aux hpinv (Nat.le_refl n) v j]
  by_cases hj : j < n
  · have hq : q j < n := (hpinv j hj).2.1
    simp only [hj, hq, and_self, ↓reduceIte]
  · simp only [hj, false_and, ↓reduceIte]

theorem applyPerm_bounded {n : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    (v : Nat) : BoundedMask n (applyPerm n p v) := by
  intro j hj
  rw [testBit_applyPerm hpinv v j]
  have : ¬ (j < n) := by omega
  simp [this]

theorem applyPerm_inv_cancel {n : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    {v : Nat} (hv : BoundedMask n v) :
    applyPerm n q (applyPerm n p v) = v := by
  have hinvp : ∀ i, i < n → q i < n ∧ p i < n ∧ p (q i) = i ∧ q (p i) = i := by
    intro i hi
    have h := hpinv i hi
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  apply boundedMask_eq_of_testBit (applyPerm_bounded hinvp _) hv
  intro i hi
  rw [testBit_applyPerm hinvp, testBit_applyPerm hpinv]
  have hp := hpinv i hi
  simp only [hi, hp.1, ↓reduceIte, hp.2.2.1]

theorem applyPerm_xor {n : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    (a b : Nat) :
    applyPerm n p (a ^^^ b) = applyPerm n p a ^^^ applyPerm n p b := by
  apply boundedMask_eq_of_testBit (applyPerm_bounded hpinv _)
    (boundedMask_xor (applyPerm_bounded hpinv _) (applyPerm_bounded hpinv _))
  intro i hi
  rw [Nat.testBit_xor, testBit_applyPerm hpinv, testBit_applyPerm hpinv,
      testBit_applyPerm hpinv]
  simp [hi, Nat.testBit_xor]

theorem applyPerm_popcount {n : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    (v : Nat) :
    popcount n (applyPerm n p v) = popcount n v := by
  have aux : ∀ k, k ≤ n → popcount n (applyPerm k p v) = popcount k v := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [applyPerm, popcount, popcount_zero]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      simp only [applyPerm, popcount]
      by_cases hbit : Nat.testBit v m = true
      · simp only [hbit, ↓reduceIte]
        have hp : p m < n := (hpinv m (by omega)).1
        have hdisj : ∀ j, j < n →
            (Nat.testBit (applyPerm m p v) j && Nat.testBit (1 <<< p m) j) = false := by
          intro j hj
          rw [testBit_one_shiftLeft]
          by_cases hjeq : j = p m
          · subst hjeq
            rw [testBit_applyPerm_aux hpinv (by omega)]
            have hinv_m : q (p m) = m := (hpinv m (by omega)).2.2.1
            have hnotlt : ¬ (m < m) := Nat.lt_irrefl m
            simp only [hp, hinv_m, hnotlt, and_false, ↓reduceIte, Bool.false_and]
          · simp only [decide_eq_false hjeq, Bool.and_false]
        have hor_xor : applyPerm m p v ||| (1 <<< p m) =
            applyPerm m p v ^^^ (1 <<< p m) := by
          apply boundedMask_eq_of_testBit
            (boundedMask_or (by
              intro j hj
              rw [testBit_applyPerm_aux hpinv (by omega)]
              have : ¬ (j < n) := by omega
              simp [this]) (boundedMask_single hp))
            (boundedMask_xor (by
              intro j hj
              rw [testBit_applyPerm_aux hpinv (by omega)]
              have : ¬ (j < n) := by omega
              simp [this]) (boundedMask_single hp))
          intro j hj
          rw [Nat.testBit_or, Nat.testBit_xor]
          have hd := hdisj j hj
          cases ha : Nat.testBit (applyPerm m p v) j <;>
            cases hb : Nat.testBit (1 <<< p m) j
          · rfl
          · rfl
          · rfl
          · rw [ha, hb] at hd; exact Bool.noConfusion hd
        rw [hor_xor, popcount_add_disjoint hdisj, hih, popcount_single hp]
      · have hbf : Nat.testBit v m = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hih, Nat.add_zero]
  exact aux n (Nat.le_refl n)

theorem applyPerm_dotF2 {n : Nat} {p q : Nat → Nat}
    (hpinv : ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i)
    (a b : Nat) :
    dotF2 n (applyPerm n p a) (applyPerm n p b) = dotF2 n a b := by
  have hdot_pop : ∀ k x y, dotF2 k x y = (popcount k (x &&& y) % 2 == 1) := by
    intro k x y
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [dotF2, popcount, Nat.testBit_and, ih]
      cases Nat.testBit x m <;> cases Nat.testBit y m
      · simp
      · simp
      · simp
      · simp only [Bool.and_true, ↓reduceIte, Bool.xor_true]
        have hlt : popcount m (x &&& y) % 2 = 0 ∨ popcount m (x &&& y) % 2 = 1 := by omega
        rcases hlt with h0 | h1
        · have hnext : (popcount m (x &&& y) + 1) % 2 = 1 := by omega
          simp [h0, hnext]
        · have hnext : (popcount m (x &&& y) + 1) % 2 = 0 := by omega
          simp [h1, hnext]
  have hand : applyPerm n p a &&& applyPerm n p b = applyPerm n p (a &&& b) := by
    apply boundedMask_eq_of_testBit
      (boundedMask_and_left (applyPerm_bounded hpinv a))
      (applyPerm_bounded hpinv (a &&& b))
    intro i hi
    rw [Nat.testBit_and, testBit_applyPerm hpinv, testBit_applyPerm hpinv,
        testBit_applyPerm hpinv]
    simp [hi, Nat.testBit_and]
  rw [hdot_pop, hand, applyPerm_popcount hpinv, ← hdot_pop]

theorem checkPermInvFn_sound {n : Nat} {p q : Nat → Nat}
    (h : checkPermInvFn n p q = true) :
    n ≤ 256 ∧ ∀ i, i < n → p i < n ∧ q i < n ∧ q (p i) = i ∧ p (q i) = i := by
  simp only [checkPermInvFn, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have hall := allRange_sound (k := 8) (lo := 0) (hi := n) (by omega) h.2
  intro i hi
  have hi' := hall i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi'
  exact ⟨hi'.1.1.1, hi'.1.1.2, hi'.1.2, hi'.2⟩

theorem autGen_preserves_minNontrivial {n : Nat} {hx hz : List Nat} {g : AutGen}
    (hhz_bnd : ∀ r ∈ hz, BoundedMask n r)
    (haut : checkAutGen n hx hz g = true)
    {v : Nat} (hmin : IsMinNontrivial n hx hz v) :
    IsMinNontrivial n hx hz (applyPerm n (chunkGet g.1 0) v) ∧
      popcount n (applyPerm n (chunkGet g.1 0) v) = popcount n v := by
  let p := chunkGet g.1 0
  let q := chunkGet g.2 0
  simp only [checkAutGen, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at haut
  rcases haut with ⟨⟨⟨⟨hpi_b, hhx_p⟩, hhx_i⟩, hhz_p⟩, hhz_i⟩
  have ⟨hn256, hpinv⟩ := checkPermInvFn_sound hpi_b
  have hinvp : ∀ i, i < n → q i < n ∧ p i < n ∧ p (q i) = i ∧ q (p i) = i := by
    intro i hi; have h := hpinv i hi; exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  have hhx_p' : ∀ r ∈ hx, applyPerm n p r ∈ hx := fun r hr => by
    rw [← applyPermFast_eq hn256]; exact hhx_p r hr
  have hhx_i' : ∀ r ∈ hx, applyPerm n q r ∈ hx := fun r hr => by
    rw [← applyPermFast_eq hn256]; exact hhx_i r hr
  have hhz_p' : ∀ r ∈ hz, applyPerm n p r ∈ hz := fun r hr => by
    rw [← applyPermFast_eq hn256]; exact hhz_p r hr
  have hhz_i' : ∀ r ∈ hz, applyPerm n q r ∈ hz := fun r hr => by
    rw [← applyPermFast_eq hn256]; exact hhz_i r hr
  have hpres_nt : ∀ (pf qf : Nat → Nat)
      (hpq : ∀ i, i < n → pf i < n ∧ qf i < n ∧ qf (pf i) = i ∧ pf (qf i) = i)
      (hx_q : ∀ r ∈ hx, applyPerm n qf r ∈ hx)
      (hz_q : ∀ r ∈ hz, applyPerm n qf r ∈ hz)
      (u : Nat), IsNontrivialLogical n hx hz u →
      IsNontrivialLogical n hx hz (applyPerm n pf u) := by
    intro pf qf hpq hx_q hz_q u ⟨hu_bnd, hu_kz, hu_nspan⟩
    have hqp : ∀ i, i < n → qf i < n ∧ pf i < n ∧ pf (qf i) = i ∧ qf (pf i) = i := by
      intro i hi; have h := hpq i hi; exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    refine ⟨applyPerm_bounded hpq u, ?_, ?_⟩
    · intro r hr
      have hr' : applyPerm n qf r ∈ hz := hz_q r hr
      have hdot := hu_kz (applyPerm n qf r) hr'
      rw [← applyPerm_dotF2 hpq, applyPerm_inv_cancel hqp (hhz_bnd r hr)] at hdot
      exact hdot
    · intro hspan
      apply hu_nspan
      have hmap : ∀ w, InRowSpan hx w → InRowSpan hx (applyPerm n qf w) := by
        intro w hw
        induction hw with
        | zero =>
          have hz0 : applyPerm n qf 0 = 0 := by
            apply boundedMask_eq_zero_of_testBit (applyPerm_bounded hqp 0)
            intro i hi
            rw [testBit_applyPerm hqp]
            simp [hi]
          rw [hz0]; exact InRowSpan.zero
        | xor_mem hr _ ih =>
          rw [applyPerm_xor hqp]
          exact inRowSpan_xor (inRowSpan_mem (hx_q _ hr)) ih
      have hu_eq : u = applyPerm n qf (applyPerm n pf u) := (applyPerm_inv_cancel hpq hu_bnd).symm
      rw [hu_eq]
      exact hmap _ hspan
  refine ⟨⟨hpres_nt p q hpinv hhx_i' hhz_i' v hmin.1, ?_⟩, applyPerm_popcount hpinv v⟩
  intro u hu
  rw [applyPerm_popcount hpinv]
  have hu' := hpres_nt q p hinvp hhx_p' hhz_p' u hu
  have hle := hmin.2 (applyPerm n q u) hu'
  rw [applyPerm_popcount hinvp] at hle
  exact hle

/-- Apply a word of generator indices `[g_1, g_2, ...]` to a qubit index `q`. -/
def applyWordIdx (gens : List AutGen) (word : List Nat) (q : Nat) : Nat :=
  word.foldl (fun cur gi => chunkGet (gens.getD gi ([], [])).1 0 cur) q

/-- Apply a word of generator indices `[g_1, g_2, ...]` to a bitmask `v`. -/
def applyWordMask (n : Nat) (gens : List AutGen) (word : List Nat) (v : Nat) : Nat :=
  word.foldl (fun cur gi => applyPerm n (chunkGet (gens.getD gi ([], [])).1 0) cur) v

/-- Check an explicit verified orbit decomposition `(gens, orbits, wordChunks)`:
    - Every generator `g ∈ gens` is a verified bidirectional CSS automorphism.
    - Every generator AND its inverse preserves every orbit `O ∈ orbits` setwise.
    - Every orbit is nonempty with distinct elements `< n`, every `q < n` lies in some orbit,
      and for every `q ∈ O`, `chunkGet wordChunks [] q` maps `q` to `O.headD 0`. -/
def checkOrbitDecomposition (n : Nat) (hx hz : List Nat)
    (gens : List AutGen) (orbits : List (List Nat)) (wordChunks : List (List (List Nat))) : Bool :=
  (n ≤ 256) &&
  (gens.all fun g => checkAutGen n hx hz g) &&
  (orbits.all fun orb => !orb.isEmpty && isStrictAsc orb && (orb.all fun q => q < n)) &&
  (gens.all fun g =>
    let p := chunkGet g.1 0
    let inv := chunkGet g.2 0
    orbits.all fun orb =>
      let om := bitMask orb
      orb.all fun q => Nat.testBit om (p q) && Nat.testBit om (inv q)) &&
  ((orbits.foldl (fun acc orb => acc ||| bitMask orb) 0) == (1 <<< n) - 1) &&
  (orbits.all fun orb =>
    orb.all fun q =>
      let w := chunkGet wordChunks [] q
      (w.all fun gi => gi < gens.length) &&
      (applyWordIdx gens w q == orb.headD 0))

/-- Helper: bitmask of the union of orbits `orbits[0 .. oi-1]`. -/
def prevOrbitsMask (orbits : List (List Nat)) (oi : Nat) : Nat :=
  (orbits.take oi).foldl (fun acc orb => acc ||| bitMask orb) 0

theorem testBit_bitMask_mem {l : List Nat} {q : Nat}
    (hdist : allDistinct l = true) :
    Nat.testBit (bitMask l) q = l.contains q := by
  rw [bitMask_eq_foldl]
  have aux : ∀ (xs : List Nat) (acc : Nat),
      allDistinct xs = true →
      (∀ x ∈ xs, Nat.testBit acc x = false) →
      Nat.testBit (xs.foldl (fun a b => a ^^^ (1 <<< b)) acc) q =
        (Nat.testBit acc q || xs.contains q) := by
    intro xs
    induction xs with
    | nil => intro acc _ _; simp
    | cons x rest ih =>
      intro acc hd hacc
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
      simp only [List.foldl_cons]
      have hacc' : ∀ y ∈ rest, Nat.testBit (acc ^^^ (1 <<< x)) y = false := by
        intro y hy
        rw [Nat.testBit_xor, hacc y (List.mem_cons_of_mem _ hy), testBit_one_shiftLeft]
        have hne : y ≠ x := by
          intro heq; subst heq
          have := List.contains_iff_mem.mpr hy
          rw [this] at hd; exact Bool.noConfusion hd.1
        simp [hne]
      rw [ih (acc ^^^ (1 <<< x)) hd.2 hacc', Nat.testBit_xor, testBit_one_shiftLeft]
      by_cases hqx : q = x
      · subst hqx
        rw [hacc q (List.mem_cons_self ..)]
        simp
      · simp [hqx]
  have h := aux l 0 hdist (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem testBit_prevOrbitsMask {orbits : List (List Nat)} {oi q : Nat}
    (hdist : ∀ orb ∈ orbits, allDistinct orb = true) :
    Nat.testBit (prevOrbitsMask orbits oi) q = true ↔
      ∃ oj, ∃ (hoj : oj < orbits.length), oj < oi ∧ q ∈ orbits[oj] := by
  unfold prevOrbitsMask
  have hfold : ∀ (ls : List (List Nat)) (acc : Nat),
      (∀ orb ∈ ls, allDistinct orb = true) →
      (Nat.testBit (ls.foldl (fun a orb => a ||| bitMask orb) acc) q = true ↔
        Nat.testBit acc q = true ∨ ∃ orb ∈ ls, q ∈ orb) := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      simp
    | cons o rest ih =>
      intro acc hd
      simp only [List.foldl_cons]
      have ho := hd o (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, allDistinct x = true := fun x hx => hd x (List.mem_cons_of_mem _ hx)
      rw [ih (acc ||| bitMask o) hrest, Nat.testBit_or, Bool.or_eq_true,
          testBit_bitMask_mem ho, List.contains_iff_mem]
      constructor
      · rintro ((ha | hqo) | ⟨orb, horb, hq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨o, List.mem_cons_self .., hqo⟩
        · exact Or.inr ⟨orb, List.mem_cons_of_mem _ horb, hq⟩
      · rintro (ha | ⟨orb, horb, hq⟩)
        · exact Or.inl (Or.inl ha)
        · cases List.mem_cons.mp horb with
          | inl heq => subst heq; exact Or.inl (Or.inr hq)
          | inr hr => exact Or.inr ⟨orb, hr, hq⟩
  have htake_d : ∀ orb ∈ orbits.take oi, allDistinct orb = true :=
    fun orb horb => hdist orb (List.mem_of_mem_take horb)
  rw [hfold (orbits.take oi) 0 htake_d]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨orb, horb, hq⟩
    obtain ⟨oj, hoj, rfl⟩ := List.getElem_of_mem horb
    simp only [List.length_take, Nat.lt_min] at hoj
    rw [List.getElem_take] at hq
    exact ⟨oj, hoj.2, hoj.1, hq⟩
  · rintro ⟨oj, hoj, hlt, hq⟩
    have hoj_t : oj < (orbits.take oi).length := by simp [List.length_take]; omega
    refine ⟨(orbits.take oi)[oj], List.getElem_mem hoj_t, ?_⟩
    rw [List.getElem_take]
    exact hq

/-- **Automorphism Orbit-Reduction Theorem**:
    Given a raw-matrix-verified orbit decomposition `(gens, orbits, words)`, if for
    every orbit `oi` no minimum-weight nontrivial logical of weight `< d` contains
    `rep = orbits[oi][0]` while avoiding all earlier orbits `0 .. oi-1`, then
    NO nontrivial logical of weight `< d` exists anywhere in `F_2^n` (`d_X ≥ d`). -/
theorem aut_orbit_reduction {n d : Nat} {hx hz : List Nat}
    {gens : List AutGen} {orbits : List (List Nat)} {wordChunks : List (List (List Nat))}
    (hhz_bnd : ∀ r ∈ hz, BoundedMask n r)
    (horb : checkOrbitDecomposition n hx hz gens orbits wordChunks = true)
    (hper_orbit : ∀ oi (hoi : oi < orbits.length),
      let rep := orbits[oi].headD 0
      let exc := prevOrbitsMask orbits oi
      ¬ ∃ v, IsMinNontrivial n hx hz v ∧ popcount n v < d ∧
             Nat.testBit v rep = true ∧ (v &&& exc) = 0) :
    ∀ u, IsNontrivialLogical n hx hz u → d ≤ popcount n u := by
  intro u hu
  apply Classical.byContradiction
  intro hlt
  have hlt_nat : popcount n u < d := Nat.lt_of_not_le hlt
  obtain ⟨v, hv_min, hv_lt⟩ := exists_min_nontrivial_lt ⟨u, hu, hlt_nat⟩
  simp only [checkOrbitDecomposition, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at horb
  rcases horb with ⟨⟨⟨⟨⟨hn256, hgens_aut⟩, horb_info⟩, hgens_pres⟩, hcov_eq⟩, hwords⟩
  have hdist : ∀ orb ∈ orbits, allDistinct orb = true :=
    fun orb horb_m => allDistinct_of_strictAsc (horb_info orb horb_m).1.2
  have hv_ne0 : v ≠ 0 := by
    intro h0; subst h0; exact hv_min.1.2.2 InRowSpan.zero
  have hex_bit : ∃ q, q < n ∧ Nat.testBit v q = true := by
    apply Classical.byContradiction
    intro hall
    apply hv_ne0
    apply boundedMask_eq_zero_of_testBit hv_min.1.1
    intro i hi
    cases hb : Nat.testBit v i
    · rfl
    · exact absurd ⟨i, hi, hb⟩ hall
  have hex_orb : ∃ oi, ∃ (hoi : oi < orbits.length), ∃ q ∈ orbits[oi], Nat.testBit v q = true := by
    rcases hex_bit with ⟨q, hqn, hvq⟩
    have hfull : Nat.testBit ((1 <<< n) - 1) q = true := by
      have h1 : (1 <<< n) = 2 ^ n := by simp [Nat.shiftLeft_eq]
      rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hqn
    have hbit_u : Nat.testBit (orbits.foldl (fun acc orb => acc ||| bitMask orb) 0) q = true := by
      rw [hcov_eq]; exact hfull
    have hmem_u : ∀ (ls : List (List Nat)) (acc : Nat),
        (∀ orb ∈ ls, allDistinct orb = true) →
        Nat.testBit (ls.foldl (fun a orb => a ||| bitMask orb) acc) q = true →
        Nat.testBit acc q = true ∨ ∃ orb ∈ ls, q ∈ orb := by
      intro ls; induction ls with
      | nil => intro acc _ h; exact Or.inl h
      | cons o rest ih =>
        intro acc hd h; simp only [List.foldl_cons] at h
        cases ih (acc ||| bitMask o) (fun x hx => hd x (List.mem_cons_of_mem _ hx)) h with
        | inl h1 =>
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_bitMask_mem (hd o (List.mem_cons_self ..)),
              List.contains_iff_mem] at h1
          cases h1 with
          | inl ha => exact Or.inl ha
          | inr ho => exact Or.inr ⟨o, List.mem_cons_self .., ho⟩
        | inr hex =>
          rcases hex with ⟨orb, horb, hqo⟩
          exact Or.inr ⟨orb, List.mem_cons_of_mem _ horb, hqo⟩
    cases hmem_u orbits 0 hdist hbit_u with
    | inl h0 => rw [Nat.zero_testBit] at h0; exact Bool.noConfusion h0
    | inr hex =>
      rcases hex with ⟨orb, horb_mem, hq_orb⟩
      obtain ⟨oi, hoi, rfl⟩ := List.getElem_of_mem horb_mem
      exact ⟨oi, hoi, q, hq_orb, hvq⟩
  have hmin_orb : ∃ oi, ∃ (hoi : oi < orbits.length),
      (∃ q ∈ orbits[oi], Nat.testBit v q = true) ∧
      (∀ oj (hoj : oj < oi), ∀ x ∈ orbits[oj], Nat.testBit v x = false) := by
    have aux : ∀ k, (∃ oi, ∃ (hoi : oi < orbits.length), oi ≤ k ∧ ∃ q ∈ orbits[oi], Nat.testBit v q = true) →
        ∃ oi, ∃ (hoi : oi < orbits.length),
          (∃ q ∈ orbits[oi], Nat.testBit v q = true) ∧
          (∀ oj (hoj : oj < oi), ∀ x ∈ orbits[oj], Nat.testBit v x = false) := by
      intro k
      induction k with
      | zero =>
        rintro ⟨oi, hoi, hle, hq⟩
        have : oi = 0 := by omega
        subst this
        exact ⟨0, hoi, hq, fun oj hoj => by omega⟩
      | succ m ih =>
        rintro ⟨oi, hoi, hle, hq⟩
        by_cases hexm : ∃ oi', ∃ (hoi' : oi' < orbits.length), oi' ≤ m ∧ ∃ q ∈ orbits[oi'], Nat.testBit v q = true
        · exact ih hexm
        · refine ⟨oi, hoi, hq, fun oj hoj x hxoj => ?_⟩
          cases hb : Nat.testBit v x
          · rfl
          · exfalso
            apply hexm
            exact ⟨oj, by omega, by omega, x, hxoj, hb⟩
    rcases hex_orb with ⟨oi, hoi, hq⟩
    exact aux oi ⟨oi, hoi, Nat.le_refl oi, hq⟩
  rcases hmin_orb with ⟨oi, hoi, ⟨q, hq_orb, hvq⟩, hprev_zero⟩
  have hqn : q < n := (horb_info orbits[oi] (List.getElem_mem hoi)).2 q hq_orb
  have hword_q := hwords orbits[oi] (List.getElem_mem hoi) q hq_orb
  let w := chunkGet wordChunks [] q
  have hstep : ∀ (word : List Nat) (curV : Nat) (curQ : Nat),
      (∀ gi ∈ word, gi < gens.length) →
      curQ < n →
      IsMinNontrivial n hx hz curV →
      popcount n curV < d →
      Nat.testBit curV curQ = true →
      (∀ oj (hoj : oj < oi), ∀ x ∈ orbits[oj], Nat.testBit curV x = false) →
      let finalV := applyWordMask n gens word curV
      let finalQ := applyWordIdx gens word curQ
      IsMinNontrivial n hx hz finalV ∧ popcount n finalV < d ∧
        Nat.testBit finalV finalQ = true ∧
        (∀ oj (hoj : oj < oi), ∀ x ∈ orbits[oj], Nat.testBit finalV x = false) := by
    intro word
    induction word with
    | nil =>
      intro curV curQ _ _ hmin hltV hbit hprev
      exact ⟨hmin, hltV, hbit, hprev⟩
    | cons gi rest ih =>
      intro curV curQ hgi_all hq_lt hmin hltV hbit hprev
      simp only [applyWordMask, applyWordIdx, List.foldl_cons]
      have hgi : gi < gens.length := hgi_all gi (List.mem_cons_self ..)
      have hrest : ∀ g ∈ rest, g < gens.length := fun g hg => hgi_all g (List.mem_cons_of_mem _ hg)
      have hg_eq : gens.getD gi ([], []) = gens[gi] := by simp [List.getD, hgi]
      have hg_mem : gens.getD gi ([], []) ∈ gens := by rw [hg_eq]; exact List.getElem_mem hgi
      have hg_aut : checkAutGen n hx hz (gens.getD gi ([], [])) = true := hgens_aut _ hg_mem
      have hg_pres_all := hgens_pres _ hg_mem
      have hpi_b : checkPermInvFn n (chunkGet (gens.getD gi ([], [])).1 0) (chunkGet (gens.getD gi ([], [])).2 0) = true := by
        simp only [checkAutGen, Bool.and_eq_true] at hg_aut
        exact hg_aut.1.1.1.1
      have ⟨_, hpinv⟩ := checkPermInvFn_sound hpi_b
      have ⟨hmin', hpop'⟩ := autGen_preserves_minNontrivial hhz_bnd hg_aut hmin
      have hq'_lt : chunkGet (gens.getD gi ([], [])).1 0 curQ < n := (hpinv curQ hq_lt).1
      have hbit' : Nat.testBit (applyPerm n (chunkGet (gens.getD gi ([], [])).1 0) curV)
          (chunkGet (gens.getD gi ([], [])).1 0 curQ) = true := by
        rw [testBit_applyPerm hpinv]
        simp only [hq'_lt, ↓reduceIte, (hpinv curQ hq_lt).2.2.1]
        exact hbit
      have hprev' : ∀ oj (hoj : oj < oi), ∀ x ∈ orbits[oj],
          Nat.testBit (applyPerm n (chunkGet (gens.getD gi ([], [])).1 0) curV) x = false := by
        intro oj hoj x hxoj
        have hoj_len : oj < orbits.length := by omega
        have hxn : x < n := (horb_info orbits[oj] (List.getElem_mem hoj_len)).2 x hxoj
        rw [testBit_applyPerm hpinv]
        simp only [hxn, ↓reduceIte]
        have hinv_bit : Nat.testBit (bitMask orbits[oj]) (chunkGet (gens.getD gi ([], [])).2 0 x) = true :=
          (hg_pres_all orbits[oj] (List.getElem_mem hoj_len) x hxoj).2
        rw [testBit_bitMask_mem (hdist orbits[oj] (List.getElem_mem hoj_len)),
            List.contains_iff_mem] at hinv_bit
        exact hprev oj hoj (chunkGet (gens.getD gi ([], [])).2 0 x) hinv_bit
      exact ih (applyPerm n (chunkGet (gens.getD gi ([], [])).1 0) curV)
        (chunkGet (gens.getD gi ([], [])).1 0 curQ) hrest hq'_lt hmin' (by omega) hbit' hprev'
  have ⟨hf_min, hf_lt, hf_bit, hf_prev⟩ := hstep w v q hword_q.1 hqn hv_min hv_lt hvq hprev_zero
  apply hper_orbit oi hoi
  refine ⟨applyWordMask n gens w v, hf_min, hf_lt, ?_, ?_⟩
  · rw [← hword_q.2]
    exact hf_bit
  · apply boundedMask_eq_zero_of_testBit (boundedMask_and_left hf_min.1.1)
    intro i _
    rw [Nat.testBit_and]
    cases hm : Nat.testBit (prevOrbitsMask orbits oi) i
    · exact Bool.and_false _
    · obtain ⟨oj, _, hoj_lt, hi_mem⟩ := (testBit_prevOrbitsMask hdist).mp hm
      rw [hf_prev oj hoj_lt i hi_mem]
      rfl

/-! ### 3. Pure-Kernel Binary Trie & Exact Connected-DFS Lower-Bound Prover -/

/-- Depth-bounded binary trie giving O(log n) lookup in pure Lean 4 kernel WHNF
    (avoiding O(n) `List` traversal inside `by decide`). -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

/-- O(depth) kernel lookup in `BTree` using the low `depth` bits of `idx`. -/
def BTree.get {α : Type} : Nat → BTree α → α → Nat → α
  | _, .leaf a, _, _ => a
  | 0, _, d, _ => d
  | k + 1, .node l r, d, idx =>
    if idx &&& 1 == 0 then BTree.get k l d (idx >>> 1)
    else BTree.get k r d (idx >>> 1)

/-- Build a depth-`k` binary trie from a function `f : Nat → α` on `0 .. 2^k - 1`. -/
def BTree.build {α : Type} : Nat → (Nat → α) → BTree α
  | 0, f => .leaf (f 0)
  | k + 1, f => .node (BTree.build k (fun i => f (2 * i)))
                      (BTree.build k (fun i => f (2 * i + 1)))

theorem BTree.get_build {α : Type} (k : Nat) (f : Nat → α) (d : α) (idx : Nat)
    (hidx : idx < 2 ^ k) :
    BTree.get k (BTree.build k f) d idx = f idx := by
  induction k generalizing f idx with
  | zero =>
    have : idx = 0 := by simpa using hidx
    subst this
    rfl
  | succ m ih =>
    simp only [BTree.build, BTree.get]
    have hshift : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
    have hand : idx &&& 1 = idx % 2 := by
      exact Nat.and_two_pow_sub_one_eq_mod idx 1
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by omega
    rw [hand, hshift]
    by_cases heven : idx % 2 = 0
    · have hbeq : (idx % 2 == 0) = true := beq_iff_eq.mpr heven
      rw [hbeq]; simp only [↓reduceIte]
      rw [ih (fun i => f (2 * i)) (idx / 2) (by omega)]
      congr 1; omega
    · have hbeq : (idx % 2 == 0) = false := beq_false_of_ne heven
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun i => f (2 * i + 1)) (idx / 2) (by omega)]
      congr 1; omega

/-- Strict ascending sorted list predicate (implies duplicate-free). -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictSorted (b :: rest)

/-- Insert or remove `x` in a strictly sorted `List Nat` (XOR-toggle on active odd checks). -/
def toggleSorted : List Nat → Nat → List Nat
  | [], x => [x]
  | h :: t, x =>
    if x < h then x :: h :: t
    else if x == h then t
    else h :: toggleSorted t x

theorem strictSorted_cons_iff {a : Nat} {l : List Nat} :
    StrictSorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ StrictSorted l := by
  induction l generalizing a with
  | nil => simp [StrictSorted]
  | cons b rest ih =>
    simp only [StrictSorted]
    constructor
    · rintro ⟨hab, hbs⟩
      have ⟨hbr, hrs⟩ := (ih (a := b)).mp hbs
      refine ⟨fun x hx => ?_, hbs⟩
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact hab
      | inr hr => exact Nat.lt_trans hab (hbr x hr)
    · rintro ⟨hall, hbs⟩
      exact ⟨hall b (List.mem_cons_self ..), hbs⟩

theorem toggleSorted_mem {l : List Nat} (hs : StrictSorted l) (x c : Nat) :
    (c ∈ toggleSorted l x) ↔ ((c ∈ l) ≠ (c = x)) := by
  induction l with
  | nil =>
    simp [toggleSorted]
  | cons h t ih =>
    have ⟨hless, hts⟩ := strictSorted_cons_iff.mp hs
    simp only [toggleSorted]
    by_cases hlt : x < h
    · simp only [hlt, ↓reduceIte, List.mem_cons]
      have hx_not_in_t : x ∉ t := fun hxt => by have := hless x hxt; omega
      by_cases hcx : c = x
      · subst hcx
        have hne : c ≠ h := by omega
        simp [hne, hx_not_in_t]
      · by_cases hch : c = h
        · subst hch; simp [hcx]
        · by_cases hct : c ∈ t <;> simp [hcx, hch, hct]
    · by_cases heq : x = h
      · subst heq
        have hbeq : (x == x) = true := by simp
        simp only [hlt, ↓reduceIte, hbeq]
        have hx_not_in_t : x ∉ t := fun hxt => by have := hless x hxt; omega
        by_cases hcx : c = x
        · subst hcx; simp [hx_not_in_t]
        · by_cases hct : c ∈ t <;> simp [hcx, hct]
      · have hbeq : (x == h) = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, List.mem_cons]
        rw [ih hts]
        by_cases hch : c = h
        · subst hch
          have hne : c ≠ x := Ne.symm heq
          have hc_not_in_t : c ∉ t := fun hct => by have := hless c hct; omega
          simp [hne, hc_not_in_t]
        · by_cases hcx : c = x
          · subst hcx
            by_cases hct : c ∈ t <;> simp [heq, hct]
          · by_cases hct : c ∈ t <;> simp [hch, hcx, hct]

theorem toggleSorted_strictSorted {l : List Nat} (hs : StrictSorted l) (x : Nat) :
    StrictSorted (toggleSorted l x) := by
  induction l with
  | nil => trivial
  | cons h t ih =>
    have ⟨hless, hts⟩ := strictSorted_cons_iff.mp hs
    simp only [toggleSorted]
    by_cases hlt : x < h
    · simp only [hlt, ↓reduceIte]
      exact ⟨hlt, hs⟩
    · by_cases heq : x = h
      · subst heq
        have hbeq : (x == x) = true := by simp
        simp only [hlt, ↓reduceIte, hbeq]
        exact hts
      · have hbeq : (x == h) = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true]
        apply strictSorted_cons_iff.mpr
        refine ⟨fun y hy => ?_, ih hts⟩
        have hmem := (toggleSorted_mem hts x y).mp hy
        by_cases hyx : y = x
        · omega
        · have hyt : y ∈ t := by
            apply Classical.byContradiction
            intro hnt
            exact hmem (propext (iff_of_false hnt hyx))
          exact hless y hyt

theorem strictSorted_nodup {l : List Nat} (hs : StrictSorted l) : List.Pairwise (· ≠ ·) l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have ⟨hless, hrs⟩ := strictSorted_cons_iff.mp hs
    apply List.Pairwise.cons
    · intro x hx heq; subst heq; have := hless a hx; omega
    · exact ih hrs

/-- Fast sparse F_2 dot product of `incList` (length <= d) with mask `l`. -/
def dotIncList (incList : List Nat) (l : Nat) : Bool :=
  incList.foldl (fun acc q => xor acc (Nat.testBit l q)) false

theorem dotIncList_eq_dotF2 {n : Nat} {incList : List Nat} {l : Nat}
    (hdist : allDistinct incList = true)
    (hbnd : ∀ q ∈ incList, q < n) :
    dotIncList incList l = dotF2 n l (bitMask incList) := by
  unfold dotIncList bitMask
  have aux : ∀ (xs : List Nat) (accB : Bool) (accM : Nat),
      allDistinct xs = true →
      (∀ q ∈ xs, q < n) →
      (∀ q ∈ xs, Nat.testBit accM q = false) →
      dotF2 n l accM = accB →
      xs.foldl (fun a q => xor a (Nat.testBit l q)) accB =
        dotF2 n l (xs.foldl (fun m q => m ^^^ (1 <<< q)) accM) := by
    intro xs
    induction xs with
    | nil => intro accB accM _ _ _ heq; exact heq.symm
    | cons x rest ih =>
      intro accB accM hd hb ha heq
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
      simp only [List.foldl_cons]
      have hxlt : x < n := hb x (List.mem_cons_self ..)
      have hrest_b : ∀ q ∈ rest, q < n := fun q hq => hb q (List.mem_cons_of_mem _ hq)
      have hrest_a : ∀ q ∈ rest, Nat.testBit (accM ^^^ (1 <<< x)) q = false := by
        intro q hq
        rw [Nat.testBit_xor, ha q (List.mem_cons_of_mem _ hq), testBit_one_shiftLeft]
        have hne : q ≠ x := by
          intro hqx; subst hqx
          have := List.contains_iff_mem.mpr hq
          rw [this] at hd; exact Bool.noConfusion hd.1
        simp [hne]
      have hdot_single : dotF2 n l (1 <<< x) = Nat.testBit l x := by
        rw [dotF2_comm]
        apply dotF2_single_bit hxlt
        · intro i _ hne
          rw [testBit_one_shiftLeft, decide_eq_false hne]
          rfl
        · rw [testBit_one_shiftLeft]; exact decide_eq_true rfl
      apply ih (xor accB (Nat.testBit l x)) (accM ^^^ (1 <<< x)) hd.2 hrest_b hrest_a
      rw [dotF2_xor_right, heq, hdot_single]
  rw [xorMap8_eq_foldl]
  exact aux incList false 0 hdist hbnd (fun _ _ => Nat.zero_testBit _) (dotF2_zero_right n l)

private def sumQAux (hz : List Nat) (rem : Nat) (l : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumQAux hz rem l k +
      (if Nat.testBit rem k then (l.filter (fun c => Nat.testBit (hz.getD c 0) k)).length else 0)

/-- Exact pigeonhole lemma for odd checks:
    If `oddList` is duplicate-free, every `c ∈ oddList` has `c < m` and contains at least
    one 1-bit `q < n` of `rem`, and every qubit `q < n` belongs to at most `maxColDeg`
    checks `c < m`, then `oddList.length ≤ popcount n rem * maxColDeg`. -/
theorem odd_checks_pigeonhole {n m maxColDeg : Nat} {hz : List Nat} {oddList : List Nat} {rem : Nat}
    (hnodup : List.Pairwise (· ≠ ·) oddList)
    (hodd_hit : ∀ c ∈ oddList, c < m ∧ ∃ q, q < n ∧ Nat.testBit rem q = true ∧ Nat.testBit (hz.getD c 0) q = true)
    (hcol_deg : ∀ q, q < n → ((List.range m).filter (fun c => Nat.testBit (hz.getD c 0) q)).length ≤ maxColDeg) :
    oddList.length ≤ popcount n rem * maxColDeg := by
  have hcnt_le : ∀ q, q < n → (oddList.filter (fun c => Nat.testBit (hz.getD c 0) q)).length ≤ maxColDeg := by
    intro q hq
    have hsub_len : ∀ (l1 l2 : List Nat), List.Pairwise (· ≠ ·) l1 → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a rest ih =>
        intro l2 hpw hsub
        have hpw' := List.pairwise_cons.mp hpw
        have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
        have hsub' : ∀ x ∈ rest, x ∈ l2.erase a := by
          intro x hx
          have hne : x ≠ a := Ne.symm (hpw'.1 x hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
        have hle := ih (l2.erase a) hpw'.2 hsub'
        have herase_len : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha]
          have hpos : 0 < l2.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega
    have hfilt_nd : List.Pairwise (· ≠ ·) (oddList.filter (fun c => Nat.testBit (hz.getD c 0) q)) :=
      List.Pairwise.filter _ hnodup
    have hfilt_sub : ∀ c ∈ oddList.filter (fun c => Nat.testBit (hz.getD c 0) q),
        c ∈ (List.range m).filter (fun c => Nat.testBit (hz.getD c 0) q) := by
      intro c hc
      rw [List.mem_filter] at hc ⊢
      exact ⟨List.mem_range.mpr (hodd_hit c hc.1).1, hc.2⟩
    exact Nat.le_trans (hsub_len _ _ hfilt_nd hfilt_sub) (hcol_deg q hq)
  have hupper : ∀ k, k ≤ n → sumQAux hz rem oddList k ≤ popcount k rem * maxColDeg := by
    intro k
    induction k with
    | zero => intro _; simp [sumQAux, popcount]
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      simp only [sumQAux, popcount]
      cases hb : Nat.testBit rem r
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hih
      · simp only [↓reduceIte]
        have hcr := hcnt_le r (by omega)
        have hmul : (popcount r rem + 1) * maxColDeg = popcount r rem * maxColDeg + maxColDeg := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  let sumC (l : List Nat) (k : Nat) : Nat :=
    l.foldl (fun acc c => acc + ((List.range k).filter (fun q => Nat.testBit rem q && Nat.testBit (hz.getD c 0) q)).length) 0
  have hsum_eq : ∀ k (l : List Nat), sumQAux hz rem l k = sumC l k := by
    intro k
    induction k with
    | zero =>
      intro l
      simp only [sumQAux, sumC, List.range_zero, List.filter_nil, List.length_nil]
      have h0 : ∀ (xs : List Nat) (acc : Nat), xs.foldl (fun a _ => a + 0) acc = acc := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons _ rest ihr => intro acc; simp only [List.foldl_cons, Nat.add_zero]; exact ihr acc
      exact (h0 l 0).symm
    | succ r ih =>
      intro l
      have hih := ih l
      have hadd_shift : ∀ (ys : List Nat) (f : Nat → Nat) (a b : Nat),
          ys.foldl (fun s x => s + f x) (a + b) = ys.foldl (fun s x => s + f x) a + b := by
        intro ys f
        induction ys with
        | nil => intro a b; rfl
        | cons y ry ihy =>
          intro a b
          simp only [List.foldl_cons]
          rw [Nat.add_right_comm a b (f y), ihy (a + f y) b]
      have hstep_c : ∀ (xs : List Nat) (acc : Nat),
          xs.foldl (fun a c => a + ((List.range (r + 1)).filter (fun q => Nat.testBit rem q && Nat.testBit (hz.getD c 0) q)).length) acc =
          xs.foldl (fun a c => a + ((List.range r).filter (fun q => Nat.testBit rem q && Nat.testBit (hz.getD c 0) q)).length) acc +
          (if Nat.testBit rem r then (xs.filter (fun c => Nat.testBit (hz.getD c 0) r)).length else 0) := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons c rest ihr =>
          intro acc
          simp only [List.foldl_cons]
          rw [ihr]
          simp only [List.range_succ, List.filter_append, List.length_append,
            List.filter_cons, List.filter_nil]
          cases hrem : Nat.testBit rem r <;> cases hcz : Nat.testBit (hz.getD c 0) r
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
          · simp only [Bool.and_true, ↓reduceIte, List.length_cons,
              List.length_nil, Nat.zero_add]
            rw [← Nat.add_assoc, hadd_shift]
            omega
      simp only [sumQAux]
      rw [hih]
      unfold sumC
      rw [hstep_c l 0]
  have hsumC_ge : ∀ (l : List Nat),
      (∀ c ∈ l, ∃ q, q < n ∧ Nat.testBit rem q = true ∧ Nat.testBit (hz.getD c 0) q = true) →
      l.length ≤ sumC l n := by
    intro l
    unfold sumC
    suffices ∀ (xs : List Nat) (acc : Nat),
        (∀ c ∈ xs, ∃ q, q < n ∧ Nat.testBit rem q = true ∧ Nat.testBit (hz.getD c 0) q = true) →
        acc + xs.length ≤ xs.foldl (fun a c => a + ((List.range n).filter (fun q => Nat.testBit rem q && Nat.testBit (hz.getD c 0) q)).length) acc by
      intro hl; have h := this l 0 hl; omega
    intro xs
    induction xs with
    | nil => intro acc _; simp
    | cons c rest ih =>
      intro acc hall
      obtain ⟨q, hqn, hremq, hczq⟩ := hall c (List.mem_cons_self ..)
      have hpos : 1 ≤ ((List.range n).filter (fun q => Nat.testBit rem q && Nat.testBit (hz.getD c 0) q)).length := by
        apply List.length_pos_of_mem (a := q)
        rw [List.mem_filter, List.mem_range]
        exact ⟨hqn, by rw [hremq, hczq]; rfl⟩
      simp only [List.foldl_cons, List.length_cons]
      have hih := ih (acc + ((List.range n).filter (fun q => Nat.testBit rem q && Nat.testBit (hz.getD c 0) q)).length)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      omega
  have hsq_eq : sumQAux hz rem oddList n = sumC oddList n := hsum_eq n oddList
  have hlb : oddList.length ≤ sumC oddList n :=
    hsumC_ge oddList (fun c hc => (hodd_hit c hc).2)
  have hub : sumQAux hz rem oddList n ≤ popcount n rem * maxColDeg := hupper n (Nat.le_refl n)
  omega

/-- Pick the active odd check in `oddList` with the fewest free qubits (MRV).
    Returns `some (bestCheck, freeQubits)`. -/
def pickBestOddCheck (rowTree : BTree (List Nat)) (fixed : Nat) (oddList : List Nat) :
    Option (Nat × List Nat) :=
  let rec go : List Nat → Option (Nat × List Nat) → Option (Nat × List Nat)
    | [], best => best
    | c :: rest, best =>
      let supp := BTree.get 8 rowTree [] c
      let free := supp.filter (fun q => !Nat.testBit fixed q)
      if free.isEmpty then some (c, [])
      else
        let best' := match best with
          | none => some (c, free)
          | some (_, bf) => if free.length < bf.length then some (c, free) else best
        if free.length == 1 then best'
        else go rest best'
  go oddList none

theorem pickBestOddCheck_spec {rowTree : BTree (List Nat)} {fixed : Nat} {oddList : List Nat}
    {c : Nat} {free : List Nat}
    (h : pickBestOddCheck rowTree fixed oddList = some (c, free)) :
    c ∈ oddList ∧ free = (BTree.get 8 rowTree [] c).filter (fun q => !Nat.testBit fixed q) := by
  unfold pickBestOddCheck at h
  have aux : ∀ (todo : List Nat) (best : Option (Nat × List Nat)),
      (∀ cb fb, best = some (cb, fb) →
        cb ∈ oddList ∧ fb = (BTree.get 8 rowTree [] cb).filter (fun q => !Nat.testBit fixed q)) →
      (∀ x ∈ todo, x ∈ oddList) →
      pickBestOddCheck.go rowTree fixed todo best = some (c, free) →
      c ∈ oddList ∧ free = (BTree.get 8 rowTree [] c).filter (fun q => !Nat.testBit fixed q) := by
    intro todo
    induction todo with
    | nil =>
      intro best hbest _ hres
      exact hbest c free hres
    | cons x rest ih =>
      intro best hbest hsub hres
      simp only [pickBestOddCheck.go] at hres
      let supp := BTree.get 8 rowTree [] x
      let fx := supp.filter (fun q => !Nat.testBit fixed q)
      have hx_mem : x ∈ oddList := hsub x (List.mem_cons_self ..)
      have hrest_sub : ∀ y ∈ rest, y ∈ oddList := fun y hy => hsub y (List.mem_cons_of_mem _ hy)
      by_cases hemp : fx.isEmpty = true
      · simp only [fx, supp] at hemp
        simp only [hemp, ↓reduceIte] at hres
        injection hres with hp
        injection hp with hc hfree
        subst hc; subst hfree
        have hnil : (BTree.get 8 rowTree [] x).filter (fun q => !Nat.testBit fixed q) = [] :=
          List.isEmpty_iff.mp hemp
        exact ⟨hx_mem, hnil.symm⟩
      · simp only [fx, supp] at hemp
        simp only [hemp] at hres
        let best' := match best with
          | none => some (x, fx)
          | some (_, bf) => if fx.length < bf.length then some (x, fx) else best
        have hbest' : ∀ cb fb, best' = some (cb, fb) →
            cb ∈ oddList ∧ fb = (BTree.get 8 rowTree [] cb).filter (fun q => !Nat.testBit fixed q) := by
          intro cb fb hb'
          dsimp [best'] at hb'
          cases hbm : best with
          | none =>
            rw [hbm] at hb'
            injection hb' with hp; injection hp with h1 h2
            subst h1; subst h2
            exact ⟨hx_mem, rfl⟩
          | some p =>
            rw [hbm] at hb'
            dsimp only at hb'
            by_cases hlt : fx.length < p.2.length
            · simp only [hlt, ↓reduceIte] at hb'
              injection hb' with hp; injection hp with h1 h2
              subst h1; subst h2
              exact ⟨hx_mem, rfl⟩
            · simp only [hlt, ↓reduceIte] at hb'
              exact hbest cb fb (by rw [hbm, hb'])
        by_cases hone : (fx.length == 1) = true
        · simp only [fx, supp] at hone
          simp only [hone, ↓reduceIte] at hres
          exact hbest' c free hres
        · simp only [fx, supp] at hone
          simp only [hone] at hres
          exact ih best' hbest' hrest_sub hres
  exact aux oddList none (fun _ _ h => nomatch h) (fun _ h => h) h

/-- Non-mutual structurally recursive branch helper for `connectedDFS`, ensuring
    100% pure-kernel WHNF reduction (zero `WellFounded.fix`). -/
def branchFreeAux (go : Nat → Nat → List Nat → List Nat → Bool)
    (colTree : BTree (List Nat)) (inc : Nat) (incList oddList : List Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | curExc, q :: qs =>
    let inc' := inc ||| (1 <<< q)
    let odd' := (BTree.get 8 colTree [] q).foldl toggleSorted oddList
    go inc' curExc (q :: incList) odd' &&
      branchFreeAux go colTree inc incList oddList (curExc ||| (1 <<< q)) qs

/-- Pure-kernel Connected-Codeword DFS Lower-Bound Checker.
    Structurally recursive on `remBudget` (depth <= d - 1 <= 15; NEVER hits maxRecDepth
    and reduces directly in Lean 4's pure kernel via `by decide`!).
    Returns `true` ONLY when NO minimum-weight nontrivial logical `v` with
      `inc ⊆ v`, `v ∩ exc = ∅`, `popcount n v ≤ incList.length + remBudget`
    can exist! -/
def connectedDFS (maxColDeg : Nat) (rowTree colTree : BTree (List Nat)) (lzMasks : List Nat) :
    Nat → Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, incList, oddList =>
    if oddList.isEmpty then
      lzMasks.all fun l => !dotIncList incList l
    else
      true
  | rem + 1, inc, exc, incList, oddList =>
    if oddList.isEmpty then
      lzMasks.all fun l => !dotIncList incList l
    else if oddList.length > (rem + 1) * maxColDeg then
      true
    else
      match pickBestOddCheck rowTree (inc ||| exc) oddList with
      | none => false
      | some (_, []) => true
      | some (_, freeQs) =>
        branchFreeAux (connectedDFS maxColDeg rowTree colTree lzMasks rem)
          colTree inc incList oddList exc freeQs

/-- Build the depth-8 binary tries and check that the sparse row/column representations
    match `hz` bit-for-bit with column degree `<= maxColDeg`.
    Uses 16-chunked `colChunks` and `allRange 8` (recursion depth <= 32 for n <= 256). -/
def checkSparseMatch (n maxColDeg : Nat) (hz : List Nat)
    (hzSupps : List (List Nat)) (colChunks : List (List (List Nat))) : Bool :=
  (n ≤ 256) && (hz.length ≤ 256) &&
  (hzSupps.length == hz.length) &&
  (allRange 8 0 hz.length fun c =>
    let supp := hzSupps.getD c []
    allDistinct supp && (supp.all fun q => q < n) && (bitMask supp == hz.getD c 0)) &&
  (allRange 8 0 n fun q =>
    let cs := chunkGet colChunks [] q
    allDistinct cs && (cs.length ≤ maxColDeg) &&
    (cs.all fun c => c < hz.length) &&
    (allRange 8 0 hz.length fun c => cs.contains c == Nat.testBit (hz.getD c 0) q))

/-- Pure-kernel DFS runner over all orbit representatives (with earlier-orbit exclusion). -/
def checkConnectedDFSOrbits (d maxColDeg : Nat) (lz : List Nat)
    (hzSupps : List (List Nat)) (colChunks : List (List (List Nat))) (orbits : List (List Nat)) : Bool :=
  if d ≤ 1 then true
  else
    let rowTree := BTree.build 8 (fun c => hzSupps.getD c [])
    let colTree := BTree.build 8 (fun q => chunkGet colChunks [] q)
    let maxWt := d - 1
    (orbits.length ≤ 256) &&
    allRange 8 0 orbits.length fun oi =>
      let rep := (orbits.getD oi []).headD 0
      let exc := prevOrbitsMask orbits oi
      let odd0 := (BTree.get 8 colTree [] rep).foldl toggleSorted []
      connectedDFS maxColDeg rowTree colTree lz (maxWt - 1) (1 <<< rep) exc [rep] odd0

/-- Complete pure-kernel orbit-reduced Connected-Codeword exact lower-bound checker! -/
def checkConnectedLowerBound (n d maxColDeg : Nat)
    (hx hz lz : List Nat)
    (hzSupps : List (List Nat)) (colChunks : List (List (List Nat)))
    (gens : List AutGen) (orbits : List (List Nat)) (wordChunks : List (List (List Nat))) : Bool :=
  if d ≤ 1 then true
  else
    checkSparseMatch n maxColDeg hz hzSupps colChunks &&
    checkOrbitDecomposition n hx hz gens orbits wordChunks &&
    checkConnectedDFSOrbits d maxColDeg lz hzSupps colChunks orbits

/-- Clean helper for toggling `oddList` by `cs = colSupps[q]` when adding fresh qubit `q` to `inc`. -/
theorem foldl_toggleSorted_update {n m : Nat} {hz : List Nat} {cs oddList : List Nat} {inc q : Nat}
    (hq : q < n) (hq_fresh : Nat.testBit inc q = false)
    (hodd_s : StrictSorted oddList)
    (hodd_inv : ∀ c, c ∈ oddList ↔ c < m ∧ dotF2 n (hz.getD c 0) inc = true)
    (hcs_dist : allDistinct cs = true)
    (hcs_spec : ∀ c, c < m → cs.contains c = Nat.testBit (hz.getD c 0) q)
    (hcs_bnd : ∀ c ∈ cs, c < m) :
    let odd' := cs.foldl toggleSorted oddList
    StrictSorted odd' ∧
      (∀ c, c ∈ odd' ↔ c < m ∧ dotF2 n (hz.getD c 0) (inc ||| (1 <<< q)) = true) := by
  have hor_xor : inc ||| (1 <<< q) = inc ^^^ (1 <<< q) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hi : i = q
    · subst hi; rw [hq_fresh]; simp
    · simp [hi]
  have hdot_upd : ∀ c, c < m →
      dotF2 n (hz.getD c 0) (inc ||| (1 <<< q)) =
        xor (dotF2 n (hz.getD c 0) inc) (Nat.testBit (hz.getD c 0) q) := by
    intro c _
    rw [hor_xor, dotF2_xor_right]
    congr 1
    rw [dotF2_comm]
    apply dotF2_single_bit hq
    · intro i _ hne
      rw [testBit_one_shiftLeft, decide_eq_false hne]; rfl
    · rw [testBit_one_shiftLeft]; exact decide_eq_true rfl
  -- General foldl lemma over distinct `xs`
  have aux : ∀ (xs : List Nat) (cur : List Nat),
      StrictSorted cur →
      allDistinct xs = true →
      StrictSorted (xs.foldl toggleSorted cur) ∧
        ∀ c, c ∈ xs.foldl toggleSorted cur ↔ ((c ∈ cur) ≠ (c ∈ xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro cur hs _
      exact ⟨hs, fun c => by simp⟩
    | cons x rest ih =>
      intro cur hs hd
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
      simp only [List.foldl_cons]
      have ⟨hs', hmem'⟩ := ih (toggleSorted cur x) (toggleSorted_strictSorted hs x) hd.2
      refine ⟨hs', fun c => ?_⟩
      rw [hmem' c, toggleSorted_mem hs x c, List.mem_cons]
      have hx_not_rest : x ∉ rest := fun h => by
        have := List.contains_iff_mem.mpr h
        rw [this] at hd; exact Bool.noConfusion hd.1
      by_cases hcx : c = x
      · subst hcx; simp [hx_not_rest]
      · simp [hcx]
  have ⟨hs', hmem'⟩ := aux cs oddList hodd_s hcs_dist
  refine ⟨hs', fun c => ?_⟩
  rw [hmem' c, hodd_inv c]
  by_cases hcm : c < m
  · rw [hdot_upd c hcm]
    have hcmem : (c ∈ cs) ↔ (Nat.testBit (hz.getD c 0) q = true) := by
      rw [← List.contains_iff_mem, hcs_spec c hcm]
    rw [hcmem]
    cases hd1 : dotF2 n (hz.getD c 0) inc <;> cases hb : Nat.testBit (hz.getD c 0) q
    · simp only [hcm, true_and, Bool.xor_false, Bool.false_eq_true, ne_eq, not_true_eq_false]
    · simp only [hcm, true_and, Bool.false_xor, Bool.false_eq_true, ne_eq]
      exact ⟨fun _ => trivial, fun _ h => by simp [h] at *⟩
    · simp only [hcm, true_and, Bool.xor_false, Bool.false_eq_true, ne_eq]
      exact ⟨fun _ => trivial, fun _ h => by simp [← h] at *⟩
    · simp only [hcm, true_and, Bool.xor_self, Bool.false_eq_true, ne_eq, not_true_eq_false]
  · have hnc : c ∉ cs := fun hc => hcm (hcs_bnd c hc)
    simp only [hcm, hnc, false_and, ne_eq, not_true_eq_false]

theorem connectedDFS_sound {n maxColDeg : Nat} {hx hz lz : List Nat}
    {hzSupps : List (List Nat)} {colChunks : List (List (List Nat))}
    (hmatch : checkSparseMatch n maxColDeg hz hzSupps colChunks = true)
    (hdual : ∀ v, BoundedMask n v → (InKernel n hz v ∧ InKernel n lz v) → InRowSpan hx v) :
    let rowTree := BTree.build 8 (fun c => hzSupps.getD c [])
    let colTree := BTree.build 8 (fun q => chunkGet colChunks [] q)
    ∀ (remBudget : Nat) (inc exc : Nat) (incList oddList : List Nat),
      inc ≠ 0 →
      BoundedMask n inc →
      inc = bitMask incList →
      allDistinct incList = true →
      (∀ q ∈ incList, q < n) →
      popcount n inc = incList.length →
      StrictSorted oddList →
      (∀ c, c ∈ oddList ↔ c < hz.length ∧ dotF2 n (hz.getD c 0) inc = true) →
      connectedDFS maxColDeg rowTree colTree lz remBudget inc exc incList oddList = true →
      ¬ ∃ v, IsMinNontrivial n hx hz v ∧
             popcount n v ≤ incList.length + remBudget ∧
             (inc &&& v) = inc ∧
             (v &&& exc) = 0 := by
  intro rowTree colTree
  simp only [checkSparseMatch, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hn256, hm256⟩, _⟩, hrows_r⟩, hcols_r⟩
  have hrows_m := allRange_sound (k := 8) (lo := 0) (hi := hz.length) (by omega) hrows_r
  have hcols_m := allRange_sound (k := 8) (lo := 0) (hi := n) (by omega) hcols_r
  have hrow_spec : ∀ c, c < hz.length →
      let supp := BTree.get 8 rowTree [] c
      allDistinct supp = true ∧ (∀ q ∈ supp, q < n) ∧ bitMask supp = hz.getD c 0 := by
    intro c hc
    have hlt256 : c < 2 ^ 8 := by omega
    have hget : BTree.get 8 rowTree [] c = hzSupps.getD c [] := BTree.get_build 8 _ [] c hlt256
    rw [hget]
    have h := hrows_m c (Nat.zero_le c) hc
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1, fun q hq => h.1.2 q hq, h.2⟩
  have hcol_spec : ∀ q, q < n →
      let cs := BTree.get 8 colTree [] q
      allDistinct cs = true ∧ cs.length ≤ maxColDeg ∧
        (∀ c, c < hz.length → cs.contains c = Nat.testBit (hz.getD c 0) q) ∧
        (∀ c ∈ cs, c < hz.length) := by
    intro q hq
    have hlt256 : q < 2 ^ 8 := by omega
    have hget : BTree.get 8 colTree [] q = chunkGet colChunks [] q := BTree.get_build 8 _ [] q hlt256
    rw [hget]
    have h := hcols_m q (Nat.zero_le q) hq
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hcs := allRange_sound (k := 8) (lo := 0) (hi := hz.length) (by omega) h.2
    refine ⟨h.1.1.1, h.1.1.2, fun c hc => ?_, fun c hc => h.1.2 c hc⟩
    have hc' := hcs c (Nat.zero_le c) hc
    exact beq_iff_eq.mp hc'
  have hcol_deg : ∀ q, q < n →
      ((List.range hz.length).filter (fun c => Nat.testBit (hz.getD c 0) q)).length ≤ maxColDeg := by
    intro q hq
    have ⟨hcd, hclen, hcspec, _⟩ := hcol_spec q hq
    -- Every c in (range m).filter (testBit hz[c] q) belongs to cs, and range m is pairwise distinct
    have hpw_range : List.Pairwise (· ≠ ·) ((List.range hz.length).filter (fun c => Nat.testBit (hz.getD c 0) q)) := by
      apply List.Pairwise.filter
      exact List.pairwise_lt_range.imp (fun h => Nat.ne_of_lt h)
    have hsub : ∀ c ∈ (List.range hz.length).filter (fun c => Nat.testBit (hz.getD c 0) q),
        c ∈ BTree.get 8 colTree [] q := by
      intro c hc
      rw [List.mem_filter, List.mem_range] at hc
      rw [← List.contains_iff_mem, hcspec c hc.1, hc.2]
    have hsub_len : ∀ (l1 l2 : List Nat), List.Pairwise (· ≠ ·) l1 → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a rest ih =>
        intro l2 hpw hs
        have hpw' := List.pairwise_cons.mp hpw
        have ha : a ∈ l2 := hs a (List.mem_cons_self ..)
        have hs' : ∀ x ∈ rest, x ∈ l2.erase a := fun x hx =>
          (List.mem_erase_of_ne (Ne.symm (hpw'.1 x hx))).mpr (hs x (List.mem_cons_of_mem _ hx))
        have hle := ih (l2.erase a) hpw'.2 hs'
        have hel : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha]
          have hpos : 0 < l2.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega
    exact Nat.le_trans (hsub_len _ _ hpw_range hsub) hclen
  -- Main structural induction on remBudget
  intro remBudget
  induction remBudget with
  | zero =>
    intro inc exc incList oddList hinc0 hincB hincEq hincD hincLt hincPop hoddS hoddInv hdfs
    rintro ⟨v, hv_min, hv_wt, hsub, _⟩
    unfold connectedDFS at hdfs
    by_cases hemp : oddList.isEmpty = true
    · simp only [hemp, ↓reduceIte] at hdfs
      have hnil : oddList = [] := List.isEmpty_iff.mp hemp
      have hinc_kz : InKernel n hz inc := by
        intro r hr
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hr
        have hget : hz.getD c 0 = hz[c] := by simp [List.getD, hc]
        cases hdot : dotF2 n hz[c] inc
        · rfl
        · have hmem : c ∈ oddList := (hoddInv c).mpr ⟨hc, by rw [hget]; exact hdot⟩
          rw [hnil] at hmem; cases hmem
      have hveq : inc = v := by
        apply Classical.byContradiction
        intro hne
        exact min_nontrivial_no_proper_subcodeword hv_min hsub hinc0 hne hinc_kz
      have hinc_klz : InKernel n lz inc := by
        simp only [List.all_eq_true, Bool.not_eq_true'] at hdfs
        intro l hl
        have hd := hdfs l hl
        rw [hincEq, ← dotIncList_eq_dotF2 hincD hincLt]
        exact hd
      have hspan : InRowSpan hx inc := hdual inc hincB ⟨hinc_kz, hinc_klz⟩
      rw [hveq] at hspan
      exact hv_min.1.2.2 hspan
    · have hlen_pos : 0 < oddList.length := by
        cases oddList with
        | nil => simp at hemp
        | cons _ _ => simp
      have hsplit := popcount_submask_split (n := n) hsub
      have hdiff0 : popcount n (v ^^^ inc) = 0 := by omega
      have hveq : v = inc := by
        have hxor0 : v ^^^ inc = 0 := (popcount_eq_zero_iff (boundedMask_xor hv_min.1.1 hincB)).mp hdiff0
        apply Nat.eq_of_testBit_eq; intro i
        have hi : Nat.testBit (v ^^^ inc) i = false := by rw [hxor0]; exact Nat.zero_testBit i
        rw [Nat.testBit_xor] at hi
        cases hv_b : Nat.testBit v i <;> cases hi_b : Nat.testBit inc i <;> simp_all
      cases oddList with
      | nil => simp at hemp
      | cons c _ =>
        have ⟨hc, hdot⟩ := (hoddInv c).mp (List.mem_cons_self ..)
        have hget : hz.getD c 0 = hz[c] := by simp [List.getD, hc]
        rw [hget, ← hveq] at hdot
        have hv0 := hv_min.1.2.1 hz[c] (List.getElem_mem hc)
        rw [hv0] at hdot; exact Bool.noConfusion hdot
  | succ rem ih =>
    intro inc exc incList oddList hinc0 hincB hincEq hincD hincLt hincPop hoddS hoddInv hdfs
    rintro ⟨v, hv_min, hv_wt, hsub, hexcl⟩
    unfold connectedDFS at hdfs
    by_cases hemp : oddList.isEmpty = true
    · simp only [hemp, ↓reduceIte] at hdfs
      have hnil : oddList = [] := List.isEmpty_iff.mp hemp
      have hinc_kz : InKernel n hz inc := by
        intro r hr
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hr
        have hget : hz.getD c 0 = hz[c] := by simp [List.getD, hc]
        cases hdot : dotF2 n hz[c] inc
        · rfl
        · have hmem : c ∈ oddList := (hoddInv c).mpr ⟨hc, by rw [hget]; exact hdot⟩
          rw [hnil] at hmem; cases hmem
      have hveq : inc = v := by
        apply Classical.byContradiction
        intro hne
        exact min_nontrivial_no_proper_subcodeword hv_min hsub hinc0 hne hinc_kz
      have hinc_klz : InKernel n lz inc := by
        simp only [List.all_eq_true, Bool.not_eq_true'] at hdfs
        intro l hl
        have hd := hdfs l hl
        rw [hincEq, ← dotIncList_eq_dotF2 hincD hincLt]
        exact hd
      have hspan : InRowSpan hx inc := hdual inc hincB ⟨hinc_kz, hinc_klz⟩
      rw [hveq] at hspan
      exact hv_min.1.2.2 hspan
    · simp only [hemp] at hdfs
      by_cases hpig : oddList.length > (rem + 1) * maxColDeg
      · have hsplit := popcount_submask_split (n := n) hsub
        have hrem_wt : popcount n (v ^^^ inc) ≤ rem + 1 := by omega
        have hodd_hit : ∀ c ∈ oddList, c < hz.length ∧
            ∃ q, q < n ∧ Nat.testBit (v ^^^ inc) q = true ∧ Nat.testBit (hz.getD c 0) q = true := by
          intro c hc_mem
          have ⟨hc, hdot_inc⟩ := (hoddInv c).mp hc_mem
          refine ⟨hc, ?_⟩
          have hget : hz.getD c 0 = hz[c] := by simp [List.getD, hc]
          have hdot_v : dotF2 n (hz.getD c 0) v = false := by
            rw [hget]; exact hv_min.1.2.1 hz[c] (List.getElem_mem hc)
          have hdot_rem : dotF2 n (hz.getD c 0) (v ^^^ inc) = true := by
            rw [dotF2_xor_right, hdot_v, hdot_inc]; rfl
          apply Classical.byContradiction
          intro hno
          have h0 : dotF2 n (hz.getD c 0) (v ^^^ inc) = dotF2 n (hz.getD c 0) 0 := by
            apply dotF2_eq_of_eq_on_support
            intro i hi hcz
            rw [Nat.zero_testBit]
            cases hb : Nat.testBit (v ^^^ inc) i
            · rfl
            · exact absurd ⟨i, hi, hb, hcz⟩ hno
          rw [dotF2_zero_right] at h0
          rw [h0] at hdot_rem; exact Bool.noConfusion hdot_rem
        have hle := odd_checks_pigeonhole (strictSorted_nodup hoddS) hodd_hit hcol_deg
        have hmul_le : popcount n (v ^^^ inc) * maxColDeg ≤ (rem + 1) * maxColDeg :=
          Nat.mul_le_mul_right maxColDeg hrem_wt
        omega
      · simp only [hpig, ↓reduceIte] at hdfs
        cases hpick : pickBestOddCheck rowTree (inc ||| exc) oddList with
        | none =>
          rw [hpick] at hdfs; exact Bool.noConfusion hdfs
        | some p =>
          rcases p with ⟨c, freeQs⟩
          rw [hpick] at hdfs
          have ⟨hc_mem, hfree_eq⟩ := pickBestOddCheck_spec hpick
          have ⟨hc, hdot_inc⟩ := (hoddInv c).mp hc_mem
          have ⟨hsupp_d, hsupp_lt, hsupp_eq⟩ := hrow_spec c hc
          -- For check c, dotF2 hz[c] v = false while dotF2 hz[c] inc = true, so there is
          -- at least one qubit q ∈ freeQs with testBit v q = true!
          have hex_free : ∃ q ∈ freeQs, Nat.testBit v q = true := by
            have hget : hz.getD c 0 = hz[c] := by simp [List.getD, hc]
            have hdot_v : dotF2 n (hz.getD c 0) v = false := by
              rw [hget]; exact hv_min.1.2.1 hz[c] (List.getElem_mem hc)
            apply Classical.byContradiction
            intro hno
            have heq_dot : dotF2 n (hz.getD c 0) v = dotF2 n (hz.getD c 0) inc := by
              apply dotF2_eq_of_eq_on_support
              intro q hqn hcz
              have hq_in_supp : q ∈ BTree.get 8 rowTree [] c := by
                rw [← List.contains_iff_mem, ← testBit_bitMask_mem hsupp_d, hsupp_eq]
                exact hcz
              by_cases hincq : Nat.testBit inc q = true
              · have hbit : Nat.testBit (inc &&& v) q = Nat.testBit inc q :=
                  congrArg (fun x => Nat.testBit x q) hsub
                rw [Nat.testBit_and, hincq] at hbit
                simp at hbit
                rw [hincq, hbit]
              · have hincf : Nat.testBit inc q = false := by
                  cases hb : Nat.testBit inc q
                  · rfl
                  · exact absurd hb hincq
                by_cases hexcq : Nat.testBit exc q = true
                · have hbit : Nat.testBit (v &&& exc) q = false := by
                    rw [hexcl]; exact Nat.zero_testBit q
                  rw [Nat.testBit_and, hexcq] at hbit
                  simp at hbit
                  rw [hincf, hbit]
                · have hexcf : Nat.testBit exc q = false := by
                    cases hb : Nat.testBit exc q
                    · rfl
                    · exact absurd hb hexcq
                  have hq_free : q ∈ freeQs := by
                    rw [hfree_eq, List.mem_filter]
                    exact ⟨hq_in_supp, by rw [Nat.testBit_or, hincf, hexcf]; rfl⟩
                  cases hvq : Nat.testBit v q
                  · rw [hincf]
                  · exact absurd ⟨q, hq_free, hvq⟩ hno
            rw [hdot_v, hdot_inc] at heq_dot
            exact Bool.noConfusion heq_dot
          cases freeQs with
          | nil =>
            rcases hex_free with ⟨_, hmem, _⟩
            cases hmem
          | cons q0 qs0 =>
            -- Induction along `branchFree` over `q0 :: qs0`
            have hbranch : ∀ (qs : List Nat) (curExc : Nat),
                (∀ q ∈ qs, q < n ∧ Nat.testBit inc q = false) →
                (v &&& curExc) = 0 →
                (∃ q ∈ qs, Nat.testBit v q = true) →
                branchFreeAux (connectedDFS maxColDeg rowTree colTree lz rem)
                  colTree inc incList oddList curExc qs = true →
                False := by
              intro qs
              induction qs with
              | nil =>
                intro _ _ _ ⟨_, hmem, _⟩ _; cases hmem
              | cons q rest ihq =>
                intro curExc hqs_info hcurExc hex_q hbf
                simp only [branchFreeAux, Bool.and_eq_true] at hbf
                have ⟨hq_lt, hq_fresh⟩ := hqs_info q (List.mem_cons_self ..)
                by_cases hvq : Nat.testBit v q = true
                · -- Case 1: v contains q -> contradiction via IH on rem!
                  have hq_not_incList : incList.contains q = false := by
                    rw [← testBit_bitMask_mem hincD, ← hincEq]; exact hq_fresh
                  have hincD' : allDistinct (q :: incList) = true := by
                    simp only [allDistinct, hincD, hq_not_incList, Bool.not_false, Bool.and_self]
                  have hincLt' : ∀ x ∈ q :: incList, x < n := by
                    intro x hx
                    cases List.mem_cons.mp hx with
                    | inl heq => subst heq; exact hq_lt
                    | inr hr => exact hincLt x hr
                  have hor_xor : inc ||| (1 <<< q) = inc ^^^ (1 <<< q) := by
                    apply Nat.eq_of_testBit_eq; intro i
                    rw [Nat.testBit_or, Nat.testBit_xor, testBit_one_shiftLeft]
                    by_cases hi : i = q
                    · subst hi; rw [hq_fresh]; simp
                    · simp [hi]
                  have hincEq' : inc ||| (1 <<< q) = bitMask (q :: incList) := by
                    apply boundedMask_eq_of_testBit (boundedMask_or hincB (boundedMask_single hq_lt))
                      (by
                        intro i hi
                        rw [testBit_bitMask_mem hincD']
                        cases hc_b : (q :: incList).contains i
                        · rfl
                        · have him := List.contains_iff_mem.mp hc_b
                          have := hincLt' i him
                          omega)
                    intro i _
                    rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_bitMask_mem hincD',
                        hincEq, testBit_bitMask_mem hincD, List.contains_cons]
                    rw [Bool.or_comm]
                    congr 1
                  have hinc0' : inc ||| (1 <<< q) ≠ 0 := by
                    intro h0
                    have hb : Nat.testBit (inc ||| (1 <<< q)) q = false := by rw [h0]; exact Nat.zero_testBit q
                    rw [Nat.testBit_or, testBit_one_shiftLeft] at hb
                    simp at hb
                  have hincPop' : popcount n (inc ||| (1 <<< q)) = (q :: incList).length := by
                    rw [hor_xor, popcount_add_disjoint (fun i _ => by
                      rw [testBit_one_shiftLeft]
                      by_cases hi : i = q
                      · subst hi; rw [hq_fresh]; rfl
                      · simp [hi]), hincPop, popcount_single hq_lt]
                    simp
                  have ⟨hcd, _, hcspec, hcbnd⟩ := hcol_spec q hq_lt
                  have ⟨hoddS', hoddInv'⟩ := foldl_toggleSorted_update hq_lt hq_fresh hoddS hoddInv hcd hcspec hcbnd
                  have hsub' : (inc ||| (1 <<< q)) &&& v = inc ||| (1 <<< q) := by
                    apply Nat.eq_of_testBit_eq; intro i
                    have hbi : Nat.testBit (inc &&& v) i = Nat.testBit inc i :=
                      congrArg (fun x => Nat.testBit x i) hsub
                    rw [Nat.testBit_and] at hbi
                    rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft]
                    by_cases hi : i = q
                    · subst hi; simp [hvq]
                    · simp [hi, hbi]
                  apply ih (inc ||| (1 <<< q)) curExc (q :: incList)
                    ((BTree.get 8 colTree [] q).foldl toggleSorted oddList)
                    hinc0' (boundedMask_or hincB (boundedMask_single hq_lt))
                    hincEq' hincD' hincLt' hincPop' hoddS' hoddInv' hbf.1
                  exact ⟨v, hv_min, by simp only [List.length_cons]; omega, hsub', hcurExc⟩
                · -- Case 2: v does not contain q -> add q to curExc and recurse on rest!
                  have hvqf : Nat.testBit v q = false := by
                    cases hb : Nat.testBit v q
                    · rfl
                    · exact absurd hb hvq
                  have hcurExc' : v &&& (curExc ||| (1 <<< q)) = 0 := by
                    apply boundedMask_eq_zero_of_testBit (boundedMask_and_left hv_min.1.1)
                    intro i _
                    have hbi : Nat.testBit (v &&& curExc) i = false := by
                      rw [hcurExc]; exact Nat.zero_testBit i
                    rw [Nat.testBit_and] at hbi
                    rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft]
                    by_cases hi : i = q
                    · subst hi; rw [hvqf]; rfl
                    · simp [hi, hbi]
                  have hex_rest : ∃ x ∈ rest, Nat.testBit v x = true := by
                    rcases hex_q with ⟨x, hx_mem, hvx⟩
                    cases List.mem_cons.mp hx_mem with
                    | inl heq => subst heq; exact absurd hvx hvq
                    | inr hr => exact ⟨x, hr, hvx⟩
                  exact ihq (curExc ||| (1 <<< q))
                    (fun x hx => hqs_info x (List.mem_cons_of_mem _ hx))
                    hcurExc' hex_rest hbf.2
            have hfree_info : ∀ q ∈ q0 :: qs0, q < n ∧ Nat.testBit inc q = false := by
              intro q hq
              rw [hfree_eq, List.mem_filter] at hq
              have hq_lt := hsupp_lt q hq.1
              have hnot_fixed := hq.2
              simp only [Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff] at hnot_fixed
              exact ⟨hq_lt, hnot_fixed.1⟩
            exact hbranch (q0 :: qs0) exc hfree_info hexcl hex_free hdfs

/-- **Master Pure-Kernel Exact Distance Lower-Bound Theorem (Modular Entry Point)**:
    Takes separate `checkSparseMatch`, `checkOrbitDecomposition`, and `checkConnectedDFSOrbits`
    certificates so each reduces independently in Lean 4's pure kernel! -/
theorem connectedLowerBound_of_parts {n d maxColDeg : Nat}
    {hx hz lz : List Nat}
    {rrefChunks : List (List (Nat × Nat × List Nat))}
    {dualChunks : List (List (Nat × Nat × List Nat))}
    {hzSupps : List (List Nat)} {colChunks : List (List (List Nat))}
    {gens : List AutGen} {orbits : List (List Nat)} {wordChunks : List (List (List Nat))}
    (hhx_bnd : ∀ r ∈ hx, BoundedMask n r)
    (hhz_bnd : ∀ r ∈ hz, BoundedMask n r)
    (horth_xz : ∀ rx ∈ hx, ∀ rz ∈ hz, dotF2 n rx rz = false)
    (horth_xlz : ∀ rx ∈ hx, ∀ l ∈ lz, dotF2 n rx l = false)
    (hdual_cert : checkDualComplementCert n hx hz lz rrefChunks dualChunks = true)
    (hmatch : checkSparseMatch n maxColDeg hz hzSupps colChunks = true)
    (horb : checkOrbitDecomposition n hx hz gens orbits wordChunks = true)
    (hdfs : checkConnectedDFSOrbits d maxColDeg lz hzSupps colChunks orbits = true) :
    ∀ u, IsNontrivialLogical n hx hz u → d ≤ popcount n u := by
  by_cases hd1 : d ≤ 1
  · intro u hu
    have hu_ne0 : u ≠ 0 := by intro h0; subst h0; exact hu.2.2 InRowSpan.zero
    have hu_pos : 1 ≤ popcount n u := by
      apply Classical.byContradiction
      intro h0
      exact hu_ne0 ((popcount_eq_zero_iff hu.1).mp (by omega))
    omega
  · unfold checkConnectedDFSOrbits at hdfs
    simp only [hd1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdfs
    rcases hdfs with ⟨horb_256, hall_orb_r⟩
    have hall_orb := allRange_sound (k := 8) (lo := 0) (hi := orbits.length) (by omega) hall_orb_r
    have hdual : ∀ v, BoundedMask n v → (InKernel n hz v ∧ InKernel n lz v) → InRowSpan hx v :=
      fun v hv hkv => (inRowSpan_iff_orth_dual hhx_bnd horth_xz horth_xlz hdual_cert hv).mp hkv
    apply aut_orbit_reduction hhz_bnd horb
    intro oi hoi
    have horb_run := hall_orb oi (Nat.zero_le oi) hoi
    have horb_get : orbits.getD oi [] = orbits[oi] := by simp [List.getD, hoi]
    rw [horb_get] at horb_run
    have horb_copy := horb
    simp only [checkOrbitDecomposition, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at horb_copy
    have hoi_info := horb_copy.1.1.1.2 orbits[oi] (List.getElem_mem hoi)
    have hrep_mem : orbits[oi].headD 0 ∈ orbits[oi] := by
      cases h : orbits[oi] with
      | nil => simp [h] at hoi_info
      | cons a rest => exact List.mem_cons_self ..
    have hrep_lt : orbits[oi].headD 0 < n := hoi_info.2 _ hrep_mem
    have hmatch_copy := hmatch
    simp only [checkSparseMatch, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch_copy
    have hn256 : n ≤ 256 := hmatch_copy.1.1.1.1
    have hm256 : hz.length ≤ 256 := hmatch_copy.1.1.1.2
    have hcols_m := allRange_sound (k := 8) (lo := 0) (hi := n) (by omega) hmatch_copy.2
    have hlt256 : orbits[oi].headD 0 < 2 ^ 8 := by omega
    have hcol_rep := hcols_m (orbits[oi].headD 0) (Nat.zero_le _) hrep_lt
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcol_rep
    have hcol_rep_spec := allRange_sound (k := 8) (lo := 0) (hi := hz.length) (by omega) hcol_rep.2
    have hget_col : BTree.get 8 (BTree.build 8 (fun q => chunkGet colChunks [] q)) [] (orbits[oi].headD 0) =
        chunkGet colChunks [] (orbits[oi].headD 0) :=
      BTree.get_build 8 _ [] (orbits[oi].headD 0) hlt256
    have hodd0_upd : StrictSorted ((BTree.get 8 (BTree.build 8 (fun q => chunkGet colChunks [] q)) [] (orbits[oi].headD 0)).foldl toggleSorted []) ∧
        (∀ c, c ∈ (BTree.get 8 (BTree.build 8 (fun q => chunkGet colChunks [] q)) [] (orbits[oi].headD 0)).foldl toggleSorted [] ↔
          c < hz.length ∧ dotF2 n (hz.getD c 0) (1 <<< orbits[oi].headD 0) = true) := by
      rw [hget_col]
      have h0 := foldl_toggleSorted_update (n := n) (m := hz.length) (hz := hz)
        (cs := chunkGet colChunks [] (orbits[oi].headD 0)) (oddList := []) (inc := 0) (q := orbits[oi].headD 0)
        hrep_lt (Nat.zero_testBit _) trivial
        (fun c => by simp [dotF2_zero_right])
        hcol_rep.1.1.1
        (fun c hc => beq_iff_eq.mp (hcol_rep_spec c (Nat.zero_le c) hc))
        (fun c hc => hcol_rep.1.2 c hc)
      simpa using h0
    have hrep0 : (1 <<< orbits[oi].headD 0) ≠ 0 := by
      intro h0
      have hb : Nat.testBit (1 <<< orbits[oi].headD 0) (orbits[oi].headD 0) = false := by
        rw [h0]; exact Nat.zero_testBit _
      rw [testBit_one_shiftLeft] at hb; simp at hb
    have hrep_eq : (1 <<< orbits[oi].headD 0) = bitMask [orbits[oi].headD 0] := rfl
    have hrep_d : allDistinct [orbits[oi].headD 0] = true := rfl
    have hrep_lt_l : ∀ q ∈ [orbits[oi].headD 0], q < n := fun q hq => by
      cases List.mem_singleton.mp hq; exact hrep_lt
    have hno := connectedDFS_sound hmatch hdual (d - 1 - 1) (1 <<< orbits[oi].headD 0) (prevOrbitsMask orbits oi)
      [orbits[oi].headD 0]
      ((BTree.get 8 (BTree.build 8 (fun q => chunkGet colChunks [] q)) [] (orbits[oi].headD 0)).foldl toggleSorted [])
      hrep0 (boundedMask_single hrep_lt) hrep_eq hrep_d hrep_lt_l (popcount_single hrep_lt)
      hodd0_upd.1 hodd0_upd.2 horb_run
    dsimp only
    rintro ⟨v, hv_min, hv_lt, hv_rep, hv_exc⟩
    apply hno
    refine ⟨v, hv_min, ?_, ?_, hv_exc⟩
    · simp only [List.length_singleton]; omega
    · apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, testBit_one_shiftLeft]
      by_cases hi : i = orbits[oi].headD 0
      · subst hi; rw [hv_rep]; exact Bool.and_true _
      · simp only [decide_eq_false hi, Bool.false_and]

/-- **Master Pure-Kernel Exact Distance Lower-Bound Theorem (Single-Call Entry Point)**. -/
theorem connectedLowerBound_sound {n d maxColDeg : Nat}
    {hx hz lz : List Nat}
    {rrefChunks : List (List (Nat × Nat × List Nat))}
    {dualChunks : List (List (Nat × Nat × List Nat))}
    {hzSupps : List (List Nat)} {colChunks : List (List (List Nat))}
    {gens : List AutGen} {orbits : List (List Nat)} {wordChunks : List (List (List Nat))}
    (hhx_bnd : checkAllBounded n hx = true)
    (hhz_bnd : checkAllBounded n hz = true)
    (horth_xz : checkOrthogonal n hx hz = true)
    (horth_xlz : ∀ rx ∈ hx, ∀ l ∈ lz, dotF2 n rx l = false)
    (hdual_cert : checkDualComplementCert n hx hz lz rrefChunks dualChunks = true)
    (hcheck : checkConnectedLowerBound n d maxColDeg hx hz lz hzSupps colChunks gens orbits wordChunks = true) :
    ∀ u, IsNontrivialLogical n hx hz u → d ≤ popcount n u := by
  by_cases hd1 : d ≤ 1
  · intro u hu
    have hu_ne0 : u ≠ 0 := by intro h0; subst h0; exact hu.2.2 InRowSpan.zero
    have hu_pos : 1 ≤ popcount n u := by
      apply Classical.byContradiction
      intro h0
      exact hu_ne0 ((popcount_eq_zero_iff hu.1).mp (by omega))
    omega
  · unfold checkConnectedLowerBound at hcheck
    simp only [hd1, ↓reduceIte, Bool.and_eq_true] at hcheck
    exact connectedLowerBound_of_parts (allBounded_of_check hhx_bnd) (allBounded_of_check hhz_bnd)
      (orthogonal_of_check horth_xz) horth_xlz hdual_cert hcheck.1.1 hcheck.1.2 hcheck.2

end QLDPC

