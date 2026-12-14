import Conjectures.Erdos.P1017.Part020
import Conjectures.Erdos.P1017.Part021
import Mathlib.Tactic.LinearCombination

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- ZeroPairCountTransfer
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.ZeroPairCount
variable {n : ℕ}
def countCharge (h ell : ℝ) (x δ : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (k : Fin n → ℕ) : ℝ :=
  h + (∑ i, x i * (k i : ℝ)) +
    (∑ i, (δ i - ell) * Repeat.pairs (k i)) +
    ∑ i, ∑ j, if i < j then (M i j - ell) * (k i : ℝ) * (k j : ℝ) else 0
def strictSupport (M : Fin n → Fin n → ℝ) (k : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j → 0 < k i → 0 < k j → 0 < M i j
def occupiedCount (k : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i => 0 < k i).card
def moveLeft (k : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  fun a => if a = i then k i + k j else if a = j then 0 else k a
def moveRight (k : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  fun a => if a = i then 0 else if a = j then k i + k j else k a
private theorem moveLeft_total (k : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j) :
    (∑ a, moveLeft k i j a) = ∑ a, k a := by
  classical
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hrest : (∑ a ∈ (Finset.univ.erase i).erase j, moveLeft k i j a) =
      ∑ a ∈ (Finset.univ.erase i).erase j, k a := by
    apply Finset.sum_congr rfl
    intro a ha
    have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    simp [moveLeft, hai, haj]
  calc
    (∑ a, moveLeft k i j a) = moveLeft k i j i +
        (moveLeft k i j j + ∑ a ∈ (Finset.univ.erase i).erase j, moveLeft k i j a) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ hjmem]
    _ = k i + (k j + ∑ a ∈ (Finset.univ.erase i).erase j, k a) := by
      rw [hrest]
      simp [moveLeft, hij.symm]
      omega
    _ = ∑ a, k a := by
      rw [Finset.add_sum_erase (Finset.univ.erase i) _ hjmem,
        Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
private theorem moveLeft_occupied (k : Fin n → ℕ) (i j : Fin n)
    (hij : i ≠ j) (hi : 0 < k i) (hj : 0 < k j) :
    occupiedCount (moveLeft k i j) < occupiedCount k := by
  classical
  have hfilter : (Finset.univ.filter fun a => 0 < moveLeft k i j a) =
      (Finset.univ.filter fun a => 0 < k a).erase j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hai : a = i
    · subst a
      simp [moveLeft, hij, hi, hj]
    by_cases haj : a = j
    · subst a
      simp [moveLeft, hij.symm]
    · simp [moveLeft, hai, haj]
  unfold occupiedCount
  rw [hfilter]
  apply Finset.card_erase_lt_of_mem
  simp [hj]
private theorem moveRight_eq_moveLeft_swap (k : Fin n → ℕ) (i j : Fin n)
    (hij : i ≠ j) : moveRight k i j = moveLeft k j i := by
  funext a
  by_cases hai : a = i
  · subst a
    simp [moveRight, moveLeft, hij]
  by_cases haj : a = j
  · subst a
    simp [moveRight, moveLeft, hij.symm, Nat.add_comm]
  · simp [moveRight, moveLeft, hai, haj]
private theorem moveRight_total (k : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j) :
    (∑ a, moveRight k i j a) = ∑ a, k a := by
  rw [moveRight_eq_moveLeft_swap k i j hij]
  exact moveLeft_total k j i hij.symm
private theorem moveRight_occupied (k : Fin n → ℕ) (i j : Fin n)
    (hij : i ≠ j) (hi : 0 < k i) (hj : 0 < k j) :
    occupiedCount (moveRight k i j) < occupiedCount k := by
  rw [moveRight_eq_moveLeft_swap k i j hij]
  exact moveLeft_occupied k j i hij.symm hj hi
private def realPairs (t : ℝ) : ℝ := t * (t - 1) / 2
private def realCharge (h ell : ℝ) (x δ : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (v : Fin n → ℝ) : ℝ :=
  h + (∑ i, x i * v i) +
    (∑ i, (δ i - ell) * realPairs (v i)) +
    ∑ i, ∑ j, if i < j then (M i j - ell) * v i * v j else 0
private def realMoveLeft (v : Fin n → ℝ) (i j : Fin n) : Fin n → ℝ :=
  fun a => if a = i then v i + v j else if a = j then 0 else v a
private def realMoveRight (v : Fin n → ℝ) (i j : Fin n) : Fin n → ℝ :=
  fun a => if a = i then 0 else if a = j then v i + v j else v a
private theorem realCharge_nat (h ell : ℝ) (x δ : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (k : Fin n → ℕ) :
    realCharge h ell x δ M (fun i => (k i : ℝ)) = countCharge h ell x δ M k := by
  simp only [realCharge, countCharge, Repeat.pairs, realPairs]
private theorem realMoveLeft_nat (k : Fin n → ℕ) (i j : Fin n) :
    realMoveLeft (fun a => (k a : ℝ)) i j = fun a => (moveLeft k i j a : ℝ) := by
  funext a
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [realMoveLeft, moveLeft, hai, haj]
private theorem realMoveRight_nat (k : Fin n → ℕ) (i j : Fin n) :
    realMoveRight (fun a => (k a : ℝ)) i j = fun a => (moveRight k i j a : ℝ) := by
  funext a
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [realMoveRight, moveRight, hai, haj]
private theorem linear_chord_term (x v : Fin n → ℝ) {i j u : Fin n} :
    v i * (x u * realMoveLeft v i j u) +
      v j * (x u * realMoveRight v i j u) -
      (v i + v j) * (x u * v u) = 0 := by
  by_cases hui : u = i
  · subst u
    simp [realMoveLeft, realMoveRight]
    ring
  by_cases huj : u = j
  · subst u
    simp [realMoveLeft, realMoveRight, hui]
    ring
  simp [realMoveLeft, realMoveRight, hui, huj]
  ring
private theorem diagonal_chord_term (ell : ℝ) (δ v : Fin n → ℝ)
    {i j u : Fin n} :
    v i * ((δ u - ell) * realPairs (realMoveLeft v i j u)) +
      v j * ((δ u - ell) * realPairs (realMoveRight v i j u)) -
      (v i + v j) * ((δ u - ell) * realPairs (v u)) =
        if u = i then (δ i - ell) * (v i + v j) * v i * v j / 2
        else if u = j then (δ j - ell) * (v i + v j) * v i * v j / 2 else 0 := by
  by_cases hui : u = i
  · subst u
    simp [realMoveLeft, realMoveRight, realPairs]
    ring
  by_cases huj : u = j
  · subst u
    simp [realMoveLeft, realMoveRight, hui, realPairs]
    ring
  simp [realMoveLeft, realMoveRight, hui, huj]
  ring
private theorem cross_chord_term (ell : ℝ) (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    {i j u w : Fin n} (hij : i < j) (hM : M i j = 0) :
    v i * (if u < w then (M u w - ell) * realMoveLeft v i j u * realMoveLeft v i j w else 0) +
      v j * (if u < w then (M u w - ell) * realMoveRight v i j u * realMoveRight v i j w else 0) -
      (v i + v j) * (if u < w then (M u w - ell) * v u * v w else 0) =
        if u = i ∧ w = j then ell * (v i + v j) * v i * v j else 0 := by
  by_cases huw : u < w
  · by_cases hui : u = i
    all_goals by_cases huj : u = j
    all_goals by_cases hwi : w = i
    all_goals by_cases hwj : w = j
    all_goals
      first | omega | (simp_all [realMoveLeft, realMoveRight]; ring)
  · have hnot : ¬(u = i ∧ w = j) := by
      rintro ⟨rfl, rfl⟩
      exact huw hij
    simp [huw, hnot]
private theorem realCharge_chord_identity (h ell : ℝ) (x δ : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) (hM : M i j = 0) :
    v i * realCharge h ell x δ M (realMoveLeft v i j) +
      v j * realCharge h ell x δ M (realMoveRight v i j) -
      (v i + v j) * realCharge h ell x δ M v =
        (v i + v j) * v i * v j * (δ i + δ j) / 2 := by
  have hlin : v i * (∑ u, x u * realMoveLeft v i j u) +
      v j * (∑ u, x u * realMoveRight v i j u) -
      (v i + v j) * (∑ u, x u * v u) = 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro u _
    exact linear_chord_term x v
  have hdiag : v i * (∑ u, (δ u - ell) * realPairs (realMoveLeft v i j u)) +
      v j * (∑ u, (δ u - ell) * realPairs (realMoveRight v i j u)) -
      (v i + v j) * (∑ u, (δ u - ell) * realPairs (v u)) =
        (δ i - ell) * (v i + v j) * v i * v j / 2 +
          (δ j - ell) * (v i + v j) * v i * v j / 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp_rw [diagonal_chord_term ell δ v]
    have hsplit (u : Fin n) :
        (if u = i then (δ i - ell) * (v i + v j) * v i * v j / 2
          else if u = j then (δ j - ell) * (v i + v j) * v i * v j / 2 else 0) =
        (if u = i then (δ i - ell) * (v i + v j) * v i * v j / 2 else 0) +
          (if u = j then (δ j - ell) * (v i + v j) * v i * v j / 2 else 0) := by
      by_cases hui : u = i <;> simp [hui, ne_of_lt hij]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    simp
  have hcross : v i * (∑ u, ∑ w,
      if u < w then (M u w - ell) * realMoveLeft v i j u * realMoveLeft v i j w else 0) +
      v j * (∑ u, ∑ w,
      if u < w then (M u w - ell) * realMoveRight v i j u * realMoveRight v i j w else 0) -
      (v i + v j) * (∑ u, ∑ w,
      if u < w then (M u w - ell) * v u * v w else 0) =
        ell * (v i + v j) * v i * v j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp_rw [cross_chord_term ell M v hij hM]
    have hnested (u w : Fin n) :
        (if u = i ∧ w = j then ell * (v i + v j) * v i * v j else 0) =
          if u = i then (if w = j then ell * (v i + v j) * v i * v j else 0) else 0 := by
      by_cases hui : u = i <;> by_cases hwj : w = j <;> simp [hui, hwj]
    simp_rw [hnested]
    simp
  unfold realCharge
  linear_combination hlin + hdiag + hcross
theorem countCharge_le_moveLeft_or_moveRight (h ell : ℝ) (x δ : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (k : Fin n → ℕ) {i j : Fin n}
    (hij : i < j) (hki : 0 < k i) (hkj : 0 < k j)
    (hM : M i j = 0) (hδi : 0 ≤ δ i) (hδj : 0 ≤ δ j) :
    countCharge h ell x δ M k ≤ countCharge h ell x δ M (moveLeft k i j) ∨
      countCharge h ell x δ M k ≤ countCharge h ell x δ M (moveRight k i j) := by
  let a : ℝ := k i
  let b : ℝ := k j
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hki
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hkj
  have hδ : 0 ≤ δ i + δ j := add_nonneg hδi hδj
  have hchord := realCharge_chord_identity h ell x δ M (fun t => (k t : ℝ)) hij hM
  rw [realMoveLeft_nat, realMoveRight_nat, realCharge_nat, realCharge_nat,
    realCharge_nat] at hchord
  change a * countCharge h ell x δ M (moveLeft k i j) +
      b * countCharge h ell x δ M (moveRight k i j) -
      (a + b) * countCharge h ell x δ M k =
        (a + b) * a * b * (δ i + δ j) / 2 at hchord
  have hnonneg : 0 ≤ (a + b) * a * b * (δ i + δ j) / 2 := by positivity
  by_cases hleft : countCharge h ell x δ M k ≤ countCharge h ell x δ M (moveLeft k i j)
  · exact Or.inl hleft
  right
  have hleft' : countCharge h ell x δ M (moveLeft k i j) < countCharge h ell x δ M k :=
    lt_of_not_ge hleft
  by_contra hright
  have hright' : countCharge h ell x δ M (moveRight k i j) < countCharge h ell x δ M k :=
    lt_of_not_ge hright
  nlinarith
theorem exists_zero_pair_move (h ell : ℝ) (x δ : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (k : Fin n → ℕ) {i j : Fin n}
    (hij : i < j) (hki : 0 < k i) (hkj : 0 < k j)
    (hM : M i j = 0) (hδi : 0 ≤ δ i) (hδj : 0 ≤ δ j) :
    ∃ k' : Fin n → ℕ, (∑ a, k' a) = ∑ a, k a ∧
      occupiedCount k' < occupiedCount k ∧
      countCharge h ell x δ M k ≤ countCharge h ell x δ M k' := by
  rcases countCharge_le_moveLeft_or_moveRight h ell x δ M k hij hki hkj hM hδi hδj with
    hleft | hright
  · exact ⟨moveLeft k i j, moveLeft_total k i j (ne_of_lt hij),
      moveLeft_occupied k i j (ne_of_lt hij) hki hkj, hleft⟩
  · exact ⟨moveRight k i j, moveRight_total k i j (ne_of_lt hij),
      moveRight_occupied k i j (ne_of_lt hij) hki hkj, hright⟩
private theorem exists_zero_pair_of_not_strictSupport (M : Fin n → Fin n → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (hM : ∀ i j, i ≠ j → 0 ≤ M i j) (k : Fin n → ℕ)
    (hnot : ¬strictSupport M k) :
    ∃ i j : Fin n, i < j ∧ 0 < k i ∧ 0 < k j ∧ M i j = 0 := by
  unfold strictSupport at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hi, hj, hnotpos⟩ := hnot
  have hz : M i j = 0 := le_antisymm hnotpos (hM i j hij)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, hi, hj, hz⟩
  · exact ⟨j, i, hgt, hj, hi, (hSym j i).trans hz⟩
theorem exists_strictSupport_countCharge_ge (h ell : ℝ) (x δ : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (hSym : ∀ i j, M i j = M j i)
    (hM : ∀ i j, i ≠ j → 0 ≤ M i j) (k : Fin n → ℕ) :
    ∃ k' : Fin n → ℕ, (∑ i, k' i) = ∑ i, k i ∧ strictSupport M k' ∧
      countCharge h ell x δ M k ≤ countCharge h ell x δ M k' := by
  suffices hresult : ∀ q : ℕ, ∀ k : Fin n → ℕ, occupiedCount k = q →
      ∃ k' : Fin n → ℕ, (∑ i, k' i) = ∑ i, k i ∧ strictSupport M k' ∧
        countCharge h ell x δ M k ≤ countCharge h ell x δ M k' from
    hresult (occupiedCount k) k rfl
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro k hk
    by_cases hstrict : strictSupport M k
    · exact ⟨k, rfl, hstrict, le_rfl⟩
    obtain ⟨i, j, hij, hi, hj, hz⟩ := exists_zero_pair_of_not_strictSupport M hSym hM k hstrict
    obtain ⟨k₁, htotal, hsmaller, hcharge⟩ :=
      exists_zero_pair_move h ell x δ M k hij hi hj hz (hδ i) (hδ j)
    obtain ⟨k', htotal', hsupport', hcharge'⟩ := ih (occupiedCount k₁) (by omega) k₁ rfl
    exact ⟨k', htotal'.trans htotal, hsupport', hcharge.trans hcharge'⟩
theorem countCharge_le_of_strictSupport (h ell : ℝ) (x δ : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (hSym : ∀ i j, M i j = M j i)
    (hM : ∀ i j, i ≠ j → 0 ≤ M i j) (K : ℕ)
    (hbound : ∀ k : Fin n → ℕ, (∑ i, k i) = K → strictSupport M k →
      countCharge h ell x δ M k ≤ 1)
    (k : Fin n → ℕ) (htotal : (∑ i, k i) = K) :
    countCharge h ell x δ M k ≤ 1 := by
  obtain ⟨k', htotal', hsupport, hcharge⟩ :=
    exists_strictSupport_countCharge_ge h ell x δ M hδ hSym hM k
  exact hcharge.trans (hbound k' (htotal'.trans htotal) hsupport)
end Erdos1017.ZeroPairCount
end
end
-- FeatureCountSampling
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.FiniteArity
def multiplicityCharge {κ : Type*} [Fintype κ] (K : κ → κ → ℝ) (k : κ → ℕ) : ℝ :=
  ((∑ a, ∑ b, K a b * (k a : ℝ) * (k b : ℝ)) - ∑ a, K a a * (k a : ℝ)) / 2
theorem exists_label_with_counts {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ → ℕ) (n : ℕ) (htotal : ∑ a, k a = n) :
    ∃ label : Fin n → κ, ∀ a, PhysicalPrimal.labelCount label a = k a := by
  classical
  let e : Fin n ≃ (a : κ) × Fin (k a) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using htotal.symm)
  refine ⟨fun i => (e i).1, ?_⟩
  intro a
  unfold PhysicalPrimal.labelCount
  rw [e.sum_comp (fun p : (a : κ) × Fin (k a) => if p.1 = a then 1 else 0)]
  rw [Fintype.sum_sigma]
  change (∑ x : κ, ∑ _y : Fin (k x), if x = a then (1 : ℕ) else 0) = k a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp
theorem two_le_labelCount_of_eq {κ : Type*} [DecidableEq κ] {n : ℕ}
    (label : Fin n → κ) (i j : Fin n) (hij : i ≠ j) (heq : label i = label j) :
    2 ≤ PhysicalPrimal.labelCount label (label i) := by
  classical
  have hcard : PhysicalPrimal.labelCount label (label i) =
      (Finset.univ.filter (fun a => label a = label i)).card := by
    simp only [PhysicalPrimal.labelCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard]
  have hsub : ({i, j} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun a => label a = label i) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    · have haj := Finset.mem_singleton.mp ha
      simp only [haj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact heq.symm
  have h := Finset.card_le_card hsub
  simpa [hij] using h
theorem tupleCharge_eq_multiplicityCharge {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} (label : Fin n → κ) (K : κ → κ → ℝ) :
    tupleCharge K label = multiplicityCharge K (PhysicalPrimal.labelCount label) := by
  classical
  have hterm (i j : Fin n) : (if i = j then 0 else K (label i) (label j)) =
      K (label i) (label j) - if i = j then K (label i) (label j) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  unfold tupleCharge pairCharge crossSum
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PhysicalPrimal.sum_pairs_by_label, PhysicalPrimal.sum_by_label label (fun a => K a a)]
  unfold multiplicityCharge
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  ring
theorem multiplicity_test_le_of_feature_support
    {Ω E κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (F : Ω → E) (hF : Measurable F) (J : E →ₗᵢ[ℝ] E) (ℓ : ℝ)
    (C : κ → Set Ω) (hC : ∀ a, MeasurableSet (C a))
    (hstrict : ∀ᵐ p ∂μ.prod μ, 0 < ⟪J (F p.1), F p.2⟫ → A p.1 p.2 = true)
    (hcharge : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = true → Y p.1 p.2 = ⟪J (F p.1), F p.2⟫ - ℓ)
    (n : ℕ) (htest : FeasibleOrder μ A Y n) (k : κ → ℕ) (htotal : ∑ a, k a = n)
    (hclique : ∀ a, 2 ≤ k a → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ C a → p.2 ∈ C a → A p.1 p.2 = true)
    (w : κ → E)
    (hw : ∀ a, 0 < k a → w a ∈ ((μ.restrict (C a)).map F).support)
    (hpositive : ∀ a b, a ≠ b → 0 < k a → 0 < k b → 0 < ⟪J (w a), w b⟫) :
    multiplicityCharge (fun a b => ⟪J (w a), w b⟫ - ℓ) k ≤ 1 := by
  classical
  obtain ⟨label, hlabel⟩ := exists_label_with_counts k n htotal
  have hcount (i : Fin n) : 0 < k (label i) := by
    rw [← hlabel]
    unfold PhysicalPrimal.labelCount
    exact lt_of_lt_of_le (by simp) (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have h := tuple_test_le_of_feature_support μ A Y F hF J ℓ n label C hC
    (fun i j hij heq => hclique (label i) (by
      rw [← hlabel]
      exact two_le_labelCount_of_eq label i j hij heq))
    hstrict hcharge htest w (fun i => hw (label i) (hcount i))
    (fun i j _ hij => hpositive (label i) (label j) hij (hcount i) (hcount j))
  have ht : tupleCharge (fun x y : E => ⟪J x, y⟫ - ℓ) (fun i => w (label i)) =
      tupleCharge (fun a b => ⟪J (w a), w b⟫ - ℓ) label := rfl
  rw [ht, tupleCharge_eq_multiplicityCharge] at h
  simpa only [show PhysicalPrimal.labelCount label = k from funext hlabel] using h
theorem multiplicityCharge_sum_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι ⊕ κ → ι ⊕ κ → ℝ) (k : κ → ℕ)
    (hsym : ∀ i j, K (Sum.inr j) (Sum.inl i) = K (Sum.inl i) (Sum.inr j)) :
    multiplicityCharge K (Sum.elim (fun _ => 1) k) =
      multiplicityCharge (fun i j => K (Sum.inl i) (Sum.inl j)) (fun _ => 1) +
        (∑ j, (∑ i, K (Sum.inl i) (Sum.inr j)) * (k j : ℝ)) +
          multiplicityCharge (fun i j => K (Sum.inr i) (Sum.inr j)) k := by
  have hcross : (∑ i, ∑ j, K (Sum.inl i) (Sum.inr j) * (k j : ℝ)) =
      ∑ j, (∑ i, K (Sum.inl i) (Sum.inr j)) * (k j : ℝ) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  unfold multiplicityCharge
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_one,
    mul_one, Finset.sum_add_distrib, hsym]
  rw [hcross]
  simp only [Finset.sum_mul]
  ring
theorem multiplicityCharge_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (K : κ → κ → ℝ) (k : κ → ℕ) :
    multiplicityCharge (fun i j => K (e i) (e j)) (fun i => k (e i)) =
      multiplicityCharge K k := by
  have hinner (i : ι) :
      (∑ j, K (e i) (e j) * (k (e i) : ℝ) * (k (e j) : ℝ)) =
        ∑ b, K (e i) b * (k (e i) : ℝ) * (k b : ℝ) :=
    e.sum_comp (fun b => K (e i) b * (k (e i) : ℝ) * (k b : ℝ))
  unfold multiplicityCharge
  simp_rw [hinner]
  rw [e.sum_comp (fun a => ∑ b, K a b * (k a : ℝ) * (k b : ℝ)),
    e.sum_comp (fun a => K a a * (k a : ℝ))]
private theorem symmetric_sum_eq_diagonal_add_twice_upper {n : ℕ}
    (B : Fin n → Fin n → ℝ) (hB : ∀ i j, B i j = B j i) :
    (∑ i, ∑ j, B i j) = (∑ i, B i i) + 2 * ∑ i, ∑ j, if i < j then B i j else 0 := by
  have hterm (i j : Fin n) : B i j = (if i = j then B i i else 0) +
      (if i < j then B i j else 0) + (if j < i then B j i else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, ne_of_lt hij, not_lt_of_ge hij.le]
    · subst j
      simp
    · simp [hij, (ne_of_lt hij).symm, not_lt_of_ge hij.le, hB i j]
  have hsum : (∑ i, ∑ j, B i j) =
      ∑ i, ∑ j, ((if i = j then B i i else 0) +
        (if i < j then B i j else 0) + (if j < i then B j i else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hterm i j
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j < i then B j i else 0)]
  ring
theorem countCharge_eq_multiplicityCharge {n : ℕ} (h ℓ : ℝ) (x : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (hsym : ∀ i j, M i j = M j i) (k : Fin n → ℕ) :
    ZeroPairCount.countCharge h ℓ x (fun i => M i i) M k =
      h + (∑ i, x i * (k i : ℝ)) + multiplicityCharge (fun i j => M i j - ℓ) k := by
  let B : Fin n → Fin n → ℝ := fun i j => (M i j - ℓ) * (k i : ℝ) * (k j : ℝ)
  have hB : ∀ i j, B i j = B j i := by
    intro i j
    dsimp only [B]
    rw [hsym i j]
    ring
  have hsum := symmetric_sum_eq_diagonal_add_twice_upper B hB
  have hdiag : (∑ i, (M i i - ℓ) * Repeat.pairs (k i)) =
      ((∑ i, B i i) - ∑ i, (M i i - ℓ) * (k i : ℝ)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [B, Repeat.pairs]
    ring
  unfold ZeroPairCount.countCharge multiplicityCharge
  rw [hdiag]
  change h + (∑ i, x i * (k i : ℝ)) +
      ((∑ i, B i i) - ∑ i, (M i i - ℓ) * (k i : ℝ)) / 2 +
        (∑ i, ∑ j, if i < j then B i j else 0) =
      h + (∑ i, x i * (k i : ℝ)) +
        ((∑ i, ∑ j, B i j) - ∑ i, (M i i - ℓ) * (k i : ℝ)) / 2
  rw [hsum]
  ring
theorem tupleCharge_eq_multiplicityCharge_one {κ : Type*} {n : ℕ}
    (K : κ → κ → ℝ) (v : Fin n → κ) :
    tupleCharge K v = multiplicityCharge (fun i j => K (v i) (v j)) (fun _ => 1) := by
  have h := tupleCharge_eq_multiplicityCharge (fun i : Fin n => i)
    (fun i j => K (v i) (v j))
  have hid : PhysicalPrimal.labelCount (fun i : Fin n => i) = fun _ => 1 := by
    funext i
    simp [PhysicalPrimal.labelCount]
  rw [hid] at h
  exact h
end Erdos1017.FiniteArity
end
end
-- DiffuseCompletionFeasibility
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.FiniteArity
theorem mixed_feature_tuple_test_le
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (F : Ω → E) (hF : Measurable F) (J : E →ₗᵢ[ℝ] E) (ℓ : ℝ)
    (hstrict : ∀ᵐ p ∂μ.prod μ, 0 < ⟪J (F p.1), F p.2⟫ → A p.1 p.2 = true)
    (hcharge : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = true → Y p.1 p.2 = ⟪J (F p.1), F p.2⟫ - ℓ)
    (m n : ℕ) (hn : Fintype.card ι + m = n) (htest : FeasibleOrder μ A Y n)
    (C : Fin m → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hclique : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C i → p.2 ∈ C i → A p.1 p.2 = true)
    (w : ι ⊕ Fin m → E)
    (hout : ∀ i, w (Sum.inl i) ∈ (μ.map F).support)
    (hin : ∀ i, w (Sum.inr i) ∈ ((μ.restrict (C i)).map F).support)
    (hsym : ∀ a b, ⟪J (w a), w b⟫ = ⟪J (w b), w a⟫)
    (hdiag : ∀ i, 0 ≤ ⟪J (w (Sum.inr i)), w (Sum.inr i)⟫)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ ⟪J (w (Sum.inr i)), w (Sum.inr j)⟫)
    (houtside : ∀ i b, Sum.inl i ≠ b → 0 < ⟪J (w (Sum.inl i)), w b⟫) :
    multiplicityCharge (fun a b => ⟪J (w a), w b⟫ - ℓ) (fun _ => 1) ≤ 1 := by
  classical
  let K : ι ⊕ Fin m → ι ⊕ Fin m → ℝ := fun a b => ⟪J (w a), w b⟫ - ℓ
  let M : Fin m → Fin m → ℝ := fun i j => ⟪J (w (Sum.inr i)), w (Sum.inr j)⟫
  let h := multiplicityCharge (fun i j => K (Sum.inl i) (Sum.inl j)) (fun _ => 1)
  let x : Fin m → ℝ := fun j => ∑ i, K (Sum.inl i) (Sum.inr j)
  have hMsym : ∀ i j, M i j = M j i := fun i j => hsym (Sum.inr i) (Sum.inr j)
  have hsplit (k : Fin m → ℕ) :
      multiplicityCharge K (Sum.elim (fun _ => 1) k) =
        ZeroPairCount.countCharge h ℓ x (fun i => M i i) M k := by
    rw [multiplicityCharge_sum_one K k (fun i j => by
      dsimp only [K]
      rw [hsym])]
    exact (countCharge_eq_multiplicityCharge h ℓ x M hMsym k).symm
  have hbound (k : Fin m → ℕ) (hk : ∑ i, k i = m)
      (hpositive : ZeroPairCount.strictSupport M k) :
      ZeroPairCount.countCharge h ℓ x (fun i => M i i) M k ≤ 1 := by
    rw [← hsplit]
    apply multiplicity_test_le_of_feature_support μ A Y F hF J ℓ
      (Sum.elim (fun _ => univ) C)
      (by intro a; cases a with | inl i => exact MeasurableSet.univ | inr i => exact hC i)
      hstrict hcharge n htest (Sum.elim (fun _ => 1) k)
    · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hk] using hn
    · intro a ha
      cases a with
      | inl i => simp only [Sum.elim_inl] at ha; omega
      | inr i => exact hclique i
    · intro a _
      cases a with
      | inl i => simpa only [Sum.elim_inl, Measure.restrict_univ] using hout i
      | inr i => exact hin i
    · intro a b hab ha hb
      cases a with
      | inl i => exact houtside i b hab
      | inr i =>
        cases b with
        | inl j => rw [hsym]; exact houtside j (Sum.inr i) (by simp)
        | inr j => exact hpositive i j (fun hij => hab (congrArg Sum.inr hij)) ha hb
  have hall := ZeroPairCount.countCharge_le_of_strictSupport h ℓ x (fun i => M i i) M
    hdiag hMsym hnonneg m hbound (fun _ => 1) (by simp)
  have heq : (Sum.elim (fun _ : ι => 1) (fun _ : Fin m => 1)) = fun _ => 1 := by
    funext a
    cases a <;> rfl
  rw [← hsplit, heq] at hall
  exact hall
def completeAdjacency {Ω : Type*} (A : Ω → Ω → Bool) (D : Set Ω)
    [DecidablePred (· ∈ D)] (x y : Ω) : Bool :=
  if x ∈ D ∧ y ∈ D then true else A x y
def completeCharge {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (D : Set Ω) [DecidablePred (· ∈ D)] (ℓ : ℝ) (x y : Ω) : ℝ :=
  if x ∈ D ∧ y ∈ D ∧ A x y = false then -ℓ else Y x y
theorem measurable_completeAdjacency {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (D : Set Ω) [DecidablePred (· ∈ D)] (hD : MeasurableSet D) :
    Measurable (Function.uncurry (completeAdjacency A D)) :=
  measurable_const.ite ((hD.preimage measurable_fst).inter (hD.preimage measurable_snd)) hA
theorem measurable_completeCharge {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (D : Set Ω) [DecidablePred (· ∈ D)] (hD : MeasurableSet D) (ℓ : ℝ) :
    Measurable (Function.uncurry (completeCharge A Y D ℓ)) :=
  measurable_const.ite ((hD.preimage measurable_fst).inter
    ((hD.preimage measurable_snd).inter (measurableSet_eq_fun hA measurable_const))) hY
theorem feasibleOrder_complete_of_two_clique_cover
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (F : Ω → E) (hF : Measurable F) (J : E →ₗᵢ[ℝ] E)
    (hsym : ∀ x y : E, ⟪J x, y⟫ = ⟪J y, x⟫) (ℓ : ℝ)
    (hpair : ∀ᵐ p ∂μ.prod μ,
      0 ≤ ⟪J (F p.1), F p.2⟫ ∧
        (A p.1 p.2 = true ↔ 0 < ⟪J (F p.1), F p.2⟫) ∧
        (A p.1 p.2 = true → Y p.1 p.2 = ⟪J (F p.1), F p.2⟫ - ℓ))
    (hdiag : ∀ᵐ x ∂μ, 0 ≤ ⟪J (F x), F x⟫)
    (D : Set Ω) [DecidablePred (· ∈ D)]
    (C : Bool → Set Ω) (hC : ∀ b, MeasurableSet (C b))
    (hcover : ∀ᵐ x ∂μ, x ∈ D → x ∈ C false ∨ x ∈ C true)
    (hclique : ∀ b, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C b → p.2 ∈ C b → A p.1 p.2 = true)
    (n : ℕ) (htest : FeasibleOrder μ A Y n) :
    FeasibleOrder μ (completeAdjacency A D) (completeCharge A Y D ℓ) n := by
  classical
  have hglobal : ∀ᵐ x ∂μ, F x ∈ (μ.map F).support :=
    ae_of_ae_map hF.aemeasurable Measure.support_mem_ae
  have hcells : ∀ᵐ x ∂μ, ∀ b, x ∈ C b → F x ∈ ((μ.restrict (C b)).map F).support := by
    apply ae_all_iff.mpr
    intro b
    apply (ae_restrict_iff' (hC b)).mp
    exact ae_of_ae_map hF.aemeasurable Measure.support_mem_ae
  have hpoint : ∀ᵐ x ∂μ,
      F x ∈ (μ.map F).support ∧
        (∀ b, x ∈ C b → F x ∈ ((μ.restrict (C b)).map F).support) ∧
        0 ≤ ⟪J (F x), F x⟫ ∧ (x ∈ D → x ∈ C false ∨ x ∈ C true) := by
    filter_upwards [hglobal, hcells, hdiag, hcover] with x hg hc hd hv
    exact ⟨hg, hc, hd, hv⟩
  have hcoords : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ i,
      F (v i) ∈ (μ.map F).support ∧
        (∀ b, v i ∈ C b → F (v i) ∈ ((μ.restrict (C b)).map F).support) ∧
        0 ≤ ⟪J (F (v i)), F (v i)⟫ ∧
          (v i ∈ D → v i ∈ C false ∨ v i ∈ C true) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hpoint
  have hpairs := ae_all_pairs μ n _ hpair
  filter_upwards [hcoords, hpairs] with v hv hp
  intro hvclique
  let S : Set (Fin n) := {i | v i ∈ D}
  let eD : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let e : ↥(Sᶜ) ⊕ Fin (Fintype.card S) ≃ Fin n :=
    ((Equiv.sumCongr (Equiv.refl ↥(Sᶜ)) eD).trans (Equiv.sumComm _ _)).trans
      (Equiv.Set.sumCompl S)
  let w : ↥(Sᶜ) ⊕ Fin (Fintype.card S) → E := fun a => F (v (e a))
  have hn : Fintype.card ↥(Sᶜ) + Fintype.card S = n := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  have hinD (i : Fin (Fintype.card S)) : v (e (Sum.inr i)) ∈ D := (eD i).property
  have houtD (i : ↥(Sᶜ)) : v (e (Sum.inl i)) ∉ D := i.property
  let side : Fin (Fintype.card S) → Bool := fun i =>
    if v (e (Sum.inr i)) ∈ C false then false else true
  have hside (i : Fin (Fintype.card S)) : v (e (Sum.inr i)) ∈ C (side i) := by
    dsimp only [side]
    split_ifs with hi
    · exact hi
    · exact ((hv (e (Sum.inr i))).2.2.2 (hinD i)).resolve_left hi
  have hmixed := mixed_feature_tuple_test_le μ A Y F hF J ℓ
    (hpair.mono (fun _ h => h.2.1.mpr)) (hpair.mono (fun _ h => h.2.2))
    (Fintype.card S) n hn htest (fun i => C (side i)) (fun i => hC (side i))
    (fun i => hclique (side i)) w
    (fun i => (hv (e (Sum.inl i))).1)
    (fun i => (hv (e (Sum.inr i))).2.1 (side i) (hside i))
    (fun a b => hsym (w a) (w b))
    (fun i => (hv (e (Sum.inr i))).2.2.1)
    (fun i j hij => (hp (e (Sum.inr i)) (e (Sum.inr j)) (fun heq =>
      hij (Sum.inr.inj (e.injective heq)))).1)
    (by
      intro i b hib
      have hij : e (Sum.inl i) ≠ e b := fun heq => hib (e.injective heq)
      have ha := hvclique (e (Sum.inl i)) (e b) hij
      simp only [completeAdjacency, houtD i, false_and, ite_false] at ha
      exact (hp _ _ hij).2.1.mp ha)
  have hcharge (i j : Fin n) (hij : i ≠ j) :
      completeCharge A Y D ℓ (v i) (v j) = ⟪J (F (v i)), F (v j)⟫ - ℓ := by
    cases ha : A (v i) (v j) with
    | true =>
      simp only [completeCharge, ha, Bool.true_eq_false, and_false, ite_false]
      exact (hp i j hij).2.2 ha
    | false =>
      have hD : v i ∈ D ∧ v j ∈ D := by
        have h := hvclique i j hij
        by_contra hnot
        simp only [completeAdjacency, hnot, ite_false, ha, Bool.false_eq_true] at h
      have hz : ⟪J (F (v i)), F (v j)⟫ = 0 := by
        have hnot : ¬ 0 < ⟪J (F (v i)), F (v j)⟫ := by
          intro hpos
          have h := (hp i j hij).2.1.mpr hpos
          rw [ha] at h
          contradiction
        exact le_antisymm (le_of_not_gt hnot) (hp i j hij).1
      simp only [completeCharge, hD.1, hD.2, ha, and_self, ite_true, hz, zero_sub]
  have hchargeTuple : tupleCharge (completeCharge A Y D ℓ) v =
      tupleCharge (fun x y : E => ⟪J x, y⟫ - ℓ) (fun i => F (v i)) := by
    unfold tupleCharge
    congr 1
    funext i j
    by_cases hij : i = j
    · simp only [hij, ite_true]
    · simp only [hij, ite_false, hcharge i j hij]
  rw [hchargeTuple, tupleCharge_eq_multiplicityCharge_one]
  have heq := multiplicityCharge_equiv e
    (fun i j => ⟪J (F (v i)), F (v j)⟫ - ℓ) (fun _ => 1)
  exact heq ▸ hmixed
end Erdos1017.FiniteArity
end
end
-- CappedZeroCompletion
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.ZeroCompletion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def missing (W : Model Ω μ) (m : ℝ) (D : Set Ω) [DecidablePred (· ∈ D)]
    (p : Ω × Ω) : ℝ :=
  if p.1 ∈ D ∧ p.2 ∈ D ∧ PhysicalRepresentative.adjacency W m p.1 p.2 = false then 1 else 0
def probability (W : Model Ω μ) (m : ℝ) (D : Set Ω) [DecidablePred (· ∈ D)]
    (t : unitInterval) (p : Ω × Ω) : unitInterval :=
  if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1
  else if p.1 ∈ D ∧ p.2 ∈ D then t else 0
def completedCharge (W : Model Ω μ) (m : ℝ) (D : Set Ω) [DecidablePred (· ∈ D)]
    (p : Ω × Ω) : ℝ :=
  FiniteArity.completeCharge (PhysicalRepresentative.adjacency W m)
    (PhysicalRepresentative.charge W m) D (-m) p.1 p.2
variable (W : Model Ω μ) (m : ℝ) (D : Set Ω) [DecidablePred (· ∈ D)]
theorem measurable_missing (hD : MeasurableSet D) : Measurable (missing W m D) :=
  measurable_const.ite ((hD.preimage measurable_fst).inter
    ((hD.preimage measurable_snd).inter
      (measurableSet_eq_fun (PhysicalRepresentative.measurable_adjacency W m) measurable_const)))
    measurable_const
theorem measurable_probability (hD : MeasurableSet D) (t : unitInterval) :
    Measurable (probability W m D t) :=
  measurable_const.ite
    (measurableSet_eq_fun (PhysicalRepresentative.measurable_adjacency W m) measurable_const)
    (measurable_const.ite ((hD.preimage measurable_fst).inter (hD.preimage measurable_snd))
      measurable_const)
theorem measurable_completedCharge (hD : MeasurableSet D) :
    Measurable (completedCharge W m D) :=
  FiniteArity.measurable_completeCharge _ (PhysicalRepresentative.measurable_adjacency W m)
    _ (PhysicalRepresentative.measurable_charge W m) D hD (-m)
theorem missing_mem (p : Ω × Ω) : missing W m D p ∈ Icc (0 : ℝ) 1 := by
  unfold missing
  split_ifs <;> norm_num
theorem probability_eq (t : unitInterval) (p : Ω × Ω) :
    (probability W m D t p : ℝ) =
      (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0) +
        (t : ℝ) * missing W m D p := by
  cases ha : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    by_cases hd : p.1 ∈ D ∧ p.2 ∈ D <;>
    simp [probability, missing, ha, hd]
theorem completedCharge_eq (p : Ω × Ω) :
    completedCharge W m D p = PhysicalRepresentative.charge W m p.1 p.2 + m * missing W m D p := by
  unfold completedCharge FiniteArity.completeCharge missing
  split_ifs with h
  · rw [PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 h.2.2]
    ring
  · ring
theorem completedCharge_mem (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) :
    completedCharge W m D p ∈ Icc (-3 : ℝ) 1 := by
  unfold completedCharge FiniteArity.completeCharge
  split_ifs
  · simpa using hm
  · exact PhysicalRepresentative.charge_mem_Icc W m p.1 p.2
theorem missing_symm (p : Ω × Ω) : missing W m D p.swap = missing W m D p := by
  simp only [missing, Prod.swap,
    PhysicalRepresentative.adjacency_symm W m p.2 p.1, and_left_comm]
theorem probability_symm (t : unitInterval) (p : Ω × Ω) :
    probability W m D t p.swap = probability W m D t p := by
  simp only [probability, Prod.swap,
    PhysicalRepresentative.adjacency_symm W m p.2 p.1, and_comm]
theorem completedCharge_symm (p : Ω × Ω) :
    completedCharge W m D p.swap = completedCharge W m D p := by
  rw [completedCharge_eq, completedCharge_eq, missing_symm]
  change PhysicalRepresentative.charge W m p.2 p.1 + _ = _
  rw [PhysicalRepresentative.charge_symm W m p.2 p.1]
theorem probability_zero_off_completed (t : unitInterval) (p : Ω × Ω)
    (hp : FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D p.1 p.2 = false) :
    probability W m D t p = 0 := by
  unfold FiniteArity.completeAdjacency at hp
  by_cases hd : p.1 ∈ D ∧ p.2 ∈ D
  · simp [hd] at hp
  · simp only [hd, ↓reduceIte] at hp
    simp [probability, hp, hd]
theorem probability_mul_charge (t : unitInterval) (p : Ω × Ω) :
    (probability W m D t p : ℝ) * completedCharge W m D p =
      PhysicalRepresentative.charge W m p.1 p.2 + m * (t : ℝ) * missing W m D p := by
  cases ha : PhysicalRepresentative.adjacency W m p.1 p.2
  · have hy := PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 ha
    by_cases hd : p.1 ∈ D ∧ p.2 ∈ D
    all_goals rw [completedCharge_eq]
    all_goals simp [probability, missing, ha, hd, hy] <;> ring
  · simp [probability, missing, completedCharge_eq, ha]
def charge (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) : Icc (-3 : ℝ) 1 :=
  ⟨completedCharge W m D p, completedCharge_mem W m D hm p⟩
theorem measurable_charge (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1) :
    Measurable (charge W m D hm) := (measurable_completedCharge W m D hD).subtype_mk
theorem charge_symm (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) :
    charge W m D hm p.swap = charge W m D hm p :=
  Subtype.ext (completedCharge_symm W m D p)
def model (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1) (t : unitInterval) : Model Ω μ :=
  ScalarModel.model (probability W m D t) (charge W m D hm)
    (measurable_probability W m D hD t) (measurable_charge W m D hD hm)
    (Filter.Eventually.of_forall (probability_symm W m D t))
    (Filter.Eventually.of_forall (charge_symm W m D hm))
theorem adjacency_moment (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (t : unitInterval) (p : Ω × Ω) :
    (model W m D hD hm t).moment CappedColor.adjacency p =
      (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0) +
        (t : ℝ) * missing W m D p := by
  unfold model
  rw [ScalarModel.adjacency_moment]
  exact probability_eq W m D t p
theorem charge_moment (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (t : unitInterval) (p : Ω × Ω) :
    (model W m D hD hm t).moment CappedColor.charge p =
      PhysicalRepresentative.charge W m p.1 p.2 + m * (t : ℝ) * missing W m D p := by
  unfold model
  rw [ScalarModel.charge_moment]
  exact probability_mul_charge W m D t p
theorem adjacency_moment_ae_eq (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    ∀ᵐ p ∂μ.prod μ, (model W m D hD hm t).moment CappedColor.adjacency p =
      W.moment CappedColor.adjacency p + (t : ℝ) * missing W m D p := by
  filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport] with p hp
  rw [adjacency_moment, hp]
theorem charge_moment_ae_eq (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    ∀ᵐ p ∂μ.prod μ, (model W m D hD hm t).moment CappedColor.charge p =
      W.moment CappedColor.charge p + m * (t : ℝ) * missing W m D p := by
  filter_upwards [PhysicalRepresentative.charge_ae_eq W m hsupport] with p hp
  rw [charge_moment, hp]
  rfl
theorem shifted_moment_ae_eq (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment (model W m D hD hm t) m p = shiftedMoment W m p := by
  filter_upwards [adjacency_moment_ae_eq W m D hD hm hsupport t,
    charge_moment_ae_eq W m D hD hm hsupport t] with p ha hy
  rw [shiftedMoment_eq, shiftedMoment_eq, ha, hy]
  ring
theorem moments_at_zero (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ p ∂μ.prod μ,
      (model W m D hD hm 0).moment CappedColor.adjacency p = W.moment CappedColor.adjacency p ∧
      (model W m D hD hm 0).moment CappedColor.charge p = W.moment CappedColor.charge p := by
  filter_upwards [adjacency_moment_ae_eq W m D hD hm hsupport 0,
    charge_moment_ae_eq W m D hD hm hsupport 0] with p ha hy
  simpa using And.intro ha hy
variable [IsProbabilityMeasure μ]
def missingMass : ℝ := (∫ p, missing W m D p ∂μ.prod μ) / 2
theorem integrable_missing (hD : MeasurableSet D) :
    Integrable (missing W m D) (μ.prod μ) := by
  apply Integrable.of_bound (measurable_missing W m D hD).aestronglyMeasurable 1
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (missing_mem W m D p).1]
  exact (missing_mem W m D p).2
omit [IsProbabilityMeasure μ] in
theorem missingMass_nonneg : 0 ≤ missingMass W m D := by
  unfold missingMass
  exact div_nonneg (integral_nonneg (fun p => (missing_mem W m D p).1)) (by norm_num)
omit [IsProbabilityMeasure μ] in
theorem missingMass_eq_measure (hD : MeasurableSet D) :
    missingMass W m D =
      (μ.prod μ).real {p : Ω × Ω | p.1 ∈ D ∧ p.2 ∈ D ∧
        PhysicalRepresentative.adjacency W m p.1 p.2 = false} / 2 := by
  classical
  let s : Set (Ω × Ω) := {p | p.1 ∈ D ∧ p.2 ∈ D ∧
    PhysicalRepresentative.adjacency W m p.1 p.2 = false}
  have hs : MeasurableSet s := (hD.preimage measurable_fst).inter
    ((hD.preimage measurable_snd).inter
      (measurableSet_eq_fun (PhysicalRepresentative.measurable_adjacency W m) measurable_const))
  have he : missing W m D = s.indicator (fun _ => (1 : ℝ)) := by
    funext p
    simp [missing, s, Set.indicator]
  unfold missingMass
  rw [he]
  congr 1
  exact integral_indicator_one hs
theorem fullFeasible_model (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hcap : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ
      (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D)
      (FiniteArity.completeCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) D (-m)) n)
    (t : unitInterval) : FullFeasible (model W m D hD hm t) := by
  apply ScalarModel.fullFeasible_model
    (probability W m D t) (charge W m D hm)
    (measurable_probability W m D hD t) (measurable_charge W m D hD hm)
    (Filter.Eventually.of_forall (probability_symm W m D t))
    (Filter.Eventually.of_forall (charge_symm W m D hm))
    (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D)
  · exact Filter.Eventually.of_forall (fun p hp => probability_zero_off_completed W m D t p hp)
  · exact hcap
theorem density_model (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    density (model W m D hD hm t) = density W + (t : ℝ) * missingMass W m D := by
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  unfold density missingMass
  rw [integral_congr_ae (adjacency_moment_ae_eq W m D hD hm hsupport t),
    integral_add ha ((integrable_missing W m D hD).const_mul _), integral_const_mul]
  ring
theorem objective_model (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    objective (model W m D hD hm t) = objective W + m * (t : ℝ) * missingMass W m D := by
  have hy := integrable_bounded_moment W CappedColor.charge
    CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1, (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  unfold objective missingMass
  rw [integral_congr_ae (charge_moment_ae_eq W m D hD hm hsupport t),
    integral_add hy ((integrable_missing W m D hD).const_mul _), integral_const_mul]
  ring
theorem density_objective_at_zero (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    density (model W m D hD hm 0) = density W ∧
      objective (model W m D hD hm 0) = objective W := by
  simp [density_model W m D hD hm hsupport, objective_model W m D hD hm hsupport]
theorem shifted_objective_model (hD : MeasurableSet D) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    objective (model W m D hD hm t) - m * density (model W m D hD hm t) =
      objective W - m * density W := by
  rw [density_model W m D hD hm hsupport, objective_model W m D hD hm hsupport]
  ring
end Erdos1017.CappedModel.ZeroCompletion
end
end
-- CompletionDensityReturn
section
noncomputable section
open Filter Set
open scoped Topology
namespace Erdos1017.CompletionDensityReturn
theorem exists_small_exact_density_return
    (L qGraph qShift : ℝ) (Z : ℝ → ℝ)
    (hL : L ≠ 0) (hZ : ContinuousAt Z 0) (hZ0 : 0 < Z 0)
    (hQ : 0 < qShift) (ε : ℝ) (hε : 0 < ε) :
    ∃ s t : ℝ, |s| < ε ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t < ε ∧ L * s < 0 ∧
      t = -(L * s + qGraph * s ^ 2) / Z s ∧
        L * s + qGraph * s ^ 2 + t * Z s = 0 ∧
          0 < qShift * s ^ 2 := by
  let s : ℝ → ℝ := fun a => -a * L
  let t : ℝ → ℝ := fun a => -(L * s a + qGraph * (s a) ^ 2) / Z (s a)
  have hscont : ContinuousAt s 0 := by fun_prop
  have hZcont : ContinuousAt (fun a => Z (s a)) 0 := by
    simpa only [Function.comp_def] using hZ.comp_of_eq hscont (by simp [s])
  have htcont : ContinuousAt t 0 := by
    dsimp [t]
    have hnumcont : ContinuousAt (fun a => -(L * s a + qGraph * (s a) ^ 2)) 0 := by
      fun_prop
    exact hnumcont.div hZcont (by simpa [s] using hZ0.ne')
  have ht0 : t 0 = 0 := by simp [t, s]
  have hsmall : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |s a| < ε := by
    have hc : ContinuousAt (fun a => |s a|) 0 := hscont.abs
    exact hc.eventually (eventually_lt_nhds (by simpa [s] using hε))
  have htε : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), t a < ε :=
    htcont.eventually (eventually_lt_nhds (by simpa [ht0] using hε))
  have ht1 : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), t a < 1 :=
    htcont.eventually (eventually_lt_nhds (by simp [ht0]))
  have hZpos : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), 0 < Z (s a) :=
    hZcont.eventually (eventually_gt_nhds (by simpa [s] using hZ0))
  have hqcont : ContinuousAt (fun a : ℝ => qGraph * a) 0 := by fun_prop
  have hqsmall : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), qGraph * a < 1 :=
    hqcont.eventually (eventually_lt_nhds (by norm_num))
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      0 < a ∧ |s a| < ε ∧ t a < ε ∧ t a < 1 ∧ 0 < Z (s a) ∧ qGraph * a < 1 := by
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
      htε.filter_mono nhdsWithin_le_nhds, ht1.filter_mono nhdsWithin_le_nhds,
      hZpos.filter_mono nhdsWithin_le_nhds,
      hqsmall.filter_mono nhdsWithin_le_nhds] with a ha hs htε ht1 hZ hq
    exact ⟨ha, hs, htε, ht1, hZ, hq⟩
  obtain ⟨a, ha, hsε, htaε, hta1, hZa, hqa⟩ := hnear.exists
  have hLsq : 0 < L ^ 2 := sq_pos_of_ne_zero hL
  have hLs : L * s a < 0 := by
    change L * (-a * L) < 0
    nlinarith [mul_pos ha hLsq]
  have hnum : L * s a + qGraph * (s a) ^ 2 < 0 := by
    calc
      L * s a + qGraph * (s a) ^ 2 = a * L ^ 2 * (qGraph * a - 1) := by
        dsimp [s]
        ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos ha hLsq) (sub_neg.mpr hqa)
  have hta0 : 0 < t a := div_pos (neg_pos.mpr hnum) hZa
  have hZa0 : Z (s a) ≠ 0 := ne_of_gt hZa
  have hdensity : L * s a + qGraph * (s a) ^ 2 + t a * Z (s a) = 0 := by
    dsimp [t]
    field_simp
    ring
  have hsa : s a ≠ 0 := by
    change -a * L ≠ 0
    exact mul_ne_zero (neg_ne_zero.mpr ha.ne') hL
  have hgain : 0 < qShift * (s a) ^ 2 :=
    mul_pos hQ (sq_pos_of_ne_zero hsa)
  exact ⟨s a, t a, hsε, ⟨hta0, hta1⟩, htaε, hLs, rfl, hdensity, hgain⟩
end Erdos1017.CompletionDensityReturn
end
end
-- CappedCompletionDensityReturn
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel.ZeroCompletion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem weightedPairIntegral_affine
    (K K₀ K₁ : Ω → Ω → ℝ) (c : ℝ)
    {B₀ B₁ : ℝ} (hK₀ : AEStronglyMeasurable
      (fun p : Ω × Ω => K₀ p.1 p.2) (μ.prod μ))
    (hB₀ : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K₀ p.1 p.2‖ ≤ B₀)
    (hK₁ : AEStronglyMeasurable
      (fun p : Ω × Ω => K₁ p.1 p.2) (μ.prod μ))
    (hB₁ : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K₁ p.1 p.2‖ ≤ B₁)
    (hEq : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      K p.1 p.2 = K₀ p.1 p.2 + c * K₁ p.1 p.2)
    (f : Lp ℝ 2 μ) :
    Variation.weightedPairIntegral K f =
      Variation.weightedPairIntegral K₀ f +
        c * Variation.weightedPairIntegral K₁ f := by
  have hInt₀ := KernelOperator.integrable_bilinear hK₀ hB₀ f f
  have hInt₁ := KernelOperator.integrable_bilinear hK₁ hB₁ f f
  unfold Variation.weightedPairIntegral
  calc
    (∫ p : Ω × Ω, K p.1 p.2 * f p.2 * f p.1 ∂μ.prod μ) =
        ∫ p : Ω × Ω,
          K₀ p.1 p.2 * f p.2 * f p.1 +
            c * (K₁ p.1 p.2 * f p.2 * f p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hEq] with p hp
      rw [hp]
      ring
    _ = _ := by
      rw [integral_add hInt₀ (hInt₁.const_mul c), integral_const_mul]
private theorem missing_weight_continuous
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Variation.WeightDirections μ) :
    Continuous (fun s : ℝ =>
      ⟪T (Variation.vertexWeight (s • u)), Variation.vertexWeight (s • u)⟫ / 2) := by
  have hv : Continuous (fun s : ℝ => Variation.vertexWeight (s • u)) := by
    simp only [Variation.vertexWeight, map_smul]
    fun_prop
  exact ((T.continuous.comp hv).inner hv).div_const 2
theorem missingMass_eq_zero_of_full_optimum
    (W : Model Ω μ)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (u : Variation.WeightDirections μ)
    (hL : Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0)
    (hQ : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (D : Set Ω) [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (hcap : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ
      (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D)
      (FiniteArity.completeCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) D (-m)) n) :
    missingMass W m D = 0 := by
  by_contra hzero
  have hpositive : 0 < missingMass W m D := by
    by_contra hnot
    exact hzero (le_antisymm (le_of_not_gt hnot) (missingMass_nonneg W m D))
  let K : Ω → Ω → ℝ := fun x y => missing W m D (x, y)
  have hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ) := by
    simpa only [K] using (measurable_missing W m D hD).aestronglyMeasurable
  have hB : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K p.1 p.2‖ ≤ (1 : ℝ) := by
    filter_upwards with p
    change ‖missing W m D p‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (missing_mem W m D p).1]
    exact (missing_mem W m D p).2
  let T := KernelOperator.operator K (by norm_num : (0 : ℝ) ≤ 1) hK hB
  let Z : ℝ → ℝ := fun s =>
    ⟪T (Variation.vertexWeight (s • u)), Variation.vertexWeight (s • u)⟫ / 2
  have hZweighted (s : ℝ) : Z s =
      Variation.weightedPairIntegral K (Variation.vertexWeight (s • u)) / 2 := by
    dsimp only [Z, T]
    rw [Variation.weightedPairIntegral_eq K (by norm_num) hK hB]
  have hZcontinuous : ContinuousAt Z 0 := (missing_weight_continuous T u).continuousAt
  have hZzero : Z 0 = missingMass W m D := by
    rw [hZweighted]
    simp only [zero_smul, Variation.vertexWeight, map_zero, add_zero]
    rw [weightedPairIntegral_one]
    rfl
  let L := Variation.weightFirstVariation (adjacencyOperator W) u / 2
  let qGraph := Variation.weightSecondVariation (adjacencyOperator W) u u / 2
  let qShift := Variation.weightSecondVariation (shiftedOperator W m) u u / 2
  have hLnonzero : L ≠ 0 := div_ne_zero hL (by norm_num)
  have hqpositive : 0 < qShift := div_pos hQ (by norm_num)
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  obtain ⟨s, t, hsε, ht, _, _, _, hreturn, hgain⟩ :=
    CompletionDensityReturn.exists_small_exact_density_return L qGraph qShift Z
      hLnonzero hZcontinuous (hZzero ▸ hpositive) hqpositive ε hε
  let τ : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  have hnorm : ‖s • u‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hsε.le (norm_nonneg u)
    have hpos := mul_pos hε (by norm_num : (0 : ℝ) < 1)
    nlinarith
  have : IsProbabilityMeasure
      (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))) :=
    weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (s • u) hnorm)
      (Variation.vertexWeight_integral (s • u))
  let V := model W m D hD hm τ
  have hAdj (f : Lp ℝ 2 μ) :
      Variation.weightedPairIntegral (adjacencyKernel V) f =
        Variation.weightedPairIntegral (adjacencyKernel W) f +
          t * Variation.weightedPairIntegral K f := by
    apply weightedPairIntegral_affine _ _ _ t
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W) hK hB
    filter_upwards [adjacency_moment_ae_eq W m D hD hm hsupport τ] with p hp
    simpa only [V, adjacencyKernel, K] using hp
  have hCharge (f : Lp ℝ 2 μ) :
      Variation.weightedPairIntegral (chargeKernel V) f =
        Variation.weightedPairIntegral (chargeKernel W) f +
          (m * t) * Variation.weightedPairIntegral K f := by
    apply weightedPairIntegral_affine _ _ _ (m * t)
      (chargeKernel_measurable W) (chargeKernel_bound W) hK hB
    filter_upwards [charge_moment_ae_eq W m D hD hm hsupport τ] with p hp
    simpa only [V, chargeKernel, K] using hp
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  have hfirstEq := LinearMap.congr_fun (firstVariation_identity_of_shifted_zero W m hfirst) u
  simp only [LinearMap.smul_apply, smul_eq_mul] at hfirstEq
  have hsecondEq : Variation.weightSecondVariation (shiftedOperator W m) u u =
      Variation.weightSecondVariation (chargeOperator W) u u -
        m * Variation.weightSecondVariation (adjacencyOperator W) u u := by
    change ⟪shiftedOperator W m (Variation.directionToL2 u),
      Variation.directionToL2 u⟫ = _
    rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    rfl
  have hdensity : density (reweight V (s • u) hnorm) =
      density W + L * s + qGraph * s ^ 2 + t * Z s := by
    calc
      density (reweight V (s • u) hnorm) =
          (Variation.weightedPairIntegral (adjacencyKernel W)
            (Variation.vertexWeight (s • u)) +
            t * Variation.weightedPairIntegral K (Variation.vertexWeight (s • u))) / 2 := by
        rw [density_reweight]
        change Variation.weightedPairIntegral (adjacencyKernel V)
          (Variation.vertexWeight (s • u)) / 2 = _
        rw [hAdj]
      _ = density (reweight W (s • u) hnorm) + t * Z s := by
        rw [density_reweight W (s • u) hnorm, hZweighted]
        unfold adjacencyKernel
        ring
      _ = density W + L * s + qGraph * s ^ 2 + t * Z s := by
        rw [density_reweight_smul]
        dsimp only [L, qGraph]
        ring
  have hobjective : objective (reweight V (s • u) hnorm) =
      objective W + m * (L * s + qGraph * s ^ 2 + t * Z s) + qShift * s ^ 2 := by
    calc
      objective (reweight V (s • u) hnorm) =
          (Variation.weightedPairIntegral (chargeKernel W)
            (Variation.vertexWeight (s • u)) +
            (m * t) * Variation.weightedPairIntegral K (Variation.vertexWeight (s • u))) / 2 := by
        rw [objective_reweight]
        change Variation.weightedPairIntegral (chargeKernel V)
          (Variation.vertexWeight (s • u)) / 2 = _
        rw [hCharge]
      _ = objective (reweight W (s • u) hnorm) + m * t * Z s := by
        rw [objective_reweight W (s • u) hnorm, hZweighted]
        unfold chargeKernel
        ring
      _ = objective W + m * (L * s + qGraph * s ^ 2 + t * Z s) + qShift * s ^ 2 := by
        rw [objective_reweight_smul]
        dsimp only [L, qGraph, qShift]
        have hsecondCharge : Variation.weightSecondVariation (chargeOperator W) u u =
            Variation.weightSecondVariation (shiftedOperator W m) u u +
              m * Variation.weightSecondVariation (adjacencyOperator W) u u := by
          linear_combination -hsecondEq
        rw [hfirstEq, hsecondCharge]
        ring
  have hfull : FullFeasible V := fullFeasible_model W m D hD hm hcap τ
  have hfeasible : FullFeasible (reweight V (s • u) hnorm) :=
    fullFeasible_reweight V hfull (s • u) hnorm
  have hdensityEq : density (reweight V (s • u) hnorm) = density W := by
    rw [hdensity]
    linarith
  have hbound := full_objective_le_of_density_eq W hopt _
    (reweight V (s • u) hnorm) hfeasible hdensityEq
  have hgainExact : objective (reweight V (s • u) hnorm) =
      objective W + qShift * s ^ 2 := by
    rw [hobjective, hreturn]
    ring
  rw [hgainExact] at hbound
  linarith [hgain]
end Erdos1017.CappedModel.ZeroCompletion
end
end
-- FullDiffuseCompletion
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_transverse_positive_direction
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ u : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 ∧
        0 < Variation.weightSecondVariation (shiftedOperator W m) u u := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hmean σ hσ heigen
  have hfirst := shiftedFirstVariation_zero_of_stationary W m (2 * (c - m * d)) hW.stationary
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  exact ⟨u, full_positive_direction_transverse W hW.full hopt m hfirst hs.regular u hq, hq⟩
theorem FullStationaryClass.physical_completion_tests
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (D : Set Ω) [DecidablePred (· ∈ D)]
    (C : Bool → Set Ω) (hC : ∀ b, MeasurableSet (C b))
    (hcover : ∀ᵐ x ∂μ, x ∈ D → x ∈ C false ∨ x ∈ C true)
    (hclique : ∀ b, ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ C b → p.2 ∈ C b →
        PhysicalRepresentative.adjacency W m p.1 p.2 = true) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D)
      (FiniteArity.completeCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) D (-m)) n := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  have hB : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hfour := shiftedOperator_eq_of_bound W m (by norm_num : (0 : ℝ) ≤ 4) hB
  have hfinite : FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (KernelOperator.operator (shiftedKernel W m)
        (by norm_num) (shiftedKernel_measurable W m) hB)) := by
    rw [← hfour]
    exact hW.finite_positive
  have hindex : Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (KernelOperator.operator (shiftedKernel W m)
        (by norm_num) (shiftedKernel_measurable W m) hB)) ≤ 2 := by
    rw [← hfour]
    exact hW.index_le_two
  have heigenFour : KernelOperator.operator (shiftedKernel W m)
      (by norm_num) (shiftedKernel_measurable W m) hB w = σ • w := by
    rw [← hfour]
    exact heigen
  have hsym : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  obtain ⟨ι, hcount, F₀, J, hF₀, _, hJsym, hrep₀⟩ :=
    KernelOperator.exists_uniform_feature_of_stationary_positive_index_two
      (shiftedKernel W m) (shiftedKernel_measurable W m) hB
      (hW.moment_mem.mono (fun _ hp => hp.1)) hsym
      (2 * (c - m * d)) hs.stationary_pos hW.stationary hfinite hindex
      w hw hmean σ σ hσ le_rfl heigenFour
  let := hcount
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  let F := hF₀.mk F₀
  have hFm : StronglyMeasurable F := hF₀.stronglyMeasurable_mk
  have hFe : F₀ =ᵐ[μ] F := hF₀.ae_eq_mk
  have hpairEq : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = ⟪J (F p.1), F p.2⟫ := by
    filter_upwards [hrep₀,
      Measure.quasiMeasurePreserving_fst.ae hFe,
      Measure.quasiMeasurePreserving_snd.ae hFe] with p hp hfst hsnd
    rwa [← hfst, ← hsnd]
  have hpairBound : ∀ᵐ p ∂μ.prod μ,
      0 ≤ ⟪J (F p.1), F p.2⟫ ∧ ⟪J (F p.1), F p.2⟫ ≤ 4 := by
    filter_upwards [hpairEq, hW.moment_mem] with p hp hb
    rw [← hp]
    exact hb
  have hdiag : ∀ᵐ x ∂μ, 0 ≤ ⟪J (F x), F x⟫ :=
    (KernelOperator.feature_diagonal_bounds F hFm.aestronglyMeasurable J 0 4
      hpairBound).mono (fun _ hx => hx.1)
  have hpositive : ∀ᵐ p ∂μ.prod μ,
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔
        0 < shiftedKernel W m p.1 p.2) := by
    filter_upwards [PhysicalRepresentative.adjacency_ae_eq W m] with p hp
    rw [hp]
    simp [positiveAdjacency, shiftedKernel]
  have hcharge := PhysicalRepresentative.charge_ae_eq W m hs.strict_support
  have hadj := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hpair : ∀ᵐ p ∂μ.prod μ,
      0 ≤ ⟪J (F p.1), F p.2⟫ ∧
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔
        0 < ⟪J (F p.1), F p.2⟫) ∧
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true →
        PhysicalRepresentative.charge W m p.1 p.2 =
          ⟪J (F p.1), F p.2⟫ - (-m)) := by
    filter_upwards [hpairBound, hpairEq, hpositive, hcharge, hadj] with
      p hb he hp hy ha
    refine ⟨hb.1, ?_, ?_⟩
    · rwa [← he]
    · intro hA
      have hAone : W.moment CappedColor.adjacency p = 1 := by rw [ha, hA]; rfl
      calc
        _ = chargeKernel W p.1 p.2 := hy
        _ = shiftedKernel W m p.1 p.2 + m := by
          rw [shiftedKernel, shiftedMoment_eq W m p, hAone]
          change W.moment CappedColor.charge p = W.moment CappedColor.charge p - m * 1 + m
          ring
        _ = ⟪J (F p.1), F p.2⟫ - (-m) := by rw [he]; ring
  intro n
  exact FiniteArity.feasibleOrder_complete_of_two_clique_cover μ
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
    F hFm.measurable J (fun x y => (hJsym x y).trans (real_inner_comm x (J y)).symm)
    (-m) hpair hdiag D C hC hcover hclique n
    (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic n)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ZeroCompletion.ae_complete_of_missingMass_eq_zero
    (W : Model Ω μ) (m : ℝ) (D : Set Ω) [DecidablePred (· ∈ D)]
    (hD : MeasurableSet D)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hzero : ZeroCompletion.missingMass W m D = 0) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      W.moment CappedColor.adjacency p = 1 := by
  have hint : ∫ p : Ω × Ω, ZeroCompletion.missing W m D p ∂μ.prod μ = 0 := by
    unfold ZeroCompletion.missingMass at hzero
    linarith
  have hmissing := (integral_eq_zero_iff_of_nonneg
    (fun p => (ZeroCompletion.missing_mem W m D p).1)
    (ZeroCompletion.integrable_missing W m D hD)).mp hint
  filter_upwards [hmissing, PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport]
    with p hp ha hpD hqD
  by_cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 = true
  · simpa [hA] using ha
  · have hAf : PhysicalRepresentative.adjacency W m p.1 p.2 = false :=
      Bool.eq_false_iff.mpr hA
    have hbad : ZeroCompletion.missing W m D p = 1 := by
      simp [ZeroCompletion.missing, hpD, hqD, hAf]
    rw [hbad] at hp
    norm_num at hp
theorem FullStationaryClass.ae_complete_diffuse_of_two_clique_cover
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (D : Set Ω) (hD : MeasurableSet D)
    (C : Bool → Set Ω) (hC : ∀ b, MeasurableSet (C b))
    (hcover : ∀ᵐ x ∂μ, x ∈ D → x ∈ C false ∨ x ∈ C true)
    (hclique : ∀ b, ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ C b → p.2 ∈ C b →
        PhysicalRepresentative.adjacency W m p.1 p.2 = true) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      W.moment CappedColor.adjacency p = 1 := by
  classical
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨u, hL, hQ⟩ := hW.exists_transverse_positive_direction hd hgap
  have hcap := hW.physical_completion_tests hd hgap D C hC hcover hclique
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hzero := ZeroCompletion.missingMass_eq_zero_of_full_optimum W hopt m
    (2 * (c - m * d)) hW.multiplier_mem hs.strict_support hW.stationary
    u hL hQ D hD (fun n _ => hcap n)
  exact ZeroCompletion.ae_complete_of_missingMass_eq_zero W m D hD hs.strict_support hzero
end Erdos1017.CappedModel
end
end
-- SelectedCliqueSides
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_independent_rows_two_clique_sides
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D : Set Ω) (C : Bool → Set Ω),
      StronglyMeasurable ρ ∧
      (∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧ I.Countable ∧
      (∀ r ∈ I, MeasurableSet {x | ρ x = r} ∧ 0 < μ {x | ρ x = r} ∧
        (∀ᵐ p ∂(μ.restrict {x | ρ x = r}).prod (μ.restrict {x | ρ x = r}),
          adjacencyKernel W p.1 p.2 = 0) ∧
        KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
          (adjacencyKernel W) (chargeKernel W) 4 m ρ r) ∧
      I.Pairwise (fun r t => Disjoint {x | ρ x = r} {x | ρ x = t}) ∧
      D = (⋃ r ∈ I, {x | ρ x = r})ᶜ ∧ MeasurableSet D ∧
      (∀ b, MeasurableSet (C b)) ∧
      (∀ x ∈ D, x ∈ C false ∨ x ∈ C true) ∧
      ∀ b, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C b → p.2 ∈ C b →
        PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
  classical
  obtain ⟨ρ, B, hρ, hrow, hB, hcross⟩ := hW.exists_zero_relation_bipartition hd hgap hmax
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let A := KernelOperator.positiveFiberValues μ ρ
  have hA : A.Countable := KernelOperator.positiveFiberValues_countable ρ hρ.measurable
  have hexhaust : ∀ᵐ p ∂μ.prod μ,
      (shiftedKernel W m p.1 =ᵐ[μ] shiftedKernel W m p.2) ↔
        ∃ r ∈ A, ρ p.1 = r ∧ ρ p.2 = r := by
    filter_upwards [KernelOperator.ae_rowMap_eq_iff (shiftedKernel W m) ρ hrow,
      KernelOperator.ae_equal_features_mem_positiveFiberValues ρ hρ.measurable] with p hp hpositive
    constructor
    · intro heq
      have hρeq := hp.mpr heq
      exact ⟨ρ p.1, hpositive hρeq, rfl, hρeq.symm⟩
    · rintro ⟨r, _, hx, hy⟩
      exact hp.mp (hx.trans hy.symm)
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hY : ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 =
      shiftedKernel W m p.1 p.2 + m * adjacencyKernel W p.1 p.2 := by
    filter_upwards with p
    change W.moment CappedColor.charge p =
      shiftedMoment W m p + m * W.moment CappedColor.adjacency p
    rw [shiftedMoment_eq]
    ring
  have hstructure := hW.strict_gap_structure hd hgap
  have hdata (r : Lp ℝ 2 μ) (hr : r ∈ A) :
      KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
        (adjacencyKernel W) (chargeKernel W) 4 m ρ r :=
    KernelOperator.positive_row_fiber_structure (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) ρ hρ hrow r hr
      (shiftedKernel_measurable W m) hsym 4 m hW.moment_mem hstructure.strict_support hY
  obtain ⟨I, D, _, hI, hfibers, hdisjoint, hDeq, hD, hneD, _⟩ :=
    KernelOperator.exists_independent_row_remainder (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m ρ hρ hrow A hA
      (fun _ hr => hr) hexhaust hdata
  let C : Bool → Set Ω := fun b => D ∩ if b then Bᶜ else B
  have hC (b : Bool) : MeasurableSet (C b) := by
    cases b
    · exact hD.inter hB
    · exact hD.inter hB.compl
  refine ⟨ρ, I, D, C, hρ, hrow, hI, hfibers, hdisjoint, hDeq, hD, hC, ?_, ?_⟩
  · intro x hx
    by_cases hxb : x ∈ B
    · exact Or.inl ⟨hx, hxb⟩
    · exact Or.inr ⟨hx, hxb⟩
  · intro b
    filter_upwards [hcross, hneD, hW.moment_mem,
      PhysicalRepresentative.adjacency_ae_eq W m] with p hp hne hm hadj hx hy
    have hzero : shiftedKernel W m p.1 p.2 ≠ 0 := by
      intro hz
      have hcrossing := hp hz (hne hz hx.1 hy.1)
      cases b
      · exact hcrossing.elim (fun h => h.2 hy.2) (fun h => h.2 hx.2)
      · exact hcrossing.elim (fun h => hx.2 h.1) (fun h => hy.2 h.1)
    have hpos : 0 < shiftedMoment W m p := lt_of_le_of_ne hm.1 hzero.symm
    rw [hadj]
    simp only [positiveAdjacency, hpos, ↓reduceIte]
theorem FullStationaryClass.exists_independent_rows_complete_remainder
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D : Set Ω),
      StronglyMeasurable ρ ∧
      (∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧ I.Countable ∧
      (∀ r ∈ I, MeasurableSet {x | ρ x = r} ∧ 0 < μ {x | ρ x = r} ∧
        (∀ᵐ p ∂(μ.restrict {x | ρ x = r}).prod (μ.restrict {x | ρ x = r}),
          adjacencyKernel W p.1 p.2 = 0) ∧
        KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
          (adjacencyKernel W) (chargeKernel W) 4 m ρ r) ∧
      I.Pairwise (fun r t => Disjoint {x | ρ x = r} {x | ρ x = t}) ∧
      D = (⋃ r ∈ I, {x | ρ x = r})ᶜ ∧ MeasurableSet D ∧
      ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → W.moment CappedColor.adjacency p = 1 := by
  obtain ⟨ρ, I, D, C, hρ, hrow, hI, hfibers, hdisjoint, hDeq, hD, hC, hcover, hclique⟩ :=
    hW.exists_independent_rows_two_clique_sides hd hgap hmax
  refine ⟨ρ, I, D, hρ, hrow, hI, hfibers, hdisjoint, hDeq, hD, ?_⟩
  exact hW.ae_complete_diffuse_of_two_clique_cover hd hgap D hD C hC
    (Filter.Eventually.of_forall hcover) hclique
end Erdos1017.CappedModel
end
end
-- CanonicalCutFibers
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
universe u v
variable {Ω ι : Type u} {A : Type v}
def canonicalZeroRelation (ν σ : ℝ) (φ : Ω → ℝ)
    (V : Ω → lp (fun _ : ι => ℝ) 2) (S : Set Ω) : Set (Ω × Ω) :=
  (S ×ˢ S) ∩ {p | canonicalPairing ν σ φ V p.1 p.2 = 0}
variable (ν σ : ℝ) (φ : Ω → ℝ) (V : Ω → lp (fun _ : ι => ℝ) 2) (S : Set Ω)
theorem strict_neighbor_sections_eq_of_row_eq (ρ : Ω → A)
    (hcoords : ∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y → φ x = φ y ∧ V x = V y)
    {x y : Ω} (hx : x ∈ S) (hy : y ∈ S) (heq : ρ x = ρ y) :
    {z | (x, z) ∈ canonicalZeroRelation ν σ φ V S ∧ φ x < φ z} =
      {z | (y, z) ∈ canonicalZeroRelation ν σ φ V S ∧ φ y < φ z} ∧
    {z | (z, x) ∈ canonicalZeroRelation ν σ φ V S ∧ φ z < φ x} =
      {z | (z, y) ∈ canonicalZeroRelation ν σ φ V S ∧ φ z < φ y} := by
  obtain ⟨hφ, hV⟩ := hcoords x hx y hy heq
  constructor <;> ext z <;>
    simp only [canonicalZeroRelation, mem_inter_iff, mem_prod, mem_ofPred_eq,
      canonicalPairing, hx, hy, true_and, and_true, hφ, hV]
theorem rightNeighborMass_canonicalZeroRelation [MeasurableSpace Ω] (μ : Measure Ω)
    {x : Ω} (hx : x ∈ S) :
    OrderedZeroRelation.rightNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ x =
      μ {y | y ∈ S ∧ φ x < φ y ∧ canonicalPairing ν σ φ V x y = 0} := by
  apply congrArg μ
  ext y
  simp only [canonicalZeroRelation, mem_inter_iff, mem_prod, mem_ofPred_eq, hx, true_and]
  tauto
theorem leftNeighborMass_canonicalZeroRelation [MeasurableSpace Ω] (μ : Measure Ω)
    {y : Ω} (hy : y ∈ S) :
    OrderedZeroRelation.leftNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ y =
      μ {x | x ∈ S ∧ φ x < φ y ∧ canonicalPairing ν σ φ V x y = 0} := by
  apply congrArg μ
  ext x
  simp only [canonicalZeroRelation, mem_inter_iff, mem_prod, mem_ofPred_eq, hy, and_true]
  tauto
theorem neighbor_masses_eq_of_row_eq [MeasurableSpace Ω] (μ : Measure Ω) (ρ : Ω → A)
    (hcoords : ∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y → φ x = φ y ∧ V x = V y)
    {x y : Ω} (hx : x ∈ S) (hy : y ∈ S) (heq : ρ x = ρ y) :
    OrderedZeroRelation.rightNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ x =
      OrderedZeroRelation.rightNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ y ∧
    OrderedZeroRelation.leftNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ x =
      OrderedZeroRelation.leftNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ y := by
  have hs := strict_neighbor_sections_eq_of_row_eq ν σ φ V S ρ hcoords hx hy heq
  exact ⟨congrArg μ hs.1, congrArg μ hs.2⟩
theorem leftSide_mem_iff_of_row_eq [MeasurableSpace Ω] (μ : Measure Ω) (ρ : Ω → A)
    (hcoords : ∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y → φ x = φ y ∧ V x = V y)
    {x y : Ω} (hx : x ∈ S) (hy : y ∈ S) (heq : ρ x = ρ y) :
    x ∈ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ ↔
      y ∈ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ := by
  change (0 < OrderedZeroRelation.rightNeighborMass μ _ φ x) ↔
    (0 < OrderedZeroRelation.rightNeighborMass μ _ φ y)
  rw [(neighbor_masses_eq_of_row_eq ν σ φ V S μ ρ hcoords hx hy heq).1]
theorem positive_fiber_one_side [MeasurableSpace Ω] (μ : Measure Ω)
    (hSae : ∀ᵐ x ∂μ, x ∈ S) (ρ : Ω → A)
    (hcoords : ∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y → φ x = φ y ∧ V x = V y)
    (r : A) (hmeas : MeasurableSet {x | ρ x = r}) (hpos : 0 < μ {x | ρ x = r}) :
    (∀ᵐ x ∂μ.restrict {x | ρ x = r},
      x ∈ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ) ∨
    (∀ᵐ x ∂μ.restrict {x | ρ x = r},
      x ∉ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ) := by
  obtain ⟨x, hxr, hxS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae hSae)
  have hgood : ∀ᵐ y ∂μ.restrict {x | ρ x = r}, y ∈ S ∧ ρ y = r :=
    (ae_restrict_of_ae hSae).and (ae_restrict_mem hmeas)
  by_cases hx : x ∈ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ
  · left
    filter_upwards [hgood] with y hy
    exact (leftSide_mem_iff_of_row_eq ν σ φ V S μ ρ hcoords hy.1 hxS
      (hy.2.trans hxr.symm)).mpr hx
  · right
    filter_upwards [hgood] with y hy
    exact fun hycut => hx ((leftSide_mem_iff_of_row_eq ν σ φ V S μ ρ hcoords hy.1 hxS
      (hy.2.trans hxr.symm)).mp hycut)
variable [MeasurableSpace Ω]
theorem measurableSet_canonicalZeroRelation (hS : MeasurableSet S)
    (hφ : StronglyMeasurable φ) (hV : StronglyMeasurable V) :
    MeasurableSet (canonicalZeroRelation ν σ φ V S) := by
  have hpair : StronglyMeasurable (fun p : Ω × Ω => canonicalPairing ν σ φ V p.1 p.2) := by
    unfold canonicalPairing
    fun_prop
  exact (hS.prod hS).inter (measurableSet_eq_fun hpair.measurable measurable_const)
omit [MeasurableSpace Ω] in
theorem canonicalZeroRelation_swap (p : Ω × Ω) :
    p ∈ canonicalZeroRelation ν σ φ V S ↔ p.swap ∈ canonicalZeroRelation ν σ φ V S := by
  have heq : canonicalPairing ν σ φ V p.2 p.1 = canonicalPairing ν σ φ V p.1 p.2 := by
    unfold canonicalPairing
    rw [real_inner_comm (V p.1) (V p.2)]
    ring
  change ((p.1 ∈ S ∧ p.2 ∈ S) ∧ canonicalPairing ν σ φ V p.1 p.2 = 0) ↔
    ((p.2 ∈ S ∧ p.1 ∈ S) ∧ canonicalPairing ν σ φ V p.2 p.1 = 0)
  rw [heq]
  tauto
theorem ae_distinct_row_zero_crosses_leftSide (μ : Measure Ω) [IsFiniteMeasure μ]
    (hS : MeasurableSet S) (hφ : StronglyMeasurable φ) (hV : StronglyMeasurable V)
    (ρ : Ω → A)
    (hnoMiddle : ∀ᵐ x ∂μ,
      OrderedZeroRelation.leftNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ x = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ (canonicalZeroRelation ν σ φ V S) φ x = 0)
    (hequal : ∀ᵐ p ∂μ.prod μ, p ∈ canonicalZeroRelation ν σ φ V S →
      φ p.1 = φ p.2 → ρ p.1 = ρ p.2) :
    ∀ᵐ p ∂μ.prod μ, p ∈ canonicalZeroRelation ν σ φ V S → ρ p.1 ≠ ρ p.2 →
      (p.1 ∈ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ ∧
        p.2 ∉ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ) ∨
      (p.2 ∈ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ ∧
        p.1 ∉ OrderedZeroRelation.leftSide μ (canonicalZeroRelation ν σ φ V S) φ) := by
  let Z := canonicalZeroRelation ν σ φ V S
  have hZ := measurableSet_canonicalZeroRelation ν σ φ V S hS hφ hV
  have hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z :=
    Filter.Eventually.of_forall (canonicalZeroRelation_swap ν σ φ V S)
  have hnull := OrderedZeroRelation.side_intersection_null Z φ hnoMiddle
  have hnot : ∀ᵐ x ∂μ, x ∉ OrderedZeroRelation.leftSide μ Z φ ∩
      OrderedZeroRelation.rightSide μ Z φ := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [OrderedZeroRelation.ae_unequal_pair_crosses Z hZ φ hφ.measurable hsym,
    hequal, Measure.quasiMeasurePreserving_fst.ae hnot,
    Measure.quasiMeasurePreserving_snd.ae hnot] with p hp he hx hy hpZ hne
  have hφne : φ p.1 ≠ φ p.2 := fun heq => hne (he hpZ heq)
  rcases hp hpZ hφne with hf | hr
  · exact Or.inl ⟨hf.1, fun hmem => hy ⟨hmem, hf.2⟩⟩
  · exact Or.inr ⟨hr.1, fun hmem => hx ⟨hmem, hr.2⟩⟩
end Erdos1017.KernelOperator
end
end
-- SelectedHomogeneousZeroCut
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_homogeneous_zero_cut
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ (σ : ℝ), 0 < σ ∧ ∃ (ι : Type u) (_ : Countable ι)
      (φ : Ω → ℝ) (V : Ω → lp (fun _ : ι => ℝ) 2)
      (ρ : Ω → Lp ℝ 2 μ) (S B : Set Ω),
      KernelOperator.CanonicalIndexTwoFeature μ (shiftedKernel W m) 4
        (2 * (c - m * d)) σ φ V ∧
      StronglyMeasurable ρ ∧ MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      KernelOperator.CanonicalZeroGeometry (2 * (c - m * d)) σ φ V S ∧
      (∀ x ∈ S, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y ↔ φ x = φ y ∧ V x = V y) ∧
      B = OrderedZeroRelation.leftSide μ
        (KernelOperator.canonicalZeroRelation (2 * (c - m * d)) σ φ V S) φ ∧
      MeasurableSet B ∧
      (∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
        (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B)) ∧
      (∀ r : Lp ℝ 2 μ, 0 < μ {x | ρ x = r} →
        (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ B) ∨
        (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∉ B)) := by
  obtain ⟨σ, hσ, ι, hcount, φ, V, ρ, S, hfeature, hρ, hS, hSae,
    hgeometry, hrowS, hcoords, hnone⟩ := hW.exists_canonical_middle_exclusion hd hgap hmax
  let ν := 2 * (c - m * d)
  let Z := KernelOperator.canonicalZeroRelation ν σ φ V S
  let B := OrderedZeroRelation.leftSide μ Z φ
  have hZ := KernelOperator.measurableSet_canonicalZeroRelation ν σ φ V S hS
    hfeature.scalar_measurable hfeature.feature_measurable
  have hB : MeasurableSet B := OrderedZeroRelation.measurableSet_leftSide Z hZ φ
    hfeature.scalar_measurable.measurable
  have hnoMiddle : ∀ᵐ y ∂μ, OrderedZeroRelation.leftNeighborMass μ Z φ y = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ Z φ y = 0 := by
    filter_upwards [hSae, hnone] with y hy hn
    change OrderedZeroRelation.leftNeighborMass μ
      (KernelOperator.canonicalZeroRelation ν σ φ V S) φ y = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ
        (KernelOperator.canonicalZeroRelation ν σ φ V S) φ y = 0
    rw [KernelOperator.leftNeighborMass_canonicalZeroRelation ν σ φ V S μ hy,
      KernelOperator.rightNeighborMass_canonicalZeroRelation ν σ φ V S μ hy]
    exact hn
  have hequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → φ p.1 = φ p.2 → ρ p.1 = ρ p.2 := by
    filter_upwards with p hp hφeq
    exact (hcoords p.1 hp.1.1 p.2 hp.1.2).mpr
      ⟨hφeq, (hgeometry.equal_scalar_zero_pair hp.1.1 hp.1.2 hφeq hp.2).1⟩
  have hcross := KernelOperator.ae_distinct_row_zero_crosses_leftSide ν σ φ V S μ hS
    hfeature.scalar_measurable hfeature.feature_measurable ρ hnoMiddle hequal
  refine ⟨σ, hσ, ι, hcount, φ, V, ρ, S, B, hfeature, hρ, hS, hSae,
    hgeometry, hrowS, hcoords, rfl, hB, ?_, ?_⟩
  · filter_upwards [hcross, hfeature.representation,
      Measure.quasiMeasurePreserving_fst.ae hSae,
      Measure.quasiMeasurePreserving_snd.ae hSae] with p hp hrep hx hy hzero hne
    apply hp ?_ hne
    exact ⟨⟨hx, hy⟩, hrep.symm.trans hzero⟩
  · intro r hr
    let : MeasurableSpace (Lp ℝ 2 μ) := borel _
    have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    exact KernelOperator.positive_fiber_one_side ν σ φ V S μ hSae ρ
      (fun x hx y hy heq => (hcoords x hx y hy).mp heq) r
      (hρ.measurable (measurableSet_singleton r)) hr
end Erdos1017.CappedModel
end
end
-- SelectedWholeRowStructure
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_whole_row_structure
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D B : Set Ω),
      StronglyMeasurable ρ ∧
      (∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x) ∧ I.Countable ∧
      (∀ r ∈ I, MeasurableSet {x | ρ x = r} ∧ 0 < μ {x | ρ x = r} ∧
        (∀ᵐ p ∂(μ.restrict {x | ρ x = r}).prod (μ.restrict {x | ρ x = r}),
          adjacencyKernel W p.1 p.2 = 0) ∧
        KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
          (adjacencyKernel W) (chargeKernel W) 4 m ρ r) ∧
      I.Pairwise (fun r t => Disjoint {x | ρ x = r} {x | ρ x = t}) ∧
      D = (⋃ r ∈ I, {x | ρ x = r})ᶜ ∧ MeasurableSet D ∧
      (∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → W.moment CappedColor.adjacency p = 1) ∧
      MeasurableSet B ∧
      (∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
        (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B)) ∧
      ∀ r : Lp ℝ 2 μ, 0 < μ {x | ρ x = r} →
        (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ B) ∨
        (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∉ B) := by
  obtain ⟨ρ, I, D, hρ, hrow, hI, hfibers, hdisjoint, hDeq, hD, hcomplete⟩ :=
    hW.exists_independent_rows_complete_remainder hd hgap hmax
  obtain ⟨σ, _, ι, _, φ, V, τ, S, B, _, hτ, _, hSae, _, hτrowS, _, _, hB,
    hcross, hside⟩ := hW.exists_homogeneous_zero_cut hd hgap hmax
  have hτrow : ∀ᵐ x ∂μ, (τ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x :=
    hSae.mono fun x hx => hτrowS x hx
  have heq : ρ =ᵐ[μ] τ := by
    filter_upwards [hrow, hτrow] with x hx hy
    exact Lp.ext (hx.trans hy.symm)
  have hcrossρ : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B) := by
    filter_upwards [hcross, Measure.quasiMeasurePreserving_fst.ae heq,
      Measure.quasiMeasurePreserving_snd.ae heq] with p hp hx hy hzero hne
    apply hp hzero
    rwa [← hx, ← hy]
  refine ⟨ρ, I, D, B, hρ, hrow, hI, hfibers, hdisjoint, hDeq, hD, hcomplete,
    hB, hcrossρ, ?_⟩
  intro r hr
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hρfiber : MeasurableSet {x | ρ x = r} := hρ.measurable (measurableSet_singleton r)
  have hτfiber : MeasurableSet {x | τ x = r} := hτ.measurable (measurableSet_singleton r)
  have hmeasure : μ {x | ρ x = r} = μ {x | τ x = r} := by
    apply measure_congr
    filter_upwards [heq] with x hx
    simp only [hx]
  have hrτ : 0 < μ {x | τ x = r} := hmeasure ▸ hr
  rcases hside r hrτ with hinside | houtside
  · left
    apply (ae_restrict_iff' hρfiber).mpr
    filter_upwards [heq, (ae_restrict_iff' hτfiber).mp hinside] with x hx hcut hxr
    exact hcut (hx.symm.trans hxr)
  · right
    apply (ae_restrict_iff' hρfiber).mpr
    filter_upwards [heq, (ae_restrict_iff' hτfiber).mp houtside] with x hx hcut hxr
    exact hcut (hx.symm.trans hxr)
end Erdos1017.CappedModel
end
end
-- WholeRowCrossBlocks
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem ae_eq_of_homogeneous_restricted_rows
    (K : Ω → Ω → ℝ) (f : Ω → ℝ) (hf : StronglyMeasurable f) (s t : Set Ω)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] f) :
    ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), K p.1 p.2 = f p.2 := by
  have hle : (μ.restrict s).prod (μ.restrict t) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hm := hK.mono_measure hle
  have he : (fun p : Ω × Ω => K p.1 p.2) =ᵐ[(μ.restrict s).prod (μ.restrict t)]
      hm.mk (fun p : Ω × Ω => K p.1 p.2) := hm.ae_eq_mk
  have hgood : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂μ.restrict t,
      hm.mk (fun p : Ω × Ω => K p.1 p.2) (x, y) = f y := by
    filter_upwards [hrows, Measure.ae_ae_of_ae_prod he] with x hx heq
    filter_upwards [ae_restrict_of_ae hx, heq] with y hy hz
    exact hz.symm.trans hy
  have hprod : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t),
      hm.mk (fun p : Ω × Ω => K p.1 p.2) p = f p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable
      (hf.comp_measurable measurable_snd).measurable)).mpr hgood
  exact he.trans hprod
theorem exists_cross_constant_of_homogeneous_rows
    (K : Ω → Ω → ℝ) (f g : Ω → ℝ) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (s t : Set Ω) (hspos : 0 < μ s) (htpos : 0 < μ t)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] f)
    (hrowt : ∀ᵐ x ∂μ.restrict t, K x =ᵐ[μ] g)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (B : ℝ) (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B) :
    ∃ q ∈ Icc (0 : ℝ) B,
      (f =ᵐ[μ.restrict t] fun _ => q) ∧ (g =ᵐ[μ.restrict s] fun _ => q) ∧
      ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), K p.1 p.2 = q := by
  have hle : (μ.restrict s).prod (μ.restrict t) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hleft := ae_eq_of_homogeneous_restricted_rows K f hf s t hK hrows
  have hright := (Measure.measurePreserving_swap (μ := μ.restrict s)
    (ν := μ.restrict t)).quasiMeasurePreserving.ae
      (ae_eq_of_homogeneous_restricted_rows K g hg t s hK hrowt)
  have hfg : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), g p.1 = f p.2 := by
    filter_upwards [hleft, hright, ae_mono hle hsym] with p hl hr hs
    exact hr.symm.trans (hs.symm.trans hl)
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne'
    (Measure.ae_ae_of_ae_prod hfg)
  have hfq : f =ᵐ[μ.restrict t] fun _ => g x := hx.mono (fun _ hy => hy.symm)
  have hgq : g =ᵐ[μ.restrict s] fun _ => g x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfg] with z hz
    obtain ⟨y, _, hy, hfy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae htpos.ne' (hz.and hfq)
    exact hy.trans hfy
  have hkq : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), K p.1 p.2 = g x := by
    filter_upwards [hleft, Measure.quasiMeasurePreserving_snd.ae hfq] with p hp hq
    exact hp.trans hq
  have hb : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), g x ∈ Icc (0 : ℝ) B := by
    filter_upwards [hkq, ae_mono hle hbound] with p hp hb
    rwa [← hp]
  obtain ⟨z, _, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne'
    (Measure.ae_ae_of_ae_prod hb)
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae htpos.ne' hz
  exact ⟨g x, hy, hfq, hgq, hkq⟩
theorem exists_whole_row_cross_block
    (K G Y : Ω → Ω → ℝ) (B m : ℝ) (R : Ω → Lp ℝ 2 μ) (r u : Lp ℝ 2 μ)
    (hrpos : 0 < μ {x | R x = r}) (hupos : 0 < μ {x | R x = u})
    (hr : WholeRowFiberData μ K G Y B m R r) (hu : WholeRowFiberData μ K G Y B m R u)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hG : AEStronglyMeasurable (fun p : Ω × Ω => G p.1 p.2) (μ.prod μ))
    (hY : AEStronglyMeasurable (fun p : Ω × Ω => Y p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B) :
    ∃ q ∈ Icc (0 : ℝ) B,
      ((r : Ω → ℝ) =ᵐ[μ.restrict {x | R x = u}] fun _ => q) ∧
      ((u : Ω → ℝ) =ᵐ[μ.restrict {x | R x = r}] fun _ => q) ∧
      ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
        K p.1 p.2 = q ∧ G p.1 p.2 = (if 0 < q then 1 else 0) ∧
          Y p.1 p.2 = q + m * (if 0 < q then 1 else 0) := by
  obtain ⟨q, hq, hrq, huq, hkq⟩ := exists_cross_constant_of_homogeneous_rows K r u
    (Lp.stronglyMeasurable r) (Lp.stronglyMeasurable u) _ _ hrpos hupos hK
    (hr.rows.mono (fun _ h => h.1)) (hu.rows.mono (fun _ h => h.1)) hsym B hbound
  have hrg : ∀ᵐ x ∂μ.restrict {x | R x = r}, G x =ᵐ[μ] fun y => if 0 < r y then 1 else 0 :=
    hr.rows.mono (fun _ h => h.2.1)
  have hry : ∀ᵐ x ∂μ.restrict {x | R x = r},
      Y x =ᵐ[μ] fun y => r y + m * (if 0 < r y then 1 else 0) :=
    hr.rows.mono (fun _ h => h.2.2)
  have hfg : StronglyMeasurable (fun y => if 0 < r y then (1 : ℝ) else 0) :=
    stronglyMeasurable_const.ite (measurableSet_lt measurable_const (Lp.stronglyMeasurable r).measurable)
      stronglyMeasurable_const
  have hfy : StronglyMeasurable (fun y => r y + m * (if 0 < r y then (1 : ℝ) else 0)) :=
    (Lp.stronglyMeasurable r).add (stronglyMeasurable_const.mul hfg)
  have hg := ae_eq_of_homogeneous_restricted_rows G _ hfg {x | R x = r} {x | R x = u} hG hrg
  have hy := ae_eq_of_homogeneous_restricted_rows Y _ hfy {x | R x = r} {x | R x = u} hY hry
  refine ⟨q, hq, hrq, huq, ?_⟩
  filter_upwards [hkq, hg, hy, Measure.quasiMeasurePreserving_snd.ae hrq] with p hk hg hy hq
  exact ⟨hk, by simpa only [hq] using hg, by simpa only [hq] using hy⟩
theorem whole_row_cross_block_missing_or_joined
    (K G Y : Ω → Ω → ℝ) (B m : ℝ) (R : Ω → Lp ℝ 2 μ) (r u : Lp ℝ 2 μ)
    (hrpos : 0 < μ {x | R x = r}) (hupos : 0 < μ {x | R x = u})
    (hr : WholeRowFiberData μ K G Y B m R r) (hu : WholeRowFiberData μ K G Y B m R u)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hG : AEStronglyMeasurable (fun p : Ω × Ω => G p.1 p.2) (μ.prod μ))
    (hY : AEStronglyMeasurable (fun p : Ω × Ω => Y p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B) :
    (∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}), G p.1 p.2 = 0) ∨
      (∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}), G p.1 p.2 = 1) := by
  obtain ⟨q, _, _, _, hcross⟩ := exists_whole_row_cross_block
    K G Y B m R r u hrpos hupos hr hu hK hG hY hsym hbound
  by_cases hq : 0 < q
  · exact Or.inr (hcross.mono (fun _ hp => by simpa only [hq, ↓reduceIte] using hp.2.1))
  · exact Or.inl (hcross.mono (fun _ hp => by simpa only [hq, ↓reduceIte] using hp.2.1))
theorem whole_row_cross_block_zero_of_positive_nonpositive
    (K G Y : Ω → Ω → ℝ) (B m : ℝ) (R : Ω → Lp ℝ 2 μ) (r u : Lp ℝ 2 μ)
    (hrpos : 0 < μ {x | R x = r}) (hupos : 0 < μ {x | R x = u})
    (hr : WholeRowFiberData μ K G Y B m R r) (hu : WholeRowFiberData μ K G Y B m R u)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hG : AEStronglyMeasurable (fun p : Ω × Ω => G p.1 p.2) (μ.prod μ))
    (hY : AEStronglyMeasurable (fun p : Ω × Ω => Y p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hbound : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ∈ Icc 0 B)
    (humeas : MeasurableSet {x | R x = u})
    (hmissing : 0 < μ ({x | R x = u} ∩ {x | r x ≤ 0})) :
    ((r : Ω → ℝ) =ᵐ[μ.restrict {x | R x = u}] fun _ => 0) ∧
      ((u : Ω → ℝ) =ᵐ[μ.restrict {x | R x = r}] fun _ => 0) ∧
      (∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
        K p.1 p.2 = 0 ∧ G p.1 p.2 = 0 ∧ Y p.1 p.2 = 0) := by
  obtain ⟨q, hq, hrq, huq, hcross⟩ := exists_whole_row_cross_block
    K G Y B m R r u hrpos hupos hr hu hK hG hY hsym hbound
  have hglobal := (ae_restrict_iff' humeas).mp hrq
  obtain ⟨y, hy, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmissing.ne'
    (ae_restrict_of_ae hglobal)
  have he : r y = q := hgood hy.1
  have hyzero : r y ≤ 0 := hy.2
  rw [he] at hyzero
  have hqzero : q = 0 := le_antisymm hyzero hq.1
  rw [hqzero] at hrq huq hcross
  exact ⟨hrq, huq, hcross.mono (fun _ hp => by simpa using hp)⟩
end Erdos1017.KernelOperator
end
end
-- NormalizedSetL2
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def normalizedSetL2 (s : Set Ω) (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  (μ.real s)⁻¹ • indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
theorem normalizedSetL2_bounded (s : Set Ω) (hs : MeasurableSet s) :
    normalizedSetL2 (μ := μ) s hs ∈ boundedL2Submodule μ := by
  apply (boundedL2Submodule μ).smul_mem
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [show ⇑(indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) =ᵐ[μ]
    s.indicator (fun _ => 1) from indicatorConstLp_coeFn] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]
theorem normalizedSetL2_inner (s : Set Ω) (hs : MeasurableSet s) (f : Lp ℝ 2 μ) :
    ⟪normalizedSetL2 (μ := μ) s hs, f⟫ = (μ.real s)⁻¹ * ∫ x in s, f x ∂μ := by
  rw [normalizedSetL2, real_inner_smul_left, L2.inner_indicatorConstLp_one]
theorem normalizedSetL2_inner_of_constant (s : Set Ω) (hs : MeasurableSet s)
    (hspos : 0 < μ s) (f : Lp ℝ 2 μ) (c : ℝ)
    (hf : ∀ᵐ x ∂μ.restrict s, f x = c) :
    ⟪normalizedSetL2 (μ := μ) s hs, f⟫ = c := by
  have hmass : μ.real s ≠ 0 := (ENNReal.toReal_pos hspos.ne' (measure_ne_top μ s)).ne'
  rw [normalizedSetL2_inner, integral_congr_ae hf, setIntegral_const]
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmass, one_mul]
theorem normalizedSetL2_integral (s : Set Ω) (hs : MeasurableSet s) (hspos : 0 < μ s) :
    (∫ x, normalizedSetL2 (μ := μ) s hs x ∂μ) = 1 := by
  rw [← inner_constant_one, real_inner_comm]
  exact normalizedSetL2_inner_of_constant s hs hspos (Lp.const 2 μ (1 : ℝ)) 1
    (ae_restrict_of_ae (Lp.coeFn_const 2 μ (1 : ℝ)))
theorem operator_normalizedSetL2_of_homogeneous_rows
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (s : Set Ω) (hs : MeasurableSet s) (hspos : 0 < μ s) (r : Lp ℝ 2 μ)
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] (r : Ω → ℝ)) :
    operator K hB0 hK hB (normalizedSetL2 s hs) = r := by
  apply ext_inner_right ℝ
  intro f
  have hsymmetric := operator_symmetric K hB0 hK hB hsym (normalizedSetL2 s hs) f
  change ⟪operator K hB0 hK hB (normalizedSetL2 s hs), f⟫ =
    ⟪normalizedSetL2 s hs, operator K hB0 hK hB f⟫ at hsymmetric
  rw [hsymmetric]
  apply normalizedSetL2_inner_of_constant s hs hspos
  filter_upwards [hrows, ae_restrict_of_ae (onL2_coe K hK hB f)] with x hx hfx
  change onL2 K hK hB f x = _
  rw [hfx, applyKernel, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial]
  ring
theorem homogeneous_row_zero_of_zero_rectangle
    (K : Ω → Ω → ℝ) (s t : Set Ω) (hspos : 0 < μ s) (r : Lp ℝ 2 μ)
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] (r : Ω → ℝ))
    (hzero : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), K p.1 p.2 = 0) :
    ∀ᵐ y ∂μ.restrict t, r y = 0 := by
  have hsections := Measure.ae_ae_of_ae_prod hzero
  have hgood : ∀ᵐ x ∂μ.restrict s,
      (K x =ᵐ[μ] (r : Ω → ℝ)) ∧ ∀ᵐ y ∂μ.restrict t, K x y = 0 := hrows.and hsections
  obtain ⟨x, _, hx, hzx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne' hgood
  filter_upwards [ae_restrict_of_ae hx, hzx] with y hy hz
  exact hy.symm.trans hz
theorem degree_ne_of_homogeneous_zero_blocks
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (g : Lp ℝ 2 μ)
    (hrigid : ∀ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 → ⟪g, f⟫ = 0 →
        ⟪operator K hB0 hK hB f, f⟫ = 0 → operator K hB0 hK hB f = 0)
    (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hspos : 0 < μ s) (htpos : 0 < μ t) (r u : Lp ℝ 2 μ) (hru : r ≠ u)
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] (r : Ω → ℝ))
    (hrowt : ∀ᵐ x ∂μ.restrict t, K x =ᵐ[μ] (u : Ω → ℝ))
    (hss : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict s), K p.1 p.2 = 0)
    (htt : ∀ᵐ p ∂(μ.restrict t).prod (μ.restrict t), K p.1 p.2 = 0)
    (hst : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), K p.1 p.2 = 0)
    (a b : ℝ) (hgs : ∀ᵐ x ∂μ.restrict s, g x = a)
    (hgt : ∀ᵐ x ∂μ.restrict t, g x = b) : a ≠ b := by
  intro hab
  let v := normalizedSetL2 (μ := μ) s hs
  let w := normalizedSetL2 (μ := μ) t ht
  let T := operator K hB0 hK hB
  have hTv : T v = r :=
    operator_normalizedSetL2_of_homogeneous_rows K hB0 hK hB hsym s hs hspos r hrows
  have hTw : T w = u :=
    operator_normalizedSetL2_of_homogeneous_rows K hB0 hK hB hsym t ht htpos u hrowt
  have hrs : ⟪r, v⟫ = 0 := by
    rw [real_inner_comm]
    exact normalizedSetL2_inner_of_constant s hs hspos r 0
      (homogeneous_row_zero_of_zero_rectangle K s s hspos r hrows hss)
  have hrt : ⟪r, w⟫ = 0 := by
    rw [real_inner_comm]
    exact normalizedSetL2_inner_of_constant t ht htpos r 0
      (homogeneous_row_zero_of_zero_rectangle K s t hspos r hrows hst)
  have hut : ⟪u, w⟫ = 0 := by
    rw [real_inner_comm]
    exact normalizedSetL2_inner_of_constant t ht htpos u 0
      (homogeneous_row_zero_of_zero_rectangle K t t htpos u hrowt htt)
  have hus : ⟪u, v⟫ = 0 := by
    rw [← hTw]
    have h := operator_symmetric K hB0 hK hB hsym w v
    change ⟪T w, v⟫ = ⟪w, T v⟫ at h
    rw [h, hTv, real_inner_comm, hrt]
  have hf : v - w ∈ boundedL2Submodule μ := (boundedL2Submodule μ).sub_mem
    (normalizedSetL2_bounded s hs) (normalizedSetL2_bounded t ht)
  have hmean : (∫ x, (v - w) x ∂μ) = 0 := by
    rw [← inner_constant_one, inner_sub_right, inner_constant_one, inner_constant_one,
      normalizedSetL2_integral s hs hspos, normalizedSetL2_integral t ht htpos, sub_self]
  have hdegree : ⟪g, v - w⟫ = 0 := by
    rw [inner_sub_right, ← real_inner_comm g v, ← real_inner_comm g w,
      normalizedSetL2_inner_of_constant s hs hspos g a hgs,
      normalizedSetL2_inner_of_constant t ht htpos g b hgt, hab, sub_self]
  have henergy : ⟪T (v - w), v - w⟫ = 0 := by
    rw [map_sub, hTv, hTw, inner_sub_left, inner_sub_right, inner_sub_right,
      hrs, hrt, hus, hut]
    ring
  have hnull : T (v - w) = 0 := hrigid (v - w) hf hmean hdegree henergy
  rw [map_sub, hTv, hTw, sub_eq_zero] at hnull
  exact hru hnull
end Erdos1017.KernelOperator
end
end
-- QuadraticTangentNullCorrection
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
theorem tangent_null_density_coefficient_eq_zero (a b c d α q : ℝ)
    (hb : 0 < b) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ t s : ℝ, |t| < ε → |s| < ε →
      a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2 = 0 →
      2 * α * t * s + q * s ^ 2 ≤ 0) : a = 0 := by
  let k := correctionFactor a b c d
  have hk : ContinuousAt k 0 := correctionFactor_continuousAt_zero a b c d hb
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * k t) 0 := by fun_prop
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hs' : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * k t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  have hmix : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 3 * (α * k t) ≤ 0 := by
    filter_upwards [ht, hs', correctionFactor_solves_eventually a b c d hb]
      with t ht hs hroot
    have h := hmax t (t ^ 2 * k t) ht hs hroot
    have hnonneg := mul_nonneg hq.le (sq_nonneg (t ^ 2 * k t))
    nlinarith
  have hlim : Tendsto (fun t => α * k t) (𝓝 (0 : ℝ)) (𝓝 (α * k 0)) :=
    hk.const_mul α
  have hright : α * k 0 ≤ 0 := by
    apply le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    filter_upwards [hmix.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hmix ht
    exact nonpos_of_mul_nonpos_right hmix (pow_pos (show 0 < t from ht) 3)
  have hleft : 0 ≤ α * k 0 := by
    apply ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ))))
    filter_upwards [hmix.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hmix ht
    have hneg : (-t) ^ 3 * (-(α * k t)) ≤ 0 := by
      convert hmix using 1
      ring
    have h := nonpos_of_mul_nonpos_right hneg (pow_pos (neg_pos.mpr ht) 3)
    linarith
  have hprod : α * k 0 = 0 := le_antisymm hright hleft
  by_cases ha : a = 0
  · exact ha
  have hk0 : k 0 ≠ 0 := by
    dsimp only [k]
    rw [correctionFactor_zero a b c d hb]
    exact div_ne_zero (neg_ne_zero.mpr ha) hb.ne'
  have hα : α = 0 := (mul_eq_zero.mp hprod).resolve_right hk0
  exact (null_density_coefficients_eq_zero 0 a b c d q hb hq ε hε (by
    intro t s ht hs hroot
    have h := hmax t s ht hs (by simpa only [zero_mul, zero_add] using hroot)
    simpa only [hα, mul_zero, zero_mul, zero_add] using h)).2
end Erdos1017.Variation
end
end
-- FullTangentNullDensity
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem full_tangent_null_density_of_transverse
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Variation.WeightDirections μ)
    (hdegree : Variation.weightFirstVariation (adjacencyOperator W) f = 0)
    (henergy : Variation.weightSecondVariation (shiftedOperator W m) f f = 0) :
    Variation.weightSecondVariation (adjacencyOperator W) f f = 0 := by
  let A := adjacencyOperator W
  let M := shiftedOperator W m
  let one := Lp.const 2 μ (1 : ℝ)
  let ε := 1 / (‖f‖ + ‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖f‖ + ‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hMsym : M.toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric _ _ _ _
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  apply Variation.tangent_null_density_coefficient_eq_zero
    (Variation.weightSecondVariation A f f) (Variation.weightFirstVariation A u)
    (Variation.weightSecondVariation A f u) (Variation.weightSecondVariation A u u)
    (Variation.weightSecondVariation M f u) (Variation.weightSecondVariation M u u)
    hu hq ε hε
  intro t s ht hs hroot
  let v := t • f + s • u
  have hnorm : ‖v‖ < 1 := by
    have hn := norm_add_le (t • f) (s • u)
    simp only [norm_smul, Real.norm_eq_abs] at hn
    have hfbound := mul_le_mul_of_nonneg_right ht.le (norm_nonneg f)
    have hubound := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
    dsimp only [v]
    nlinarith
  have hden : ⟪A (Variation.vertexWeight v), Variation.vertexWeight v⟫ = ⟪A one, one⟫ := by
    rw [Variation.vertexWeight, Variation.weighted_quadratic_expansion A
      (adjacencyOperator_symmetric W)]
    have hquad : Variation.weightFirstVariation A v +
        Variation.weightSecondVariation A v v =
        Variation.weightSecondVariation A f f * t ^ 2 +
          (Variation.weightFirstVariation A u + 2 * Variation.weightSecondVariation A f u * t) * s +
            Variation.weightSecondVariation A u u * s ^ 2 := by
      dsimp only [v]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Variation.weightSecondVariation_symm A (adjacencyOperator_symmetric W) u f,
        hdegree]
      ring
    rw [add_assoc, hquad, hroot, add_zero]
  have hdenPair : Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight v) =
      Variation.weightedPairIntegral (adjacencyKernel W) one := by
    simpa only [weighted_adjacency_eq] using hden
  have hcharge := full_weight_local_max W hW hopt v hnorm hdenPair
  rw [weighted_charge_eq, weighted_charge_eq] at hcharge
  have hshift : ⟪M (Variation.vertexWeight v), Variation.vertexWeight v⟫ - ⟪M one, one⟫ ≤ 0 := by
    dsimp only [M]
    rw [shiftedOperator_eq]
    simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    change ⟪chargeOperator W (Variation.vertexWeight v), Variation.vertexWeight v⟫ -
        m * ⟪A (Variation.vertexWeight v), Variation.vertexWeight v⟫ -
        (⟪chargeOperator W one, one⟫ - m * ⟪A one, one⟫) ≤ 0
    rw [hden]
    linarith
  have hcost := Variation.weighted_quadratic_expansion M hMsym v
  change _ = ⟪M one, one⟫ + _ + _ at hcost
  rw [hfirst, LinearMap.zero_apply, add_zero] at hcost
  have hquad : Variation.weightSecondVariation M v v =
      2 * Variation.weightSecondVariation M f u * t * s +
        Variation.weightSecondVariation M u u * s ^ 2 := by
    dsimp only [v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Variation.weightSecondVariation_symm M hMsym u f, henergy]
    ring
  rw [hquad] at hcost
  change ⟪M (Variation.vertexWeight v), Variation.vertexWeight v⟫ =
    ⟪M one, one⟫ + (2 * Variation.weightSecondVariation M f u * t * s +
      Variation.weightSecondVariation M u u * s ^ 2) at hcost
  linarith
theorem full_tangent_null_density
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Variation.WeightDirections μ)
    (hdegree : Variation.weightFirstVariation (adjacencyOperator W) f = 0)
    (henergy : Variation.weightSecondVariation (shiftedOperator W m) f f = 0) :
    Variation.weightSecondVariation (adjacencyOperator W) f f = 0 := by
  have hu := full_positive_direction_transverse W hW hopt m hfirst hregular u hq
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · apply full_tangent_null_density_of_transverse W hW hopt m hfirst (-u)
      (by simpa only [map_neg] using neg_pos.mpr hneg) _ f hdegree henergy
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hq
  · exact full_tangent_null_density_of_transverse W hW hopt m hfirst u hpos hq f hdegree henergy
theorem full_tangent_null_vector_density
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0)
    (henergy : ⟪shiftedOperator W m f, f⟫ = 0) :
    ⟪adjacencyOperator W f, f⟫ = 0 := by
  obtain ⟨g, hg⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  have hgdegree : Variation.weightFirstVariation (adjacencyOperator W) g = 0 := by
    change 2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 g⟫ = 0
    rw [hg, hdegree, mul_zero]
  have hgenergy : Variation.weightSecondVariation (shiftedOperator W m) g g = 0 := by
    change ⟪shiftedOperator W m (Variation.directionToL2 g), Variation.directionToL2 g⟫ = 0
    rwa [hg]
  have h := full_tangent_null_density W hW hopt m hfirst hregular u hq g hgdegree hgenergy
  change ⟪adjacencyOperator W (Variation.directionToL2 g), Variation.directionToL2 g⟫ = 0 at h
  rwa [hg] at h
theorem full_tangent_null_vector_density_of_positive_eigenvector
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hwmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (heigen : shiftedOperator W m w = σ • w)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0)
    (henergy : ⟪shiftedOperator W m f, f⟫ = 0) :
    ⟪adjacencyOperator W f, f⟫ = 0 := by
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hwmean σ hσ heigen
  exact full_tangent_null_vector_density W hW hopt m ν hrow hregular u hq
    f hf hmean hdegree henergy
end Erdos1017.CappedModel
end
end
-- LinearFractionalExtremum
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def linearFractional (a b c d t : ℝ) : ℝ := (a + b * t) / (c + d * t)
theorem linearFractional_eventually_ne_zero_den (c d : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), c + d * t ≠ 0 := by
  have h : ContinuousAt (fun t : ℝ => c + d * t) 0 := by fun_prop
  exact h.eventually_ne (by simpa using hc)
theorem linearFractional_hasDerivAt_zero (a b c d : ℝ) (hc : c ≠ 0) :
    HasDerivAt (linearFractional a b c d) ((b * c - a * d) / c ^ 2) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have hn := (hi.const_mul b).const_add a
  have hd := (hi.const_mul d).const_add c
  convert hn.div hd (by simpa using hc) using 1
  · funext t
    rfl
  · simp
theorem linearFractional_cross_eq_of_local_min {a b c d : ℝ} (hc : c ≠ 0)
    (hmin : IsLocalMin (linearFractional a b c d) 0) : b * c = a * d := by
  have hzero := hmin.hasDerivAt_eq_zero (linearFractional_hasDerivAt_zero a b c d hc)
  have hnum : b * c - a * d = 0 := (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hc)
  exact sub_eq_zero.mp hnum
theorem linearFractional_eq_of_cross_eq {a b c d t : ℝ} (hc : c ≠ 0)
    (hcross : b * c = a * d) (ht : c + d * t ≠ 0) :
    linearFractional a b c d t = a / c := by
  unfold linearFractional
  apply (div_eq_div_iff ht hc).mpr
  calc
    (a + b * t) * c = a * c + (b * c) * t := by ring
    _ = a * (c + d * t) := by
      rw [hcross]
      ring
theorem linearFractional_eq_of_local_min {a b c d t : ℝ} (hc : c ≠ 0)
    (hmin : IsLocalMin (linearFractional a b c d) 0) (ht : c + d * t ≠ 0) :
    linearFractional a b c d t = a / c :=
  linearFractional_eq_of_cross_eq hc (linearFractional_cross_eq_of_local_min hc hmin) ht
theorem linearFractional_eq_at_zero_of_local_min {a b c d t : ℝ} (hc : c ≠ 0)
    (hmin : IsLocalMin (linearFractional a b c d) 0) (ht : c + d * t ≠ 0) :
    linearFractional a b c d t = linearFractional a b c d 0 := by
  simpa only [linearFractional, mul_zero, add_zero] using linearFractional_eq_of_local_min hc hmin ht
theorem linearFractional_eventually_eq_of_local_min {a b c d : ℝ} (hc : c ≠ 0)
    (hmin : IsLocalMin (linearFractional a b c d) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), linearFractional a b c d t = a / c := by
  filter_upwards [linearFractional_eventually_ne_zero_den c d hc] with t ht
  exact linearFractional_eq_of_local_min hc hmin ht
end Erdos1017.Variation
end
end
-- FullSelectedNullRigidity
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem FullStationaryClass.selected_null_row_of_adjacency_null {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (h u : Variation.WeightDirections μ)
    (hu : Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0)
    (hfirst : Variation.weightFirstVariation (adjacencyOperator W) h = 0)
    (hA : Variation.weightSecondVariation (adjacencyOperator W) h h = 0)
    (hM : Variation.weightSecondVariation (shiftedOperator W m) h h = 0) :
    shiftedOperator W m (Variation.directionToL2 h) = 0 := by
  let one := Lp.const 2 μ (1 : ℝ)
  let v := Variation.directionToL2 h
  let z := Variation.directionToL2 u
  let a := ⟪chargeOperator W one, z⟫
  let b := ⟪chargeOperator W v, z⟫
  let e := ⟪adjacencyOperator W one, z⟫
  let k := ⟪adjacencyOperator W v, z⟫
  let R := Variation.linearFractional a b e k
  have he : e ≠ 0 := by
    intro hz
    apply hu
    change 2 * e = 0
    rw [hz, mul_zero]
  have hbase : a = m * e := by
    have hh := LinearMap.congr_fun
      (firstVariation_identity_of_shifted_zero W m
        (shiftedFirstVariation_zero_of_stationary W m _ hW.stationary)) u
    change 2 * a = m * (2 * e) at hh
    linarith
  have hR0 : R 0 = m := by
    change (a + b * 0) / (e + k * 0) = m
    simpa only [mul_zero, add_zero] using (div_eq_iff he).mpr hbase
  have hYpoly (t : ℝ) :
      ⟪chargeOperator W (Variation.vertexWeight (t • h)), z⟫ = a + b * t := by
    simp only [Variation.vertexWeight, map_add, map_smul, inner_add_left, real_inner_smul_left]
    change a + t * b = a + b * t
    ring
  have hApoly (t : ℝ) :
      ⟪adjacencyOperator W (Variation.vertexWeight (t • h)), z⟫ = e + k * t := by
    simp only [Variation.vertexWeight, map_add, map_smul, inner_add_left, real_inner_smul_left]
    change e + t * k = e + k * t
    ring
  have hnear := hW.eventually_reweight hd h u hu hfirst hA hM
  have hden := Variation.linearFractional_eventually_ne_zero_den e k he
  have hcomparison : ∀ᶠ t : ℝ in nhds 0, ∃ ht : ‖t • h‖ < 1,
      shiftedOperator W (R t) (Variation.vertexWeight (t • h)) =
        (2 * (c - R t * d)) • one ∧ m ≤ R t := by
    filter_upwards [hnear, hden] with t ht hden
    obtain ⟨htweight, hclass⟩ := ht
    let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (t • h))
    have : IsProbabilityMeasure ν := weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (t • h))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (t • h) htweight)
      (Variation.vertexWeight_integral (t • h))
    obtain ⟨n, hn, hrow⟩ := hclass
    have hscalar : n = R t := by
      have hh := congrArg (fun f : Lp ℝ 2 μ => ⟪f, z⟫) hrow
      rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, KernelOperator.inner_constant_one,
        Variation.direction_integral_zero, mul_zero] at hh
      rw [hYpoly, hApoly] at hh
      change n = (a + b * t) / (e + k * t)
      apply (eq_div_iff hden).mpr
      linarith
    have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
    obtain ⟨V, hV, _⟩ := exists_fullStationary_transport_of_ac (μ := μ) hac hn
    refine ⟨htweight, ?_, ?_⟩
    · simpa only [hscalar] using hrow
    · simpa only [hscalar] using hmin V n hV
  have hlocal : IsLocalMin R 0 := by
    filter_upwards [hcomparison] with t ht
    rw [hR0]
    exact ht.choose_spec.2
  have hconstant := Variation.linearFractional_eventually_eq_of_local_min he hlocal
  have hconstant' : ∀ᶠ t : ℝ in nhds 0, R t = m := by
    filter_upwards [hconstant] with t ht
    exact ht.trans ((div_eq_iff he).mpr hbase)
  have hpositive : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨hcomp, hconst⟩, htpos⟩ :=
    (((hcomparison.and hconstant').filter_mono nhdsWithin_le_nhds).and hpositive).exists
  obtain ⟨htweight, hrow, _⟩ := hcomp
  rw [hconst] at hrow
  have hold : shiftedOperator W m one = (2 * (c - m * d)) • one :=
    KernelOperator.constant_one_eigenvector_of_stationary (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) _ hW.stationary
  rw [Variation.vertexWeight, map_smul, map_add, map_smul, hold] at hrow
  have hz : t • shiftedOperator W m v = 0 := add_left_cancel (hrow.trans (add_zero _).symm)
  exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt htpos)
theorem FullStationaryClass.selected_tangent_null_rigidity {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (h : Variation.WeightDirections μ)
    (hdegree : Variation.weightFirstVariation (adjacencyOperator W) h = 0)
    (henergy : Variation.weightSecondVariation (shiftedOperator W m) h h = 0) :
    Variation.weightSecondVariation (adjacencyOperator W) h h = 0 ∧
      shiftedOperator W m (Variation.directionToL2 h) = 0 := by
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hfirst := shiftedFirstVariation_zero_of_stationary W m _ hW.stationary
  have hA := full_tangent_null_density W hW.full hopt m hfirst hregular u hq
    h hdegree henergy
  have hu := full_positive_direction_transverse W hW.full hopt m hfirst hregular u hq
  exact ⟨hA, hW.selected_null_row_of_adjacency_null hd hmin h u hu hdegree hA henergy⟩
theorem FullStationaryClass.selected_tangent_null_vector_rigidity
    {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0)
    (henergy : ⟪shiftedOperator W m f, f⟫ = 0) :
    ⟪adjacencyOperator W f, f⟫ = 0 ∧ shiftedOperator W m f = 0 := by
  obtain ⟨h, hh⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
  have hdegree' : Variation.weightFirstVariation (adjacencyOperator W) h = 0 := by
    change 2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 h⟫ = 0
    rw [hh, hdegree, mul_zero]
  have henergy' : Variation.weightSecondVariation (shiftedOperator W m) h h = 0 := by
    change ⟪shiftedOperator W m (Variation.directionToL2 h), Variation.directionToL2 h⟫ = 0
    rwa [hh]
  obtain ⟨hA, hM⟩ := hW.selected_tangent_null_rigidity hd hmin hregular u hq
    h hdegree' henergy'
  change ⟪adjacencyOperator W (Variation.directionToL2 h), Variation.directionToL2 h⟫ = 0 at hA
  rw [hh] at hA hM
  exact ⟨hA, hM⟩
theorem FullStationaryClass.selected_tangent_null_vector_rigidity_of_positive_eigenvector
    {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hwmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (heigen : shiftedOperator W m w = σ • w)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0)
    (henergy : ⟪shiftedOperator W m f, f⟫ = 0) :
    ⟪adjacencyOperator W f, f⟫ = 0 ∧ shiftedOperator W m f = 0 := by
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hwmean σ hσ heigen
  exact hW.selected_tangent_null_vector_rigidity hd hmin hregular u hq
    f hf hmean hdegree henergy
end Erdos1017.CappedModel
end
end
