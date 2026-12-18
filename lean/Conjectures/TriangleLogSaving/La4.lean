import Mathlib

/- Count arbitrary small test sets. They can all be completed to admissible
sets by adding points at the right edge, where translates stay near the edge.
A template covering the completion then determines most of the test set. -/

namespace TolerantTemplate
open Finset

private lemma one_bound (v H r : ℕ) (hv : 20*v ≤ 7*H) (hr : 200*r ≤ H) :
    5^(19*r) * (v.choose (19*r) * H.choose r) ≤ 2^(39*r) * H.choose (20*r) := by
  have hv' : 5*v ≤ 2*((H-r)+1-19*r) := by omega
  have hp : 5^(19*r) * v.choose (19*r) ≤ 2^(19*r) * (H-r).choose (19*r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (19*r))
    rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm (Nat.factorial _) (2^_), ← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ 5^(19*r)*v^(19*r) := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
      _ ≤ 2^(19*r)*((H-r)+1-19*r)^(19*r) := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hv' _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  have he := Nat.choose_mul (n := H) (show r ≤ 20*r by omega)
  rw [show 20*r-r = 19*r by omega] at he
  calc
    _ = (5^(19*r)*v.choose (19*r)) * H.choose r := by rw [mul_assoc]
    _ ≤ (2^(19*r)*(H-r).choose (19*r)) * H.choose r := Nat.mul_le_mul_right _ hp
    _ = 2^(19*r)*(H.choose (20*r)*(20*r).choose r) := by rw [he]; ring
    _ ≤ 2^(19*r)*(H.choose (20*r)*2^(20*r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [show 39*r = 19*r+20*r by omega, pow_add]; ring

private lemma family_bound (H r : ℕ) (hr : 200*r ≤ H) (A : Finset (Finset ℕ))
    (hv : ∀ V ∈ A, 20*V.card ≤ 7*H)
    (h : ∀ U ∈ (range H).powersetCard (20*r), ∃ V ∈ A, (U \ V).card ≤ r) :
    2^r ≤ A.card := by
  let C := fun V : Finset ℕ =>
    ((V.powersetCard (19*r)) ×ˢ ((range H).powersetCard r)).image (fun p => p.1 ∪ p.2)
  have hs : (range H).powersetCard (20*r) ⊆ A.biUnion C := by
    intro U hU
    obtain ⟨V, hV, hUV⟩ := h U hU
    obtain ⟨hUG, hc⟩ := mem_powersetCard.mp hU
    have hi := card_sdiff_add_card_inter U V
    obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (s := U ∩ V) (show 19*r ≤ _ by omega)
    have hFU : F ⊆ U := hF.trans inter_subset_left
    refine mem_biUnion.mpr ⟨V, hV, mem_image.mpr ⟨(F, U \ F), mem_product.mpr ⟨?_,?_⟩,
      union_sdiff_of_subset hFU⟩⟩
    · exact mem_powersetCard.mpr ⟨hF.trans inter_subset_right,hFc⟩
    · exact mem_powersetCard.mpr ⟨sdiff_subset.trans hUG, by
        change (U \ F).card = r
        rw [card_sdiff_of_subset hFU]; omega⟩
  have hl : H.choose (20*r) ≤ ∑ V ∈ A, (C V).card := by
    simpa only [card_powersetCard, card_range] using (card_le_card hs).trans card_biUnion_le
  have hu : 5^(19*r) * H.choose (20*r) ≤ A.card * 2^(39*r) * H.choose (20*r) := by
    apply le_trans (Nat.mul_le_mul_left _ hl)
    rw [mul_sum, mul_assoc, ← smul_eq_mul A.card, ← sum_const]
    apply sum_le_sum
    intro V hV
    have hcv : (C V).card ≤ V.card.choose (19*r) * H.choose r := by
      apply card_image_le.trans
      rw [card_product, card_powersetCard, card_powersetCard, card_range]
    exact (Nat.mul_le_mul_left _ hcv).trans (one_bound _ _ _ (hv V hV) hr)
  have hq := Nat.le_of_mul_le_mul_right hu (Nat.choose_pos (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(39*r) by positivity)
  apply le_trans _ hq
  rw [← pow_add, show r+39*r = 40*r by omega, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) _

end TolerantTemplate


open Finset in
theorem Conjectures.TriangleLogSaving.La4 : (
open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let G := Finset.range H
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun B : Finset ℕ => (B.biUnion fun x => D.image (fun d => x+d)) ∩ G
∀ A : Finset (Finset ℕ), (∀ V ∈ A, V ⊆ G ∧ 20*V.card ≤ 7*H) →
 (∀ B ∈ G.powerset, B.card = 72*H/(25*M) → 3*(T B).card ≤ H →
   ∃ V ∈ A, 1000*M*(B \ V).card ≤ H) →
 Real.exp (c*H/M) ≤ (A.card:ℝ)
) := by
  refine ⟨1/1000, by norm_num, 64, by decide, ?_⟩
  intro M hM H G D T A hv hc
  have hm : 0 < M := by omega
  have hlarge : 400*M ≤ H := by
    change 400*M ≤ 2^M
    clear hc hv A T D G H hm
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  let r := H / (200*M)
  let b := 72*H / (25*M)
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by positivity : 0 < 200*M)).mpr (by omega)
  have hlo : 200*(M*r) ≤ H := by
    rw [← mul_assoc, mul_comm]
    exact Nat.div_mul_le_self _ _
  have hhi : H ≤ 400*(M*r) := by
    have h : H < r*(200*M)+200*M := Nat.lt_div_mul_add (by positivity)
    nlinarith [Nat.mul_le_mul_left M hr]
  have hrM : r ≤ M*r := by simpa using Nat.mul_le_mul_right r hm
  have hb : 20*r ≤ b := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 25*M)).mpr
    nlinarith
  have hb' : b ≤ H/8 := by
    have h : b * (25*M) ≤ 72*H := Nat.div_mul_le_self _ _
    nlinarith [Nat.mul_le_mul_left b hM, Nat.lt_div_mul_add (a := H) (b := 8) (by decide)]
  have hw : 2^r ≤ A.card := by
    apply TolerantTemplate.family_bound H r (by omega) A (fun V hV => (hv V hV).2)
    intro U hU
    obtain ⟨hUG, hUc⟩ := mem_powersetCard.mp hU
    let J := Ico (H-H/8) H
    have hJ : J.card = H/8 := by unfold J; rw [Nat.card_Ico]; omega
    have hsize : b - 20*r ≤ (J \ U).card := by have := le_card_sdiff U J; omega
    obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq hsize
    have hFG : F ⊆ G := by
      intro x hx
      exact mem_range.mpr (mem_Ico.mp (mem_sdiff.mp (hF hx)).1).2
    have hdis : Disjoint U F := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hF hy)).2 hx
    have hBc : (U ∪ F).card = b := by rw [card_union_of_disjoint hdis]; omega
    let S := fun x : ℕ => D.image (fun d => x+d)
    have hS : (U.biUnion S).card ≤ 20*(M*r) := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ U, M := by
          apply sum_le_sum
          intro x _
          have hd : D.card ≤ M := card_image_le.trans (card_range M).le
          exact card_image_le.trans hd
        _ = _ := by rw [sum_const, smul_eq_mul, hUc]; ring
    have hT : T (U ∪ F) ⊆ (U.biUnion S) ∪ J := by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_inter.mp hy
      obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp h1
      rcases mem_union.mp hx with hu | hf
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hu,hxy⟩)
      · obtain ⟨d,_,rfl⟩ := mem_image.mp hxy
        have hx' := (mem_Ico.mp (mem_sdiff.mp (hF hf)).1).1
        exact mem_union_right _ (mem_Ico.mpr ⟨hx'.trans (Nat.le_add_right _ _),mem_range.mp h2⟩)
    have ht : 3*(T (U ∪ F)).card ≤ H := by
      have hz := (card_le_card hT).trans (card_union_le _ _)
      omega
    obtain ⟨V, hV, htV⟩ := hc (U ∪ F) (mem_powerset.mpr (union_subset hUG hFG)) hBc ht
    refine ⟨V,hV,?_⟩
    have hu : U \ V ⊆ (U ∪ F) \ V := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    apply (card_le_card hu).trans
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1000*M)
    exact htV.trans (hhi.trans (by nlinarith))
  calc
    _ ≤ Real.exp (r * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr
      have he : (H:ℝ) ≤ 400*(M*r:ℝ) := by exact_mod_cast hhi
      linarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
        (by positivity : 0 ≤ (M:ℝ)*r)]
    _ = (2:ℝ)^r := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ _ := by exact_mod_cast hw
