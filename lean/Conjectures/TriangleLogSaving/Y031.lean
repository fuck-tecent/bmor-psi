import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Y031 : (∃ C : ℝ, 0 < C ∧
  ∀ (A0 CG T : ℝ) (n : ℕ) (γ : Fin n → ℝ),
    0 ≤ A0 → 0 ≤ CG → 4 ≤ T →
    (∀ j : Fin n, 0 < γ j) →
    (∀ u : ℝ, 0 ≤ u →
      ((Finset.univ.filter (fun j : Fin n => u ≤ γ j ∧ γ j < u + 1)).card : ℝ)
        ≤ A0 * Real.log (2 + u)) →
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n =>
          T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T ∧
          min (γ p.1) (γ p.2) ≤ Real.sqrt T),
      CG * Real.rpow (1 + γ p.1 + γ p.2) (-3 / 2 : ℝ))
      ≤ C * CG * A0 ^ 2 * (Real.log (2 * T)) ^ 2) := by
  refine ⟨128,by norm_num,?_⟩
  intro A C T n g ha hc ht hg hd
  have tp : 0 < T := by linarith
  let L := Real.log (2*T)
  have lp : 0 ≤ L := Real.log_nonneg (by linarith)
  let S := fun R : ℝ => univ.filter (fun i => g i ≤ R)
  let bin := fun k : ℕ => univ.filter (fun i => (k:ℝ) ≤ g i ∧ g i < (k:ℝ)+1)
  have cnt (R : ℝ) (hr : 1 ≤ R) (hR : R ≤ 4*T) :
      ((S R).card : ℝ) ≤ 4*R*A*L := by
    let I := range (⌊R⌋₊+1)
    have sub : S R ⊆ I.biUnion bin := by
      intro i hi
      have le := (mem_filter.mp hi).2
      refine mem_biUnion.mpr ⟨⌊g i⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono le)),?_⟩
      exact mem_filter.mpr ⟨mem_univ _,Nat.floor_le (hg _).le,Nat.lt_floor_add_one _⟩
    have m := (card_le_card sub).trans card_biUnion_le
    have co : ((S R).card : ℝ) ≤ ∑ k ∈ I, ((bin k).card:ℝ) := by exact_mod_cast m
    have ci : (I.card:ℝ) ≤ 2*R := by
      simp only [I,card_range,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (by linarith : 0 ≤ R)]
    have b (k : ℕ) (hk : k ∈ I) : ((bin k).card:ℝ) ≤ A*(2*L) := by
      have h : (k:ℝ) ≤ R := (Nat.le_floor_iff (by linarith : 0 ≤ R)).mp
        (Nat.le_of_lt_succ (mem_range.mp hk))
      refine (hd k (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ ha)
      unfold L
      rw [two_mul,← Real.log_mul (by positivity : 2*T ≠ 0) (by positivity : 2*T ≠ 0)] <;> try ring
      exact Real.log_le_log (by positivity) (by nlinarith)
    refine co.trans ((sum_le_sum b).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ci (by positivity : 0 ≤ A*(2*L))).trans_eq (by ring)
  have st : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith)
  have sl : Real.sqrt T ≤ 4*T := by nlinarith [Real.sq_sqrt tp.le]
  let P := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    T ≤ (g p.1+g p.2)/2 ∧ (g p.1+g p.2)/2 < 2*T ∧ min (g p.1) (g p.2) ≤ Real.sqrt T)
  have sub : P ⊆ (S (Real.sqrt T) ×ˢ S (4*T)) ∪ (S (4*T) ×ˢ S (Real.sqrt T)) := by
    intro p hp
    obtain ⟨h,l,r⟩ := (mem_filter.mp hp).2
    have v (j : Fin n) (a : g j ≤ 4*T) : j ∈ S (4*T) := mem_filter.mpr ⟨mem_univ _,a⟩
    rcases min_le_iff.mp r with r|r
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,v _ (by linarith [hg p.1])⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨v _ (by linarith [hg p.2]),mem_filter.mpr ⟨mem_univ _,r⟩⟩)
  have cn : (P.card:ℝ) ≤ 128 * A^2 * L^2 * (T*Real.sqrt T) := by
    have m := (card_le_card sub).trans (card_union_le _ _)
    rw [card_product,card_product] at m
    have a := cnt (Real.sqrt T) st sl
    have b := cnt (4*T) (by linarith) le_rfl
    have v := mul_le_mul a b (by positivity) (by positivity)
    have c := Nat.cast_le (α:=ℝ) |>.mpr m
    push_cast at c
    linarith only [c,v]
  have pp : 0 < Real.sqrt T := by positivity
  have pt (p : Fin n × Fin n) (hp : p ∈ P) :
      C * Real.rpow (1+g p.1+g p.2) (-3/2:ℝ) ≤ C * (T * Real.sqrt T)⁻¹ := by
    apply mul_le_mul_of_nonneg_left _ hc
    refine (Real.rpow_le_rpow_of_nonpos tp (show T ≤ 1+g p.1+g p.2 by
      linarith [(mem_filter.mp hp).2.1]) (by norm_num : (-3/2:ℝ) ≤ 0)).trans_eq ?_
    rw [show (-3/2:ℝ) = -(1+1/2) by norm_num,Real.rpow_neg tp.le,Real.rpow_add tp,
      Real.rpow_one,Real.sqrt_eq_rpow]
  refine (sum_le_sum pt).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right cn (show 0 ≤ C*(T*Real.sqrt T)⁻¹ by positivity)).trans_eq ?_
  unfold L
  field_simp
  <;> ring
