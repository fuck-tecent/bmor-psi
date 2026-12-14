import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardExceptional

open Finset
open scoped Classical ComplexConjugate

variable {R : Type*} [CommRing R] [Fintype R]

theorem character_norm_unit (χ : MulChar R ℂ) (u : Rˣ) : ‖χ u‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α := Rˣ)).ne').mp ?_
  rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one,
    norm_one]

theorem character_norm_le_one (χ : MulChar R ℂ) (x : R) : ‖χ x‖ ≤ 1 := by
  by_cases h : IsUnit x
  · exact (character_norm_unit χ h.unit).le
  · rw [χ.map_nonunit h,norm_zero]
    exact zero_le_one

private theorem character_mul_conj (χ : MulChar R ℂ) (x : R) :
    χ x * conj (χ x) = (1 : MulChar R ℂ) x := by
  rw [starRingEnd_apply,MulChar.star_apply',← MulChar.mul_apply,mul_inv_cancel]

private theorem gauss_expand (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (b : R) :
    gaussSum χ (ψ.mulShift b) * conj (gaussSum χ (ψ.mulShift b)) =
      ∑ x : R, ∑ y : R, (χ x * conj (χ y)) * ψ (b * (x-y)) := by
  rw [gaussSum,map_sum,Finset.sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [map_mul, AddChar.mulShift_apply, AddChar.mulShift_apply, mul_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  ring

theorem gauss_parseval (χ : MulChar R ℂ) {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) :
    (∑ b : R, ‖gaussSum χ (ψ.mulShift b)‖^2) = (Fintype.card R : ℝ) * Nat.card Rˣ := by
  classical
  have hdiag (x y : R) :
      (∑ b : R, (χ x * conj (χ y)) * ψ (b * (x-y))) =
        if x = y then (1 : MulChar R ℂ) x * (Fintype.card R : ℂ) else 0 := by
    rw [← mul_sum, AddChar.sum_mulShift _ hψ, sub_eq_zero]
    split
    · subst y
      rw [character_mul_conj]
    · simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,gauss_expand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : R, (1 : MulChar R ℂ) x * (Fintype.card R : ℂ) := by
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp_rw [hdiag]
      simp
    _ = _ := by
      rw [← Finset.sum_mul,MulChar.sum_one_eq_card_units,Nat.card_eq_fintype_card,mul_comm]

theorem gauss_shift_norm (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (b u : R) (hu : IsUnit u) :
    ‖gaussSum χ (ψ.mulShift (b*u))‖ = ‖gaussSum χ (ψ.mulShift b)‖ := by
  obtain ⟨v,rfl⟩ := hu
  rw [← AddChar.mulShift_mulShift, gaussSum_mulShift_eq,norm_mul,character_norm_unit,one_mul]

theorem gauss_orbit_bound {ι : Type*} (χ : MulChar R ℂ) {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) (b : R) (S : Finset ι) (v : ι → R) (hu : ∀ i ∈ S, IsUnit (v i))
    (hinj : Set.InjOn (fun i => b * v i) S) :
    (S.card : ℝ) * ‖gaussSum χ (ψ.mulShift b)‖^2 ≤ (Fintype.card R : ℝ) * Nat.card Rˣ := by
  classical
  let G := fun β : R => ‖gaussSum χ (ψ.mulShift β)‖^2
  calc
    _ = ∑ _i ∈ S, G b := by simp [G]
    _ = ∑ β ∈ S.image (fun i => b * v i), G β := by
      rw [sum_image hinj]
      exact sum_congr rfl fun i hi => by rw [show G (b * v i) = G b by
        unfold G
        rw [gauss_shift_norm χ ψ b _ (hu i hi)]]
    _ ≤ ∑ β : R, G β :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := gauss_parseval χ hψ

theorem completed_sum_bound {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {χ : MulChar R ℂ} (hχ : χ ≠ 1) {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (v : A → R) (w : B → R) (S : Finset A) (hu : ∀ i ∈ S, IsUnit (v i))
    (hinj : ∀ b : B, w b ≠ 0 → Set.InjOn (fun i => w b * v i) S)
    (hcompletion : (∑ b : B, gaussSum χ (ψ.mulShift (w b))) =
      (Fintype.card B : ℂ) * ∑ i : A, χ (v i)) :
    (S.card : ℝ) * ‖∑ i : A, χ (v i)‖^2 ≤ (Fintype.card R : ℝ) * Nat.card Rˣ := by
  classical
  let G := fun b : B => gaussSum χ (ψ.mulShift (w b))
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => ‖G b‖) univ_nonempty
  have hnorm : ‖∑ i : A, χ (v i)‖ ≤ ‖G b‖ := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card B) : (0:ℝ) < _)
    calc
      _ = ‖∑ c, G c‖ := by
        unfold G
        rw [hcompletion,norm_mul,Complex.norm_natCast]
      _ ≤ ∑ c, ‖G c‖ := norm_sum_le _ _
      _ ≤ ∑ _c : B, ‖G b‖ := sum_le_sum hb
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (Nat.cast_nonneg S.card)).trans ?_
  by_cases hz : w b = 0
  · simp only [G,hz,AddChar.mulShift_zero,gaussSum_one_right hχ,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    positivity
  exact gauss_orbit_bound χ hψ (w b) S v hu (hinj b hz)

section Match

variable {A B : Type*}

theorem signed_match (S : Finset A) (T : Finset B) (u : A → ℂ) (s w : B → ℂ) (c : ℂ)
    (hu : ∀ a ∈ S, u a = 1 ∨ u a = -1) (hs : ∀ i ∈ T, w i ≠ 0 → s i = 1 ∨ s i = -1)
    (hc : c = 1 ∨ c = -1) :
    2 * (∑ a ∈ S, ∑ i ∈ T.filter (fun i => s i = c * u a), w i) =
      (S.card : ℂ) * (∑ i ∈ T, w i) + c * (∑ a ∈ S, u a) * ∑ i ∈ T, s i * w i := by
  classical
  have hterm (a : A) (ha : a ∈ S) (i : B) (hi : i ∈ T) :
      2 * (if s i = c * u a then w i else 0) = w i + c * u a * (s i * w i) := by
    by_cases hw : w i = 0
    · simp [hw]
    rcases hu a ha with h1|h1 <;> rcases hs i hi hw with h2|h2 <;> rcases hc with h3|h3 <;>
      norm_num [h1,h2,h3] <;> ring
  calc
    _ = ∑ a ∈ S, ∑ i ∈ T, (w i + c * u a * (s i * w i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_filter,mul_sum]
      exact sum_congr rfl fun i hi => hterm a ha i hi
    _ = _ := by
      simp_rw [sum_add_distrib,← mul_sum]
      rw [sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]

theorem signed_match_error (S : Finset A) (T : Finset B) (u : A → ℂ) (s w : B → ℂ) (c : ℂ)
    (hu : ∀ a ∈ S, u a = 1 ∨ u a = -1) (hs : ∀ i ∈ T, w i ≠ 0 → s i = 1 ∨ s i = -1)
    (hc : c = 1 ∨ c = -1) :
    ‖2 * (∑ a ∈ S, ∑ i ∈ T.filter (fun i => s i = c * u a), w i) -
      (S.card : ℂ) * (∑ i ∈ T, w i)‖ ≤ ‖∑ a ∈ S, u a‖ * ∑ i ∈ T, ‖w i‖ := by
  have hcn : ‖c‖ = 1 := by rcases hc with h|h <;> simp [h]
  rw [signed_match S T u s w c hu hs hc,add_sub_cancel_left,norm_mul,norm_mul,hcn,one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  by_cases hw : w i = 0
  · simp [hw]
  rcases hs i hi hw with h|h <;> simp [h]

end Match

end MaynardExceptional
