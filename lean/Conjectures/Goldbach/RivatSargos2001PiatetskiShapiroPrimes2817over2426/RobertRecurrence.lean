import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertLargeAlpha

/-! Normalizing the two reference integrals and absorbing the endpoint error
in the large-α recurrence. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

theorem rs_wide_nonneg (S : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ rsWideMoment S L :=
  intervalIntegral.integral_nonneg (neg_le_self hL) (fun y _ => rs_profile_nonneg _ _ y)

theorem rs_central_diagonal (S : Finset ℕ) {L : ℝ} (hL : 0 < L) :
    (S.card:ℝ)^3*L ≤ rsWideMoment S L := by
  let T := momentTriples S
  let D := T.image (fun p => (p,p))
  have hD : D ⊆ rsCells S := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hp⟩,rfl⟩
  have hdiag : (S.card:ℝ)^3*L^2 = ∑ v ∈ D, ‖quarticKernel L (rsGap v)‖^2 := by
    rw [sum_image (fun u _ v _ h => congrArg Prod.fst h)]
    simp [rsGap,quarticKernel_eq,T,momentTriples,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hL.le,nsmul_eq_mul]
    left
    ring
  have h := rs_smooth_le_sharp (rs_profile_continuous S (fun _ => 1)) (rs_profile_nonneg _ _) hL
  rw [rs_unweighted_smooth_eq] at h
  have hh := (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg _) :
      (∑ v ∈ D, ‖quarticKernel L (rsGap v)‖^2) ≤ ∑ v ∈ rsCells S, ‖quarticKernel L (rsGap v)‖^2)
  rw [← hdiag] at hh
  apply (mul_le_mul_iff_right₀ hL).mp
  change L*((S.card:ℝ)^3*L) ≤ L*rsWideMoment S L
  have hfin := hh.trans h
  dsimp only [rsWideMoment]
  linarith only [hfin]

theorem rs_I_lower {M : ℝ} (hM : 2 ≤ M) : 1 ≤ 8*rsI M := by
  have hM0 : 0 < M := by linarith
  have hc : ((rsBand M).card:ℝ) = (⌊2*M⌋₊:ℝ)-(⌊M⌋₊:ℝ) := by
    simp only [rsBand,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : M ≤ 2*M))]
  have hcard : M/2 ≤ ((rsBand M).card:ℝ) := by
    rw [hc]
    linarith only [Nat.lt_floor_add_one (2*M),Nat.floor_le hM0.le,hM]
  have hpow := pow_le_pow_left₀ (show 0 ≤ M/2 by positivity) hcard 3
  have h := rs_central_diagonal (rsBand M) (show 0 < 1/M^3 by positivity)
  change 1 ≤ 8*rsWideMoment (rsBand M) (1/M^3)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8))
  field_simp
  linarith only [hpow]

theorem rs_eight_windows (S : Finset ℕ) {L : ℝ} (hL : 0 < L) :
    rsWideMoment S (8*L) ≤ 64*rsWideMoment S L := by
  let b := fun j : ℕ => -(8*L)+(j:ℝ)*(2*L)
  let F := rsProfile S (fun _ => 1)
  have hspan := intervalIntegral.sum_integral_adjacent_intervals (n := 8) (a := b)
    (fun j _ => (rs_profile_continuous S (fun _ => 1)).intervalIntegrable (μ := volume) (b j) (b (j+1)))
  have h0 : b 0 = -(8*L) := by dsimp [b]; ring
  have h8 : b 8 = 8*L := by dsimp [b]; ring
  rw [h0,h8] at hspan
  change (∫ y : ℝ in -(8*L)..8*L, F y) ≤ _
  rw [← hspan]
  calc
    _ ≤ ∑ _j ∈ range 8, (8*rsWideMoment S L) := by
      apply sum_le_sum
      intro j _
      have hb : b (j+1) = b j + 2*L := by dsimp [b]; push_cast; ring
      rw [hb]
      exact rs_translated_fixed_sixth S (fun _ => 1) (fun _ _ => by simp) hL (b j)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem rs_double_window {M : ℝ} (hM : 0 < M) :
    rsWideMoment (rsBand (2*M)) (1/M^3) ≤ 64*rsI (2*M) := by
  have h := rs_eight_windows (rsBand (2*M)) (show 0 < 1/(2*M)^3 by positivity)
  rw [show 8*(1/(2*M)^3)=1/M^3 by field_simp; norm_num] at h
  exact h

end
end RivatSargos2001
