import Conjectures.Goldbach.Ogp12ErdosDistinct.SmallModuli
import Conjectures.Goldbach.Ogp12ErdosDistinct.Moments

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset GaussianChen Filter
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open scoped Classical
noncomputable section

lemma primary_card_bound {Y : ℕ} (hy : 1 ≤ Y) : ((gPrimaryBall Y).card : ℝ) ≤ 15 * Y := by
  have hroot : Real.sqrt Y ≤ (Y : ℝ) := by
    have hcast : 1 ≤ (Y : ℝ) := Nat.one_le_cast.mpr hy
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α := ℝ) Y)
  have hcast : 1 ≤ (Y : ℝ) := Nat.one_le_cast.mpr hy
  linarith [(abs_le.mp (gPrimaryBall_card_approx Y)).2]

lemma disk_card_bound (Y : ℕ) : ((gBallPos Y).card : ℝ) ≤ 60 * Y := by
  rcases Y.eq_zero_or_pos with rfl | hy
  · have he : gBallPos 0 = ∅ := by
      ext z
      simp [mem_gBallPos, gnorm_eq_zero_iff]
    simp [he]
  rw [card_gBallPos, Nat.cast_mul, Nat.cast_ofNat]
  linarith [primary_card_bound hy]

lemma divisor_card_bound {u : ℕ} (hu : 0 < u) : ((gDivisors (u : GaussianInt)).card : ℝ) ≤
    15 * (u : ℝ) ^ 2 := by
  have hs : gDivisors (u : GaussianInt) ⊆ gPrimaryBall (u ^ 2) := by
    intro z hz
    obtain ⟨hne, hp, hd⟩ := mem_gDivisors.mp hz
    exact mem_gPrimaryBall.mpr ⟨hp, by simpa only [gnorm_natCast] using gnorm_le_of_dvd hne hd⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simpa using primary_card_bound (show 1 ≤ u ^ 2 by nlinarith)

def PeriodicWeight (u : ℕ) (f : GaussianInt → ℂ) : Prop :=
  (∀ z, ‖f z‖ ≤ 1) ∧ ∀ x y, gModMk (u : GaussianInt) x = gModMk u y → f x = f y

lemma cofactor_estimate {u : ℕ} (hu : 0 < u) (Y : ℕ) (m : ℤ) (δ : GaussianInt)
    {f : GaussianInt → ℂ} (hf : PeriodicWeight u f) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ a : GaussianInt, IsCoprime a (u : GaussianInt) →
      ‖∑ z ∈ (gBallPos (Y / gnorm δ)).filter (fun z => gModMk u z = gModMk u a), muAngle m z‖ ≤ B) :
    ‖∑ r ∈ cofactorBall Y u δ, muAngle m r * f (δ * r)‖ ≤ (u : ℝ) ^ 2 * B := by
  have hu' : (u : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  let _ := fintypeGMod hu'
  let U := (univ : Finset (GMod (u : GaussianInt))).filter IsUnit
  have hm : ∀ r ∈ cofactorBall Y u δ, gModMk u r ∈ U :=
    fun r hr => mem_filter.mpr ⟨mem_univ _, isUnit_gModMk_iff.mpr (mem_filter.mp hr).2⟩
  rw [← sum_fiberwise_of_maps_to hm (fun r => muAngle m r * f (δ * r))]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro i hi
    obtain ⟨a, rfl⟩ := gModMk_surjective (u : GaussianInt) i
    have ha := (mem_filter.mp hi).2
    have he : ((cofactorBall Y u δ).filter fun r => gModMk u r = gModMk u a) =
        (gBallPos (Y / gnorm δ)).filter fun r => gModMk u r = gModMk u a := by
      ext r
      simp only [cofactorBall, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isUnit_gModMk_iff.mp (h.2.symm ▸ ha)⟩, h.2⟩⟩
    rw [he]
    refine le_trans (b := ‖(∑ r ∈ (gBallPos (Y / gnorm δ)).filter
        (fun r => gModMk u r = gModMk u a), muAngle m r) * f (δ * a)‖) ?_ ?_
    · rw [sum_mul]
      refine le_of_eq (congrArg norm (sum_congr rfl fun r hr => ?_))
      rw [hf.2 (δ * r) (δ * a) (by rw [map_mul, map_mul, (mem_filter.mp hr).2])]
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hf.1 _)).trans (h a (isUnit_gModMk_iff.mp ha))
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    have hc := card_le_univ U
    rw [card_gMod hu', gnorm_natCast] at hc
    exact_mod_cast hc

lemma periodic_estimate {u : ℕ} (hu : 0 < u) (Y : ℕ) (m : ℤ) {f : GaussianInt → ℂ}
    (hf : PeriodicWeight u f) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ N ≤ Y, ∀ a : GaussianInt, IsCoprime a (u : GaussianInt) →
      ‖∑ z ∈ (gBallPos N).filter (fun z => gModMk u z = gModMk u a), muAngle m z‖ ≤ B) :
    ‖∑ z ∈ gBallPos Y, muAngle m z * f z‖ ≤ 15 * (u : ℝ) ^ 4 * B := by
  rw [muAngle_decompose hu.ne']
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((u : ℝ) ^ 2 * B) ?_).trans ?_
  · intro δ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_muAngle_le m δ)).trans
      (cofactor_estimate hu Y m δ hf hb (h _ (Nat.div_le_self _ _)))
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (divisor_card_bound hu) (by positivity : 0 ≤ (u : ℝ) ^ 2 * B)).trans_eq
      (by ring)

lemma logs_square {X : ℝ} (hx : 1 ≤ X) (hl : 4 ≤ Real.log X) {N : ℕ} (hn : X ≤ (N : ℝ) ^ 2) :
    2 ≤ N ∧ 1 ≤ Real.log N ∧ Real.log X ≤ Real.log N ^ 2 := by
  have hn' : 0 < (N : ℝ) := by
    have : 0 ≤ (N : ℝ) := by positivity
    nlinarith
  have he := Real.log_le_log (by linarith : 0 < X) hn
  rw [Real.log_pow, Nat.cast_ofNat] at he
  refine ⟨?_, by linarith, by nlinarith⟩
  by_contra! hh
  have hm : (N : ℝ) ≤ 1 := Nat.cast_le_one.mpr (by omega)
  linarith [Real.log_nonpos hn'.le hm]

theorem unit_disk_saving (E J : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ N : ℕ, (N : ℝ) ≤ X → ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
    ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ E → ∀ a : GaussianInt, IsCoprime a (u : GaussianInt) →
    ‖∑ z ∈ (gBallPos N).filter (fun z => gModMk u z = gModMk u a), muAngle m z‖ ≤ X / Real.log X ^ J := by
  let A := 2 * (E * 2) + 1
  let D := 2 * J + 1
  obtain ⟨C, hc, hsw⟩ := gaussian_grossenM_siegel_walfisz_natMu_gnorm_ap A D
    (by unfold A; positivity) (by unfold D; positivity)
  filter_upwards [eventually_gt_atTop 1, log_large 4, log_large (2 * C),
    power_saving (by norm_num : (1 : ℝ) / 2 < 1) 60 0 J] with X hx hl hlc hs
  intro N hN u hu hu' m hm a ha
  rcases le_total ((N : ℝ) ^ 2) X with hn | hn
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun z _ => norm_muAngle_le m z)).trans ?_)
    rw [nsmul_eq_mul, mul_one]
    have hr : (N : ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by positivity) (by linarith)).mpr hn
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ((disk_card_bound N).trans ?_)
    rw [pow_zero, mul_one, ← Real.sqrt_eq_rpow] at hs
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 60)).trans hs
  obtain ⟨hn2, hnl, hlogs⟩ := logs_square hx.le hl hn
  have hn0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_pos hx
  have hnl0 : 0 < Real.log N := by linarith
  have hsize : Real.log X ^ E ≤ Real.log N ^ (2 * E) := by rw [pow_mul]; gcongr
  have ha1 : (gnorm (u : GaussianInt) : ℝ) ≤ Real.log N ^ (A : ℝ) := by
    rw [gnorm_natCast, Nat.cast_pow, Real.rpow_natCast]
    refine (pow_le_pow_left₀ (by positivity) (hu'.trans hsize) 2).trans ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ hnl (by unfold A; omega)
  have ha2 : |(m : ℝ)| ≤ Real.log N ^ (A : ℝ) := by
    rw [Real.rpow_natCast]
    exact (hm.trans hsize).trans (pow_le_pow_right₀ hnl (by unfold A; omega))
  refine (hsw N hn2 u (Nat.cast_ne_zero.mpr hu.ne') ha1 a ha m ha2).trans ?_
  rw [Real.rpow_natCast, show D = 2 * J + 1 from rfl, pow_succ, pow_mul]
  have hc' : C ≤ Real.log N := by
    have hlog2 := Real.log_le_log (by linarith : 0 < X) hn
    rw [Real.log_pow, Nat.cast_ofNat] at hlog2
    linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul hc' hN (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [mul_comm (Real.log N), ← div_div, mul_div_right_comm]
  field_simp
  gcongr

theorem periodic_disk_saving (E J : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, (Y : ℝ) ≤ X → ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
    ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ E → ∀ f, PeriodicWeight u f →
    ‖∑ z ∈ gBallPos Y, muAngle m z * f z‖ ≤ X / Real.log X ^ J := by
  filter_upwards [eventually_gt_atTop 1, log_large 15, unit_disk_saving E (E * 4 + (J + 1))]
    with X hx hl hh
  intro Y hy u hu hu' m hm f hf
  have hlog := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  refine (periodic_estimate hu Y m hf (by positivity : 0 ≤ X / Real.log X ^ (E * 4 + (J + 1)))
    (fun N hn => hh N ((Nat.cast_le.mpr hn).trans hy) u hu hu' m hm)).trans ?_
  calc
    _ ≤ Real.log X * (Real.log X ^ E) ^ 4 * (X / Real.log X ^ (E * 4 + (J + 1))) := by gcongr
    _ = _ := by rw [pow_add, pow_mul, pow_succ _ J]; field_simp

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
