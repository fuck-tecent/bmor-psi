import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseEuler
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutDefs

/-! The density paid by a stopped Rosser branch. The boundary prime is
included in the harmonic sum, since the residual sieve starts strictly
below it. The harmonic estimate is uniform in both moving endpoints. -/

open Finset Filter Dyadic2k.RI WangSieve
noncomputable section
namespace Wang2.Cut

private lemma factor_exp {p : ℕ} (hp : (2000000:ℝ) ≤ p) :
    1 ≤ (1 - 1 / ((p:ℝ)-1)) * Real.exp (1.000001 * phiWeight p) := by
  have hp' : 0 < (p:ℝ) - 1 := by linarith
  have hw : phiWeight p ≤ 1/1500000 := by
    unfold phiWeight
    rw [div_le_div_iff₀ hp' (by norm_num)]
    linarith
  have hn : 0 ≤ phiWeight p := by unfold phiWeight; positivity
  change 1 ≤ (1 - phiWeight p) * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (1.000001 * phiWeight p)) (by linarith))
  nlinarith only [hn, mul_le_mul_of_nonneg_left hw hn]

private lemma exp_error : Real.exp 0.0002 ≤ 1.0003 := by
  rw [← neg_neg (0.0002:ℝ), Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (-0.0002)]

private lemma density_segment {Q : Finset ℕ} {t z : ℝ}
    (hp : ∀ p ∈ Q, (2000000:ℝ) ≤ p)
    (ht : 0.01 ≤ t) (htz : t ≤ z) (hz : z ≤ 1)
    (hQ : (∑ p ∈ Q, phiWeight p) ≤ Real.log (z/t) + 0.00001) :
    densityLimit z ≤ rosserDensityProduct Q * (1.125 / t) := by
  have ht' : 0 < t := by linarith
  have hz' : 0 < z := ht'.trans_le htz
  have hpos := rosserDensityProduct_nonneg Q (fun p he => by
    have hu : 2 < (p:ℝ) := by linarith only [hp p he]
    exact_mod_cast hu)
  have hl : Real.log (z/t) ≤ 99 := by
    have hm : z/t ≤ 100 := (div_le_iff₀ ht').mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (show 0 < z/t by positivity)]
  have hh : 1 ≤ rosserDensityProduct Q * Real.exp (1.000001 * ∑ p ∈ Q, phiWeight p) := by
    rw [mul_sum, Real.exp_sum, rosserDensityProduct, ← prod_mul_distrib]
    exact one_le_prod₀ (fun p he => factor_exp (hp p he))
  have hr : 1 ≤ rosserDensityProduct Q * (z/t * 1.0003) := by
    have hu : 1.000001 * (∑ p ∈ Q, phiWeight p) ≤ Real.log (z/t) + 0.0002 := by
      linarith
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hpos
    apply (Real.exp_le_exp.mpr hu).trans
    rw [Real.exp_add, Real.exp_log (by positivity : 0 < z/t)]
    exact mul_le_mul_of_nonneg_left exp_error (by positivity)
  unfold densityLimit
  calc
    _ ≤ 1.124 / z := div_le_div_of_nonneg_right Reverse.euler_bound.le hz'.le
    _ ≤ (rosserDensityProduct Q * (z/t * 1.0003)) * (1.124/z) :=
        le_mul_of_one_le_left (by positivity) hr
    _ = rosserDensityProduct Q * ((1.0003 * 1.124) / t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num) ht'.le) hpos

lemma price_log_le {N p : ℕ} {η z : ℝ} (hN : 1 < (N:ℝ)) (hp : p ∈ band η z N) :
    Real.log p / Real.log N ≤ z := by
  have ht := Real.log_le_log (by exact_mod_cast (band_gt hp).1.pos)
    (band_mem.mp hp).2.2.2.2
  rw [Real.log_rpow (by linarith : 0 < (N:ℝ))] at ht
  exact (div_le_iff₀ (Real.log_pos hN)).mpr ht

lemma price_pow_log {N p : ℕ} (hN : 1 < (N:ℝ)) (hp : 0 < p) :
    (N:ℝ) ^ (Real.log p / Real.log N) = p := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < (N:ℝ)),
    mul_div_cancel₀ _ (Real.log_pos hN).ne', Real.exp_log (by positivity)]

theorem remain_density :
    ∀ᶠ N : ℕ in atTop, ∀ {η z : ℝ} {F : Finset ℕ}, z ≤ 1 →
      F ⊆ band η z N → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log N
      0.01 ≤ t →
        rosserDensityProduct (remain (band η z N) F) * densityLimit z ≤
          rosserDensityProduct (band η z N) * (1.125 / t) := by
  filter_upwards [eventually_gt_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2000000,
    Tail.harmonic (by norm_num : (0:ℝ) < 0.00001) (by norm_num : (0:ℝ) < 0.01)]
    with N hN hlarge hhar η z F hz hf hF t ht
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  let P := band η z N
  let m := F.min' hF
  let Q := P \ remain P F
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have htz : t ≤ z := price_log_le hN' hm
  have hmL : (2000000:ℝ) ≤ m := calc
    _ ≤ (N:ℝ)^(0.01:ℝ) := hlarge
    _ ≤ (N:ℝ)^t := Real.rpow_le_rpow_of_exponent_le hN'.le ht
    _ = _ := price_pow_log hN' hm'
  have hQ (p : ℕ) (hp : p ∈ Q) : p ∈ P ∧ m ≤ p := by
    obtain ⟨he,hx⟩ := mem_sdiff.mp hp
    rw [remain_eq P hF] at hx
    exact ⟨he, le_of_not_gt (fun hu => hx (mem_filter.mpr ⟨he,hu⟩))⟩
  have hh := hhar Q (fun p hp => band_gt (hQ p hp).1) t z ht htz (fun p hp =>
    ⟨div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hm')
      (by exact_mod_cast (hQ p hp).2)) (Real.log_pos hN').le,
      price_log_le hN' (hQ p hp).1⟩)
  have hseg := density_segment (fun p hp => hmL.trans
      (by exact_mod_cast (hQ p hp).2)) ht htz hz hh
  have hsub : remain P F ⊆ P := filter_subset _ _
  have he : rosserDensityProduct Q * rosserDensityProduct (remain P F) =
      rosserDensityProduct P := prod_sdiff hsub
  have hpos := rosserDensityProduct_nonneg (remain P F) (fun p hp => (band_gt (hsub hp)).2)
  refine (mul_le_mul_of_nonneg_left hseg hpos).trans_eq ?_
  rw [← mul_assoc, mul_comm (rosserDensityProduct (remain P F)), he]

end Wang2.Cut
end
