import Mathlib

open MeasureTheory Set

private theorem signedCrossing_integral_abs {g : ℝ → ℝ} (hg : Integrable g) :
    (∫ x, |g x|) = (∫ x, g x) + 2 * (∫ x, max 0 (-g x)) := by
  have hneg : Integrable (fun x => max 0 (-g x)) := by
    simpa only [max_comm] using hg.neg_part
  calc
    (∫ x, |g x|) = ∫ x, g x + 2 * max 0 (-g x) := by
      refine integral_congr_ae (ae_of_all _ ?_)
      intro x
      dsimp only
      rcases le_total 0 (g x) with hx | hx
      · rw [abs_of_nonneg hx, max_eq_left (neg_nonpos.mpr hx), mul_zero, add_zero]
      · rw [abs_of_nonpos hx, max_eq_right (neg_nonneg.mpr hx)]
        ring
    _ = _ := by
      rw [integral_add hg (hneg.const_mul 2),
        integral_const_mul 2 (fun x => max 0 (-g x))]

private theorem signedCrossing_truncated_layer (a w T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T) :
    (∫ s in Ioc 0 T, (Iic a).indicator (fun _ => w) s) = min T a * w := by
  have hset : Iic a ∩ Ioc 0 T = Ioc 0 (min T a) := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    hset, setIntegral_const, Real.volume_real_Ioc_of_le (le_min hT ha), sub_zero, smul_eq_mul]

theorem Conjectures.Tfc.SignedCrossingDeficitBound : (by
  classical
  exact
    ∀ (α K c : ℝ), 0 < α → 0 < K → ∀ h m : ℝ → ℝ,
      MeasureTheory.Integrable h → Measurable m →
      MeasureTheory.Integrable (fun x => m x * h x) →
      (∀ s : ℝ, 0 < s →
        (∫ x in {x | |m x-c| < s}, |h x|) ≤ K * s^α) →
      let g := fun x => (m x-c)*h x
      α/(α+1)*K^(-(1/α))*(∫ x, |h x|)^(1+1/α) ≤
        (∫ x, g x) + 2*(∫ x, max 0 (-g x))) := by
  intro α K c hα hK h m hh hm hmh hsmall
  let g : ℝ → ℝ := fun x => (m x - c) * h x
  let a : ℝ → ℝ := fun x => |m x - c|
  let w : ℝ → ℝ := fun x => |h x|
  let M : ℝ := ∫ x, w x
  change α / (α + 1) * K ^ (-(1 / α)) * M ^ (1 + 1 / α) ≤
    (∫ x, g x) + 2 * (∫ x, max 0 (-g x))
  have hg : Integrable g := by
    convert hmh.sub (hh.const_mul c) using 1
    funext x
    dsimp only [g, Pi.sub_apply]
    ring
  rw [← signedCrossing_integral_abs hg]
  have hw : Integrable w := hh.abs
  have hMnonneg : 0 ≤ M := integral_nonneg (fun x => abs_nonneg (h x))
  by_cases hM : M = 0
  · have hexp : (1 + 1 / α : ℝ) ≠ 0 := ne_of_gt (by positivity)
    rw [hM, Real.zero_rpow hexp, mul_zero]
    exact integral_nonneg (fun x => abs_nonneg (g x))
  have hMpos : 0 < M := lt_of_le_of_ne hMnonneg (Ne.symm hM)
  have hratio : 0 < M / K := div_pos hMpos hK
  let T : ℝ := (M / K) ^ (1 / α)
  have hT : 0 < T := Real.rpow_pos_of_pos hratio (1 / α)
  have hTpow : T ^ α = M / K := by
    change ((M / K) ^ (1 / α)) ^ α = M / K
    rw [← Real.rpow_mul hratio.le, div_mul_cancel₀ 1 hα.ne', Real.rpow_one]
  have hbalance : K * T ^ α = M := by
    rw [hTpow, mul_comm K (M / K), div_mul_cancel₀ M hK.ne']
  have ha : Measurable a := continuous_abs.measurable.comp (hm.sub measurable_const)

  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let F : ℝ → ℝ → ℝ := fun x s => (Iic (a x)).indicator (fun _ => w x) s
  have hF : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod ν) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ a p.1} :=
      measurableSet_le measurable_snd (ha.comp measurable_fst)
    exact (hw.comp_fst ν).indicator hset
  have hupper : (∫ x, ∫ s in Ioc 0 T, F x s) ≤ ∫ x, |g x| := by
    refine integral_mono hF.integral_prod_left hg.abs ?_
    intro x
    change (∫ s in Ioc 0 T, (Iic (a x)).indicator (fun _ => w x) s) ≤ |g x|
    rw [signedCrossing_truncated_layer (a x) (w x) T (abs_nonneg _) hT.le]
    change min T |m x - c| * |h x| ≤ |(m x - c) * h x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
  have hslice (s : ℝ) : (∫ x, F x s) = M - ∫ x in {x | a x < s}, w x := by
    let B : Set ℝ := {x | a x < s}
    have hB : MeasurableSet B := measurableSet_lt ha measurable_const
    have hFslice : (fun x => F x s) = Bᶜ.indicator w := by
      funext x
      change (Iic (a x)).indicator (fun _ => w x) s = Bᶜ.indicator w x
      by_cases hx : a x < s
      · rw [indicator_of_notMem (show s ∉ Iic (a x) from not_le.mpr hx),
          indicator_of_notMem (show x ∉ Bᶜ from fun hxB => hxB hx)]
      · rw [indicator_of_mem (show s ∈ Iic (a x) from not_lt.mp hx),
          indicator_of_mem (show x ∈ Bᶜ from hx)]
    rw [hFslice, integral_indicator hB.compl, setIntegral_compl hB hw]

  have hconst : IntervalIntegrable (fun _ : ℝ => M) volume 0 T := intervalIntegrable_const
  have hpower : IntervalIntegrable (fun s : ℝ => s ^ α) volume 0 T :=
    (Real.continuous_rpow_const hα.le).intervalIntegrable 0 T
  have hprofile : IntegrableOn (fun s : ℝ => M - K * s ^ α) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (hconst.sub (hpower.const_mul K))
  have hlower : (∫ s in Ioc 0 T, M - K * s ^ α) ≤ ∫ s in Ioc 0 T, ∫ x, F x s := by
    refine setIntegral_mono_on hprofile hF.integral_prod_right measurableSet_Ioc ?_
    intro s hs
    rw [hslice s]
    exact sub_le_sub_left (hsmall s hs.1) M

  have hα1 : α + 1 ≠ 0 := ne_of_gt (by positivity)
  have heval : (∫ s in Ioc 0 T, M - K * s ^ α) =
      T * M - K * (T ^ (α + 1) / (α + 1)) := by
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_sub hconst (hpower.const_mul K),
      intervalIntegral.integral_const M,
      intervalIntegral.integral_const_mul K (fun s : ℝ => s ^ α),
      integral_rpow (Or.inl (by linarith : -1 < α))]
    simp only [Real.zero_rpow hα1, sub_zero, smul_eq_mul]
  have hscaled : K * (T ^ (α + 1) / (α + 1)) = (M * T) / (α + 1) := by
    rw [Real.rpow_add hT α 1, Real.rpow_one, ← mul_div_assoc, ← mul_assoc, hbalance]
  have hfactor : α / (α + 1) * K ^ (-(1 / α)) * M ^ (1 + 1 / α) =
      α / (α + 1) * (M * T) := by
    dsimp only [T]
    rw [Real.rpow_neg hK.le, Real.rpow_add hMpos 1 (1 / α), Real.rpow_one,
      Real.div_rpow hMpos.le hK.le, div_eq_mul_inv (M ^ (1 / α)) (K ^ (1 / α))]
    ring
  calc
    α / (α + 1) * K ^ (-(1 / α)) * M ^ (1 + 1 / α) =
        α / (α + 1) * (M * T) := hfactor
    _ = T * M - K * (T ^ (α + 1) / (α + 1)) := by
      rw [hscaled]
      field_simp [hα1]
      ring
    _ = (∫ s in Ioc 0 T, M - K * s ^ α) := heval.symm
    _ ≤ (∫ s in Ioc 0 T, ∫ x, F x s) := hlower
    _ = (∫ x, ∫ s in Ioc 0 T, F x s) := (integral_integral_swap (f := F) hF).symm
    _ ≤ (∫ x, |g x|) := hupper
