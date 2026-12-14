import Conjectures.Tfc.Tf022Part01.ScaledIntegral
import Conjectures.Tfc.Tf022Part01.ClippedHolder
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
theorem row_majorant {N : ℕ} (hn : 1≤N) {α d C : ℝ} (ha : 0<α) (han : α<N) (hd : α<d)
    (hdN : d<N) (hC : 0≤C) (x : Space N) : ∃ G : Profile N, Integrable G (lebesgue N) ∧
    ∀ y : Space N, y≠0 → ∀ z : ℝ, 0≤z → z≤1 → z≤C*‖y‖^(-d) → ‖rieszKernel N α (x-y)*z‖≤G y := by
  let k := (N:ℝ)-α
  let c := rieszConstant N α
  have hc : 0≤c := (rieszConstant_pos ha han).le
  have hk : 0<k := sub_pos.mpr han
  have hkN : k<N := sub_lt_self _ ha
  have hsum : (N:ℝ)<k+d := by dsimp [k]; linarith
  have he : α-(N:ℝ) = -k := by dsimp [k]; ring
  by_cases hx : x=0
  · subst x
    refine ⟨fun y => c*innerWeight k 1 y+(c*C)*outerWeight (k+d) y,
      ((inner_weight_integrable hn hkN 1).const_mul c).add ((outer_weight_integrable hn hsum).const_mul (c*C)),?_⟩
    intro y hy z hz hz1 hzC
    rw [Real.norm_of_nonneg (mul_nonneg (rieszKernel_nonneg ha han _) hz),rieszKernel_eq_norm_rpow han,zero_sub]; simp only [norm_neg,he]
    by_cases h : ‖y‖<1
    · have hi : innerWeight k 1 y=‖y‖^(-k) := indicator_of_mem (by simpa using h : y∈Metric.ball 0 1) _
      rw [hi]
      exact (mul_le_of_le_one_right (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg y) _)) hz1).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc hC) (outer_nonneg _ _)))
    · have ho : outerWeight (k+d) y=‖y‖^(-(k+d)) := indicator_of_mem (le_of_not_gt h : ‖y‖∈Ici 1) _
      rw [ho,neg_add,Real.rpow_add (norm_pos_iff.mpr hy)]
      have hb := mul_le_mul_of_nonneg_left hzC (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg y) (-k)))
      change c*_*_≤_
      linarith only [hb, mul_nonneg hc (inner_nonneg k 1 y),show c*‖y‖^(-k)*(C*‖y‖^(-d))=(c*C)*(‖y‖^(-k)*‖y‖^(-d)) by ring]
  · refine ⟨fun y => (c*C)*powerRow k d x y,((scaled_row_integral hn hk (ha.trans hd) hkN hdN hsum hx).1.const_mul _),?_⟩
    intro y _ z hz _ hzC
    rw [Real.norm_of_nonneg (mul_nonneg (rieszKernel_nonneg ha han _) hz),rieszKernel_eq_norm_rpow han,he]
    exact (mul_le_mul_of_nonneg_left hzC (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by unfold powerRow; dsimp only [c]; ring)
theorem density_row_limit {N : ℕ} (hn : 1≤N) {α d C : ℝ} (ha : 0<α) (han : α<N) (hd : α<d)
    (hdN : d<N) (hC : 0≤C) {f : ℕ → Profile N} {g : Profile N}
    (hm : ∀ n, AEStronglyMeasurable (f n) (lebesgue N))
    (hb : ∀ n y, 0≤f n y ∧ f n y≤1) (ht : ∀ᶠ n in atTop, ∀ y, y≠0 → f n y≤C*‖y‖^(-d))
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) (x : Space N) :
    Tendsto (fun n => densityPotential N α (f n) x) atTop (𝓝 (densityPotential N α g x)) := by
  obtain ⟨G,hG,hbound⟩ := row_majorant hn ha han hd hdN hC x
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y≠0 := volume.ae_ne _
  apply tendsto_integral_filter_of_dominated_convergence G
  · exact Eventually.of_forall fun n => ((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul (hm n)
  · exact ht.mono fun n h => hne.mono fun y hy => hbound y hy _ (hb n y).1 (hb n y).2 (h y hy)
  · exact hG
  · exact ae_of_all _ fun y => (hl y).const_mul _
end CriticalScale
