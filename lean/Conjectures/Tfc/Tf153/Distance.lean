import Conjectures.Tfc.Tf153.DistDefs
import Conjectures.Tfc.Tf153.Continuity

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
namespace Gap153

namespace Dist
noncomputable section

abbrev p := ENNReal.ofReal ((3:ℝ)/2)

theorem nr_lp {f : Profile 3} (hf : MemLp f p volume) : nr f = lpNorm f p volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  simp only [nr, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/2),
    Real.norm_eq_abs, show ((3:ℝ)/2)⁻¹ = 2/3 by norm_num]

-- The bilinear continuity estimate is Conjectures.Tfc.V2H1 by coh2noob (f2ac88b83).
theorem continuity : ∃ K : ℝ, 0 < K ∧ ∀ f g : Profile 3, MemLp f p volume →
    MemLp g p volume → pairD g - pairD f ≤ K * nr (f-g) * (nr f + nr g) := by
  have hh := TF153Continuity.V2H1 3 1 (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hh
  rw [show 2 * (↑(3:ℕ):ℝ) / (↑(3:ℕ) + 1) = 3 / 2 by norm_num] at hh
  obtain ⟨K,hK,h⟩ := hh
  refine ⟨K,hK,?_⟩
  intro f g hf hg
  rw [nr_lp hf, nr_lp hg, nr_lp (hf.sub hg)]
  exact (abs_sub_le_iff.mp (h f g hf hg).2.2).2

theorem pair_rho (u : Profile 3) : pairD (rho u) = D u := by
  unfold pairD D interaction
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact mul_comm _ _

/-- A quadratic deficit forces a relative distance from any optimizer. -/
theorem deficit_bound {δ K x y d E : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (hxy : x ≤ y + d) (hyx : y ≤ x + d)
    (hu : E ≤ (1-δ)*C*x^2) (he : C*y^2 - E ≤ K*d*(x+y)) :
    min 1 (δ*C/(3*(K+C))) * x ≤ d := by
  rcases le_or_gt x d with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans (by simpa using h)
  have hx' : 0 < x := hd.trans_lt h
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hx'
  calc
    δ*C*x*x ≤ C*y^2 - E + C*(x-y)*(x+y) := by linarith only [hu]
    _ ≤ K*d*(x+y) + C*d*(x+y) := by
      exact add_le_add he (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hxy]) hC.le) (add_nonneg hx hy))
    _ = (K+C)*d*(x+y) := by ring
    _ ≤ (K+C)*d*(3*x) := mul_le_mul_of_nonneg_left (by linarith only [h,hyx]) (by positivity)
    _ = d*(3*(K+C))*x := by ring

end
end Dist

theorem distance (h : BubbleOpt) (hu : Uniform) : Result := by
  obtain ⟨δ,hδ,hu⟩ := hu
  obtain ⟨K,hK,hcont⟩ := Dist.continuity
  have hC : 0 < C := by unfold C J; positivity
  refine ⟨δ, min 1 (δ*C/(3*(K+C))), hδ, by positivity, ?_⟩
  intro u hg hc
  have hdef := hu u hg hc
  refine ⟨hdef,?_⟩
  intro a b c hb hc'
  obtain ⟨hbub,ho⟩ := h a b c hb hc'
  have hr : MemLp (rho u) Dist.p volume := hg.2.2.1.1.density_memLp adm
    (r := 3/2) (by norm_num) (by norm_num [A]) (by norm_num [A])
  have he := hcont _ _ hr hbub
  rw [ho, Dist.pair_rho] at he
  have hp : 1 ≤ Dist.p := ENNReal.one_le_ofReal.mpr (by norm_num)
  refine Dist.deficit_bound (d := nr (rho u - bubble a b c)) hK hC ?_ ?_ ?_ ?_ ?_ hdef he
  · rw [Dist.nr_lp hr]; exact lpNorm_nonneg
  · rw [Dist.nr_lp hbub]; exact lpNorm_nonneg
  · rw [Dist.nr_lp (hr.sub hbub)]; exact lpNorm_nonneg
  · rw [Dist.nr_lp hr, Dist.nr_lp hbub, Dist.nr_lp (hr.sub hbub)]
    exact lpNorm_le_lpNorm_add_lpNorm_sub' hbub hp
  · rw [Dist.nr_lp hr, Dist.nr_lp hbub, Dist.nr_lp (hr.sub hbub)]
    exact lpNorm_le_lpNorm_add_lpNorm_sub hr hp
end Gap153
