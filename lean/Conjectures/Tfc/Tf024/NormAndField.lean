import Conjectures.Tfc.Tf024.UniformDensityField
import Conjectures.Tfc.Tf024.DominatedPowers
import Conjectures.Tfc.Tf024.StrongNorm
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem norm_and_field {N : ℕ} (hn : 1≤N) {α p : ℝ} (ha : 0<α) (han : α<N) (hp : 0<p)
    {v : ℕ → Profile N} {u G : Profile N} (hG : Integrable G (lebesgue N))
    (hm : ∀ j, AEStronglyMeasurable (v j) (lebesgue N))
    (hv : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, |v j x|^p≤G x ∧ |v j x|^2≤G x)
    {M : ℝ} (hM : 0≤M) (hcap : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, |v j x|^p≤M) :
    let ρ := fun x => |u x|^p
    let f := fun j x => |v j x|^p
    Tendsto (fun j => eLpNorm (fun x => v j x-u x) (ENNReal.ofReal 2) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => f j x-ρ x) (ENNReal.ofReal 1) (lebesgue N)) atTop (𝓝 0) ∧
    TendstoUniformly (fun j => densityPotential N α (f j)) (densityPotential N α ρ) atTop := by
  intro ρ f
  have hu := aestronglyMeasurable_of_tendsto_ae atTop hm hv
  have hbu := bound_limit_powers hp hv hb
  obtain ⟨h2,h1⟩ := integral_power_differences hp hG hm hv hb
  have props {t : Profile N} (ht : AEStronglyMeasurable t (lebesgue N))
      (hb' : ∀ᵐ x ∂lebesgue N, |t x|^p≤G x ∧ |t x|^2≤G x) :
      MemLp t (ENNReal.ofReal 2) (lebesgue N) ∧ Integrable (fun x => |t x|^p) (lebesgue N) := by
    constructor
    · apply (integrable_norm_rpow_iff ht (by norm_num : ENNReal.ofReal 2 ≠ 0) ENNReal.ofReal_ne_top).1
      simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2),Real.rpow_two,Real.norm_eq_abs]
      exact hG.mono' ((ht.aemeasurable.abs.pow_const (2:ℕ)).aestronglyMeasurable)
        (hb'.mono fun x h => by simpa only [Real.norm_of_nonneg (sq_nonneg |t x|)] using h.2)
    · exact hG.mono' ((ht.aemeasurable.abs.pow_const p).aestronglyMeasurable)
        (hb'.mono fun x h => by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (t x)) p)] using h.1)
  have pu := props hu hbu
  have pv := hb.mono fun j h => props (hm j) h
  refine ⟨strong_of_integrals (by norm_num : (0:ℝ)<2) (pv.mono fun j h => h.1.sub pu.1)
    (by simpa only [Real.rpow_two] using h2),?_,?_⟩
  · apply strong_of_integrals (by norm_num)
    · filter_upwards [pv] with j hj
      simpa [memLp_one_iff_integrable,f,ρ,Pi.sub_def] using (hj.2.sub pu.2)
    · simpa [f,ρ] using h1
  · have hρcap : ∀ᵐ x ∂lebesgue N, |u x|^p≤M := by
      obtain ⟨J,hJ⟩ := eventually_atTop.1 hcap
      have hall := ae_all_iff.2 (fun j : ℕ => hJ (max j J) (le_max_right _ _))
      filter_upwards [hall,hv] with x hx hl
      exact le_of_tendsto (hl.abs.rpow_const (Or.inr hp.le)) ((eventually_ge_atTop J).mono fun j hj =>
        by simpa [max_eq_left hj] using hx j)
    apply density_field_uniform hn ha han hM pu.2 (pv.mono fun _ h => h.2) _ h1
    filter_upwards [hcap] with j hj
    filter_upwards [hj,hρcap] with x hx hy
    simpa [f,ρ,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)] using And.intro hx hy
end HardCap
