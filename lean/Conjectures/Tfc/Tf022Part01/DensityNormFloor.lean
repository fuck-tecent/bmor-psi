import Conjectures.Tfc.Tf022Part01.ClippedHolder
open MeasureTheory TfcTf000 SmallSetInteraction PotentialRegularity Filter
namespace CriticalScale
theorem density_norm_floor {N : ℕ} (hn : 1≤N) {α s t : ℝ} (ha : 0<α) (han : α<N)
    (hs : 0<s) (hfar : (N:ℝ)<((N:ℝ)-α)*s) (hst : s.HolderConjugate t) :
    ∃ c : ℝ, 0<c ∧ ∀ ρ : Profile N, Integrable ρ (lebesgue N) →
    MemLp ρ (ENNReal.ofReal t) (lebesgue N) → (∀ᵐ y ∂lebesgue N, 0≤ρ y ∧ ρ y≤1) →
    (∃ x, 1/2 ≤ densityPotential N α ρ x) → c≤(∫ y, (ρ y)^t ∂lebesgue N)^(1/t) := by
  let A := kernelMassOne N α
  have hA : 0≤A := kernelMassOne_nonneg ha han
  let d := (1/(4*(A+1)))^(1/α)
  have hden : 0<4*(A+1) := by positivity
  have hd : 0<d := Real.rpow_pos_of_pos (one_div_pos.mpr hden) _
  have hdα : d^α=1/(4*(A+1)) := by
    dsimp [d]; rw [←Real.rpow_mul (one_div_pos.mpr hden).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  have herr : 1*d^α*A ≤ 1/4 := by
    rw [hdα]; field_simp [hden.ne',show A+1≠0 by positivity]; linarith
  let K := (∫ y, (clippedKernel N α d y)^s ∂lebesgue N)^(1/s)
  have hK : 0≤K := Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (clippedKernel_nonneg ha han hd y) _) _
  refine ⟨(1/4)/(K+1),div_pos (by norm_num) (by positivity),?_⟩
  intro ρ hi hL hb hpeak
  obtain ⟨x,hx⟩ := hpeak
  have hlocal : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x (2*d) → ‖ρ y‖≤1 :=
    hb.mono fun y h _ => by simpa only [Real.norm_of_nonneg h.1] using h.2
  have hclip := (densityPotential_clipped_error hn ha han hi (by positivity : 0<2*d) zero_le_one hlocal hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
  have hc := clipped_holder hn ha han hd hs hfar hst hL (hb.mono fun _ h => h.1) x
  let Z := (∫ y, (ρ y)^t ∂lebesgue N)^(1/t)
  have hZ : 0≤Z := Real.rpow_nonneg (integral_nonneg_of_ae (hb.mono fun _ h => Real.rpow_nonneg h.1 t)) _
  change clippedPotential N α d ρ x ≤ K*Z at hc
  rw [Real.norm_eq_abs] at hclip
  apply (div_le_iff₀ (by positivity : 0<K+1)).2
  change 1/4≤Z*(K+1)
  linarith [le_abs_self (densityPotential N α ρ x-clippedPotential N α d ρ x),hclip.trans herr,show Z*(K+1)=K*Z+Z by ring]
end CriticalScale
