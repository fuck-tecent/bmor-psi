import Conjectures.Tfc.Tf022Part01.UniformRows
import Conjectures.Tfc.Tf022Part01.ClippedHolder
open MeasureTheory TfcTf000 SmallSetInteraction PotentialRegularity
namespace CriticalScale
theorem uniform_field_rows {ι : Type*} {N : ℕ} (hn : 1≤N) {α s t : ℝ}
    (ha : 0<α) (han : α<N) (hs : 1<s) (ht : 1<t) (hpair : 1/s+1/t=1)
    (hfar : (N:ℝ)<((N:ℝ)-α)*s) (f : ι → Profile N)
    (hi : ∀ i, Integrable (f i) (lebesgue N)) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal t) (lebesgue N))
    (hb : ∀ i, ∀ᵐ y ∂lebesgue N, ‖f i y‖≤1) {B : ℝ}
    (hB : ∀ i, (eLpNorm (f i) (ENNReal.ofReal t) (lebesgue N)).toReal≤B)
    (x₀ : Space N) {ε : ℝ} (he : 0<ε) :
    ∃ δ>0, ∀ x, dist x x₀<δ → ∀ i, dist (densityPotential N α (f i) x) (densityPotential N α (f i) x₀)<ε := by
  have hs0 := zero_lt_one.trans hs
  have ht0 := zero_lt_one.trans ht
  haveI : Fact (1≤ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs.le⟩
  haveI : Fact (1≤ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht.le⟩
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal t) := by
    apply ENNReal.holderConjugate_iff.mpr
    rw [← ENNReal.ofReal_inv_of_pos hs0,← ENNReal.ofReal_inv_of_pos ht0,← ENNReal.ofReal_add (inv_nonneg.mpr hs0.le) (inv_nonneg.mpr ht0.le)]
    simpa [one_div] using congrArg ENNReal.ofReal hpair
  let A := kernelMassOne N α
  have hA : 0≤A := kernelMassOne_nonneg ha han
  let d := (ε/(4*(A+1)))^(1/α)
  have hden : 0<4*(A+1) := by positivity
  have hd : 0<d := Real.rpow_pos_of_pos (div_pos he hden) _
  have hdα : d^α=ε/(4*(A+1)) := by
    dsimp [d]; rw [←Real.rpow_mul (div_pos he hden).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  have herr (i : ι) (x : Space N) : dist (densityPotential N α (f i) x) (clippedPotential N α d (f i) x) ≤ ε/4 := by
    have hlocal : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x (2*d) → ‖f i y‖≤1 := (hb i).mono fun y h _ => h
    have h := (densityPotential_clipped_error hn ha han (hi i) (by positivity : 0<2*d) zero_le_one hlocal hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
    rw [←dist_eq_norm,one_mul,hdα] at h
    apply h.trans
    change ε/(4*(A+1))*A≤ε/4
    rw [div_mul_eq_mul_div,div_le_iff₀ hden]
    nlinarith
  have hfV (i : ι) : MemLp (f i) (ENNReal.ofReal t) (volume : Measure (Space N)) := hf i
  obtain ⟨δ,hδ,hrow⟩ := HardCap.uniform_kernel_rows ENNReal.ofReal_ne_top f (clipped_memLp hn ha han hd hs0 hfar) hfV
    (B:=B) (fun i => (Lp.norm_toLp (f i) (hfV i)).le.trans (hB i)) x₀ (show 0<ε/2 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x hx i
  have h := hrow x hx i
  change dist (clippedPotential N α d (f i) x) (clippedPotential N α d (f i) x₀)<ε/2 at h
  linarith [dist_triangle (densityPotential N α (f i) x) (clippedPotential N α d (f i) x) (densityPotential N α (f i) x₀),
    dist_triangle_right (clippedPotential N α d (f i) x) (densityPotential N α (f i) x₀) (clippedPotential N α d (f i) x₀),herr i x,herr i x₀]
end CriticalScale
