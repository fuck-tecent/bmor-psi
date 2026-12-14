import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf052.Prior45HessianPure
import Conjectures.Tfc.Tf052.Prior45HessianIntegral

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry Dot042

namespace TF45
variable {N : ℕ} {m : ℝ} {f g h : Profile N}

-- Retain the logarithmic term in the normalization estimate of Tf042.Obstruction.
theorem logGauge (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : IsGlobalMaximizer N m f) (hg : Domain m g) (hA : 0 < massL2 g) :
    0 < localLq m g ∧ (N:ℝ)*(2-m)*(criticalForm g - massL2 g * criticalForm f) ≤
      massL2 g * (2*log (localLq m g) - m*log (massL2 g)) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hd : 0 < 2-m := by linarith
  have he : 2/(2/m) = m := by field_simp
  have hab := hg.abs
  rw [←he] at hab
  have ha : 0 < massL2 |g| := by rwa [mass_abs]
  have hr := hab.raw (zero_lt_one.trans hp) (Eventually.of_forall fun _ => abs_nonneg _) ha
  have hb := hr.mass_pos
  have hf' := hf
  rw [←he] at hf'
  have hh := hr.compare hn hp hf'
  have hq : localLq m |g| = localLq m g := by simp [localLq,absPow]
  rw [he,hq] at hb
  rw [he,hq,mass_abs] at hh
  refine ⟨hb, ?_⟩
  have h1 : (N:ℝ)*(2-m)*(criticalForm |g| - massL2 g * criticalForm f) ≤
      massL2 g * (2*log (localLq m g) - m*log (massL2 g)) := by
    rw [show 2/m-1 = (2-m)/m by field_simp] at hh
    field_simp at hh
    linarith
  have h2 := mul_le_mul_of_nonneg_left (energy_abs hn hm hu hg)
    (show 0 ≤ (N:ℝ)*(2-m) by positivity)
  linarith only [h1,h2]

theorem hessian (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hh : Domain m h)
    (hd : dot f h = 0) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    let L := m/((N:ℝ)*(2-m))
    m*L*(testPair m f h)^2 ≤ (criticalForm f-L)*massL2 h +
      L*(m-1)*(∫ x, f x^(m-2)*h x^2) - criticalForm h := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hg,hf'⟩ := domain_max hn hm0 hu hf
  let B := fun t => localLq m (perturb f h t)
  have h0 : perturb f h 0 = f := by ext x; simp [perturb,P2Mass.amplitude]
  have hb : B 0 = 1 := by unfold B; rw [h0,hg.1.moment_m]
  have hd' : HasDerivAt B (m*testPair m f h) 0 :=
    power_variation hm hf' hh hg.1.nonnegative
  have h2 : Tendsto (fun t => (B t+B (-t)-2*B 0)/t^2) (𝓝[≠] 0)
      (𝓝 (m*(m-1)*(∫ x, f x^(m-2)*h x^2))) :=
    secondIntegral hm hu hp hi fun t =>
      finite_power_integrable hm0 (hf'.lm.add (hh.lm.const_mul t))
  have he := secondLog (M:=criticalForm f) (R:=(N:ℝ)*(2-m)) (E:=criticalForm h)
    (Y:=mixed f h) hm0 (massL2_nonneg h) hb hd' h2 (by
      intro t
      have ha : massL2 (perturb f h t) = 1+t^2*massL2 h := by
        have hq := massL2_add_amplitude_quadratic hf'.l2 hh.l2 t
        change massL2 (perturb f h t) = massL2 f + 2*t*dot f h + t^2*massL2 h at hq
        rwa [hg.1.moment_two,hd,mul_zero,add_zero] at hq
      have hA : 0 < massL2 (perturb f h t) := by
        rw [ha]
        have := massL2_nonneg h
        positivity
      have hc := logGauge hn hm0 hu hg (g:=perturb f h t) (hf'.add (hh.scale t)) hA
      rw [ha,energy_expand hn hm0 hu hf' hh t] at hc
      exact hc)
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hm2 := sub_pos.mpr hu
  dsimp only
  field_simp
  linarith only [he]

end TF45
