import Conjectures.Tfc.Tf022Part01.CappedCriticalRows
import Conjectures.Tfc.Tf022Part01.PolarMassConservation
import Conjectures.Tfc.Tf022Part01.PolarOuterIntegral
import Conjectures.Tfc.Tf022Part01.KelvinCriticalEquation
open TfcTf000 SmallSetInteraction EuclideanGeometry MeasureTheory
namespace CriticalScale

theorem polar_critical_admissible {N : ℕ} (hn : 1≤N) {α R : ℝ} (ha : 0<α)
    (han : α<N) (hR : 0<R) (c : Space N) (f : Profile N) (hm : Measurable f)
    (hf : ∀ x, 0<f x ∧ f x≤1) :
    let s := (N:ℝ)+α
    let t := 2*(N:ℝ)/s
    let θ := ((N:ℝ)-α)/s
    let P := spherePolar s c R f
    Integrable (fun x => (f x)^t) volume → 0 < (∫ x, (f x)^t) →
    (∀ x, densityPotential N α f x=(f x)^θ) →
    (∫ x, (P x)^t) = (∫ x, (f x)^t) ∧
    (∀ x, Integrable (fun y => rieszKernel N α (x-y)*P y) volume) ∧
    Integrable (fun x => densityPotential N α P x * P x) volume := by
  intro s t θ P hi hpos hEq
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := add_pos hn' ha
  have ht : 0<t := div_pos (mul_pos two_pos hn') hs
  have hθ : 0≤θ := div_nonneg (sub_pos.mpr han).le hs.le
  have hst : s*t=2*(N:ℝ) := by dsimp [t]; field_simp
  have hsθ : s*θ=(N:ℝ)-α := by dsimp [θ]; field_simp
  have he : θ+1=t := by dsimp [θ,t,s]; field_simp; ring
  have hb x := spherePolar_bounds hs.le hR c (fun z => ⟨(hf z).1.le,(hf z).2⟩) x
  have hmass := spherePolar_mass hn hs.le hR c f (fun z => ⟨(hf z).1.le,(hf z).2⟩) hm hi hst
  have hPm : Measurable P := measurable_spherePolar s c R hm
  have hInt : Integrable (fun x => (P x)^t) volume := by
    by_contra hh
    exact hpos.ne' (hmass.symm.trans (integral_undef hh))
  have hLp : MemLp P (ENNReal.ofReal t) volume := by
    apply (integrable_norm_rpow_iff hPm.aestronglyMeasurable (by simp [ht]) ENNReal.ofReal_ne_top).1
    have heq (x : Space N) : ‖P x‖ = P x := Real.norm_of_nonneg (hb x).1
    simpa only [ENNReal.toReal_ofReal ht.le,heq] using hInt
  have hrow := capped_critical_rows hn ha han P (fun x => (abs_of_nonneg (hb x).1) ▸ (hb x).2) hLp
  refine ⟨hmass,hrow,?_⟩
  let k := kelvin s c R f
  have hk x : 0≤k x := mul_nonneg (Real.rpow_nonneg (div_nonneg hR.le dist_nonneg) _) (hf _).1.le
  have hkI : Integrable (fun x => (k x)^t) volume := by
    have H := (inversion_integrable hn c hR.ne' (fun x => (f x)^t)).mp hi
    apply H.congr (ae_of_all _ fun x => (kelvin_power hR c f (fun z => (hf z).1.le) hst x).symm)
  apply polar_outer_integrable ha han hθ f k P (fun z => (hf z).1.le) hk (fun z => (hb z).1)
  · intro x
    change (if R≤dist x c then max (f x) (k x) else min (f x) (k x)) ≤ _
    split_ifs
    · exact max_le (le_add_of_nonneg_right (hk x)) (le_add_of_nonneg_left (hf x).1.le)
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (hk x))
  · exact hPm
  · simpa only [he] using hi
  · simpa only [he] using hkI
  · exact hrow
  · exact ae_of_all _ fun x => ⟨hEq x,(hf x).1⟩
  · exact (volume.ae_ne c).mono fun x hx => critical_kelvin_equation hn han hR hsθ c f (fun z => (hf z).1) hEq hx
end CriticalScale
