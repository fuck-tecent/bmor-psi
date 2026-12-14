import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFrickeMixed
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomBump
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomOverlap

/-! Positivity at the Fricke cusp, with exact Parseval mass on the first side. -/
noncomputable section
open MeasureTheory Finset

namespace Dwork.Tau.Mean.Geom

theorem crossed_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (r : ℕ) (C M : ℝ) (s : Finset ℤ) (b : ℤ → ℂ),
      2 ≤ r → 0 < C → 32 ≤ M →
      ‖crossed r C β₀ β₀ (trig s b) (fc M)‖^2 ≤ K * r * (∑ n ∈ s, ‖b n‖^2) *
        (dot r (seed (C^2) (fc M) β₀) (seed (C^2) (fc M) β₀)).re := by
  obtain ⟨K,hK,h⟩ := dot_seed_bound
  refine ⟨K,hK,?_⟩
  intro r C M s b hr hC hM
  have ht := (trig_continuous s b).measurable
  have hf : Measurable (fc M) := Complex.continuous_ofReal.measurable.comp (f_continuous M).measurable
  have hb (x : ℝ) : ‖fc M x‖ ≤ 2 := by
    rw [fc, Complex.norm_real,Real.norm_eq_abs]
    exact f_bound (by linarith) x
  have hp : Function.Periodic (fc M) 1 :=
    fun x => congrArg Complex.ofReal (f_periodic M x)
  have hI : ∃ K : ℝ, ∀ x, ‖trig s b x‖ ≤ K ∧ ‖fc M x‖ ≤ K :=
    ⟨max (∑ n ∈ s, ‖b n‖) 2, fun x => ⟨(trig_bound s b x).trans (le_max_left _ _),
      (hb x).trans (le_max_right _ _)⟩⟩
  have hF := chartTest_seed (show 0 < (r:ℝ) by exact_mod_cast (show 0 < r by omega))
    β₀_good ht ⟨_,trig_bound s b⟩
  have hG := chartTest_seed (pow_pos hC 2) β₀_good hf ⟨_,hb⟩
  rw [←fricke_mixed hr hC β₀_good β₀_good ht hf hI (trig_periodic s b) hp]
  refine (fricke_norm_dot_sq_le r hF hG).trans
    (mul_le_mul_of_nonneg_right ?_ (dot_nonneg r hG))
  simpa only [trig_parseval] using
    h r (by omega) β₀_good (trig s b) ht ⟨_,trig_bound s b⟩

end Dwork.Tau.Mean.Geom
