import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory

theorem Conjectures.Goldbach.Gs08EmptyTail : (by
  classical
  exact
    ∀ X : ℝ → ℝ, Measurable X → ∀ m : ℝ, 0 < m → MeasureTheory.IntegrableOn (fun t => (X t-m)^2) (Set.Icc (0:ℝ) 1) → (MeasureTheory.volume {t : ℝ | t ∈ (Set.Icc (0:ℝ) 1) ∧ X t = 0}).toReal * m^2 ≤ (∫ t in (Set.Icc (0:ℝ) 1), (X t-m)^2)) := by
  intro X hx m _ hi
  let S := {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ X t = 0}
  have sub : S ⊆ Set.Icc (0:ℝ) 1 := fun _ h => h.1
  have eq : (∫ t in S, (X t-m)^2) = ∫ _t in S, m^2 := by
    apply setIntegral_congr_fun (measurableSet_Icc.inter (hx (measurableSet_singleton 0)))
    intro t ht
    simp [show X t = 0 from ht.2]
  have le := setIntegral_mono_set hi (ae_of_all _ (fun t => sq_nonneg (X t-m))) (Filter.Eventually.of_forall sub)
  rw [eq, setIntegral_const, smul_eq_mul] at le
  exact le
