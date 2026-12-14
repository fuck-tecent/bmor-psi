import Conjectures.Tfc.Tf026.N07NewtonRepresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual Newton angular measure has null poles

F027 / G1.1's equal-radius singular shell. The angular measure is the actual
cone measure of the unchanged Euclidean volume. A singleton's cone lies in
a proper one-dimensional subspace when N>=3; its volume is zero by Haar
measure. This pays the null-pole input rather than postulating a surface
measure with no atoms. Equal-radius integrability is not yet concluded.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace TfcTf000.NewtonSphereNull

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Every singleton is null for the actual cone-defined angular measure. -/
theorem angular_singleton_null {N : ℕ} (hN : 3 ≤ N) (θ : UnitSphere N) :
    angularMeasure N {θ} = 0 := by
  have hθnorm : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hθne : θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hθnorm]; norm_num)
  have hline : (ℝ ∙ θ.1 : Submodule ℝ (Space N)) ≠ ⊤ := by
    intro heq
    have hd := congrArg (fun V : Submodule ℝ (Space N) => Module.finrank ℝ V) heq
    rw [finrank_span_singleton hθne, finrank_top] at hd
    have hdim : 1 = N := by
      simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using hd
    omega
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' ({θ} : Set (UnitSphere N))) ⊆
      (ℝ ∙ θ.1 : Submodule ℝ (Space N)) := by
    intro x hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨η, hη, rfl⟩ := hy
    have hηθ : η = θ := Set.mem_singleton_iff.mp hη
    subst η
    rw [← hxy]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self θ.1)
  have hcNull : lebesgue N (Ioo (0 : ℝ) 1 • (Subtype.val '' ({θ} : Set (UnitSphere N)))) = 0 :=
    measure_mono_null hcone (Measure.addHaar_submodule (lebesgue N) (ℝ ∙ θ.1) hline)
  unfold angularMeasure
  rw [Measure.toSphere_apply' _ (measurableSet_singleton θ), hcNull, mul_zero]

/-- The pole can be excluded a.e. under the original angular measure. -/
theorem angular_ae_ne {N : ℕ} (hN : 3 ≤ N) (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N, η ≠ θ := by
  simpa only [Set.mem_singleton_iff] using
    (measure_eq_zero_iff_ae_notMem.mp (angular_singleton_null hN θ))

/-- At equal radii, the true displacement is nonzero away from that null pole. -/
theorem shell_pole_ne_ae {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N, s • θ.1 - s • η.1 ≠ 0 := by
  filter_upwards [angular_ae_ne hN θ] with η hη
  intro hz
  apply hη
  apply Subtype.ext
  have heq := congrArg (fun x : Space N => s⁻¹ • x) (sub_eq_zero.mp hz)
  have hv : θ.1 = η.1 := by
    simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using heq
  exact hv.symm

end TfcTf000.NewtonSphereNull
