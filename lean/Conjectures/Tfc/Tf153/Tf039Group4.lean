import Conjectures.Tfc.Tf153.Tf001Group1
import Conjectures.Tfc.Tf153.Tf039Group1
import Conjectures.Tfc.Tf153.Tf039Group3
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf039 by epiclolia (ef69c7130), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf039.NewtonRepresentation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The literal Newton convolution in polar coordinates

F027, G1.2 of the reviewed original Newton proof. The polar change of variables
is proved from Mathlib's measure-preserving sphere/radius homeomorphism. Its
integrability input is discharged for the literal Gamma convolution using
the proved L1/local-density-bound theorem. The actual angular measure is
identified with the Gamma angular factor. The origin value and its first
moment integrability are consequently proved without a representation oracle.

The nonzero-radius shell value is a separate G1.1 obligation. In particular,
no equality with omega * max(r,s)^(2-N), no harmonic identity, and no claim
that the equal-radius singularity is integrable is assumed here. The original
ground-state proofs of the explicit L1 and local-density-bound premises must
still be supplied in the p<2 and p=2 sectors. This file is not full TF-002.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.NewtonRepresentation

open TfcTf000.NewtonRadial TfcTf000.SmallSetInteraction

abbrev UnitSphere (N : ℕ) := Metric.sphere (0 : Space N) 1

/-- The angular measure constructed from the unchanged original volume. -/
def angularMeasure (N : ℕ) : Measure (UnitSphere N) :=
  (lebesgue N).toSphere

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The polar pullback retains the original origin-zero representative. -/
def polarIntegrand (N : ℕ) (f : Profile N) : UnitSphere N × Ioi (0 : ℝ) → ℝ :=
  f ∘ Subtype.val ∘ (homeomorphUnitSphereProd (Space N)).symm

theorem polarIntegrand_apply (N : ℕ) (f : Profile N)
    (θ : UnitSphere N) (s : Ioi (0 : ℝ)) :
    polarIntegrand N f (θ, s) = f (s.1 • θ.1) := by
  simp only [polarIntegrand, Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe]

/-- Actual whole-space integrability passes through the polar map. -/
theorem polar_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    Integrable (polarIntegrand N f)
      ((angularMeasure N).prod (Measure.volumeIoiPow (N - 1))) := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hsub : Integrable (fun y : ({(0 : Space N)}ᶜ : Set (Space N)) => f y)
      ((lebesgue N).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.restrict
  have h := ((lebesgue N).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd (Space N)).measurableEmbedding
    (g := polarIntegrand N f)).mp
      (by simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply] using hsub)
  simpa only [angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h

private theorem integral_positive_radius (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

private theorem integrable_positive_radius_iff (n : ℕ) {g : ℝ → ℝ} :
    Integrable (fun s : Ioi (0 : ℝ) => g s) (Measure.volumeIoiPow n) ↔
      IntegrableOn (fun s => s ^ n * g s) (Ioi (0 : ℝ)) := by
  unfold Measure.volumeIoiPow
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_subtype_coe.pow_const n).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  apply integrable_congr
  exact Eventually.of_forall (fun s => by
    simp only [Function.comp_def, ENNReal.toReal_ofReal (pow_nonneg s.2.out.le n), smul_eq_mul])

/-- The angular average is integrable with its actual radial Jacobian. -/
theorem polar_average_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    IntegrableOn (fun s => s ^ (N - 1) *
      ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N) (Ioi (0 : ℝ)) := by
  apply (integrable_positive_radius_iff (N - 1)).mp
  simpa only [polarIntegrand_apply] using (polar_integrable hN hf).integral_prod_right

/-- Fubini is used only after the polar pullback is proved integrable. -/
theorem integral_eq_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ y, f y ∂lebesgue N) =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
        ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ y, f y ∂lebesgue N) =
        ∫ y : ({(0 : Space N)}ᶜ : Set (Space N)), f y
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h
    _ = ∫ s : Ioi (0 : ℝ),
          (∫ θ : UnitSphere N, f (s.1 • θ.1) ∂angularMeasure N)
          ∂Measure.volumeIoiPow (N - 1) := by
      simpa only [polarIntegrand_apply] using integral_prod_symm (polarIntegrand N f) hprod
    _ = _ := integral_positive_radius (N - 1)
      (fun s => ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N)

theorem norm_positive_smul_sphere {N : ℕ} (θ : UnitSphere N) {s : ℝ} (hs : 0 < s) :
    ‖s • θ.1‖ = s := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hθ, mul_one]

/-- This is an actual angular integral, not a presumed Newton shell value. -/
def kernelShell (N : ℕ) (x : Space N) (s : ℝ) : ℝ :=
  ∫ θ : UnitSphere N, rieszKernel N 2 (x - s • θ.1) ∂angularMeasure N

/-- The exact original Gamma convolution in angular polar coordinates. -/
theorem densityPotential_eq_polar {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) {x : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * (kernelShell N x s * rho s) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  change (∫ y, rieszKernel N 2 (x - y) * rho ‖y‖ ∂lebesgue N) = _
  rw [integral_eq_polar (by omega : 1 ≤ N) hrow]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs0
  congr 1
  simp only [hn, kernelShell, integral_mul_const]

/-- The original TFC potential returns to the same actual polar integral.
The radial representation is only an a.e. density representation. -/
theorem potential_eq_polar_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x =
      ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) := by
  calc
    potential params u x = densityPotential params.N 2 (fun y => rho ‖y‖) x := by
      unfold potential densityPotential
      rw [ha]
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    _ = _ := densityPotential_eq_polar hN hrho hlocal

/-- Genuine surface-measure normalization, rather than naming a constant. -/
theorem angularMeasure_mass {N : ℕ} (hN : 3 ≤ N) :
    (angularMeasure N).real univ = angularFactor N := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNr)
  have hg1 : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  have hball : (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) := by
    unfold Measure.real lebesgue
    rw [EuclideanSpace.volume_ball (Fin N)]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hsqrt,
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hg1.le)]
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
  rw [hball]
  unfold angularFactor
  rw [Real.Gamma_add_one (half_pos hNr).ne']
  field_simp [hNr.ne', hg.ne']

theorem kernelShell_origin {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    kernelShell N 0 s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs
  unfold kernelShell
  simp only [rieszKernel_eq_norm_rpow hNr, zero_sub, norm_neg,
    hn]
  rw [integral_const, smul_eq_mul, angularMeasure_mass hN, rieszConstant_eq_newton hN]
  have hω := angularFactor_pos hN
  field_simp [hω.ne', (sub_pos.mpr hNr).ne']

/-- The integrable original row proves, rather than assumes, its first moment. -/
theorem firstMoment_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hm : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have havg := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hweighted : IntegrableOn (fun s => (s * rho s) / ((N : ℝ) - 2)) (Ioi 0) := by
    apply havg.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
      fun θ => norm_positive_smul_sphere θ hs0
    simp only [hn, integral_mul_const]
    change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
      (s * rho s) / ((N : ℝ) - 2)
    rw [kernelShell_origin hN hs0]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      ring
    have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
          (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
      _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
      _ = (s * rho s) / ((N : ℝ) - 2) := by ring
  have hscaled := hweighted.const_mul ((N : ℝ) - 2)
  apply hscaled.congr
  exact Eventually.of_forall (fun s => by
    change ((N : ℝ) - 2) * ((s * rho s) / ((N : ℝ) - 2)) = s * rho s
    field_simp [hm.ne'])

/-- The G1.2 origin formula is paid from the literal N-dimensional convolution. -/
theorem densityPotential_origin {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) 0 =
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) := by
  rw [densityPotential_eq_polar hN hrho hlocal, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
    (s * rho s) / ((N : ℝ) - 2)
  rw [kernelShell_origin hN hs0]
  have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
  calc
    s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
        (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
    _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
    _ = (s * rho s) / ((N : ℝ) - 2) := by ring

end TfcTf000.NewtonRepresentation
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroBallRay
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual Newton angular integral is radial

F027, the invariance and off-shell integrability inputs in original G1.1.
The angular measure's rotation invariance is proved from its actual cone
definition and the original volume's invariance under linear isometries.
The actual angular integral is consequently radial. No radiality, Newton
shell value, harmonic identity, or equal-radius integrability is an oracle.
The remaining derivative interchange, radial harmonic classification and
equal-radius cap estimate are explicitly outside this supporting module.
-/

noncomputable section

open Set MeasureTheory
open scoped Pointwise Topology

namespace TfcTf000.NewtonAngular

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

/-- The genuine restriction of an orthogonal map to the unit sphere. -/
def sphereMap {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) : UnitSphere N ≃ₜ UnitSphere N :=
  e.toHomeomorph.subtype (fun x => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change (‖x‖ = 1) ↔ (‖e x‖ = 1)
    rw [e.norm_map])

theorem sphereMap_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : (sphereMap e θ).1 = e θ.1 := rfl

theorem sphereMap_symm_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : ((sphereMap e).symm θ).1 = e.symm θ.1 := rfl

private theorem angularCone_preimage {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (S : Set (UnitSphere N)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' S)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [← hxy]
    change e (r • θ.1) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' S)
    rw [e.map_smul]
    apply Set.smul_mem_smul hr
    exact ⟨sphereMap e θ, hθ, sphereMap_apply_coe e θ⟩
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    apply Set.mem_smul.mpr
    refine ⟨r, hr, e.symm θ.1, ?_, ?_⟩
    · refine ⟨(sphereMap e).symm θ, ?_, sphereMap_symm_apply_coe e θ⟩
      change sphereMap e ((sphereMap e).symm θ) ∈ S
      simpa only [Homeomorph.apply_symm_apply] using hθ
    · apply e.injective
      simpa only [e.map_smul, e.apply_symm_apply] using hxy

/-- The actual angular measure is preserved; this is not an extra hypothesis. -/
theorem sphereMap_measurePreserving {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) :
    MeasurePreserving (sphereMap e) (angularMeasure N) (angularMeasure N) := by
  refine ⟨(sphereMap e).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (sphereMap e).measurable hS]
  change (lebesgue N).toSphere (sphereMap e ⁻¹' S) = (lebesgue N).toSphere S
  rw [Measure.toSphere_apply' _ ((sphereMap e).measurable hS),
    Measure.toSphere_apply' _ hS, angularCone_preimage]
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  rw [he.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]

theorem angular_integral_comp {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (f : UnitSphere N → ℝ) :
    (∫ θ, f (sphereMap e θ) ∂angularMeasure N) = ∫ θ, f θ ∂angularMeasure N :=
  (sphereMap_measurePreserving e).integral_comp (sphereMap e).measurableEmbedding f

/-- Orthogonal invariance of the literal Gamma kernel, including its null origin. -/
theorem kernel_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) : rieszKernel N 2 (e x) = rieszKernel N 2 x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  rw [rieszKernel_eq_norm_rpow hNr]
  simp only [e.norm_map]

/-- This invariance is proved for the actual angular integral. -/
theorem kernelShell_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) (s : ℝ) : kernelShell N (e x) s = kernelShell N x s := by
  unfold kernelShell
  rw [← angular_integral_comp e (fun θ => rieszKernel N 2 (e x - s • θ.1))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun θ => by
    change rieszKernel N 2 (e x - s • (sphereMap e θ).1) = rieszKernel N 2 (x - s • θ.1)
    rw [sphereMap_apply_coe, ← e.map_smul, ← e.map_sub, kernel_isometry hN e])

/-- The source's radiality assertion follows from an actual orthogonal reflection. -/
theorem kernelShell_eq_of_norm_eq {N : ℕ} (hN : 3 ≤ N) {x y : Space N}
    (hxy : ‖x‖ = ‖y‖) (s : ℝ) : kernelShell N x s = kernelShell N y s := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    kernelShell N x s = kernelShell N (e x) s := (kernelShell_isometry hN e x s).symm
    _ = kernelShell N y s := by rw [he]

/-- Off the shell, the pole is excluded pointwise and the integrand is continuous. -/
theorem shell_integrand_continuous {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Continuous (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : ∀ θ : UnitSphere N, x - s • θ.1 ≠ 0 := by
    intro θ hθ
    apply hxs
    rw [sub_eq_zero.mp hθ, norm_positive_smul_sphere θ hs]
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  have hp : Continuous (fun θ : UnitSphere N =>
      ‖x - s • θ.1‖ ^ (2 - (N : ℝ))) :=
    hz.norm.rpow_const (fun θ => Or.inl (norm_ne_zero_iff.mpr (hne θ)))
  have heq : (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) =
      fun θ : UnitSphere N => rieszConstant N 2 * ‖x - s • θ.1‖ ^ (2 - (N : ℝ)) := by
    funext θ
    exact congrFun (rieszKernel_eq_norm_rpow hNr) (x - s • θ.1)
  rw [heq]
  exact hp.const_mul (rieszConstant N 2)

/-- Finite angular integrability is proved off the shell. Equal radii still
require the separate singular cap estimate from G1.1. -/
theorem shell_integrand_integrable {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Integrable (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) (angularMeasure N) :=
  (shell_integrand_continuous hN hs hxs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end TfcTf000.NewtonAngular
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual ball rays and their antipodal logarithmic average

F040, original shape-proof (6.3). The literal convolution uses x-r*theta,
so its positive backward ray distance is used; it is the source's forward
distance after theta -> -theta. The actual angular measure is the unchanged
Haar-to-sphere measure, including S^0 for N=1. Its antipodal invariance is
reused from the generic proved orthogonal-map theorem. Positivity, the ball
ray interval, the opposite-distance product, angular log integrability and
its exact mean are all proved. Identifying this angular mean with the actual
truncated convolution remains the next distinct integral obligation.
-/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation TfcTf000.NewtonAngular

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def antipodalSphere (N : ℕ) : UnitSphere N ≃ₜ UnitSphere N :=
  sphereMap (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N)

theorem antipodalSphere_coe {N : ℕ} (theta : UnitSphere N) :
    (antipodalSphere N theta).1 = -theta.1 := rfl

theorem unitSphere_norm {N : ℕ} (theta : UnitSphere N) : ‖theta.1‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using theta.2

/-- Distance from x to the boundary along the literal convolution ray x-r*theta. -/
def backwardRayDistance {N : ℕ} (R : ℝ) (x : Space N) (theta : UnitSphere N) : ℝ :=
  (inner ℝ x theta.1) +
    Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)

theorem interior_radius_square_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) : 0 < R ^ 2 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

theorem backwardRayDistance_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) :
    0 < backwardRayDistance R x theta := by
  have hk := interior_radius_square_pos hR hx
  have hsq : (-(inner ℝ x theta.1)) ^ 2 <
      (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by nlinarith
  have hs := Real.lt_sqrt_of_sq_lt hsq
  dsimp only [backwardRayDistance]
  linarith

theorem backwardRayDistance_product {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) :
    backwardRayDistance R x theta * backwardRayDistance R x (antipodalSphere N theta) =
      R ^ 2 - ‖x‖ ^ 2 := by
  have hk := interior_radius_square_pos hR hx
  have hq : 0 ≤ (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ x theta.1)]
  have hs := Real.sq_sqrt hq
  simp only [backwardRayDistance, antipodalSphere_coe, inner_neg_right, neg_sq]
  nlinarith

/-- A positive radial coordinate belongs to the actual translated ball
exactly until its positive ray distance. No geometric representation is assumed. -/
theorem norm_sub_smul_lt_radius_iff {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) {r : ℝ} (hr : 0 ≤ r) :
    ‖x - r • theta.1‖ < R ↔ r < backwardRayDistance R x theta := by
  have hk := interior_radius_square_pos hR hx
  have hq : 0 ≤ (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ x theta.1)]
  have hs := Real.sq_sqrt hq
  have hopp := backwardRayDistance_pos hR hx (antipodalSphere N theta)
  have hb : 0 < r - (inner ℝ x theta.1) +
      Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2) := by
    simp only [backwardRayDistance, antipodalSphere_coe, inner_neg_right, neg_sq] at hopp
    linarith
  have hnorm : ‖x - r • theta.1‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * r * (inner ℝ x theta.1) + r ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr, unitSphere_norm, mul_one]
    ring
  have hfactor : ‖x - r • theta.1‖ ^ 2 - R ^ 2 =
      (r - backwardRayDistance R x theta) *
        (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) := by
    rw [hnorm]
    dsimp only [backwardRayDistance]
    nlinarith [hs]
  constructor
  · intro hinside
    have hneg : (r - backwardRayDistance R x theta) *
        (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) <
        0 * (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) := by
      rw [← hfactor, zero_mul]
      nlinarith [norm_nonneg (x - r • theta.1)]
    have hsub := (mul_lt_mul_iff_of_pos_right hb).mp hneg
    linarith
  · intro hout
    have hneg := mul_lt_mul_of_pos_right (sub_neg.mpr hout) hb
    rw [zero_mul, ← hfactor] at hneg
    nlinarith [norm_nonneg (x - r • theta.1)]

theorem backwardRayDistance_gt_clearance {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N)
    {delta : ℝ} (hd : 0 ≤ delta) (hdx : delta < R - ‖x‖) :
    delta < backwardRayDistance R x theta := by
  apply (norm_sub_smul_lt_radius_iff hR hx theta hd).mp
  have hsmul : ‖delta • theta.1‖ = delta := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, unitSphere_norm, mul_one]
  have hn := norm_sub_le x (delta • theta.1)
  rw [hsmul] at hn
  linarith

theorem backwardRayDistance_continuous {N : ℕ} (R : ℝ) (x : Space N) :
    Continuous (fun theta : UnitSphere N => backwardRayDistance R x theta) := by
  have hi : Continuous (fun theta : UnitSphere N => (inner ℝ x theta.1)) :=
    continuous_const.inner continuous_subtype_val
  exact hi.add (((hi.pow 2).add continuous_const).sub continuous_const).sqrt

theorem backwardRayLog_continuous {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    Continuous (fun theta : UnitSphere N => Real.log (backwardRayDistance R x theta)) :=
  (backwardRayDistance_continuous R x).log
    (fun theta => (backwardRayDistance_pos hR hx theta).ne')

theorem backwardRayLog_integrable {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    Integrable (fun theta : UnitSphere N => Real.log (backwardRayDistance R x theta))
      (angularMeasure N) :=
  (backwardRayLog_continuous hR hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The angular coefficient is the actual all-N surface measure. -/
theorem angularMeasure_mass_allN {N : ℕ} (hN : 1 ≤ N) :
    (angularMeasure N).real univ = sphereCoefficient N := by
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simpa only [finrank_euclideanSpace_fin] using
    (sphereCoefficient_eq_dimension_ballVolume hN).symm

/-- Exact original opposite-ray log average, with actual angular integration.
The proof uses the positive distance product and proved antipodal invariance. -/
theorem backwardRayLog_average {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    (∫ theta : UnitSphere N, Real.log (backwardRayDistance R x theta) ∂angularMeasure N) =
      sphereCoefficient N / 2 * Real.log (R ^ 2 - ‖x‖ ^ 2) := by
  let f : UnitSphere N → ℝ := fun theta => Real.log (backwardRayDistance R x theta)
  have hf : Integrable f (angularMeasure N) := backwardRayLog_integrable hR hx
  have hcont : Continuous (fun theta => f (antipodalSphere N theta)) :=
    (backwardRayLog_continuous hR hx).comp (antipodalSphere N).continuous
  have hfc : Integrable (fun theta => f (antipodalSphere N theta)) (angularMeasure N) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinv : (∫ theta, f (antipodalSphere N theta) ∂angularMeasure N) =
      ∫ theta, f theta ∂angularMeasure N :=
    angular_integral_comp (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N) f
  have hpair (theta : UnitSphere N) :
      f theta + f (antipodalSphere N theta) = Real.log (R ^ 2 - ‖x‖ ^ 2) := by
    dsimp only [f]
    rw [← Real.log_mul (backwardRayDistance_pos hR hx theta).ne'
      (backwardRayDistance_pos hR hx (antipodalSphere N theta)).ne',
      backwardRayDistance_product hR hx]
  have hsum : (∫ theta, f theta ∂angularMeasure N) +
      (∫ theta, f (antipodalSphere N theta) ∂angularMeasure N) =
      sphereCoefficient N * Real.log (R ^ 2 - ‖x‖ ^ 2) := by
    rw [← integral_add hf hfc]
    calc
      _ = ∫ _theta : UnitSphere N, Real.log (R ^ 2 - ‖x‖ ^ 2) ∂angularMeasure N :=
        integral_congr_ae (Filter.Eventually.of_forall hpair)
      _ = _ := by rw [integral_const, smul_eq_mul, angularMeasure_mass_allN hN]
  rw [hinv] at hsum
  dsimp only [f] at hsum ⊢
  linarith

/-- The source's eventual finite-part expression is strictly decreasing in
radius inside the ball; its actual integral identification is separate. -/
theorem ball_log_expression_strict {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) (hy : ‖y‖ < R) :
    firstCoefficient N + Real.log (R ^ 2 - ‖y‖ ^ 2) / 2 <
      firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hky := interior_radius_square_pos hR hy
  have hless : R ^ 2 - ‖y‖ ^ 2 < R ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hl := Real.log_lt_log hky hless
  linarith

end TfcTf000.AlphaZero
end
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroBallFinitePart
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual interior ball finite-part convolution

F040, original (6.2)-(6.3). The truncated singular row is proved integrable
by its literal cutoff and finite ball support. The existing actual polar
pullback and Fubini give the angular-first integral; the scalar radial row
is the proved integral of 1/r between the cutoff and the actual ray distance.
Opposite rays, including the actual S^0 measure, then give the source's
explicit logarithmic finite part. No representation or convergence oracle
is used. The interior indicator trial and its pairing/restoration remain
separate consumers of this formula.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def cutoffBallIntegrand (N : ℕ) (R delta : ℝ) (x : Space N) : Profile N :=
  {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R}.indicator
    (fun z => ‖z‖ ^ (-(N : ℝ)))

def cutoffBallIntegral (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  ∫ z, cutoffBallIntegrand N R delta x z ∂lebesgue N

def ballFinitePart (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  firstCoefficient N * TfcTf000.ballIndicator N R x +
    (cutoffBallIntegral N R delta x - sphereCoefficient N * Real.log (1 / delta) *
      TfcTf000.ballIndicator N R x) / sphereCoefficient N

theorem cutoffBallIntegrand_measurable (N : ℕ) (R delta : ℝ) (x : Space N) :
    Measurable (cutoffBallIntegrand N R delta x) := by
  have hS : MeasurableSet {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)
  exact (measurable_norm.pow_const _).indicator hS

/-- The cutoff is positive and the literal translated ball has finite support;
these facts pay whole-row integrability before the polar change of variables. -/
theorem cutoffBallIntegrand_integrable {N : ℕ} {R delta : ℝ} (hd : 0 < delta)
    (x : Space N) : Integrable (cutoffBallIntegrand N R delta x) (lebesgue N) := by
  let C : ℝ := delta ^ (-(N : ℝ))
  let L : ℝ := ‖x‖ + R + 1
  have hC : 0 ≤ C := Real.rpow_nonneg hd.le _
  have hmajor : Integrable (fun z => C * TfcTf000.ballIndicator N L z) (lebesgue N) :=
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 L)).const_mul C
  apply hmajor.mono' (cutoffBallIntegrand_measurable N R delta x).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < R
  · have htriangle : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc
        _ = ‖x - (x - z)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hzL : z ∈ Metric.ball (0 : Space N) L := by
      simp only [Metric.mem_ball, dist_zero_right]
      dsimp only [L]
      linarith
    have hpower : ‖z‖ ^ (-(N : ℝ)) ≤ C :=
      Real.rpow_le_rpow_of_nonpos hd hz.1.le (neg_nonpos.mpr (Nat.cast_nonneg N))
    have hS : z ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = ‖z‖ ^ (-(N : ℝ)) :=
      indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      TfcTf000.ballIndicator, indicator_of_mem hzL, mul_one]
    exact hpower
  · have hb : 0 ≤ TfcTf000.ballIndicator N L z := by
      by_cases hzb : z ∈ Metric.ball (0 : Space N) L
      · simp only [TfcTf000.ballIndicator, indicator_of_mem hzb, zero_le_one]
      · simp only [TfcTf000.ballIndicator, indicator_of_notMem hzb, le_refl]
    have hS : z ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = 0 :=
      indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, norm_zero]
    exact mul_nonneg hC hb

/-- Binding to the literal source cutoff convolution, including the unchanged
open cutoff and actual translated ball indicator. -/
theorem cutoffBallIntegral_eq_literal (N : ℕ) (R delta : ℝ) (x : Space N) :
    cutoffBallIntegral N R delta x =
      ∫ z in {z : Space N | delta < ‖z‖},
        ‖z‖ ^ (-(N : ℝ)) * TfcTf000.ballIndicator N R (x - z) ∂lebesgue N := by
  rw [cutoffBallIntegral, ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hd : delta < ‖z‖ <;> by_cases hb : ‖x - z‖ < R <;>
    simp [cutoffBallIntegral, cutoffBallIntegrand, TfcTf000.ballIndicator,
      Metric.mem_ball, dist_zero_right, hd, hb]

private theorem integral_radial_weight (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

/-- The paid polar pullback is integrated in the angular-first order needed
for the actual nonradial translated cutoff row. -/
theorem integral_eq_angular_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ z, f z ∂lebesgue N) =
      ∫ theta : UnitSphere N,
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f (r • theta.1)) ∂angularMeasure N := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ z, f z ∂lebesgue N) =
        ∫ z : ({(0 : Space N)}ᶜ : Set (Space N)), f z
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, finrank_euclideanSpace_fin] using h
    _ = ∫ theta : UnitSphere N, (∫ r : Ioi (0 : ℝ),
          f (r.1 • theta.1) ∂Measure.volumeIoiPow (N - 1)) ∂angularMeasure N := by
      simpa only [polarIntegrand_apply] using integral_prod (polarIntegrand N f) hprod
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun theta =>
        integral_radial_weight (N - 1) (fun r => f (r • theta.1))

theorem cutoffBall_radial_row {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) (theta : UnitSphere N) :
    (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1)) =
      Real.log (backwardRayDistance R x theta) - Real.log delta := by
  let d := backwardRayDistance R x theta
  have hdpos : 0 < d := backwardRayDistance_pos hR hx theta
  have hdd : delta < d := backwardRayDistance_gt_clearance hR hx theta hd.le hdx
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1) =
        (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r
      have hrpos : 0 < r := hr
      have hn := norm_positive_smul_sphere theta hrpos
      have hball := norm_sub_smul_lt_radius_iff hR hx theta hrpos.le
      by_cases hcut : r ∈ Ioo delta d
      · have hδ : delta < ‖r • theta.1‖ := by rw [hn]; exact hcut.1
        have hB : ‖x - r • theta.1‖ < R := hball.mpr hcut.2
        have hS : r • theta.1 ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hδ, hB⟩
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) =
            ‖r • theta.1‖ ^ (-(N : ℝ)) :=
          indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        rw [hc, hn, indicator_of_mem hcut]
        rw [← Real.rpow_natCast, Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
        convert Real.rpow_neg_one r using 1 <;> ring
      · have hnot : ¬(delta < ‖r • theta.1‖ ∧ ‖x - r • theta.1‖ < R) := by
          intro h
          apply hcut
          exact ⟨by simpa only [hn] using h.1, hball.mp h.2⟩
        have hS : r • theta.1 ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hnot
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) = 0 :=
          indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        simp only [hc, indicator_of_notMem hcut, mul_zero]
    _ = ∫ r in Ioo delta d, r⁻¹ := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hsub : Ioo delta d ⊆ Ioi (0 : ℝ) := fun r hr => hd.trans hr.1
      rw [inter_eq_right.mpr hsub]
    _ = Real.log (d / delta) := by
      have h := integral_inv_of_pos hd hdpos
      rw [intervalIntegral.integral_of_le hdd.le, integral_Ioc_eq_integral_Ioo] at h
      exact h
    _ = _ := Real.log_div hdpos.ne' hd.ne'

/-- Exact actual cutoff row, obtained only after its whole-space integrability,
the actual polar map and radial log integral have been paid. -/
theorem cutoffBallIntegral_exact {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    cutoffBallIntegral N R delta x =
      sphereCoefficient N * (Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 - Real.log delta) := by
  rw [cutoffBallIntegral, integral_eq_angular_polar hN (cutoffBallIntegrand_integrable hd x)]
  calc
    _ = ∫ theta : UnitSphere N,
        (Real.log (backwardRayDistance R x theta) - Real.log delta) ∂angularMeasure N :=
      integral_congr_ae (Eventually.of_forall (cutoffBall_radial_row hN hR hd hx hdx))
    _ = _ := by
      rw [integral_sub (backwardRayLog_integrable hR hx) (integrable_const _),
        integral_const, smul_eq_mul, backwardRayLog_average hN hR hx,
        angularMeasure_mass_allN hN]
      ring

/-- The source's actual finite-part convolution has the explicit all-N
interior log value, already constant for every sufficiently small cutoff. -/
theorem ballFinitePart_interior {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    ballFinitePart N R delta x = firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hB : x ∈ Metric.ball (0 : Space N) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  simp only [ballFinitePart, TfcTf000.ballIndicator, indicator_of_mem hB, mul_one,
    cutoffBallIntegral_exact hN hR hd hx hdx, one_div, Real.log_inv]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCutoffForm
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual cutoff pair and the original critical quadratic form

F040, original (6.1)-(6.2). The literal bare cutoff kernel is bounded when
delta>0; its mixed L1 product integrability is proved. Actual polar ball
integration gives its near mass omega*log(1/delta). Correlation Fubini and
the already proved translation-error identity give the exact renormalized
cutoff energy. Genuine DCT, paid by the trial's actual linear modulus,
then identifies its full-real right limit with the original criticalForm.
This supplies the cutoff/finite-part consumer needed for the concrete
positive pairing. No critical-form representation is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def criticalCutoffKernel (N : ℕ) (delta : ℝ) : Profile N :=
  {z : Space N | delta < ‖z‖}.indicator (fun z => ‖z‖ ^ (-(N : ℝ)))

def cutoffNearKernel (N : ℕ) (delta : ℝ) : Profile N :=
  {z : Space N | delta < ‖z‖}.indicator (criticalNearKernel N 0)

def cutoffNearTranslationIntegral {N : ℕ} (delta : ℝ) (rho : Profile N) : ℝ :=
  ∫ z, {z : Space N | delta < ‖z‖}.indicator
    (fun z => criticalNearKernel N 0 z * translationError rho z) z ∂lebesgue N

def renormalizedCutoffEnergy {N : ℕ} (delta : ℝ) (rho : Profile N) : ℝ :=
  firstCoefficient N * massL2 rho +
    (pairEnergy (criticalCutoffKernel N delta) rho rho -
      sphereCoefficient N * Real.log (1 / delta) * massL2 rho) / sphereCoefficient N

theorem criticalCutoffKernel_measurable (N : ℕ) (delta : ℝ) :
    Measurable (criticalCutoffKernel N delta) :=
  (measurable_norm.pow_const _).indicator (measurableSet_lt measurable_const measurable_norm)

theorem criticalCutoffKernel_even (N : ℕ) (delta : ℝ) (z : Space N) :
    criticalCutoffKernel N delta (-z) = criticalCutoffKernel N delta z := by
  by_cases hz : delta < ‖z‖ <;> simp [criticalCutoffKernel, norm_neg, hz]

theorem criticalCutoffKernel_abs_le {N : ℕ} {delta : ℝ} (hd : 0 < delta) (z : Space N) :
    ‖criticalCutoffKernel N delta z‖ ≤ delta ^ (-(N : ℝ)) := by
  by_cases hz : z ∈ {z : Space N | delta < ‖z‖}
  · have hn : delta < ‖z‖ := hz
    have hp := Real.rpow_le_rpow_of_nonpos hd hn.le (neg_nonpos.mpr (Nat.cast_nonneg N))
    simpa only [criticalCutoffKernel, indicator_of_mem hz, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using hp
  · simp only [criticalCutoffKernel, indicator_of_notMem hz, norm_zero]
    exact Real.rpow_nonneg hd.le _

/-- Actual bounded-kernel mixed L1 integrability, with no target finiteness
oracle. The product majorant is the literal product of two integrable norms. -/
theorem mixed_pairIntegrable_L1_bounded {N : ℕ} {K f g : Profile N} {C : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N))
    (hbound : ∀ z, ‖K z‖ ≤ C) :
    Integrable (pairIntegrand K f g) ((lebesgue N).prod (lebesgue N)) := by
  have hmajor := (hf1.norm.mul_prod hg1.norm).const_mul C
  have hmeas : Measurable (pairIntegrand K f g) :=
    ((hf.comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))).mul
      (hg.comp measurable_snd)
  apply hmajor.mono' hmeas.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖f z.1 * K (z.1 - z.2) * g z.2‖ ≤ C * (‖f z.1‖ * ‖g z.2‖)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖f z.1‖ * C * ‖g z.2‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound (z.1 - z.2)) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem cutoff_pair_integrable {N : ℕ} {delta : ℝ} (hd : 0 < delta)
    {f g : Profile N} (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N)) :
    Integrable (pairIntegrand (criticalCutoffKernel N delta) f g)
      ((lebesgue N).prod (lebesgue N)) :=
  mixed_pairIntegrable_L1_bounded (criticalCutoffKernel_measurable N delta) hf hg hf1 hg1
    (criticalCutoffKernel_abs_le hd)

theorem cutoffNearKernel_eq_ballCutoff (N : ℕ) (delta : ℝ) :
    cutoffNearKernel N delta = cutoffBallIntegrand N 1 delta (0 : Space N) := by
  funext z
  by_cases hd : delta < ‖z‖ <;> by_cases hB : ‖z‖ < 1 <;>
    simp [cutoffNearKernel, criticalNearKernel, cutoffBallIntegrand,
      Metric.mem_ball, dist_zero_right, zero_sub, norm_neg, hd, hB]

theorem cutoffNearKernel_integrable {N : ℕ} {delta : ℝ} (hd : 0 < delta) :
    Integrable (cutoffNearKernel N delta) (lebesgue N) := by
  rw [cutoffNearKernel_eq_ballCutoff]
  exact cutoffBallIntegrand_integrable hd 0

theorem cutoffNearKernel_integral {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hd1 : delta < 1) :
    (∫ z, cutoffNearKernel N delta z ∂lebesgue N) = sphereCoefficient N * Real.log (1 / delta) := by
  rw [cutoffNearKernel_eq_ballCutoff]
  change cutoffBallIntegral N 1 delta 0 = _
  have hx : ‖(0 : Space N)‖ < (1 : ℝ) := by simp only [norm_zero]; norm_num
  have hclear : delta < 1 - ‖(0 : Space N)‖ := by simpa only [norm_zero, sub_zero] using hd1
  rw [cutoffBallIntegral_exact hN (by norm_num : (0 : ℝ) < 1) hd hx hclear]
  simp only [one_pow, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    Real.log_one, zero_div, zero_sub, one_div, Real.log_inv]

theorem criticalCutoffKernel_split {N : ℕ} {delta : ℝ} (hd1 : delta < 1) :
    criticalCutoffKernel N delta = cutoffNearKernel N delta + criticalFarKernel N 0 := by
  funext z
  by_cases hB : ‖z‖ < 1
  · by_cases hd : delta < ‖z‖ <;>
      simp [criticalCutoffKernel, cutoffNearKernel, criticalNearKernel, criticalFarKernel,
        Metric.mem_ball, dist_zero_right, hB, hd]
  · have hd : delta < ‖z‖ := hd1.trans_le (le_of_not_gt hB)
    simp [criticalCutoffKernel, cutoffNearKernel, criticalNearKernel, criticalFarKernel,
      Metric.mem_ball, dist_zero_right, hB, hd]

theorem cutoffNear_product_eq_indicator {N : ℕ} (delta : ℝ) (rho : Profile N) :
    (fun z => cutoffNearKernel N delta z * translationError rho z) =
      {z : Space N | delta < ‖z‖}.indicator
        (fun z => criticalNearKernel N 0 z * translationError rho z) := by
  funext z
  by_cases hz : z ∈ {z : Space N | delta < ‖z‖}
  · simp only [cutoffNearKernel, indicator_of_mem hz]
  · simp only [cutoffNearKernel, indicator_of_notMem hz, zero_mul]

theorem cutoffNear_translation_integrable {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    {C : ℝ} (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) (delta : ℝ) :
    Integrable (fun z => {z : Space N | delta < ‖z‖}.indicator
      (fun z => criticalNearKernel N 0 z * translationError rho z) z) (lebesgue N) :=
  (fixedTrial_zero_near_integrable hN hrho h2 hlinear).indicator
    (measurableSet_lt measurable_const measurable_norm)

/-- Genuine full-real positive-cutoff DCT; the actual modulus pays the
singular bound, rather than assuming the finite near energy or its limit. -/
theorem cutoffNearTranslationIntegral_tendsto {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    {C : ℝ} (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun delta : ℝ => cutoffNearTranslationIntegral delta rho) (𝓝[>] (0 : ℝ))
      (𝓝 (nearTranslationIntegral 0 rho)) := by
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hI : Integrable f (lebesgue N) := fixedTrial_zero_near_integrable hN hrho h2 hlinear
  have hm : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)
  have hmeas : ∀ᶠ delta in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      ({z : Space N | delta < ‖z‖}.indicator f) (lebesgue N) :=
    Eventually.of_forall fun delta =>
      (hm.indicator (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
  have hbound : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖{z : Space N | delta < ‖z‖}.indicator f z‖ ≤ f z := by
    apply Eventually.of_forall
    intro delta
    exact Eventually.of_forall fun z => by
      have hf : 0 ≤ f z := criticalNearIntegrand_nonneg 0 rho z
      by_cases hz : z ∈ {z : Space N | delta < ‖z‖}
      · simp only [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg hf, le_refl]
      · simpa only [indicator_of_notMem hz, norm_zero] using hf
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun delta : ℝ => {z : Space N | delta < ‖z‖}.indicator f z)
      (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z = 0
    · subst z
      have he := translationError_eq h2 (0 : Space N)
      rw [correlation_zero] at he
      have hzero : translationError rho (0 : Space N) = 0 := by linarith
      have hf0 : f 0 = 0 := by simp only [f, hzero, mul_zero]
      simp only [hf0]
      have hfun : (fun delta : ℝ => {z : Space N | delta < ‖z‖}.indicator f (0 : Space N)) =
          fun _delta : ℝ => (0 : ℝ) := by
        funext delta
        by_cases h : (0 : Space N) ∈ {z : Space N | delta < ‖z‖}
        · simp only [indicator_of_mem h, hf0]
        · simp only [indicator_of_notMem h]
      rw [hfun]
      exact tendsto_const_nhds
    · have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < ‖z‖ :=
        (gt_mem_nhds (norm_pos_iff.mpr hz)).filter_mono nhdsWithin_le_nhds
      apply (tendsto_const_nhds : Tendsto (fun _delta : ℝ => f z)
        (𝓝[>] (0 : ℝ)) (𝓝 (f z))).congr'
      filter_upwards [hsmall] with delta hd
      have h : z ∈ {z : Space N | delta < ‖z‖} := hd
      simp only [indicator_of_mem h]
  exact tendsto_integral_filter_of_dominated_convergence f hmeas hbound hI hpoint

theorem renormalizedCutoffEnergy_identity {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hd1 : delta < 1) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    renormalizedCutoffEnergy delta rho =
      firstCoefficient N * massL2 rho - cutoffNearTranslationIntegral delta rho / (2 * sphereCoefficient N) +
        farCorrelationIntegral 0 rho / sphereCoefficient N := by
  have hK := cutoffNearKernel_integrable (N := N) hd
  have hnear := weighted_correlation_integrable (pairIntegrable_L2_L1 h2 hK)
  have hfar := weighted_correlation_integrable
    (pairIntegrable_L1_bounded h1 (criticalFarKernel_measurable N 0) zero_le_one
      (criticalFarKernel_abs_le_one (Nat.cast_nonneg N)))
  have hE := cutoffNear_translation_integrable hN hrho h2 hlinear delta
  have hraw : (∫ z, cutoffNearKernel N delta z * correlation rho z ∂lebesgue N) =
      sphereCoefficient N * Real.log (1 / delta) * massL2 rho - cutoffNearTranslationIntegral delta rho / 2 := by
    calc
      _ = ∫ z, massL2 rho * cutoffNearKernel N delta z -
          ({z : Space N | delta < ‖z‖}.indicator
            (fun z => criticalNearKernel N 0 z * translationError rho z) z) / 2 ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change cutoffNearKernel N delta z * correlation rho z =
            massL2 rho * cutoffNearKernel N delta z -
              ({z : Space N | delta < ‖z‖}.indicator
                (fun z => criticalNearKernel N 0 z * translationError rho z) z) / 2
          have he := congrFun (cutoffNear_product_eq_indicator delta rho) z
          change cutoffNearKernel N delta z * translationError rho z =
            {z : Space N | delta < ‖z‖}.indicator
              (fun z => criticalNearKernel N 0 z * translationError rho z) z at he
          rw [← he, correlation_eq_error h2 z]
          ring
      _ = _ := by
        rw [integral_sub (hK.const_mul (massL2 rho)) (hE.div_const 2),
          integral_const_mul, integral_div, cutoffNearKernel_integral hN hd hd1]
        dsimp only [cutoffNearTranslationIntegral]
        ring
  have hpair : pairEnergy (criticalCutoffKernel N delta) rho rho =
      (∫ z, cutoffNearKernel N delta z * correlation rho z ∂lebesgue N) + farCorrelationIntegral 0 rho := by
    rw [pairEnergy_eq_correlation (cutoff_pair_integrable hd hrho hrho h1 h1)]
    change _ = (∫ z, cutoffNearKernel N delta z * correlation rho z ∂lebesgue N) +
      (∫ z, criticalFarKernel N 0 z * correlation rho z ∂lebesgue N)
    rw [← integral_add hnear hfar]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change criticalCutoffKernel N delta z * correlation rho z =
        cutoffNearKernel N delta z * correlation rho z + criticalFarKernel N 0 z * correlation rho z
      rw [congrFun (criticalCutoffKernel_split hd1) z]
      simp only [Pi.add_apply]
      ring
  dsimp only [renormalizedCutoffEnergy]
  rw [hpair, hraw]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

/-- The actual renormalized cutoff double integrals have the original
criticalForm as their genuine full-real right limit. -/
theorem renormalizedCutoffEnergy_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun delta : ℝ => renormalizedCutoffEnergy delta rho) (𝓝[>] (0 : ℝ))
      (𝓝 (criticalForm rho)) := by
  have hn := cutoffNearTranslationIntegral_tendsto hN hrho h2 hlinear
  have hlim := ((tendsto_const_nhds : Tendsto (fun _delta : ℝ => firstCoefficient N * massL2 rho)
    (𝓝[>] (0 : ℝ)) (𝓝 (firstCoefficient N * massL2 rho))).sub
      (hn.div_const (2 * sphereCoefficient N))).add_const (farCorrelationIntegral 0 rho / sphereCoefficient N)
  change Tendsto (fun delta : ℝ => firstCoefficient N * massL2 rho -
    cutoffNearTranslationIntegral delta rho / (2 * sphereCoefficient N) +
      farCorrelationIntegral 0 rho / sphereCoefficient N) (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) at hlim
  apply hlim.congr'
  have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hd1
  exact (renormalizedCutoffEnergy_identity hN hd hd1 hrho h2 h1 hlinear).symm

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroTrialPairing
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Strictly positive actual finite-part pairing of the concrete trial

F040, original (6.3)-(6.5), with the approved separated-indicator adaptation.
The actual logarithmic ball row is bounded on the trial's compact interior
support, and all three product integrals are proved finite. The normalized
inner-ball average is greater than the normalized outer-annulus average.
This gives a strictly positive actual signed pairing, in every N>=1.
The equality of this pairing with the critical quadratic form's cross term
remains the following cutoff/Fubini consumer; it is not assumed here.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.AlphaZero

def ballLogValue (N : ℕ) (x : Space N) : ℝ :=
  firstCoefficient N + Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2

def ballLogInteriorBound (N : ℕ) : ℝ :=
  |firstCoefficient N| + |Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)| +
    |Real.log (unitRadius N ^ 2)| + 1

def interiorSignedPairing (N : ℕ) : ℝ :=
  ∫ x, interiorPerturbation N x * ballLogValue N x ∂lebesgue N

theorem ballLogValue_measurable (N : ℕ) : Measurable (ballLogValue N) :=
  measurable_const.add
    ((measurable_const.sub (measurable_norm.pow_const (2 : ℕ))).log.div_const 2)

theorem ballLogInteriorBound_nonneg (N : ℕ) : 0 ≤ ballLogInteriorBound N := by
  dsimp only [ballLogInteriorBound]
  positivity

/-- The actual row is uniformly bounded only on the fixed interior support.
No global bound on the logarithm at the sphere is asserted. -/
theorem ballLogValue_abs_le_on_interior {N : ℕ} {x : Space N}
    (hx : ‖x‖ ≤ (3 / 4 : ℝ) * unitRadius N) :
    |ballLogValue N x| ≤ ballLogInteriorBound N := by
  have hR := unitRadius_pos N
  have hlow : (0 : ℝ) < (7 / 16 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (7 / 16 : ℝ) * unitRadius N ^ 2 ≤ unitRadius N ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have hupper : unitRadius N ^ 2 - ‖x‖ ^ 2 ≤ unitRadius N ^ 2 := by nlinarith
  have hloglow := Real.log_le_log hlow hgap
  have hlogup := Real.log_le_log (hlow.trans_le hgap) hupper
  have hlogabs : |Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2)| ≤
      |Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)| + |Real.log (unitRadius N ^ 2)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)),
        abs_nonneg (Real.log (unitRadius N ^ 2))]
    · linarith [le_abs_self (Real.log (unitRadius N ^ 2)),
        abs_nonneg (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2))]
  have hsum := abs_add_le (firstCoefficient N) (Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  change |firstCoefficient N + Real.log (unitRadius N ^ 2 - ‖x‖ ^ 2) / 2| ≤ _
  dsimp only [ballLogInteriorBound]
  linarith [abs_nonneg (Real.log ((7 / 16 : ℝ) * unitRadius N ^ 2)),
    abs_nonneg (Real.log (unitRadius N ^ 2))]

theorem scaledBall_log_integrable {N : ℕ} {k : ℝ} (hk : k ≤ 3 / 4) :
    Integrable (fun x => scaledBall N k x * ballLogValue N x) (lebesgue N) := by
  have hmajor := (scaledBall_integrable N k).norm.const_mul (ballLogInteriorBound N)
  apply hmajor.mono'
    ((scaledBall_measurable N k).mul (ballLogValue_measurable N)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖scaledBall N k x * ballLogValue N x‖ ≤
    ballLogInteriorBound N * ‖scaledBall N k x‖
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · have hn : ‖x‖ < k * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinside : ‖x‖ ≤ (3 / 4 : ℝ) * unitRadius N :=
      hn.le.trans (mul_le_mul_of_nonneg_right hk (unitRadius_pos N).le)
    have hb : scaledBall N k x = 1 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    simpa only [hb, one_mul, norm_one, mul_one, Real.norm_eq_abs] using
      ballLogValue_abs_le_on_interior hinside
  · have hb : scaledBall N k x = 0 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [hb, zero_mul, norm_zero, mul_zero, le_refl]

theorem interiorPerturbation_log_integrable (N : ℕ) :
    Integrable (fun x => interiorPerturbation N x * ballLogValue N x) (lebesgue N) := by
  have hmajor := (interiorPerturbation_integrable N).norm.const_mul (ballLogInteriorBound N)
  apply hmajor.mono'
    ((interiorPerturbation_measurable N).mul (ballLogValue_measurable N)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖interiorPerturbation N x * ballLogValue N x‖ ≤
    ballLogInteriorBound N * ‖interiorPerturbation N x‖
  by_cases hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖
  · simp only [interiorPerturbation_support hx, zero_mul, norm_zero, mul_zero, le_refl]
  · have hlog := ballLogValue_abs_le_on_interior (le_of_lt (lt_of_not_ge hx))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog (abs_nonneg (interiorPerturbation N x))

theorem innerBall_log_lower {N : ℕ} {x : Space N}
    (hx : ‖x‖ < (1 / 4 : ℝ) * unitRadius N) :
    firstCoefficient N + Real.log ((15 / 16 : ℝ) * unitRadius N ^ 2) / 2 ≤ ballLogValue N x := by
  have hR := unitRadius_pos N
  have hp : (0 : ℝ) < (15 / 16 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (15 / 16 : ℝ) * unitRadius N ^ 2 ≤ unitRadius N ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  have hl := Real.log_le_log hp hgap
  dsimp only [ballLogValue]
  linarith

theorem outerAnnulus_log_upper {N : ℕ} {x : Space N}
    (hlo : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖)
    (hhi : ‖x‖ < (3 / 4 : ℝ) * unitRadius N) :
    ballLogValue N x ≤ firstCoefficient N + Real.log ((3 / 4 : ℝ) * unitRadius N ^ 2) / 2 := by
  have hR := unitRadius_pos N
  have hgap : 0 < unitRadius N ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hup : unitRadius N ^ 2 - ‖x‖ ^ 2 ≤ (3 / 4 : ℝ) * unitRadius N ^ 2 := by
    nlinarith [norm_nonneg x]
  have hl := Real.log_le_log hgap hup
  dsimp only [ballLogValue]
  linarith

theorem outerAnnulus_nonnegative (N : ℕ) (x : Space N) :
    0 ≤ scaledBall N (3 / 4) x - scaledBall N (1 / 2) x := by
  have hR := unitRadius_pos N
  by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
  · have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using h2
    have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem h2, indicator_of_mem h3,
      sub_self, le_refl]
  · have hz : scaledBall N (1 / 2) x = 0 := by
      simpa only [scaledBall, TfcTf000.ballIndicator] using
        (indicator_of_notMem h2 (fun _ : Space N => (1 : ℝ)))
    rw [hz, sub_zero]
    exact (scaledBall_bounds N (3 / 4) x).1

theorem interiorSignedPairing_eq_averages (N : ℕ) :
    interiorSignedPairing N =
      (∫ x, scaledBall N (1 / 4) x * ballLogValue N x ∂lebesgue N) / innerTrialMass N -
      (∫ x, (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x
        ∂lebesgue N) / outerTrialMass N := by
  have hi := scaledBall_log_integrable (N := N) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have ho : Integrable (fun x => (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) *
      ballLogValue N x) (lebesgue N) := by
    apply ((scaledBall_log_integrable (N := N) (le_refl (3 / 4 : ℝ))).sub
      (scaledBall_log_integrable (N := N) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have heq : (fun x => interiorPerturbation N x * ballLogValue N x) =
      fun x => 1 / innerTrialMass N * (scaledBall N (1 / 4) x * ballLogValue N x) -
        1 / outerTrialMass N * ((scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x) := by
    funext x
    simp only [interiorPerturbation, Pi.sub_apply, P2Mass.amplitude]
    ring
  unfold interiorSignedPairing
  rw [heq, integral_sub (hi.const_mul _) (ho.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The signed pairing of the ACTUAL mean-zero trial with the ACTUAL ball
logarithmic row is strictly positive; no positive cross-term is a premise. -/
theorem interiorSignedPairing_pos {N : ℕ} (hN : 1 ≤ N) : 0 < interiorSignedPairing N := by
  let Li := firstCoefficient N + Real.log ((15 / 16 : ℝ) * unitRadius N ^ 2) / 2
  let Lo := firstCoefficient N + Real.log ((3 / 4 : ℝ) * unitRadius N ^ 2) / 2
  have hi := scaledBall_log_integrable (N := N) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have ho : Integrable (fun x => (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) *
      ballLogValue N x) (lebesgue N) := by
    apply ((scaledBall_log_integrable (N := N) (le_refl (3 / 4 : ℝ))).sub
      (scaledBall_log_integrable (N := N) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have hinner := integral_mono_ae ((scaledBall_integrable N (1 / 4)).const_mul Li) hi
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball (0 : Space N) ((1 / 4 : ℝ) * unitRadius N)
      · have hn : ‖x‖ < (1 / 4 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx
        have hb : scaledBall N (1 / 4) x = 1 := by
          simpa only [scaledBall, TfcTf000.ballIndicator] using
            (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
        simpa only [hb, one_mul, mul_one, Li] using innerBall_log_lower hn
      · have hb : scaledBall N (1 / 4) x = 0 := by
          simpa only [scaledBall, TfcTf000.ballIndicator] using
            (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
        simp only [hb, zero_mul, mul_zero, le_refl])
  have houter := integral_mono_ae ho
    (((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul Lo)
    (Eventually.of_forall fun x => by
      have hR := unitRadius_pos N
      by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
      · have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using h2
        have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
          simp only [Metric.mem_ball, dist_zero_right]; linarith
        simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem h2, indicator_of_mem h3,
          Pi.sub_apply, sub_self, zero_mul, mul_zero, le_refl]
      · by_cases h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N)
        · have hn3 : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := by
            simpa only [Metric.mem_ball, dist_zero_right] using h3
          have hn2 : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖ := by
            simpa only [Metric.mem_ball, dist_zero_right, not_lt] using h2
          simpa only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem h2, indicator_of_mem h3,
            Pi.sub_apply, sub_zero, one_mul, mul_one, Lo] using outerAnnulus_log_upper hn2 hn3
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem h2, indicator_of_notMem h3,
            Pi.sub_apply, sub_self, zero_mul, mul_zero, le_refl])
  rw [integral_const_mul, scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4)] at hinner
  change Li * innerTrialMass N ≤ _ at hinner
  simp only [Pi.sub_apply] at houter
  rw [integral_const_mul, integral_sub (scaledBall_integrable N (3 / 4))
    (scaledBall_integrable N (1 / 2)), scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)] at houter
  change _ ≤ Lo * outerTrialMass N at houter
  have hI : Li ≤ (∫ x, scaledBall N (1 / 4) x * ballLogValue N x ∂lebesgue N) / innerTrialMass N :=
    (le_div_iff₀ (innerTrialMass_pos N)).mpr hinner
  have hO : (∫ x, (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) * ballLogValue N x
      ∂lebesgue N) / outerTrialMass N ≤ Lo :=
    (div_le_iff₀ (outerTrialMass_pos hN)).mpr houter
  have hR := unitRadius_pos N
  have hp : (0 : ℝ) < (3 / 4 : ℝ) * unitRadius N ^ 2 := by positivity
  have hgap : (3 / 4 : ℝ) * unitRadius N ^ 2 < (15 / 16 : ℝ) * unitRadius N ^ 2 := by nlinarith
  have hlog := Real.log_lt_log hp hgap
  have hstrict : Lo < Li := by dsimp only [Lo, Li]; linarith
  rw [interiorSignedPairing_eq_averages]
  linarith

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroTrialVariation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine critical-form variation of the actual interior trial

F040, original (6.2)-(6.5). Actual bounded cutoff product integrability
pays bilinearity and Fubini. Its mixed ball row is the actual finite-part
row, with zero mean canceling the cutoff constant. Taking the paid actual
cutoff limits proves the exact critical-form quadratic law and its true
derivative 2 times the strictly positive actual pairing. No cross-form,
variation or improvement is supplied as a target assumption.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

theorem pairEnergy_even_swap {N : ℕ} {K : Profile N}
    (hK : ∀ z, K (-z) = K z) (f g : Profile N) : pairEnergy K g f = pairEnergy K f g := by
  unfold pairEnergy
  calc
    _ = ∫ z, pairIntegrand K f g z.swap ∂(lebesgue N).prod (lebesgue N) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change g z.1 * K (z.1 - z.2) * f z.2 = f z.2 * K (z.2 - z.1) * g z.1
        have he : z.2 - z.1 = -(z.1 - z.2) := by abel
        rw [he, hK]
        ring
    _ = _ := integral_prod_swap _

theorem cutoff_pairEnergy_quadratic {N : ℕ} {delta : ℝ} (hd : 0 < delta)
    {f g : Profile N} (hf : Measurable f) (hg : Measurable g)
    (hf1 : Integrable f (lebesgue N)) (hg1 : Integrable g (lebesgue N)) (t : ℝ) :
    pairEnergy (criticalCutoffKernel N delta) (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) =
      pairEnergy (criticalCutoffKernel N delta) f f +
        2 * t * pairEnergy (criticalCutoffKernel N delta) f g +
        t ^ 2 * pairEnergy (criticalCutoffKernel N delta) g g := by
  let K := criticalCutoffKernel N delta
  have hff := cutoff_pair_integrable hd hf hf hf1 hf1
  have hfg := cutoff_pair_integrable hd hf hg hf1 hg1
  have hgf := cutoff_pair_integrable hd hg hf hg1 hf1
  have hgg := cutoff_pair_integrable hd hg hg hg1 hg1
  have hexp : pairIntegrand K (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) =
      fun z => pairIntegrand K f f z + t * pairIntegrand K f g z +
        t * pairIntegrand K g f z + t ^ 2 * pairIntegrand K g g z := by
    funext z
    simp only [pairIntegrand, Pi.add_apply, P2Mass.amplitude]
    ring
  change (∫ z, pairIntegrand K (f + P2Mass.amplitude t g) (f + P2Mass.amplitude t g) z
    ∂(lebesgue N).prod (lebesgue N)) = _
  have hsum1 : Integrable (fun z : Space N × Space N =>
      pairIntegrand K f f z + t * pairIntegrand K f g z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hff.add (hfg.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  have hsum2 : Integrable (fun z : Space N × Space N =>
      pairIntegrand K f f z + t * pairIntegrand K f g z + t * pairIntegrand K g f z)
      ((lebesgue N).prod (lebesgue N)) :=
    (hsum1.add (hgf.const_mul t)).congr (Eventually.of_forall fun _ => rfl)
  rw [hexp]
  change (∫ z, (pairIntegrand K f f z + t * pairIntegrand K f g z +
    t * pairIntegrand K g f z) + t ^ 2 * pairIntegrand K g g z
    ∂(lebesgue N).prod (lebesgue N)) = _
  rw [integral_add hsum2 (hgg.const_mul (t ^ 2)),
    integral_add hsum1 (hgf.const_mul t), integral_add hff (hfg.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change pairEnergy K f f + t * pairEnergy K f g + t * pairEnergy K g f + t ^ 2 * pairEnergy K g g = _
  dsimp only [K]
  rw [pairEnergy_even_swap (criticalCutoffKernel_even N delta) f g]
  ring

theorem massL2_add_amplitude_quadratic {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (t : ℝ) :
    massL2 (f + P2Mass.amplitude t g) = massL2 f +
      2 * t * (∫ x, f x * g x ∂lebesgue N) + t ^ 2 * massL2 g := by
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) (lebesgue N) :=
    (hf.integrable_mul hg).congr (Eventually.of_forall fun _ => rfl)
  calc
    _ = ∫ x, f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2 ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change |f x + t * g x| ^ 2 = f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2
        rw [sq_abs]
        ring
    _ = _ := by
      have hsum : Integrable (fun x : Space N => f x ^ 2 + (2 * t) * (f x * g x))
          (lebesgue N) :=
        (hff.add (hfg.const_mul (2 * t))).congr (Eventually.of_forall fun _ => rfl)
      rw [integral_add hsum (hgg.const_mul (t ^ 2)),
        integral_add hff (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul]
      simp only [massL2, sq_abs]

theorem ballTrial_mul_interiorPerturbation (N : ℕ) (x : Space N) :
    ballTrial N x * interiorPerturbation N x = interiorPerturbation N x := by
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    rw [hb, one_mul]
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hR := unitRadius_pos N
    have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
    rw [hh, mul_zero]

theorem perturbedBall_massL2_quadratic {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    massL2 (perturbedBall N t) = 1 + t ^ 2 * massL2 (interiorPerturbation N) := by
  have hcross : (∫ x, ballTrial N x * interiorPerturbation N x ∂lebesgue N) = 0 := by
    calc
      _ = ∫ x, interiorPerturbation N x ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall (ballTrial_mul_interiorPerturbation N))
      _ = 0 := interiorPerturbation_integral_zero hN
  have h := massL2_add_amplitude_quadratic (ballTrial_memLp N 2) (interiorPerturbation_memLp N 2) t
  simpa only [perturbedBall, hcross, ballTrial_massL2 hN, mul_zero, add_zero] using h

/-- Actual cutoff Fubini row after an actual reflection/translation change
of variables. The product finiteness is paid before changing integral order. -/
theorem cutoff_mixed_ball_row {N : ℕ} {delta : ℝ} (hd : 0 < delta) :
    pairEnergy (criticalCutoffKernel N delta) (interiorPerturbation N) (ballTrial N) =
      ∫ x, interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x ∂lebesgue N := by
  have hint := cutoff_pair_integrable hd (interiorPerturbation_measurable N) (ballTrial_measurable N)
    (interiorPerturbation_integrable N) (ballTrial_integrable N)
  have hrow (x : Space N) :
      (∫ y, criticalCutoffKernel N delta (x - y) * ballTrial N y ∂lebesgue N) =
        cutoffBallIntegral N (unitRadius N) delta x := by
    let F : Profile N := fun z => criticalCutoffKernel N delta z * ballTrial N (x - z)
    calc
      _ = ∫ y, F (x - y) ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change criticalCutoffKernel N delta (x - y) * ballTrial N y =
            criticalCutoffKernel N delta (x - y) * ballTrial N (x - (x - y))
          have he : x - (x - y) = y := by abel
          rw [he]
      _ = ∫ z, F z ∂lebesgue N := integral_sub_left_eq_self F (lebesgue N) x
      _ = _ := by
        unfold cutoffBallIntegral
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          by_cases hc : delta < ‖z‖ <;> by_cases hB : ‖x - z‖ < unitRadius N <;>
            simp [F, criticalCutoffKernel, cutoffBallIntegrand, ballTrial, TfcTf000.ballIndicator,
              Metric.mem_ball, dist_zero_right, hc, hB]
  unfold pairEnergy
  rw [integral_prod _ hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ y, interiorPerturbation N x * criticalCutoffKernel N delta (x - y) * ballTrial N y
      ∂lebesgue N) = interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x
    have heq : (fun y => interiorPerturbation N x * criticalCutoffKernel N delta (x - y) * ballTrial N y) =
        fun y => interiorPerturbation N x * (criticalCutoffKernel N delta (x - y) * ballTrial N y) := by
      funext y; ring
    rw [heq, integral_const_mul, hrow]

/-- The actual mean-zero trial cancels the cutoff logarithmic constant.
The mixed pair coefficient is exactly omega times the strictly positive
actual signed finite-part pairing for every sufficiently small cutoff. -/
theorem cutoff_mixed_ball_pairing {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hdR : delta < unitRadius N / 4) :
    pairEnergy (criticalCutoffKernel N delta) (ballTrial N) (interiorPerturbation N) =
      sphereCoefficient N * interiorSignedPairing N := by
  rw [← pairEnergy_even_swap (criticalCutoffKernel_even N delta), cutoff_mixed_ball_row hd]
  have heq : (fun x => interiorPerturbation N x * cutoffBallIntegral N (unitRadius N) delta x) =
      fun x => sphereCoefficient N * (interiorPerturbation N x * ballLogValue N x) -
        (sphereCoefficient N * (firstCoefficient N + Real.log delta)) * interiorPerturbation N x := by
    funext x
    by_cases hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖
    · simp only [interiorPerturbation_support hx, zero_mul, mul_zero, sub_zero]
    · have hR := unitRadius_pos N
      have hn : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := lt_of_not_ge hx
      have hin : ‖x‖ < unitRadius N := by linarith
      have hclear : delta < unitRadius N - ‖x‖ := by linarith
      rw [cutoffBallIntegral_exact hN hR hd hin hclear]
      dsimp only [ballLogValue]
      ring
  rw [heq, integral_sub ((interiorPerturbation_log_integrable N).const_mul _)
    ((interiorPerturbation_integrable N).const_mul _), integral_const_mul, integral_const_mul,
    interiorPerturbation_integral_zero hN, mul_zero, sub_zero]
  rfl

theorem perturbedBall_renormalizedCutoffEnergy_quadratic {N : ℕ} (hN : 1 ≤ N) {delta : ℝ}
    (hd : 0 < delta) (hdR : delta < unitRadius N / 4) (t : ℝ) :
    renormalizedCutoffEnergy delta (perturbedBall N t) =
      renormalizedCutoffEnergy delta (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * renormalizedCutoffEnergy delta (interiorPerturbation N) := by
  have hpair := cutoff_pairEnergy_quadratic hd (ballTrial_measurable N) (interiorPerturbation_measurable N)
    (ballTrial_integrable N) (interiorPerturbation_integrable N) t
  change pairEnergy (criticalCutoffKernel N delta) (perturbedBall N t) (perturbedBall N t) = _ at hpair
  rw [cutoff_mixed_ball_pairing hN hd hdR] at hpair
  dsimp only [renormalizedCutoffEnergy]
  rw [hpair, perturbedBall_massL2_quadratic hN t, ballTrial_massL2 hN]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

/-- Exact original quadratic critical-form variation of the concrete trial,
derived from ACTUAL cutoff integral limits and paid mixed Fubini. -/
theorem perturbedBall_criticalForm_quadratic {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    criticalForm (perturbedBall N t) = criticalForm (ballTrial N) +
      2 * t * interiorSignedPairing N + t ^ 2 * criticalForm (interiorPerturbation N) := by
  have hb := renormalizedCutoffEnergy_tendsto hN (ballTrial_measurable N)
    (ballTrial_memLp N 2) (ballTrial_integrable N) (ballTrial_translationError_linear hN)
  have hh := renormalizedCutoffEnergy_tendsto hN (interiorPerturbation_measurable N)
    (interiorPerturbation_memLp N 2) (interiorPerturbation_integrable N)
    (interiorPerturbation_translationError_linear hN)
  have ht := renormalizedCutoffEnergy_tendsto hN (perturbedBall_measurable N t)
    (perturbedBall_memLp N t 2) (perturbedBall_integrable N t) (perturbedBall_translationError_linear hN t)
  have hright := (hb.add_const (2 * t * interiorSignedPairing N)).add (hh.const_mul (t ^ 2))
  have hsame : Tendsto (fun delta : ℝ => renormalizedCutoffEnergy delta (perturbedBall N t))
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * criticalForm (interiorPerturbation N))) := by
    apply hright.congr'
    have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < unitRadius N / 4 :=
      (gt_mem_nhds (div_pos (unitRadius_pos N) (by norm_num : (0 : ℝ) < 4))).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hdR
    exact (perturbedBall_renormalizedCutoffEnergy_quadratic hN hd hdR t).symm
  exact tendsto_nhds_unique ht hsame

/-- A genuine derivative of the ACTUAL original critical quadratic form.
Its positivity is supplied by the paid actual signed pairing, not assumed. -/
theorem perturbedBall_criticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => criticalForm (perturbedBall N t)) (2 * interiorSignedPairing N) 0 := by
  have heq : (fun t : ℝ => criticalForm (perturbedBall N t)) =
      fun t => criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
        t ^ 2 * criticalForm (interiorPerturbation N) :=
    funext (perturbedBall_criticalForm_quadratic hN)
  rw [heq]
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (interiorSignedPairing N)
  have hquad := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (criticalForm (interiorPerturbation N))
  have h := (hlin.const_add (criticalForm (ballTrial N))).add hquad
  change HasDerivAt (fun t : ℝ => criticalForm (ballTrial N) + 2 * t * interiorSignedPairing N +
    t ^ 2 * criticalForm (interiorPerturbation N)) _ 0 at h
  convert h using 1 <;> norm_num

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroTrialRestoring
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-power moments of the separated indicator trial

F040, original Section 6, using the approved concrete indicator adaptation.
The integral moment is computed from the actual nested ball pieces for
every positive exponent, including m=2/p<1. This is a scalar identity on
finite supports, not differentiation in a quasi-Banach space. Its genuine
derivative at t=0 is zero because both pieces have unit signed mass.
The source root and critical L2p moments consume this exact integral formula.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialMomentCurve (N : ℕ) (m t : ℝ) : ℝ :=
  1 + innerTrialMass N * (|1 + t / innerTrialMass N| ^ m - 1) +
    outerTrialMass N * (|1 - t / outerTrialMass N| ^ m - 1)

/-- A literal pointwise partition of the actual trial density. The exterior
is zero, and every positive exponent of zero is treated explicitly. -/
theorem perturbedBall_power_identity {N : ℕ} {m : ℝ} (hm : 0 < m) (t : ℝ) :
    absPow (N := N) m (perturbedBall N t) =
      ballTrial N +
        P2Mass.amplitude (|1 + t / innerTrialMass N| ^ m - 1) (scaledBall N (1 / 4)) +
        P2Mass.amplitude (|1 - t / outerTrialMass N| ^ m - 1)
          (scaledBall N (3 / 4) - scaledBall N (1 / 2)) := by
  funext x
  have hR := unitRadius_pos N
  have scaled_mem (k : ℝ) (hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)) :
      scaledBall N k x = 1 := by
    simpa only [scaledBall, TfcTf000.ballIndicator] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  have scaled_not_mem (k : ℝ) (hx : x ∉ Metric.ball (0 : Space N) (k * unitRadius N)) :
      scaledBall N k x = 0 := by
    simpa only [scaledBall, TfcTf000.ballIndicator] using
      (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
  have ball_mem (hx : x ∈ Metric.ball (0 : Space N) (unitRadius N)) :
      ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  have ball_not_mem (hx : x ∉ Metric.ball (0 : Space N) (unitRadius N)) :
      ballTrial N x = 0 := by
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
  by_cases h1 : x ∈ Metric.ball (0 : Space N) ((1 / 4 : ℝ) * unitRadius N)
  · have hx1 : ‖x‖ < (1 / 4 : ℝ) * unitRadius N := by
      simpa only [Metric.mem_ball, dist_zero_right] using h1
    have h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hB : x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
      P2Mass.amplitude]
    rw [scaled_mem (1 / 4) h1, scaled_mem (1 / 2) h2, scaled_mem (3 / 4) h3, ball_mem hB]
    simp only [sub_self, mul_zero, sub_zero, mul_one, one_mul, add_zero, one_div, div_eq_mul_inv]
    ring
  · by_cases h3 : x ∈ Metric.ball (0 : Space N) ((3 / 4 : ℝ) * unitRadius N)
    · have hx3 : ‖x‖ < (3 / 4 : ℝ) * unitRadius N := by
        simpa only [Metric.mem_ball, dist_zero_right] using h3
      have hB : x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
        simp only [Metric.mem_ball, dist_zero_right]; linarith
      by_cases h2 : x ∈ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N)
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_mem _ h2, scaled_mem _ h3, ball_mem hB,
          sub_self, mul_zero, zero_sub, neg_zero, add_zero, abs_one, Real.one_rpow]
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude]
        rw [scaled_not_mem (1 / 4) h1, scaled_not_mem (1 / 2) h2, scaled_mem (3 / 4) h3, ball_mem hB]
        simp only [mul_zero, zero_sub, sub_zero, mul_one, one_mul, add_zero, one_div, div_eq_mul_inv]
        have heq : 1 + t * -(outerTrialMass N)⁻¹ = 1 - t * (outerTrialMass N)⁻¹ := by ring
        rw [heq]
        ring
    · have h2 : x ∉ Metric.ball (0 : Space N) ((1 / 2 : ℝ) * unitRadius N) := by
        intro hx2
        have hn : ‖x‖ < (1 / 2 : ℝ) * unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx2
        apply h3
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      by_cases hB : x ∈ Metric.ball (0 : Space N) (unitRadius N)
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_not_mem _ h2, scaled_not_mem _ h3,
          ball_mem hB, sub_self, mul_zero, sub_zero, add_zero, abs_one, Real.one_rpow]
      · simp only [absPow, perturbedBall, interiorPerturbation, Pi.add_apply, Pi.sub_apply,
          P2Mass.amplitude, scaled_not_mem _ h1, scaled_not_mem _ h2, scaled_not_mem _ h3,
          ball_not_mem hB, sub_self, mul_zero, sub_zero, add_zero, abs_zero,
          Real.zero_rpow hm.ne']

theorem perturbedBall_power_integrable {N : ℕ} {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Integrable (absPow (N := N) m (perturbedBall N t)) (lebesgue N) := by
  rw [perturbedBall_power_identity hm t]
  exact ((ballTrial_integrable N).add
    ((scaledBall_integrable N (1 / 4)).const_mul _)).add
      (((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul _)

/-- The source moment is an actual finite integral, computed rather than
provided as a Taylor or convergence assumption. -/
theorem perturbedBall_localLq_eq_curve {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) (t : ℝ) :
    localLq m (perturbedBall N t) = trialMomentCurve N m t := by
  change (∫ x, absPow m (perturbedBall N t) x ∂lebesgue N) = _
  rw [perturbedBall_power_identity hm t]
  let ai := |1 + t / innerTrialMass N| ^ m - 1
  let ao := |1 - t / outerTrialMass N| ^ m - 1
  have hi : Integrable (P2Mass.amplitude ai (scaledBall N (1 / 4))) (lebesgue N) :=
    (scaledBall_integrable N (1 / 4)).const_mul ai
  have ho : Integrable (P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)))
      (lebesgue N) :=
    ((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul ao
  change (∫ x, (ballTrial N + P2Mass.amplitude ai (scaledBall N (1 / 4)) +
    P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2))) x ∂lebesgue N) = _
  change (∫ x, (ballTrial N + P2Mass.amplitude ai (scaledBall N (1 / 4))) x +
    P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)) x ∂lebesgue N) = _
  rw [integral_add ((ballTrial_integrable N).add hi) ho]
  change (∫ x, ballTrial N x + P2Mass.amplitude ai (scaledBall N (1 / 4)) x ∂lebesgue N) +
    (∫ x, P2Mass.amplitude ao (scaledBall N (3 / 4) - scaledBall N (1 / 2)) x ∂lebesgue N) = _
  rw [integral_add (ballTrial_integrable N) hi]
  change (∫ x, ballTrial N x ∂lebesgue N) +
    (∫ x, ai * scaledBall N (1 / 4) x ∂lebesgue N) +
    (∫ x, ao * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x) ∂lebesgue N) = _
  rw [integral_const_mul, integral_const_mul,
    integral_sub (scaledBall_integrable N (3 / 4)) (scaledBall_integrable N (1 / 2)),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb := perturbedBall_integral_one hN (0 : ℝ)
  have hfun : perturbedBall N 0 = ballTrial N := by
    funext x; simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]
  rw [hfun] at hb
  rw [hb]
  dsimp only [ai, ao, trialMomentCurve, innerTrialMass, outerTrialMass]
  ring

theorem trialMomentCurve_zero (N : ℕ) (m : ℝ) : trialMomentCurve N m 0 = 1 := by
  simp only [trialMomentCurve, zero_div, add_zero, sub_zero, abs_one, Real.one_rpow,
    sub_self, mul_zero]

private theorem affine_abs_power_deriv (a m : ℝ) :
    HasDerivAt (fun t : ℝ => |1 + a * t| ^ m) (a * m) 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
    have hraw : HasDerivAt (fun t : ℝ => 1 + a * t) (a * (1 : ℝ)) 0 :=
      Eq.mp (by rfl) (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1)
    simpa only [mul_one] using hraw
  have habs : HasDerivAt (fun t : ℝ => |1 + a * t|) a 0 := by
    simpa only [Function.comp_def, one_mul] using
      (hasDerivAt_abs_pos (by norm_num : (0 : ℝ) < 1 + a * (0 : ℝ))).comp (0 : ℝ) ha
  have hpow := habs.rpow_const (p := m) (Or.inl (by norm_num : |1 + a * (0 : ℝ)| ≠ 0))
  simpa only [mul_zero, add_zero, abs_one, Real.one_rpow, mul_one] using hpow

/-- A genuine scalar derivative, valid for every positive m including
m<1, since the two scalar bases are 1 at zero. -/
theorem trialMomentCurve_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) (m : ℝ) :
    HasDerivAt (trialMomentCurve N m) 0 0 := by
  have hi := ((affine_abs_power_deriv (innerTrialMass N)⁻¹ m).sub_const 1).const_mul
    (innerTrialMass N)
  have ho := ((affine_abs_power_deriv (-(outerTrialMass N)⁻¹) m).sub_const 1).const_mul
    (outerTrialMass N)
  have hsum := (hi.const_add 1).add ho
  change HasDerivAt (fun t : ℝ =>
    1 + innerTrialMass N * (|1 + (innerTrialMass N)⁻¹ * t| ^ m - 1) +
    outerTrialMass N * (|1 + -(outerTrialMass N)⁻¹ * t| ^ m - 1))
    (innerTrialMass N * ((innerTrialMass N)⁻¹ * m) +
      outerTrialMass N * (-(outerTrialMass N)⁻¹ * m)) 0 at hsum
  have heq : (fun t : ℝ => 1 + innerTrialMass N * (|1 + (innerTrialMass N)⁻¹ * t| ^ m - 1) +
      outerTrialMass N * (|1 + -(outerTrialMass N)⁻¹ * t| ^ m - 1)) = trialMomentCurve N m := by
    funext t
    have h1 : 1 + (innerTrialMass N)⁻¹ * t = 1 + t / innerTrialMass N := by ring
    have h2 : 1 + -(outerTrialMass N)⁻¹ * t = 1 - t / outerTrialMass N := by ring
    simp only [h1, h2, trialMomentCurve]
  rw [heq] at hsum
  have hderiv : innerTrialMass N * ((innerTrialMass N)⁻¹ * m) +
      outerTrialMass N * (-(outerTrialMass N)⁻¹ * m) = 0 := by
    field_simp [(innerTrialMass_pos N).ne', (outerTrialMass_pos hN).ne']
    <;> ring
  simpa only [hderiv] using hsum

theorem perturbedBall_localLq_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm : 0 < m) : HasDerivAt (fun t : ℝ => localLq m (perturbedBall N t)) 0 0 := by
  have heq : (fun t : ℝ => localLq m (perturbedBall N t)) = trialMomentCurve N m :=
    funext (perturbedBall_localLq_eq_curve hN hm)
  rw [heq]
  exact trialMomentCurve_hasDerivAt_zero hN m

theorem perturbedBall_massL2_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun t : ℝ => massL2 (perturbedBall N t)) 0 0 := by
  have heq : (fun t : ℝ => massL2 (perturbedBall N t)) =
      fun t : ℝ => localLq (2 : ℝ) (perturbedBall N t) := by
    funext t
    simp only [massL2, localLq, absPow, Real.rpow_two]
  rw [heq]
  exact perturbedBall_localLq_hasDerivAt_zero hN (by norm_num : (0 : ℝ) < 2)

theorem trialRoot_moments_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => massL2 (trialRoot N p t)) 0 0 ∧
      HasDerivAt (fun t : ℝ => localLq (2 * p) (trialRoot N p t)) 0 0 := by
  constructor
  · have heq := funext (trialRoot_massL2 (N := N) p)
    rw [heq]
    exact perturbedBall_localLq_hasDerivAt_zero hN (div_pos (by norm_num) hp)
  · have heq : (fun t : ℝ => localLq (2 * p) (trialRoot N p t)) =
        (fun t : ℝ => massL2 (perturbedBall N t)) :=
      funext (fun t => trialRoot_critical_localLq (N := N) (t := t) hp)
    rw [heq]
    exact perturbedBall_massL2_hasDerivAt_zero hN

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Exact original two-moment restoring cost and a strictly improving trial

F040, original (6.6)-(6.7). The actual arbitrary-p original quotient is
specialized at q=2p, preserving the Gamma prefactor and N>=1,p>1 scope.
Actual fixed-trial expansion and the genuine scalar denominator derivative
give the restored interaction's full-real alpha first-order limit. The
proved true moment derivatives and true critical-form derivative then
give a strictly positive restored first variation. One actual legal small
trial is selected; neither its legality nor improvement is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalTrialDenominator (N : ℕ) (p A B alpha : ℝ) : ℝ :=
  A ^ (p * alpha / ((N : ℝ) * (p - 1))) * B ^ (1 - alpha / ((N : ℝ) * (p - 1)))

def criticalTrialQuotient (N : ℕ) (p t alpha : ℝ) : ℝ :=
  pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) /
    criticalTrialDenominator N p (massL2 (trialRoot N p t)) (massL2 (perturbedBall N t)) alpha

def trialRestoredCriticalForm (N : ℕ) (p t : ℝ) : ℝ :=
  criticalForm (perturbedBall N t) / massL2 (perturbedBall N t) +
    (Real.log (massL2 (perturbedBall N t)) - p * Real.log (massL2 (trialRoot N p t))) /
      ((N : ℝ) * (p - 1))

theorem critical_massExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    massExponent (zeroParameters N p (2 * p) alpha) = p * alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [massExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem critical_localExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    localExponent (zeroParameters N p (2 * p) alpha) = 1 - alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [localExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem criticalTrialDenominator_zero (N : ℕ) (p A B : ℝ) :
    criticalTrialDenominator N p A B 0 = B := by
  simp only [criticalTrialDenominator, mul_zero, zero_div, sub_zero,
    Real.rpow_zero, Real.rpow_one, one_mul]

theorem criticalTrialDenominator_pos (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (alpha : ℝ) : 0 < criticalTrialDenominator N p A B alpha :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)

theorem criticalTrialDenominator_hasDerivAt_zero (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (criticalTrialDenominator N p A B)
      (B * (p * Real.log A - Real.log B) / ((N : ℝ) * (p - 1))) 0 := by
  let d : ℝ := (N : ℝ) * (p - 1)
  have hEA : HasDerivAt (fun alpha : ℝ => p * alpha / d) (p / d) 0 := by
    have hmul : HasDerivAt (fun alpha : ℝ => p * alpha) p 0 := hasDerivAt_const_mul p
    exact hmul.div_const d
  have hEB : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) (-(1 / d)) 0 := by
    have hraw : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) ((0 : ℝ) - 1 / d) 0 :=
      Eq.mp (by rfl) ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).div_const d))
    simpa only [zero_sub] using hraw
  have h := (hEA.const_rpow hA).mul (hEB.const_rpow hB)
  change HasDerivAt (criticalTrialDenominator N p A B) _ 0 at h
  convert h using 1 <;>
    simp only [mul_zero, zero_div, sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, mul_one, d] <;> ring

/-- The scalar step uses a genuine difference-quotient limit, since the
totalized Gamma energy at alpha=0 is not its alpha-downarrow-zero value. -/
theorem critical_quotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {A B J : ℝ} (hA : 0 < A) (hB : 0 < B)
    {D : ℝ → ℝ} (hD : Tendsto (fun alpha : ℝ => (D alpha - B) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 J)) :
    Tendsto (fun alpha : ℝ => (D alpha / criticalTrialDenominator N p A B alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (J / B + (Real.log B - p * Real.log A) / ((N : ℝ) * (p - 1)))) := by
  let X := criticalTrialDenominator N p A B
  let d : ℝ := (N : ℝ) * (p - 1)
  let L : ℝ := B * (p * Real.log A - Real.log B) / d
  have hx : HasDerivAt X L 0 := criticalTrialDenominator_hasDerivAt_zero N p hA hB
  have hx0 : X 0 = B := criticalTrialDenominator_zero N p A B
  have hs : Tendsto (fun alpha : ℝ => (X alpha - B) / alpha) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [zero_add, hx0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hx.tendsto_slope_zero_right
  have hX : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    simpa only [hx0] using hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hD.sub hs).div hX hB.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hd : 0 < d := mul_pos hNr (sub_pos.mpr hp)
  have hvalue : (J - L) / B = J / B + (Real.log B - p * Real.log A) / d := by
    dsimp only [L]
    field_simp [hB.ne', hd.ne']
    <;> ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with alpha ha
  have hxpos : 0 < X alpha := criticalTrialDenominator_pos N p hA hB alpha
  change ((D alpha - B) / alpha - (X alpha - B) / alpha) / X alpha =
    (D alpha / X alpha - 1) / alpha
  field_simp [(show 0 < alpha from ha).ne', hxpos.ne']
  <;> ring

/-- Exact binding to the ACTUAL original normalized trial interaction;
both constraints and the full-real own-P legality were paid by TrialRoot. -/
theorem criticalTrial_normalized_interaction_eq {N : ℕ} (hN : 1 ≤ N) {p alpha t : ℝ}
    (hp : 1 < p) (hparams : (zeroParameters N p (2 * p) alpha).IsAdmissible)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    interaction (zeroParameters N p (2 * p) alpha)
      (normalizedProfile (zeroParameters N p (2 * p) alpha) (trialRoot N p t)) =
      criticalTrialQuotient N p t alpha := by
  let params := zeroParameters N p (2 * p) alpha
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (trialRoot N p t) := trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  rw [normalizedProfile_interaction_eq_quotient hparams hv hn]
  change interaction params (trialRoot N p t) /
    (massL2 (trialRoot N p t) ^ massExponent params *
      localLq (2 * p) (trialRoot N p t) ^ localExponent params) = criticalTrialQuotient N p t alpha
  have hD : interaction params (trialRoot N p t) =
      pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) :=
    trialRoot_interaction hparams ht
  rw [hD, trialRoot_critical_localLq hp0, critical_massExponent hN hp alpha,
    critical_localExponent hN hp alpha]
  rfl

theorem criticalTrialQuotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 1 < p) (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    Tendsto (fun alpha : ℝ => (criticalTrialQuotient N p t alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (trialRestoredCriticalForm N p t)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction (zeroParameters N p (2 * p) 0) (trialRoot N p t) :=
    trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  have hA : 0 < massL2 (trialRoot N p t) := hv.massL2_pos hn
  have hB : 0 < massL2 (perturbedBall N t) := by
    rw [perturbedBall_massL2_quadratic hN t]
    have h := mul_nonneg (sq_nonneg t) (massL2_nonneg (interiorPerturbation N))
    linarith
  exact critical_quotient_first_order_tendsto hN hp hA hB
    (perturbedBall_pairEnergy_first_order_tendsto hN t)

theorem perturbedBall_zero (N : ℕ) : perturbedBall N 0 = ballTrial N := by
  funext x
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]

theorem trialRoot_massL2_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    massL2 (trialRoot N p 0) = 1 := by
  rw [trialRoot_massL2, perturbedBall_zero]
  exact ballTrial_localLq hN (div_pos (by norm_num) hp)

theorem trialRestoredCriticalForm_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    trialRestoredCriticalForm N p 0 = criticalForm (ballTrial N) := by
  unfold trialRestoredCriticalForm
  rw [trialRoot_massL2_zero hN hp, perturbedBall_zero, ballTrial_massL2 hN]
  simp only [div_one, Real.log_one, mul_zero, sub_self, zero_div, add_zero]

/-- True first variation of the ACTUAL original restoring coefficient,
including every p>2 sector. Both moment derivatives are actually zero. -/
theorem trialRestoredCriticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (trialRestoredCriticalForm N p) (2 * interiorSignedPairing N) 0 := by
  have hA := (trialRoot_moments_hasDerivAt_zero hN hp).1
  have hB := perturbedBall_massL2_hasDerivAt_zero hN
  have hAz := trialRoot_massL2_zero hN hp
  have hBz : massL2 (perturbedBall N 0) = 1 := by rw [perturbedBall_zero, ballTrial_massL2 hN]
  have hAn : massL2 (trialRoot N p 0) ≠ 0 := by rw [hAz]; norm_num
  have hBn : massL2 (perturbedBall N 0) ≠ 0 := by rw [hBz]; norm_num
  have hJ := (perturbedBall_criticalForm_hasDerivAt_zero hN).div hB hBn
  have hlog := ((hB.log hBn).sub ((hA.log hAn).const_mul p)).div_const ((N : ℝ) * (p - 1))
  have h := hJ.add hlog
  change HasDerivAt (trialRestoredCriticalForm N p) _ 0 at h
  simpa only [hAz, hBz, mul_one, div_one, mul_zero, zero_mul, sub_zero, zero_sub,
    one_pow, zero_div, add_zero] using h

/-- One actual source-legal fixed small trial STRICTLY improves the restored
critical coefficient of the ball. This is derived, not a target premise. -/
theorem exists_strictly_improving_critical_trial {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    ∃ t : ℝ, 0 < t ∧ |t| * interiorPerturbationBound N ≤ 1 / 2 ∧
      criticalForm (ballTrial N) < trialRestoredCriticalForm N p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd := trialRestoredCriticalForm_hasDerivAt_zero hN hp0
  have hP := interiorSignedPairing_pos hN
  have hs : Tendsto (fun t : ℝ => (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * interiorSignedPairing N)) := by
    simpa only [zero_add, trialRestoredCriticalForm_zero hN hp0, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 <
      (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t :=
    hs.eventually (lt_mem_nhds (mul_pos (show (0 : ℝ) < 2 from two_pos) hP))
  have hC := interiorPerturbationBound_pos hN
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 / 2 : ℝ) / interiorPerturbationBound N :=
    (gt_mem_nhds (div_pos (by norm_num) hC)).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htsmall, htpos⟩ := (hpositive.and (hsmall.and hpos)).exists
  have ht0 : 0 < t := ht
  have hbound : |t| * interiorPerturbationBound N ≤ 1 / 2 := by
    rw [abs_of_pos ht0]
    exact ((lt_div_iff₀ hC).mp htsmall).le
  refine ⟨t, ht0, hbound, ?_⟩
  have hdifference : 0 < trialRestoredCriticalForm N p t - criticalForm (ballTrial N) :=
    (div_pos_iff_of_pos_right ht0).mp htpos
  exact sub_pos.mp hdifference

end TfcTf000.AlphaZero
end
end
end

end TF153Prior
