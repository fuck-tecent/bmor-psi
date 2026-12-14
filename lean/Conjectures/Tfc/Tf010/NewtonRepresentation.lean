import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf010.NewtonRadial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
