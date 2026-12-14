import Conjectures.Tfc.Tf009.NewtonRepresentation
import Conjectures.Tfc.Tf009.NewtonShellExterior
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual Newton shell at equal radii

F027 / G1.1. Interior radii approach the singular shell. The genuine angular
null-pole theorem gives a.e. convergence, and the actual constant interior
integrals give a finite Fatou bound. Thus equal-radius integrability is proved.
An explicit geometric bound supplies dominated convergence and the exact
Gamma value. Neither singular integrability nor a shell law is an assumption.
This proof pays the singular-shell conclusion by Fatou/dominated convergence;
it does not claim the informal proof's separate numerical cap O(delta) rate.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal

namespace TfcTf000.NewtonShellBoundary

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular
open TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior TfcTf000.NewtonShellExterior
open TfcTf000.NewtonSphereNull

private def approachRadius (s : ℝ) (n : ℕ) : ℝ := s * (1 - 1 / ((n : ℝ) + 2))

private theorem approachRadius_bounds {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s / 2 ≤ approachRadius s n ∧ approachRadius s n < s := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hd0 : 0 < (n : ℝ) + 2 := by linarith
  have hq0 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hd0
  have hql : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hd
  unfold approachRadius
  constructor <;> nlinarith

private theorem approachRadius_tendsto (s : ℝ) :
    Tendsto (approachRadius s) atTop (𝓝 s) := by
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  change Tendsto (fun n : ℕ => s * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 s)
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds (x := s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)

private theorem kernel_row_measurable (N : ℕ) (x : Space N) (s : ℝ) :
    Measurable (fun η : UnitSphere N => rieszKernel N 2 (x - s • η.1)) := by
  have hd : Measurable (fun η : UnitSphere N => x - s • η.1) :=
    (measurable_const : Measurable (fun _ : UnitSphere N => x)).sub
      (measurable_subtype_coe.const_smul s)
  exact (rieszKernel_measurable N 2).comp hd

/-- Fatou is used with genuinely derived constant integrals in the consumer. -/
private theorem integrable_of_fatou_constant {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {F : ℕ → A → ℝ} {f : A → ℝ} {c : ℝ}
    (hm : AEStronglyMeasurable f μ) (hpos : 0 ≤ᵐ[μ] f)
    (hI : ∀ n, Integrable (F n) μ) (hP : ∀ n, 0 ≤ᵐ[μ] F n)
    (hV : ∀ n, (∫ a, F n a ∂μ) = c)
    (hL : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Integrable f μ := by
  have hlim : (fun a => liminf (fun n => ENNReal.ofReal (F n a)) atTop) =ᵐ[μ]
      fun a => ENNReal.ofReal (f a) := by
    filter_upwards [hL] with a ha
    exact ((ENNReal.continuous_ofReal.tendsto (f a)).comp ha).liminf_eq
  have hval : ∀ n, (∫⁻ a, ENNReal.ofReal (F n a) ∂μ) = ENNReal.ofReal c := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (hP n), hV n]
  have hfatou := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter ℕ))
    (fun n => (hI n).aemeasurable.ennreal_ofReal)
  rw [lintegral_congr_ae hlim] at hfatou
  simp only [hval, liminf_const] at hfatou
  exact (lintegral_ofReal_ne_top_iff_integrable hm hpos).mp
    (hfatou.trans_lt ENNReal.ofReal_lt_top).ne

private theorem shell_limit_ae {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N,
      Tendsto (fun n => rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1))
        atTop (𝓝 (rieszKernel N 2 (s • θ.1 - s • η.1))) := by
  filter_upwards [shell_pole_ne_ae hN hs θ] with η hη
  have hd : Tendsto (fun n => approachRadius s n • θ.1 - s • η.1) atTop
      (𝓝 (s • θ.1 - s • η.1)) :=
    ((approachRadius_tendsto s).smul_const θ.1).sub tendsto_const_nhds
  exact (rieszKernel_harmonicAt hN hη).1.continuousAt.tendsto.comp hd

/-- Equal-radius integrability is proved by the finite Fatou bound. -/
theorem shell_integrand_integrable_equalRadius {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) :
    Integrable (fun η : UnitSphere N => rieszKernel N 2 (s • θ.1 - s • η.1))
      (angularMeasure N) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  apply integrable_of_fatou_constant
    (F := fun n η => rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1))
    (c := s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))
  · exact (kernel_row_measurable N (s • θ.1) s).aestronglyMeasurable
  · exact Eventually.of_forall (fun η => rieszKernel_nonneg (by norm_num) hNr _)
  · intro n
    have hb := approachRadius_bounds hs n
    have hr : 0 < approachRadius s n := lt_of_lt_of_le (half_pos hs) hb.1
    have hx : ‖approachRadius s n • θ.1‖ ≠ s := by
      rw [norm_positive_smul_sphere θ hr]
      exact ne_of_lt hb.2
    exact shell_integrand_integrable hN hs hx
  · intro n
    exact Eventually.of_forall (fun η => rieszKernel_nonneg (by norm_num) hNr _)
  · intro n
    change shellProfile s θ (approachRadius s n) = _
    have hb := approachRadius_bounds hs n
    exact shellProfile_eq_origin_of_lt hN hs
      (lt_of_lt_of_le (half_pos hs) hb.1) hb.2 θ
  · exact shell_limit_ae hN hs θ

private theorem displacement_lower_bound {N : ℕ} {s r : ℝ} (hs : 0 < s)
    (hr : s / 2 ≤ r) (θ η : UnitSphere N) :
    (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ ≤ ‖r • θ.1 - s • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  have hi : ⟪θ.1, η.1⟫ ≤ (1 : ℝ) := by
    simpa only [hθ, hη, mul_one] using real_inner_le_norm θ.1 η.1
  have hp : 0 ≤ 2 * s * (r - s / 2) * (1 - ⟪θ.1, η.1⟫) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) (sub_nonneg.mpr hr))
      (sub_nonneg.mpr hi)
  have hid : ‖r • θ.1 - s • η.1‖ ^ 2 -
      (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ ^ 2 =
      (r - s) ^ 2 + 2 * s * (r - s / 2) * (1 - ⟪θ.1, η.1⟫) := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
    ring
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp
  nlinarith [sq_nonneg (r - s), sq_nonneg ‖s • θ.1 - s • η.1‖]

/-- A genuine uniform angular domination, independent of the approaching radius. -/
private theorem kernel_domination {N : ℕ} (hN : 3 ≤ N) {s r : ℝ} (hs : 0 < s)
    (hr : s / 2 ≤ r) (θ η : UnitSphere N) (hη : η ≠ θ) :
    ‖rieszKernel N 2 (r • θ.1 - s • η.1)‖ ≤
      (1 / 2 : ℝ) ^ (2 - (N : ℝ)) * rieszKernel N 2 (s • θ.1 - s • η.1) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : s • θ.1 - s • η.1 ≠ 0 := by
    intro hz
    apply hη
    apply Subtype.ext
    have heq := congrArg (fun x : Space N => s⁻¹ • x) (sub_eq_zero.mp hz)
    have hv : θ.1 = η.1 := by
      simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using heq
    exact hv.symm
  have hbase : 0 < (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ :=
    mul_pos (by norm_num) (norm_pos_iff.mpr hne)
  have hpow := Real.rpow_le_rpow_of_nonpos hbase
    (displacement_lower_bound hs hr θ η) (sub_nonpos.mpr hNr.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _)] at hpow
  have hc : 0 ≤ rieszConstant N 2 := (rieszConstant_pos (by norm_num) hNr).le
  rw [norm_rieszKernel (by norm_num) hNr, rieszKernel_eq_norm_rpow hNr]
  calc
    _ ≤ rieszConstant N 2 * ((1 / 2 : ℝ) ^ (2 - (N : ℝ)) *
        ‖s • θ.1 - s • η.1‖ ^ (2 - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by ring

/-- The actual equal-radius Gamma value, with no singular-shell oracle. -/
theorem shellProfile_eq_origin_equalRadius {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) :
    shellProfile s θ s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  let F : ℕ → UnitSphere N → ℝ := fun n η =>
    rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1)
  let f : UnitSphere N → ℝ := fun η => rieszKernel N 2 (s • θ.1 - s • η.1)
  let M : ℝ := (1 / 2 : ℝ) ^ (2 - (N : ℝ))
  have hfm : Integrable f (angularMeasure N) := shell_integrand_integrable_equalRadius hN hs θ
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (angularMeasure N) :=
    fun n => (kernel_row_measurable N (approachRadius s n • θ.1) s).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ η ∂angularMeasure N, ‖F n η‖ ≤ M * f η := by
    intro n
    filter_upwards [angular_ae_ne hN θ] with η hη
    exact kernel_domination hN hs (approachRadius_bounds hs n).1 θ η hη
  have hconv := tendsto_integral_of_dominated_convergence (fun η => M * f η)
    hmeas (hfm.const_mul M) hbound (shell_limit_ae hN hs θ)
  have hvalue : ∀ n, (∫ η, F n η ∂angularMeasure N) =
      s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
    intro n
    change shellProfile s θ (approachRadius s n) = _
    have hb := approachRadius_bounds hs n
    exact shellProfile_eq_origin_of_lt hN hs
      (lt_of_lt_of_le (half_pos hs) hb.1) hb.2 θ
  have hconst : Tendsto (fun n => ∫ η, F n η ∂angularMeasure N) atTop
      (𝓝 (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))) := by
    simpa only [hvalue] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2)) atTop
        (𝓝 (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))))
  exact tendsto_nhds_unique hconv hconst

/-- The genuine shell integrand is integrable at every observation point. -/
theorem shell_integrand_integrable_all {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : Space N) :
    Integrable (fun η : UnitSphere N => rieszKernel N 2 (x - s • η.1))
      (angularMeasure N) := by
  by_cases hxsh : ‖x‖ = s
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxsh]; exact hs)
    let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have heq : s • θ.1 = x := by
      change s • (‖x‖⁻¹ • x) = x
      rw [hxsh, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← heq]
    exact shell_integrand_integrable_equalRadius hN hs θ
  · exact shell_integrand_integrable hN hs hxsh

/-- G1.1: the literal original Gamma Newton shell law, including equal radii. -/
theorem kernelShell_eq_max {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : Space N) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hxsh : ‖x‖ = s
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxsh]; exact hs)
    let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x, hxsh, max_self]
    exact shellProfile_eq_origin_equalRadius hN hs θ
  · exact kernelShell_eq_max_of_norm_ne hN hs hxsh

end TfcTf000.NewtonShellBoundary
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# G1.2 for the actual original Gamma convolution

The complete angular shell law, actual polar pullback, and integrability of
the actual convolution row give the Newton split. The original radial mass
integrability is proved from L1 density, not an extra assumed moment. The
source-ground proof of L1 density remains distinct for the unpaid p sectors.
The derivative consumer uses interior density continuity; no C2 claim at a
compact-support jump or ODE/BVP uniqueness is made.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonConvolution

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonShellBoundary TfcTf000.SmallSetInteraction

/-- The radial mass moment is derived from actual whole-space L1 density. -/
theorem radialDensity_mass_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) :
    IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := by
  have hp := polar_average_integrable (by omega : 1 ≤ N) hrho
  have hs : IntegrableOn (fun s => (angularFactor N)⁻¹ * (s ^ (N - 1) *
      ∫ η : UnitSphere N, rho ‖s • η.1‖ ∂angularMeasure N)) (Ioi (0 : ℝ)) :=
    hp.const_mul (angularFactor N)⁻¹
  apply IntegrableOn.congr_fun hs _ measurableSet_Ioi
  intro s hsmem
  have hs0 : 0 < s := mem_Ioi.mp hsmem
  have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
    fun η => norm_positive_smul_sphere η hs0
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
  rw [← Real.rpow_natCast, hcast]
  field_simp [(angularFactor_pos hN).ne'] <;> ring

/-- The actual nonzero-radius convolution equals G1.2's explicit radial formula.
Only the actual L1 density and local bound at the observation point are inputs. -/
theorem densityPotential_eq_radialPotential {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    {x : Space N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x = radialPotential N rho ‖x‖ := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let g : ℝ → ℝ := fun s => s ^ (N - 1) * (kernelShell N x s * rho s)
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have hgp := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply hgp.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η hs0
    simp only [hn, integral_mul_const, g, kernelShell]
  have hunion : Ioc (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_trans hr hs
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs, hsr⟩
      · exact Or.inr (lt_of_not_ge hsr)
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  have hfarSub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set hfarSub)
  rw [hunion] at hsplit
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hnear : (∫ s in Ioc (0 : ℝ) r, g s) =
      (r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [g]
    rw [kernelShell_eq_max hN hs.1 x, max_eq_left hs.2, ← Real.rpow_natCast, hcast]
    ring
  have hfar : (∫ s in Ioi r, g s) = radialTail rho r / ((N : ℝ) - 2) := by
    rw [radialTail, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs
    dsimp only [g]
    rw [kernelShell_eq_max hN hs0 x, max_eq_right hs.le]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by rw [hcast]; ring
    have hpow : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      _ = (s ^ (N - 1) * s ^ (2 - (N : ℝ))) *
          (rho s / ((N : ℝ) - 2)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [densityPotential_eq_polar hN hrho hlocal]
  change (∫ s in Ioi (0 : ℝ), g s) = radialPotential N rho r
  rw [hsplit, hnear, hfar, radialPotential]
  ring

/-- The original profile potential is bridged using its a.e. radial density.
The equality to a Newton formula is proved, rather than inserted as a premise. -/
theorem potential_eq_radialPotential_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x = radialPotential params.N rho ‖x‖ := by
  calc
    potential params u x = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) :=
      potential_eq_polar_of_ae_radial hN ha hrep hrho hlocal
    _ = densityPotential params.N 2 (fun y => rho ‖y‖) x :=
      (densityPotential_eq_polar hN hrho hlocal).symm
    _ = _ := densityPotential_eq_radialPotential hN hrho hx hlocal

end TfcTf000.NewtonConvolution
end
end
