import Conjectures.Tfc.Tf004.SolutionPotential
import Conjectures.Tfc.Tf028.NewtonRadialHarmonic
import Conjectures.Tfc.Tf028.NewtonRepresentation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Exact interior value of the original Newton shell integral

F027, G1.1. The actual radial shell ODE makes r^(N-1) w' constant on
(0,s). The actual shell's C2 regularity at its center makes this flux tend
to zero there. Thus its derivative vanishes and its interior value equals
its already proved literal Gamma origin value. No finite-origin premise
about a ground-state profile, desired shell law, or ODE solution uniqueness
is assumed. The equal-radius singular shell remains a separate obligation.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology

namespace TfcTf000.NewtonShellInterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonShellHarmonic TfcTf000.NewtonRadialHarmonic

private theorem flux_hasDerivAt_zero {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 2 w r)
    (hode : deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    HasDerivAt (fun t : ℝ => t ^ n * deriv w t) 0 r := by
  have hwd : ContDiffAt ℝ 1 (deriv w) r := hw.derivWithin (by norm_num)
  have hp : r ^ n = r ^ (n - 1) * r := by
    calc
      r ^ n = r ^ ((n - 1) + 1) := by congr 1; omega
      _ = r ^ (n - 1) * r := pow_succ r (n - 1)
  have hode' : r * deriv (deriv w) r + (n : ℝ) * deriv w r = 0 := by
    calc
      _ = r * (deriv (deriv w) r + (n : ℝ) / r * deriv w r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hode, mul_zero]
  apply ((hasDerivAt_pow n r).mul (hwd.differentiableAt one_ne_zero).hasDerivAt).congr_deriv
  calc
    _ = r ^ (n - 1) * (r * deriv (deriv w) r + (n : ℝ) * deriv w r) := by
      rw [hp]
      ring
    _ = 0 := by rw [hode', mul_zero]

/-- This classification lemma's analytic premises are explicitly paid for
the genuine shell profile in the public consumer below. -/
private theorem constant_of_radialODE {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {w : ℝ → ℝ} (hw0 : ContDiffAt ℝ 2 w 0)
    (hw : ∀ r ∈ Ioo (0 : ℝ) s, ContDiffAt ℝ 2 w r)
    (hode : ∀ r ∈ Ioo (0 : ℝ) s,
      deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) s, w r = w 0 := by
  let flux : ℝ → ℝ := fun r => r ^ n * deriv w r
  have hflux : ∀ r ∈ Ioo (0 : ℝ) s, HasDerivAt flux 0 r :=
    fun r hr => flux_hasDerivAt_zero hn hr.1 (hw r hr) (hode r hr)
  have hfDiff : DifferentiableOn ℝ flux (Ioo (0 : ℝ) s) :=
    fun r hr => (hflux r hr).differentiableAt.differentiableWithinAt
  have hfZero : (Ioo (0 : ℝ) s).EqOn (deriv flux) 0 :=
    fun r hr => (hflux r hr).deriv
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hfDiff hfZero
  have hp0 : Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous (fun r : ℝ => r ^ n) := by fun_prop
    simpa only [zero_pow hn.ne'] using
      (hp.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hwd0 : ContDiffAt ℝ 1 (deriv w) 0 := hw0.derivWithin (by norm_num)
  have hd0 : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
    hwd0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hflux0 : Tendsto flux (𝓝[>] 0) (𝓝 0) := by
    simpa only [flux, zero_mul] using hp0.mul hd0
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < s :=
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hs)
  have hfluxA : flux =ᶠ[𝓝[>] 0] (fun _ => A) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hA r ⟨hr, hrs⟩
  have hA0 : A = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 A)).congr' hfluxA.symm) hflux0
  have hwZero : (Ioo (0 : ℝ) s).EqOn (deriv w) 0 := by
    intro r hr
    have h : r ^ n * deriv w r = 0 := (hA r hr).trans hA0
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n hr.1.ne')
  have hwDiff : DifferentiableOn ℝ w (Ioo (0 : ℝ) s) :=
    fun r hr => ((hw r hr).differentiableAt two_ne_zero).differentiableWithinAt
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hwDiff hwZero
  have hwB : w =ᶠ[𝓝[>] 0] (fun _ => B) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hB r ⟨hr, hrs⟩
  have hB0 : B = w 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) (𝓝[>] 0) (𝓝 B)).congr' hwB.symm)
    (hw0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  intro r hr
  exact (hB r hr).trans hB0

/-- The genuine shell profile is smooth at its center because its integration
sphere is a positive distance away. No profile-origin bound is used. -/
theorem shellProfile_contDiffAt_zero {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) : ContDiffAt ℝ 2 (shellProfile s θ) 0 := by
  have hnot : ‖(0 : ℝ) • θ.1‖ ≠ s := by
    simpa only [zero_smul, norm_zero] using hs.ne
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) ((0 : ℝ) • θ.1) :=
    (kernelShell_harmonicAt hN hs hnot).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) 0 := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) 0).smul_const θ.1
  have hcomp := hspace.comp (0 : ℝ) hline
  change ContDiffAt ℝ 2 (shellProfile s θ) 0 at hcomp
  exact hcomp

/-- Full original interior formula at every 0 < r < s and every N >= 3.
The Gamma normalization is reused from the actual origin calculation. -/
theorem shellProfile_eq_origin_of_lt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s) (θ : UnitSphere N) :
    shellProfile s θ r = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hn : 0 < N - 1 := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hconst := constant_of_radialODE hn hs (shellProfile_contDiffAt_zero hN hs θ)
    (fun t ht => shellProfile_contDiffAt hN hs ht.1 (ne_of_lt ht.2) θ)
    (fun t ht => by rw [hcast]; exact shellProfile_ode hN hs ht.1 (ne_of_lt ht.2) θ)
    r ⟨hr, hrs⟩
  calc
    shellProfile s θ r = shellProfile s θ 0 := hconst
    _ = kernelShell N 0 s := by simp only [shellProfile, zero_smul]
    _ = _ := kernelShell_origin hN hs

/-- The actual interior shell law in the original spatial variables. -/
theorem kernelShell_eq_origin_of_norm_lt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ < s) :
    kernelShell N x s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hx : x = 0
  · subst x
    exact kernelShell_origin hN hs
  · let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x]
    exact shellProfile_eq_origin_of_lt hN hs (norm_pos_iff.mpr hx) hxs θ

end TfcTf000.NewtonShellInterior
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual exterior Newton shell value

F027 / G1.1. Symmetry of the squared displacement for two unit directions
interchanges the shell and observation radii in the literal Gamma angular
integral. The proved actual interior law then determines the exterior value.
This equivalent algebraic argument does not assume a decay or shell oracle.
The singular equal-radius sphere is still a separate obligation.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonShellExterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior

private theorem displacement_norm_swap {N : ℕ} (r s : ℝ) (θ η : UnitSphere N) :
    ‖r • θ.1 - s • η.1‖ = ‖s • θ.1 - r • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Exact radius interchange for the genuine angular integral, including its
original zero-at-the-pole choice. No integrability conclusion is inferred here. -/
theorem shellProfile_swap {N : ℕ} (hN : 3 ≤ N) (s r : ℝ) (θ : UnitSphere N) :
    shellProfile s θ r = shellProfile r θ s := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  unfold shellProfile kernelShell
  apply integral_congr_ae
  exact Eventually.of_forall (fun η => by
    change rieszKernel N 2 (r • θ.1 - s • η.1) = rieszKernel N 2 (s • θ.1 - r • η.1)
    simp only [rieszKernel_eq_norm_rpow hNr, displacement_norm_swap r s θ η])

/-- Full original exterior scalar shell value for every N >= 3. -/
theorem shellProfile_eq_origin_of_gt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hsr : s < r) (θ : UnitSphere N) :
    shellProfile s θ r = r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rw [shellProfile_swap hN]
  exact shellProfile_eq_origin_of_lt hN (lt_trans hs hsr) hs hsr θ

/-- The actual exterior law in spatial variables, with no supplied unit direction. -/
theorem kernelShell_eq_origin_of_norm_gt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hsx : s < ‖x‖) :
    kernelShell N x s = ‖x‖ ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_trans hs hsx)
  let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  rw [kernelShell_eq_shellProfile hN s θ x]
  exact shellProfile_eq_origin_of_gt hN hs hsx θ

/-- The actual Newton maximum-radius formula away from the singular shell.
The equality case has deliberately not been hidden in the target. -/
theorem kernelShell_eq_max_of_norm_ne {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ ≠ s) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact kernelShell_eq_origin_of_norm_lt hN hs hlt
  · rw [max_eq_left hgt.le]
    exact kernelShell_eq_origin_of_norm_gt hN hs hgt

end TfcTf000.NewtonShellExterior
end
end
end


section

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
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original weak-radial solutions consume the exact Newton representation

F027 / G1.2. The original IsSolution and exact weak radial witness pay the
radial density equality, L1 density and local essential bounds using frozen
original solution theorems. These are outputs, not added function-space inputs.
Every original admissible p regime and all N>=3, alpha=2 are retained. The
actual potential and its Gamma normalization are unchanged. Derivative/tail
classification and full uniqueness remain separate original obligations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonOriginal

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonConvolution

private theorem radialDensity_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    absPow params.p u =ᵐ[lebesgue params.N]
        (fun y => |w.radial ‖y‖| ^ params.p) ∧
      Integrable (fun y : Space params.N => |w.radial ‖y‖| ^ params.p) (lebesgue params.N) ∧
      ∀ x : Space params.N, ∃ R > 0, ∃ K ≥ 0,
        ∀ᵐ y ∂lebesgue params.N,
          y ∈ Metric.ball x R → ‖|w.radial ‖y‖| ^ params.p‖ ≤ K := by
  have hrep : absPow params.p u =ᵐ[lebesgue params.N]
      (fun y => |w.radial ‖y‖| ^ params.p) := by
    filter_upwards [w.ae_eq] with y hy
    simp only [absPow, hy]
  refine ⟨hrep, (hu.density_integrable hp).congr hrep, ?_⟩
  intro x
  obtain ⟨R, hR, K, hK, hb⟩ := hu.density_locally_bounded hp x
  refine ⟨R, hR, K, hK, ?_⟩
  filter_upwards [hb, hrep] with y hy hyeq hball
  rw [← hyeq]
  exact hy hball

set_option maxHeartbeats 900000 in
/-- G1.2 at a nonzero point for an actual original weak-radial solution. -/
theorem solution_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs (params := params) (u := u) hu hp w
  exact potential_eq_radialPotential_of_ae_radial (params := params) (u := u) (rho := fun r => |w.radial r| ^ params.p) hN ha hrep hrho hx (hlocal x)

set_option maxHeartbeats 900000 in
/-- The origin formula is also paid by original inputs, without an origin-bound
premise or a prescribed Newton value. -/
theorem solution_potential_origin_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    potential params u 0 =
      (∫ s in Ioi (0 : ℝ), s * (|w.radial s| ^ params.p)) / ((params.N : ℝ) - 2) := by
  obtain ⟨hrep, hrho, hlocal⟩ := radialDensity_inputs (params := params) (u := u) hu hp w
  calc
    potential params u 0 = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N 0 s * (|w.radial s| ^ params.p)) :=
      potential_eq_polar_of_ae_radial (params := params) (u := u) (rho := fun r => |w.radial r| ^ params.p) hN ha hrep hrho (hlocal 0)
    _ = TfcTf000.SmallSetInteraction.densityPotential params.N 2
        (fun y => |w.radial ‖y‖| ^ params.p) 0 :=
      (densityPotential_eq_polar (N := params.N) (x := 0) (rho := fun r => |w.radial r| ^ params.p) hN hrho (hlocal 0)).symm
    _ = _ := densityPotential_origin (rho := fun s => |w.radial s| ^ params.p)
      hN hrho (hlocal 0)

/-- The original TF-002 ground class consumes G1.2 with no added analytic premise. -/
theorem ground_potential_eq_newton {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) {x : Space params.N} (hx : x ≠ 0) :
    potential params u x =
      radialPotential params.N (fun r => |w.radial r| ^ params.p) ‖x‖ :=
  solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx

end TfcTf000.NewtonOriginal
end
end
