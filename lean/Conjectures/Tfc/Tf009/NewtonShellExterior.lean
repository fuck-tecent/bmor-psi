import Conjectures.Tfc.Tf009.NewtonRadialHarmonic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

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
