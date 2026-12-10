import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/GouRatiosPointwiseContinuation/ReciprocalKernel.lean, git blob 7210aff05b365e10ee21c566a05aa1e6eae41861.
Original declarations: invZeta, invZeta_one, invZeta_hasDerivAt_one, finiteEuler, invZetaQ, finiteEuler_diff, finiteEuler_one_ne, invZetaQ_one, invZetaQ_hasDerivAt_one, reflected_reciprocal_hasDerivAt_zero, mixed_derivative_zero_factors, reflected_kernel_mixed_derivative. -/

open Filter
open scoped Topology BigOperators
namespace RegularizedModelCoarseSource.GouReciprocalKernel
noncomputable section
open scoped Classical

def invZeta (s : ℂ) : ℂ := if s=1 then 0 else (riemannZeta s)⁻¹
@[simp] theorem invZeta_one : invZeta 1 = 0 := by simp [invZeta]

theorem invZeta_hasDerivAt_one : HasDerivAt invZeta 1 1 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := riemannZeta_residue_one.inv₀ (by norm_num : (1:ℂ)≠0)
  simp only [inv_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z ≠ (1:ℂ) := hz
  simp only [slope_def_field, invZeta_one, sub_zero, invZeta, if_neg hz1,
    mul_inv_rev, div_eq_mul_inv, ite_true, sub_zero]

def finiteEuler (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-s))

def invZetaQ (q : ℕ) (s : ℂ) : ℂ := invZeta s / finiteEuler q s

theorem finiteEuler_diff (q : ℕ) : Differentiable ℂ (finiteEuler q) := by
  intro s
  unfold finiteEuler
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const (1:ℂ)).sub (differentiableAt_id.neg.const_cpow (.inl hp0))

theorem finiteEuler_one_ne (q : ℕ) : finiteEuler q 1 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [Complex.cpow_neg_one]
  intro he
  have hpi : (p:ℂ)⁻¹ = 1 := (sub_eq_zero.mp he).symm
  have hp1 : (p:ℂ) = 1 := by simpa using congrArg Inv.inv hpi
  have : p=1 := by exact_mod_cast hp1
  exact hpp.ne_one this

@[simp] theorem invZetaQ_one (q : ℕ) : invZetaQ q 1 = 0 := by simp [invZetaQ]

theorem invZetaQ_hasDerivAt_one (q : ℕ) :
    HasDerivAt (invZetaQ q) (finiteEuler q 1)⁻¹ 1 := by
  have hd := invZeta_hasDerivAt_one.div (finiteEuler_diff q 1).hasDerivAt (finiteEuler_one_ne q)
  change HasDerivAt (invZetaQ q) _ 1 at hd
  have he : (1 * finiteEuler q 1 - invZeta 1 * deriv (finiteEuler q) 1) / (finiteEuler q 1)^2 =
      (finiteEuler q 1)⁻¹ := by
    simp [invZeta_one, pow_two, div_eq_mul_inv, finiteEuler_one_ne q]
  rw [he] at hd
  exact hd

theorem reflected_reciprocal_hasDerivAt_zero (q : ℕ) :
    HasDerivAt (fun u : ℂ => invZetaQ q (1-u)) (-(finiteEuler q 1)⁻¹) 0 := by
  have hi : HasDerivAt (fun u:ℂ => 1-u) (-1) 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_sub 1
  have ho : HasDerivAt (invZetaQ q) (finiteEuler q 1)⁻¹ ((fun u:ℂ=>1-u) 0) := by
    simpa using invZetaQ_hasDerivAt_one q
  have hh := ho.comp 0 hi
  change HasDerivAt (fun u:ℂ=>invZetaQ q (1-u)) ((finiteEuler q 1)⁻¹ * (-1)) 0 at hh
  rw [mul_neg_one] at hh
  exact hh

/-- The two reciprocal zeta zeros force the mixed derivative to act only on those factors. -/
theorem mixed_derivative_zero_factors (F : ℂ → ℂ → ℂ) (g : ℂ → ℂ) (d : ℂ)
    (hg : HasDerivAt g d 0) (hg0 : g 0=0)
    (hFu : ∀ v, DifferentiableAt ℂ (fun u=>F u v) 0)
    (hFv : DifferentiableAt ℂ (fun v=>F 0 v) 0) :
    deriv (fun v => deriv (fun u => F u v * g u * g v) 0) 0 = F 0 0 * d^2 := by
  have hinner (v:ℂ) : deriv (fun u=>F u v*g u*g v) 0 = F 0 v*d*g v := by
    have h := ((hFu v).hasDerivAt.mul hg).mul_const (g v)
    simpa [hg0] using h.deriv
  simp_rw [hinner]
  have h := (hFv.hasDerivAt.mul_const d).mul hg
  have hd := h.deriv
  change deriv (fun v=>F 0 v*d*g v) 0 = _ at hd
  simpa [hg0, pow_two, mul_assoc] using hd

theorem reflected_kernel_mixed_derivative (q : ℕ) (F : ℂ → ℂ → ℂ)
    (hFu : ∀ v, DifferentiableAt ℂ (fun u=>F u v) 0)
    (hFv : DifferentiableAt ℂ (fun v=>F 0 v) 0) :
    deriv (fun v => deriv (fun u => F u v * invZetaQ q (1-u) * invZetaQ q (1-v)) 0) 0 =
      F 0 0 / (finiteEuler q 1)^2 := by
  have h := mixed_derivative_zero_factors F (fun u=>invZetaQ q (1-u))
    (-(finiteEuler q 1)⁻¹) (reflected_reciprocal_hasDerivAt_zero q) (by simp) hFu hFv
  simpa [div_eq_mul_inv] using h

end
end RegularizedModelCoarseSource.GouReciprocalKernel
