import Conjectures.Erdos.Ms19PortraitGap.Escape
import Conjectures.Erdos.Ms19PortraitGap.Poles

/-!
Quadratic differentials with simple or double poles, following the
push-forward identities in Buff and Tan, Theorem 3.1.
-/
noncomputable section
namespace Portrait.Area

variable {K : Type} [Field K] [CharZero K]

def transport (x a b : K) := a / (2*x) - 2*b / (2*x)^2

lemma part_push (c x a b z : ℂ) (hx : x ≠ 0) (hz : z ≠ 0)
    (he : quad c z ≠ quad c x) :
    part x a b z + part x a b (-z) =
      (2*z)^2 * (part (quad c x) (transport x a b) b (quad c z) -
        transport x a b / z^2) := by
  have h : z^2-x^2 ≠ 0 := sub_ne_zero.mpr (fun e => he (by simp [quad,e]))
  have h1 : z-x ≠ 0 := sub_ne_zero.mpr fun e => he (by rw [e])
  have h2 : -z-x ≠ 0 := sub_ne_zero.mpr fun e => he (by rw [← e]; simp [quad])
  unfold part transport quad
  rw [add_sub_add_right_eq_sub]
  field_simp
  ring

variable {ι : Type} [Fintype ι]

theorem obstruction (c : ℂ) (x a : ι → ℂ) (b : ℂ) (s : ι → ι) (hs : Function.Bijective s)
    (step : ∀ i, x (s i) = quad c (x i))
    (inj : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (scale : ∀ i, r (s i) = ‖2*x i‖*r i)
    (rule : ∀ i, a (s i) = transport (x i) (a i) b)
    (j : ι) (nonzero : b ≠ 0 ∨ a j ≠ 0) :
    ∑ i, a i ≠ 0 := by
  intro h
  refine no_density c x r s (fun z => ‖coeff x a b z‖) hr step scale (fun _ => norm_nonneg _)
    (continuous_coeff x a b) (coeff_far x a b inj j nonzero) (coeff_bound x a b r hr) ?_
  intro z hz he
  let e := Equiv.ofBijective s hs
  have push : coeff x a b z + coeff x a b (-z) = (2*z)^2 * coeff x a b (quad c z) := by
    unfold coeff
    rw [← Finset.sum_add_distrib]
    have eq (i : ι) : part (x i) (a i) b z + part (x i) (a i) b (-z) = (2*z)^2 *
        (part (x (e i)) (a (e i)) b (quad c z) - a (e i) / z^2) := by
      change _ = (2*z)^2 * (part (x (s i)) (a (s i)) b (quad c z) - a (s i)/z^2)
      rw [step,rule]
      exact part_push c (x i) _ _ _ (hn i) hz (by rw [← step]; exact he _)
    simp_rw [eq]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,
      Equiv.sum_comp e (fun i => part (x i) (a i) b (quad c z)),Equiv.sum_comp e a,h,
      zero_div,sub_zero]
  have hh := norm_add_le (coeff x a b z) (coeff x a b (-z))
  rw [push,norm_mul,norm_pow] at hh
  exact hh

end Portrait.Area
end
