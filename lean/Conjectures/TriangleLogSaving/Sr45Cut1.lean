import Mathlib
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace SincBox

def ph (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def sn (u : ℝ) := if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u)

lemma avg_cos (v u : ℝ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, Real.cos ((v+x)*u))/(2 * Real.pi) =
      sn u * Real.cos (v*u) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases h : u = 0
  · subst u
    simp [sn]
    field_simp
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun x : ℝ => Real.sin ((v+x)*u)/u) _ ((by fun_prop : Continuous
        (fun x : ℝ => Real.cos ((v+x)*u))).intervalIntegrable _ _)]
  · rw [show (v+Real.pi)*u = v*u+Real.pi*u by ring,
        show (v+ -Real.pi)*u = v*u-Real.pi*u by ring,
        Real.sin_add,Real.sin_sub,sn,ite_eq_right h]
    field_simp
    ring
  · intro x _
    simpa [h] using ((((hasDerivAt_id' x).const_add v).mul_const u).sin.div_const u)

lemma waves (n : ℕ) (γ : Fin n → ℝ) (v : ℝ) :
    ‖∑ i : Fin n, ph (v * γ i)‖^2 =
      ∑ i : Fin n, ∑ j : Fin n, Real.cos (v * (γ i - γ j)) := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  rw [map_sum,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ph,ph,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
  have h : Complex.I * ((v*γ i:ℝ):ℂ) + -Complex.I * ((v*γ j:ℝ):ℂ) =
      ((v*(γ i-γ j):ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma sum_waves (n : ℕ) (γ : Fin n → ℝ) (v : ℝ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, ‖∑ i : Fin n, ph ((v+x) * γ i)‖^2) / (2*Real.pi) =
      ∑ i : Fin n, ∑ j : Fin n, sn (γ i - γ j) * Real.cos (v*(γ i - γ j)) := by
  simp_rw [waves]
  rw [integral_finsetSum,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum,Finset.sum_div]
    · exact Finset.sum_congr rfl fun _ _ => avg_cos _ _
    · intro _ _
      exact Continuous.integrableOn_Icc (by fun_prop)
  · intro _ _
    exact Continuous.integrableOn_Icc (by fun_prop)

end SincBox
end

theorem Conjectures.TriangleLogSaving.Sr45Cut1 : (
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let sincPi : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u)
∀ (n : ℕ) (γ : Fin n → ℝ) (L : ℝ) (r : ℤ),
  let U : ℝ → ℂ := fun x => ∑ i : Fin n, e (x * γ i)
  let V : ℝ := (∫ x in Set.Icc (-Real.pi) Real.pi, ‖U (L + 2 * Real.pi * (r : ℝ) + x)‖ ^ 2) / (2 * Real.pi)
  0 ≤ V ∧
  V = ∑ i : Fin n, ∑ j : Fin n,
    sincPi (γ i - γ j) * Real.cos ((L + 2 * Real.pi * (r : ℝ)) * (γ i - γ j))
) := by
  intro e sincPi n γ L r U V
  constructor
  · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · exact SincBox.sum_waves n γ (L+2*Real.pi*(r:ℝ))

