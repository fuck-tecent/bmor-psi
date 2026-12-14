import Conjectures.Goldbach.Anon07Local.Base333

/- Fourier identities for complex input, using the character convention of
AllScalesEPSElliott. Compare Anon07Parity (for a real Liouville input).
The antiderivative calculation follows Joint2DFourierCore.lean (Apache-2.0).
-/
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

theorem orth333 (m : ℤ) :
    (∫ a in (0:ℝ)..1, additiveChar a m) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m; simp [additiveChar]
  · rw [ite_eq_right hm]
    let c : ℂ := 2 * (π : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hfun : (fun a : ℝ => additiveChar a m) = fun a : ℝ => Complex.exp (c * (a : ℂ)) := by
      ext a
      unfold additiveChar
      dsimp only [c]
      congr 1
      push_cast
      ring
    rw [hfun]
    have hderiv (a : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (a : ℂ))) a := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := a)).const_mul c).cexp.div_const c
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hc] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hderiv a)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have e : Complex.exp c = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩; unfold c; ring
    simp [e]

variable (f g : ℕ → ℂ) (X : ℕ)
theorem cF : Continuous (F f X) := by unfold F additiveChar; fun_prop
theorem cW : Continuous (W X) := by unfold W additiveChar; fun_prop

theorem add333 (u : ℝ) (n m : ℤ) :
    additiveChar u (n+m) = additiveChar u n * additiveChar u m := by
  simp [additiveChar, mul_add, add_mul, Complex.exp_add]

theorem neg333 (u : ℝ) (n : ℤ) :
    additiveChar (-u) n = conj (additiveChar u n) := by
  simp [additiveChar, ← Complex.exp_conj, map_ofNat]

theorem eOrth (n m : ℕ) :
    (∫ u in (0:ℝ)..1, additiveChar u n * conj (additiveChar u m)) =
      if n = m then 1 else 0 := by
  have h (u : ℝ) : additiveChar u n * conj (additiveChar u m) =
      additiveChar u ((n:ℤ) - m) := by
    rw [← neg333, sub_eq_add_neg, add333]
    simp [additiveChar]
  simp_rw [h]
  rw [orth333]; simp [sub_eq_zero]

theorem coeff333 (n : ℕ) (hn : n ∈ Icc 1 X) :
    (∫ u in (0:ℝ)..1, additiveChar u n * conj (F f X u)) = conj (f n) := by
  have h (u : ℝ) : additiveChar u n * conj (F f X u) =
      ∑ m ∈ Icc 1 X, conj (f m) * (additiveChar u n * conj (additiveChar u m)) := by
    simp only [F, map_sum, map_mul, mul_sum]
    exact sum_congr rfl (fun m _ => by ring)
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, eOrth]
    simp [hn]
  · intro m _
    unfold additiveChar
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem penergy (a : ℝ) :
    (∫ u in (0:ℝ)..1, ‖F (P a) X u‖ ^ 2) = (X:ℝ) := by
  have e (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h (u : ℝ) : ((‖F (P a) X u‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 X, P a n * (additiveChar u n * conj (F (P a) X u)) := by
    rw [e]
    simp only [F, sum_mul, mul_assoc]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ = ∑ _n ∈ Icc 1 X, (1 : ℂ) := by
        refine sum_congr rfl fun n hn => ?_
        rw [intervalIntegral.integral_const_mul, coeff333 _ _ n hn, ← e]
        simp [P, norm_additiveChar]
      _ = _ := by simp [Nat.card_Icc]
  · intro n _
    unfold F P additiveChar
    exact Continuous.intervalIntegrable (by fun_prop) _ _

def rect (N : ℕ) := (Icc 1 N) ×ˢ (Icc 1 N.sqrt)
theorem shift333 (a b : ℝ) :
    (∫ u in (0:ℝ)..1, F (P a) X u * W X.sqrt u * conj (F (P (-b)) (2*X) u)) =
      ∑ z ∈ rect X, P a z.1 * P b (z.1 + z.2^2) := by
  have h (u : ℝ) : F (P a) X u * W X.sqrt u * conj (F (P (-b)) (2*X) u) =
      ∑ z ∈ rect X, P a z.1 * (additiveChar u ((z.1 + z.2^2 : ℕ) : ℤ)
          * conj (F (P (-b)) (2*X) u)) := by
    rw [rect, F, W, sum_product, sum_mul, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun y _ => by simp only [Nat.cast_add, add333, mul_assoc]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl ?_
    rintro ⟨x,y⟩ hz
    simp only [rect, mem_product, mem_Icc] at hz
    have hy := (Nat.pow_le_pow_left hz.2.2 2).trans (Nat.sqrt_le' X)
    dsimp only
    rw [intervalIntegral.integral_const_mul, coeff333 _ (2*X) (x+y^2) (mem_Icc.mpr (by omega))]
    simp only [P, neg333, starRingEnd_self_apply]
  · intro z _
    unfold F P additiveChar
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end Sq333
end
