import Conjectures.Goldbach.Anon16Fermat7p11.Part12Root

noncomputable section
namespace F711.J4
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem dseven (u : k[X]) : derivative^[7] u = 0 := by
  ext n
  rw [coeff_iterate_derivative, Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul,
    Nat.cast_mul, show (↑(Nat.factorial 7) : k) = 0 by decide,zero_mul,zero_mul,coeff_zero]

/- Seventh derivative of a two-component linear system with constant F.
All mixed Bell polynomial coefficients disappear in characteristic seven. -/
set_option maxHeartbeats 4000000 in
private theorem bell (F U V h : k[X]) (hc : derivative F = 0)
    (hu : derivative U = h*V) (hv : F*derivative V = h*U) :
    F^4 * V * (F^3 * derivative^[6] h + h^7) = 0 := by
  have h7 : (7:k[X]) = 0 := by simpa using CharP.cast_eq_zero k[X] 7
  have e1 : F^1 * (derivative (U)) = F*V*h := by
    rw [hu]; ring
  have e2 : F^2 * (derivative (derivative (U))) = F^2*V*(derivative (h)) + F*U*h^2 := by
    have e := congrArg (derivative (R := k)) e1
    simp only [derivative_mul,derivative_pow,hc,mul_zero,zero_mul,zero_add] at e
    norm_num [map_ofNat] at e
    linear_combination F * e + (F*h) * hv + (F * (0)) * hu
  have e3 : F^3 * (derivative (derivative (derivative (U)))) = F^3*V*(derivative (derivative (h))) + 3*F^2*U*h*(derivative (h)) + F^2*V*h^3 := by
    have e := congrArg (derivative (R := k)) e2
    simp only [derivative_mul,derivative_pow,derivative_add,hc,mul_zero,zero_mul,zero_add] at e
    norm_num [map_ofNat] at e
    linear_combination F * e + (F^2*(derivative (h))) * hv + (F * (F*h^2)) * hu
  have e4 : F^4 * (derivative (derivative (derivative (derivative (U))))) = F^4*V*(derivative (derivative (derivative (h)))) + 4*F^3*U*h*(derivative (derivative (h))) + 3*F^3*U*(derivative (h))^2 + 6*F^3*V*h^2*(derivative (h)) + F^2*U*h^4 := by
    have e := congrArg (derivative (R := k)) e3
    simp only [derivative_mul,derivative_pow,derivative_add,derivative_ofNat,hc,mul_zero,zero_mul,zero_add] at e
    norm_num [map_ofNat] at e
    linear_combination F * e + (F^3*(derivative (derivative (h))) + F^2*h^3) * hv + (F * (3*F^2*h*(derivative (h)))) * hu
  have e5 : F^5 * (derivative (derivative (derivative (derivative (derivative (U)))))) = F^5*V*(derivative (derivative (derivative (derivative (h))))) + 5*F^4*U*h*(derivative (derivative (derivative (h)))) + 10*F^4*U*(derivative (h))*(derivative (derivative (h))) + 10*F^4*V*h^2*(derivative (derivative (h))) + 15*F^4*V*h*(derivative (h))^2 + 10*F^3*U*h^3*(derivative (h)) + F^3*V*h^5 := by
    have e := congrArg (derivative (R := k)) e4
    simp only [derivative_mul,derivative_pow,derivative_add,derivative_ofNat,hc,mul_zero,zero_mul,zero_add] at e
    norm_num [map_ofNat] at e
    linear_combination F * e + (F^4*(derivative (derivative (derivative (h)))) + 6*F^3*h^2*(derivative (h))) * hv + (F * (4*F^3*h*(derivative (derivative (h))) + 3*F^3*(derivative (h))^2 + F^2*h^4)) * hu
  have e6 : F^6 * (derivative (derivative (derivative (derivative (derivative (derivative (U))))))) = F^6*V*(derivative (derivative (derivative (derivative (derivative (h)))))) + 6*F^5*U*h*(derivative (derivative (derivative (derivative (h))))) + 15*F^5*U*(derivative (h))*(derivative (derivative (derivative (h)))) + 10*F^5*U*(derivative (derivative (h)))^2 + 15*F^5*V*h^2*(derivative (derivative (derivative (h)))) + 60*F^5*V*h*(derivative (h))*(derivative (derivative (h))) + 15*F^5*V*(derivative (h))^3 + 20*F^4*U*h^3*(derivative (derivative (h))) + 45*F^4*U*h^2*(derivative (h))^2 + 15*F^4*V*h^4*(derivative (h)) + F^3*U*h^6 := by
    have e := congrArg (derivative (R := k)) e5
    simp only [derivative_mul,derivative_pow,derivative_add,derivative_ofNat,hc,mul_zero,zero_mul,zero_add] at e
    norm_num [map_ofNat] at e
    linear_combination F * e + (F^5*(derivative (derivative (derivative (derivative (h))))) + 10*F^4*h^2*(derivative (derivative (h))) + 15*F^4*h*(derivative (h))^2 + F^3*h^5) * hv + (F * (5*F^4*h*(derivative (derivative (derivative (h)))) + 10*F^4*(derivative (h))*(derivative (derivative (h))) + 10*F^3*h^3*(derivative (h)))) * hu
  have e7 : F^7 * (derivative (derivative (derivative (derivative (derivative (derivative (derivative (U)))))))) = F^7*V*(derivative (derivative (derivative (derivative (derivative (derivative (h))))))) + 7*F^6*U*h*(derivative (derivative (derivative (derivative (derivative (h)))))) + 21*F^6*U*(derivative (h))*(derivative (derivative (derivative (derivative (h))))) + 35*F^6*U*(derivative (derivative (h)))*(derivative (derivative (derivative (h)))) + 21*F^6*V*h^2*(derivative (derivative (derivative (derivative (h))))) + 105*F^6*V*h*(derivative (h))*(derivative (derivative (derivative (h)))) + 70*F^6*V*h*(derivative (derivative (h)))^2 + 105*F^6*V*(derivative (h))^2*(derivative (derivative (h))) + 35*F^5*U*h^3*(derivative (derivative (derivative (h)))) + 210*F^5*U*h^2*(derivative (h))*(derivative (derivative (h))) + 105*F^5*U*h*(derivative (h))^3 + 35*F^5*V*h^4*(derivative (derivative (h))) + 105*F^5*V*h^3*(derivative (h))^2 + 21*F^4*U*h^5*(derivative (h)) + F^4*V*h^7 := by
    have e := congrArg (derivative (R := k)) e6
    simp only [derivative_mul,derivative_pow,derivative_add,derivative_ofNat,hc,mul_zero,zero_mul,zero_add] at e
    norm_num [map_ofNat] at e
    linear_combination F * e + (F^6*(derivative (derivative (derivative (derivative (derivative (h)))))) + 15*F^5*h^2*(derivative (derivative (derivative (h)))) + 60*F^5*h*(derivative (h))*(derivative (derivative (h))) + 15*F^5*(derivative (h))^3 + 15*F^4*h^4*(derivative (h))) * hv + (F * (6*F^5*h*(derivative (derivative (derivative (derivative (h))))) + 15*F^5*(derivative (h))*(derivative (derivative (derivative (h)))) + 10*F^5*(derivative (derivative (h)))^2 + 20*F^4*h^3*(derivative (derivative (h))) + 45*F^4*h^2*(derivative (h))^2 + F^3*h^6)) * hu
  have hz : (derivative (derivative (derivative (derivative (derivative (derivative (derivative (U)))))))) = 0 := dseven U
  rw [hz, mul_zero] at e7
  change F^4 * V * (F^3 * (derivative (derivative (derivative (derivative (derivative (derivative (h))))))) + h^7) = 0
  linear_combination -e7 - (F^6*U*h*(derivative (derivative (derivative (derivative (derivative (h)))))) + 3*F^6*U*(derivative (h))*(derivative (derivative (derivative (derivative (h))))) + 5*F^6*U*(derivative (derivative (h)))*(derivative (derivative (derivative (h)))) + 3*F^6*V*h^2*(derivative (derivative (derivative (derivative (h))))) + 15*F^6*V*h*(derivative (h))*(derivative (derivative (derivative (h)))) + 10*F^6*V*h*(derivative (derivative (h)))^2 + 15*F^6*V*(derivative (h))^2*(derivative (derivative (h))) + 5*F^5*U*h^3*(derivative (derivative (derivative (h)))) + 30*F^5*U*h^2*(derivative (h))*(derivative (derivative (h))) + 15*F^5*U*h*(derivative (h))^3 + 5*F^5*V*h^4*(derivative (derivative (h))) + 15*F^5*V*h^3*(derivative (h))^2 + 3*F^4*U*h^5*(derivative (h))) * h7


private theorem cartier_zero (g : k[X]) (hd : g.natDegree ≤ 4)
    (he : derivative^[6] (p₀^3*g) + g^7 = 0) : g = 0 := by
  have hf : frobenius k 7 = RingHom.id k := by ext a; exact ZMod.pow_card a
  have step (i : ℕ) (h : (p₀^3*g).coeff (7*i+6) = 0) : g.coeff i = 0 := by
    have e := congrArg (fun t : k[X] => t.coeff (7*i)) he
    rw [coeff_add,coeff_iterate_derivative,h,smul_zero,zero_add,
      ← map_frobenius_expand 7,hf,Polynomial.map_id,coeff_expand_mul' (by decide),coeff_zero] at e
    exact e
  have hg (i : ℕ) (hi : 4 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have hp : p₀^3*g = g - 12*(g*X^11) + 48*(g*X^22) - 64*(g*X^33) := by
    unfold p₀
    ring
  have h0 : g.coeff 0 = 0 := by
    apply step
    norm_num [hp,coeff_mul_X_pow',hg 6 (by decide)]
  have h2 : g.coeff 2 = 0 := by
    apply step
    norm_num [hp,coeff_mul_X_pow',hg 20 (by decide),hg 9 (by decide)]
  have h3 : g.coeff 3 = 0 := by
    apply step
    norm_num [hp,coeff_mul_X_pow',hg 27 (by decide),hg 16 (by decide),hg 5 (by decide)]
  have h1 : g.coeff 1 = 0 := by
    apply step
    norm_num [hp,coeff_mul_X_pow',hg 13 (by decide),h2]
  have h4 : g.coeff 4 = 0 := by
    apply step
    norm_num [hp,coeff_mul_X_pow',hg 34 (by decide),hg 23 (by decide),hg 12 (by decide),h1]
  ext i
  rw [coeff_zero]
  by_cases hi : 4 < i
  · exact hg i hi
  interval_cases i <;> assumption

/-- Logarithmic derivatives of regular sections cannot have a nonzero
holomorphic numerator on the special fibre. -/
theorem log_root (z : A₀) (g : k[X]) (hd : g.natDegree ≤ 4)
    (ha : derivative z.re = g*z.im)
    (hb : p₀ * derivative z.im + 4 * derivative p₀ * z.im = g*z.re) :
    ∃ w : A₀, z = w^7 := by
  by_cases h : z.im = 0
  · apply seventh_root
    · rw [ha,h,mul_zero]
    · simp [h]
  have hf : derivative (p₀^7) = 0 := by
    rw [derivative_pow,show ((7:ℕ):k) = 0 by decide,map_zero,zero_mul,zero_mul]
  have hu : derivative (p₀^7*z.re) = p₀^3*g*(p₀^4*z.im) := by
    rw [derivative_mul,hf,ha]
    ring
  have hv : p₀^7 * derivative (p₀^4*z.im) = p₀^3*g*(p₀^7*z.re) := by
    rw [derivative_mul,derivative_pow]
    norm_num [map_ofNat]
    linear_combination p₀^10 * hb
  have e := bell _ _ _ _ hf hu hv
  have ee := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ sf0.ne_zero))
    (mul_ne_zero (pow_ne_zero _ sf0.ne_zero) h))
  have hzero := cartier_zero g hd (by
    apply mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero 7 sf0.ne_zero))
    rw [mul_zero,mul_add,← ee,mul_pow]
    ring)
  exact seventh_root z (by rw [ha,hzero,zero_mul]) (by rw [hb,hzero,zero_mul])

end F711.J4
end
