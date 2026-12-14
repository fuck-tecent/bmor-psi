import Conjectures.Goldbach.FctCube9.C9CubicStrip
open NumberField FctCube9.Rational
namespace FctCube9.PureCubic

theorem gamma_sq {U D Y : ℤ} (hc : IsCoprime U D) (he : Y^2=P U D) :
    ∃ z : 𝓞 K, γ U D = z^2 ∨ γ U D = e*z^2 := by
  let : IsPrincipalIdealRing (𝓞 K) := cubic_pid
  obtain ⟨x,hx⟩ := cut_sq U D
  have hcop := strip_coprime hc he hx
  have hsq : cut U D^2*(x*δ U D) = (Y:𝓞 K)^2 := by
    rw [← mul_assoc,← hx,gamma_delta,← he,Int.cast_pow]
  have hcut : cut U D ∣ (Y:𝓞 K) :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp ⟨x*δ U D,hsq.symm⟩
  obtain ⟨y,hy⟩ := hcut
  rw [hy,mul_pow] at hsq
  have hs := mul_left_cancel₀ (pow_ne_zero _ (cut_ne U D)) hsq
  obtain ⟨t,ht⟩ := exists_associated_pow_of_mul_eq_pow' hcop hs
  apply extract_associated _ ((norm_gamma U D).symm ▸ he ▸ sq_nonneg Y)
  refine ⟨cut U D*t,?_⟩
  rw [mul_pow,hx]
  exact ht.mul_left _

theorem sq_expansion (r s t : ℤ) :
    ((r:𝓞 K)+s*A+t*A^2)^2 = (sqC r s t:𝓞 K) + sqD r s t*A + sqE r s t*A^2 := by
  unfold sqC sqD sqE
  push_cast
  linear_combination (2*(s:𝓞 K)*t+(A-3)*t^2)*A_relation

theorem sqrt_fiber {d U w Y : ℤ} (hd : d=1 ∨ d=3 ∨ d= -3) (_hw : 0<w) (hc : IsCoprime U w)
    (he : Y^2=U^3+9*d^2*U*w^4-18*d^3*w^6) :
    ∃ r s t : ℤ, sqC r s t=U-3*d*w^2 ∧ sqD r s t=0 ∧ sqE r s t=d*w^2 := by
  have he' : Y^2=P U (d*w^2) := by rw [he]; unfold P; ring
  obtain ⟨z,hz⟩ := gamma_sq (coprime_UD hd hc he') he'
  obtain ⟨r,s,t,rfl⟩ := integralCoordinates z
  rcases hz with hz|hz
  · refine ⟨r,s,t,coeff_unique _ _ _ _ _ _ ?_⟩
    rw [← sq_expansion,← hz]
    unfold γ θ
    push_cast; ring
  · have hd2 : d % 2=1 := by omega
    have hpar : U % 2=1 ∨ w % 2=1 := by
      by_contra h
      exact (show ¬IsUnit (2:ℤ) by decide) (hc.isRelPrime (by omega) (by omega))
    apply (no_cubic_unit_twist A A_relation coeff_unique U w d hd2 hpar r s t _).elim
    rw [← show e = A^2+3*A-5 by rfl,← hz]
    unfold γ θ
    push_cast; ring


end FctCube9.PureCubic
