import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainParity
open scoped Classical
open Complex
open GouMainAnalytic GouMainParity GouParityRecovery
namespace GouArchimedeanKernel
noncomputable section

def Xi (z:ℂ) : ℂ := Complex.Gammaℂ z*Complex.cos ((Real.pi:ℂ)*z/2)

theorem difference_X (q:ℕ) [NeZero q] (s t:ℂ)
    (hs:0<s.re) (hs1:s.re<1) (ht:0<t.re) (ht1:t.re<1) :
    X q 0 s*X q 0 t-X q 1 s*X q 1 t=
      (q:ℂ)^(-(s+t-1))*Complex.Gammaℂ (1-t)*Complex.Gammaℂ (1-s)*
        Complex.sin ((Real.pi:ℂ)*(s+t-1)/2) := by
  have ha:0<(1-t).re:=by simp only [Complex.sub_re,Complex.one_re]; linarith
  have ha1:(1-t).re<1:=by simp only [Complex.sub_re,Complex.one_re]; linarith
  have hb:0<(1-s).re:=by simp only [Complex.sub_re,Complex.one_re]; linarith
  have hb1:(1-s).re<1:=by simp only [Complex.sub_re,Complex.one_re]; linarith
  have h0:=h_eq_reflected_X q 0 (1-t) (1-s) ha ha1 hb hb1
  have h1:=h_eq_reflected_X q 1 (1-t) (1-s) ha ha1 hb hb1
  simp only [sub_sub_cancel] at h0 h1
  rw [← h0,← h1,parity_denominator (1-t) (1-s) ha hb]
  rw [show (1-t)+(1-s)-1= -(s+t-1) by ring]
  have hc : (Real.pi:ℂ)*((1-t)+(1-s))/2=(Real.pi:ℂ)/2-(Real.pi:ℂ)*(s+t-1)/2 := by ring
  rw [hc,Complex.cos_sub,Complex.cos_pi_div_two,Complex.sin_pi_div_two]
  ring

theorem gammaC_triple (a b z:ℂ) (hab:a+b+z=1) :
    Complex.Gammaℂ a*Complex.Gammaℂ b*Complex.Gammaℂ z=
      4/(Real.pi:ℂ)*(Complex.Gamma a*Complex.Gamma b*Complex.Gamma z) := by
  have hp : (2*(Real.pi:ℂ))≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have he : (2*(Real.pi:ℂ))^(-a)*(2*(Real.pi:ℂ))^(-b)*(2*(Real.pi:ℂ))^(-z)=
      (2*(Real.pi:ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ hp,← Complex.cpow_add _ _ hp]
    rw [show -a+-b+-z=(-1:ℂ) by linear_combination -hab,Complex.cpow_neg_one]
  simp only [Complex.Gammaℂ_def]
  calc
    _ = 8*((2*(Real.pi:ℂ))^(-a)*(2*(Real.pi:ℂ))^(-b)*(2*(Real.pi:ℂ))^(-z))*
      (Complex.Gamma a*Complex.Gamma b*Complex.Gamma z) := by ring
    _ = _ := by rw [he]; ring

theorem difference_X_Xi (q:ℕ) [NeZero q] (s t:ℂ)
    (hs:0<s.re) (hs1:s.re<1) (ht:0<t.re) (ht1:t.re<1) (hst:1<s.re+t.re) :
    ((X q 0 s*X q 0 t-X q 1 s*X q 1 t)/2)*Xi (s+t-1)=
      (q:ℂ)^(-(s+t-1))*Complex.Gamma (1-s)*Complex.Gamma (1-t)/Complex.Gamma (1-(s+t-1)) := by
  let z:=s+t-1
  have hz:0<z.re:=by dsimp [z]; linarith
  have hz1:0<(1-z).re:=by dsimp [z]; linarith
  have hG:=Complex.Gamma_ne_zero_of_re_pos hz
  have hG1:=Complex.Gamma_ne_zero_of_re_pos hz1
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have hsin : Complex.sin ((Real.pi:ℂ)*z)≠0 := by
    intro he
    have hh:=Complex.Gamma_mul_Gamma_one_sub z
    rw [he,div_zero] at hh
    exact (mul_ne_zero hG hG1) hh
  have hreflect : Complex.Gamma z*Complex.Gamma (1-z)*Complex.sin ((Real.pi:ℂ)*z)=(Real.pi:ℂ) :=
    (eq_div_iff hsin).mp (Complex.Gamma_mul_Gamma_one_sub z)
  have htrig : Complex.sin ((Real.pi:ℂ)*z/2)*Complex.cos ((Real.pi:ℂ)*z/2)=
      Complex.sin ((Real.pi:ℂ)*z)/2 := by
    have hh:=Complex.sin_two_mul ((Real.pi:ℂ)*z/2)
    rw [show 2*((Real.pi:ℂ)*z/2)=(Real.pi:ℂ)*z by ring] at hh
    linear_combination -hh/2
  rw [difference_X q s t hs hs1 ht ht1]
  change ((q:ℂ)^(-z)*Complex.Gammaℂ (1-t)*Complex.Gammaℂ (1-s)*Complex.sin ((Real.pi:ℂ)*z/2)/2)*
    (Complex.Gammaℂ z*Complex.cos ((Real.pi:ℂ)*z/2))=_
  calc
    _ = (q:ℂ)^(-z)*(Complex.Gammaℂ (1-t)*Complex.Gammaℂ (1-s)*Complex.Gammaℂ z)*
      (Complex.sin ((Real.pi:ℂ)*z/2)*Complex.cos ((Real.pi:ℂ)*z/2))/2 := by ring
    _ = (q:ℂ)^(-z)*(4/(Real.pi:ℂ)*(Complex.Gamma (1-t)*Complex.Gamma (1-s)*Complex.Gamma z))*
      (Complex.sin ((Real.pi:ℂ)*z)/2)/2 := by rw [gammaC_triple (1-t) (1-s) z (by dsimp [z]; ring),htrig]
    _ = _ := by
      apply (eq_div_iff hG1).mpr
      calc
        _ = (q:ℂ)^(-z)*Complex.Gamma (1-s)*Complex.Gamma (1-t)*
          (Complex.Gamma z*Complex.Gamma (1-z)*Complex.sin ((Real.pi:ℂ)*z))/(Real.pi:ℂ) := by ring
        _ = _ := by rw [hreflect]; field_simp; dsimp [z]; ring

end
end GouArchimedeanKernel
