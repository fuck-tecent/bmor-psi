import Conjectures.Goldbach.Anon16Fermat5p13.A027
import Conjectures.Goldbach.Anon16Fermat5p13.A095

/- Adapted from Anon16Fermat5p11.Part098 by bangbangcow. -/
namespace F513Half.COverlap
open Polynomial CLocalTwo F513Profile
open LocalTwo (B)

theorem norm_error (G t e : Integral) (r : ℕ) (h : G = t+2^r*e) :
    ∃ W : B[X], G.norm = t.norm + 2^r*W := by
  rw [←map_ofNat affine 2,←map_pow] at h
  have hre : G.re = t.re+2^r*e.re := by
    rw [h]
    change t.re + (2^r*e.re+(X^13+5^12)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  have him : G.im = t.im+2^r*e.im := by
    rw [h]
    change t.im + (2^r*e.im+0*e.re+(-15625)*0*e.im) = _
    simp only [mul_zero,zero_mul,add_zero]
  refine ⟨2*t.re*e.re - 15625*(t.re*e.im+t.im*e.re) - 2*(X^13+5^12)*t.im*e.im + 2^r*e.norm,?_⟩
  simp only [QuadraticAlgebra.norm_def,hre,him]
  ring

theorem close_constant_mul {q F T : B[X]} (hq : q.Monic) (hF : F.natDegree ≤ q.natDegree)
    (hd : q ∣ T) {r : ℕ} {W : B[X]} (h : F = T + 2^r*W) :
    ∃ c : B, ∃ R : B[X], F = C c*q + 2^r*R := by
  have hd0 : (F /ₘ q).natDegree = 0 := by
    rw [natDegree_divByMonic F hq,Nat.sub_eq_zero_of_le hF]
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd0
  have hmod : F %ₘ q = 2^r*(W %ₘ q) := by
    rw [h, add_modByMonic, (modByMonic_eq_zero_iff_dvd hq).mpr hd,zero_add,
      ← map_ofNat (C:B →+* B[X]) 2,←map_pow,C_mul',C_mul',smul_modByMonic]
  refine ⟨c,W %ₘ q,?_⟩
  rw [hc,←hmod,mul_comm,add_comm,modByMonic_add_div]

theorem normCoeff (G H t e : Integral) (q : B[X]) (ε : B) (k : ℕ)
    (hq : q.Monic) (hG : G.norm.natDegree ≤ q.natDegree) (hd : q ∣ t.norm)
    (h : G=t+2^(k+1)*e) (hTop : TopAgree k q.natDegree H.norm G.norm)
    (hε : H.norm.coeff q.natDegree=ε) :
    TopAgree k q.natDegree H.norm (C ε*q) := by
  obtain ⟨W,hw⟩ := norm_error G t e (k+1) h
  obtain ⟨c,R,hc⟩ := close_constant_mul hq hG hd hw
  have hu := hTop.trans (top_of_deep (by omega) hc)
  have he := hu q.natDegree (by omega)
  rw [hε,coeff_C_mul,hq.coeff_natDegree,mul_one] at he
  apply hu.trans
  intro i _
  rw [coeff_C_mul,coeff_C_mul,←sub_mul]
  exact dvd_mul_of_dvd_left (dvd_sub_comm.mp he) _

end F513Half.COverlap
