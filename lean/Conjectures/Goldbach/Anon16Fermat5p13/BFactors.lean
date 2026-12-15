import Conjectures.Goldbach.Anon16Fermat5p13.BLucas
import Conjectures.Goldbach.Anon16Fermat5p13.BClass

noncomputable section
namespace F513Real

def Kap : R := lam^5-5*lam^4+12*lam^3-14*lam^2+7*lam-1

def Q (b d : R) : R :=
  b^6+7*lam*b^5*d+14*lam^2*b^4*d^2+12*lam^3*b^3*d^3+
  5*lam^4*b^2*d^4+lam^5*b*d^5+Kap*d^6

def D (c : R) : R :=
  -6*c^5+35*lam*c^4-56*lam^2*c^3+36*lam^3*c^2-10*lam^4*c+lam^5

theorem Q_id (b d : R) : H b (lam*d)=13*Q b d := by
  unfold H Q Kap
  linear_combination d^6*lam_eq

theorem Q_coprime {b d z : R} (hc : IsCoprime z b) (hd : z ∣ d) :
    IsCoprime z (Q b d) := by
  obtain ⟨e,rfl⟩ := hd
  rw [show Q b (z*e)=b^6+z*(e*(7*lam*b^5+14*lam^2*b^4*(z*e)+12*lam^3*b^3*(z*e)^2+
      5*lam^4*b^2*(z*e)^3+lam^5*b*(z*e)^4+Kap*(z*e)^5)) by unfold Q; ring]
  exact hc.pow_right.add_mul_left_right _

def c2 : R := lam^5-9*lam^4+29*lam^3-40*lam^2+22*lam-3

theorem c2inv : c2*(4-lam)=1 := by unfold c2; linear_combination -lam_eq

theorem c2diff : IsUnit (1-c2) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨lam^5-10*lam^4+35*lam^3-51*lam^2+29*lam-3,?_⟩
  unfold c2
  linear_combination (-lam^4+6*lam^3-11*lam^2+7*lam-1)*lam_eq

theorem Q_root1 : Q (-1) 1=0 ∧ IsUnit (D 1) := by
  constructor
  · unfold Q Kap; ring
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨lam^5-11*lam^4+44*lam^3-77*lam^2+55*lam-11,?_⟩
    unfold D
    linear_combination (lam^4-8*lam^3+21*lam^2-20*lam+5)*lam_eq

private theorem c2prod (i j : ℕ) :
    c2^i*(4-lam)^(i+j)=(4-lam)^j := by
  rw [pow_add,←mul_assoc,←mul_pow,c2inv,one_pow,one_mul]

theorem Q_root2 : Q (-c2) 1=0 ∧ IsUnit (D c2) := by
  have h : 4-lam ≠ 0 := fun hh => one_ne_zero (by rw [← c2inv,hh,mul_zero])
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 6 h)
    have hs : Q (-c2) 1*(4-lam)^6 = 1-7*lam*(4-lam)+14*lam^2*(4-lam)^2-
        12*lam^3*(4-lam)^3+5*lam^4*(4-lam)^4-lam^5*(4-lam)^5+Kap*(4-lam)^6 := by
      unfold Q
      linear_combination c2prod 6 0 - 7*lam*c2prod 5 1 + 14*lam^2*c2prod 4 2 -
        12*lam^3*c2prod 3 3 + 5*lam^4*c2prod 2 4 - lam^5*c2prod 1 5
    rw [hs,zero_mul]
    unfold Kap
    linear_combination (lam^5-15*lam^4+92*lam^3-290*lam^2+471*lam-315)*lam_eq
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨(4-lam)^5*(2-lam),?_⟩
    have hs : D c2*(4-lam)^5 = -6+35*lam*(4-lam)-56*lam^2*(4-lam)^2+
        36*lam^3*(4-lam)^3-10*lam^4*(4-lam)^4+lam^5*(4-lam)^5 := by
      unfold D
      linear_combination -6*c2prod 5 0 + 35*lam*c2prod 4 1 - 56*lam^2*c2prod 3 2 +
        36*lam^3*c2prod 2 3 - 10*lam^4*c2prod 1 4
    rw [←mul_assoc,hs]
    linear_combination (lam^5-9*lam^4+28*lam^3-35*lam^2+15*lam-1)*lam_eq

set_option maxHeartbeats 800000 in
theorem Q_factor {b d c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) (hb : IsCoprime b d) :
    ∃ z : R, Q b d = (b+c*d)*z ∧ IsCoprime (b+c*d) z := by
  let t := b+c*d
  let w := t^4 + (7*lam-6*c)*t^3*d + (15*c^2-35*lam*c+14*lam^2)*t^2*d^2 +
    (-20*c^3+70*lam*c^2-56*lam^2*c+12*lam^3)*t*d^3 +
    (15*c^4-70*lam*c^3+84*lam^2*c^2-36*lam^3*c+5*lam^4)*d^4
  refine ⟨D c*d^5+t*w,?_,?_⟩
  · have h0 := hc.1
    unfold w t Q D
    unfold Q at h0
    linear_combination d^6*h0
  · have h1 : IsCoprime t d := hb.add_mul_right_left _
    have h2 : IsCoprime t (D c) := by
      obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hc.2
      exact ⟨0,v,by rw [zero_mul,zero_add,mul_comm,hv]⟩
    exact (h2.mul_right h1.pow_right).add_mul_left_right _

theorem Q_extract {b d z : R} (hb : IsCoprime b d) (hz : Associated (z^13) (Q b d))
    {c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) : ∃ x : R, Associated (x^13) (b+c*d) := by
  let _ := pid
  obtain ⟨k,hk,hcp⟩ := Q_factor hc hb
  rw [hk] at hz
  exact exists_associated_pow_of_associated_pow_mul hcp hz

end F513Real
