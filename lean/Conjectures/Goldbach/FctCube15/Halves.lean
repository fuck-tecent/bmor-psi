import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

namespace FctCube15

theorem halves {A x D n : ℤ} (hc : IsCoprime A (D*n)) (ho : A % 2 = 1)
    (he : A^2 - x^2 = 4*D*n^8) : ∃ u v : ℤ, IsCoprime u v ∧ u*v = D*n^8 ∧ u+v=A := by
  rw [mul_assoc] at he
  have ha : A^2 % 2 = 1 := by rw [sq, Int.mul_emod, ho]; decide
  have hx : x % 2 = 1 := by
    by_contra h
    have hz : x^2 % 2 = 0 := by rw [sq, Int.mul_emod, show x % 2 = 0 by omega]; decide
    omega
  let u := (A+x)/2
  let v := (A-x)/2
  have hu : 2*u = A+x := by unfold u; omega
  have hv : 2*v = A-x := by unfold v; omega
  have hs : u+v = A := by omega
  have hm : u*v = D*n^8 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    rw [show 4*(u*v) = (2*u)*(2*v) by ring, hu, hv, ← he]
    ring
  refine ⟨u,v,?_,hm,hs⟩
  have huv : IsCoprime (u+v) (u*v) := by
    rw [hs,hm]
    exact hc.of_mul_right_left.mul_right hc.of_mul_right_right.pow_right
  exact IsCoprime.of_add_mul_right_left (z:=1) (by simpa using huv.of_mul_right_right)

private theorem copShiftBase {a b K : ℤ} (hc : IsCoprime a b)
    (h3 : ¬ (3:ℤ) ∣ a) (h5 : ¬ (5:ℤ) ∣ a) (hK : (15:ℤ) ∣ K) :
    IsCoprime (a^4+K*b^4) (1125*b) := by
  have h : IsCoprime a 15 := by
    rw [show (15:ℤ) = 3*5 by decide]
    exact ((Int.prime_three.coprime_iff_not_dvd.mpr h3).mul_left
      ((Int.prime_iff_natAbs_prime.mpr (by decide : (5:ℤ).natAbs.Prime)).coprime_iff_not_dvd.mpr h5)).symm
  have hkb : (15:ℤ)*b ∣ K*b^4 :=
    mul_dvd_mul hK (dvd_pow_self _ (by decide : (4:ℕ) ≠ 0))
  obtain ⟨z,hz⟩ := hkb
  rw [hz]
  have hs : IsCoprime (a^4+15*b*z) (15*b) := (h.mul_right hc).pow_left.add_mul_left_left _
  refine (IsCoprime.of_isCoprime_of_dvd_right (hs.of_mul_right_left.pow_right (n:=3))
    (by decide : (1125:ℤ) ∣ 15^3)).mul_right hs.of_mul_right_right

theorem copShift {a b K D : ℤ} (hc : IsCoprime a b) (ha : a % 2=1)
    (h3 : ¬ (3:ℤ) ∣ a) (h5 : ¬ (5:ℤ) ∣ a) (hD : D=1125 ∨ D=18000) (hK : (30:ℤ) ∣ K) :
    IsCoprime (a^4+K*b^4) (D*b) := by
  have h := copShiftBase hc h3 h5 (dvd_trans (by decide : (15:ℤ) ∣ 30) hK)
  rcases hD with rfl|rfl
  · exact h
  rw [show (18000:ℤ) = 2^4 * 1125 by decide, mul_assoc]
  refine IsCoprime.mul_right (IsCoprime.pow_right ?_) h
  obtain ⟨z,hz⟩ := dvd_mul_of_dvd_left (dvd_trans (by decide : (2:ℤ) ∣ 30) hK) (b^4)
  rw [hz]
  exact (Int.prime_two.coprime_iff_not_dvd.mpr (show ¬ (2:ℤ) ∣ a by omega)).symm.pow_left.add_mul_left_left _

theorem copShift75 {a b : ℤ} (hc : IsCoprime a b)
    (h3 : ¬ (3:ℤ) ∣ a) (h5 : ¬ (5:ℤ) ∣ a) :
    IsCoprime (a^4+75*b^4) (1125*b) :=
  copShiftBase hc h3 h5 (by decide)

end FctCube15
