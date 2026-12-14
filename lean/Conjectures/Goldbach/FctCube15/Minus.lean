import Conjectures.Goldbach.FctCube15.Jacobi
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace FctCube15

private theorem avoid_five {t v w : ℤ} (hvw : IsCoprime v w)
    (ht : t^2 = -(v*(v^4+30*v^2*w^2+45*w^4))+2*(w*(5*v^4+30*v^2*w^2+9*w^4))) :
    ¬ (5:ℤ) ∣ v-3*w ∧ IsCoprime 5 t := by
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hx : ¬ (5:ℤ) ∣ v-3*w := by
    rintro ⟨k, hk⟩
    have he : t^2 = 180*w^5 + 25*(-125*k^5-125*k^4*w+60*k^2*w^3+36*k*w^4) := by
      rw [ht, show v = 5*k+3*w by omega]
      ring
    obtain ⟨j,hj⟩ := hp.dvd_of_dvd_pow (show (5:ℤ) ∣ t^2 by omega)
    rw [hj,mul_pow] at he
    norm_num at he
    have hw : (5:ℤ) ∣ w := hp.dvd_of_dvd_pow (show (5:ℤ) ∣ w^5 by omega)
    exact hp.not_isUnit (hvw.isUnit_of_dvd' (by omega) hw)
  refine ⟨hx, hp.coprime_iff_not_dvd.mpr ?_⟩
  rintro ⟨j,hj⟩
  apply hx
  apply hp.dvd_of_dvd_pow (n := 5)
  refine ⟨-v^4*w+12*v^3*w^2-42*v^2*w^3+72*v*w^4-45*w^5-5*j^2, ?_⟩
  rw [hj] at ht
  linear_combination ht

private theorem quartic_character {v w : ℤ} (hp : v % 2 ≠ w % 2) (h3 : ¬ (3:ℤ) ∣ v)
    (h5 : ¬ (5:ℤ) ∣ v-3*w) :
    jacobiSym 15 (19*v^4-108*v^3*w+246*v^2*w^2-252*v*w^3+99*w^4).natAbs = -1 := by
  let r := 19*v^4-108*v^3*w+246*v^2*w^2-252*v*w^3+99*w^4
  have hid : 4*r = (v-3*w)^4 + 5*(6*(v-3*w)^2*(v-w)^2 + 9*(v-w)^4) := by
    unfold r
    ring
  have hpos : 0 ≤ r := by
    have h : 0 ≤ 4*r := by rw [hid]; positivity
    omega
  have hr5 : r % 5 = 4 := by
    have h : (v-3*w)^4 % 5 = 1 := by
      rw [← ((Int.mod_modEq (v-3*w) 5).pow 4).eq]
      rcases (show (v-3*w) % 5 = 1 ∨ (v-3*w) % 5 = 2 ∨
          (v-3*w) % 5 = 3 ∨ (v-3*w) % 5 = 4 by omega) with a|a|a|a <;> rw [a] <;> decide
    omega
  have hr3 : r % 3 = 1 := by
    have h : v^4 % 3 = 1 := by
      rw [← ((Int.mod_modEq v 3).pow 4).eq]
      rcases (show v % 3 = 1 ∨ v % 3 = 2 by omega) with a|a <;> rw [a] <;> decide
    have he : r = v^4 + 3*(6*v^4-36*v^3*w+82*v^2*w^2-84*v*w^3+33*w^4) := by
      unfold r
      ring
    omega
  have hr4 : r % 4 = 3 := by
    have h : (v^2+w^2)^2 % 4 = 1 := by
      have he : (v^2+w^2) % 2 = 1 := by
        rw [Int.add_emod,sq,sq,Int.mul_emod,Int.mul_emod w w]
        rcases (show v % 2 = 1 ∧ w % 2 = 0 ∨ v % 2 = 0 ∧ w % 2 = 1 by omega)
          with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
      rw [sq, Int.mul_emod]
      rcases (show (v^2+w^2) % 4 = 1 ∨ (v^2+w^2) % 4 = 3 by omega) with a|a <;>
        rw [a] <;> decide
    have he : r = 19*(v^2+w^2)^2 + 4*(-27*v^3*w+52*v^2*w^2-63*v*w^3+20*w^4) := by
      unfold r
      ring
    omega
  change jacobiSym 15 r.natAbs = -1
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
  change jacobiSym 15 (r.natAbs % 60) = -1
  rw [show r.natAbs % 60 = 19 by omega]
  norm_num

theorem no_neg_one {s t v w : ℤ} (hc : IsCoprime s t) (hvw : IsCoprime v w)
    (hp : v % 2 ≠ w % 2) (h3 : ¬ (3:ℤ) ∣ v)
    (hs : s^2 = 7*(v*(v^4+30*v^2*w^2+45*w^4))-12*(w*(5*v^4+30*v^2*w^2+9*w^4)))
    (ht : t^2 = -(v*(v^4+30*v^2*w^2+45*w^4))+2*(w*(5*v^4+30*v^2*w^2+9*w^4))) : False := by
  obtain ⟨hx,ht5⟩ := avoid_five hvw ht
  refine no_norm (ht5.mul_left hc) (quartic_character hp h3 hx) ⟨10*(v-3*w), ?_⟩
  rw [mul_pow, hs, ht]
  ring

end FctCube15
