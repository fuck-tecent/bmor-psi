import Conjectures.Goldbach.FctCube15.Norm
import Conjectures.Goldbach.FctCube15.Jacobi
import Conjectures.Goldbach.FctCube15.Squares

namespace FctCube15
namespace EvenAux

private theorem swap {a r k : ℤ} (hr : 0 ≤ r) (hro : r % 2 = 1) (ha : a % 2 = 1)
    (he : r % 4 = 1 ∨ a % 4 = 1)
    (hj : jacobiSym r a.natAbs = k) : jacobiSym a r.natAbs = k := by
  have hq := jacobiSym.quadratic_reciprocity_if
    (by omega : a.natAbs % 2 = 1) (by omega : r.natAbs % 2 = 1)
  rw [Int.natAbs_of_nonneg hr, hj] at hq
  by_cases h : 0 ≤ a
  · rw [Int.natAbs_of_nonneg h, ite_eq_right (by omega)] at hq
    exact hq.symm
  have hjm : jacobiSym (-1) r.natAbs = (if r.natAbs % 4 = 1 then 1 else -1) := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-1) (r.natAbs % 4) = _
    rcases (show r.natAbs % 4 = 1 ∨ r.natAbs % 4 = 3 by omega) with e|e <;>
      rw [e] <;> norm_num
  have hx : a = -1*(a.natAbs:ℤ) := by omega
  rw [hx,jacobiSym.mul_left,hjm,← hq]
  split_ifs <;> simp <;> omega

private theorem square {x y : ℤ} (hc : IsCoprime x y) :
    jacobiSym (x^2) y.natAbs = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Int.isCoprime_iff_nat_coprime.mp hc

private theorem resid {v w s t : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hs3 : ¬(3:ℤ) ∣ s)
    (hv : v % 2 = 1) (hw : w % 8 = 2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w) :
    v % 3 = 1 ∧ (s^2+3*t^2=v*G v w → v % 4 = 3) ∧
      (s^2-3*t^2=v*G v w → v % 4 = 1) := by
  have h := modGH (w:=w) h3 (by omega)
  have g3 : G v w % 3 = 1 := h.1
  obtain ⟨g8,h8⟩ : G v w % 8 = 1 ∧ H v w % 8 = 5 := h.2.2.2 hv
  have pv : (v*G v w) % 3 = v % 3 := by rw [Int.mul_emod,g3,mul_one,Int.emod_emod]
  have pv' : (v*G v w) % 8 = v % 8 := by rw [Int.mul_emod,g8,mul_one,Int.emod_emod]
  have pw : (w*H v w) % 8 = 2 := by rw [Int.mul_emod,hw,h8]; decide
  have sp : s^2 % 3 = 1 := FctCube9.Quad.sq_mod3 s (by omega)
  have sp' : s^2 % 2 = s % 2 := FctCube9.Quad.sq_mod2 s
  have sq : s^2 % 4 = 0 := by
    have h : (2:ℤ) ∣ s := by omega
    exact Int.emod_eq_zero_of_dvd (pow_dvd_pow_of_dvd h 2)
  omega

private theorem branchA {s t v w : ℤ} (hc : IsCoprime v w) (h3 : v % 3 = 1)
    (hv : v % 4 = 3) (hw : w % 8 = 2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w) : False := by
  let r := v^2-2*v*w+3*w^2
  let a := v-6*w
  have hr : 0 ≤ r := by unfold r; nlinarith [sq_nonneg (v-w),sq_nonneg w]
  have hr4 : r % 4 = 1 := by
    have h : r ≡ (v % 4)^2 - 2*(v % 4)*(w % 4)+3*(w % 4)^2 [ZMOD 4] := by
      have u := (Int.mod_modEq v 4).symm
      have z := (Int.mod_modEq w 4).symm
      exact ((u.pow 2).sub ((u.mul_left 2).mul z)).add ((z.pow 2).mul_left 3)
    rw [h.eq,hv,show w % 4 = 2 by omega]; decide
  have ha : a % 12 = 7 := by unfold a; omega
  have hja : jacobiSym a r.natAbs = -1 := by
    apply swap hr (by omega) (by omega) (by omega)
    have hc3 : IsCoprime 3 a := Int.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hcw : IsCoprime w a := by
      rw [show a=v+(-6)*w by unfold a; ring]
      exact hc.symm.add_mul_right_right _
    have hmod : r ≡ 3*(3*w)^2 [ZMOD (a.natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
      exact ⟨-(v+4*w),by unfold r a; ring⟩
    rw [jacobiSym.mod_left' hmod,jacobiSym.mul_left,square (hc3.mul_left hcw),mul_one]
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd a.natAbs)]
    change jacobiSym 3 (a.natAbs % 12) = -1
    rcases (show a.natAbs % 12=7 ∨ a.natAbs % 12=5 by omega) with h|h <;> rw [h] <;> norm_num
  have hc2 : IsCoprime 2 r := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcw : IsCoprime w r := by
    rw [show r=v^2+w*(-2*v+3*w) by unfold r; ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have hm : (2*s)^2 ≡ a*(4*w^2)^2 [ZMOD (r.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    refine ⟨-2*(2*v^3 - 11*v^2*w + 32*v*w^2 + 7*w^3),?_⟩
    unfold r a
    unfold G at hs
    unfold H at ht
    linear_combination -4*hs + 6*ht
  have e := jacobiSym.mod_left' hm
  have hc4 : IsCoprime 4 r := hc2.pow_left (m:=2)
  rw [jacobiSym.pow_left, jacobiSym.mul_left a, square (hc4.mul_left hcw.pow_left), hja] at e
  nlinarith only [e,sq_nonneg (jacobiSym (2*s) r.natAbs)]

private theorem bmod {v w s : ℤ} (hv : v % 4 = 1) (hw : w % 8 = 2)
    (he : 2*s^2=2*(v*G v w)+3*(w*H v w)) :
    (2*v^2+3*v*w+3*w^2) % 32=20 ∨ (2*v^2+3*v*w+3*w^2) % 32=28 := by
  have g : G v w % 16 = 9 ∧ H v w % 16 = 13 := by
    have a := (Int.mod_modEq v 16).symm
    have b := (Int.mod_modEq w 16).symm
    have c := ((a.pow 2).mul_left 30).mul (b.pow 2)
    unfold G H
    rw [(((a.pow 4).add c).add ((b.pow 4).mul_left 45)).eq,
      ((((a.pow 4).mul_left 5).add c).add ((b.pow 4).mul_left 9)).eq]
    rcases (show v % 16=1 ∨ v % 16=5 ∨ v % 16=9 ∨ v % 16=13 by omega) with i|i|i|i <;>
      rcases (show w % 16=2 ∨ w % 16=10 by omega) with j|j <;> rw [i,j] <;> decide
  have g' : (v*G v w) % 16 = (9*v) % 16 := by
    rw [Int.mul_emod,g.1,Int.mul_emod 9,mul_comm]; rfl
  have k' : (w*H v w) % 32 = (13*w) % 32 := by
    obtain ⟨e,he⟩ : (2:ℤ) ∣ w := by omega
    obtain ⟨b,hb⟩ : (16:ℤ) ∣ H v w-13 := by omega
    rw [← Int.ModEq, Int.modEq_iff_dvd]
    exact ⟨-e*b,by rw [show H v w=16*b+13 by omega,he]; ring⟩
  have ss : s^2 % 16=0 ∨ s^2 % 16=1 ∨ s^2 % 16=4 ∨ s^2 % 16=9 := by
    rw [← ((Int.mod_modEq s 16).pow 2).eq]
    have h₀ := Int.emod_nonneg s (by decide : (16:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos s (by decide : (0:ℤ) < 16)
    interval_cases (s % 16) <;> decide
  have rm : 2*v^2+3*v*w+3*w^2 ≡ 10*v+3*w+4 [ZMOD 32] := by
    obtain ⟨i,hi⟩ : (4:ℤ) ∣ v-1 := by omega
    obtain ⟨j,hj⟩ : (8:ℤ) ∣ w-2 := by omega
    rw [Int.modEq_iff_dvd,show v=4*i+1 by omega,show w=8*j+2 by omega]
    exact ⟨-(i^2+3*i*j+6*j^2+3*j),by ring⟩
  rw [rm.eq]
  omega

private theorem branchB {s t v w : ℤ} (hc : IsCoprime v w) (h3 : v % 3 = 1)
    (hv : v % 4 = 1) (hw : w % 8 = 2) (ht : 2*t^2=w*H v w)
    (hs : s^2-3*t^2=v*G v w) : False := by
  have he : 2*s^2=2*(v*G v w)+3*(w*H v w) := by linear_combination 2*hs + 3*ht
  have hmod := bmod hv hw he
  let r := (2*v^2+3*v*w+3*w^2)/4
  let a := -(5*v+3*w)
  have hr4 : 4*r=2*v^2+3*v*w+3*w^2 := by unfold r; omega
  have hr : 0 ≤ r := by nlinarith [sq_nonneg (4*v+3*w),sq_nonneg w]
  have hr8 : r % 8 = 5 ∨ r % 8 = 7 := by omega
  have ha : a % 12 = 1 := by unfold a; omega
  have hja : jacobiSym a r.natAbs = 1 := by
    apply swap hr (by omega) (by omega) (by omega)
    have hc3 : IsCoprime v 3 := (Int.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have hcv : IsCoprime v a := by
      rw [show a=-(3*w)+v*(-5) by unfold a; ring]
      exact (hc3.mul_right hc).neg_right.add_mul_left_right _
    have hc4 : IsCoprime 4 a := (Int.prime_two.coprime_iff_not_dvd.mpr
      (by omega : ¬(2:ℤ) ∣ a)).pow_left (m:=2)
    have hm : 3*((2:ℤ)^2*r) ≡ (4*v)^2 [ZMOD (a.natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
      refine ⟨-2*v+3*w,?_⟩
      unfold a
      linear_combination -3*hr4
    have h3a : jacobiSym 3 a.natAbs = 1 := by
      rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd a.natAbs)]
      change jacobiSym 3 (a.natAbs % 12) = 1
      rcases (show a.natAbs % 12=1 ∨ a.natAbs % 12=11 by omega) with h|h <;> rw [h] <;> norm_num
    have ej := jacobiSym.mod_left' hm
    rw [jacobiSym.mul_left 3,jacobiSym.mul_left (2^2),h3a, square (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ a)),
      square (hc4.mul_left hcv),one_mul,one_mul] at ej
    exact ej
  have hc2 : IsCoprime 2 r := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hc3 : IsCoprime 3 r := by
    apply IsCoprime.of_mul_right_right (y:=4)
    rw [hr4,show 2*v^2+3*v*w+3*w^2=2*v^2+3*(v*w+w^2) by ring]
    exact ((Int.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬(3:ℤ)∣2)).mul_right
      (Int.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬(3:ℤ)∣v)).pow_right).add_mul_left_right _
  have hcw : IsCoprime w r := by
    obtain ⟨b,hb⟩ : (2:ℤ) ∣ w := by omega
    have hbc := hc.symm.of_isCoprime_of_dvd_left (show b ∣ w by rw [hb]; exact dvd_mul_left _ _)
    have h' : IsCoprime b (2*r) := by
      rw [show 2*r=v^2+b*(3*v+6*b) by rw [hb] at hr4; linarith]
      exact hbc.pow_right.add_mul_left_right _
    rw [hb]
    exact hc2.mul_left h'.of_mul_right_right
  have hm : (4*s)^2 ≡ -2*a*(3*w^2)^2 [ZMOD (r.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    let l := 4*v^3+24*v^2*w+78*v*w^2+27*w^3
    refine ⟨-8*l,?_⟩
    unfold a l
    unfold G H at he
    linear_combination -8*he + 2*(4*v^3+24*v^2*w+78*v*w^2+27*w^3)*hr4
  have hj2 : jacobiSym (-2) r.natAbs = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-2) (r.natAbs % 8) = -1
    rcases (show r.natAbs % 8=5 ∨ r.natAbs % 8=7 by omega) with h|h <;> rw [h] <;> norm_num
  have e := jacobiSym.mod_left' hm
  rw [jacobiSym.pow_left, jacobiSym.mul_left (-2*a),jacobiSym.mul_left (-2),
    square (hc3.mul_left hcw.pow_left), hja,hj2] at e
  nlinarith only [e,sq_nonneg (jacobiSym (4*s) r.natAbs)]

end EvenAux
open EvenAux

theorem evenH {s t v w m : ℤ} (_hc : IsCoprime s t) (hvw : IsCoprime v w)
    (h3 : ¬(3:ℤ) ∣ v) (hs3 : ¬(3:ℤ) ∣ s) (hv : v % 2 = 1)
    (hw : w=10*m^2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w) : m % 2 = 0 := by
  by_contra h
  have hw8 : w % 8 = 2 := by
    have hm := FctCube9.Quad.odd_sq_mod4 m (by omega)
    omega
  obtain ⟨h3',ha,hb⟩ := resid h3 hs3 hv hw8 ht hs
  rcases hs with h|h
  · exact branchA hvw h3' (ha h) hw8 ht h
  · exact branchB hvw h3' (hb h) hw8 ht h

end FctCube15
