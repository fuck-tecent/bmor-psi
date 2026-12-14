import Conjectures.Goldbach.FctCube15.Norm
import Conjectures.Goldbach.FctCube15.Jacobi
import Conjectures.Goldbach.FctCube15.Squares

namespace FctCube15

private theorem square_mod_four (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega)
    with e|e|e|e <;> rw [e] <;> decide

private theorem plus_residues {s t v w : ℤ} (h3 : ¬ (3:ℤ) ∣ v)
    (hv : v % 2 = 1) (hw : w % 2 = 0)
    (hs : s^2-3*t^2=7*(v*G v w)+12*(w*H v w))
    (ht : 2*t^2=4*(v*G v w)+7*(w*H v w)) :
    v % 4 = 3 ∧ (w % 8 = 2 ∨ w % 8 = 4) := by
  obtain ⟨hg,hh⟩ : G v w % 8 = 1 ∧ H v w % 8 = 5 :=
    (modGH (w:=w) h3 (by omega)).2.2.2 hv
  have p : (v * G v w) % 8 = v % 8 := by
    rw [Int.mul_emod, hg, mul_one, Int.emod_emod]
  have q : (w * H v w) % 8 = (5*w) % 8 := by
    rw [Int.mul_emod w, hh, Int.mul_emod 5 w, mul_comm]
    rfl
  have := square_mod_four s
  have := square_mod_four t
  omega

private theorem form_residues {v w : ℤ} (hv : v % 4 = 3)
    (hw : w % 8 = 2 ∨ w % 8 = 4) :
    ((v^2+3*v*w+3*w^2) % 8 = 7 ∧ (v+w) % 4 = 1) ∨
      (v^2+3*v*w+3*w^2) % 8 = 5 := by
  have hm : (v^2+3*v*w+3*w^2) % 8 =
      ((v % 8)^2+3*(v % 8)*(w % 8)+3*(w % 8)^2) % 8 := by
    have a := (Int.mod_modEq v 8).symm
    have b := (Int.mod_modEq w 8).symm
    exact ((a.pow 2).add ((a.mul_left 3).mul b)).add ((b.pow 2).mul_left 3)
  rw [hm]
  rcases hw with e|e
  · left
    refine ⟨?_, by omega⟩
    rcases (show v % 8 = 3 ∨ v % 8 = 7 by omega) with a|a <;> rw [a,e] <;> decide
  · right
    rcases (show v % 8 = 3 ∨ v % 8 = 7 by omega) with a|a <;> rw [a,e] <;> decide

private theorem swap_character {a r : ℤ} (hr : 0 ≤ r) (hro : r % 2 = 1) (ha : a % 2 = 1)
    (he : r % 4 = 1 ∨ a % 4 = 1)
    (hj : jacobiSym r a.natAbs = 1) : jacobiSym a r.natAbs = 1 := by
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
  split_ifs <;> norm_num <;> omega

private theorem square_character {x y : ℤ} (hc : IsCoprime x y) :
    jacobiSym (x^2) y.natAbs = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Int.isCoprime_iff_nat_coprime.mp hc

theorem no_plus_four {s t v w : ℤ} (hc : IsCoprime v w) (h3 : ¬ (3:ℤ) ∣ v)
    (hv : v % 2 = 1) (hw : w % 2 = 0)
    (hs : s^2-3*t^2=7*(v*G v w)+12*(w*H v w))
    (ht : 2*t^2=4*(v*G v w)+7*(w*H v w)) : False := by
  let r := v^2+3*v*w+3*w^2
  have hr : 0 ≤ r := by
    unfold r
    nlinarith [sq_nonneg (2*v+3*w), sq_nonneg w]
  obtain ⟨ha,hb⟩ := plus_residues h3 hv hw hs ht
  have h8 : (r % 8 = 7 ∧ (v+w) % 4 = 1) ∨ r % 8 = 5 := form_residues ha hb
  have hro : r % 2 = 1 := by omega
  have hj2 : jacobiSym (-2) r.natAbs = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-2) (r.natAbs % 8) = -1
    rcases (show r.natAbs % 8 = 7 ∨ r.natAbs % 8 = 5 by omega) with e|e <;>
      rw [e] <;> norm_num
  have hjv : jacobiSym (v+w) r.natAbs = 1 := by
    apply swap_character hr hro (by omega) (by omega)
    have hmod : r ≡ w^2 [ZMOD ((v+w).natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
      exact ⟨-(v+2*w), by unfold r; ring⟩
    rw [jacobiSym.mod_left' hmod]
    exact square_character (by simpa using (hc.add_mul_right_left 1).symm)
  have hc3 : IsCoprime 3 r := by
    rw [show r=v^2+3*(v*w+w^2) by unfold r; ring]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr h3).pow_right.add_mul_left_right _
  have hcw : IsCoprime w r := by
    rw [show r=v^2+w*(3*v+3*w) by unfold r; ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have hmod : (2*t)^2 ≡ -2*(v+w)*(3*w^2)^2 [ZMOD (r.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    refine ⟨-2*(4*v^3+23*v^2*w+39*v*w^2+24*w^3), ?_⟩
    unfold r
    unfold G H at ht
    linear_combination -2*ht
  have hj := jacobiSym.mod_left' hmod
  rw [jacobiSym.pow_left, jacobiSym.mul_left (-2*(v+w)), jacobiSym.mul_left (-2),
    square_character (hc3.mul_left hcw.pow_left), hjv, hj2] at hj
  nlinarith only [hj, sq_nonneg (jacobiSym (2*t) r.natAbs)]

end FctCube15
