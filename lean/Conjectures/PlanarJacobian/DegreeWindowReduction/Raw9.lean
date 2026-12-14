import Conjectures.PlanarJacobian.DegreeWindowReduction.Chart9
import Conjectures.PlanarJacobian.DegreeWindowReduction.Top9

namespace DegreeWindow
open Polynomial Polynomial.Bivariate
noncomputable section
variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
private theorem trim9 {f : k[X]} {n : ℕ} (hd : f.natDegree ≤ n+1)
    (hc : f.coeff (n+1) = 0) : f.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases (show n+1 ≤ j by omega).eq_or_lt with he | he
  · exact he ▸ hc
  · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt he)

omit [CharZero k] in
private theorem faceSquare9 :
    ((face9 k)^2).natDegree ≤ 18 ∧ ((face9 k)^2).coeff 18 = 1 := by
  have hr : (face9 k).natDegree ≤ 9 := by unfold face9; compute_degree!
  have he : (face9 k).coeff 9 = 1 := by
    rw [face9, coeff_X_pow_mul', ite_eq_left (by decide : 8 ≤ 9)]
    change (X + 1 : k[X]).coeff 1 = 1
    rw [coeff_add, coeff_X_one, coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero]
  rw [pow_two]
  exact ⟨natDegree_mul_le_of_le hr hr,
    (coeff_mul_add_eq_of_natDegree_le hr hr).trans (by rw [he, one_mul])⟩

private theorem topCancellation9 (p₅ p₄ p₃ : k[X]) (t : k)
    (h₅ : p₅.natDegree ≤ 18) (h₄ : p₄.natDegree ≤ 18) (h₃ : p₃.natDegree ≤ 18)
    (e₅ : p₅.coeff 18 = 6*t) (e₄ : p₄.coeff 18 = 15*t^2) (e₃ : p₃.coeff 18 = 20*t^3)
    (v₅ : X^13 ∣ p₅) (v₄ : X^10 ∣ p₄) (v₃ : X^7 ∣ p₃) :
    ∃ z a b : k[X], 6*z = p₅ ∧ 2*a = (face9 k)^2*p₄ - 15*z^2 ∧
    2*b = (face9 k)^4*p₃ - 8*a*z - 20*z^3 ∧
    a.natDegree ≤ 35 ∧ b.natDegree ≤ 53 ∧ X^26 ∣ a ∧ X^39 ∣ b := by
  let v := C ((2 : k)⁻¹)
  let v' := C ((6 : k)⁻¹)
  let z := v' * p₅
  let a := v * ((face9 k)^2*p₄ - 15*z^2)
  let b := v * ((face9 k)^4*p₃ - 8*a*z - 20*z^3)
  have hv : 2*v = 1 := by
    have := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (by norm_num : (2 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using this
  have hv' : 6*v' = 1 := by
    have := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (by norm_num : (6 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using this
  have hz : z.natDegree ≤ 18 := natDegree_mul_le_of_le (natDegree_C _).le h₅
  have ez : z.coeff 18 = t := by
    unfold z v'
    rw [coeff_C_mul, e₅, inv_mul_cancel_left₀ (by norm_num : (6 : k) ≠ 0)]
  have hnum (n : ℕ) : (n : k[X]).natDegree ≤ 0 := (natDegree_natCast n).le
  obtain ⟨hr,er⟩ := faceSquare9 (k := k)
  have hz2 : (z^2).natDegree ≤ 36 := natDegree_pow_le_of_le 2 hz
  have ez2 : (z^2).coeff 36 = t^2 := by
    rw [pow_two, pow_two]
    exact (coeff_mul_add_eq_of_natDegree_le hz hz).trans (by rw [ez])
  have ha : a.natDegree ≤ 35 := by
    have h : ((face9 k)^2*p₄ - 15*z^2).natDegree ≤ 35 := by
      apply trim9 (n := 35)
      · exact natDegree_sub_le_of_le (natDegree_mul_le_of_le hr h₄)
          (natDegree_mul_le_of_le (hnum 15) hz2)
      · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le hr h₄, coeff_ofNat_mul, er, e₄, ez2,
          one_mul, sub_self]
    exact natDegree_mul_le_of_le (natDegree_C _).le h
  have hb : b.natDegree ≤ 53 := by
    have hr4 : ((face9 k)^4).natDegree ≤ 36 := by
      rw [show 4 = 2+2 by decide, pow_add]
      exact natDegree_mul_le_of_le hr hr
    have er4 : ((face9 k)^4).coeff 36 = 1 := by
      rw [show 4 = 2+2 by decide, pow_add]
      exact (coeff_mul_add_eq_of_natDegree_le hr hr).trans (by rw [er, one_mul])
    have ez3 : (z^3).coeff 54 = t^3 := by
      rw [pow_succ z 2, pow_succ t 2]
      exact (coeff_mul_add_eq_of_natDegree_le hz2 hz).trans (by rw [ez2,ez])
    have hlow : (8*a*z).natDegree ≤ 53 :=
      natDegree_mul_le_of_le (natDegree_mul_le_of_le (hnum 8) ha) hz
    have h : ((face9 k)^4*p₃ - 8*a*z - 20*z^3).natDegree ≤ 53 := by
      apply trim9 (n := 53)
      · exact natDegree_sub_le_of_le (natDegree_sub_le_of_le
          (natDegree_mul_le_of_le hr4 h₃) hlow)
          (natDegree_mul_le_of_le (hnum 20) (natDegree_pow_le_of_le 3 hz))
      · rw [coeff_sub, coeff_sub, coeff_mul_add_eq_of_natDegree_le hr4 h₃, coeff_ofNat_mul,
          er4, e₃, ez3, coeff_eq_zero_of_natDegree_lt (hlow.trans_lt (by decide : 53 < 54)),
          one_mul, sub_zero, sub_self]
    exact natDegree_mul_le_of_le (natDegree_C _).le h
  have vr : X^8 ∣ face9 k := dvd_mul_right _ _
  have vz : X^13 ∣ z := dvd_mul_of_dvd_right v₅ v'
  have vbnd := lowBounds9 X p₄ p₃ z v _ v₄ v₃ vz vr
  refine ⟨z,a,b,?_,?_,?_,ha,hb,vbnd.1,vbnd.2⟩
  · unfold z; rw [← mul_assoc, hv', one_mul]
  · unfold a; rw [← mul_assoc, hv, one_mul]
  · unfold b; rw [← mul_assoc, hv, one_mul]

private theorem degreeFifteen9 {u : k} (hu : u ≠ 0) (f : k[X])
    (he : (face9 k)^20*f = rightDefect9 u) : f.natDegree = 15 := by
  have hd : (rightDefect9 u).natDegree = 195 := by
    unfold rightDefect9 quartic9
    compute_degree!
  have hr : (face9 k).natDegree = 9 := by unfold face9; compute_degree!
  have hn : (face9 k)^20*f ≠ 0 := by
    rw [he]
    exact ne_zero_of_natDegree_gt (n := 0) (by rw [hd]; decide)
  rw [← he, natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_pow, hr] at hd
  omega

private theorem rawObstruction9 [IsAlgClosed k] (P Q W : Polynomial (Polynomial k))
    {u : k} (hu : u ≠ 0) (l : k[X]) (hp : P.natDegree ≤ 6)
    (hp6 : P.coeff 6 = (face9 k)^2)
    (hY : (swap P).natDegree ≤ 18)
    (v₅ : X^13 ∣ P.coeff 5) (v₄ : X^10 ∣ P.coeff 4) (v₃ : X^7 ∣ P.coeff 3)
    (hW : W = Q^2-P^3-C l*P) (hw : W.natDegree ≤ 5)
    (hj : (jac9 P W).coeff 10 = 2*C (-455*u)*(face9 k)^3)
    (hJY : (swap (jac9 P W)).natDegree ≤ 27) : False := by
  have hw5 := degreeFifteen9 hu _ (rightFromBracket9 P W hp hw hp6 hj)
  have top : (P.coeff 6).coeff 18 = 1 := by rw [hp6]; exact (faceSquare9 (k := k)).2
  obtain ⟨t,e₅,e₄,e₃⟩ := topProfile9 P W hp hY top hw hw5 hJY
  have bound (i : ℕ) : (P.coeff i).natDegree ≤ 18 := by
    simpa only [swap_swap_apply] using transverseBound9 hY i
  obtain ⟨z,a,b,hz,ha,hb,da,db,va,vb⟩ :=
    topCancellation9 _ _ _ t (bound 5) (bound 4) (bound 3) e₅ e₄ e₃ v₅ v₄ v₃
  have hv : 2*C ((2 : k)⁻¹) = 1 := by
    have := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (by norm_num : (2 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using this
  obtain ⟨c,d,e,hc⟩ := centerShape9 P (face9 k) z a b _ hv hp hp6 hz ha hb
  have hr : face9 k ≠ 0 := by
    unfold face9
    exact mul_ne_zero (pow_ne_zero 8 X_ne_zero)
      (by simpa using X_sub_C_ne_zero (-1 : k))
  obtain ⟨q,hq,hq5⟩ := scaledDefect9 _ P Q W l _ z _ hr hv hW hw hc (approx9 a b c d e _)
  exact excludeRight9 hu P W hp hw hp6 hj a b c d e _ q da db va vb hq hq5

omit [CharZero k] in
private theorem shiftedHeight9 (P Q : Polynomial (Polynomial k)) (s a b l mu : k)
    (hp : (swap P).natDegree ≤ 18) (hq : (swap Q).natDegree ≤ 27)
    (hj : jac9 P Q = C (C mu)*X) :
    let p := P-C (C (-s))
    let q := Q-C (C a)*P-C (C b)
    (swap (jac9 p (q^2-p^3-C (C l)*p))).natDegree ≤ 27 := by
  have hq' : (swap (Q-C (C a)*P-C (C b))).natDegree ≤ 27 := by
    rw [map_sub, map_sub, map_mul, swap_C_C, swap_C_C]
    have hpa : (C (C a)*swap P).natDegree ≤ 18 := natDegree_mul_le_of_le (natDegree_C _).le hp
    exact natDegree_sub_le_of_le (natDegree_sub_le_of_le hq hpa) (natDegree_C _).le
  have hd : (swap (C (C mu)*X)).natDegree ≤ 0 := by
    rw [map_mul, swap_C_C, swap_Y]
    exact natDegree_mul_le_of_le (natDegree_C _).le (natDegree_C _).le
  have h₂ : (swap (2 : Polynomial (Polynomial k))).natDegree ≤ 0 := by
    simp only [map_ofNat, natDegree_ofNat, le_refl]
  dsimp only
  rw [reducedBracket9, shiftJac9, hj, map_mul, map_mul]
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le h₂ hq') hd

/-- The (9,27) chart with normalized right face, before any horizontal
translation of the top row. -/
theorem excludeRaw9 [IsAlgClosed k] (P Q : Polynomial (Polynomial k)) {mu : k} (hm : mu ≠ 0)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hp6 : P.coeff 6 = (face9 k)^2) (hq9 : Q.coeff 9 = (face9 k)^3)
    (hpY : ∀ i, (P.coeff i).natDegree ≤ 18) (hqY : ∀ i, (Q.coeff i).natDegree ≤ 27)
    (v₅ : X^13 ∣ P.coeff 5) (v₄ : X^10 ∣ P.coeff 4) (v₃ : X^7 ∣ P.coeff 3)
    (hj : jac9 P Q = C (C mu)*X) : False := by
  let u := mu / (-455)
  have hu : u ≠ 0 := div_ne_zero hm (by norm_num)
  have hjd : (jac9 P Q).natDegree ≤ 1 := by
    rw [hj]
    exact natDegree_mul_le_of_le (natDegree_C _).le natDegree_X_le
  have hjc : (jac9 P Q).coeff 1 = C (-455*u) := by
    rw [hj, coeff_C_mul_X, show -455*u = mu from mul_div_cancel₀ mu (by norm_num),
      ite_eq_left rfl]
  obtain ⟨s,a,b,l,hW⟩ := lowDefect9 P Q hp hq hp6 hq9 hjd
  have hd : (P-C (C (-s))).natDegree ≤ 6 :=
    natDegree_sub_le_of_le hp (natDegree_C _).le
  have hdY : (swap (P-C (C (-s)))).natDegree ≤ 18 := by
    rw [map_sub, swap_C_C]
    exact natDegree_sub_le_of_le (transposeBound9 hpY) (natDegree_C _).le
  refine rawObstruction9 (P-C (C (-s))) (Q-C (C a)*P-C (C b)) _ hu (C l)
    hd ?_ hdY ?_ ?_ ?_ rfl hW (shiftBracket10 P Q s a b l u hp hq hq9 hjd hjc)
    (shiftedHeight9 P Q s a b l mu (transposeBound9 hpY) (transposeBound9 hqY) hj)
  · rwa [constantShift9 P s 6 (by decide)]
  · rwa [constantShift9 P s 5 (by decide)]
  · rwa [constantShift9 P s 4 (by decide)]
  · rwa [constantShift9 P s 3 (by decide)]

end
end DegreeWindow
