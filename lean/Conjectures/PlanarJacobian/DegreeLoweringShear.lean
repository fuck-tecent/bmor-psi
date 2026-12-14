import Mathlib

/-!
The coefficient argument below specializes the proof of
`Conjectures.PlanarJacobian.WeightedLeadingBracket` by @zhupengshao-star,
commit 01c1a80c0d87b9c0904a0991f1db467c89a22f60, to ordinary total degree.
-/

namespace ShearTop

open MvPolynomial Finsupp

variable {k : Type*} [Field k]

private theorem top_partial_product_coeff (P Q : MvPolynomial (Fin 2) k)
    (i j : Fin 2) (d : Fin 2 →₀ ℕ) :
    (pderiv i (homogeneousComponent P.totalDegree P) *
      pderiv j (homogeneousComponent Q.totalDegree Q)).coeff d =
      if d.degree + 2 = P.totalDegree + Q.totalDegree then
        (pderiv i P * pderiv j Q).coeff d else 0 := by
  classical
  simp only [coeff_mul]
  have summand (x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d) :
      (pderiv i (homogeneousComponent P.totalDegree P)).coeff x.1 *
        (pderiv j (homogeneousComponent Q.totalDegree Q)).coeff x.2 =
      if d.degree + 2 = P.totalDegree + Q.totalDegree then
        (pderiv i P).coeff x.1 * (pderiv j Q).coeff x.2 else 0 := by
    have he := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    rw [map_add] at he
    simp only [coeff_pderiv, coeff_homogeneousComponent, map_add, degree_single]
    by_cases hp : P.coeff (x.1 + single i 1) = 0
    · simp [hp, apply_ite]
    by_cases hq : Q.coeff (x.2 + single j 1) = 0
    · simp [hq]
    have hp' : (x.1 + single i 1).degree ≤ P.totalDegree :=
      le_totalDegree (MvPolynomial.mem_support_iff.mpr hp)
    have hq' : (x.2 + single j 1).degree ≤ Q.totalDegree :=
      le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
    simp only [map_add, degree_single] at hp' hq'
    split_ifs <;> first | rfl | omega | simp_all
  rw [Finset.sum_congr rfl summand]
  split <;> simp_all

theorem leading_bracket_zero (P Q : MvPolynomial (Fin 2) k)
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (hdeg : 2 < P.totalDegree + Q.totalDegree) :
    let U := homogeneousComponent P.totalDegree P
    let V := homogeneousComponent Q.totalDegree Q
    pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V = 0 := by
  classical
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hJ
  dsimp only
  ext d
  rw [coeff_sub, top_partial_product_coeff, top_partial_product_coeff]
  change _ - _ = (0 : k)
  split_ifs with hd
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_add] at hd
      omega
    simpa only [coeff_sub, coeff_C_of_ne_zero hd0] using
      congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff d) hc
  · simp

end ShearTop

namespace ShearProof
open MvPolynomial
abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k

noncomputable def dehom {k : Type*} [Field k] (H : A k) : Polynomial k :=
  aeval (![Polynomial.X,1] : Fin 2 → Polynomial k) H

private lemma derivative_dehom {k : Type*} [Field k] (H : A k) :
    (dehom H).derivative = dehom (pderiv 0 H) := by
  unfold dehom
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    fin_cases i <;> simp [Polynomial.derivative_mul,hf]
    ring

private lemma euler_dehom {k : Type*} [Field k] {H : A k} {d : ℕ} (hh : H.IsHomogeneous d) :
    Polynomial.X * (dehom H).derivative + dehom (pderiv 1 H) = (d : Polynomial k) * dehom H := by
  have h := congrArg (aeval (![Polynomial.X,1] : Fin 2 → Polynomial k)) hh.sum_X_mul_pderiv
  rw [derivative_dehom]
  simpa [Fin.sum_univ_two,nsmul_eq_mul,dehom] using h

theorem dehom_differential {k : Type*} [Field k] [CharZero k] {U V : A k} {m r : ℕ}
    (hm : 0 < m) (hU : U.IsHomogeneous m) (hV : V.IsHomogeneous (m*r))
    (hjac : pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V = 0) :
    (dehom V).derivative * dehom U =
      Polynomial.C (r:k) * (dehom U).derivative * dehom V := by
  have juv := congrArg (aeval (![Polynomial.X,1] : Fin 2 → Polynomial k)) hjac
  change _ = aeval _ (0 : A k) at juv
  simp only [map_zero,map_sub,map_mul] at juv
  change dehom (pderiv 0 U) * dehom (pderiv 1 V) -
    dehom (pderiv 1 U) * dehom (pderiv 0 V) = 0 at juv
  rw [← derivative_dehom, ← derivative_dehom] at juv
  have eu := euler_dehom hU
  have ev := euler_dehom hV
  rw [Nat.cast_mul] at ev
  rw [show Polynomial.C (r:k) = (r:Polynomial k) by simp]
  apply mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:Polynomial k) ≠ 0)
  linear_combination -(dehom V).derivative * eu + (dehom U).derivative * ev - juv

end ShearProof

namespace ShearProof

noncomputable def dehom' {k : Type*} [CommSemiring k] :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, 1]

theorem dehom_inj_of_isHomogeneous {k : Type*} [CommSemiring k] {m : ℕ}
    {U V : MvPolynomial (Fin 2) k} (hU : U.IsHomogeneous m) (hV : V.IsHomogeneous m)
    (hUV : dehom' U = dehom' V) : U = V :=
  (Polynomial.homogenize_eq_of_isHomogeneous hU rfl).symm.trans
    (Polynomial.homogenize_eq_of_isHomogeneous hV hUV.symm)

end ShearProof

namespace ShearUnivar

open Polynomial

private theorem constant_of_dvd_derivative {k : Type*} [Field k] [CharZero k]
    (p : Polynomial k) (h : p ∣ p.derivative) : p = C (p.coeff 0) := by
  apply eq_C_of_derivative_eq_zero
  by_contra hd
  exact (natDegree_derivative_lt (derivative_ne_zero.mp hd)).not_ge (natDegree_le_of_dvd h hd)

set_option maxHeartbeats 800000 in
theorem proportional_of_wronskian {k : Type*} [Field k] [CharZero k]
    {u v : Polynomial k} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v = v.derivative*u) : ∃ c : k, c ≠ 0 ∧ u = C c * v := by
  classical
  let d := GCDMonoid.gcd u v
  let x := u / d
  let y := v / d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hv
  have dx : d*x = u := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have dy : d*y = v := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have cop : IsCoprime x y := isCoprime_div_gcd_div_gcd hv
  have he : (d*x).derivative*(d*y) = (d*y).derivative*(d*x) := by rwa [dx,dy]
  simp only [derivative_mul] at he
  have hs : (d*d)*(x.derivative*y) = (d*d)*(y.derivative*x) := by
    linear_combination he
  have hc := mul_left_cancel₀ (mul_ne_zero hd hd) hs
  have hxd : x ∣ x.derivative*y := by rw [hc]; exact dvd_mul_left _ _
  have hyd : y ∣ y.derivative*x := by rw [← hc]; exact dvd_mul_left _ _
  have hx := constant_of_dvd_derivative x (cop.dvd_of_dvd_mul_right hxd)
  have hy := constant_of_dvd_derivative y (cop.symm.dvd_of_dvd_mul_right hyd)
  have hx0 : x.coeff 0 ≠ 0 := by
    intro hh
    rw [hh,C_0] at hx
    exact hu (by rw [← dx,hx,mul_zero])
  have hy0 : y.coeff 0 ≠ 0 := by
    intro hh
    rw [hh,C_0] at hy
    exact hv (by rw [← dy,hy,mul_zero])
  refine ⟨x.coeff 0/y.coeff 0, div_ne_zero hx0 hy0, ?_⟩
  have hr : C (x.coeff 0 / y.coeff 0) * C (y.coeff 0) = C (x.coeff 0) := by
    rw [← C_mul, div_mul_cancel₀ _ hy0]
  calc
    u = d*(C (x.coeff 0)) := dx.symm.trans (congrArg (d * ·) hx)
    _ = C (x.coeff 0/y.coeff 0) * (d * C (y.coeff 0)) := by rw [← hr]; ring
    _ = C (x.coeff 0/y.coeff 0) * v := by rw [← hy, dy]

theorem power_of_derivative_relation {k : Type*} [Field k] [CharZero k] {p q : Polynomial k}
    (r : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q.derivative*p = C (r:k)*p.derivative*q) :
    ∃ c : k, c ≠ 0 ∧ q = C c * p^r := by
  apply proportional_of_wronskian hq (pow_ne_zero _ hp)
  cases r with
  | zero =>
    have hz : q.derivative * p = 0 := by simpa using h
    simp [(mul_eq_zero.mp hz).resolve_right hp]
  | succ r =>
    rw [derivative_pow_succ, pow_succ]
    push_cast at h
    linear_combination p^r * h

end ShearUnivar

namespace ShearDegree
open MvPolynomial
variable {k : Type*} [Field k]
abbrev Pol (k : Type*) [Field k] := MvPolynomial (Fin 2) k

theorem low (P : Pol k) (h : 0 < P.totalDegree) :
    (P - homogeneousComponent P.totalDegree P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff h]
  intro d hd
  have hc := mem_support_iff.mp hd
  rw [coeff_sub, coeff_homogeneousComponent] at hc
  by_cases he : d.degree = P.totalDegree
  · simp [he] at hc
  · simp [he] at hc
    exact lt_of_le_of_ne (le_totalDegree (mem_support_iff.mpr hc)) he

theorem top_nonzero (P : Pol k) (h : 0 < P.totalDegree) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  intro hz
  simpa [hz] using low P h

theorem power_error (P : Pol k) (h : 0 < P.totalDegree) (r : ℕ) (hr : 0 < r) :
    (P ^ r - (homogeneousComponent P.totalDegree P) ^ r).totalDegree < r * P.totalDegree := by
  let U := homogeneousComponent P.totalDegree P
  have hU : U.totalDegree ≤ P.totalDegree :=
    (homogeneousComponent_isHomogeneous _ _).totalDegree_le
  have hlow : (P-U).totalDegree < P.totalDegree := low P h
  change (P ^ r - U ^ r).totalDegree < _
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · simpa [hz] using hlow
    have aux := ih (by omega)
    rw [show P ^ (r+1) - U ^ (r+1) = (P ^ r - U ^ r) * P + U ^ r * (P-U) by ring,
        Nat.succ_mul]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    apply max_lt
    · exact (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_right aux _)
    · apply (totalDegree_mul _ _).trans_lt
      exact Nat.add_lt_add_of_le_of_lt ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hU)) hlow

theorem cancel_top (P Q : Pol k) (r : ℕ) (c : k)
    (hm : 0 < P.totalDegree) (hr : 0 < r) (hn : Q.totalDegree = r * P.totalDegree)
    (he : homogeneousComponent Q.totalDegree Q = C c * (homogeneousComponent P.totalDegree P)^r) :
    (Q - C c * P^r).totalDegree < Q.totalDegree := by
  have hq : 0 < Q.totalDegree := hn ▸ Nat.mul_pos hr hm
  have h1 := low Q hq
  have h2 := power_error P hm r hr
  let U := homogeneousComponent P.totalDegree P
  let V := homogeneousComponent Q.totalDegree Q
  change V = C c * U^r at he
  have eqn : Q - C c * P^r = (Q - V) - C c * (P^r - U^r) := by rw [he]; ring
  rw [eqn]
  apply (totalDegree_sub _ _).trans_lt (max_lt h1 _)
  apply (totalDegree_mul _ _).trans_lt
  simpa [totalDegree_C, hn] using h2

end ShearDegree

open MvPolynomial
open scoped Matrix

private abbrev ShearA (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private abbrev shearInv {k : Type*} [Field k] (F : Fin 2 → ShearA k) : Prop :=
  ∃ G : Fin 2 → ShearA k,
    (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X

private theorem shear_jac_eq {k : Type*} [Field k] (P Q : ShearA k) (c : k) (n : ℕ) :
    pderiv 0 P * pderiv 1 (Q-C c*P^n) - pderiv 1 P * pderiv 0 (Q-C c*P^n) =
      pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q := by
  classical
  simp only [map_sub,pderiv_C_mul,pderiv_pow]
  ring

private theorem shear_inv_one_way {k : Type*} [Field k] (P Q : ShearA k) (c : k) (n : ℕ)
    (inv : shearInv ![P,Q]) : shearInv ![P,Q-C c*P^n] := by
  classical
  obtain ⟨G,hL,hR⟩ := inv
  let U : Fin 2 → ShearA k := ![X 0,X 1+C c*X 0^n]
  let F : Fin 2 → ShearA k := ![P,Q-C c*P^n]
  have right0 : bind₁ G P = X 0 := congrFun hR 0
  have right1 : bind₁ G Q = X 1 := congrFun hR 1
  have undo : (fun j => bind₁ F (U j))=![P,Q] := by
    funext j
    fin_cases j <;> simp [U,F]
  refine ⟨fun i => bind₁ U (G i), ?_, ?_⟩
  · funext i
    change bind₁ F (bind₁ U (G i))=X i
    rw [bind₁_bind₁,undo]
    exact congrFun hL i
  · funext i
    change bind₁ (fun j => bind₁ U (G j)) (F i)=X i
    rw [←bind₁_bind₁]
    fin_cases i <;> simp [F,U,right0,right1]

private theorem shear_inv_iff {k : Type*} [Field k] (P Q : ShearA k) (c : k) (n : ℕ) :
    shearInv ![P,Q-C c*P^n] ↔ shearInv ![P,Q] := by
  constructor
  · intro inv
    have recover := shear_inv_one_way P (Q-C c*P^n) (-c) n inv
    have restore : Q-C c*P^n-C (-c)*P^n=Q := by rw [map_neg]; ring
    rwa [restore] at recover
  · exact shear_inv_one_way P Q c n

theorem Conjectures.PlanarJacobian.DegreeLoweringShear : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ P Q : A,
    let m := P.totalDegree
    let n := Q.totalDegree
    0 < m → m ≤ n → 2 < m + n → m ∣ n → IsUnit (J P Q) →
    ∃ c : k, c ≠ 0 ∧
      let Q' := Q - MvPolynomial.C c * P ^ (n / m)
      Q'.totalDegree < n ∧ J P Q' = J P Q ∧ (Inv ![P, Q'] ↔ Inv ![P, Q])) := by
  classical
  intro k _ _ A X J Inv P Q m n hm hmn hsum hdiv hJ
  let r := n / m
  have hnr : n = m * r := (Nat.mul_div_cancel' hdiv).symm
  have hr : 0 < r := Nat.div_pos hmn hm
  let U := MvPolynomial.homogeneousComponent m P
  let V := MvPolynomial.homogeneousComponent n Q
  have hU : U.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hV : V.IsHomogeneous n := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hVm : V.IsHomogeneous (m*r) := hnr ▸ hV
  have nonzero {H : MvPolynomial (Fin 2) k} {d : ℕ} (hh : H.IsHomogeneous d) (hz : H ≠ 0) :
      ShearProof.dehom H ≠ 0 := by
    intro he
    apply hz
    apply ShearProof.dehom_inj_of_isHomogeneous hh (MvPolynomial.isHomogeneous_zero (Fin 2) k d)
    simpa [ShearProof.dehom', ShearProof.dehom] using he
  have hdu := nonzero hU (ShearDegree.top_nonzero P hm)
  have hdv := nonzero hV (ShearDegree.top_nonzero Q (hm.trans_le hmn))
  have he := ShearProof.dehom_differential hm hU hVm (ShearTop.leading_bracket_zero P Q hJ hsum)
  obtain ⟨c,hc,heq⟩ := ShearUnivar.power_of_derivative_relation r hdu hdv he
  have hterm : (MvPolynomial.C c * U^r).IsHomogeneous n := by
    rw [hnr]
    simpa [Nat.mul_comm] using (hU.pow r).C_mul c
  have hcancel : V = MvPolynomial.C c * U^r := by
    apply ShearProof.dehom_inj_of_isHomogeneous hV hterm
    simpa [ShearProof.dehom', ShearProof.dehom] using heq
  exact ⟨c, hc, ShearDegree.cancel_top P Q r c hm hr (hnr.trans (Nat.mul_comm _ _)) hcancel,
    shear_jac_eq P Q c r, shear_inv_iff P Q c r⟩
