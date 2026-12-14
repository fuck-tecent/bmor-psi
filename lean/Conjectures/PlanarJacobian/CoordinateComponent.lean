import Mathlib

namespace PlaneCoordinate

abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k]

noncomputable def comp (F G : Fin 2 → A k) : Fin 2 → A k :=
  fun i => MvPolynomial.bind₁ F (G i)

noncomputable def detJ (F : Fin 2 → A k) : A k :=
  MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
  MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)

def Inv (F : Fin 2 → A k) : Prop :=
  ∃ G : Fin 2 → A k, comp F G = MvPolynomial.X ∧ comp G F = MvPolynomial.X

end PlaneCoordinate

namespace PlaneCoordinate

open MvPolynomial

variable {k : Type*} [Field k]

private theorem derivative_bind (F : Fin 2 → A k) (P : A k) (i : Fin 2) :
    pderiv i (bind₁ F P) =
      pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;>
      simp [hp] <;> ring

theorem det_comp (F G : Fin 2 → A k) :
    detJ (comp F G) = detJ F * MvPolynomial.bind₁ F (detJ G) := by
  unfold detJ comp
  simp only [derivative_bind, map_sub, map_mul]
  ring

theorem det_id : detJ (MvPolynomial.X : Fin 2 → A k) = 1 := by
  simp [detJ]

end PlaneCoordinate

namespace PlaneCoordinate

open MvPolynomial

theorem fix_independent {k : Type*} [Field k] [CharZero k] (B : A k)
    (hB : pderiv 1 B = 0) (R : A k) :
    bind₁ (![X 0, R] : Fin 2 → A k) B = B := by
  classical
  have support_zero (d : Fin 2 →₀ ℕ) (hd : d ∈ B.support) : d 1 = 0 := by
    by_contra hn
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := by
      intro i
      by_cases hi : i = 1
      · subst i
        simp only [Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hi]
    let m : Fin 2 →₀ ℕ := d - Finsupp.single 1 1
    have eq := coeff_pderiv (i := (1 : Fin 2)) B m
    rw [hB, show m + Finsupp.single 1 1 = d from tsub_add_cancel_of_le hle] at eq
    change 0 = B.coeff d * ((m 1 : k) + 1) at eq
    have hnz : ((m 1 : k) + 1) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero (m 1))
    exact (mul_ne_zero (mem_support_iff.mp hd) hnz) eq.symm
  let f : Fin 2 → A k := ![X 0,R]
  change bind₁ f B = B
  calc
    bind₁ f B = ∑ d ∈ B.support, bind₁ f (monomial d (B.coeff d)) := by
      rw [← map_sum, ← B.as_sum]
    _ = ∑ d ∈ B.support, monomial d (B.coeff d) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [bind₁_monomial, monomial_eq]
      congr 1
      apply Finsupp.prod_congr
      intro i hi
      fin_cases i
      · rfl
      · exact False.elim ((Finsupp.mem_support_iff.mp hi) (support_zero d hd))
    _ = B := B.as_sum.symm

end PlaneCoordinate

namespace PlaneCoordinate
open MvPolynomial

theorem tri_inv {k : Type*} [Field k]
    (fixB : ∀ B : A k, pderiv 1 B = 0 → ∀ R : A k,
      bind₁ (![X 0, R] : Fin 2 → A k) B = B)
    (R : A k) (hu : IsUnit (pderiv 1 R)) : Inv (![X 0, R] : Fin 2 → A k) := by
  obtain ⟨c,hc,hder⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  let B := R - C c * X (1 : Fin 2)
  have hz : pderiv 1 B = 0 := by simp [B, hder]
  have hR : R = C c * X (1 : Fin 2) + B := by dsimp [B]; ring
  let T : A k := C c⁻¹ * (X 1 - B)
  have cinv : (C c : A k) * C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc.ne_zero, map_one]
  have ic : (C c⁻¹ : A k) * C c = 1 := by rw [mul_comm]; exact cinv
  refine ⟨![X 0,T], ?_, ?_⟩
  · funext i
    fin_cases i
    · simp [comp]
    · change bind₁ (![X 0,R] : Fin 2 → A k) T = X 1
      dsimp only [T]
      rw [map_mul, bind₁_C_right, map_sub, bind₁_X_right, fixB B hz R]
      change C c⁻¹ * (R-B) = X 1
      rw [show R-B = C c * X 1 by rw [hR,add_sub_cancel_right], ←mul_assoc, ic,one_mul]
  · funext i
    fin_cases i
    · simp [comp]
    · change bind₁ (![X 0,T] : Fin 2 → A k) R = X 1
      calc
        _ = bind₁ (![X 0,T] : Fin 2 → A k) (C c * X 1 + B) := congrArg _ hR
        _ = C c * T + B := by rw [map_add,map_mul,bind₁_C_right,bind₁_X_right,fixB B hz T]; rfl
        _ = _ := by dsimp only [T]; rw [←mul_assoc,cinv,one_mul,sub_add_cancel]

end PlaneCoordinate

namespace PlaneCoordinate
open MvPolynomial
variable {k : Type*} [Field k]

theorem comp_assoc (F G H : Fin 2 → A k) : comp (comp F G) H = comp F (comp G H) := by
  funext i
  exact (bind₁_bind₁ G F (H i)).symm

theorem comp_id (F : Fin 2 → A k) : comp F X = F := by
  funext i
  exact bind₁_X_right F i

theorem id_comp (F : Fin 2 → A k) : comp X F = F := by
  funext i
  simp [comp, bind₁_X_left]

theorem inv_comp {F G : Fin 2 → A k} (hF : Inv F) (hG : Inv G) : Inv (comp F G) := by
  obtain ⟨T,hFT,hTF⟩ := hF
  obtain ⟨U,hGU,hUG⟩ := hG
  refine ⟨comp U T, ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc G U T, hGU, id_comp, hFT]
  · rw [comp_assoc, ← comp_assoc T F G, hTF, id_comp, hUG]

theorem transport {P Q T : A k}
    (chain : ∀ F G : Fin 2 → A k, detJ (comp F G) = detJ F * bind₁ F (detJ G))
    (identity : detJ (X : Fin 2 → A k) = 1)
    (tri : ∀ R : A k, IsUnit (pderiv 1 R) → Inv (![X 0, R] : Fin 2 → A k))
    (h : Inv (![P,T] : Fin 2 → A k)) (hQ : IsUnit (detJ (![P,Q] : Fin 2 → A k))) :
    Inv (![P,Q] : Fin 2 → A k) := by
  obtain ⟨G, hFG, hGF⟩ := h
  let F : Fin 2 → A k := ![P,T]
  let B : Fin 2 → A k := ![P,Q]
  have d : detJ G * bind₁ G (detJ F) = 1 := (chain G F).symm.trans ((congrArg detJ hGF).trans identity)
  have unitG : IsUnit (detJ G) := isUnit_of_mul_isUnit_left (d ▸ isUnit_one)
  have unitGB : IsUnit (detJ (comp G B)) := by
    rw [chain]
    exact unitG.mul (hQ.map (bind₁ G))
  have first : bind₁ G P = X 0 := congrFun hGF 0
  have form : comp G B = ![X 0, bind₁ G Q] := by
    funext i
    fin_cases i
    · exact first
    · rfl
  rw [form] at unitGB
  have u : IsUnit (pderiv 1 (bind₁ G Q)) := by
    simpa [detJ] using unitGB
  have gb : Inv (comp G B) := form ▸ tri _ u
  have all := inv_comp (show Inv F from ⟨G,hFG,hGF⟩) gb
  rwa [← comp_assoc, show comp F G = X from hFG, id_comp] at all
end PlaneCoordinate

open PlaneCoordinate in
theorem Conjectures.PlanarJacobian.CoordinateComponent : (by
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
    ∀ P Q T : A, Inv ![P, T] → IsUnit (J P Q) → Inv ![P, Q]) := by
  intro k _ _
  dsimp only
  intro P Q T hInv hJac
  exact transport det_comp det_id (tri_inv fix_independent) (P := P) (Q := Q) (T := T) hInv hJac
