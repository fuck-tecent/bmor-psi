import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PlaneHomogeneousClass

-- CoordinateComponent, by irosphis, commit 9b9e84be.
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
private theorem coordinate_component : (by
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

-- MixedMonomialComponentObstruction, by coh2noob, commit f3d1201f.
namespace MixedTerm

private lemma coeff_monomial_mul {k : Type*} [CommSemiring k] (s t : Fin 2 →₀ ℕ) (c : k)
    (P : MvPolynomial (Fin 2) k) :
    (MvPolynomial.monomial s c * P).coeff t =
      if s ≤ t then c * P.coeff (t - s) else 0 := by
  classical
  rw [MvPolynomial.coeff_monomial_mul']

private lemma coeff_pderiv_eq {k : Type*} [CommSemiring k] (i : Fin 2) (t : Fin 2 →₀ ℕ)
    (P : MvPolynomial (Fin 2) k) :
    (MvPolynomial.pderiv i P).coeff t =
      ((t i + 1 : ℕ) : k) * P.coeff (t + Finsupp.single i 1) := by
  rw [MvPolynomial.coeff_pderiv, mul_comm, Nat.cast_add, Nat.cast_one]

private noncomputable def mkIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mkIdx_apply_zero (a b : ℕ) : mkIdx a b 0 = a := by
  simp [mkIdx]

private lemma mkIdx_apply_one (a b : ℕ) : mkIdx a b 1 = b := by
  simp [mkIdx]

private lemma mkIdx_le_iff (a1 b1 a2 b2 : ℕ) :
    mkIdx a1 b1 ≤ mkIdx a2 b2 ↔ a1 ≤ a2 ∧ b1 ≤ b2 := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    exact ⟨by simpa [mkIdx] using h 0, by simpa [mkIdx] using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [mkIdx] using h0
    · simpa [mkIdx] using h1

private lemma mkIdx_sub (a1 b1 a2 b2 : ℕ) :
    mkIdx a1 b1 - mkIdx a2 b2 = mkIdx (a1 - a2) (b1 - b2) := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma mkIdx_add_single_zero (a b : ℕ) :
    mkIdx a b + Finsupp.single 0 1 = mkIdx (a + 1) b := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma mkIdx_add_single_one (a b : ℕ) :
    mkIdx a b + Finsupp.single 1 1 = mkIdx a (b + 1) := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma monomial_eq_C_mul_X_pow {k : Type*} [CommSemiring k] (c : k) (a b : ℕ) :
    MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2)) ^ a * (MvPolynomial.X (1 : Fin 2)) ^ b =
      MvPolynomial.monomial (mkIdx a b) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mkIdx]

end MixedTerm

private theorem mixed_obstruction : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (e m : ℕ) (a c : k), 0 < e → 0 < m → a ≠ 0 → c ≠ 0 →
      ∀ Q : A, J (X 0 + MvPolynomial.C a * X 0 ^ e * X 1 ^ m) Q ≠ MvPolynomial.C c) := by
  classical
  open MixedTerm in
  intro k _ _ A X J e m a c he hm ha hc Q hJ
  have hp0 : MvPolynomial.pderiv 0 (X 0 + MvPolynomial.C a * X 0 ^ e * X 1 ^ m) =
      1 + MvPolynomial.monomial (mkIdx (e - 1) m) (a * (e : k)) := by
    rw [map_add, MvPolynomial.pderiv_X_self, mul_assoc, MvPolynomial.pderiv_C_mul,
      Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul]
    rw [← MvPolynomial.C_eq_natCast, ← monomial_eq_C_mul_X_pow, map_mul]
    ring
  have hp1 : MvPolynomial.pderiv 1 (X 0 + MvPolynomial.C a * X 0 ^ e * X 1 ^ m) =
      MvPolynomial.monomial (mkIdx e (m - 1)) (a * (m : k)) := by
    rw [map_add, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
      mul_assoc, MvPolynomial.pderiv_C_mul, Derivation.leibniz, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
    rw [← MvPolynomial.C_eq_natCast, ← monomial_eq_C_mul_X_pow, map_mul]
    ring
  have hJ_expand : MvPolynomial.pderiv 1 Q +
      MvPolynomial.monomial (mkIdx (e - 1) m) (a * (e : k)) * MvPolynomial.pderiv 1 Q -
      MvPolynomial.monomial (mkIdx e (m - 1)) (a * (m : k)) * MvPolynomial.pderiv 0 Q =
      MvPolynomial.C c := by
    dsimp [J] at hJ
    rw [hp0, hp1, add_mul, one_mul] at hJ
    exact hJ
  let q : ℕ → k := fun j => Q.coeff (mkIdx (j * (e - 1)) (1 + j * m))
  have hq0 : q 0 = c := by
    have h0 := congrArg (fun P : A => P.coeff (mkIdx 0 0)) hJ_expand
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial_mul, coeff_monomial_mul] at h0
    have hnot1 : ¬ (mkIdx (e - 1) m ≤ mkIdx 0 0) := by
      rw [mkIdx_le_iff]; omega
    have hnot2 : ¬ (mkIdx e (m - 1) ≤ mkIdx 0 0) := by
      rw [mkIdx_le_iff]; omega
    simp only [hnot1, hnot2, ↓reduceIte, add_zero, sub_zero] at h0
    rw [coeff_pderiv_eq, mkIdx_apply_one, mkIdx_add_single_one] at h0
    have hzero : mkIdx 0 0 = 0 := by ext i; fin_cases i <;> simp [mkIdx]
    rw [hzero, MvPolynomial.coeff_zero_C] at h0
    simpa [q] using h0
  have hq_rec : ∀ j : ℕ,
      (((1 + (j + 1) * m : ℕ) : k)) * q (j + 1) + a * ((e + j * m : ℕ) : k) * q j = 0 := by
    intro j
    have hr := congrArg (fun P : A => P.coeff (mkIdx ((j + 1) * (e - 1)) ((j + 1) * m))) hJ_expand
    have hne0 : mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) ≠ 0 := by
      intro h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [mkIdx] at h1
      omega
    rw [MvPolynomial.coeff_C, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial_mul, coeff_monomial_mul] at hr
    simp only [hne0.symm, ↓reduceIte] at hr
    have hle1 : mkIdx (e - 1) m ≤ mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) := by
      rw [mkIdx_le_iff]
      constructor
      · have : 1 * (e - 1) ≤ (j + 1) * (e - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : 1 * m ≤ (j + 1) * m := Nat.mul_le_mul_right _ (by omega)
        omega
    simp only [hle1, ↓reduceIte] at hr
    rw [mkIdx_sub] at hr
    have hsub1 : (j + 1) * (e - 1) - (e - 1) = j * (e - 1) := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    have hsub2 : (j + 1) * m - m = j * m := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    rw [hsub1, hsub2] at hr
    rw [coeff_pderiv_eq, coeff_pderiv_eq, mkIdx_apply_one, mkIdx_apply_one,
      mkIdx_add_single_one, mkIdx_add_single_one] at hr
    have hadd1 : (j + 1) * m + 1 = 1 + (j + 1) * m := by omega
    have hadd2 : j * m + 1 = 1 + j * m := by omega
    rw [hadd1, hadd2] at hr
    have hterm2 :
        (if mkIdx e (m - 1) ≤ mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) then
          a * (m : k) * (MvPolynomial.pderiv 0 Q).coeff
            (mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) - mkIdx e (m - 1))
        else 0) = a * (m : k) * ((j * (e - 1) : ℕ) : k) * q j := by
      by_cases hle2 : mkIdx e (m - 1) ≤ mkIdx ((j + 1) * (e - 1)) ((j + 1) * m)
      · simp only [hle2, ↓reduceIte]
        rw [mkIdx_sub, coeff_pderiv_eq, mkIdx_apply_zero, mkIdx_add_single_zero]
        rw [mkIdx_le_iff] at hle2
        have hx1 : (j + 1) * (e - 1) - e + 1 = j * (e - 1) := by
          have : (j + 1) * (e - 1) = j * (e - 1) + (e - 1) := by ring
          omega
        have hy1 : (j + 1) * m - (m - 1) = 1 + j * m := by
          have : (j + 1) * m = j * m + m := by ring
          omega
        rw [hx1, hy1]
        dsimp [q]
        ring
      · simp only [hle2, ↓reduceIte]
        rw [mkIdx_le_iff] at hle2
        have hy_le : m - 1 ≤ (j + 1) * m := by
          have : 1 * m ≤ (j + 1) * m := Nat.mul_le_mul_right _ (by omega)
          omega
        have hx_lt : (j + 1) * (e - 1) < e := by omega
        have hzero_mul : j * (e - 1) = 0 := by
          have : (j + 1) * (e - 1) = j * (e - 1) + (e - 1) := by ring
          by_cases he1 : e = 1
          · simp [he1]
          · have : j = 0 := by
              by_contra hj0
              have : 1 * (e - 1) ≤ j * (e - 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            simp [this]
        rw [hzero_mul]
        simp
    rw [hterm2] at hr
    have hcoeff_id : a * (e : k) * ((1 + j * m : ℕ) : k) * q j -
        a * (m : k) * ((j * (e - 1) : ℕ) : k) * q j =
        a * ((e + j * m : ℕ) : k) * q j := by
      have he1 : ((e - 1 : ℕ) : k) = (e : k) - 1 := by
        rw [Nat.cast_sub he, Nat.cast_one]
      push_cast
      rw [he1]
      ring
    have hhr : (((1 + (j + 1) * m : ℕ) : k)) * q (j + 1) +
        (a * (e : k) * ((1 + j * m : ℕ) : k) * q j -
          a * (m : k) * ((j * (e - 1) : ℕ) : k) * q j) = 0 := by
      dsimp [q] at hr ⊢
      linear_combination hr
    rw [hcoeff_id] at hhr
    exact hhr
  have hq_ne : ∀ j : ℕ, q j ≠ 0 := by
    intro j
    induction j with
    | zero =>
      rw [hq0]; exact hc
    | succ j ih =>
      intro h0
      have hrec := hq_rec j
      rw [h0, mul_zero, zero_add] at hrec
      have hpos : (e + j * m : ℕ) ≠ 0 := by omega
      have hcast : ((e + j * m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      have hprod : a * ((e + j * m : ℕ) : k) * q j ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hcast) ih
      exact hprod hrec
  set N : ℕ := Q.support.sup (fun s => s 1) + 1
  have hmem : mkIdx (N * (e - 1)) (1 + N * m) ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr (hq_ne N)
  have hle : mkIdx (N * (e - 1)) (1 + N * m) 1 ≤ Q.support.sup (fun s => s 1) :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hmem
  rw [mkIdx_apply_one] at hle
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
  omega

end PlaneHomogeneousClass

namespace PlaneHomogeneousClass

open MvPolynomial
variable {k : Type*} [Field k] [cz : CharZero k]

abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

noncomputable def chart : A k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![1, Polynomial.X]

omit cz in
private theorem chart_eval (H : A k) (t : k) :
    (chart H).eval t = eval ![1,t] H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [chart]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [chart] at * <;> grind

omit cz in
private theorem chart_deriv (H : A k) :
    (chart H).derivative = chart (pderiv 1 H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [chart]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [chart, Polynomial.derivative_mul] at * <;> grind

omit cz in
private theorem chart_degree {H : A k} {d : ℕ} (h : H.IsHomogeneous d) :
    (chart H).natDegree ≤ d := by
  classical
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih jh =>
    rw [map_add]
    exact (Polynomial.natDegree_add_le ..).trans (max_le ih jh)
  | monomial s a hs =>
    have hs' : s 0 + s 1 = d := by simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using hs
    have he : chart (monomial s a) = Polynomial.C a * Polynomial.X ^ s 1 := by
      simp [chart, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
    rw [he]
    exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))

include cz in
private theorem chart_ext {H G : A k} {d : ℕ} (hH : H.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (he : chart H = chart G) : H = G := by
  classical
  apply mul_left_cancel₀ (X_ne_zero (0 : Fin 2) : (X 0 : A k) ≠ 0)
  apply MvPolynomial.funext
  intro v
  simp only [map_mul, eval_X]
  by_cases hv : v 0 = 0
  · simp [hv]
  let t := v 1 / v 0
  have hh : v = v 0 • ![1,t] := by
    funext i
    fin_cases i <;> simp [t, Pi.smul_apply, smul_eq_mul, hv, mul_div_cancel₀]
  have eqv := congrArg (Polynomial.eval t) he
  rw [chart_eval, chart_eval] at eqv
  conv_lhs => arg 2; rw [hh, hH.eval_smul]
  conv_rhs => arg 2; rw [hh, hG.eval_smul]
  rw [eqv]

open Polynomial in
private theorem one_root [IsAlgClosed k] (p : Polynomial k) (hn : p.natDegree ≠ 0)
    (h : ∀ a, p.derivative.IsRoot a → p.IsRoot a) :
    ∃ a : k, p.roots = Multiset.replicate p.natDegree a := by
  classical
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have hdp := Polynomial.derivative_ne_zero.mpr hn
  have he : p.roots = p.derivative.roots + p.roots.dedup := by
    ext a
    rw [Multiset.count_add, Multiset.count_dedup]
    by_cases ha : a ∈ p.roots
    · have hr := (Polynomial.mem_roots hp).mp ha
      have hpos := (Polynomial.rootMultiplicity_pos hp).mpr hr
      rw [ite_eq_left ha, Polynomial.count_roots, Polynomial.count_roots,
        Polynomial.derivative_rootMultiplicity_of_root hr]
      omega
    · have hb : a ∉ p.derivative.roots := fun hb => ha ((Polynomial.mem_roots hp).mpr
        (h _ ((Polynomial.mem_roots hdp).mp hb)))
      simp [ha,hb]
  have hc := congrArg Multiset.card he
  rw [Multiset.card_add, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, natDegree_derivative] at hc
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show p.roots.dedup.card = 1 by omega)
  refine ⟨a, ?_⟩
  rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]
  apply Multiset.eq_replicate_card.mpr
  intro b hb
  have : b ∈ p.roots.dedup := Multiset.mem_dedup.mpr hb
  simpa [ha] using this

private noncomputable def jac (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem critical [IsAlgClosed k] {d : ℕ} (hd : 2 ≤ d)
    (H Q : A k) (hh : H.IsHomogeneous d) (hu : IsUnit (jac (X 0 + H) Q))
    (a : k) (ha : (chart H).derivative.IsRoot a) : (chart H).IsRoot a := by
  let z : Fin 2 → k := ![1,a]
  change (chart H).derivative.eval a = 0 at ha
  rw [chart_deriv, chart_eval] at ha
  change eval z (pderiv 1 H) = 0 at ha
  have hx : eval z (pderiv 0 H) = 0 := by
    by_contra hn
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(eval z (pderiv 0 H))⁻¹)
      (n := d-1) (by omega)
    have hnz := (hu.map (eval (t • z))).ne_zero
    simp only [jac,map_sub,map_mul,map_add,pderiv_X_self,pderiv_X_of_ne
      (by decide : (0 : Fin 2) ≠ 1),map_zero,map_one] at hnz
    rw [(hh.pderiv (i := 0)).eval_smul, (hh.pderiv (i := 1)).eval_smul, ht, ha] at hnz
    simp [hn] at hnz
  have he := congrArg (eval z) hh.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two,map_add,map_mul,hx,ha,mul_zero,add_zero,nsmul_eq_mul,map_natCast] at he
  have hd' : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (chart H).eval a = 0
  rw [chart_eval]
  exact (mul_eq_zero.mp he.symm).resolve_left hd'

omit cz in
private theorem chart_map {K : Type*} [Field K] (f : k →+* K) (H : A k) :
    chart (MvPolynomial.map f H) = (chart H).map f := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [chart]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [chart] at * <;> grind

private theorem shape {d : ℕ} (hd : 2 ≤ d) (H Q : A k) (hn : H ≠ 0)
    (hh : H.IsHomogeneous d) (hu : IsUnit (jac (X 0 + H) Q)) :
    ∃ (m : ℕ) (u v : k), 0 < m ∧ m ≤ d ∧ v ≠ 0 ∧
      H = C v * X 0 ^ (d-m) * (X 1 + C u * X 0) ^ m := by
  classical
  let K := AlgebraicClosure k
  let f : k →+* K := algebraMap k K
  let p := chart H
  let r := p.map f
  have hp : p ≠ 0 := by
    intro he
    apply hn
    exact chart_ext hh (isHomogeneous_zero _ _ _) (by simpa [p] using he)
  have hr : r ≠ 0 := Polynomial.map_ne_zero hp
  have hdeg : r.natDegree = p.natDegree := Polynomial.natDegree_map _
  have hJ : IsUnit (jac (X 0 + MvPolynomial.map f H) (MvPolynomial.map f Q)) := by
    simpa [jac,pderiv_map] using hu.map (MvPolynomial.map f)
  have crit (a : K) : r.derivative.IsRoot a → r.IsRoot a := by
    have := critical hd (MvPolynomial.map f H) (MvPolynomial.map f Q) (hh.map f) hJ a
    simpa only [chart_map, r, p] using this
  have hdpos : r.natDegree ≠ 0 := by
    intro hz
    have hder := Polynomial.derivative_eq_zero.mpr hz
    have hc := crit 0 (by simp [hder])
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hz
    apply hr
    change r.eval 0 = 0 at hc
    rw [Polynomial.coeff_zero_eq_eval_zero, hc, map_zero] at hconst
    exact hconst
  obtain ⟨a,ha⟩ := one_root r hdpos crit
  have he : r = Polynomial.C r.leadingCoeff * (Polynomial.X - Polynomial.C a) ^ r.natDegree := by
    calc
      _ = _ := (IsAlgClosed.splits r).eq_prod_roots
      _ = _ := by simp [ha]
  have hs := (IsAlgClosed.splits r).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [ha,Multiset.sum_replicate,nsmul_eq_mul] at hs
  let u := p.nextCoeff / (p.leadingCoeff * (p.natDegree : k))
  have hu' : f u = -a := by
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr hr
    have h2 : (r.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hdpos
    dsimp only [u]
    rw [map_div₀, map_mul, map_natCast, ← Polynomial.nextCoeff_map_eq,
      ← Polynomial.leadingCoeff_map, ← hdeg]
    change r.nextCoeff / (r.leadingCoeff * (r.natDegree : K)) = -a
    apply (div_eq_iff (mul_ne_zero h1 h2)).mpr
    linear_combination hs
  have ep : p = Polynomial.C p.leadingCoeff * (Polynomial.X + Polynomial.C u) ^ p.natDegree := by
    apply Polynomial.map_injective f f.injective
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,
      Polynomial.map_C,Polynomial.map_C,hu', ← Polynomial.leadingCoeff_map f,
      ← hdeg,map_neg,← sub_eq_add_neg]
    exact he
  have hm := chart_degree hh
  change p.natDegree ≤ d at hm
  refine ⟨p.natDegree,u,p.leadingCoeff,by omega,hm,Polynomial.leadingCoeff_ne_zero.mpr hp,?_⟩
  apply chart_ext hh
  · have h₁ := (isHomogeneous_X_pow (R := k) (0 : Fin 2) (d-p.natDegree)).C_mul p.leadingCoeff
    have h₂ := ((isHomogeneous_X k (1 : Fin 2)).add (isHomogeneous_C_mul_X u 0)).pow p.natDegree
    convert h₁.mul h₂ using 1
    simp [Nat.sub_add_cancel hm]
  · simpa [chart,p] using ep

private theorem full_degree {d m : ℕ} {u v : k} (Q : A k) (hm : 0 < m)
    (hmd : m ≤ d) (hv : v ≠ 0)
    (hu : IsUnit (jac (X 0 + C v * X 0 ^ (d-m) * (X 1 + C u * X 0) ^ m) Q)) :
    m = d := by
  classical
  by_contra hne
  let F : Fin 2 → A k := ![X 0, X 1 - C u * X 0]
  let P : A k := X 0 + C v * X 0 ^ (d-m) * (X 1 + C u * X 0) ^ m
  have hF : PlaneCoordinate.detJ F = 1 := by simp [PlaneCoordinate.detJ,F]
  have hj : IsUnit (PlaneCoordinate.detJ (PlaneCoordinate.comp F ![P,Q])) := by
    rw [PlaneCoordinate.det_comp,hF,one_mul]
    exact hu.map (bind₁ F)
  have he : bind₁ F P = X 0 + C v * X 0 ^ (d-m) * X 1 ^ m := by
    simp [P,F]
  change IsUnit (jac (bind₁ F P) (bind₁ F Q)) at hj
  rw [he] at hj
  obtain ⟨c,hc,eqc⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  exact mixed_obstruction k (d-m) m v c
    (by omega) hm hv hc.ne_zero (bind₁ F Q) eqc

private theorem invert (u v : k) (d : ℕ) (Q : A k)
    (hu : IsUnit (jac (X 0 + C v * (X 1 + C u * X 0) ^ d) Q)) :
    PlaneCoordinate.Inv ![X 0 + C v * (X 1 + C u * X 0) ^ d, Q] := by
  classical
  let L : A k := X 1 + C u * X 0
  let P : A k := X 0 + C v * L ^ d
  let S : A k := X 0 - C v * X 1 ^ d
  let T : A k := X 1 - C u * S
  apply coordinate_component k P Q L _ hu
  refine ⟨![S,T], ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [P,L,S,T]
  · funext i
    fin_cases i <;> simp [P,L,S,T]

end PlaneHomogeneousClass

theorem Conjectures.PlanarJacobian.OneHomogeneousComponentClassification : (by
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
    ∀ (d : ℕ) (H Q : A), 2 ≤ d → H ≠ 0 → H.IsHomogeneous d →
    let P := X 0 + H
    IsUnit (J P Q) →
      (∃ u v : k, v ≠ 0 ∧ H = MvPolynomial.C v * (X 1 + MvPolynomial.C u * X 0)^d) ∧
        Inv ![P, Q]) := by
  classical
  intro k _ _
  dsimp only
  intro d H Q hd hn hh hu
  obtain ⟨m,u,v,hm,hmd,hv,he⟩ := PlaneHomogeneousClass.shape hd H Q hn hh hu
  have hm' := PlaneHomogeneousClass.full_degree Q hm hmd hv (he ▸ hu)
  subst m
  simp only [Nat.sub_self,pow_zero,mul_one] at he
  refine ⟨⟨u,v,hv,he⟩, ?_⟩
  rw [he] at hu ⊢
  exact PlaneHomogeneousClass.invert u v d Q hu
