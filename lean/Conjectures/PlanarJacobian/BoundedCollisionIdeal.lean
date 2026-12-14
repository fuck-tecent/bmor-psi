import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.FinCases

open MvPolynomial

namespace BoundedCollisionIdealProof

private abbrev Plane (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

private abbrev Indices (D : ℕ) :=
  {e : Fin (D + 1) × Fin (D + 1) // 2 ≤ e.1.val + e.2.val ∧ e.1.val + e.2.val ≤ D}

private noncomputable def exponent {D : ℕ} (e : Indices D) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.val.1.val + Finsupp.single 1 e.val.2.val

private theorem exponent_zero {D : ℕ} (e : Indices D) : exponent e 0 = e.val.1.val := by
  simp [exponent, show (0 : Fin 2) ≠ 1 by decide]

private theorem exponent_one {D : ℕ} (e : Indices D) : exponent e 1 = e.val.2.val := by
  simp [exponent, show (1 : Fin 2) ≠ 0 by decide]

private theorem exponent_injective (D : ℕ) : Function.Injective (@exponent D) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    simpa only [exponent_zero] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  · apply Fin.ext
    simpa only [exponent_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h

private theorem sum_two (d : Fin 2 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 := by
  classical
  simp [Finsupp.sum_of_support_subset d (Finset.subset_univ d.support)]

private theorem exponent_surj {D : ℕ} (d : Fin 2 →₀ ℕ) (h : 2 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ D) :
    ∃ e : Indices D, exponent e = d := by
  let e : Indices D := ⟨(⟨d 0, by omega⟩, ⟨d 1, by omega⟩), h⟩
  refine ⟨e, ?_⟩
  ext i
  fin_cases i
  · exact exponent_zero e
  · exact exponent_one e

private noncomputable def tail {R : Type*} [CommSemiring R] {D : ℕ}
    (c : Indices D → R) : Plane R := ∑ e, monomial (exponent e) (c e)

private theorem coeff_tail_at {R : Type*} [CommSemiring R] {D : ℕ}
    (c : Indices D → R) (e : Indices D) : (tail c).coeff (exponent e) = c e := by
  classical
  rw [tail, coeff_sum, Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro f _ hfe
    simp [((exponent_injective D).ne hfe)]

private theorem coeff_tail_outside {R : Type*} [CommSemiring R] {D : ℕ}
    (c : Indices D → R) (d : Fin 2 →₀ ℕ) (h : ¬ (2 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ D)) :
    (tail c).coeff d = 0 := by
  classical
  rw [tail, coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [coeff_monomial, ite_eq_right]
  intro he
  apply h
  rw [← he, exponent_zero, exponent_one]
  exact e.property

private def normal {R : Type*} [CommRing R] (G : Fin 2 → Plane R) : Prop :=
  (∀ i, constantCoeff (G i) = 0) ∧
  (∀ i j, constantCoeff (pderiv j (G i)) = if i = j then 1 else 0)

private noncomputable def jac {R : Type*} [CommRing R] (P Q : Plane R) : Plane R :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem jac_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P Q : Plane R) :
    map f (jac P Q) = jac (map f P) (map f Q) := by
  simp [jac, pderiv_map]

private theorem coeff_linear {R : Type*} [CommRing R] (i j : Fin 2) :
    (X i : Plane R).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  classical
  rw [coeff_X]
  have eq : Finsupp.single i 1 = Finsupp.single j (1 : ℕ) ↔ i = j := by
    constructor
    · intro h
      by_contra hne
      have value := congrArg (fun d : Fin 2 →₀ ℕ => d i) h
      simp [hne] at value
    · rintro rfl
      rfl
  simp [eq]

private theorem coeff_grad {R : Type*} [CommRing R] (p : Plane R) (j : Fin 2) :
    constantCoeff (pderiv j p) = p.coeff (Finsupp.single j 1) := by
  simp [constantCoeff_eq, coeff_pderiv]

private theorem normal_shape {R : Type*} [CommRing R] {D : ℕ} (c : Fin 2 → Indices D → R) :
    normal (fun i => X i + tail (c i)) := by
  classical
  constructor
  · intro i
    rw [map_add, constantCoeff_X, zero_add, constantCoeff_eq]
    exact coeff_tail_outside _ _ (by simp)
  · intro i j
    have hz : (tail (c i)).coeff (Finsupp.single j 1) = 0 := by
      apply coeff_tail_outside
      fin_cases j <;> simp
    rw [coeff_grad, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_linear, hz, add_zero]

private theorem degree_shape {R : Type*} [CommRing R] [Nontrivial R] {D : ℕ} (hD : 1 ≤ D)
    (c : Indices D → R) (i : Fin 2) : (X i + tail c).totalDegree ≤ D := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simpa using hD
  · apply totalDegree_finsetSum_le
    intro e _
    refine (totalDegree_monomial_le _ _).trans ?_
    simpa [Function.id_def, sum_two, exponent_zero, exponent_one] using e.property.2

private theorem normalized_expansion {R : Type*} [CommRing R] [Nontrivial R] {D : ℕ}
    (hD : 1 ≤ D) (G : Fin 2 → Plane R) (hG : ∀ i, (G i).totalDegree ≤ D) (hN : normal G)
    (i : Fin 2) : X i + tail (fun e : Indices D => (G i - X i).coeff (exponent e)) = G i := by
  classical
  let P : Plane R := G i - X i
  have hP : P.totalDegree ≤ D := (totalDegree_sub _ _).trans (max_le (hG i) (by simpa using hD))
  have eq : tail (fun e : Indices D => P.coeff (exponent e)) = P := by
    ext d
    by_cases hd : 2 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ D
    · obtain ⟨e, rfl⟩ := exponent_surj d hd
      exact coeff_tail_at _ _
    · rw [coeff_tail_outside _ _ hd]
      symm
      by_cases hdegree : d 0 + d 1 ≤ D
      · have small : d 0 + d 1 < 2 := by omega
        have cases : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
          rcases (show d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 by omega)
            with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · left
            ext j
            fin_cases j <;> assumption
          · right; left
            ext j
            fin_cases j <;> simp [h0, h1]
          · right; right
            ext j
            fin_cases j <;> simp [h0, h1]
        rcases cases with rfl | rfl | rfl
        · change constantCoeff (G i - X i) = 0
          simp [hN.1 i]
        · rw [show P = G i - X i from rfl, coeff_sub, ← coeff_grad, hN.2, coeff_linear, sub_self]
        · rw [show P = G i - X i from rfl, coeff_sub, ← coeff_grad, hN.2, coeff_linear, sub_self]
      · apply coeff_eq_zero_of_totalDegree_lt
        change P.totalDegree < d.sum (fun _ n => n)
        rw [sum_two]
        omega
  change X i + tail (fun e : Indices D => P.coeff (exponent e)) = G i
  rw [eq]
  simp [P]

end BoundedCollisionIdealProof

open BoundedCollisionIdealProof in
theorem Conjectures.PlanarJacobian.BoundedCollisionIdeal : (by
  classical
  exact
    ∀ (D : ℕ), 1 ≤ D →
    let E := {e : Fin (D + 1) × Fin (D + 1) //
      2 ≤ e.1.val + e.2.val ∧ e.1.val + e.2.val ≤ D}
    let R := MvPolynomial (Fin 2 × E) ℚ
    let A := MvPolynomial (Fin 2) R
    let F : Fin 2 → A := fun i => MvPolynomial.X i +
      Finset.univ.sum (fun e : E =>
        MvPolynomial.C (MvPolynomial.X (i, e) : R) *
          MvPolynomial.X (0 : Fin 2) ^ e.val.1.val * MvPolynomial.X (1 : Fin 2) ^ e.val.2.val)
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let I : Ideal R := Ideal.span (
      ({MvPolynomial.eval (![1, 0] : Fin 2 → R) (F 0),
        MvPolynomial.eval (![1, 0] : Fin 2 → R) (F 1)} : Set R) ∪
      Set.range (fun a : Fin 2 →₀ ℕ => (J (F 0) (F 1) - 1).coeff a))
    ((1 : R) ∈ I ↔
      ∀ (k : Type) [Field k] [CharZero k],
        let A := MvPolynomial (Fin 2) k
        let J : A → A → A := fun P Q =>
          MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
            MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
        let Normal : (Fin 2 → A) → Prop := fun G =>
          (∀ i, MvPolynomial.constantCoeff (G i) = 0) ∧
          (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (G i)) =
            if i = j then 1 else 0)
        ∀ G : Fin 2 → A, (∀ i, (G i).totalDegree ≤ D) → Normal G →
          J (G 0) (G 1) = 1 → (fun i => MvPolynomial.eval (![1, 0] : Fin 2 → k) (G i)) ≠ 0)) := by
  classical
  intro D hD E R A F J I
  change ((1 : R) ∈ I ↔ ∀ (k : Type) [Field k] [CharZero k], ∀ G : Fin 2 → Plane k,
    (∀ i, (G i).totalDegree ≤ D) → normal G → jac (G 0) (G 1) = 1 →
      (fun i => eval (![1, 0] : Fin 2 → k) (G i)) ≠ 0)
  have shape (i : Fin 2) : F i = X i + tail (fun e : Indices D => X (i, e) : Indices D → R) := by
    apply congrArg (X i + ·)
    apply Finset.sum_congr rfl
    intro e _
    rw [monomial_fin_two, exponent_zero, exponent_one]
  have map_shape {k : Type} [CommRing k] (f : R →+* k) (i : Fin 2) :
      map f (F i) = X i + tail (fun e : Indices D => f (X (i, e))) := by
    rw [shape i]
    simp [tail]
  have specialize {k : Type} [CommRing k] (f : R →+* k) :
      I ≤ RingHom.ker f ↔
        ((fun i => eval (![1, 0] : Fin 2 → k) (map f (F i))) = 0) ∧
        jac (map f (F 0)) (map f (F 1)) = 1 := by
    have he (p : A) : f (eval (![1, 0] : Fin 2 → R) p) =
        eval (![1, 0] : Fin 2 → k) (map f p) := by
      have hv : (f ∘ (![1, 0] : Fin 2 → R)) = (![1, 0] : Fin 2 → k) := by
        funext i
        fin_cases i <;> simp
      rw [map_eval, hv]
    have hc (d : Fin 2 →₀ ℕ) : f ((J (F 0) (F 1) - 1).coeff d) =
        (jac (map f (F 0)) (map f (F 1)) - 1).coeff d := by
      change f ((jac (F 0) (F 1) - 1).coeff d) = _
      rw [← coeff_map, map_sub, map_one, jac_map]
    have hit (i : Fin 2) : eval (![1, 0] : Fin 2 → R) (F i) ∈ I := by
      apply Ideal.subset_span
      apply Or.inl
      fin_cases i <;> simp
    have err (d : Fin 2 →₀ ℕ) : (J (F 0) (F 1) - 1).coeff d ∈ I :=
      Ideal.subset_span (Or.inr ⟨d, rfl⟩)
    constructor
    · intro h
      refine ⟨funext fun i => ?_, sub_eq_zero.mp ?_⟩
      · rw [← he]
        exact RingHom.mem_ker.mp (h (hit i))
      · ext d
        rw [AddMonoidAlgebra.coeff_zero, ← hc]
        exact RingHom.mem_ker.mp (h (err d))
    · rintro ⟨hcoll, hj⟩
      apply Ideal.span_le.mpr
      intro x hx
      rcases hx with hpair | ⟨d, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
        rcases hpair with rfl | rfl
        · exact RingHom.mem_ker.mpr ((he _).trans (congrFun hcoll 0))
        · exact RingHom.mem_ker.mpr ((he _).trans (congrFun hcoll 1))
      · apply RingHom.mem_ker.mpr
        simp [hc, hj]
  constructor
  · intro hI k _ _ G hG hN hj hcoll
    let c : Fin 2 × Indices D → k := fun ij => (G ij.1 - X ij.1).coeff (exponent ij.2)
    let f : R →+* k := (aeval c).toRingHom
    have hf (i : Fin 2) : map f (F i) = G i := by
      rw [map_shape]
      change X i + tail (fun e : Indices D => aeval c (X (i, e))) = G i
      simpa only [aeval_X, c] using normalized_expansion hD G hG hN i
    have hk : I ≤ RingHom.ker f := (specialize f).mpr (by simp [hf, hcoll, hj])
    have hone := RingHom.mem_ker.mp (hk hI)
    exact one_ne_zero ((map_one f).symm.trans hone)
  · intro h
    by_contra hn
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I (fun he => hn (he ▸ Submodule.mem_top))
    let _ : M.IsMaximal := hM
    let k := R ⧸ M
    let _ : Field k := Ideal.Quotient.field M
    let f : R →+* k := Ideal.Quotient.mk M
    let _ : CharZero k := charZero_of_injective_ringHom (f.comp (C : ℚ →+* R)).injective
    have hf : I ≤ RingHom.ker f := fun x hx =>
      RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hIM hx))
    obtain ⟨hcoll, hj⟩ := (specialize f).mp hf
    let G : Fin 2 → Plane k := fun i => map f (F i)
    have hG (i : Fin 2) : (G i).totalDegree ≤ D := by
      change (map f (F i)).totalDegree ≤ D
      rw [map_shape]
      exact degree_shape hD _ _
    have hN : normal G := by
      have eq : G = fun i => X i + tail (fun e : Indices D => f (X (i, e))) := funext (map_shape f)
      rw [eq]
      exact normal_shape _
    exact h k G hG hN hj hcoll
