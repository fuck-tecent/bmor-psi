import Mathlib

namespace LineBezoutProof
open MvPolynomial
abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k]

noncomputable def restrictLine (a v : Fin 2 → k) (P : A k) : Polynomial k :=
  eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

noncomputable def diff (p : Polynomial k) : A k :=
  p.support.sum (fun n => (Finset.range n).sum (fun i =>
    C (p.coeff n) * X (0 : Fin 2) ^ i * X (1 : Fin 2) ^ (n-1-i)))

noncomputable def bracket (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

end LineBezoutProof

namespace LineBezoutProof

open MvPolynomial
variable {k : Type*} [Field k]

private theorem deriv_restrict (a v : Fin 2 → k) (P : A k) :
    (restrictLine a v P).derivative =
      Polynomial.C (v 0) * restrictLine a v (pderiv 0 P) +
      Polynomial.C (v 1) * restrictLine a v (pderiv 1 P) := by
  unfold restrictLine
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]; ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [eval₂_mul, eval₂_add, Polynomial.derivative_mul, hp] <;> ring

theorem tangent_nonzero [CharZero k] (P Q : A k) (a v : Fin 2 → k) (hv : v ≠ 0)
    (hJ : IsUnit (bracket P Q)) (t : k) :
    ¬ ((restrictLine a v P).derivative.eval t = 0 ∧
      (restrictLine a v Q).derivative.eval t = 0) := by
  let E : A k →+* k := (Polynomial.evalRingHom t).comp
    (eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X))
  have hdet : E (pderiv 0 P) * E (pderiv 1 Q) - E (pderiv 1 P) * E (pderiv 0 Q) ≠ 0 := by
    simpa only [bracket, map_sub, map_mul] using (hJ.map E).ne_zero
  rintro ⟨hP, hQ⟩
  simp only [deriv_restrict, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hP hQ
  change v 0 * E (pderiv 0 P) + v 1 * E (pderiv 1 P) = 0 at hP
  change v 0 * E (pderiv 0 Q) + v 1 * E (pderiv 1 Q) = 0 at hQ
  let D := E (pderiv 0 P) * E (pderiv 1 Q) - E (pderiv 1 P) * E (pderiv 0 Q)
  have h0 : v 0 * D = 0 := by
    dsimp only [D]
    linear_combination E (pderiv 1 Q) * hP - E (pderiv 1 P) * hQ
  have h1 : v 1 * D = 0 := by
    dsimp only [D]
    linear_combination E (pderiv 0 P) * hQ - E (pderiv 0 Q) * hP
  apply hv
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right hdet
  · exact (mul_eq_zero.mp h1).resolve_right hdet

end LineBezoutProof

namespace LineBezoutProof

open MvPolynomial

theorem diff_off {k : Type*} [Field k] (p : Polynomial k) (s t : k) :
    (s-t) * eval (![s,t] : Fin 2 → k) (diff p) = p.eval s - p.eval t := by
  classical
  simp only [diff, map_sum, map_mul, map_pow, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp_rw [mul_assoc (p.coeff n)]
  rw [← Finset.mul_sum, ← mul_sub, ← geom_sum₂_mul s t n]
  ring

end LineBezoutProof

namespace LineBezoutProof

theorem diff_diag {k : Type*} [Field k] (p : Polynomial k) (t : k) :
    MvPolynomial.eval (![t,t] : Fin 2 → k) (diff p) = p.derivative.eval t := by
  rw [Polynomial.derivative_apply, Polynomial.eval_sum]
  simp [diff, Polynomial.sum, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = ∑ _ ∈ Finset.range n, p.coeff n * t^(n-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc, ←pow_add, show i+(n-1-i)=n-1 by have := Finset.mem_range.mp hi; omega]
    _ = _ := by simp; ring

end LineBezoutProof

namespace LineBezoutProof

/-- A pair generates the unit ideal precisely when its vanishing locus is empty.
This is the two-generator instance of Hilbert's Nullstellensatz. -/
theorem bezout_iff {k : Type*} [Field k] [IsAlgClosed k] (P Q : A k) :
    (∃ U V : A k, U*P + V*Q = 1) ↔
      ∀ x : Fin 2 → k, ¬ (MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0) := by
  constructor
  · rintro ⟨U,V,h⟩ x ⟨hp,hq⟩
    have h' := congrArg (MvPolynomial.eval x) h
    apply (zero_ne_one : (0:k) ≠ 1)
    simpa only [map_add,map_mul,hp,hq,mul_zero,add_zero,map_one] using h'
  · intro h
    let I : Ideal (A k) := Ideal.span {P,Q}
    have hP : P ∈ I := Ideal.subset_span (by simp)
    have hQ : Q ∈ I := Ideal.subset_span (by simp)
    have hempty : MvPolynomial.zeroLocus k I = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply h x
      simpa only [MvPolynomial.aeval_eq_eval] using And.intro (hx P hP) (hx Q hQ)
    have hrad : (1 : A k) ∈ I.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) I, hempty,
        MvPolynomial.vanishingIdeal_empty]
      exact Submodule.mem_top
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hrad
    exact Ideal.mem_span_pair.mp (show (1 : A k) ∈ I by simpa only [one_pow] using hn)

end LineBezoutProof

namespace LineBezoutProof
open MvPolynomial
variable {k : Type*} [Field k]

theorem restrict_eval (a v : Fin 2 → k) (P : A k) (t : k) :
    (restrictLine a v P).eval t = eval (fun j => a j + t * v j) P := by
  change Polynomial.evalRingHom t (eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext; simp
  rw [hc]
  change eval _ P = eval _ P
  congr 2
  funext i
  change (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).eval t = _
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]

theorem separate_parameters
    (offDiag : ∀ (P : Polynomial k) (s t : k), (s-t)*eval (![s,t] : Fin 2 → k) (diff P) =
      P.eval s - P.eval t)
    (onDiag : ∀ (P : Polynomial k) (t : k), eval (![t,t] : Fin 2 → k) (diff P) =
      P.derivative.eval t)
    (p : Fin 2 → Polynomial k)
    (smooth : ∀ t : k, ¬((p 0).derivative.eval t = 0 ∧ (p 1).derivative.eval t = 0)) :
    Function.Injective (fun t : k => fun i => (p i).eval t) ↔
    ∀ x : Fin 2 → k, ¬ (eval x (diff (p 0)) = 0 ∧ eval x (diff (p 1)) = 0) := by
  constructor
  · intro inj x zeroes
    have vec : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rcases zeroes with ⟨z₀,z₁⟩
    rw [vec] at z₀ z₁
    change eval ![x 0, x 1] (diff (p 0)) = 0 at z₀
    change eval ![x 0, x 1] (diff (p 1)) = 0 at z₁
    have eqval (i : Fin 2) (z : eval ![x 0, x 1] (diff (p i)) = 0) :
        (p i).eval (x 0) = (p i).eval (x 1) := by
      have e := offDiag (p i) (x 0) (x 1)
      rw [z,mul_zero] at e
      exact sub_eq_zero.mp e.symm
    have same := inj (show (fun i => (p i).eval (x 0)) = fun i => (p i).eval (x 1) by
      funext i
      fin_cases i
      · exact eqval 0 z₀
      · exact eqval 1 z₁)
    rw [same, onDiag] at z₀ z₁
    exact smooth (x 1) ⟨z₀,z₁⟩
  · intro apart s t eqval
    by_contra hne
    have van (i : Fin 2) : eval ![s,t] (diff (p i)) = 0 := by
      have e := offDiag (p i) s t
      have eqi : (p i).eval s = (p i).eval t := congrFun eqval i
      rw [eqi, sub_self] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
    exact apart ![s,t] ⟨van 0,van 1⟩

end LineBezoutProof

open LineBezoutProof in
theorem Conjectures.PlanarJacobian.LineBezout : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let restrict : (Fin 2 → k) → (Fin 2 → k) → A → Polynomial k := fun a v P =>
      MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P
    let diff : Polynomial k → A := fun p =>
      p.support.sum (fun n => (Finset.range n).sum (fun i =>
        MvPolynomial.C (p.coeff n) * X 0 ^ i * X 1 ^ (n - 1 - i)))
    let Along : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) → k → Fin 2 → k :=
      fun F a v t i => MvPolynomial.eval (fun j => a j + t * v j) (F i)
    ∀ (F : Fin 2 → A) (a v : Fin 2 → k), v ≠ 0 → IsUnit (J (F 0) (F 1)) →
    (Function.Injective (Along F a v) ↔
      ∃ U V : A, U * diff (restrict a v (F 0)) + V * diff (restrict a v (F 1)) = 1)) := by
  intro k _ _ _
  dsimp only
  intro F a v hv hJ
  let p (i : Fin 2) := restrictLine a v (F i)
  have along : (fun (t : k) (i : Fin 2) => MvPolynomial.eval (fun j => a j + t * v j) (F i)) =
      (fun (t : k) (i : Fin 2) => (p i).eval t) := by
    funext t i
    exact (restrict_eval a v (F i) t).symm
  change Function.Injective _ ↔ ∃ U V, U * diff (p 0) + V * diff (p 1) = 1
  rw [along, bezout_iff]
  exact separate_parameters diff_off diff_diag p (tangent_nonzero (F 0) (F 1) a v hv hJ)
