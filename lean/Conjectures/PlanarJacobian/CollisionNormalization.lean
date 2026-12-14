import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Conjectures.PlanarJacobian.AffineNormalization


namespace CollisionInput

open MvPolynomial

variable {k : Type*} [Field k]

private abbrev Poly (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private noncomputable def shift (s t : k) : Fin 2 → Poly k :=
  ![C s + C (t-s) * X 0, X 1]

private theorem degree_shift (s t : k) (F : Poly k) :
    (bind₁ (shift s t) F).totalDegree ≤ F.totalDegree := by
  classical
  have hv (i : Fin 2) : ((shift s t) i).totalDegree ≤ 1 := by
    fin_cases i
    · apply (totalDegree_add _ _).trans
      refine max_le (by simp) ((totalDegree_mul _ _).trans ?_)
      rw [totalDegree_C, totalDegree_X, zero_add]
    · simp [shift]
  rw [F.as_sum] at ⊢
  rw [map_sum, ← F.as_sum]
  apply totalDegree_finsetSum_le
  intro v h
  have deg := le_totalDegree h
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at deg
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, bind₁_X_right, bind₁_C_right]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v 0) (hv 0))) ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v 1) (hv 1)))).trans deg)

private theorem derivative_shift (s t : k) (p : Poly k) (i : Fin 2) :
    pderiv i (bind₁ (shift s t) p) =
      ((![C (t-s), 1] : Fin 2 → Poly k) i) * bind₁ (shift s t) (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    simp only [map_mul, bind₁_X_right, pderiv_mul, map_add, hp]
    fin_cases i <;> fin_cases j <;>
      simp [shift, pderiv_X] <;> ring

private theorem eval_shift (w : Fin 2 → k) (s t : k) (p : Poly k) :
    eval w (bind₁ (shift s t) p) = eval (![s + (t-s)*w 0,w 1] : Fin 2 → k) p := by
  change aeval w (bind₁ (shift s t) p) = aeval _ p
  rw [aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp [shift]

theorem normalize_input (F : Fin 2 → MvPolynomial (Fin 2) k) (s t : k) (hst : s ≠ t)
    (D : ℕ) (hd : ∀ i, (F i).totalDegree ≤ D)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    ∃ H : Fin 2 → MvPolynomial (Fin 2) k, (∀ i, (H i).totalDegree ≤ D) ∧
      IsUnit (pderiv 0 (H 0) * pderiv 1 (H 1) - pderiv 1 (H 0) * pderiv 0 (H 1)) ∧
      (∀ i, eval (0 : Fin 2 → k) (H i) = eval (![s,0] : Fin 2 → k) (F i)) ∧
      (∀ i, eval (![1,0] : Fin 2 → k) (H i) = eval (![t,0] : Fin 2 → k) (F i)) := by
  classical
  let H := fun i => bind₁ (shift s t) (F i)
  refine ⟨H, fun i => (degree_shift s t (F i)).trans (hd i), ?_, ?_, ?_⟩
  · dsimp only [H]
    have hu : IsUnit (C (t-s) : Poly k) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hst.symm)).map C
    convert hu.mul (hJ.map (bind₁ (shift s t))) using 1
    simp [derivative_shift, map_sub, map_mul]
    ring
  · intro i
    simpa [H] using eval_shift (0 : Fin 2 → k) s t (F i)
  · intro i
    simpa [H] using eval_shift (![1,0] : Fin 2 → k) s t (F i)

end CollisionInput


open MvPolynomial
open scoped Matrix

namespace GoldbachCollision

theorem normalized_collision {k : Type*} [Field k] [CharZero k] (D : ℕ)
    (H : Fin 2 → MvPolynomial (Fin 2) k) (hd : ∀ i, (H i).totalDegree ≤ D)
    (hJ : IsUnit (pderiv 0 (H 0) * pderiv 1 (H 1) - pderiv 1 (H 0) * pderiv 0 (H 1)))
    (hc : ∀ i, eval (![1,0] : Fin 2 → k) (H i) = eval (0 : Fin 2 → k) (H i)) :
    ∃ N : Fin 2 → MvPolynomial (Fin 2) k,
      (∀ i, (N i).totalDegree ≤ D) ∧
      ((∀ i, constantCoeff (N i) = 0) ∧
        ∀ i j, constantCoeff (pderiv j (N i)) = if i = j then 1 else 0) ∧
      pderiv 0 (N 0) * pderiv 1 (N 1) - pderiv 1 (N 0) * pderiv 0 (N 1) = 1 ∧
      (fun i => eval (![1,0] : Fin 2 → k) (N i)) = 0 := by
  classical
  let M : Matrix (Fin 2) (Fin 2) k := fun i j => constantCoeff (pderiv j (H i))
  let N : Fin 2 → MvPolynomial (Fin 2) k := fun i =>
    Finset.univ.sum (fun j : Fin 2 => C ((M⁻¹) i j) * (H j - C (constantCoeff (H j))))
  have hn := Conjectures.PlanarJacobian.AffineNormalization k H hJ
  refine ⟨N, ?_, hn.1, hn.2.1, ?_⟩
  · intro i
    apply totalDegree_finsetSum_le
    intro j _
    calc
      _ ≤ (C ((M⁻¹) i j) : MvPolynomial (Fin 2) k).totalDegree +
           (H j - C (constantCoeff (H j))).totalDegree := totalDegree_mul _ _
      _ ≤ D := by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_sub_C_le ..).trans (hd j)
  · have he : ∀ i, eval (![1,0] : Fin 2 → k) (H i) = constantCoeff (H i) := by
      simpa only [MvPolynomial.eval_zero] using hc
    funext i
    simp [N, he]

end GoldbachCollision

open MvPolynomial
open scoped Matrix

namespace PlanarCollisionMain

private theorem eval_injective {k : Type*} [Field k]
    {F G : Fin 2 → MvPolynomial (Fin 2) k}
    (h : (fun i => bind₁ F (G i)) = MvPolynomial.X) :
    Function.Injective (fun a : Fin 2 → k => fun i => eval a (F i)) := by
  intro a b hab
  funext i
  have comp (w : Fin 2 → k) : eval w (bind₁ F (G i)) = eval (fun j => eval w (F j)) (G i) :=
    eval₂Hom_bind₁ _ w F (G i)
  calc
    a i = eval a (MvPolynomial.X i) := by simp
    _ = eval a (bind₁ F (G i)) := by rw [congrFun h i]
    _ = eval (fun j => eval a (F j)) (G i) := comp a
    _ = eval (fun j => eval b (F j)) (G i) := congrArg (fun w : Fin 2 → k => eval w (G i)) hab
    _ = eval b (bind₁ F (G i)) := (comp b).symm
    _ = eval b (MvPolynomial.X i) := by rw [congrFun h i]
    _ = b i := by simp

end PlanarCollisionMain

theorem Conjectures.PlanarJacobian.CollisionNormalization : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Normal : (Fin 2 → A) → Prop := fun F =>
      (∀ i, MvPolynomial.constantCoeff (F i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (F i)) =
        if i = j then 1 else 0)
    let Eval : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) :=
      fun F a i => MvPolynomial.eval a (F i)
    let Along : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) → k → Fin 2 → k :=
      fun F a v t i => MvPolynomial.eval (fun j => a j + t * v j) (F i)
    let LineCriterion : Prop := ∀ (F : Fin 2 → A) (a v : Fin 2 → k),
      v ≠ 0 → IsUnit (J (F 0) (F 1)) → Function.Injective (Along F a v) → Inv F
    LineCriterion → ∀ D : ℕ,
    ((∃ F : Fin 2 → A, (∀ i, (F i).totalDegree ≤ D) ∧ IsUnit (J (F 0) (F 1)) ∧ ¬ Inv F) ↔
      ∃ F : Fin 2 → A, (∀ i, (F i).totalDegree ≤ D) ∧ Normal F ∧
        J (F 0) (F 1) = 1 ∧ Eval F (![1, 0] : Fin 2 → k) = 0)) := by
  classical
  intro k _ _ _ A X J Inv Normal Eval Along LineCriterion hline D
  have hv : (![1, 0] : Fin 2 → k) ≠ 0 := by
    intro heq
    have he := congrFun heq 0
    change (1 : k) = 0 at he
    exact one_ne_zero he
  constructor
  · rintro ⟨F, hd, hJ, hnon⟩
    have hninj : ¬ Function.Injective (Along F 0 (![1,0] : Fin 2 → k)) :=
      fun hinj => hnon (hline F 0 _ hv hJ hinj)
    change ¬ (∀ ⦃s t : k⦄, Along F 0 (![1,0] : Fin 2 → k) s = Along F 0 (![1,0] : Fin 2 → k) t → s = t) at hninj
    push Not at hninj
    obtain ⟨s, t, he, hst⟩ := hninj
    have line_eval (z : k) (i : Fin 2) : Along F 0 (![1,0] : Fin 2 → k) z i = eval (![z,0] : Fin 2 → k) (F i) := by
      dsimp only [Along]
      apply congrArg (fun w : Fin 2 → k => eval w (F i))
      funext j
      fin_cases j <;> simp
    have hc (i : Fin 2) : eval (![s,0] : Fin 2 → k) (F i) = eval (![t,0] : Fin 2 → k) (F i) :=
      (line_eval s i).symm.trans ((congrFun he i).trans (line_eval t i))
    obtain ⟨H, hdH, hJH, hzero, hone⟩ := CollisionInput.normalize_input F s t hst D hd hJ
    exact GoldbachCollision.normalized_collision D H hdH hJH (fun i => (hone i).trans ((hc i).symm.trans (hzero i).symm))
  · rintro ⟨F, hd, hN, hJ, hc⟩
    refine ⟨F, hd, hJ ▸ isUnit_one, ?_⟩
    rintro ⟨G, hleft, _⟩
    apply hv
    apply PlanarCollisionMain.eval_injective hleft
    change Eval F (![1,0] : Fin 2 → k) = Eval F 0
    rw [hc]
    funext i
    change 0 = eval (0 : Fin 2 → k) (F i)
    rw [MvPolynomial.eval_zero]
    exact (hN.1 i).symm
