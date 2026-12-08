import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.R20MatrixHuWeiNecessaryAux

private lemma dvd_prod_sub_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (f h : α → ℤ) (g : ℤ) (hf : ∀ x ∈ s, g ∣ f x - h x) :
    g ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, h x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : g ∣ f a - h a := hf a (Finset.mem_insert_self a s)
    have h2 : g ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, h x) :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hEq : f a * (∏ x ∈ s, f x) - h a * (∏ x ∈ s, h x) =
        (f a - h a) * (∏ x ∈ s, f x) + h a * ((∏ x ∈ s, f x) - (∏ x ∈ s, h x)) := by
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

end Conjectures.Goldbach.R20MatrixHuWeiNecessaryAux

theorem Conjectures.Goldbach.R20MatrixHuWeiNecessary : (by
    classical
    exact ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : ℤ)
      (X Y : Matrix (Fin n) (Fin n) ℤ),
      X + Y = A → X.det = p → Y.det = q →
      (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) ∣
        p - (-1) ^ n * q) := by
  classical
  intro n A p q X Y hXY hXdet hYdet
  have hX : X = A - Y := eq_sub_of_add_eq hXY
  subst hXdet hYdet
  have hneg : (-Y).det = (-1 : ℤ) ^ n * Y.det := by
    rw [Matrix.det_neg, Fintype.card_fin]
  rw [← hneg, hX, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun σ _ => ?_)
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  refine Conjectures.Goldbach.R20MatrixHuWeiNecessaryAux.dvd_prod_sub_prod
    Finset.univ (fun i => (A - Y) (σ i) i) (fun i => (-Y) (σ i) i)
    (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) (fun i _ => ?_)
  have hsub : (A - Y) (σ i) i - (-Y) (σ i) i = A (σ i) i := by
    simp [Matrix.sub_apply, Matrix.neg_apply]
  rw [hsub]
  exact Finset.gcd_dvd (Finset.mem_univ (σ i, i))
