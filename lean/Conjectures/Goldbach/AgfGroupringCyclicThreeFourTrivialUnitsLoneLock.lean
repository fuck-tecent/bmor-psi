import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CyclicUnitNorm
open AddMonoidAlgebra

abbrev A (n : ℕ) := AddMonoidAlgebra ℤ (ZMod n)

lemma coeff_prod {n : ℕ} [NeZero n] (x y : A n) (i : ZMod n) :
    (x*y).coeff i = ∑ j : ZMod n, x.coeff j * y.coeff (-j+i) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]

lemma sum3 {M : Type} [AddCommMonoid M] (f : ZMod 3 → M) :
    (∑ j, f j) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

lemma sum4 {M : Type} [AddCommMonoid M] (f : ZMod 4 → M) :
    (∑ j, f j) = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

-- A sum of integer squares equal to one leaves only coefficients of size zero or one.
lemma norm_one {n : ℕ} [NeZero n] (x : A n)
    (h : (∑ j, x.coeff j ^ 2) = 1) : x.coeff.sum (fun _ c => c.natAbs) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, Nat.cast_one, ← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : x.coeff j ^ 2 ≤ (1 : ℤ) ^ 2 := by
    rw [one_pow, ← h]
    exact Finset.single_le_sum (f := fun i => x.coeff i ^ 2) (fun i _ => sq_nonneg _) hj
  have hsm := Int.natAbs_le_iff_sq_le.mpr hle
  have hc : x.coeff j = 0 ∨ x.coeff j = 1 ∨ x.coeff j = -1 := by omega
  rcases hc with h0 | h0 | h0 <;> rw [h0] <;> decide

lemma sq_of_prod {a b : ℤ} (h : a * b = 1) : a^2 = 1 := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h | h <;> rw [h] <;> decide

lemma nonneg_factor {a b : ℤ} (h : a * b = 1) (ha : 0 ≤ a) : a = 1 := by
  have := Int.eq_one_or_neg_one_of_mul_eq_one h
  omega

-- Evaluate at 1 and take the squared norm at a primitive cube root.
def aug3 (x : A 3) := x.coeff 0 + x.coeff 1 + x.coeff 2

def norm3 (x : A 3) :=
  x.coeff 0 ^ 2 + x.coeff 1 ^ 2 + x.coeff 2 ^ 2 -
    x.coeff 0 * x.coeff 1 - x.coeff 1 * x.coeff 2 - x.coeff 0 * x.coeff 2

-- For order four the real evaluations are at 1 and -1, and the norm is at i.
def aug4 (x : A 4) := x.coeff 0 + x.coeff 1 + x.coeff 2 + x.coeff 3
def alt4 (x : A 4) := x.coeff 0 - x.coeff 1 + x.coeff 2 - x.coeff 3
def norm4 (x : A 4) := (x.coeff 0 - x.coeff 2)^2 + (x.coeff 1 - x.coeff 3)^2

lemma mul3 (x y : A 3) :
    aug3 (x*y) = aug3 x * aug3 y ∧
    norm3 (x*y) = norm3 x * norm3 y := by
  have e0 : (x*y).coeff 0 =
      x.coeff 0 * y.coeff 0 + x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1 := by
    rw [coeff_prod, sum3]
    rfl
  have e1 : (x*y).coeff 1 =
      x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 + x.coeff 2 * y.coeff 2 := by
    rw [coeff_prod, sum3]
    rfl
  have e2 : (x*y).coeff 2 =
      x.coeff 0 * y.coeff 2 + x.coeff 1 * y.coeff 1 + x.coeff 2 * y.coeff 0 := by
    rw [coeff_prod, sum3]
    rfl
  unfold aug3 norm3
  rw [e0, e1, e2]
  constructor <;> ring

lemma mul4 (x y : A 4) :
    aug4 (x*y) = aug4 x * aug4 y ∧
    alt4 (x*y) = alt4 x * alt4 y ∧
    norm4 (x*y) = norm4 x * norm4 y := by
  have e0 : (x*y).coeff 0 =
      x.coeff 0 * y.coeff 0 + x.coeff 1 * y.coeff 3 + x.coeff 2 * y.coeff 2 + x.coeff 3 * y.coeff 1 := by
    rw [coeff_prod, sum4]
    rfl
  have e1 : (x*y).coeff 1 =
      x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 + x.coeff 2 * y.coeff 3 + x.coeff 3 * y.coeff 2 := by
    rw [coeff_prod, sum4]
    rfl
  have e2 : (x*y).coeff 2 =
      x.coeff 0 * y.coeff 2 + x.coeff 1 * y.coeff 1 + x.coeff 2 * y.coeff 0 + x.coeff 3 * y.coeff 3 := by
    rw [coeff_prod, sum4]
    rfl
  have e3 : (x*y).coeff 3 =
      x.coeff 0 * y.coeff 3 + x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1 + x.coeff 3 * y.coeff 0 := by
    rw [coeff_prod, sum4]
    rfl
  unfold aug4 alt4 norm4
  rw [e0, e1, e2, e3]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma unit3 (x : A 3) (hx : IsUnit x) : x.coeff.sum (fun _ c => c.natAbs) = 1 := by
  obtain ⟨y,hy⟩ := hx.exists_right_inv
  obtain ⟨ha,hb⟩ := mul3 x y
  have h2 : (0 : ZMod 3) ≠ 2 := by decide
  rw [hy, show aug3 1 = 1 by simp [aug3, one_def, h2]] at ha
  rw [hy, show norm3 1 = 1 by simp [norm3, one_def, h2]] at hb
  have hs := sq_of_prod ha.symm
  have ht := nonneg_factor hb.symm (by
    unfold norm3
    linarith only [sq_nonneg (x.coeff 0 - x.coeff 1),
      sq_nonneg (x.coeff 1 - x.coeff 2), sq_nonneg (x.coeff 0 - x.coeff 2)])
  apply norm_one
  rw [sum3]
  unfold aug3 at hs
  unfold norm3 at ht
  linarith only [hs,ht]

lemma unit4 (x : A 4) (hx : IsUnit x) : x.coeff.sum (fun _ c => c.natAbs) = 1 := by
  obtain ⟨y,hy⟩ := hx.exists_right_inv
  obtain ⟨ha,hb,hc⟩ := mul4 x y
  have h1 : (0 : ZMod 4) ≠ 1 := by decide
  have h2 : (0 : ZMod 4) ≠ 2 := by decide
  have h3 : (0 : ZMod 4) ≠ 3 := by decide
  rw [hy, show aug4 1 = 1 by simp [aug4, one_def, h1, h2, h3]] at ha
  rw [hy, show alt4 1 = 1 by simp [alt4, one_def, h1, h2, h3]] at hb
  rw [hy, show norm4 1 = 1 by simp [norm4, one_def, h1, h2, h3]] at hc
  have hs := sq_of_prod ha.symm
  have ht := sq_of_prod hb.symm
  have hr := nonneg_factor hc.symm (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply norm_one
  rw [sum4]
  unfold aug4 at hs
  unfold alt4 at ht
  unfold norm4 at hr
  linarith only [hs,ht,hr]

end CyclicUnitNorm

open CyclicUnitNorm

theorem Conjectures.Goldbach.AgfGroupringCyclicThreeFourTrivialUnitsLoneLock : (by
  classical
  exact
    (∀ u : AddMonoidAlgebra ℤ (ZMod 3),
      IsUnit u → u.coeff.sum (fun _ c => c.natAbs) = 1) ∧
    (∀ u : AddMonoidAlgebra ℤ (ZMod 4),
      IsUnit u → u.coeff.sum (fun _ c => c.natAbs) = 1) ∧
    (∀ (s : ℕ) (f : Fin s → AddMonoidAlgebra ℤ (ZMod 4)),
      (∀ i : Fin s, IsUnit (f i)) →
      (∑ i : Fin s, f i).coeff.sum (fun _ c => c.natAbs) ≤ s)) := by
  refine ⟨unit3, unit4, ?_⟩
  intro s f hf
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), AddMonoidAlgebra.coeff_sum]
  simp only [Finset.sum_apply']
  calc
    _ ≤ ∑ j : ZMod 4, ∑ i : Fin s, ((f i).coeff j).natAbs :=
      Finset.sum_le_sum fun j _ => Int.natAbs_sum_le _ _
    _ = ∑ _i : Fin s, (1 : ℕ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← unit4 (f i) (hf i), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    _ = s := by simp
