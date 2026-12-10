import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace F2tCase2

open Polynomial

theorem polynomial_part (pa pb a b : Polynomial (ZMod 2)) (ts tu : ℕ)
    (hcoprime : IsCoprime pa pb) (ha : a.natDegree < ts) (hb : b.natDegree < tu)
    (hts : 2 * ts < pa.natDegree + pb.natDegree)
    (htu : 2 * tu + 1 < pa.natDegree + pb.natDegree)
    (hpa : pa ∣ a ^ 2 + X * b ^ 2) (hpb : pb ∣ a ^ 2 + X * b ^ 2) :
    a = 0 ∧ b = 0 := by
  have hzero : a ^ 2 + X * b ^ 2 = 0 := by
    by_contra hne
    have hpa0 : pa ≠ 0 := by
      intro hp
      subst pa
      exact hne (zero_dvd_iff.mp hpa)
    have hpb0 : pb ≠ 0 := by
      intro hp
      subst pb
      exact hne (zero_dvd_iff.mp hpb)
    have haDegree : (a ^ 2).natDegree < pa.natDegree + pb.natDegree := by
      rw [natDegree_pow]
      omega
    have hbDegree : (X * b ^ 2).natDegree < pa.natDegree + pb.natDegree := by
      have hmul : (X * b ^ 2).natDegree ≤
          (X : Polynomial (ZMod 2)).natDegree + (b ^ 2).natDegree :=
        natDegree_mul_le
      rw [natDegree_X, natDegree_pow] at hmul
      omega
    have hsmall := (natDegree_add_le (a ^ 2) (X * b ^ 2)).trans_lt
      (max_lt haDegree hbDegree)
    have hlarge := natDegree_le_of_dvd (hcoprime.mul_dvd hpa hpb) hne
    rw [natDegree_mul hpa0 hpb0] at hlarge
    exact (not_lt_of_ge hlarge) hsmall
  by_cases hb0 : b = 0
  · refine ⟨?_, hb0⟩
    simpa [hb0] using hzero
  · have heq : a ^ 2 = -(X * b ^ 2) := eq_neg_of_add_eq_zero_left hzero
    have hdegree := congrArg natDegree heq
    rw [natDegree_neg, natDegree_mul X_ne_zero (pow_ne_zero _ hb0), natDegree_X,
      natDegree_pow, natDegree_pow] at hdegree
    omega

end F2tCase2

open scoped BigOperators

namespace Case2Gowers

private theorem expect_sq {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (𝔼 a, f a) ^ 2 ≤ 𝔼 a, f a ^ 2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : A => (1 : ℝ)) f

private theorem expect_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : (𝔼 a, f a) ≤ 𝔼 a, g a :=
  Finset.expect_le_expect fun a _ => h a

private theorem expect_translate {A : Type*} [Fintype A] [AddGroup A]
    (f : A → ℝ) (t : A) : (𝔼 a, f (a + t)) = 𝔼 a, f a :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

private def differ {G : Type*} [Add G] (f : G → ℝ) (t : G) : G → ℝ :=
  fun x => f x * f (x + t)

private theorem subgroup_square {G : Type*} [Fintype G] [AddCommGroup G]
    (K : AddSubgroup G) [Fintype K] (f : G → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 k : K, 𝔼 x, differ f (k : G) x := by
  calc
    (𝔼 x, f x) ^ 2 = (𝔼 x, 𝔼 a : K, f (x + (a : G))) ^ 2 := by
      rw [Finset.expect_comm]
      simp_rw [expect_translate, Fintype.expect_const]
    _ ≤ 𝔼 x, (𝔼 a : K, f (x + (a : G))) ^ 2 := expect_sq _
    _ = 𝔼 x, 𝔼 a : K, 𝔼 b : K, f (x + (a : G)) * f (x + (b : G)) := by
      simp_rw [sq, Fintype.expect_mul_expect]
    _ = 𝔼 a : K, 𝔼 b : K, 𝔼 x, f (x + (a : G)) * f (x + (b : G)) := by
      rw [Finset.expect_comm]
      congr 1
      funext a
      exact Finset.expect_comm _ _ _
    _ = 𝔼 a : K, 𝔼 b : K, 𝔼 x, differ f (b : G) x := by
      congr 1
      funext a
      refine Fintype.expect_equiv (Equiv.addRight (-a)) _ _ (fun b => ?_)
      have h := expect_translate (fun x => differ f ((b + -a : K) : G) x) (a : G)
      simpa [differ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    _ = 𝔼 b : K, 𝔼 x, differ f (b : G) x := Fintype.expect_const _

private theorem iter_square {A G : Type*} [Fintype A] [Nonempty A]
    [Fintype G] [AddCommGroup G] (K : AddSubgroup G) [Fintype K]
    (f : A → G → ℝ) :
    (𝔼 a, 𝔼 x, f a x) ^ 2 ≤ 𝔼 a, 𝔼 b : K, 𝔼 x, differ (f a) (b : G) x :=
  (expect_sq _).trans (expect_mono (fun a => subgroup_square K (f a)))

private theorem exp_cube {G : Type*} [AddCommGroup G] (f : G → ℝ) (a b c x : G) :
    differ (differ (differ f a) b) c x =
      ∏ ε : Fin 3 → Bool, f (x + (if ε 0 then a else 0) + (if ε 1 then b else 0) +
        (if ε 2 then c else 0)) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun u => (u 0, u 1, u 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := by intro u; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨u, v, w⟩; rfl }
  have hp := Fintype.prod_equiv e
    (fun ε => f (x + (if ε 0 then a else 0) + (if ε 1 then b else 0) +
      (if ε 2 then c else 0)))
    (fun t : Bool × Bool × Bool =>
      f (x + (if t.1 then a else 0) + (if t.2.1 then b else 0) +
        (if t.2.2 then c else 0))) (fun _ => rfl)
  rw [hp]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, Bool.false_eq_true, ite_false,
    ite_true, add_zero, differ]
  simp only [add_left_comm, add_comm, mul_left_comm, mul_comm]

private theorem averaged_u3 {G : Type*} [Fintype G] [AddCommGroup G]
    (K : AddSubgroup G) [Fintype K] (f : G → ℝ) :
    (𝔼 x, f x) ^ 8 ≤ 𝔼 a : K, 𝔼 b : K, 𝔼 c : K, 𝔼 x,
      ∏ ε : Fin 3 → Bool, f (x + (if ε 0 then (a : G) else 0) +
        (if ε 1 then (b : G) else 0) + (if ε 2 then (c : G) else 0)) := by
  let m : ℝ := 𝔼 x, f x
  let A : ℝ := 𝔼 a : K, 𝔼 x, differ f (a : G) x
  let B : ℝ := 𝔼 a : K, 𝔼 b : K, 𝔼 x, differ (differ f (a : G)) (b : G) x
  have hA : m ^ 2 ≤ A := subgroup_square K f
  have hB : A ^ 2 ≤ B := iter_square K (fun a : K => differ f (a : G))
  have hC : B ^ 2 ≤ 𝔼 a : K, 𝔼 b : K, 𝔼 c : K, 𝔼 x,
      differ (differ (differ f (a : G)) (b : G)) (c : G) x :=
    (expect_sq _).trans
      (expect_mono fun a => iter_square K (fun b : K => differ (differ f (a : G)) (b : G)))
  have h4 : m ^ 4 ≤ B := by
    calc
      m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ A ^ 2 := pow_le_pow_left₀ (sq_nonneg m) hA 2
      _ ≤ B := hB
  calc
    (𝔼 x, f x) ^ 8 = (m ^ 4) ^ 2 := by dsimp [m]; ring
    _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ ≤ _ := by simpa only [exp_cube] using hC

theorem subgroupU3 (tu ts : ℕ)
    (K : AddSubgroup ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)))
    (f : ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) → ℝ) :
    letI : Fintype K := Fintype.ofFinite K
    (|∑ x : (Fin tu → ZMod 2) × (Fin ts → ZMod 2), f x| /
      (Fintype.card ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) : ℝ)) ^ 8 ≤
      (1 / ((Fintype.card ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) : ℝ) *
        (Fintype.card K : ℝ) ^ 3)) * ∑ k1 : K, ∑ k2 : K, ∑ k3 : K,
          ∑ x : (Fin tu → ZMod 2) × (Fin ts → ZMod 2), ∏ ε : Fin 3 → Bool,
            f (x + (if ε 0 then k1.1 else 0) + (if ε 1 then k2.1 else 0) +
              (if ε 2 then k3.1 else 0)) := by
  have h := @averaged_u3 _ _ _ K (Fintype.ofFinite K) f
  simp_rw [Fintype.expect_eq_sum_div_card] at h
  rw [div_pow, (show Even (8 : ℕ) by decide).pow_abs, ← div_pow]
  convert h using 1
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  simp only [mul_inv_rev, one_mul]
  ring

end Case2Gowers

namespace GoldbachCase2

private def cubeCoordinates : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun ε := (ε 2, ε 1, ε 0)
  invFun e i := if i = 0 then e.2.2 else if i = 1 then e.2.1 else e.1
  left_inv ε := by
    funext i
    fin_cases i <;> rfl
  right_inv e := by
    rcases e with ⟨a, b, c⟩
    rfl

theorem cubePart (R : Type) [CommRing R] [CharP R 2] (u x1 x2 x3 : R) :
    ∑ ε : Fin 3 → Bool,
      (u + (if ε 0 then x1 else 0) + (if ε 1 then x2 else 0) +
        (if ε 2 then x3 else 0)) ^ 3 = 0 := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have four (v a b : R) :
      (v + a + b) ^ 3 + (v + b) ^ 3 + ((v + a) ^ 3 + v ^ 3) =
        a ^ 2 * b + a * b ^ 2 := by
    apply eq_of_sub_eq_zero
    calc
      _ = (2 : R) * (2 * v ^ 3 + 3 * v ^ 2 * (a + b) +
        3 * v * (a ^ 2 + b ^ 2 + a * b) + a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2) := by
        ring
      _ = 0 := by rw [htwo, zero_mul]
  let term : Bool × Bool × Bool → R := fun e =>
    (u + (if e.2.2 then x1 else 0) + (if e.2.1 then x2 else 0) +
      (if e.1 then x3 else 0)) ^ 3
  calc
    _ = ∑ e, term e := Fintype.sum_equiv cubeCoordinates _ _ (fun _ => rfl)
    _ = ((u + x3 + x1 + x2) ^ 3 + (u + x3 + x2) ^ 3 +
          ((u + x3 + x1) ^ 3 + (u + x3) ^ 3)) +
        ((u + x1 + x2) ^ 3 + (u + x2) ^ 3 + ((u + x1) ^ 3 + u ^ 3)) := by
      simp [Fintype.sum_prod_type, term]
      ring
    _ = 0 := by
      rw [four (u + x3), four u, ← two_mul, htwo, zero_mul]

end GoldbachCase2

theorem Conjectures.Goldbach.F2tCase2MultiU3Elimination : ((∀ (pa pb a b : Polynomial (ZMod 2)) (ts tu : ℕ), IsCoprime pa pb → a.natDegree < ts → b.natDegree < tu → 2 * ts < pa.natDegree + pb.natDegree → 2 * tu + 1 < pa.natDegree + pb.natDegree → pa ∣ (a ^ 2 + Polynomial.X * b ^ 2) → pb ∣ (a ^ 2 + Polynomial.X * b ^ 2) → a = 0 ∧ b = 0) ∧ (∀ (tu ts : ℕ) (K : AddSubgroup ((Fin tu → ZMod 2) × (Fin ts → ZMod 2))) (f : ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) → ℝ), letI : Fintype K := Fintype.ofFinite K; (|∑ x : (Fin tu → ZMod 2) × (Fin ts → ZMod 2), f x| / (Fintype.card ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) : ℝ)) ^ 8 ≤ (1 / ((Fintype.card ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) : ℝ) * (Fintype.card K : ℝ) ^ 3)) * ∑ k1 : K, ∑ k2 : K, ∑ k3 : K, ∑ x : (Fin tu → ZMod 2) × (Fin ts → ZMod 2), ∏ ε : Fin 3 → Bool, f (x + (if ε 0 then k1.1 else 0) + (if ε 1 then k2.1 else 0) + (if ε 2 then k3.1 else 0))) ∧ (∀ (R : Type) [CommRing R] [CharP R 2] (u x1 x2 x3 : R), ∑ ε : Fin 3 → Bool, (u + (if ε 0 then x1 else 0) + (if ε 1 then x2 else 0) + (if ε 2 then x3 else 0)) ^ 3 = 0)) := by
  exact ⟨F2tCase2.polynomial_part, Case2Gowers.subgroupU3, GoldbachCase2.cubePart⟩
