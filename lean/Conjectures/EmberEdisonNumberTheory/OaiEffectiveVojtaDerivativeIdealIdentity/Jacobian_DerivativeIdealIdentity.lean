import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.Perfect
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaDerivativeIdealIdentity.Jacobian_DerivativeIdealDescent

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (jump rise)
open Real (exp)

 





private theorem exp_lower {x : ℝ} (hx : 10 ≤ x) :
    x + x * (x + 1) ≤ exp x := by
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ = x * (x + 2) := by ring
    _ ≤ x * (x ^ 2 / 6) := by gcongr; nlinarith
    _ = x ^ 3 / Nat.factorial 3 := by norm_num [Nat.factorial]; ring
    _ ≤ exp x := Real.pow_div_factorial_le_exp x hx₀ 3

private theorem exp_step (x : ℝ) :
    exp (exp x) * exp (exp x) ≤ exp (exp (x + 1)) := by
  rw [← Real.exp_add, Real.exp_add x, ← mul_two]
  gcongr
  simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1

private theorem bound_jump {x : ℝ} {n : ℕ} (h : (n : ℝ) + 1 ≤ exp (exp x)) (b : ℕ) :
    (jump^[b] n : ℝ) + 1 ≤ exp (exp (x + b)) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    apply le_trans _ (exp_step _)
    refine le_trans ?_ (mul_le_mul ih ih (by positivity) (by positivity))
    rw [jump, Nat.cast_mul, Nat.cast_add_one]
    rw [mul_add, mul_one]
    gcongr
    simp

private theorem bound_rise {a : ℝ} {b k : ℕ} (ha : 10 ≤ a) (hb : b ≤ a) (hk : k ≤ a) :
    ((rise b)^[k] ⌈4 * a⌉₊ : ℝ) ≤ exp^[3] a := by
  have ha₀ : 0 ≤ a := by linarith
  have base : 4 * a + 2 ≤ exp (exp a) := by
    have h : 4 * a + 2 ≤ a + a * (a + 1) := by nlinarith only [ha]
    linarith only [h, exp_lower ha, Real.add_one_le_exp (exp a)]
  have aux (i : ℕ) :
      ((rise b)^[i] ⌈4 * a⌉₊ : ℝ) + 1 ≤ exp (exp (a + i * (b + 1 : ℝ))) := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
      linarith only [base, Nat.ceil_lt_add_one (show 0 ≤ 4 * a by positivity)]
    | succ i ih =>
      have hf : 2 * (b + 1 : ℝ) ≤ exp (exp (a + i * (b + 1 : ℝ) + b)) := by
        apply le_trans (le_trans (by linarith only [ha, hb]) base)
        gcongr
        rw [add_assoc]
        exact le_add_of_nonneg_right (by positivity)
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul,
        ← add_assoc, ← add_assoc]
      apply le_trans _ (exp_step _)
      refine le_trans ?_ (mul_le_mul hf (bound_jump ih b) (by positivity) (by positivity))
      rw [rise, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one]
      rw [mul_add (2 * _), mul_one]
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) b]
  refine (le_add_of_nonneg_right zero_le_one).trans ((aux k).trans ?_)
  change _ ≤ exp (exp (exp a))
  gcongr
  apply le_trans _ (exp_lower ha)
  gcongr

 

 










theorem identity (a : ℝ) (ha : 10 ≤ a)
    (σ : Type*) [Fintype σ] (hσ : Fintype.card σ ≤ a)
    (s : ℕ) [NeZero s] (hs : s ≤ a)
    (p : ℕ) [Fact p.Prime] (hp : exp^[3] a < p)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (hf : f ≠ 0) (hd : Deg (wt p) (a * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ exp^[3] a ∧
      ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → WP σ s K),
        (∀ i ∈ I, Finsupp.weight (wt p) i ≤ (p : ℝ) ^ (s - 1) / 4 ∧
          Deg (wt p) (exp^[3] a * (p : ℝ) ^ (s - 1)) (R i)) ∧
        aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g = ∑ i ∈ I, R i * invDeriv p i f := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  let k := s - 1
  let A := ⌈4 * a⌉₊
  have hk : k < s := Nat.sub_lt (NeZero.pos s) (by decide)
  have hr := bound_rise ha hσ ((Nat.cast_le (α := ℝ)).mpr hk.le |>.trans hs)
  have hrp := (Nat.cast_lt (α := ℝ)).mp (hr.trans_lt hp)
  
  have hstart : DerivativeCertificate p f 0 (A * (p : ℝ) ^ k) ((p : ℝ) ^ k) (f ^ 4) := by
    refine ((DerivativeCertificate.initial (by positivity) hd).pow 4).mono ?_ ?_
    · rw [← mul_assoc, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _
    · rw [Nat.cast_ofNat]
      exact le_of_eq (by dsimp only [k]; ring)
  obtain ⟨g, hg, hdeg, R, hR, heq⟩ :=
    project k A hk (Nat.zero_add _) hrp (pow_ne_zero _ hf) hstart
  refine ⟨g, hg, le_trans (by exact_mod_cast hdeg) hr, derivativeIndices p f, R, ?_, heq⟩
  intro i hi
  refine ⟨(Finset.mem_filter.mp hi).2, (hR i).mono ?_⟩
  rw [mul_comm]
  gcongr

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
