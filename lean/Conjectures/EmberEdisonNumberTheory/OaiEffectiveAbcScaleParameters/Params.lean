import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Params.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective

open Real

 
structure Params where
   
  s : ℕ
   
  k : ℕ
   
  H : ℝ
   
  X : ℝ
   
  q : ℕ
   
  T : ℕ
  s_lo : 10 ^ 10 ≤ (s : ℝ)
  k_pow : ∃ l : ℕ, k = 2 ^ l
  k_lo : exp ((s : ℝ) ^ 300) ≤ k
  X_lo : exp ((k : ℝ) ^ 10000) ≤ X
  H_eq : H = X ^ 1000
  q_lo : H ^ 3 ≤ q
  q_hi : (q : ℝ) ≤ H ^ 4
  T_eq : (T : ℝ) = (1 / (s : ℝ)^3) * (k : ℝ)^6 * (q : ℝ)

namespace Params

variable (P : Params)

 

lemma s_pos : 0 < (P.s : ℝ) := lt_of_lt_of_le (by norm_num) P.s_lo
lemma k_pos : 0 < (P.k : ℝ) := (exp_pos _).trans_le P.k_lo
lemma X_pos : 0 < P.X := (exp_pos _).trans_le P.X_lo
set_option maxRecDepth 8192 in
lemma H_pos : 0 < P.H := by
  rw [P.H_eq]
  exact pow_pos P.X_pos 1000
lemma q_pos : 0 < (P.q : ℝ) := (pow_pos P.H_pos _).trans_le P.q_lo

lemma T_pos : 0 < (P.T : ℝ) := by
  rw [P.T_eq]
  exact mul_pos (mul_pos (one_div_pos.mpr (pow_pos P.s_pos _)) (pow_pos P.k_pos _)) P.q_pos

instance : NeZero P.s := ⟨(Nat.cast_pos.mp P.s_pos).ne'⟩
instance : NeZero P.k := ⟨(Nat.cast_pos.mp P.k_pos).ne'⟩
instance : NeZero P.q := ⟨(Nat.cast_pos.mp P.q_pos).ne'⟩
instance : NeZero P.T := ⟨(Nat.cast_pos.mp P.T_pos).ne'⟩

 

 
def Q : ℕ := P.k ^ 3

 
def σ : ABC.Scale :=
  ⟨P.s, P.s_lo, P.k ^ 6, pow_pos (NeZero.pos P.k) 6⟩

 

 
def primes : Finset ℕ :=
  (Finset.Icc ⌈P.H ^ 50⌉₊ ⌊P.H ^ 100⌋₊).filter Nat.Prime

lemma primes_def : P.primes =
    (Finset.Icc ⌈P.H ^ 50⌉₊ ⌊P.H ^ 100⌋₊).filter Nat.Prime := rfl

lemma mem_primes {p : ℕ} :
    p ∈ P.primes ↔ (P.H ^ 50 ≤ p ∧ (p : ℝ) ≤ P.H ^ 100) ∧ p.Prime := by
  rw [primes_def, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (pow_nonneg P.H_pos.le _)]

lemma prime_lo (ℓ : P.primes) : P.H ^ 50 ≤ (ℓ.val : ℝ) :=
  (P.mem_primes.mp ℓ.property).1.1

lemma prime_hi (ℓ : P.primes) : (ℓ.val : ℝ) ≤ P.H ^ 100 :=
  (P.mem_primes.mp ℓ.property).1.2

lemma prime (ℓ : P.primes) : ℓ.val.Prime :=
  (P.mem_primes.mp ℓ.property).2

 

 
abbrev Label := Option ↥P.primes

 
def height : P.Label → ℝ
  | none => P.T * P.H
  | some _ => P.T * P.X ^ 995

set_option maxRecDepth 8192 in
lemma height_pos : ∀ i, 0 < P.height i
  | none => mul_pos P.T_pos P.H_pos
  | some _ => mul_pos P.T_pos (pow_pos P.X_pos 995)

end Params
end OAI.NumberTheory.ABC.Effective
