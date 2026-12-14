import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittBasePowers.Jacobian_AugmentedDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

variable {ι : Type}

 



def HasDiscrepancy (p s : ℕ) [Fact p.Prime] [NeZero s]
    (B T H : ℝ) (d : ι) (L : ℕ)
    (z₀ : Option ι → ℤ) (S : Finset (Option ι → ℤ)) : Prop :=
  let h := sizes H z₀
  let smaller := basePower p s (some d)
  let larger := basePower p s none ^ L * smaller
  ∃ (I : Type) (_ : Fintype I) (V W' : WP (Option ι) s (ZMod p))
      (M Y Z : I → WP (Option ι) s (ZMod p)),
    Deg (wt p) (B * lastWeight p s) V ∧
    Deg (wt p) (B * lastWeight p s) W' ∧
    (∀ i, Deg (wt p) (B * lastWeight p s) (M i)) ∧
    (∀ i, Deg (wt p) (B * lastWeight p s) (Y i)) ∧
    (∀ i, Deg (wt p) (B * lastWeight p s) (Z i)) ∧
    Deg (scaledWt p h) ((T - 1 / B) * lastWeight p s) V ∧
    (∀ i, Deg (scaledWt p h) ((h (some d) - 1 / B) * lastWeight p s) (Y i)) ∧
    waeval (center p s z₀) V ≠ 0 ∧
    ∀ z ∈ S,
      Jet (center p s z) ((lastWeight p s : ℝ) / 2) V (larger * W' + ∑ i, M i * Y i) ∧
      ∀ i, Jet (center p s z) ((lastWeight p s : ℝ) / 2) (Y i) (smaller * Z i)

 
structure Scale (B K H : ℝ) : Prop where
  hB : 10 ^ 10 ≤ B
  hK : exp^[20] (B ^ 3) ≤ K
  hH : exp^[30] K ≤ H

 
def liftBound (K H : ℝ) (ℓ : ℕ) : ℝ := log ℓ + H / exp^[30] K

 

structure Augmented (B K H : ℝ) where
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ B
  ι : Type
  [fin : Fintype ι]
  card : Fintype.card ι ≤ B
  label : (Option ι → ℤ) → Prop
  z₀ : Option ι → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ exp (B * H)
  base : (z₀ none : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K))
  d : ι
  L : ℕ
  T : ℝ
  hT : 1 ≤ T
  hT' : T ≤ B
  value : |(↑(z₀ none ^ L * z₀ (some d)) : ℝ)| = exp (T * H)
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (B * H)
  lift : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧ (∀ i, z i ≡ z₀ i [ZMOD (ℓ : ℤ) ^ s]) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (K ^ 2 * liftBound K H ℓ)
  jets : ∀ S : Finset (Option ι → ℤ), (∀ z ∈ S, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, HasDiscrepancy p s B T H d L z₀ S


instance augmentedFintype {B K H : ℝ} (a : Augmented B K H) : Fintype a.ι := a.fin
instance augmentedNeZero {B K H : ℝ} (a : Augmented B K H) : NeZero a.s := a.nz


 

variable {B K H : ℝ}

lemma sizes_nonneg (hH : 0 ≤ H) (z : ι → ℤ) (i : ι) : 0 ≤ sizes H z i :=
  div_nonneg (Real.log_intCast_nonneg _) hH

lemma sizes_le (hH : 0 < H) {z : ι → ℤ} {i : ι} (hB : 0 ≤ B)
    (h : |(z i : ℝ)| ≤ exp (B * H)) : sizes H z i ≤ B := by
  apply (div_le_iff₀ hH).mpr
  by_cases h0 : (z i : ℝ) = 0
  · rw [h0, Real.log_zero]
    exact mul_nonneg hB hH.le
  rwa [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr h0)]

lemma le_exp (x : ℝ) : x ≤ exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

lemma tower {m n : ℕ} (hmn : m ≤ n) (x : ℝ) : exp^[m] x ≤ exp^[n] x :=
  Real.exp_monotone.monotone_iterate_of_le_map (le_exp x) hmn

namespace Scale

variable (s : Scale B K H)
include s

lemma oneB : 1 ≤ B := le_trans (by norm_num) s.hB

lemma cube : B ≤ B ^ 3 := le_self_pow₀ s.oneB (by decide)

lemma expB : exp B ≤ K :=
  (Real.exp_monotone s.cube).trans ((tower (by decide : 1 ≤ 20) _).trans s.hK)

lemma BK : B ≤ K := (le_exp _).trans s.expB
lemma oneK : 1 ≤ K := s.oneB.trans s.BK
lemma Bpos : 0 < B := zero_lt_one.trans_le s.oneB
lemma Kpos : 0 < K := zero_lt_one.trans_le s.oneK
lemma KH : K ≤ H := (tower (Nat.zero_le 30) K).trans s.hH
lemma Hpos : 0 < H := s.Kpos.trans_le s.KH
lemma tower_pos : 0 < exp^[30] K := s.Kpos.trans_le (tower (Nat.zero_le 30) _)

lemma one_le_liftBound (ℓ : ℕ) : 1 ≤ liftBound K H ℓ :=
  (one_le_div s.tower_pos |>.mpr s.hH).trans
    (le_add_of_nonneg_left (Real.log_natCast_nonneg _))

 
lemma abs_residue {ℓ n : ℕ} (hℓ : 0 < ℓ) {A : ℝ} (hn : n ≤ A) (x : ℤ) :
    |(↑(x % ((ℓ : ℤ) ^ n)) : ℝ)| ≤ exp (A * liftBound K H ℓ) := by
  have hp : 0 < (ℓ : ℤ) ^ n := by positivity
  calc
    _ ≤ (ℓ : ℝ) ^ n := by
      norm_cast
      rw [Nat.cast_pow, abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
      exact (Int.emod_lt_of_pos x hp).le
    _ ≤ exp (n * log ℓ) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.le_exp_log _) _
    _ ≤ _ := Real.exp_monotone (mul_le_mul hn
      (le_add_of_nonneg_right (div_nonneg s.Hpos.le s.tower_pos.le))
      (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hn))

end Scale

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
