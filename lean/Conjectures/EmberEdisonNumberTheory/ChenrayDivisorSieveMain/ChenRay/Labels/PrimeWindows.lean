import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Labels.Endpoints
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.Cells
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.ExpChk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Labels.PrimeWindows (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Labels

open ChenRay.Rosser ChenRay.Support Real Finset

noncomputable def primesDesc (z : ℝ) : List ℕ :=
  ((List.range ⌈z⌉₊).filter fun p => decide (3001 ≤ p) && decide p.Prime).reverse

noncomputable def gOf (ps : List ℕ) (i : ℕ) : ℝ :=
  if h : i < ps.length then 1 / ((ps[i] : ℝ) - 1) else 1 / 2

def T0Premise : Prop :=
  ∀ z : ℝ, exp 20 ≤ z →
    ((primesDesc z).map fun p : ℕ => -Real.log (1 - 1 / ((p : ℝ) - 1))).sum ≤
      Real.log (Real.log z / Real.log 3000) - 1 / 500

lemma primesDesc_ge (z : ℝ) : ∀ p ∈ primesDesc z, 3001 ≤ p := by
  intro p hp
  simp only [primesDesc, List.mem_reverse, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at hp
  exact hp.2.1

lemma gOf_bounds (ps : List ℕ) (h : ∀ p ∈ ps, 3 ≤ p) (i : ℕ) : 0 < gOf ps i ∧ gOf ps i < 1 := by
  unfold gOf
  split_ifs with hi
  · have h3 : (3 : ℝ) ≤ (ps[i] : ℝ) := by exact_mod_cast h _ (List.getElem_mem hi)
    have hp : (0 : ℝ) < (ps[i] : ℝ) - 1 := by linarith
    exact ⟨by positivity, by rw [div_lt_one hp]; linarith⟩
  · norm_num

lemma gOf_le (ps : List ℕ) {Z : ℕ} (h : ∀ p ∈ ps, Z + 2 ≤ p) {i : ℕ} (hi : i < ps.length) :
    gOf ps i ≤ 1 / ((Z : ℝ) + 1) := by
  unfold gOf
  rw [dif_pos hi]
  have h2 : (Z : ℝ) + 2 ≤ (ps[i] : ℝ) := by exact_mod_cast h _ (List.getElem_mem hi)
  apply one_div_le_one_div_of_le (by positivity); linarith

theorem winHyp_primes (ps : List ℕ) {Z : ℕ} (hZ : 0 < Z) (h : ∀ p ∈ ps, Z + 2 ≤ p) :
    WinHyp (endpoint (gOf ps)) Z ps.length := by
  have h3 : ∀ p ∈ ps, 3 ≤ p := fun p hp => by have := h p hp; omega
  have hA : Admissible (gOf ps) := ⟨fun i => (gOf_bounds ps h3 i).1, fun i => (gOf_bounds ps h3 i).2⟩
  refine ⟨hZ, fun i _ => endpoint_pos hA i, fun i _ => endpoint_succ_lt hA i,
    by simp, fun i hi => ?_⟩
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  set a := endpoint (gOf ps) i
  set b := endpoint (gOf ps) (i + 1)
  have ha1 : a ≤ 1 := endpoint_le_one hA i
  have hb0 : 0 ≤ b := (endpoint_pos hA (i + 1)).le
  have hab : a - b = a * gOf ps i := by simp only [a, b, endpoint_succ]; ring
  have hg := gOf_le ps h hi
  have hg0 := (gOf_bounds ps h3 i).1
  have hdiff : (a - b) * Z < 1 := by
    rw [hab]
    have : a * gOf ps i ≤ 1 / ((Z : ℝ) + 1) :=
      (mul_le_of_le_one_left hg0.le ha1).trans hg
    calc a * gOf ps i * Z ≤ 1 / ((Z : ℝ) + 1) * Z := mul_le_mul_of_nonneg_right this hZR.le
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith

  unfold ct cl
  rw [Nat.ceil_le]
  have hfl := Nat.lt_floor_add_one (b * Z)
  push_cast
  nlinarith

lemma endpoint_prod (g : ℕ → ℝ) : ∀ n, endpoint g n = ∏ i ∈ range n, (1 - g i)
  | 0 => by simp
  | n + 1 => by rw [endpoint_succ, endpoint_prod g n, prod_range_succ]

lemma gOf_cons (a : ℕ) (ps : List ℕ) (i : ℕ) : gOf (a :: ps) (i + 1) = gOf ps i := by
  unfold gOf
  by_cases hi : i < ps.length
  · rw [dif_pos (by simpa using hi), dif_pos hi]; rfl
  · rw [dif_neg (by simpa using hi), dif_neg hi]

lemma prod_gOf : ∀ ps : List ℕ, ∏ i ∈ range ps.length, (1 - gOf ps i) =
    (ps.map fun p : ℕ => 1 - 1 / ((p : ℝ) - 1)).prod
  | [] => by simp
  | a :: ps => by
    rw [List.length_cons, prod_range_succ']
    simp only [gOf_cons, prod_gOf ps, List.map_cons, List.prod_cons]
    have : gOf (a :: ps) 0 = 1 / ((a : ℝ) - 1) := by simp [gOf]
    rw [this, mul_comm]

lemma prod_ge_exp : ∀ ps : List ℕ, (∀ p ∈ ps, 3 ≤ p) →
    (ps.map fun p : ℕ => 1 - 1 / ((p : ℝ) - 1)).prod =
      exp (-(ps.map fun p : ℕ => -Real.log (1 - 1 / ((p : ℝ) - 1))).sum)
  | [], _ => by simp
  | a :: ps, h => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [prod_ge_exp ps fun p hp => h p (by simp [hp])]
    have h3 : (3 : ℝ) ≤ a := by exact_mod_cast h a (by simp)
    have hpos : 0 < 1 - 1 / ((a : ℝ) - 1) := by
      have hp : (0 : ℝ) < (a : ℝ) - 1 := by linarith
      rw [sub_pos, div_lt_one hp]; linarith
    rw [neg_add, neg_neg, exp_add, exp_log hpos]

theorem t0_ge (hP : T0Premise) {z : ℝ} (hz1 : exp 20 ≤ z) :
    Real.log 3000 * exp (1 / 500) / Real.log z ≤
      endpoint (gOf (primesDesc z)) (primesDesc z).length := by
  have h3 : ∀ p ∈ primesDesc z, 3 ≤ p := fun p hp => by have := primesDesc_ge z p hp; omega
  rw [endpoint_prod, prod_gOf, prod_ge_exp _ h3]
  have hz0 : 0 < z := (exp_pos 20).trans_le hz1
  have hlz : 20 ≤ Real.log z := by rw [← log_exp 20]; exact log_le_log (exp_pos _) hz1
  have hl3 : 0 < Real.log 3000 := log_pos (by norm_num)
  have hlz0 : 0 < Real.log z := by linarith
  have hS := hP z hz1
  calc Real.log 3000 * exp (1 / 500) / Real.log z
      = exp (-(Real.log (Real.log z / Real.log 3000) - 1 / 500)) := by
        rw [neg_sub, exp_sub, exp_log (div_pos hlz0 hl3)]
        field_simp
    _ ≤ _ := exp_le_exp.2 (by linarith)

def t0Chk (r t zl : ℚ) : Bool :=
  decide (0 ≤ r) && decide (r < 1) && decide ((27182818286 / 10000000000 : ℚ) ^ 8 ≤ 3000 * (1 - r)) &&
  decide (0 < zl) && decide (t * zl ≤ (8 + r) * (1 + 1 / 500))

lemma log3000_ge {r : ℚ} (h0 : 0 ≤ r) (h1 : r < 1)
    (h : (27182818286 / 10000000000 : ℚ) ^ 8 ≤ 3000 * (1 - r)) : (8 : ℝ) + r ≤ Real.log 3000 := by
  have hr1 : (0 : ℝ) < 1 - r := by
    have : (r : ℝ) < 1 := by exact_mod_cast h1
    linarith
  rw [le_log_iff_exp_le (by norm_num), exp_add]
  have he8 : exp (8 : ℝ) ≤ (27182818286 / 10000000000 : ℝ) ^ 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, exp_nat_mul]
    have := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 8
    norm_num at this ⊢; exact this
  have her : exp (r : ℝ) ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hr1]
    have := one_sub_le_exp_neg (r : ℝ)
    calc exp (r : ℝ) * (1 - r) ≤ exp (r : ℝ) * exp (-(r : ℝ)) :=
          mul_le_mul_of_nonneg_left this (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have hR : ((27182818286 / 10000000000 : ℚ) ^ 8 : ℝ) ≤ 3000 * (1 - r) := by exact_mod_cast h
  push_cast at hR
  calc exp (8 : ℝ) * exp (r : ℝ) ≤ (27182818286 / 10000000000 : ℝ) ^ 8 * (1 / (1 - r)) :=
        mul_le_mul he8 her (exp_pos _).le (by positivity)
    _ ≤ 3000 * (1 - r) * (1 / (1 - r)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = 3000 := by field_simp

theorem t0_ge_chk (hP : T0Premise) {r t zl : ℚ} (hc : t0Chk r t zl = true) {z : ℝ}
    (hz1 : exp 20 ≤ z) (hz2 : Real.log z ≤ zl) :
    (t : ℝ) ≤ endpoint (gOf (primesDesc z)) (primesDesc z).length := by
  unfold t0Chk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h0, h1⟩, he⟩, hzl0⟩, ht⟩ := hc
  have hlz : 20 ≤ Real.log z := by rw [← log_exp 20]; exact log_le_log (exp_pos _) hz1
  refine le_trans ?_ (t0_ge hP hz1)
  have hl := log3000_ge h0 h1 he
  have htR : (t : ℝ) * zl ≤ (8 + r) * (1 + 1 / 500) := by
    have := (Rat.cast_le (K := ℝ)).2 ht; push_cast at this; exact this
  have hexp : (1 : ℝ) + 1 / 500 ≤ exp (1 / 500) := by
    have := add_one_le_exp (1 / 500 : ℝ); linarith
  have hlz0 : 0 < Real.log z := by linarith
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
  rw [le_div_iff₀ hlz0]
  by_cases ht0 : (t : ℝ) ≤ 0
  · have : 0 ≤ Real.log 3000 * exp (1 / 500) := by positivity
    nlinarith
  push Not at ht0
  calc (t : ℝ) * Real.log z ≤ t * zl := mul_le_mul_of_nonneg_left hz2 ht0.le
    _ ≤ (8 + r) * (1 + 1 / 500) := htR
    _ ≤ Real.log 3000 * exp (1 / 500) :=
        mul_le_mul hl hexp (by norm_num) (by positivity)

end ChenRay.Labels
