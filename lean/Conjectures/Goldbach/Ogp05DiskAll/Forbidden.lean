import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Encode
import Conjectures.Goldbach.Ogp00ElliottAll.Trace21

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksProhibitedCircuit

open Finset
open scoped Classical

abbrev StepAlphabet (pairs : Finset (G × G)) := Bool × pairs

def decodeStep {pairs : Finset (G × G)} (a : StepAlphabet pairs) : SignedStep :=
  ⟨a.1, a.2.val.1, a.2.val.2⟩

abbrev BoundedStepWords (pairs : Finset (G × G)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)

def decodeStepWord {pairs : Finset (G × G)} {s : ℕ} (c : BoundedStepWords pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))

lemma decodeStepWord_length {pairs : Finset (G × G)} {s : ℕ}
    (c : BoundedStepWords pairs s) : (decodeStepWord c).length = c.1.val := by
  simp [decodeStepWord]

lemma stepWord_covered (pairs : Finset (G × G)) (s : ℕ) (w : List SignedStep)
    (hlen : w.length ≤ s) (hpairs : ∀ a ∈ w, (a.tuple, a.padding) ∈ pairs) :
    ∃ c : BoundedStepWords pairs s, decodeStepWord c = w := by
  let f : Fin w.length → StepAlphabet pairs := fun i =>
    ⟨(w.get i).forward, ⟨((w.get i).tuple, (w.get i).padding), hpairs _ (List.get_mem _ _)⟩⟩
  refine ⟨⟨⟨w.length, by omega⟩, f⟩, ?_⟩
  change List.ofFn (fun i : Fin w.length => decodeStep (f i)) = w
  have he : (fun i : Fin w.length => decodeStep (f i)) = w.get := by
    funext i
    cases hw : w.get i
    simp only [f, decodeStep, hw]
  rw [he, List.ofFn_get]

abbrev ProhibitedCatalog (pairs : Finset (G × G)) (h : G) (s : ℕ) :=
  {c : BoundedStepWords pairs s //
    MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}

abbrev ProhibitedWordTests {pairs : Finset (G × G)} {h : G} {s : ℕ}
    (c : ProhibitedCatalog pairs h s) :=
  (i : Fin (decodeStepWord c.val).length) ×
    {p : G // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}

abbrev ProhibitedInputs (pairs : Finset (G × G)) (h : G) (s : ℕ) :=
  (c : ProhibitedCatalog pairs h s) × ProhibitedWordTests c

noncomputable def prohibitedInputIndex (pairs : Finset (G × G)) (h : G) (s : ℕ) :
    ProhibitedInputs pairs h s ≃ Fin (Fintype.card (ProhibitedInputs pairs h s)) :=
  Fintype.equivFin _

noncomputable def prohibitedCircuit (pairs : Finset (G × G)) (h : G) (s : ℕ) :
    AC0Circuit (Fintype.card (ProhibitedInputs pairs h s)) :=
  AC0Circuit.finiteDNF ProhibitedWordTests (fun c t => prohibitedInputIndex pairs h s ⟨c, t⟩)

noncomputable def prohibitedInputAt (pairs : Finset (G × G)) (h : G) (s : ℕ) (n : G) :
    BooleanCube (Fintype.card (ProhibitedInputs pairs h s)) := fun j =>
  let t := (prohibitedInputIndex pairs h s).symm j
  decide ((t.2.2.val : G) ∣ n + wordDisplacement h ((decodeStepWord t.1.val).take t.2.1.val))

lemma prohibitedInputAt_index (pairs : Finset (G × G)) (h : G) (s : ℕ) (n : G)
    (c : ProhibitedCatalog pairs h s) (t : ProhibitedWordTests c) :
    prohibitedInputAt pairs h s n (prohibitedInputIndex pairs h s ⟨c, t⟩) =
      decide ((t.2.val : G) ∣ n + wordDisplacement h ((decodeStepWord c.val).take t.1.val)) := by
  exact congrArg (fun u : ProhibitedInputs pairs h s =>
    decide ((u.2.2.val : G) ∣ n + wordDisplacement h ((decodeStepWord u.1.val).take u.2.1.val)))
      ((prohibitedInputIndex pairs h s).symm_apply_apply ⟨c, t⟩)

lemma squarefree_divisor_iff (d : G) (hd : Canonical d) (n : G) :
    (d : G) ∣ n ↔ ∀ p ∈ d.primeFactors, (p : G) ∣ n := by
  constructor
  · intro hn p hp
    have hp' : (p : G) ∣ (d : G) := by exact_mod_cast dvd_of_mem_primeFactors hp
    exact hp'.trans hn
  · intro hn
    rw [← prod_primeFactors_of_squarefree hd]
    apply prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((coprime_primes (mem_primeFactors.mp hp).1
        (mem_primeFactors.mp hq).1).mpr hpq)
    · exact hn

lemma positiveWord_iff_prime_tests (h : G) (n : G) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Canonical (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : G) ∣ n + wordDisplacement h (w.take i.val) := by
  rw [positiveWord_iff_departures]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor] using
    squarefree_divisor_iff _ (hsq _ (List.get_mem _ _)) (n + wordDisplacement h (w.take i.val))

theorem prohibitedCircuit_correct (pairs : Finset (G × G)) (h : G) (s : ℕ) (n : G)
    (hsq : ∀ dq ∈ pairs, Canonical (dq.2 * dq.1)) :
    (prohibitedCircuit pairs h s).eval (prohibitedInputAt pairs h s n) = true ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  rw [prohibitedCircuit, AC0Circuit.finiteDNF_eval]
  have hprime (c : ProhibitedCatalog pairs h s) :
      (∀ t : ProhibitedWordTests c,
        prohibitedInputAt pairs h s n (prohibitedInputIndex pairs h s ⟨c, t⟩) = true) ↔
        PositiveWord h n (decodeStepWord c.val) := by
    have hc : ∀ a ∈ decodeStepWord c.val, Canonical (a.padding * a.tuple) := by
      intro a ha
      exact hsq _ (c.property.1.2.2.1 a ha)
    rw [positiveWord_iff_prime_tests h n _ hc]
    simp only [prohibitedInputAt_index, decide_eq_true_eq]
    constructor
    · intro ht i p hp
      exact ht ⟨i, ⟨p, hp⟩⟩
    · intro ht t
      exact ht t.1 t.2.val t.2.property
  simp_rw [hprime]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨decodeStepWord c.val, hc, c.property⟩
  · rintro ⟨w, hw, hmin⟩
    obtain ⟨c, hc⟩ := stepWord_covered pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw

theorem prohibitedCircuit_depth (pairs : Finset (G × G)) (h : G) (s : ℕ) :
    (prohibitedCircuit pairs h s).depth ≤ 2 := AC0Circuit.finiteDNF_depth _ _

theorem prohibitedCircuit_size (pairs : Finset (G × G)) (h : G) (s : ℕ) :
    (prohibitedCircuit pairs h s).size =
      1 + ∑ c : ProhibitedCatalog pairs h s, (1 + Fintype.card (ProhibitedWordTests c)) :=
  AC0Circuit.finiteDNF_size _ _

theorem card_boundedStepWords_le (pairs : Finset (G × G)) (s : ℕ) :
    Fintype.card (BoundedStepWords pairs s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s := by
  rw [show Fintype.card (BoundedStepWords pairs s) =
    ∑ m : Fin (s + 1), (2 * pairs.card) ^ m.val by
      simp only [BoundedStepWords, Fintype.card_sigma, Fintype.card_fun,
        StepAlphabet, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]]
  calc
    _ ≤ ∑ _m : Fin (s + 1), (max 1 (2 * pairs.card)) ^ s := by
      apply sum_le_sum
      intro m _
      exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (by omega))
    _ = _ := by simp [Nat.mul_comm]

theorem card_prohibitedWordTests_le {pairs : Finset (G × G)} {h : G} {s M : ℕ}
    (c : ProhibitedCatalog pairs h s)
    (hM : ∀ a ∈ decodeStepWord c.val, (a.padding * a.tuple).primeFactors.card ≤ M) :
    Fintype.card (ProhibitedWordTests c) ≤ s * M := by
  change Fintype.card ((i : Fin (decodeStepWord c.val).length) ×
    {p : G // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (decodeStepWord c.val).length, M := by
      apply sum_le_sum
      intro i _
      simpa only [Fintype.card_coe] using hM _ (List.get_mem _ _)
    _ = (decodeStepWord c.val).length * M := by simp
    _ ≤ s * M := Nat.mul_le_mul_right M (by
      rw [decodeStepWord_length]
      exact Nat.le_of_lt_succ c.val.1.isLt)

theorem prohibitedCircuit_size_le (pairs : Finset (G × G)) (h : G) (s M : ℕ)
    (hM : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    (prohibitedCircuit pairs h s).size ≤
      1 + ((s + 1) * (max 1 (2 * pairs.card)) ^ s) * (1 + s * M) := by
  have htests (c : ProhibitedCatalog pairs h s) : Fintype.card (ProhibitedWordTests c) ≤ s * M :=
    card_prohibitedWordTests_le c (fun a ha => hM _ (c.property.1.2.2.1 a ha))
  have hcatalog : Fintype.card (ProhibitedCatalog pairs h s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      (card_boundedStepWords_le pairs s)
  rw [prohibitedCircuit_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _c : ProhibitedCatalog pairs h s, (1 + s * M) :=
      sum_le_sum (fun c _ => Nat.add_le_add_left (htests c) 1)
    _ = Fintype.card (ProhibitedCatalog pairs h s) * (1 + s * M) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcatalog

end MWalksProhibitedCircuit
section MWalksProhibitedCircuitBounds

theorem prohibitedCircuit_size_quadratic (pairs : Finset (G × G)) (h : G) (s M : ℕ) (L : ℝ)
    (hL : 110 ≤ L) (hs : (s : ℝ) ≤ L) (hM : (M : ℝ) ≤ L ^ (2 : ℕ))
    (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((prohibitedCircuit pairs h s).size : ℝ) ≤ Real.exp (104 * L ^ (2 : ℕ)) := by
  have hL0 : 0 ≤ L := by linarith
  have hEL : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hmax : ((max 1 (2 * pairs.card) : ℕ) : ℝ) ≤ Real.exp (102 * L) := by
    push_cast
    apply max_le
    · have he : 1 ≤ Real.exp (102 * L) := by linarith [Real.add_one_le_exp (102 * L)]
      exact he
    · calc
        2 * (pairs.card : ℝ) ≤ Real.exp L * Real.exp (101 * L) :=
          mul_le_mul hEL hpairs (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmain : ((max 1 (2 * pairs.card) : ℕ) : ℝ) ^ s ≤ Real.exp (102 * L ^ (2 : ℕ)) := by
    calc
      _ ≤ (Real.exp (102 * L)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax _
      _ = Real.exp (102 * L * s) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 102 * L by positivity)]
  have hfirst : (s : ℝ) + 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hlast : 1 + (s : ℝ) * M ≤ Real.exp (4 * L) := by
    have hcube : L ^ (3 : ℕ) ≤ Real.exp (3 * L) := by
      have hp := pow_le_pow_left₀ hL0 hLexp 3
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hp
    have hEL3 : 1 ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
    calc
      _ ≤ 1 + L ^ (3 : ℕ) := by
        have hm := mul_le_mul hs hM (Nat.cast_nonneg _) hL0
        nlinarith
      _ ≤ 1 + Real.exp (3 * L) := by linarith
      _ ≤ Real.exp L * Real.exp (3 * L) := by nlinarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hraw := prohibitedCircuit_size_le pairs h s M hcap
  have hraw' : ((prohibitedCircuit pairs h s).size : ℝ) ≤
      1 + ((s : ℝ) + 1) * ((max 1 (2 * pairs.card) : ℕ) : ℝ) ^ s * (1 + (s : ℝ) * M) := by
    exact_mod_cast hraw
  have h103 : 102 * L ^ (2 : ℕ) + 5 * L ≤ 103 * L ^ (2 : ℕ) := by nlinarith
  have hEL2 : 2 ≤ Real.exp (L ^ (2 : ℕ)) := by
    linarith [Real.add_one_le_exp (L ^ (2 : ℕ)), sq_nonneg (L - 1)]
  have hE103 : 1 ≤ Real.exp (103 * L ^ (2 : ℕ)) := by
    linarith [Real.add_one_le_exp (103 * L ^ (2 : ℕ)), sq_nonneg L]
  calc
    _ ≤ 1 + Real.exp L * Real.exp (102 * L ^ (2 : ℕ)) * Real.exp (4 * L) := by
      apply hraw'.trans
      gcongr
    _ = 1 + Real.exp (102 * L ^ (2 : ℕ) + 5 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 + Real.exp (103 * L ^ (2 : ℕ)) := add_le_add_right (Real.exp_le_exp.mpr h103) 1
    _ ≤ Real.exp (L ^ (2 : ℕ)) * Real.exp (103 * L ^ (2 : ℕ)) := by nlinarith
    _ = Real.exp (104 * L ^ (2 : ℕ)) := by rw [← Real.exp_add]; congr 1; ring

end MWalksProhibitedCircuitBounds
