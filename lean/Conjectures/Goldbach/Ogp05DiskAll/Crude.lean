import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.WordPrint
import Conjectures.Goldbach.Ogp00ElliottAll.Trace22
import Conjectures.Goldbach.Ogp05DiskAll.Weight
import Conjectures.Goldbach.Ogp05DiskAll.DepartureWeight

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

section MBoundsCrudeNumericalWordSum

open Finset
open scoped Classical

lemma split_assignment_reciprocal_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (P Q : Finset G) :
    (∑ a : S → P, ∑ b : {i // i ∉ S} → Q,
      ∏ i, (gnorm (joinCoordinates S (fun z => (a z).val) (fun z => (b z).val) i) : ℝ)⁻¹) =
      primeHarmonicMass P ^ Fintype.card S *
        primeHarmonicMass Q ^ Fintype.card {i // i ∉ S} := by
  simp only [GaussTrace.reciprocal_product_join]
  calc
    _ = (∑ a : S → P, ∏ i, (gnorm (a i).val : ℝ)⁻¹) *
        (∑ b : {i // i ∉ S} → Q, ∏ i, (gnorm (b i).val : ℝ)⁻¹) := by
      exact (sum_mul_sum _ _ _ _).symm
    _ = _ := by rw [GaussTrace.sum_reciprocal_assignments, GaussTrace.sum_reciprocal_assignments]

lemma primeWordEncoding_weight_sum (R T : ℕ) (P Q : Finset G) :
    (∑ e : PrimeWordEncoding R T P Q, e.weight) =
      ∑ n : Fin (T + 1), ∑ c : CrudeWordCode R n.val R,
        primeHarmonicMass P ^ Fintype.card c.tupleClasses *
          primeHarmonicMass Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro n _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  change (∑ a : c.tupleClasses → P, ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
    ∏ z : c.usedClasses,
      (gnorm (joinCoordinates c.tupleClasses (fun z => (a z).val) (fun z => (b z).val) z) : ℝ)⁻¹) = _
  exact split_assignment_reciprocal_sum c.tupleClasses P Q

theorem primeWordEncoding_weight_le (R T : ℕ) (P Q : Finset G) (U : ℝ)
    (hU : 1 ≤ U) (hP : primeHarmonicMass P ≤ U) (hQ : primeHarmonicMass Q ≤ U) :
    (∑ e : PrimeWordEncoding R T P Q, e.weight) ≤
      (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  rw [primeWordEncoding_weight_sum, sum_mul]
  apply sum_le_sum
  intro n _
  calc
    _ ≤ ∑ _c : CrudeWordCode R n.val R, U ^ T := by
      apply sum_le_sum
      intro c _
      exact (c.class_mass_le (by unfold primeHarmonicMass; positivity)
        (by unfold primeHarmonicMass; positivity) hP hQ hU).trans
        (pow_le_pow_right₀ hU (by omega))
    _ = _ := by simp

theorem numerical_word_reciprocal_sum_le (R T : ℕ) (P Q : Finset G)
    (F : Finset (Fin R → SignedStep)) (weight : List SignedStep → ℝ) (W U : ℝ)
    (hW : 0 ≤ W) (hU : 1 ≤ U)
    (hP : primeHarmonicMass P ≤ U) (hQ : primeHarmonicMass Q ≤ U)
    (hweight : ∀ w ∈ F, weight (List.ofFn w) ≤ W)
    (hT : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Canonical (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Canonical (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (∑ w ∈ F, weight (List.ofFn w) *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹) ≤
      W * (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  let mass (w : List SignedStep) := ∏ p ∈ wordDivisorPrimeSupport w, (gnorm p : ℝ)⁻¹
  have hcover : ∀ w ∈ F.image List.ofFn, ∃ e : PrimeWordEncoding R T P Q,
      e.decode = w ∧ weight w * mass w ≤ W * e.weight := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨e, he, _, _, _, hmass⟩ := PrimeWordEncoding.covers w (hT w hw)
      (ht w hw) (hq w hw) (htP w hw) (hqQ w hw) (hd w hw)
    refine ⟨e, he, ?_⟩
    rw [hmass]
    exact mul_le_mul_of_nonneg_right (hweight w hw) (by dsimp [mass]; positivity)
  calc
    _ = ∑ w ∈ F.image List.ofFn, weight w * mass w := by
      rw [sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
    _ ≤ ∑ e : PrimeWordEncoding R T P Q, W * e.weight :=
      finite_decoding_weight_bound (F.image List.ofFn) PrimeWordEncoding.decode
        (fun w => weight w * mass w) (fun e => W * e.weight)
        (fun e => mul_nonneg hW e.weight_nonneg) hcover
    _ = W * ∑ e : PrimeWordEncoding R T P Q, e.weight := (mul_sum _ _ _).symm
    _ ≤ W * ((∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T) :=
      mul_le_mul_of_nonneg_left (primeWordEncoding_weight_le R T P Q U hU hP hQ) hW
    _ = _ := by ring

theorem crude_numerical_cost_exp_bound (R T b : ℕ)
    (L C U : ℝ) (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ b) :
    (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T ≤
      Real.exp ((3 + 5 * C + b * C) * R * (Real.log L) ^ 2) := by
  have hcode (n : Fin (T + 1)) :
      (Fintype.card (CrudeWordCode R n.val R) : ℝ) ≤
        Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
    have hn : n.val ≤ T := by omega
    have hnr : (n.val : ℝ) ≤ T := by exact_mod_cast hn
    exact short_crudeWordCode_bound R n.val R L C hlog le_rfl
      (hnr.trans hslots) (by linarith) hRpoly
  have hcount : (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) ≤
      Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ ((T : ℝ) + 1) * Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          (sum_le_sum (s := (univ : Finset (Fin (T + 1)))) (fun n _ => hcode n))
      _ ≤ Real.exp (2 * R * (Real.log L) ^ 2) *
          Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact hT.trans (by
          simpa using short_polynomial_exp_bound R 2 L hR hL hlog)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmass : U ^ T ≤ Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ b) ^ T := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp ((T : ℝ) * b * Real.log L) := by
        rw [← pow_mul, ← Real.exp_log hL, ← Real.exp_nat_mul, Real.log_exp]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have ht := mul_le_mul_of_nonneg_right hslots
          (show 0 ≤ (b : ℝ) * Real.log L by positivity)
        nlinarith
  calc
    _ ≤ Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) *
        Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) :=
      mul_le_mul hcount hmass (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end MBoundsCrudeNumericalWordSum

section MBoundsCrudeTraceCatalog

open Finset
open scoped Classical

theorem crude_trace_catalog_exp_bound (R T S : ℕ) (P Q : Finset G)
    (F : Finset (Fin R → SignedStep)) (L C Couter Csingle outer : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hRscale : (R : ℝ) ≤ 2 * L)
    (hC : 0 ≤ C) (hCe : 0 ≤ Couter)
    (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hext : outer ≤ Real.exp (Couter * L))
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hP : primeHarmonicMass P ≤ L ^ (2 : ℕ)) (hQ : primeHarmonicMass Q ≤ L ^ (2 : ℕ))
    (hactual : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Canonical (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Canonical (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (hpad : ∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∑ w ∈ F, crudeTraceWeight R S (fun i => (w i).padding) L outer *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹) ≤
      Real.exp ((Couter + Csingle + 408 + 14 * C) * L * (Real.log L) ^ 2) := by
  let W := Real.exp ((Couter + Csingle + 402) * L * (Real.log L) ^ 2)
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hweight (w) (hw : w ∈ F) :
      crudeTraceWeight R S (fun i => (w i).padding) L outer ≤ W :=
    crudeTraceWeight_exp_bound R S (fun i => (w i).padding) L outer Couter Csingle
      hL hlog hRscale hS hCe hext (hpad w hw)
  have hm := numerical_word_reciprocal_sum_le R T P Q F (fun _ => 1) 1 (L ^ (2 : ℕ))
    (by norm_num) (one_le_pow₀ hL) hP hQ (fun _ _ => le_rfl)
    hactual ht hq htP hqQ hd
  simp only [one_mul] at hm
  have hc := crude_numerical_cost_exp_bound R T 2 L C (L ^ (2 : ℕ)) hR
    (lt_of_lt_of_le zero_lt_one hL) hlog hslots hT hRpoly (one_le_pow₀ hL) le_rfl
  have hc' : (∑ w ∈ F, ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹) ≤
      Real.exp ((6 + 14 * C) * L * (Real.log L) ^ 2) := by
    apply (hm.trans hc).trans
    apply Real.exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_right hRscale
      (show 0 ≤ (3 + 7 * C) * (Real.log L) ^ 2 by positivity)
    nlinarith
  calc
    _ ≤ ∑ w ∈ F, W * ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹ := by
      apply sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_right (hweight w hw) (by positivity)
    _ = W * ∑ w ∈ F, ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹ :=
      (mul_sum _ _ _).symm
    _ ≤ W * Real.exp ((6 + 14 * C) * L * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_left hc' hW
    _ = _ := by dsimp [W]; rw [← Real.exp_add]; congr 1; ring

end MBoundsCrudeTraceCatalog

section MBoundsPaddingCatalog

open Finset
open scoped Classical

def paddingOnlyWord {R : ℕ} (q : Fin R → G) : Fin R → SignedStep :=
  fun i => ⟨false, 1, q i⟩

lemma paddingOnlyWord_injective (R : ℕ) :
    Function.Injective (paddingOnlyWord (R := R)) := by
  intro q r h
  funext i
  exact congrArg SignedStep.padding (congrFun h i)

lemma paddingOnlyWord_support {R : ℕ} (q : Fin R → G) :
    wordDivisorPrimeSupport (List.ofFn (paddingOnlyWord q)) = paddingPrimeSupport q := by
  ext p
  simp only [wordDivisorPrimeSupport, List.mem_toFinset, List.mem_ofFn, mem_biUnion,
    paddingPrimeSupport, mem_univ, true_and, paddingOnlyWord]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    refine ⟨i, ?_⟩
    change p ∈ (q i * 1).primeFactors at hp
    simpa only [mul_one] using hp
  · rintro ⟨i, hp⟩
    refine ⟨⟨false, 1, q i⟩, ⟨i, rfl⟩, ?_⟩
    change p ∈ (q i * 1).primeFactors
    simpa only [mul_one] using hp

theorem padding_catalog_reciprocal_sum (R M : ℕ) (Q : Finset G)
    (F : Finset (Fin R → G)) (U : ℝ) (hU : 1 ≤ U)
    (hQ : primeHarmonicMass Q ≤ U)
    (hsq : ∀ q ∈ F, ∀ i, Canonical (q i))
    (hpool : ∀ q ∈ F, ∀ i, (q i).primeFactors ⊆ Q)
    (hcount : ∀ q ∈ F, ∀ i, (q i).primeFactors.card ≤ M) :
    (∑ q ∈ F, ∏ p ∈ paddingPrimeSupport q, (gnorm p : ℝ)⁻¹) ≤
      (∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M) := by
  have hc : ∀ v ∈ F.image paddingOnlyWord,
      Fintype.card (ActualPrimeSlot v) ≤ R * M := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    simpa only [zero_add] using actualPrimeSlot_card_le (paddingOnlyWord q) 0 M
      (by intro i; simp [paddingOnlyWord, Zsqrtd.primeFactors, gPrimeFactors_one, canonical_one]) (hcount q hq)
  have hb := numerical_word_reciprocal_sum_le R (R * M) ∅ Q
    (F.image paddingOnlyWord) (fun _ => 1) 1 U (by norm_num) hU
    (by simpa [primeHarmonicMass] using zero_le_one.trans hU) hQ
    (by intros; exact le_rfl) hc
    (by intro v hv i; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord, Zsqrtd.primeFactors, gPrimeFactors_one, canonical_one])
    (by intro v hv i; obtain ⟨q, hq, rfl⟩ := mem_image.mp hv; exact hsq q hq i)
    (by intro v hv i; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord, Zsqrtd.primeFactors, gPrimeFactors_one, canonical_one])
    (by intro v hv i; obtain ⟨q, hq, rfl⟩ := mem_image.mp hv; exact hpool q hq i)
    (by intro v hv i j; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord, Zsqrtd.primeFactors, gPrimeFactors_one, canonical_one])
  rw [sum_image (fun q _ r _ he => paddingOnlyWord_injective R he)] at hb
  simpa only [one_mul, paddingOnlyWord_support] using hb

end MBoundsPaddingCatalog

section MBoundsSplitWitnessSum

open Finset
open scoped Classical

theorem split_witness_reciprocal_bound {n K : ℕ} {h : G} {s J N : ℕ}
    {supply : G → G → Prop} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P Q : Finset G) (main : (κ → Q) → LabeledPrimeWord ι)
    (word : (κ → Q) → Fin n → LabeledPrimeWord ι)
    (hsize : 4 * K ≤ n + 3) (hmain : ∀ b, (main b).word.length ≤ N)
    (hword : ∀ b i, (word b i).word.length ≤ N)
    (E : (ι → P) → (κ → Q) → Prop)
    (hE : ∀ a b, E a b → HasResampledWitnesses (main b) (word b) h s J supply
      (fun z => (a z).val))
    (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ B)
    (hdelta : 141 * (1 + Real.log B) / (H : ℝ) ≤ 1) :
    (∑ b : κ → Q, ∑ a : ι → P, if E a b then
      (∏ i, (gnorm (a i).val : ℝ)⁻¹) * (∏ j, (gnorm (b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) *
        primeHarmonicMass P ^ Fintype.card ι * primeHarmonicMass Q ^ Fintype.card κ *
          (141 * (1 + Real.log B) / (H : ℝ)) ^ K := by
  let C : ℝ := (Fintype.card (WitnessSystemData n N ι) : ℝ) *
    primeHarmonicMass P ^ Fintype.card ι * (141 * (1 + Real.log B) / (H : ℝ)) ^ K
  have hb (b : κ → Q) : (∑ a : ι → P, if E a b then ∏ i, (gnorm (a i).val : ℝ)⁻¹ else 0) ≤ C := by
    apply le_trans _ (has_resampled_witnesses_reciprocal_bound (h := h) (s := s) (J := J)
      (supply := supply) (main b) (word b)
      hsize (hmain b) (hword b) P hP hV H B hH hB hlo hhi hdelta)
    apply sum_le_sum
    intro a _
    by_cases he : E a b
    · simp only [ite_eq_left he, ite_eq_left (hE a b he)]
      exact le_rfl
    · simp only [he, ite_false]
      split_ifs <;> positivity
  calc
    _ = ∑ b : κ → Q, (∏ j, (gnorm (b j).val : ℝ)⁻¹) *
        (∑ a : ι → P, if E a b then ∏ i, (gnorm (a i).val : ℝ)⁻¹ else 0) := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ ≤ ∑ b : κ → Q, (∏ j, (gnorm (b j).val : ℝ)⁻¹) * C :=
      sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hb b) (by positivity))
    _ = (∑ b : κ → Q, ∏ j, (gnorm (b j).val : ℝ)⁻¹) * C := (sum_mul _ _ _).symm
    _ = _ := by rw [GaussTrace.sum_reciprocal_assignments]; dsimp [C]; ring

end MBoundsSplitWitnessSum

section MBoundsCodedWitnessFiber

open Finset
open scoped Classical

theorem CrudeWordCode.witness_fiber_reciprocal_bound {R N n K M : ℕ} {h : G} {s J : ℕ}
    {supply : G → G → Prop} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective) (hRM : R ≤ M)
    (mainLength : ℕ) (start len : Fin n → ℕ) (P Q : Finset G)
    (E : (c.tupleClasses → P) → ({z : c.usedClasses // z ∉ c.tupleClasses} → Q) → Prop)
    (hE : ∀ a b, E a b →
      let w := c.numericalWord (joinCoordinates c.tupleClasses
        (fun i => (a i).val) (fun j => (b j).val))
      NumericalWitnessEvent (w.take mainLength)
        (fun i => (w.drop (start i)).take (len i)) (fun i => (a i).val) h s J supply)
    (hsize : 4 * K ≤ n + 3) (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ B)
    (hdelta : 141 * (1 + Real.log B) / (H : ℝ) ≤ 1) :
    (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
      ∑ a : c.tupleClasses → P, if E a b then
        (∏ i, (gnorm (a i).val : ℝ)⁻¹) * (∏ j, (gnorm (b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
        primeHarmonicMass P ^ Fintype.card c.tupleClasses *
        primeHarmonicMass Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} *
          (141 * (1 + Real.log B) / (H : ℝ)) ^ K := by
  let main := fun b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q =>
    (c.labeledWord (fun j => (b j).val)).segment 0 mainLength
  let word := fun b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q =>
    fun i => (c.labeledWord (fun j => (b j).val)).segment (start i) (len i)
  have hm (b) : (main b).word.length ≤ M := by
    dsimp [main]
    rw [LabeledPrimeWord.segment_length, c.labeledWord_length]
    omega
  have hw (b) (i) : (word b i).word.length ≤ M := by
    dsimp [word]
    rw [LabeledPrimeWord.segment_length, c.labeledWord_length]
    omega
  apply split_witness_reciprocal_bound (h := h) (s := s) (J := J)
    (supply := supply) P Q main word hsize hm hw E ?_
    hP hV H B hH hB hlo hhi hdelta
  intro a b he
  rw [has_resampled_witnesses_iff]
  dsimp [main, word]
  simp only [c.segment_resample_word hc hi, List.drop_zero]
  exact hE a b he

end MBoundsCodedWitnessFiber

section MBoundsEncodedWitnessSum

open Finset
open scoped Classical

def PrimeWordEncoding.Witnesses {R T : ℕ} {P Q : Finset G}
    (e : PrimeWordEncoding R T P Q) (n mainLength : ℕ) (start len : Fin n → ℕ)
    (h : G) (s J : ℕ) (supply : G → G → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
    NumericalWitnessEvent (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i))
      (fun z => (e.2.2.1 z).val) h s J supply

theorem encoded_witness_sum_le (R T n K M mainLength : ℕ) (h : G) (s J : ℕ)
    (start len : Fin n → ℕ) (P Q : Finset G) (supply : G → G → Prop)
    (hRM : R ≤ M) (hsize : 4 * K ≤ n + 3)
    (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ B)
    (hdelta : 141 * (1 + Real.log B) / (H : ℝ) ≤ 1) :
    (∑ e : PrimeWordEncoding R T P Q,
      if e.Witnesses n mainLength start len h s J supply then e.weight else 0) ≤
      (∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
        (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
          primeHarmonicMass P ^ Fintype.card c.tupleClasses *
          primeHarmonicMass Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) *
        (141 * (1 + Real.log B) / (H : ℝ)) ^ K := by
  have hP0 : 0 ≤ primeHarmonicMass P := by unfold primeHarmonicMass; positivity
  have hQ0 : 0 ≤ primeHarmonicMass Q := by unfold primeHarmonicMass; positivity
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  rw [Fintype.sum_sigma, sum_mul]
  apply sum_le_sum
  intro t _
  rw [Fintype.sum_sigma, sum_mul]
  apply sum_le_sum
  intro c _
  rw [Fintype.sum_prod_type]
  by_cases hc : c.KindConsistent
  · by_cases hi : c.RowInjective
    · rw [sum_comm]
      let E (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) : Prop :=
        (show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
          n mainLength start len h s J supply
      have hb := c.witness_fiber_reciprocal_bound hc hi hRM mainLength start len P Q E
        (fun a b he => he.2.2) hsize hP hV H B hH hB hlo hhi hdelta
      have heq : (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
          ∑ a : c.tupleClasses → P,
            if (show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
                n mainLength start len h s J supply
              then PrimeWordEncoding.weight ⟨t, c, a, b⟩ else 0) =
          ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
            ∑ a : c.tupleClasses → P, if E a b then
              (∏ i, (gnorm (a i).val : ℝ)⁻¹) * ∏ j, (gnorm (b j).val : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        dsimp only [E, PrimeWordEncoding.weight]
        rw [GaussTrace.reciprocal_product_join]
      rw [heq]
      exact hb
    · have he (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
          ¬(show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
            n mainLength start len h s J supply := fun he => hi he.2.1
      simp only [he, ite_false, sum_const_zero]
      positivity
  · have he (a : c.tupleClasses → P)
        (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
        ¬(show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
          n mainLength start len h s J supply := fun he => hc he.1
    simp only [he, ite_false, sum_const_zero]
    positivity

end MBoundsEncodedWitnessSum
