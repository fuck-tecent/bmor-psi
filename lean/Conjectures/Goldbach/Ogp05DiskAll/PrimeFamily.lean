import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Forced
import Conjectures.Goldbach.Ogp05DiskAll.Crude
import Conjectures.Goldbach.Ogp05DiskAll.Good
import Conjectures.Goldbach.Ogp00ElliottAll.Trace23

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

section MWalksManyUnlitNumericalWords

open Finset Filter
open scoped Classical

noncomputable def largeUnlitCatalog {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) :
    Finset (Σ _w : Fin R → SignedStep, Finset (Fin R × Fin J)) :=
  F.sigma (fun w => (nonsingletonSlots (label w)).powerset.filter
    (fun U => L ^ (1 / 50 : ℝ) < (U.card : ℝ)))

theorem eventually_many_unlit_numerical_words (C Couter Csingle : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Couter) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J T S : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P Q : Finset G)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (outer H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ outer → outer ≤ Real.exp (Couter * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Canonical (w i).tuple) →
      (∀ w ∈ F, ∀ i, Canonical (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ a ∈ largeUnlitCatalog F label L,
        (crudeTraceWeight R S (fun i => (a.1 i).padding) L outer *
          ∏ p ∈ wordDivisorPrimeSupport (List.ofFn a.1), (gnorm p : ℝ)⁻¹) *
            (H⁻¹) ^ designationExtra (label a.1) a.2) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  let K := Couter + Csingle + 408 + 14 * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_many_unlit_finsets K hK] with L hL hlog hdecay
  intro R J T S ι _ _ P Q F label outer H hR hRscale hS hextpos hext hslots hT hRpoly
    hP hQ hactual ht hq htP hqQ hd hpad hH
  let weight (w : Fin R → SignedStep) :=
    crudeTraceWeight R S (fun i => (w i).padding) L outer *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹
  have hw (w : Fin R → SignedStep) : 0 ≤ weight w := by
    exact mul_nonneg
      (crudeTraceWeight_nonneg R S _ L outer (by linarith) hextpos) (by positivity)
  apply hdecay _ (largeUnlitCatalog F label L) (fun a => designationExtra (label a.1) a.2)
    H (fun a => weight a.1) (fun a _ => hw a.1) ?_ ?_ hH
  · apply (designation_catalog_weight F _ weight hw).trans
    have hbound := crude_trace_catalog_exp_bound R T (S + R * J) P Q F L C Couter Csingle
      outer hR hL hlog hRscale hC hCe hS hext hslots hT hRpoly hP hQ
      hactual ht hq htP hqQ hd hpad
    convert hbound using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp [weight, crudeTraceWeight]
    simp only [Fintype.card_prod, Fintype.card_fin, pow_add]
    ring
  · intro a ha
    have ha' := (mem_sigma.mp ha).2
    obtain ⟨hU, hlarge⟩ := mem_filter.mp ha'
    have hsub := mem_powerset.mp hU
    have he := twice_designationExtra (label a.1) a.2 hsub
    have he' : (a.2.card : ℝ) ≤ 2 * designationExtra (label a.1) a.2 := by exact_mod_cast he
    exact hlarge.le.trans he'

end MWalksManyUnlitNumericalWords
section MWalksProhibitedDensity

open Finset
open scoped Classical

structure ProhibitedPrimeFamily (h : G) (J M : ℕ) where
  P : Finset G
  Q : Finset G
  pairs : Finset (G × G)
  primeP : ∀ p ∈ P, IsPrimaryPrime p
  primeQ : ∀ p ∈ Q, IsPrimaryPrime p
  disjoint : Disjoint P Q
  excluded : ∀ p ∈ P, ¬p ∣ h
  tuple_squarefree : ∀ dq ∈ pairs, Canonical dq.1
  padding_squarefree : ∀ dq ∈ pairs, Canonical dq.2
  tuple_card : ∀ dq ∈ pairs, dq.1.primeFactors.card = J
  padding_card : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M
  tuple_pool : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P
  padding_pool : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q

namespace ProhibitedPrimeFamily

variable {h : G} {J M : ℕ} (F : ProhibitedPrimeFamily h J M)

lemma prime (p : ↥(F.P ∪ F.Q)) : IsPrimaryPrime p.val := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp

lemma whole_squarefree (dq : G × G) (hdq : dq ∈ F.pairs) : Canonical (dq.2 * dq.1) := by
  refine canonical_mul ?_ (F.padding_squarefree _ hdq) (F.tuple_squarefree _ hdq)
  · apply (disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)

lemma support_subset (s : ℕ) (c : ProhibitedCatalog F.pairs h s) :
    wordDivisorPrimeSupport (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hdq := c.property.1.2.2.1 a (List.mem_toFinset.mp ha)
  rw [primeFactors_mul (F.padding_squarefree _ hdq).ne_zero
    (F.tuple_squarefree _ hdq).ne_zero, mem_union] at hpa
  rcases hpa with hpa | hpa
  · exact mem_union_right _ (F.padding_pool _ hdq hpa)
  · exact mem_union_left _ (F.tuple_pool _ hdq hpa)

noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, gnorm p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => uniformResidueLaw B (gnorm p.val) (F.prime p).pos (hB _ p.property))

end ProhibitedPrimeFamily

open Filter

end MWalksProhibitedDensity

section MBoundsPrimeResidueLift
namespace ProhibitedPrimeFamily

open Finset
open scoped Classical

theorem exists_residue_origin {h : G} {J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    ∃ n : G, ∀ p : ↥(data.P ∪ data.Q), (gModMk p.val (n)) = (resDigit p.val ((x p).val)) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  apply exists_common_integer_residue (fun p : ↥(data.P ∪ data.Q) => p.val)
  intro p q hpq
  exact (coprime_primes (data.prime p) (data.prime q)).mpr
    (fun he => hpq (Subtype.ext he))

noncomputable def residueOrigin {h : G} {J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) : G :=
  (data.exists_residue_origin x).choose

lemma residueOrigin_spec {h : G} {J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :
    (gModMk p.val (data.residueOrigin x)) = (resDigit p.val ((x p).val)) :=
  (data.exists_residue_origin x).choose_spec p

lemma residueOrigin_divisibility {h : G} {J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) (offset : G) :
    (p.val : G) ∣ data.residueOrigin x + offset ↔
      (p.val : G) ∣ liftDigit p.val (x p).val + offset := by
  exact (residue_offset_divisibility _ _ _ (data.residueOrigin_spec x p)).trans
    (residue_offset_divisibility (resDigit p.val ((x p).val)) (liftDigit p.val (x p).val) offset
      (mk_lift _ _)).symm

noncomputable def residueValue {h : G} {J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (f : G → ℝ) (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ := f (data.residueOrigin x)

theorem residueValue_independent_tuple {h : G} {J M B : ℕ} {τ : Type*} [Fintype τ]
    (data : ProhibitedPrimeFamily h J M) (label : τ → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (f : G → ℝ)
    (hf : ∀ n m : G, (∀ q ∈ data.Q, (gModMk q (n)) = (gModMk q (m))) → f n = f m)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue f x = data.residueValue f y := by
  apply hf
  intro q hq
  let p : ↥(data.P ∪ data.Q) := ⟨q, mem_union_right _ hq⟩
  have hp : p ∉ univ.image label := by
    intro hp
    exact disjoint_left.mp data.disjoint (hlabel p hp) hq
  rw [data.residueOrigin_spec x p, data.residueOrigin_spec y p, hxy p hp]

end ProhibitedPrimeFamily
end MBoundsPrimeResidueLift

section MWalksProhibitedWordCircuit

open Finset
open scoped Classical

noncomputable def prohibitedWordKeepCircuit (pairs : Finset (G × G)) (h : G) (s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    AC0Circuit n :=
  AC0Circuit.conjunction (fun r => ((prohibitedCircuit pairs h s).negate).relabel (index r))

lemma prohibitedWordKeepCircuit_eval (pairs : Finset (G × G)) (h : G) (s : ℕ)
    (hsq : ∀ dq ∈ pairs, Canonical (dq.2 * dq.1))
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n)
    (site : Fin R → G) (x : BooleanCube n)
    (hx : ∀ r i, x (index r i) = prohibitedInputAt pairs h s (site r) i) :
    (prohibitedWordKeepCircuit pairs h s index).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ pairs) (site r) := by
  rw [prohibitedWordKeepCircuit, AC0Circuit.conjunction_eval]
  apply forall_congr'
  intro r
  rw [AC0Circuit.relabel_eval, AC0Circuit.negate_eval]
  have hb : (fun i => x (index r i)) = prohibitedInputAt pairs h s (site r) := funext (hx r)
  rw [hb, ne_eq, prohibitedCircuit_correct pairs h s (site r) hsq]

lemma prohibitedWordKeepCircuit_depth (pairs : Finset (G × G)) (h : G) (s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    (prohibitedWordKeepCircuit pairs h s index).depth ≤ 3 := by
  apply AC0Circuit.conjunction_depth (d := 2)
  intro r
  exact (AC0Circuit.relabel_depth _ _).trans
    ((AC0Circuit.negate_depth _).le.trans (prohibitedCircuit_depth pairs h s))

lemma prohibitedWordKeepCircuit_size (pairs : Finset (G × G)) (h : G) (s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    (prohibitedWordKeepCircuit pairs h s index).size ≤
      1 + R * (prohibitedCircuit pairs h s).size := by
  rw [prohibitedWordKeepCircuit, AC0Circuit.conjunction_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r : Fin R, (prohibitedCircuit pairs h s).size := by
      apply sum_le_sum
      intro r _
      exact (AC0Circuit.relabel_size _ _).trans (AC0Circuit.negate_size _).le
    _ = _ := by simp

lemma prohibitedWordKeepCircuit_size_budget (pairs : Finset (G × G)) (h : G) (s M : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n)
    (L : ℝ) (hL : 110 ≤ L) (hR : (R : ℝ) ≤ 4 * L) (hs : (s : ℝ) ≤ L)
    (hM : (M : ℝ) ≤ L ^ 2) (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((prohibitedWordKeepCircuit pairs h s index).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hb := prohibitedCircuit_size_quadratic pairs h s M L hL hs hM hpairs hcap
  have hn : (0 : ℝ) ≤ (prohibitedCircuit pairs h s).size := Nat.cast_nonneg _
  have hraw : ((prohibitedWordKeepCircuit pairs h s index).size : ℝ) ≤
      1 + R * (prohibitedCircuit pairs h s).size := by
    exact_mod_cast prohibitedWordKeepCircuit_size pairs h s index
  have hE : (1 : ℝ) ≤ Real.exp (104 * L ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h5 : (5 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLp : 0 ≤ L := by linarith
  calc
    _ ≤ 1 + 4 * L * Real.exp (104 * L ^ 2) := by
      apply hraw.trans
      gcongr
    _ ≤ 5 * Real.exp L * Real.exp (104 * L ^ 2) := by nlinarith [Real.exp_pos L]
    _ ≤ Real.exp L * Real.exp L * Real.exp (104 * L ^ 2) := by gcongr
    _ = Real.exp (104 * L ^ 2 + 2 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (105 * L ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ L - 105 by linarith) (sq_nonneg L)]

lemma ProhibitedPrimeFamily.prohibited_input_mem {h : G} {J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ)
    (i : ProhibitedInputs data.pairs h s) : i.2.2.val ∈ data.P ∪ data.Q := by
  apply data.support_subset s i.1
  apply mem_biUnion.mpr
  refine ⟨(decodeStepWord i.1.val).get i.2.1, ?_, i.2.2.property⟩
  exact List.mem_toFinset.mpr (List.get_mem _ _)

noncomputable def ProhibitedPrimeFamily.prohibitedLiteral {h : G} {J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ)
    (i : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    ↥(data.P ∪ data.Q) × G :=
  let v := (prohibitedInputIndex data.pairs h s).symm i
  (⟨v.2.2.val, data.prohibited_input_mem s v⟩,
    wordDisplacement h ((decodeStepWord v.1.val).take v.2.1.val))

end MWalksProhibitedWordCircuit
