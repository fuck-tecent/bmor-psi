import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai16
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai18
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai19
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Squarefree

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai20: 17 source units.
-/

namespace DyadicChowlaOai007

section MBoundsNumericalColumnCover
namespace TwoPointCorrelations.ColumnWordPattern

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem numerical_column_in_universe (w : ColumnWordPattern α) (hn : 0 < w.length)
    (value : α → ℕ) (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J r : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h) (hs : 0 < s)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length)
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + wordDisplacement h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hleft : ((w.word value).take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : ((w.word value).drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (w.length : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs
        (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (labelPairVectors
        (fun i : perfect.erase cut => w.label i.val.val)
        (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
          (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)) :
    ∃ code : BudgetColumnCode (2 * w.length) L,
      decodeBudgetColumnPattern (show w.length ≤ 2 * w.length by omega) code =
        fun i j => decide (w.label i.val = w.label j.val) := by
  have hg := w.short_geometry_of_lit hn value hvalue hprime hother hh (perfect.erase cut)
    (fun i hi => hlit i (mem_of_mem_erase hi)) heligible hq hsq hcard
    (fun start len hend _ hp => trace_perfect_block_chain perfect cut (w.word value)
      hleft hright start len hend hp) hsupport hsurvive
  exact low_rank_column_in_budget_universe (fun i : Fin w.length => w.label i.val) hn
    (fun t => (w.coefficient h t : ℝ)) (perfect.erase cut) s r hs L hL hnL hsL hrL hI hno hg

end TwoPointCorrelations.ColumnWordPattern
end MBoundsNumericalColumnCover

section MWalksProhibitedCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace AC0Circuit

noncomputable def finiteDNF {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) : AC0Circuit n :=
  .orGate (fun j : Fin (Fintype.card W) =>
    .andGate (fun k : Fin (Fintype.card (T ((Fintype.equivFin W).symm j))) =>
      .literal (input _ ((Fintype.equivFin _).symm k)) true))

lemma finiteDNF_eval {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) (x : BooleanCube n) :
    (finiteDNF T input).eval x = true ↔ ∃ w, ∀ t, x (input w t) = true := by
  simp only [finiteDNF, eval, ite_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(Fintype.equivFin W).symm j, ?_⟩
    intro t
    simpa only [Equiv.symm_apply_apply] using hj ((Fintype.equivFin _ ) t)
  · rintro ⟨w, hw⟩
    obtain ⟨j, rfl⟩ := (Fintype.equivFin W).symm.surjective w
    exact ⟨j, fun k => hw ((Fintype.equivFin _).symm k)⟩

lemma finiteDNF_depth {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) : (finiteDNF T input).depth ≤ 2 := by
  simp only [finiteDNF, depth]
  have h : (univ.sup fun j : Fin (Fintype.card W) =>
      1 + univ.sup (fun _ : Fin (Fintype.card (T ((Fintype.equivFin W).symm j))) => (0 : ℕ))) ≤ 1 := by
    apply Finset.sup_le
    intro j _
    simp
  omega

lemma finiteDNF_size {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) :
    (finiteDNF T input).size = 1 + ∑ w, (1 + Fintype.card (T w)) := by
  simp only [finiteDNF, size, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  simpa only [Nat.cast_id] using
    (Fintype.equivFin W).symm.sum_comp (fun w => 1 + Fintype.card (T w))

end AC0Circuit

abbrev StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs

def decodeStep {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) : SignedStep :=
  ⟨a.1, a.2.val.1, a.2.val.2⟩

abbrev BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)

def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))

lemma decodeStepWord_length {pairs : Finset (ℕ × ℕ)} {s : ℕ}
    (c : BoundedStepWords pairs s) : (decodeStepWord c).length = c.1.val := by
  simp [decodeStepWord]

lemma stepWord_covered (pairs : Finset (ℕ × ℕ)) (s : ℕ) (w : List SignedStep)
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

abbrev ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : BoundedStepWords pairs s //
    MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}

abbrev ProhibitedWordTests {pairs : Finset (ℕ × ℕ)} {h s : ℕ}
    (c : ProhibitedCatalog pairs h s) :=
  (i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}

abbrev ProhibitedInputs (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  (c : ProhibitedCatalog pairs h s) × ProhibitedWordTests c

noncomputable def prohibitedInputIndex (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    ProhibitedInputs pairs h s ≃ Fin (Fintype.card (ProhibitedInputs pairs h s)) :=
  Fintype.equivFin _

noncomputable def prohibitedCircuit (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    AC0Circuit (Fintype.card (ProhibitedInputs pairs h s)) :=
  AC0Circuit.finiteDNF ProhibitedWordTests (fun c t => prohibitedInputIndex pairs h s ⟨c, t⟩)

noncomputable def prohibitedInputAt (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ) :
    BooleanCube (Fintype.card (ProhibitedInputs pairs h s)) := fun j =>
  let t := (prohibitedInputIndex pairs h s).symm j
  decide ((t.2.2.val : ℤ) ∣ n + wordDisplacement h ((decodeStepWord t.1.val).take t.2.1.val))

lemma prohibitedInputAt_index (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (c : ProhibitedCatalog pairs h s) (t : ProhibitedWordTests c) :
    prohibitedInputAt pairs h s n (prohibitedInputIndex pairs h s ⟨c, t⟩) =
      decide ((t.2.val : ℤ) ∣ n + wordDisplacement h ((decodeStepWord c.val).take t.1.val)) := by
  exact congrArg (fun u : ProhibitedInputs pairs h s =>
    decide ((u.2.2.val : ℤ) ∣ n + wordDisplacement h ((decodeStepWord u.1.val).take u.2.1.val)))
      ((prohibitedInputIndex pairs h s).symm_apply_apply ⟨c, t⟩)

lemma squarefree_divisor_iff (d : ℕ) (hd : Squarefree d) (n : ℤ) :
    (d : ℤ) ∣ n ↔ ∀ p ∈ d.primeFactors, (p : ℤ) ∣ n := by
  constructor
  · intro hn p hp
    have hp' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    exact hp'.trans hn
  · intro hn
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
    apply prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr hpq).cast (R := ℤ)
    · exact hn

lemma positiveWord_iff_prime_tests (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : ℤ) ∣ n + wordDisplacement h (w.take i.val) := by
  rw [positiveWord_iff_departures]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor, Nat.cast_mul] using
    squarefree_divisor_iff _ (hsq _ (List.get_mem _ _)) (n + wordDisplacement h (w.take i.val))

theorem prohibitedCircuit_correct (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1)) :
    (prohibitedCircuit pairs h s).eval (prohibitedInputAt pairs h s n) = true ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  rw [prohibitedCircuit, AC0Circuit.finiteDNF_eval]
  have hprime (c : ProhibitedCatalog pairs h s) :
      (∀ t : ProhibitedWordTests c,
        prohibitedInputAt pairs h s n (prohibitedInputIndex pairs h s ⟨c, t⟩) = true) ↔
        PositiveWord h n (decodeStepWord c.val) := by
    have hc : ∀ a ∈ decodeStepWord c.val, Squarefree (a.padding * a.tuple) := by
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

theorem prohibitedCircuit_depth (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (prohibitedCircuit pairs h s).depth ≤ 2 := AC0Circuit.finiteDNF_depth _ _

theorem prohibitedCircuit_size (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (prohibitedCircuit pairs h s).size =
      1 + ∑ c : ProhibitedCatalog pairs h s, (1 + Fintype.card (ProhibitedWordTests c)) :=
  AC0Circuit.finiteDNF_size _ _

theorem card_boundedStepWords_le (pairs : Finset (ℕ × ℕ)) (s : ℕ) :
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

theorem card_prohibitedWordTests_le {pairs : Finset (ℕ × ℕ)} {h s M : ℕ}
    (c : ProhibitedCatalog pairs h s)
    (hM : ∀ a ∈ decodeStepWord c.val, (a.padding * a.tuple).primeFactors.card ≤ M) :
    Fintype.card (ProhibitedWordTests c) ≤ s * M := by
  change Fintype.card ((i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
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

theorem prohibitedCircuit_size_le (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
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

end TwoPointCorrelations
end MWalksProhibitedCircuit

section MBoundsPositiveWordProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_mono_of_imp {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp only [ite_eq_left he, ite_eq_left (h x he), le_refl]
  · simp only [ite_eq_right he]
    split_ifs <;> norm_num

theorem uniformResidueLaw_mod_eq (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (uniformResidueLaw B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (uniformResidueLaw B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [uniformResidueLaw_weight B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [uniformResidueLaw_weight B p hp hpB x hxp, ite_eq_right hxr,
          mul_zero, ite_eq_right hx]
      · simp only [uniformResidueLaw, ite_eq_right hxp, zero_mul, ite_eq_right hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp

def wordDivisorPrimeSupport (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)

lemma mem_wordDivisorPrimeSupport (w : List SignedStep) (p : ℕ) :
    p ∈ wordDivisorPrimeSupport w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get

def ResiduePositiveWord {ι : Type*} (p : ι → ℕ) (h : ℕ) (w : List SignedStep)
    (r : ∀ i, ZMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -((wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))

theorem residuePositiveWord_iff {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hcover : ∀ q ∈ wordDivisorPrimeSupport w, ∃ i, p i = q) :
    ResiduePositiveWord p h w r ↔ PositiveWord h n w := by
  rw [positiveWord_iff_prime_tests h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ wordDivisorPrimeSupport w :=
      (mem_wordDivisorPrimeSupport w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (residue_offset_divisibility (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (residue_offset_divisibility (r i) n _ (hn i)).mp (hn' k (p i) hi)

theorem residuePositiveWord_probability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (h : ℕ) (w : List SignedStep) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
      (fun x => ResiduePositiveWord p h w (fun i => ((x i).val : ZMod (p i)))) ≤
      ∏ i ∈ univ.filter (fun i => p i ∈ wordDivisorPrimeSupport w), (p i : ℝ)⁻¹ := by
  let E : ∀ i, Fin B → Prop := fun i x => ∀ k : Fin w.length,
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      (x.val : ZMod (p i)) = -((wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))
  have he : (fun x : ι → Fin B => ResiduePositiveWord p h w
      (fun i => ((x i).val : ZMod (p i)))) = (fun x => ∀ i, E i (x i)) := by
    funext x
    exact propext (forall_comm)
  rw [he, FiniteLaw.independent_probability_all]
  rw [prod_filter]
  apply prod_le_prod₀
  · intro i _
    exact FiniteLaw.probability_nonneg _ _
  · intro i _
    by_cases hi : p i ∈ wordDivisorPrimeSupport w
    · rw [ite_eq_left hi]
      obtain ⟨k, hk⟩ := (mem_wordDivisorPrimeSupport w (p i)).mp hi
      exact ((uniformResidueLaw B (p i) (hp i) (hpB i)).probability_mono_of_imp
        (fun x hx => hx k hk)).trans_eq
          (uniformResidueLaw_mod_eq B (p i) (hp i) (hpB i)
            (-((wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))))
    · rw [ite_eq_right hi]
      exact FiniteLaw.probability_le_one _ _

theorem residuePositiveWord_probability_distinct_primes {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (h : ℕ) (w : List SignedStep)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport w, ∃ i, p i = q) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
      (fun x => ResiduePositiveWord p h w (fun i => ((x i).val : ZMod (p i)))) ≤
      ∏ q ∈ wordDivisorPrimeSupport w, (q : ℝ)⁻¹ := by
  have himage : (univ.filter (fun i => p i ∈ wordDivisorPrimeSupport w)).image p =
      wordDivisorPrimeSupport w := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hq
      obtain ⟨i, rfl⟩ := hcover q hq
      exact ⟨i, hq, rfl⟩
  have hbound := residuePositiveWord_probability_le B p hp hpB h w
  rw [← himage, prod_image (fun i _ j _ hij => hinj hij)]
  exact hbound

theorem prohibited_residue_catalog_iff {ι : Type*} (p : ι → ℕ)
    (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1))
    (hcover : ∀ c : ProhibitedCatalog pairs h s,
      ∀ q ∈ wordDivisorPrimeSupport (decodeStepWord c.val), ∃ i, p i = q) :
    (∃ c : ProhibitedCatalog pairs h s, ResiduePositiveWord p h (decodeStepWord c.val) r) ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  have he (c : ProhibitedCatalog pairs h s) :
      ResiduePositiveWord p h (decodeStepWord c.val) r ↔
        PositiveWord h n (decodeStepWord c.val) :=
    residuePositiveWord_iff p h _ r n hn
      (fun a ha => hsq _ (c.property.1.2.2.1 a ha)) (hcover c)
  simp_rw [he]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨decodeStepWord c.val, hc, c.property⟩
  · rintro ⟨w, hw, hmin⟩
    obtain ⟨c, hc⟩ := stepWord_covered pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw

theorem prohibited_residue_probability_le_catalog {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    (hcover : ∀ c : ProhibitedCatalog pairs h s,
      ∀ q ∈ wordDivisorPrimeSupport (decodeStepWord c.val), ∃ i, p i = q) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
      (fun x => ∃ c : ProhibitedCatalog pairs h s,
        ResiduePositiveWord p h (decodeStepWord c.val)
          (fun i => ((x i).val : ZMod (p i)))) ≤
      ∑ c : ProhibitedCatalog pairs h s,
        ∏ q ∈ wordDivisorPrimeSupport (decodeStepWord c.val), (q : ℝ)⁻¹ := by
  apply (FiniteLaw.probability_exists_le _ _).trans
  apply sum_le_sum
  intro c _
  exact residuePositiveWord_probability_distinct_primes B p hinj hp hpB h _ (hcover c)

end TwoPointCorrelations
end MBoundsPositiveWordProbability

section MBoundsFiniteSupportAverage
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem FiniteLaw.average_abs_le_support {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (f : A → ℝ) (E : A → Prop) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C) (hsupport : ∀ x, f x ≠ 0 → E x) :
    μ.average (fun x => |f x|) ≤ C * μ.probability E := by
  calc
    _ ≤ μ.average (fun x => (if E x then 1 else 0) * C) := by
      apply μ.average_mono
      intro x
      by_cases hx : E x
      · simpa only [ite_eq_left hx, one_mul] using hf x
      · have hz : f x = 0 := by by_contra hn; exact hx (hsupport x hn)
        simp only [hz, abs_zero, ite_eq_right hx, zero_mul, le_refl]
    _ = C * μ.probability E := by rw [μ.average_mul_const]; exact mul_comm _ _

end TwoPointCorrelations
end MBoundsFiniteSupportAverage

section MBoundsPaddingResidueEvent
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingPrimeSupport {R : ℕ} (q : Fin R → ℕ) : Finset ℕ :=
  univ.biUnion (fun i => (q i).primeFactors)

def PaddingResidueEvent {R B : ℕ} (Q : Finset ℕ) (q : Fin R → ℕ)
    (offset : Fin R → ℤ) (y : Q → Fin B) : Prop :=
  ∀ (i : Fin R) (p : Q), p.val ∈ (q i).primeFactors →
    ((y p).val : ZMod p.val) = -((offset i : ℤ) : ZMod p.val)

theorem paddingResidueEvent_probability_le {R : ℕ} (Q : Finset ℕ)
    (q : Fin R → ℕ) (offset : Fin R → ℤ) (B : ℕ)
    (hp : ∀ p ∈ Q, 0 < p) (hpB : ∀ p ∈ Q, p ≤ B)
    (hQ : paddingPrimeSupport q ⊆ Q) :
    (FiniteLaw.independent (fun p : Q =>
      uniformResidueLaw B p.val (hp _ p.property) (hpB _ p.property))).probability
        (PaddingResidueEvent Q q offset) ≤
      ∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹ := by
  classical
  let E (p : Q) (y : Fin B) : Prop := ∀ i : Fin R, p.val ∈ (q i).primeFactors →
    (y.val : ZMod p.val) = -((offset i : ℤ) : ZMod p.val)
  have he : PaddingResidueEvent (B := B) Q q offset = (fun y => ∀ p, E p (y p)) := by
    funext y
    exact propext forall_comm
  rw [he, FiniteLaw.independent_probability_all]
  have hprod : (∏ p : Q, if p.val ∈ paddingPrimeSupport q then (p.val : ℝ)⁻¹ else 1) =
      ∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹ := by
    rw [← prod_filter]
    apply prod_bij (fun p _ => p.val)
    · intro p hp'
      exact (mem_filter.mp hp').2
    · intro p _ r _ hpr
      exact Subtype.ext hpr
    · intro p hp'
      exact ⟨⟨p, hQ hp'⟩, mem_filter.mpr ⟨mem_univ _, hp'⟩, rfl⟩
    · intro p _
      rfl
  rw [← hprod]
  apply prod_le_prod₀
  · intro p _
    exact FiniteLaw.probability_nonneg _ _
  · intro p _
    by_cases hp' : p.val ∈ paddingPrimeSupport q
    · rw [ite_eq_left hp']
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp'
      exact ((uniformResidueLaw B p.val (hp _ p.property) (hpB _ p.property)).probability_mono_of_imp
        (fun y hy => hy i hi)).trans_eq
          (uniformResidueLaw_mod_eq B p.val (hp _ p.property) (hpB _ p.property)
            (-((offset i : ℤ) : ZMod p.val)))
    · rw [ite_eq_right hp']
      exact FiniteLaw.probability_le_one _ _

end TwoPointCorrelations
end MBoundsPaddingResidueEvent

section MBoundsPaddingResidueTilt
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingResidueAvailable (Q : Finset ℕ) (B : ℕ)
    (n : ℤ) (z : Q → Fin B) (p : Q) : Bool :=
  decide ((p.val : ℤ) ∣ (z p).val + n)

lemma padding_residue_single_law (B p : ℕ) (hp : 2 ≤ p) (hpB : p ≤ B)
    (n : ℤ) (b : Bool) :
    (uniformResidueLaw B p (by omega) hpB).probability
      (fun z => decide ((p : ℤ) ∣ (z.val : ℤ) + n) = b) =
        (paddingOriginalPrimeLaw p hp).weight b := by
  have he (z : Fin B) : (p : ℤ) ∣ (z.val : ℤ) + n ↔
      (z.val : ZMod p) = -(n : ZMod p) :=
    residue_offset_divisibility (z.val : ZMod p) z.val n (by simp)
  have hh : (uniformResidueLaw B p (by omega) hpB).probability
      (fun z => (p : ℤ) ∣ (z.val : ℤ) + n) = (p : ℝ)⁻¹ := by
    simpa only [he] using uniformResidueLaw_mod_eq B p (by omega) hpB (-(n : ZMod p))
  cases b
  · have hc := FiniteLaw.probability_complement (uniformResidueLaw B p (by omega) hpB)
      (fun z => (p : ℤ) ∣ (z.val : ℤ) + n)
    rw [hh] at hc
    simpa [paddingOriginalPrimeLaw, booleanLaw, one_div] using hc
  · simpa [paddingOriginalPrimeLaw, booleanLaw, one_div] using hh

lemma padding_residue_average (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, 2 ≤ p) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (F : (Q → Bool) → ℝ) :
    (FiniteLaw.independent (fun p : Q =>
      uniformResidueLaw B p.val (by have := hQ p p.property; omega) (hQB p p.property))).average
        (fun z => F (paddingResidueAvailable Q B n z)) =
          (paddingOriginalLaw Q hQ).average F := by
  exact FiniteLaw.independent_average_map
    (fun p : Q => uniformResidueLaw B p.val (by have := hQ p p.property; omega) (hQB p p.property))
    (fun p : Q => paddingOriginalPrimeLaw p (hQ p p.property))
    (fun p (z : Fin B) => decide ((p.val : ℤ) ∣ (z.val : ℤ) + n))
    (fun p b => padding_residue_single_law B p (hQ p p.property) (hQB p p.property) n b) F

lemma padding_residue_tilt (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, 2 ≤ p) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (F : (Q → Bool) → ℝ) :
    (FiniteLaw.independent (fun p : Q =>
      uniformResidueLaw B p.val (by have := hQ p p.property; omega) (hQB p p.property))).average
        (fun z => paddingTiltWeight Q (paddingResidueAvailable Q B n z) *
          F (paddingResidueAvailable Q B n z)) /
            paddingTiltNormalizer Q = (paddingAvailableLaw Q hQ).average F := by
  rw [padding_residue_average Q B hQ hQB n (fun a => paddingTiltWeight Q a * F a),
    padding_tilt_average Q hQ F]
  exact mul_div_cancel_left₀ _ (paddingTiltNormalizer_pos Q).ne'

lemma padding_residue_bin_square_le (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (η c : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (bins : Finset ℤ) :
    (FiniteLaw.independent (fun p : Q =>
      uniformResidueLaw B p.val (hQ p p.property).pos (hQB p p.property))).average
        (fun z => paddingTiltWeight Q (paddingResidueAvailable Q B n z) *
          ∑ j ∈ bins, (literalPaddingBinMass Q (paddingResidueAvailable Q B n z) η c j) ^ 2) /
            paddingTiltNormalizer Q ≤
      (paddingDifferenceLaw Q (fun p hp => (hQ p hp).two_le)).probability
        (fun x => |paddingDifferenceValue Q x| ≤ 1) := by
  simp_rw [← paddingBinMass_eq_literal Q hQ]
  rw [padding_residue_tilt Q B (fun p hp => (hQ p hp).two_le) hQB n
    (fun a => ∑ j ∈ bins, (paddingBinMass Q a η c j) ^ 2)]
  exact padding_bin_square_small_ball Q _ η c hη hη1 bins

theorem ModFiveThetaInput.padding_residue_bin_square (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (B : ℕ) (n : ℤ) (bins : Finset ℤ),
      1 ≤ L → 0 < η → η ≤ 1 →
      ∀ hQB : ∀ p ∈ paddingPrimeSupply E L, p ≤ B,
      (FiniteLaw.independent (fun p : paddingPrimeSupply E L =>
        uniformResidueLaw B p.val (paddingPrimeSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            paddingTiltWeight _ (paddingResidueAvailable _ B n z) *
              ∑ j ∈ bins, (literalPaddingBinMass _ (paddingResidueAvailable _ B n z) η c j) ^ 2) /
                paddingTiltNormalizer (paddingPrimeSupply E L) ≤ C / L := by
  obtain ⟨C, hC, hbound⟩ := hP.padding_small_ball E
  refine ⟨C, hC, fun L η c B n bins hL hη hη1 hQB => ?_⟩
  exact (padding_residue_bin_square_le (paddingPrimeSupply E L) B
    (fun _ hp => paddingPrimeSupply_prime hp) hQB n η c hη hη1 bins).trans (hbound L hL)

end TwoPointCorrelations
end MBoundsPaddingResidueTilt

section MBoundsPaddingDegreeTail
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma paddingPrimeSupply_split (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    paddingPrimeSupply E L = paddingPrimeSupply E 1 ∪
      modFivePrimeBand E false (Real.exp 1) (Real.exp L) := by
  have hfloor : ⌊Real.exp 1⌋₊ ≤ ⌊Real.exp L⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr hL)
  ext p
  constructor
  · intro hp
    obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp0, hpL⟩ := mem_Icc.mp hp
    apply mem_union.mpr
    by_cases hsmall : p ≤ ⌊Real.exp 1⌋₊
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0, hsmall⟩, hprime⟩, he⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hprime, he⟩)
  · intro hp
    apply Finset.mem_sdiff.mpr
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp, hprime⟩ := mem_filter.mp hp
      obtain ⟨hp0, hp1⟩ := mem_Icc.mp hp
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0, hp1.trans hfloor⟩, hprime⟩, he⟩
    · obtain ⟨hp, hprime, he⟩ := mem_filter.mp hp
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p, (mem_Ioc.mp hp).2⟩, hprime⟩, he⟩

lemma paddingPrimeSupply_split_disjoint (E : Finset ℕ) (L : ℝ) :
    Disjoint (paddingPrimeSupply E 1)
      (modFivePrimeBand E false (Real.exp 1) (Real.exp L)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have hp1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hp2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega

theorem ModFiveThetaInput.padding_reciprocal_mass (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ paddingPrimeSupply E L, 1 / (p : ℝ)) ≤ (3 / 4 : ℝ) * Real.log L + C := by
  obtain ⟨K, hK, hband⟩ := hP.band_error E
  refine ⟨(∑ p ∈ paddingPrimeSupply E 1, 1 / (p : ℝ)) + 4 * K, add_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity), fun L hL => ?_⟩
  rw [paddingPrimeSupply_split E L hL, sum_union (paddingPrimeSupply_split_disjoint E L)]
  have hb := (abs_le.mp (hband false 1 L le_rfl hL)).2
  norm_num [modFiveDensity] at hb
  simp only [one_div]
  linarith

lemma padding_mean_le_reciprocal (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∑ p : Q, 5 / ((p.val : ℝ) + 4)) ≤ 5 * ∑ p ∈ Q, 1 / (p : ℝ) := by
  rw [← sum_coe_sort Q (fun p : ℕ => 1 / (p : ℝ)), mul_sum]
  apply sum_le_sum
  intro p _
  have hp : (0 : ℝ) < p.val := by exact_mod_cast (by have := hQ p p.property; omega : 0 < p.val)
  calc
    5 / ((p.val : ℝ) + 4) ≤ 5 / (p.val : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    _ = _ := by ring

theorem ModFiveThetaInput.eventually_padding_mean (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : paddingPrimeSupply E L, 5 / ((p.val : ℝ) + 4)) ≤ 4 * Real.log L := by
  obtain ⟨C, hC, hmass⟩ := hP.padding_reciprocal_mass E
  filter_upwards [eventually_ge_atTop (Real.exp (20 * C)), eventually_ge_atTop (1 : ℝ)]
    with L hLC hL
  have hlog : 20 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  have hh := padding_mean_le_reciprocal (paddingPrimeSupply E L)
    (fun _ hp => (paddingPrimeSupply_prime hp).two_le)
  nlinarith [hmass L hL]

theorem ModFiveThetaInput.eventually_padding_degree_tail (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (paddingAvailableLaw (paddingPrimeSupply E L)
        (fun _ hp => (paddingPrimeSupply_prime hp).two_le)).probability
          (fun a => 400 * Real.log L < booleanCount a) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.eventually_padding_mean E, eventually_ge_atTop (1 : ℝ)] with L hM hL
  let Q := paddingPrimeSupply E L
  have hQ : ∀ p ∈ Q, 2 ≤ p := fun _ hp => (paddingPrimeSupply_prime hp).two_le
  have hq0 (p : Q) : 0 ≤ 5 / ((p.val : ℝ) + 4) := by positivity
  have hq1 (p : Q) : 5 / ((p.val : ℝ) + 4) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast hQ p p.property
    linarith
  have hb := independent_boolean_tail (fun p : Q => 5 / ((p.val : ℝ) + 4)) hq0 hq1
    1 (4 * Real.log L) (400 * Real.log L) (by norm_num) hM
  change (paddingAvailableLaw Q hQ).probability _ ≤ _
  calc
    _ ≤ Real.exp ((Real.exp 1 - 1) * (4 * Real.log L) - 1 * (400 * Real.log L)) := hb
    _ ≤ Real.exp (-100 * Real.log L) := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
      nlinarith [Real.exp_one_lt_three]
    _ = L ^ (-100 : ℝ) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
      congr 1
      ring

theorem ModFiveThetaInput.eventually_padding_residue_degree_tail (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (n : ℤ)
      (hQB : ∀ p ∈ paddingPrimeSupply E L, p ≤ B),
      (FiniteLaw.independent (fun p : paddingPrimeSupply E L =>
        uniformResidueLaw B p.val (paddingPrimeSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            paddingTiltWeight _ (paddingResidueAvailable _ B n z) *
              if 400 * Real.log L < booleanCount (paddingResidueAvailable _ B n z)
              then 1 else 0) / paddingTiltNormalizer (paddingPrimeSupply E L) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.eventually_padding_degree_tail E] with L hL
  intro B n hQB
  rw [padding_residue_tilt (paddingPrimeSupply E L) B
    (fun _ hp => (paddingPrimeSupply_prime hp).two_le) hQB n
    (fun a => if 400 * Real.log L < booleanCount a then 1 else 0)]
  exact hL

end TwoPointCorrelations
end MBoundsPaddingDegreeTail

section MBoundsPaddingLargeBinCut
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma large_nonnegative_value (r K L : ℝ) (hr : 0 ≤ r) (hK : 0 < K) (hL : 0 < L) :
    (if K / L < r then r else 0) ≤ (L / K) * r ^ 2 := by
  by_cases h : K / L < r
  · rw [ite_eq_left h, div_mul_eq_mul_div]
    apply (le_div_iff₀ hK).mpr
    have hh := (div_lt_iff₀ hL).mp h
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hh.le)]
  · rw [ite_eq_right h]
    positivity

lemma FiniteLaw.large_bin_cut {A I : Type*} [Fintype A]
    (μ : FiniteLaw A) (bins : Finset I) (ρ : A → I → ℝ)
    (hρ : ∀ a j, 0 ≤ ρ a j) (K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    μ.average (fun a => ∑ j ∈ bins, if K / L < ρ a j then ρ a j else 0) ≤
      (L / K) * μ.average (fun a => ∑ j ∈ bins, (ρ a j) ^ 2) := by
  calc
    _ ≤ μ.average (fun a => ∑ j ∈ bins, (L / K) * (ρ a j) ^ 2) := by
      apply μ.average_mono
      intro a
      exact sum_le_sum (fun j _ => large_nonnegative_value (ρ a j) K L (hρ a j) hK hL)
    _ = _ := by
      simp only [← mul_sum, FiniteLaw.average]
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring

lemma paddingBinMass_nonneg (Q : Finset ℕ) (a : Q → Bool) (η c : ℝ) (j : ℤ) :
    0 ≤ paddingBinMass Q a η c j := FiniteLaw.probability_nonneg _ _

theorem ModFiveThetaInput.padding_large_bin_cut (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c K : ℝ) (bins : Finset ℤ),
      1 ≤ L → 0 < η → η ≤ 1 → 0 < K →
      (paddingAvailableLaw (paddingPrimeSupply E L)
        (fun _ hp => (paddingPrimeSupply_prime hp).two_le)).average (fun a =>
          ∑ j ∈ bins, if K / L < paddingBinMass (paddingPrimeSupply E L) a η c j
          then paddingBinMass (paddingPrimeSupply E L) a η c j else 0) ≤ C / K := by
  obtain ⟨C, hC, hbound⟩ := hP.padding_bin_square E
  refine ⟨C, hC, fun L η c K bins hL hη hη1 hK => ?_⟩
  have hLp : 0 < L := zero_lt_one.trans_le hL
  calc
    _ ≤ (L / K) * (paddingAvailableLaw (paddingPrimeSupply E L)
        (fun _ hp => (paddingPrimeSupply_prime hp).two_le)).average
          (fun a => ∑ j ∈ bins, (paddingBinMass (paddingPrimeSupply E L) a η c j) ^ 2) :=
      FiniteLaw.large_bin_cut _ bins _ (fun a j => paddingBinMass_nonneg _ a η c j) K L hK hLp
    _ ≤ (L / K) * (C / L) :=
      mul_le_mul_of_nonneg_left (hbound L η c bins hL hη hη1) (div_nonneg hLp.le hK.le)
    _ = C / K := by field_simp

theorem ModFiveThetaInput.padding_residue_large_bin_cut (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c K : ℝ) (B : ℕ) (n : ℤ) (bins : Finset ℤ),
      1 ≤ L → 0 < η → η ≤ 1 → 0 < K →
      ∀ hQB : ∀ p ∈ paddingPrimeSupply E L, p ≤ B,
      (FiniteLaw.independent (fun p : paddingPrimeSupply E L =>
        uniformResidueLaw B p.val (paddingPrimeSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            paddingTiltWeight _ (paddingResidueAvailable _ B n z) *
              ∑ j ∈ bins,
                if K / L < literalPaddingBinMass _ (paddingResidueAvailable _ B n z) η c j
                then literalPaddingBinMass _ (paddingResidueAvailable _ B n z) η c j else 0) /
                  paddingTiltNormalizer (paddingPrimeSupply E L) ≤ C / K := by
  obtain ⟨C, hC, hbound⟩ := hP.padding_large_bin_cut E
  refine ⟨C, hC, fun L η c K B n bins hL hη hη1 hK hQB => ?_⟩
  simp_rw [← paddingBinMass_eq_literal _ (fun p hp => paddingPrimeSupply_prime hp)]
  rw [padding_residue_tilt (paddingPrimeSupply E L) B
    (fun _ hp => (paddingPrimeSupply_prime hp).two_le) hQB n
    (fun a => ∑ j ∈ bins, if K / L < paddingBinMass _ a η c j then paddingBinMass _ a η c j else 0)]
  exact hbound L η c K bins hL hη hη1 hK

end TwoPointCorrelations
end MBoundsPaddingLargeBinCut

section MBoundsPaddingLogMoment
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

lemma modFivePrimeBand_log_mass (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ modFivePrimeBand E one a b, Real.log p / p) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (p : ℝ)⁻¹ * deletedModFiveLogWeight E one p := by
  rw [modFivePrimeBand, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · simp only [ite_eq_left hs, deletedModFiveLogWeight]
    ring
  · simp [deletedModFiveLogWeight, hs]

theorem ModFiveThetaInput.padding_log_mass (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ paddingPrimeSupply E L, Real.log p / p) ≤ (3 / 4 : ℝ) * L + C := by
  obtain ⟨K, hK, herror⟩ := hP.deleted_log_error E
  let C₀ := ∑ p ∈ paddingPrimeSupply E 1, Real.log p / p
  have hC₀ : 0 ≤ C₀ := sum_nonneg (fun p _ => div_nonneg (log_nat_nonneg p) (Nat.cast_nonneg p))
  refine ⟨C₀ + 3 * K, by positivity, fun L hL => ?_⟩
  have hab : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hxp (x : ℝ) (hx : x ∈ Set.Icc (Real.exp 1) (Real.exp L)) : 0 < x :=
    (Real.exp_pos 1).trans_le hx.1
  have hh := weighted_theta_error (deletedModFiveLogWeight E false) (modFiveDensity false)
    K 1 1 (Real.exp 1) (Real.exp L) hK (by norm_num) (by norm_num) le_rfl hab
    (fun x : ℝ => x⁻¹)
    (fun x hx => (hasDerivAt_inv (hxp x hx).ne').differentiableAt)
    (fun x hx => by
      have hxn : x ≠ 0 := (hxp x hx).ne'
      have hc : ContDiffAt ℝ 2 (fun y : ℝ => y⁻¹) x := by fun_prop (disch := assumption)
      exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
    (fun x hx => by rw [abs_of_pos (inv_pos.mpr (hxp x hx))]; simp)
    (fun x hx => by
      rw [(hasDerivAt_inv (hxp x hx).ne').deriv]
      simp [abs_of_pos (hxp x hx), one_div])
    (fun x hx => by
      rw [partialSum_deletedModFive]
      apply herror false x
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact he.trans hx.1)
  rw [← modFivePrimeBand_log_mass] at hh
  have hi : (∫ x in Real.exp 1..Real.exp L, x⁻¹) = L - 1 := by
    rw [integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _),
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  rw [hi, Real.log_exp] at hh
  norm_num [modFiveDensity] at hh
  rw [paddingPrimeSupply_split E L hL, sum_union (paddingPrimeSupply_split_disjoint E L)]
  have hu := (abs_le.mp hh).2
  change C₀ + _ ≤ _
  linarith

theorem ModFiveThetaInput.eventually_reciprocal_padding_log_mean (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : paddingPrimeSupply E L, (4 / ((p.val : ℝ) + 4)) * Real.log p.val) ≤ 4 * L := by
  obtain ⟨C, hC, hbound⟩ := hP.padding_log_mass E
  filter_upwards [eventually_ge_atTop (4 * C), eventually_ge_atTop (1 : ℝ)] with L hLC hL
  have hh : (∑ p : paddingPrimeSupply E L, (4 / ((p.val : ℝ) + 4)) * Real.log p.val) ≤
      4 * ∑ p ∈ paddingPrimeSupply E L, Real.log p / p := by
    rw [← sum_coe_sort _ (fun p : ℕ => Real.log p / p), mul_sum]
    apply sum_le_sum
    intro p _
    have hp : (0 : ℝ) < p.val := by exact_mod_cast (paddingPrimeSupply_prime p.property).pos
    calc
      (4 / ((p.val : ℝ) + 4)) * Real.log p.val ≤ (4 / p.val) * Real.log p.val :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hp (by linarith)) (log_nat_nonneg p.val)
      _ = _ := by ring
  nlinarith [hbound L hL]

end TwoPointCorrelations
end MBoundsPaddingLogMoment

section MBoundsPaddingRetainedProbability
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma FiniteLaw.probability_lt_le_average {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (Z : A → ℝ) (hZ : ∀ x, 0 ≤ Z x) (t : ℝ) (ht : 0 < t) :
    μ.probability (fun x => t < Z x) ≤ μ.average Z / t := by
  calc
    _ ≤ μ.average (fun x => Z x / t) := by
      apply μ.average_mono
      intro x
      by_cases hx : t < Z x
      · rw [ite_eq_left hx]
        exact (one_le_div ht).mpr hx.le
      · rw [ite_eq_right hx]
        exact div_nonneg (hZ x) ht.le
    _ = _ := by
      simp only [div_eq_mul_inv, μ.average_mul_const]

lemma FiniteLaw.probability_and_ge {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (E F : A → Prop) :
    1 - μ.probability (fun x => ¬ E x) - μ.probability (fun x => ¬ F x) ≤
      μ.probability (fun x => E x ∧ F x) := by
  have hh := μ.average_mono (f := fun x =>
    1 - (if ¬ E x then 1 else 0) - (if ¬ F x then 1 else 0))
    (g := fun x => if E x ∧ F x then 1 else 0) (fun x => by
      by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf])
  simpa [FiniteLaw.average, FiniteLaw.probability, mul_sub,
    sum_sub_distrib, μ.total] using hh

lemma booleanCount_nonneg {ι : Type*} [Fintype ι] (a : ι → Bool) : 0 ≤ booleanCount a := by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num

lemma paddingLog_nonneg (Q : Finset ℕ) (b : Q → Bool) : 0 ≤ paddingLog Q b := by
  apply sum_nonneg
  intro p _
  split_ifs
  · exact log_nat_nonneg p.val
  · exact le_refl _

theorem ModFiveThetaInput.eventually_reciprocal_padding_count_mean (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (reciprocalPaddingLaw (paddingPrimeSupply E L)).average booleanCount ≤ 4 * Real.log L := by
  filter_upwards [hP.eventually_padding_mean E] with L hL
  rw [reciprocal_padding_count_average]
  refine le_trans (sum_le_sum fun p _ => ?_) hL
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem ModFiveThetaInput.eventually_retained_padding_probability (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw (paddingPrimeSupply E L)).probability
        (fun b => booleanCount b ≤ 100 * Real.log L ∧
          paddingLog (paddingPrimeSupply E L) b ≤ 98 * L) := by
  filter_upwards [hP.eventually_reciprocal_padding_count_mean E,
    hP.eventually_reciprocal_padding_log_mean E, eventually_ge_atTop (2 : ℝ)]
      with L hc hl hL
  let Q := paddingPrimeSupply E L
  let μ := reciprocalPaddingLaw Q
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlog : 0 < Real.log L := Real.log_pos (lt_of_lt_of_le (by norm_num) hL)
  have hcount : μ.probability (fun b => 100 * Real.log L < booleanCount b) ≤ 1 / 25 := by
    apply (μ.probability_lt_le_average booleanCount booleanCount_nonneg
      (100 * Real.log L) (by positivity)).trans
    calc
      _ ≤ (4 * Real.log L) / (100 * Real.log L) :=
        div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; norm_num
  have hsize : μ.probability (fun b => 98 * L < paddingLog Q b) ≤ 2 / 49 := by
    apply (μ.probability_lt_le_average (paddingLog Q) (paddingLog_nonneg Q)
      (98 * L) (by positivity)).trans
    calc
      _ ≤ (4 * L) / (98 * L) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        change (reciprocalPaddingLaw Q).average (paddingLog Q) ≤ 4 * L
        rw [reciprocal_padding_log_average]
        exact hl
      _ = _ := by field_simp; norm_num
  have hh := μ.probability_and_ge (fun b => booleanCount b ≤ 100 * Real.log L)
    (fun b => paddingLog Q b ≤ 98 * L)
  simp only [not_le] at hh
  linarith

end TwoPointCorrelations
end MBoundsPaddingRetainedProbability

section MBoundsPaddingBinCoverage
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def paddingBinIndices (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋

lemma mem_paddingBinIndices_iff (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ paddingBinIndices L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [paddingBinIndices, mem_Icc, Int.le_floor, le_div_iff₀ hη]

lemma paddingBin_mem_indices {L η x : ℝ} (hη : 0 < η)
    (hx : 0 ≤ x) (hxL : x ≤ 100 * L) :
    paddingBin η 0 x ∈ paddingBinIndices L η := by
  change ⌊(x + 0) / η⌋ ∈ Icc 0 ⌊100 * L / η⌋
  rw [add_zero, mem_Icc]
  exact ⟨Int.floor_nonneg.mpr (div_nonneg hx hη.le),
    Int.floor_mono (div_le_div_of_nonneg_right hxL hη.le)⟩

lemma paddingBinIndices_card (L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η) :
    ((paddingBinIndices L η).card : ℝ) ≤ 100 * L / η + 1 := by
  have hf : 0 ≤ ⌊100 * L / η⌋ := Int.floor_nonneg.mpr (by positivity)
  have hc : ((paddingBinIndices L η).card : ℝ) = (⌊100 * L / η⌋ : ℝ) + 1 := by
    have hh := Int.card_Icc_of_le 0 ⌊100 * L / η⌋
      (show (0 : ℤ) ≤ ⌊100 * L / η⌋ + 1 by omega)
    simp only [sub_zero] at hh
    change ((Icc (0 : ℤ) ⌊100 * L / η⌋).card : ℝ) = _
    exact_mod_cast hh
  rw [hc]
  linarith [Int.floor_le (100 * L / η)]

def PaddingPairEligible (L η : ℝ) (d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    paddingBin η 0 (Real.log (d * q : ℕ)) ∈ paddingBinIndices L η

lemma paddingSelectedDivisor_count (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) :
    ((paddingSelectedDivisor Q b).primeFactors.card : ℝ) = booleanCount b := by
  rw [paddingSelectedDivisor_primeFactors Q hQ b, paddingAvailablePrimes_card,
    booleanCount_eq_card]
  rfl

lemma padding_pair_eligible_of_retained (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {L η : ℝ} (hη : 0 < η) (d : ℕ) (hd : 0 < d)
    (hdL : Real.log d ≤ 2 * L) (b : Q → Bool)
    (hb : booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L) :
    PaddingPairEligible L η d (paddingSelectedDivisor Q b) := by
  refine ⟨?_, ?_⟩
  · rw [paddingSelectedDivisor_count Q hQ b]
    exact hb.1
  · apply paddingBin_mem_indices hη (log_nat_nonneg _)
    have hq : 0 < paddingSelectedDivisor Q b :=
      retainedPrimeDivisor_pos Q hQ (paddingSelectedDivisor_mem Q b)
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hq0 : (paddingSelectedDivisor Q b : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Nat.cast_mul, Real.log_mul hd0 hq0, paddingSelectedDivisor_log Q hQ b]
    linarith [hb.2]

lemma reciprocal_padding_eligible_probability (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L))
    (d : ℕ) (hd : 0 < d) (hdL : Real.log d ≤ 2 * L) :
    (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw Q).probability
      (fun b => PaddingPairEligible L η d (paddingSelectedDivisor Q b)) := by
  apply hhalf.trans
  apply FiniteLaw.average_mono
  intro b
  by_cases hb : booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L
  · have he := padding_pair_eligible_of_retained Q hQ hη d hd hdL b hb
    simp only [ite_eq_left hb, ite_eq_left he, le_refl]
  · simp only [ite_eq_right hb]
    split_ifs <;> norm_num

theorem ModFiveThetaInput.eventually_padding_bin_probability (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ η : ℝ, 0 < η → ∀ d : ℕ,
      0 < d → Real.log d ≤ 2 * L →
      (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw (paddingPrimeSupply E L)).probability
        (fun b => PaddingPairEligible L η d
          (paddingSelectedDivisor (paddingPrimeSupply E L) b)) := by
  filter_upwards [hP.eventually_retained_padding_probability E] with L hL
  intro η hη d hd hdL
  exact reciprocal_padding_eligible_probability _ (fun _ hp => paddingPrimeSupply_prime hp)
    hη hL d hd hdL

end TwoPointCorrelations
end MBoundsPaddingBinCoverage

section MBoundsPaddingBinMassTotal
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def paddingPairHarmonicMass (Q : Finset ℕ) (L η : ℝ) (d : ℕ) : ℝ :=
  ∑ q ∈ retainedPrimeDivisors Q,
    if PaddingPairEligible L η d q then
      (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0

noncomputable def totalPaddingBinMass (D Q : Finset ℕ) (L η : ℝ) : ℝ :=
  ∑ j ∈ paddingBinIndices L η, ∑ d ∈ D, ∑ q ∈ retainedPrimeDivisors Q,
    if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
        (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
    then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0

lemma padding_bin_weight_sum (L η : ℝ) (d q : ℕ) (hη : 0 < η) :
    (∑ j ∈ paddingBinIndices L η,
      if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
          Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0) =
      if PaddingPairEligible L η d q then
        (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0 := by
  have hi (j : ℤ) :
      ((j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η) ↔
        paddingBin η 0 (Real.log (d * q : ℕ)) = j := by
    simpa only [add_zero] using
      (paddingBin_eq_iff η 0 (Real.log (d * q : ℕ)) j hη).symm
  simp only [hi, PaddingPairEligible]
  by_cases hc : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L
  · simp [hc]
  · simp [hc]

lemma totalPaddingBinMass_eq (D Q : Finset ℕ) (L η : ℝ) (hη : 0 < η) :
    totalPaddingBinMass D Q L η = ∑ d ∈ D, paddingPairHarmonicMass Q L η d := by
  unfold totalPaddingBinMass paddingPairHarmonicMass
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  exact padding_bin_weight_sum L η d q hη

lemma paddingPairHarmonicMass_probability (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (L η : ℝ) (d : ℕ) :
    paddingPairHarmonicMass Q L η d =
      (paddingTiltNormalizer Q / d) * (reciprocalPaddingLaw Q).probability
        (fun b => PaddingPairEligible L η d (paddingSelectedDivisor Q b)) := by
  let T : ℝ := ∑ q ∈ retainedPrimeDivisors Q,
    ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
      (if PaddingPairEligible L η d q then 1 else 0)
  have hP := reciprocal_padding_average Q hQ
    (fun q => if PaddingPairEligible L η d q then 1 else 0)
  change (reciprocalPaddingLaw Q).probability
    (fun b => PaddingPairEligible L η d (paddingSelectedDivisor Q b)) =
      (paddingTiltNormalizer Q)⁻¹ * T at hP
  have he : paddingPairHarmonicMass Q L η d = (1 / (d : ℝ)) * T := by
    unfold paddingPairHarmonicMass T
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    by_cases h : PaddingPairEligible L η d q
    · simp only [ite_eq_left h, mul_one, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [ite_eq_right h, mul_zero]
  rw [he, hP]
  have hS := paddingTiltNormalizer_pos Q
  simp only [div_eq_mul_inv, one_mul]
  symm
  calc
    _ = (paddingTiltNormalizer Q * (paddingTiltNormalizer Q)⁻¹) *
        ((d : ℝ)⁻¹ * T) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hS.ne', one_mul]

lemma paddingPairHarmonicMass_bounds (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L))
    (d : ℕ) (hd : 0 < d) (hdL : Real.log d ≤ 2 * L) :
    (paddingTiltNormalizer Q / d) * (1 / 2) ≤ paddingPairHarmonicMass Q L η d ∧
      paddingPairHarmonicMass Q L η d ≤ paddingTiltNormalizer Q / d := by
  rw [paddingPairHarmonicMass_probability Q hQ]
  have hfactor : 0 ≤ paddingTiltNormalizer Q / (d : ℝ) :=
    div_nonneg (paddingTiltNormalizer_pos Q).le (Nat.cast_nonneg d)
  constructor
  · exact mul_le_mul_of_nonneg_left
      (reciprocal_padding_eligible_probability Q hQ hη hhalf d hd hdL) hfactor
  · exact (mul_le_mul_of_nonneg_left
      ((reciprocalPaddingLaw Q).probability_le_one _) hfactor).trans_eq (mul_one _)

theorem totalPaddingBinMass_bounds (D Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (reciprocalPaddingLaw Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L))
    (hD : ∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) :
    (1 / 2 : ℝ) * paddingTiltNormalizer Q * (∑ d ∈ D, 1 / (d : ℝ)) ≤
        totalPaddingBinMass D Q L η ∧
      totalPaddingBinMass D Q L η ≤
        paddingTiltNormalizer Q * (∑ d ∈ D, 1 / (d : ℝ)) := by
  rw [totalPaddingBinMass_eq D Q L η hη]
  have hl : (1 / 2 : ℝ) * paddingTiltNormalizer Q * (∑ d ∈ D, 1 / (d : ℝ)) =
      ∑ d ∈ D, (paddingTiltNormalizer Q / d) * (1 / 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  have hu : paddingTiltNormalizer Q * (∑ d ∈ D, 1 / (d : ℝ)) =
      ∑ d ∈ D, paddingTiltNormalizer Q / d := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [hl, hu]
  constructor
  · exact sum_le_sum fun d hd =>
      (paddingPairHarmonicMass_bounds Q hQ hη hhalf d (hD d hd).1 (hD d hd).2).1
  · exact sum_le_sum fun d hd =>
      (paddingPairHarmonicMass_bounds Q hQ hη hhalf d (hD d hd).1 (hD d hd).2).2

theorem ModFiveThetaInput.eventually_totalPaddingBinMass (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : Finset ℕ) (η : ℝ), 0 < η →
      (∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) →
      (1 / 2 : ℝ) * paddingTiltNormalizer (paddingPrimeSupply E L) *
          (∑ d ∈ D, 1 / (d : ℝ)) ≤ totalPaddingBinMass D (paddingPrimeSupply E L) L η ∧
        totalPaddingBinMass D (paddingPrimeSupply E L) L η ≤
          paddingTiltNormalizer (paddingPrimeSupply E L) * (∑ d ∈ D, 1 / (d : ℝ)) := by
  filter_upwards [hP.eventually_retained_padding_probability E] with L hL
  intro D η hη hD
  exact totalPaddingBinMass_bounds D _ (fun _ hp => paddingPrimeSupply_prime hp) hη hL hD

end TwoPointCorrelations
end MBoundsPaddingBinMassTotal

section MBoundsResidueWordDependence
namespace TwoPointCorrelations

open Finset
open scoped Classical

def AttachedResiduePositiveWord {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))

lemma divisor_prime_in_word_support (w : List SignedStep) (p : ℕ) (hp : p.Prime)
    (hsq : ∀ t ∈ w, Squarefree t.tuple) (hpad : ∀ t ∈ w, ¬p ∣ t.padding)
    (k : Fin w.length) (hk : p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
    p ∈ wordPrimeSupport w := by
  have ht : w.get k ∈ w := List.get_mem w k
  have hd := (Nat.mem_primeFactors.mp hk).2.1
  have hdt : p ∣ (w.get k).tuple := (hp.dvd_mul.mp hd).resolve_left (hpad _ ht)
  exact (mem_wordPrimeSupport p w).mpr
    ⟨w.get k, ht, Nat.mem_primeFactors.mpr ⟨hp, hdt, (hsq _ ht).ne_zero⟩⟩

lemma attached_residue_test_depends {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ι → ℕ) (h B : ℕ) (w : List SignedStep) (attachment : ℤ)
    (hsq : ∀ t ∈ w, Squarefree t.tuple)
    (hprime : ∀ i ∈ S, (p i).Prime) (hpad : ∀ i ∈ S, ∀ t ∈ w, ¬p i ∣ t.padding)
    (outside : {i // i ∉ S} → Fin B) :
    DependsOn (wordCoordinateSupport (fun i : S => p i) w)
      (fun z : S → Fin B => decide (AttachedResiduePositiveWord p h w attachment B
        (joinCoordinates S z outside))) := by
  intro z z' hzz
  apply decide_eq_decide.mpr
  have he (k : Fin w.length) (i : ι)
      (hi : p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
      joinCoordinates S z outside i = joinCoordinates S z' outside i := by
    by_cases his : i ∈ S
    · have hpw := divisor_prime_in_word_support w (p i) (hprime i his) hsq (hpad i his) k hi
      have hz := hzz ⟨i, his⟩ (mem_filter.mpr ⟨mem_univ _, hpw⟩)
      simpa only [joinCoordinates, his, dite_true] using hz
    · simp only [joinCoordinates, his, dite_false]
  constructor
  · intro hz k i hi
    rw [← he k i hi]
    exact hz k i hi
  · intro hz k i hi
    rw [he k i hi]
    exact hz k i hi

end TwoPointCorrelations
end MBoundsResidueWordDependence

section MWalksAttachedResidueLift
namespace TwoPointCorrelations

open scoped Classical

theorem attached_residue_words_common_origin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x : ι → Fin B) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ)
    (hsq : ∀ j t, t ∈ word j → Squarefree (t.padding * t.tuple))
    (hcover : ∀ j q, q ∈ wordDivisorPrimeSupport (word j) → ∃ i, p i = q)
    (htest : ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B x) :
    ∃ origin : ℤ, ∀ j, PositiveWord h (origin + attachment j) (word j) := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let r (i : ι) : ZMod (p i) := ((x i).val : ZMod (p i))
  obtain ⟨origin, horigin⟩ := exists_common_integer_residue p hcop r
  refine ⟨origin, ?_⟩
  intro j
  let rj (i : ι) : ZMod (p i) := r i + (attachment j : ZMod (p i))
  have hj : ∀ i, ((origin + attachment j : ℤ) : ZMod (p i)) = rj i := by
    intro i
    simp only [Int.cast_add, horigin, rj]
  apply (residuePositiveWord_iff p h (word j) rj (origin + attachment j)
    hj (hsq j) (hcover j)).mp
  intro k i hi
  have ht := htest j k i hi
  change r i = -((attachment j + wordDisplacement h ((word j).take k.val) : ℤ) : ZMod (p i)) at ht
  rw [Int.cast_add] at ht
  change r i + (attachment j : ZMod (p i)) = _
  rw [ht]
  ring

end TwoPointCorrelations
end MWalksAttachedResidueLift

section MWalksProhibitedCircuitBounds
namespace TwoPointCorrelations

theorem prohibitedCircuit_size_quadratic (pairs : Finset (ℕ × ℕ)) (h s M : ℕ) (L : ℝ)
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

theorem prohibitedCircuit_size_scale (pairs : Finset (ℕ × ℕ)) (h s M : ℕ) (L : ℝ)
    (hL : 110 ≤ L) (hs : (s : ℝ) ≤ L) (hM : (M : ℝ) ≤ L ^ (2 : ℕ))
    (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((prohibitedCircuit pairs h s).size : ℝ) ≤ Real.exp (L ^ (3 : ℕ)) := by
  apply (prohibitedCircuit_size_quadratic pairs h s M L hL hs hM hpairs hcap).trans
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show 0 ≤ L - 104 by linarith) (sq_nonneg L)]

end TwoPointCorrelations
end MWalksProhibitedCircuitBounds

section MWalksRankDecay
namespace TwoPointCorrelations

open Filter

lemma sqrt_pow_le_exp (β u : ℝ) (r : ℕ) (hβ : 0 ≤ β) (hbound : β ≤ Real.exp u) :
    Real.sqrt (β ^ r) ≤ Real.exp (u * r / 2) := by
  calc
    _ ≤ Real.sqrt ((Real.exp u) ^ r) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hβ hbound r)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_half]; congr 1; ring

lemma reciprocal_rank_base_le (V H T D : ℝ) (M : ℕ)
    (hV : 1 ≤ V) (hH : Real.exp T ≤ H)
    (hM : 1 + (Nat.log 2 M : ℝ) ≤ Real.exp D) :
    (V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ)) ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos T).trans_le hH
  have hVH : Real.exp T ≤ V * H := by
    exact hH.trans (by nlinarith)
  have hi : (V * H)⁻¹ ≤ Real.exp (-T) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos T) hVH
  calc
    _ ≤ Real.exp (-T) * Real.exp D :=
      mul_le_mul hi hM (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma natLog_le_linear (M : ℕ) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hM : (M : ℝ) ≤ Real.exp (A * L)) :
    (Nat.log 2 M : ℝ) ≤ A * L / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hzero : M = 0
  · simp only [hzero, Nat.log_zero_right, Nat.cast_zero]
    positivity
  have hMp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hlog := Real.log_le_log hMp hM
  rw [Real.log_exp] at hlog
  apply (Real.natLog_le_logb M 2).trans
  exact div_le_div_of_nonneg_right hlog hlog2.le

lemma eventually_rank_log_budget (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ Real.exp (A * L) →
      1 + (Nat.log 2 M : ℝ) ≤ Real.exp (2 * Real.log L) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (1 + A / Real.log 2)] with L hL hlarge
  intro M hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := natLog_le_linear M A L hA (by linarith) hM
  have heq : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add,
      Real.exp_log (by linarith : 0 < L)]
    ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ L by linarith)
  have hA' : 0 ≤ A / Real.log 2 := div_nonneg hA hlog2.le
  have hlog' : (Nat.log 2 M : ℝ) ≤ (A / Real.log 2) * L := by
    convert hlog using 1; ring
  nlinarith

lemma eventually_column_minor_size_exp (h : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ R Q D B : ℕ,
      (R : ℝ) ≤ 2 * L → (Q : ℝ) ≤ Real.exp (100 * L + 1) →
      (D : ℝ) ≤ Real.exp (2 * L) → (B : ℝ) ≤ Real.exp L →
      ((2 * R * (h * Q * D) * B : ℕ) : ℝ) ≤ Real.exp (105 * L) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * h * Real.exp 1)] with L hL hlarge
  intro R Q D B hR hQ hD hB
  have hconst : 4 * h * Real.exp 1 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  have hlinear : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ 2 * (2 * L) * ((h : ℝ) * Real.exp (100 * L + 1) * Real.exp (2 * L)) * Real.exp L := by
      push_cast
      gcongr
    _ = (4 * h * Real.exp 1) * L *
        (Real.exp (100 * L) * Real.exp (2 * L) * Real.exp L) := by
      rw [Real.exp_add]
      ring
    _ = (4 * h * Real.exp 1) * L * Real.exp (103 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp L * Real.exp L * Real.exp (103 * L) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma eventually_crude_cost_small (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (3 / 200 : ℝ)) (by norm_num)).bound
      (show 0 < (1 / 8 : ℝ) / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hh
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hscaled : C * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (3 / 200 : ℝ) := by
    calc
      _ ≤ (C + 1) * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (C + 1) * (((1 / 8 : ℝ) / (C + 1)) * L ^ (3 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [(show C + 1 ≠ 0 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hscaled hLp.le
  have hp : L ^ (203 / 200 : ℝ) = L ^ (3 / 200 : ℝ) * L := by
    calc
      _ = L ^ ((3 / 200 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]
  rw [hp]
  nlinarith

lemma eventually_rank_floor_bounds :
    ∀ᶠ L : ℝ in atTop,
      L ^ (1 / 50 : ℝ) / 2 ≤ (⌊L ^ (1 / 50 : ℝ)⌋₊ : ℝ) ∧
        (⌊L ^ (1 / 50 : ℝ)⌋₊ : ℝ) ≤ L := by
  have hr := (tendsto_rpow_atTop (show 0 < (1 / 50 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, hr] with L hL hr
  have hpos : 0 ≤ L ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hfloor := Nat.lt_floor_add_one (L ^ (1 / 50 : ℝ))
  constructor
  · linarith
  · exact (Nat.floor_le hpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 50 : ℝ) ≤ 1 by norm_num))

theorem eventually_high_rank_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ,
      L ^ (1 / 50 : ℝ) / 2 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (C * L * (Real.log L) ^ 2) *
        Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_crude_cost_small (2 * C) (by positivity)] with L hL hlog hsmall
  intro r hrlo hrhi
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp : L ^ (1 / 50 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hnegative := mul_le_mul_of_nonneg_right hrlo
    (show 0 ≤ L ^ (199 / 200 : ℝ) by positivity)
  have hpositive := mul_le_mul_of_nonneg_left hrhi (show 0 ≤ C * Real.log L by positivity)
  have hlog : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hover := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C * L by positivity)
  have hpositive' : C * Real.log L * r ≤ C * L * (Real.log L) ^ 2 := by
    calc
      _ ≤ C * Real.log L * L := hpositive
      _ = C * L * Real.log L := by ring
      _ ≤ _ := hover
  calc
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        Real.exp ((C * Real.log L - L ^ (199 / 200 : ℝ)) * r / 2) :=
      mul_le_mul_of_nonneg_left (sqrt_pow_le_exp _ _ r (by positivity) le_rfl) (by positivity)
    _ = Real.exp (C * L * (Real.log L) ^ 2 +
        (C * Real.log L - L ^ (199 / 200 : ℝ)) * r / 2) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [div_mul_eq_mul_div, hp] at hnegative
      nlinarith [Real.rpow_nonneg hLp.le (203 / 200 : ℝ)]

theorem eventually_high_rank_total (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r M : ℕ) (V H cost total : ℝ),
      L ^ (1 / 50 : ℝ) / 2 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      1 ≤ V → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      1 + (Nat.log 2 M : ℝ) ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * Real.sqrt (((V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ))) ^ r) →
      total ≤ Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_high_rank_decay C hC] with L hL
  intro r M V H cost total hrlo hrhi hV hH hM hcost hcost' htotal
  have hbase := reciprocal_rank_base_le V H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) M hV hH hM
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hs : Real.sqrt (((V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ))) ^ r) ≤
      Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hbase r)
  apply htotal.trans
  calc
    _ ≤ cost * Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
      mul_le_mul_of_nonneg_left hs hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
      mul_le_mul_of_nonneg_right hcost' (Real.sqrt_nonneg _)
    _ ≤ _ := hL r hrlo hrhi

end TwoPointCorrelations
end MWalksRankDecay

section MBoundsBadEventDecay
namespace TwoPointCorrelations

open Filter

lemma eventually_short_word_cost (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      C * L ^ (1 / 10 : ℝ) * (Real.log L) ^ 2 ≤
        (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (179 / 200 : ℝ)) (by norm_num)).bound
      (show 0 < (1 / 2 : ℝ) / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hh
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hs : C * (Real.log L) ^ 2 ≤ (1 / 2 : ℝ) * L ^ (179 / 200 : ℝ) := by
    calc
      _ ≤ (C + 1) * (Real.log L) ^ 2 := by nlinarith [sq_nonneg (Real.log L)]
      _ ≤ (C + 1) * (((1 / 2 : ℝ) / (C + 1)) * L ^ (179 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [show C + 1 ≠ 0 by linarith]
  have ht := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hLp.le (1 / 10 : ℝ))
  have he : L ^ (179 / 200 : ℝ) * L ^ (1 / 10 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  nlinarith

theorem eventually_bad_event_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : ℕ) (H B cost total : ℝ),
      (s : ℝ) ≤ L ^ (1 / 10 : ℝ) → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      1 ≤ B → B ≤ Real.exp L →
      cost ≤ Real.exp (C * s * (Real.log L) ^ 2) →
      total ≤ cost * (H⁻¹ + (1 + Real.log B) / H) →
      total ≤ Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_short_word_cost (C + 2) (by positivity)] with L hL hlog hshort
  intro s H B cost total hs hH hB hBupper hcost htotal
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hBp : 0 < B := by linarith
  have hlogB : Real.log B ≤ L := by
    have hh := Real.log_le_log hBp hBupper
    simpa only [Real.log_exp] using hh
  have hlogBpos : 0 ≤ Real.log B := Real.log_nonneg hB
  have hinv : H⁻¹ ≤ Real.exp (-L ^ (199 / 200 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hH
  have hpoly : 2 + Real.log B ≤ Real.exp (2 * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hLp] using Real.exp_nat_mul (Real.log L) 2
    rw [he]
    nlinarith
  have hbase : H⁻¹ + (1 + Real.log B) / H ≤
      Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) := by
    calc
      _ = (2 + Real.log B) * H⁻¹ := by ring
      _ ≤ Real.exp (2 * Real.log L) * Real.exp (-L ^ (199 / 200 : ℝ)) :=
        mul_le_mul hpoly hinv (inv_nonneg.mpr hHp.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; rfl
  have hone : 1 ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hexp : C * s * (Real.log L) ^ 2 + 2 * Real.log L ≤
      (C + 2) * L ^ (1 / 10 : ℝ) * (Real.log L) ^ 2 := by
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hC) (sq_nonneg (Real.log L))
    have hlog2 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) (sq_nonneg (Real.log L))]
  calc
    total ≤ Real.exp (C * s * (Real.log L) ^ 2) *
        (H⁻¹ + (1 + Real.log B) / H) :=
      htotal.trans (mul_le_mul_of_nonneg_right hcost (by positivity))
    _ ≤ Real.exp (C * s * (Real.log L) ^ 2) *
        Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
    _ = Real.exp (C * s * (Real.log L) ^ 2 + 2 * Real.log L - L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith

end TwoPointCorrelations
end MBoundsBadEventDecay

end DyadicChowlaOai007
