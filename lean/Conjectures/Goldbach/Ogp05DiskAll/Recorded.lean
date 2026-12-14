import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Decay
import Conjectures.Goldbach.Ogp00ElliottAll.Trace24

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

section MWalksWitnessRelabel

open scoped Classical

theorem NumericalWitnessEvent.relabel {n : ℕ} {ι κ : Type*}
    {main : List SignedStep} {word : Fin n → List SignedStep}
    {p : ι → G} {h : G} {s J : ℕ} {supply : G → G → Prop}
    (he : NumericalWitnessEvent main word p h s J supply)
    (q : κ → G) (hq : Function.Injective q) (hprime : ∀ j, IsPrimaryPrime (q j))
    (hcover : ∀ i r, r ∈ wordPrimeSupport (word i) → ∃ j, q j = r) :
    NumericalWitnessEvent main word q h s J supply := by
  obtain ⟨mark, attachment, position, horder, hbound, _hp, _hprime,
    hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, origin, hpositive⟩ := he
  have hex (i : Fin n) : ∃ j, q j = p (mark i) := hcover i _ (hmark i)
  choose mark' hmark' using hex
  refine ⟨mark', attachment, position, horder, hbound, hq, hprime,
    hminimal, hsq, hcard, hsupport, ?_, ?_, ?_, origin, hpositive⟩
  · intro i
    rw [hmark' i]
    exact hmark i
  · intro i j hji
    rw [hmark' i]
    exact hprivate i j hji
  · intro i v hv
    rw [hmark' i] at hv
    exact hmain i v hv

end MWalksWitnessRelabel

section MBoundsNumericalWitnessEncoding

open Finset
open scoped Classical

lemma LabeledPrimeWord.realizes_support_covered {ι : Type*} [DecidableEq ι]
    (w : LabeledPrimeWord ι) (value : ι → G) (hw : w.Realizes value)
    (hprime : ∀ i, IsPrimaryPrime (value i)) (r : G) (hr : r ∈ wordPrimeSupport w.word) :
    ∃ i, value i = r := by
  obtain ⟨t, ht, hr⟩ := (mem_wordPrimeSupport r w.word).mp hr
  obtain ⟨k, hk⟩ := List.get_of_mem ht
  have hpr := (mem_primeFactors.mp hr).1
  have hdvd := (mem_primeFactors.mp hr).2.1
  have htup : (∏ i ∈ w.labels k, value i) = t.tuple := (hw k).trans (congrArg SignedStep.tuple hk)
  rw [← htup] at hdvd
  obtain ⟨i, _, hi⟩ := (hpr.2.dvd_finsetProd_iff value).mp hdvd
  exact ⟨i, ((prime_dvd_prime_iff_eq hpr (hprime i)).mp hi).symm⟩

lemma wordPrimeSupport_mono {v w : List SignedStep}
    (hvw : ∀ t ∈ v, t ∈ w) : wordPrimeSupport v ⊆ wordPrimeSupport w := by
  intro p hp
  obtain ⟨t, ht, hpt⟩ := (mem_wordPrimeSupport p v).mp hp
  exact (mem_wordPrimeSupport p w).mpr ⟨t, hvw t ht, hpt⟩

lemma PrimeWordEncoding.tuple_support_covered {R T : ℕ} {P Q : Finset G}
    (e : PrimeWordEncoding R T P Q) (hc : e.2.1.KindConsistent)
    (hi : e.2.1.RowInjective) (hP : ∀ p ∈ P, IsPrimaryPrime p)
    (r : G) (hr : r ∈ wordPrimeSupport e.decode) :
    ∃ z, (e.2.2.1 z).val = r := by
  let a := fun z => (e.2.2.1 z).val
  let b := fun z => (e.2.2.2 z).val
  have he := e.2.1.labeledWord_resample hc hi a b
  apply ((e.2.1.labeledWord b).resample a).realizes_support_covered a
    ((e.2.1.labeledWord b).resample_realizes a) (fun z => hP _ (e.2.2.1 z).property) r
  rw [he]
  exact hr

theorem PrimeWordEncoding.covers_witnesses {R T n : ℕ} {P Q : Finset G}
    (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Canonical (w i).tuple) (hq : ∀ i, Canonical (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (hprime : ∀ p ∈ P, IsPrimaryPrime p)
    (mainLength : ℕ) (start len : Fin n → ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop)
    {ι : Type*} (p : ι → G)
    (hnum : NumericalWitnessEvent ((List.ofFn w).take mainLength)
      (fun i => ((List.ofFn w).drop (start i)).take (len i)) p h s J supply) :
    ∃ e : PrimeWordEncoding R T P Q, e.Witnesses n mainLength start len h s J supply ∧
      e.decode = List.ofFn w ∧
      e.weight = ∏ q ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm q : ℝ)⁻¹ := by
  obtain ⟨e, he, hc, hi, hinj, hweight⟩ := covers w hT ht hq hP hQ hd
  have hnum' : NumericalWitnessEvent (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i)) p h s J supply := by
    simpa only [he] using hnum
  have hcover (i : Fin n) (r : G)
      (hr : r ∈ wordPrimeSupport ((e.decode.drop (start i)).take (len i))) :
      ∃ z, (e.2.2.1 z).val = r := by
    apply e.tuple_support_covered hc hi hprime r
    apply wordPrimeSupport_mono (fun t ht => List.mem_of_mem_drop (List.mem_of_mem_take ht)) hr
  exact ⟨e, ⟨hc, hi, hnum'.relabel _ hinj (fun z => hprime _ (e.2.2.1 z).property) hcover⟩,
    he, hweight⟩

end MBoundsNumericalWitnessEncoding

section MBoundsRecordedWitnessSegments

open scoped Classical

def recordedWitnessWord {n : ℕ} (main : List SignedStep) (word : Fin n → List SignedStep) :
    List SignedStep := main ++ (List.ofFn word).flatten

theorem recorded_witness_segments {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    ∃ d : WitnessSegmentation n (recordedWitnessWord main word).length,
      (recordedWitnessWord main word).take d.1.val = main ∧
      ∀ i, ((recordedWitnessWord main word).drop (d.2.1 i).val).take (d.2.2 i).val = word i := by
  let v := recordedWitnessWord main word
  have hmain : main.length ≤ v.length := by simp [v, recordedWitnessWord]
  have hseg (i : Fin n) : ∃ start len : Fin (v.length + 1),
      (v.drop start.val).take len.val = word i := by
    obtain ⟨before, after, he⟩ := List.mem_iff_append.mp
      (List.mem_ofFn.mpr ⟨i, rfl⟩ : word i ∈ List.ofFn word)
    let preword := main ++ before.flatten
    have hv : v = preword ++ (word i ++ after.flatten) := by
      simp only [v, recordedWitnessWord, he, List.flatten_append, List.flatten_cons,
        preword, List.append_assoc]
    have hs : preword.length ≤ v.length := by rw [hv]; simp
    have hl : (word i).length ≤ v.length := by rw [hv]; simp; omega
    refine ⟨⟨preword.length, by omega⟩, ⟨(word i).length, by omega⟩, ?_⟩
    change (v.drop preword.length).take (word i).length = word i
    rw [hv, List.drop_left, List.take_left]
  choose start len hsegments using hseg
  refine ⟨(⟨main.length, Nat.lt_succ_of_le hmain⟩, start, len), ?_, hsegments⟩
  exact List.take_left

end MBoundsRecordedWitnessSegments

section MWalksAttachedWitnessCatalog

open Finset Filter
open scoped Classical

abbrev WitnessRecord (n R : ℕ) :=
  WitnessSegmentation n R × (Fin n → Fin (R + 1))

lemma witnessAttachment_cost (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Fin n → Fin (R + 1)) : ℝ) ≤
      Real.exp (8 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = ((R : ℝ) + 1) ^ n := by simp
    _ ≤ (L ^ (2 : ℕ)) ^ n := pow_le_pow_left₀ (by positivity) hR n
    _ = Real.exp ((n : ℝ) * (2 * Real.log L)) := by rw [Real.exp_nat_mul, he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * Real.log L by positivity)
      have hm' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * L by positivity)
      nlinarith

lemma witnessRecord_cost (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (WitnessRecord n R) : ℝ) ≤
      Real.exp (26 * L * (Real.log L) ^ 2) := by
  change (Fintype.card (WitnessSegmentation n R × (Fin n → Fin (R + 1))) : ℝ) ≤ _
  rw [Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ Real.exp (18 * L * (Real.log L) ^ 2) *
        Real.exp (8 * L * (Real.log L) ^ 2) :=
      mul_le_mul (witnessSegmentation_cost n R L hL hlog hn hR)
        (witnessAttachment_cost n R L hL hlog hn hR) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem recorded_witness_record {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (attachment : Fin n → ℕ)
    (hattachment : ∀ i, attachment i ≤ main.length) :
    ∃ d : WitnessRecord n (recordedWitnessWord main word).length,
      (recordedWitnessWord main word).take d.1.1.val = main ∧
      (∀ i, ((recordedWitnessWord main word).drop (d.1.2.1 i).val).take
        (d.1.2.2 i).val = word i) ∧ ∀ i, (d.2 i).val = attachment i := by
  obtain ⟨d, hd, hw⟩ := recorded_witness_segments main word
  have hmain : main.length ≤ (recordedWitnessWord main word).length := by
    simp [recordedWitnessWord]
  exact ⟨(d, fun i => ⟨attachment i, Nat.lt_succ_of_le ((hattachment i).trans hmain)⟩),
    hd, hw, fun _ => rfl⟩

theorem eventually_attached_witness_decay (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (R T n K M : ℕ) (h : G) (s J H B : ℕ)
      (P Q : Finset G) (supply : G → G → Prop) (W : ℝ),
      1 ≤ R → (R : ℝ) ≤ 4 * L → R ≤ M →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      T ≤ M + 1 → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, IsPrimaryPrime p) → 1 ≤ primeHarmonicMass P →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ gnorm p) → (∀ p ∈ P, gnorm p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ d : WitnessRecord n R, W * (∑ e : PrimeWordEncoding R T P Q,
        if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply then e.weight else 0)) ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_encoded_witness_decay C (Cw + 26) hC (by positivity)]
      with L hL hlog hdecay
  intro R T n K M h s J H B P Q supply W
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  let W' := W * (Fintype.card (WitnessRecord n R) : ℝ)
  have hW' : W' ≤ Real.exp ((Cw + 26) * L * (Real.log L) ^ 2) := by
    calc
      W' ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (26 * L * (Real.log L) ^ 2) :=
        mul_le_mul hWup (witnessRecord_cost n R L hL hlog hn hRp)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply sum_le_of_card_mul_le
  intro d
  have hb := hdecay R T n K M d.1.1.val h s J H B
    (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val) P Q supply W'
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH (by dsimp [W']; positivity) hW'
  dsimp only [W'] at hb
  rw [mul_assoc, mul_left_comm W (Fintype.card (WitnessRecord n R) : ℝ)] at hb
  exact hb

end MWalksAttachedWitnessCatalog

section MBoundsActualWitnessRecord

open Finset
open scoped Classical

theorem actual_witness_has_encoded_record {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℕ) (hatt : ∀ i, attachment i ≤ main.length)
    (P Q : Finset G) (T : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop) (p : ι → G)
    (hnum : NumericalWitnessEvent main word p h s J supply)
    (hT : Fintype.card (ActualPrimeSlot (recordedWitnessWord main word).get) ≤ T)
    (ht : ∀ t ∈ recordedWitnessWord main word, Canonical t.tuple)
    (hq : ∀ t ∈ recordedWitnessWord main word, Canonical t.padding)
    (hP : ∀ t ∈ recordedWitnessWord main word, t.tuple.primeFactors ⊆ P)
    (hQ : ∀ t ∈ recordedWitnessWord main word, t.padding.primeFactors ⊆ Q)
    (hd : ∀ t ∈ recordedWitnessWord main word, ∀ u ∈ recordedWitnessWord main word,
      Disjoint t.tuple.primeFactors u.padding.primeFactors)
    (hprime : ∀ p ∈ P, IsPrimaryPrime p) :
    ∃ d : WitnessRecord n (recordedWitnessWord main word).length,
      ∃ e : PrimeWordEncoding (recordedWitnessWord main word).length T P Q,
        e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply ∧
        e.decode = recordedWitnessWord main word ∧
        e.decode.take d.1.1.val = main ∧
        (∀ i, (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val = word i) ∧
        (∀ i, (d.2 i).val = attachment i) ∧
        e.weight = ∏ q ∈ wordDivisorPrimeSupport e.decode, (gnorm q : ℝ)⁻¹ := by
  let v := recordedWitnessWord main word
  obtain ⟨d, hdmain, hdword, hdatt⟩ := recorded_witness_record main word attachment hatt
  have hnum' : NumericalWitnessEvent ((List.ofFn v.get).take d.1.1.val)
      (fun i => ((List.ofFn v.get).drop (d.1.2.1 i).val).take (d.1.2.2 i).val)
      p h s J supply := by
    simpa only [List.ofFn_get, v, hdmain, hdword] using hnum
  obtain ⟨e, he, hdecode, hweight⟩ := PrimeWordEncoding.covers_witnesses v.get hT
    (fun i => ht _ (List.get_mem v i)) (fun i => hq _ (List.get_mem v i))
    (fun i => hP _ (List.get_mem v i)) (fun i => hQ _ (List.get_mem v i))
    (fun i j => hd _ (List.get_mem v i) _ (List.get_mem v j)) hprime
    d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
    h s J supply p hnum'
  rw [List.ofFn_get] at hdecode hweight
  refine ⟨d, e, he, hdecode, ?_, ?_, hdatt, ?_⟩
  · simpa only [hdecode] using hdmain
  · intro i
    simpa only [hdecode] using hdword i
  · simpa only [hdecode] using hweight

end MBoundsActualWitnessRecord

section MBoundsBoundedWitnessDecay

open Finset Filter
open scoped Classical

lemma PrimeWordEncoding.Witnesses.length_pos {R T n mainLength : ℕ} {h : G} {s J : ℕ}
    {P Q : Finset G} {start len : Fin n → ℕ} {supply : G → G → Prop}
    {e : PrimeWordEncoding R T P Q}
    (he : e.Witnesses n mainLength start len h s J supply) (hn : 0 < n) : 0 < R := by
  obtain ⟨_, _, _, _, _, _, _, hminimal, _⟩ := he.2.2
  have hl := (hminimal ⟨0, hn⟩).1.1
  have ht := List.length_take_le' (len ⟨0, hn⟩) (e.decode.drop (start ⟨0, hn⟩))
  have hd : (e.decode.drop (start ⟨0, hn⟩)).length ≤ e.decode.length := by
    rw [List.length_drop]
    exact Nat.sub_le _ _
  have heLen : e.decode.length = R := e.2.1.numericalWord_length _
  have hR : 3 ≤ R := hl.trans (ht.trans (hd.trans_eq heLen))
  omega

lemma witnessLengthRecord_cost (D : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hD : (D : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Fin (D + 1)) : ℝ) ≤ Real.exp (2 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = (D : ℝ) + 1 := by simp
    _ ≤ L ^ (2 : ℕ) := hD
    _ = Real.exp (2 * Real.log L) := he.symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log L))
      nlinarith

theorem eventually_bounded_witness_decay (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (D n K M : ℕ) (h : G) (s J H B : ℕ) (slots : ℕ → ℕ)
      (P Q : Finset G) (supply : G → G → Prop) (W : ℝ),
      (D : ℝ) ≤ 4 * L → D ≤ M →
      (∀ R ≤ D, (slots R : ℝ) ≤ C * R * Real.log L) →
      (∀ R ≤ D, (slots R : ℝ) + 1 ≤ L ^ (2 : ℕ)) →
      (D : ℝ) + 1 ≤ L ^ (2 : ℕ) → (∀ R ≤ D, slots R ≤ M + 1) →
      0 < n → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, IsPrimaryPrime p) → 1 ≤ primeHarmonicMass P →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ gnorm p) → (∀ p ∈ P, gnorm p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        W * (∑ e : PrimeWordEncoding R.val (slots R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0)) ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_attached_witness_decay C (Cw + 2) hC (by positivity)]
      with L hL hlog hdecay
  intro D n K M h s J H B slots P Q supply W
    hD hDM hslots hslotpoly hDp hslotM hn hnM hnL hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  let W' := W * (Fintype.card (Fin (D + 1)) : ℝ)
  have hW' : W' ≤ Real.exp ((Cw + 2) * L * (Real.log L) ^ 2) := by
    calc
      W' ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (2 * L * (Real.log L) ^ 2) :=
        mul_le_mul hWup (witnessLengthRecord_cost D L hL hlog hDp)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply sum_le_of_card_mul_le
  intro r
  have hrD : r.val ≤ D := by omega
  by_cases hr : 0 < r.val
  · have hrL : (r.val : ℝ) ≤ 4 * L :=
      (by exact_mod_cast hrD : (r.val : ℝ) ≤ D).trans hD
    have hrp : (r.val : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
      have hh : (r.val : ℝ) ≤ D := by exact_mod_cast hrD
      linarith
    have hb := hdecay r.val (slots r.val) n K M h s J H B P Q supply W'
      hr hrL (hrD.trans hDM) (hslots _ hrD) (hslotpoly _ hrD) hrp
      (hslotM _ hrD) hnM hnL hM hsize hKlo hKhi hP hV hPup hQup
      hB hBexp hlo hhi hH (by dsimp [W']; positivity) hW'
    calc
      _ = ∑ d : WitnessRecord n r.val, W' *
          (∑ e : PrimeWordEncoding r.val (slots r.val) P Q,
            if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
                (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        dsimp only [W']
        ring
      _ ≤ _ := hb
  · have he (d : WitnessRecord n r.val) (e : PrimeWordEncoding r.val (slots r.val) P Q) :
        ¬e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
          (fun i => (d.1.2.2 i).val) h s J supply := fun he => hr (he.length_pos hn)
    simp only [he, ite_false, sum_const_zero, mul_zero]
    exact (Real.exp_pos _).le

end MBoundsBoundedWitnessDecay
