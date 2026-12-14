import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.SumTrace
import Conjectures.Goldbach.Ogp05DiskAll.PadState
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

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

section MBoundsActualClosedPairCatalog

open Finset
open scoped Classical

variable {D V : Type*} [DecidableEq D] [Fintype D] [Fintype V]

def closedPairNumericalTest (embed : V → D × G) (Q : Finset G) (tuple : D → G)
    (h : G) (gate : D → G → G → Prop) {k : ℕ} (x : D × G)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : Prop :=
  shiftWordEnd (integerShiftNext Q tuple h) x p.1 =
      shiftWordEnd (integerShiftNext Q tuple h) x p.2 ∧
    integerPathMask embed Q tuple h gate x p.1 ≠ 0 ∧
    integerPathMask embed Q tuple h gate x p.2 ≠ 0

noncomputable def actualClosedPairCatalog (embed : V → D × G) (Q : Finset G)
    (tuple : D → G) (h : G) (gate : D → G → G → Prop) (pairs : Finset (G × G))
    (k : ℕ) (x : D × G) :
    Finset ((Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) :=
  univ.filter (fun p => closedPairNumericalTest embed Q tuple h gate x p ∧
    ∀ t ∈ integerClosedWordCode Q tuple p, (t.tuple, t.padding) ∈ pairs)

theorem actualClosedPairCatalog_chains {h : G} {k : ℕ}
    (embed : V → D × G) (Q : Finset G) (tuple : D → G) (hinj : Function.Injective tuple)
    (gate : D → G → G → Prop) (pairs : Finset (G × G)) (x : D × G)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool)))
    (hp : p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k x) :
    ((integerClosedWordCode Q tuple p).take k).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
      ((integerClosedWordCode Q tuple p).drop k).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have ht := (mem_filter.mp hp).2.1
  have ha := integerPathMask_tuple_chain embed Q tuple hinj h gate x p.1 ht.2.1
  have hb := integerPathMask_tuple_chain embed Q tuple hinj h gate x p.2 ht.2.2
  have hlen : (integerStepWord Q tuple p.1).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake : (integerStepWord Q tuple p.1).take k = integerStepWord Q tuple p.1 := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple p.1))
  have hdrop : (integerStepWord Q tuple p.1).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple p.1))
  simp only [integerClosedWordCode, List.take_append, List.drop_append, hlen, Nat.sub_self,
    List.take_zero, List.drop_zero, List.append_nil, List.nil_append, htake, hdrop]
  exact ⟨ha, reverseWord_chain hb⟩

end MBoundsActualClosedPairCatalog

section MWalksColumnMatrixTrace

open Finset
open scoped Classical

def actualColumnLabel {h : G} {J M R : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (hP : ∀ j, P j ⊆ data.P)
    (w : ColumnPrimeAssignment J R P) (t : Fin R × Fin J) : ↥(data.P ∪ data.Q) :=
  ⟨(w t.2 t.1).val, mem_union_left _ (hP t.2 (w t.2 t.1).property)⟩

end MWalksColumnMatrixTrace

section MBoundsActualColumnWeights

open Finset
open scoped Classical

noncomputable def actualColumnWeight {h : G} {J M R B : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (data : ProhibitedPrimeFamily h J M) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (forward : Fin R → Bool)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  data.residueValue (fun n => scalarWalkProduct h
    (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
    n (columnTupleWord a.1 forward (fun i => (a.2 i).val))) x

lemma actualColumnWeight_nonneg {h : G} {J M R B : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (data : ProhibitedPrimeFamily h J M) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    0 ≤ actualColumnWeight data u eligible g L K extra forward a x :=
  scalarWalkProduct_nonneg h _
    (retainedEdgeDeparture_nonneg Q u _ g L K _ h hL hu) _ _

lemma actualColumnWeight_le_cap {h : G} {J M R B : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (data : ProhibitedPrimeFamily h J M) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ crudePaddingWeight q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    actualColumnWeight data u eligible g L K extra forward a x ≤ columnCrudeCap L a :=
  retained_word_le_crude Q u _ g L K _ h hL hu hub hg
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) _

lemma actualColumnWeight_padding {h : G} {J M R B : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (data : ProhibitedPrimeFamily h J M) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (forward : Fin R → Bool)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : actualColumnWeight data u eligible g L K extra forward a x ≠ 0) :
    MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x :=
  lifted_retained_word_padding_tests data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) x hx

lemma actualColumnWeight_independent {h : G} {J M R B : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (data : ProhibitedPrimeFamily h J M) (hP : ∀ j, P j ⊆ data.P)
    (u : G → ℝ) (eligible : G → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : G → G → Prop) (forward : Fin R → Bool)
    (hsq : ∀ q ∈ Q, Canonical q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : G, (∀ p ∈ data.Q, (gModMk p (n)) = (gModMk p (m))) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (gModMk p (n)) = (gModMk p (m))) →
      (extra d n ↔ extra d m))
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image (actualColumnLabel data hP a.1) → x p = y p) :
    actualColumnWeight data u eligible g L K extra forward a x =
      actualColumnWeight data u eligible g L K extra forward a y := by
  apply lifted_retained_word_independent_tuple data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
    hsq hpool hg (fun t => hextra t.tuple) (actualColumnLabel data hP a.1) _ x y hxy
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hP i.2 (a.1 i.2 i.1).property

lemma actualColumnWeight_le_retained {h : G} {J M B k : ℕ} {P : Fin J → Finset G} {Q : Finset G}
    (data : ProhibitedPrimeFamily h J M) (u : G → ℝ) (eligible : G → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : G → G → Prop) (forward : Fin (2 * k) → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    actualColumnWeight data u eligible g L K extra forward a x ≤
      retainedColumnPaddingWeight Q u (fun w i => eligible (columnTupleAtNat w i)) g L K
        (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward)
        (data.residueOrigin x) a.1 a.2 :=
  retained_word_le_column Q u eligible g L K extra h hL hu a.1 forward a.2 _

end MBoundsActualColumnWeights

section MBoundsActualColumnCatalog

open Finset
open scoped Classical

lemma singletonLabels_card_le_slots {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) :
    (singletonLabels label).card ≤ Fintype.card τ := by
  rw [← singleton_slot_count label]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_univ)

variable {h : G} {J M k : ℕ} {P : Fin J → Finset G}
    {V : Type*} [Fintype V]

omit [Fintype V] in
lemma actualColumnCatalog_pairs (data : ProhibitedPrimeFamily h J M)
    (embed : V → ((j : Fin J) → P j) × G) (Q : Finset G)
    (gate : ((j : Fin J) → P j) → G → G → Prop)
    (x : ((j : Fin J) → P j) × G) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward)
    (i : Fin (2 * k)) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs := by
  obtain ⟨p, hp, hw⟩ := closedTraceFiber_word Q _ forward a ha
  have hs := (mem_filter.mp hp).2.2
  apply hs (SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
  rw [← hw]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

lemma actualColumnCatalog_chains (data : ProhibitedPrimeFamily h J M)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (embed : V → ((j : Fin J) → P j) × G) (Q : Finset G)
    (gate : ((j : Fin J) → P j) → G → G → Prop)
    (x : ((j : Fin J) → P j) × G) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take k).IsChain
        (fun a b => a.tuple ≠ b.tuple) ∧
      ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop k).IsChain
        (fun a b => a.tuple ≠ b.tuple) := by
  obtain ⟨p, hp, hw⟩ := closedTraceFiber_word Q _ forward a ha
  rw [hw]
  exact actualClosedPairCatalog_chains embed Q _ (primeTuple_injective hprime hdisjoint)
    gate data.pairs x p hp

omit [Fintype V] in
lemma actualColumnCatalog_crude_cost (data : ProhibitedPrimeFamily h J M)
    (hP : ∀ j, P j ⊆ data.P) (L C : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hk : (k : ℝ) ≤ L)
    (hJ : (J : ℝ) ≤ C * Real.log L) (hM : (M : ℝ) ≤ 100 * Real.log L)
    (embed : V → ((j : Fin J) → P j) × G) (Q : Finset G)
    (gate : ((j : Fin J) → P j) → G → G → Prop)
    (x : ((j : Fin J) → P j) × G) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    columnCrudeCap L a * 2 ^ (2 * k * J + (singletonLabels (actualColumnLabel data hP a.1)).card) ≤
      Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2) := by
  have hs : (singletonLabels (actualColumnLabel data hP a.1)).card ≤ 2 * k * J := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      singletonLabels_card_le_slots (actualColumnLabel data hP a.1)
  apply columnCrudeCap_exp L (4 * C) a hL hlog (by push_cast; linarith)
  · have hs' : ((singletonLabels (actualColumnLabel data hP a.1)).card : ℝ) ≤ 2 * k * J := by
      exact_mod_cast hs
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (show (0 : ℝ) ≤ J by positivity) (show 0 ≤ 2 * L by positivity)
    push_cast
    nlinarith
  · intro i
    exact (show (((a.2 i).val).primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _
        (actualColumnCatalog_pairs data embed Q gate x forward a ha i)).trans hM

end MBoundsActualColumnCatalog

section MBoundsActualColumnTrace

open Finset Filter
open scoped Classical

theorem eventually_actual_column_trace (C W : ℝ)
    (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ h : G, h ≠ 0 → (gnorm h : ℝ) ≤ Real.exp L → ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
      (P : Fin J → Finset G) (Q : Finset G)
      (hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, IsPrimaryPrime p) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, gnorm dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, gnorm (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Canonical q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : G → ℝ) (g : G → ℝ) (K : ℝ)
        (eligible : G → G → Prop) (extra : G → G → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ crudePaddingWeight q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : G, (∀ p ∈ data.Q, (gModMk p (n)) = (gModMk p (m))) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (gModMk p (n)) = (gModMk p (m))) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × G)
        (gate : ((j : Fin J) → P j) → G → G → Prop)
        (x : ((j : Fin J) → P j) × G) (forward : Fin (2 * ⌊L⌋₊) → Bool),
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let D := 2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s
      Real.exp (108 * L) * (∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs ⌊L⌋₊ x) forward,
        |prohibitedCenteredAverage data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_prohibited_column_trace_total C 0 (2 * C + 1) (4 * C + 402) W
      hC (by norm_num) (by positivity) (by positivity) hW,
    eventually_trace_slot_budgets C hC, eventually_trace_witness_budgets C hC,
    eventually_trace_absorption, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    L htrace hslots hwitness habs hL hlog
  intro h hh hhNorm J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed gate x forward
  dsimp only
  let k := ⌊L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let n := ⌊L ^ (1 / 12 : ℝ)⌋₊
  let D := 2 * k + n * s
  let F := closedTraceFiber Q
    (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward
  let label (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    actualColumnLabel data hP a.1
  let base (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨0, (data.prime p).pos.trans_le (hB p.val p.property)⟩
  have hklo : L / 2 ≤ (k : ℝ) := hwitness.1
  have hkhi : (k : ℝ) ≤ L := hwitness.2.1
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hR : 0 < 2 * k := by omega
  have hJC : (J : ℝ) ≤ C * Real.log L :=
    (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hs := hslots k J M hkhi hJM
  obtain ⟨_, _, hspos, hslo, hnpos, hnhi, hKn, hKlo, hKhi, hDL, hcover⟩ := hwitness
  have hpairs (a) (ha : a ∈ F) (i) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs :=
    actualColumnCatalog_pairs data embed Q gate x forward a ha i
  have hchains (a) (ha : a ∈ F) :=
    actualColumnCatalog_chains data hprime hdisjoint embed Q gate x forward a ha
  have hb := htrace h hhNorm J M B s D k n (n / 8) H Y Qmax Dmax data hB P Q F hR forward label base
    (actualColumnWeight data u eligible g L K extra forward) (columnCrudeCap L)
    (Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2)) 1 ⟨k, by omega⟩
    u (fun w i => eligible (columnTupleAtNat w i)) g K
    (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) data.residueOrigin
    hJ hklo hkhi hJM hs.1 hs.2.1 hs.2.2 hP hVm hVM hVpoly hmass hPmass hQmass hM
    hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hpairs
    (fun a ha i => hqmax _ (hpairs a ha i))
    (fun a _ i j => hdmax (fun l => a.1 l i) j) (fun _ _ _ _ => rfl)
    (Real.exp_pos _).le le_rfl (by norm_num) (by simp)
    (fun a _ => columnCrudeCap_nonneg L (by linarith) a)
    (fun a _ z => actualColumnWeight_nonneg data u eligible g L K extra forward
      (by linarith) hu a z)
    (fun a _ z => actualColumnWeight_le_cap data u eligible g L K extra forward
      (by linarith) hu hub hg a z)
    (fun a ha => actualColumnCatalog_crude_cost data hP L C (by linarith) hlog hkhi hJC hM
      embed Q gate x forward a ha)
    (fun a _ ha => columnCrudeCap_small L (by linarith) a ha)
    (fun a _ z t ht => actualColumnWeight_independent data hP u eligible g L K extra forward
      hsq hpool hgdep hextra a z t ht)
    (fun a _ z hz => actualColumnWeight_padding data u eligible g L K extra forward a z hz)
    le_rfl (fun a _ ha => hcover J _ hJC ha) hDL hnpos hnhi hKn hKlo hKhi hh hspos hslo
    (fun a ha => (hchains a ha).1) (fun a ha => (hchains a ha).2) (by linarith) hu
    (fun a _ z => actualColumnWeight_le_retained data u eligible g L K extra forward
      (by linarith) hu a z)
  exact habs J k K W _ hJ (by omega) hK hW hb

end MBoundsActualColumnTrace
