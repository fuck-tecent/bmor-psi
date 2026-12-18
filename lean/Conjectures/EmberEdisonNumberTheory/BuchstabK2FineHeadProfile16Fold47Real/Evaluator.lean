import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.FoldedHead
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertAudit, local Git blob 79ee37d1c6f867aa249fe8c5e9edde50f3353ac3.
Release 9cd39507d69a9b9029674950f834f6fdfc7be926 records Git blob fa299b4f9929ed243bb6ff1c5c56bf5377cdb1df.
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfile16Fold47Real

open scoped BigOperators Classical

private theorem S18_pos : (0 : ℤ) < OrdS18 := by
  norm_num [OrdS18]

private theorem S18_real_pos : (0 : ℝ) < (OrdS18 : ℝ) := by
  norm_num [OrdS18]

noncomputable def rosserDivisorCoeff : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → ℝ
  | _, _, [], c => if c = ∅ then 1 else 0
  | false, k, (p, cost) :: rest, c =>
    rosserDivisorCoeff false k rest c -
      if cost ≤ k ∧ 3 * cost < k ∧ p ∈ c then
        (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff true (k - cost) rest (c.erase p)
      else 0
  | true, k, (p, cost) :: rest, c =>
    rosserDivisorCoeff true k rest c -
      if cost ≤ k ∧ p ∈ c then
        (1 / ((p : ℝ) - 1)) * rosserDivisorCoeff false (k - cost) rest (c.erase p)
      else 0

theorem rosserDivisorCoeff_eq_zero_of_not_subset (head : List (ℕ × ℕ)) :
    ∀ (side : Bool) (k : ℕ) (c : Finset ℕ),
      ¬ c ⊆ (head.map Prod.fst).toFinset → rosserDivisorCoeff side k head c = 0 := by
  induction head with
  | nil =>
    intro side k c hnot
    have hne : c ≠ ∅ := fun h => hnot (h ▸ Finset.empty_subset _)
    simp [rosserDivisorCoeff, hne]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side k c hnot
    have hnot_rest : ¬ c ⊆ (rest.map Prod.fst).toFinset := fun hsub =>
      hnot (hsub.trans (by intro q hq; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]; exact Or.inr hq))
    have hnot_er : ¬ c.erase p ⊆ (rest.map Prod.fst).toFinset := fun hsub => by
      apply hnot
      intro q hq
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
      by_cases hqp : q = p
      · exact Or.inl hqp
      · exact Or.inr (hsub (Finset.mem_erase.mpr ⟨hqp, hq⟩))
    cases side with
    | false =>
      simp only [rosserDivisorCoeff, ih false k c hnot_rest, ih true (k - cost) (c.erase p) hnot_er,
        mul_zero, ite_self, sub_self]
    | true =>
      simp only [rosserDivisorCoeff, ih true k c hnot_rest, ih false (k - cost) (c.erase p) hnot_er,
        mul_zero, ite_self, sub_self]

/-- Exact real folded-head conductor mass on `block` (`prim = false`: `φ`, `prim = true`: `φ*`). -/
noncomputable def headProfileMass (block : List (ℕ × ℕ)) (side : Bool) (prim : Bool) (k : ℕ) : ℝ :=
  let E := (block.map Prod.fst).toFinset
  fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E)
    (fun u => ∏ p ∈ u, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1)) E

/-- Exact real folded-head conductor degree moment on `block`. -/
noncomputable def headProfileDeg (block : List (ℕ × ℕ)) (side : Bool) (prim : Bool) (k : ℕ) : ℝ :=
  let E := (block.map Prod.fst).toFinset
  fullConductorSum (upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E)
    (fun u => (∏ p ∈ u, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1)) *
      (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum) E

/-- Validity specification for a precomputed `10^(-18)`-scaled head-profile pair `(prof0, prof1)`
    (e.g. from `PrimeBins18Data.headProf18` or `evalHeadProfileAt`). -/
def HeadProfValid (stepInv foldPrime : ℕ) (prim : Bool) (cap : ℕ)
    (prof0 prof1 : List (ℤ × ℤ)) : Prop :=
  let block := (ordFoldBlock stepInv foldPrime).2
  prof0 ≠ [] ∧ prof1 ≠ [] ∧
  (∀ k ≤ cap,
    let pr := if k < prof0.length then prof0.getD k (0, 0) else prof0.getLastD (0, 0)
    0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
    headProfileMass block false prim k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ∧
    headProfileDeg block false prim k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : ℤ)) ∧
  (∀ k ≤ cap,
    let pr := if k < prof1.length then prof1.getD k (0, 0) else prof1.getLastD (0, 0)
    0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
    headProfileMass block true prim k ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ∧
    headProfileDeg block true prim k ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : ℤ))

/-- Exact subset of primes selected by bitmask `m < 2^block.length`. -/
def maskSubset (block : List (ℕ × ℕ)) (m : ℕ) : Finset ℕ :=
  ((Finset.range block.length).filter (fun i => m.testBit i)).image (fun i => (block.getD i (0, 0)).1)

private lemma sosChunk_spec (hb : ℕ) (hhb : 0 < hb) :
    ∀ (q f : ℕ) (l : List ℤ), l.length = 2 * hb * q → q ≤ f →
      let out := sosSuperset.pass.chunk hb f l
      out.length = l.length ∧
      ∀ t < l.length,
        out.getD t 0 = if (t / hb) % 2 = 0 then l.getD t 0 + l.getD (t + hb) 0 else l.getD t 0 := by
  intro q
  induction q with
  | zero =>
    intro f l hlen _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    cases f <;> simp [sosSuperset.pass.chunk]
  | succ q' ih =>
    intro f l hlen hqf
    cases f with
    | zero => lia
    | succ f' =>
      unfold sosSuperset.pass.chunk
      have hne : l.isEmpty = false := by cases l with | nil => simp at hlen; lia | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      set lo := l.take hb
      set rest1 := l.drop hb
      set hi := rest1.take hb
      set rest2 := rest1.drop hb
      set lo' := List.zipWith (· + ·) lo hi
      have hlo_len : lo.length = hb := by simp only [lo, List.length_take]; lia
      have hrest1_len : rest1.length = 2 * hb * q' + hb := by simp only [rest1, List.length_drop]; lia
      have hhi_len : hi.length = hb := by simp only [hi, List.length_take]; lia
      have hrest2_len : rest2.length = 2 * hb * q' := by simp only [rest2, List.length_drop]; lia
      have hlo'_len : lo'.length = hb := by simp only [lo', List.length_zipWith, hlo_len, hhi_len, min_self]
      have hrec := ih f' rest2 hrest2_len (by lia)
      refine ⟨by simp only [List.length_append, hlo'_len, hhi_len, hrec.1, hrest2_len, hlen]; ring, fun t ht => ?_⟩
      by_cases ht1 : t < hb
      · have hdiv0 : (t / hb) % 2 = 0 := by rw [Nat.div_eq_of_lt ht1]
        simp only [hdiv0, ↓reduceIte]
        rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlo'_len]; lia),
          List.getElem_append_left (by lia : t < lo'.length)]
        simp only [lo', List.getElem_zipWith, lo, hi, rest1, List.getElem_take, List.getElem_drop]
        rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
        congr 2; lia
      · by_cases ht2 : t < 2 * hb
        · have hdiv1 : ¬ (t / hb) % 2 = 0 := by
            have hq1 : t / hb = 1 := by
              have : 1 * hb ≤ t := by lia
              have : t < 2 * hb := ht2
              exact Nat.div_eq_of_lt_le (by lia) (by lia)
            rw [hq1]; decide
          simp only [hdiv1, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len]; lia),
            List.getElem_append_left (by simp [hlo'_len, hhi_len]; lia),
            List.getElem_append_right (by lia : lo'.length ≤ t)]
          simp only [hlo'_len, hi, rest1, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem _ _ ht]
          congr 1; lia
        · set t' := t - 2 * hb
          have ht'_lt : t' < rest2.length := by lia
          have hdiv_eq : (t' / hb) % 2 = (t / hb) % 2 := by
            have hstep : t = t' + 2 * hb := by lia
            rw [hstep, show t' + 2 * hb = t' + hb * 2 by ring, Nat.add_mul_div_left _ _ hhb]
            lia
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len, hrec.1, hrest2_len]; lia),
            List.getElem_append_right (by simp [hlo'_len, hhi_len]; lia),
            ← List.getD_eq_getElem _ _ (by simp only [List.length_append, hlo'_len, hhi_len, hrec.1]; lia),
            show t - (lo' ++ hi).length = t' by simp [hlo'_len, hhi_len]; lia,
            hrec.2 t' ht'_lt, hdiv_eq]
          have hr2_get : ∀ u < rest2.length, rest2.getD u 0 = l.getD (u + 2 * hb) 0 := fun u hu => by
            rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ (by lia)]
            simp only [rest2, rest1, List.getElem_drop]; congr 1; lia
          by_cases hmod : (t / hb) % 2 = 0
          · simp only [hmod, ↓reduceIte]
            have ht'hb : t' + hb < rest2.length := by
              have hq_even : t' / hb % 2 = 0 := hdiv_eq ▸ hmod
              have hq_lt : t' / hb < 2 * q' := by
                have := Nat.div_lt_div_of_lt_of_dvd (by exact dvd_mul_right hb (2 * q')) (by lia : t' < hb * (2 * q'))
                simpa [Nat.mul_div_cancel_left _ hhb] using this
              have hq_le : t' / hb + 1 < 2 * q' := by lia
              have hrem := Nat.div_add_mod t' hb
              have hmod_lt := Nat.mod_lt t' hhb
              have hmul : hb * (t' / hb + 1) + t' % hb < hb * (2 * q') := by
                have : hb * (t' / hb + 1 + 1) ≤ hb * (2 * q') := Nat.mul_le_mul_left hb (by lia)
                have : hb * (t' / hb + 1 + 1) = hb * (t' / hb + 1) + hb := by ring
                lia
              have : t' + hb = hb * (t' / hb + 1) + t' % hb := by
                have : hb * (t' / hb + 1) = hb * (t' / hb) + hb := by ring
                lia
              lia
            rw [hr2_get t' ht'_lt, hr2_get (t' + hb) ht'hb]
            congr 1 <;> congr 1 <;> lia
          · simp only [hmod, ↓reduceIte]
            rw [hr2_get t' ht'_lt]; congr 1; lia

private lemma testBit_two_pow_add_audit :
    ∀ (a n k : ℕ), n.testBit a = false →
      (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k)
  | 0, n, k, hn => by
    have hev : n % 2 = 0 := by
      rw [Nat.testBit_zero] at hn; simp only [decide_eq_false_iff_not] at hn; lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + n) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, Nat.reduceEqDiff, decide_false, Bool.false_or]
      have hdiv : (1 + n) / 2 = n / 2 := by lia
      rw [hdiv]
  | a + 1, n, k, hn => by
    rw [Nat.testBit_succ] at hn
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
    cases k with
    | zero =>
      simp only [hpow, Nat.testBit_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.false_or]
      have : (2 * 2 ^ a + n) % 2 = n % 2 := by lia
      rw [this]
    | succ k' =>
      simp only [hpow, Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a + n) / 2 = 2 ^ a + n / 2 := by lia
      rw [hdiv]
      exact testBit_two_pow_add_audit a (n / 2) k' hn

private theorem sosSuperset_spec (d : ℕ) (xs : List ℤ) (hlen : xs.length = 2 ^ d) :
    (sosSuperset d xs).length = 2 ^ d ∧
    ∀ m < 2 ^ d, (sosSuperset d xs).getD m 0 =
      ∑ m' ∈ Finset.range (2 ^ d),
        if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
  have hpass : ∀ (rem j : ℕ) (cur : List ℤ),
      j + rem = d → cur.length = 2 ^ d →
      (∀ m < 2 ^ d, cur.getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
             (∀ b, j ≤ b → m'.testBit b = m.testBit b) then xs.getD m' 0 else 0) →
      (sosSuperset.pass rem (2 ^ j) cur).length = 2 ^ d ∧
      ∀ m < 2 ^ d, (sosSuperset.pass rem (2 ^ j) cur).getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j cur hjd hcl hcur
      have hj : j = d := by lia
      rcases hj with rfl
      refine ⟨hcl, fun m hm => ?_⟩
      unfold sosSuperset.pass
      rw [hcur m hm]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ j := Finset.mem_range.mp hm'
      have hhi : ∀ b, j ≤ b → m'.testBit b = m.testBit b := fun b hb => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by norm_num) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hb))]
      have hite0 : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (_ : Q) (x : ℤ),
          (if P ∧ Q then x else 0) = if P then x else 0 := by
        intro P Q _ _ hQ x; by_cases hP : P <;> simp [hP, hQ]
      exact hite0 _ _ hhi _
    | succ rem' ih =>
      intro j cur hjd hcl hcur
      unfold sosSuperset.pass
      have hhb_pos : 0 < 2 ^ j := Nat.one_le_two_pow
      have hlen_mul : cur.length = 2 * 2 ^ j * 2 ^ rem' := by
        rw [hcl, ← hjd, pow_add, pow_succ']; ring
      have hq_le : 2 ^ rem' ≤ cur.length + 1 := by
        have h1 : 1 ≤ 2 * 2 ^ j := by lia
        have h2 := Nat.mul_le_mul_right (2 ^ rem') h1
        lia
      have hchk := sosChunk_spec (2 ^ j) hhb_pos (2 ^ rem') (cur.length + 1) cur hlen_mul hq_le
      rw [show 2 ^ j * 2 = 2 ^ (j + 1) by rw [pow_succ]]
      refine ih (j + 1) _ (by lia) (hchk.1.trans hcl) fun m hm => ?_
      rw [hchk.2 m (by lia)]
      have hbit_iff : (m / 2 ^ j) % 2 = 0 ↔ m.testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false_iff_not]; lia
      by_cases hmj : m.testBit j = false
      · have hmod0 : (m / 2 ^ j) % 2 = 0 := hbit_iff.mpr hmj
        simp only [hmod0, ↓reduceIte]
        have hm2_lt : m + 2 ^ j < 2 ^ d := by
          have hq_even : (m / 2 ^ j) % 2 = 0 := hmod0
          have hq_lt : m / 2 ^ j < 2 * 2 ^ rem' := by
            have := Nat.div_lt_div_of_lt_of_dvd (by exact dvd_mul_right (2 ^ j) (2 * 2 ^ rem'))
              (by rw [← hcl, hlen_mul] at hm; lia : m < 2 ^ j * (2 * 2 ^ rem'))
            simpa [Nat.mul_div_cancel_left _ hhb_pos] using this
          have hdiv := Nat.div_add_mod m (2 ^ j)
          have hmod_lt := Nat.mod_lt m hhb_pos
          have hmul : 2 ^ j * (m / 2 ^ j + 1) + m % 2 ^ j < 2 ^ j * (2 * 2 ^ rem') := by
            have h1 : 2 ^ j * (m / 2 ^ j + 1 + 1) ≤ 2 ^ j * (2 * 2 ^ rem') := Nat.mul_le_mul_left _ (by lia)
            have h2 : 2 ^ j * (m / 2 ^ j + 1 + 1) = 2 ^ j * (m / 2 ^ j + 1) + 2 ^ j := by ring
            lia
          have : m + 2 ^ j = 2 ^ j * (m / 2 ^ j + 1) + m % 2 ^ j := by
            have : 2 ^ j * (m / 2 ^ j + 1) = 2 ^ j * (m / 2 ^ j) + 2 ^ j := by ring
            lia
          rw [← hcl, hlen_mul]; lia
        have hbit_add : ∀ b, (m + 2 ^ j).testBit b = (decide (b = j) || m.testBit b) := fun b => by
          rw [Nat.add_comm]
          have htb := testBit_two_pow_add_audit j m b hmj
          simpa [eq_comm] using htb
        rw [hcur m hm, hcur (m + 2 ^ j) hm2_lt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1_iff : ((∀ b < j, (m + 2 ^ j).testBit b = true → m'.testBit b = true) ∧
            ∀ b, j ≤ b → m'.testBit b = (m + 2 ^ j).testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = true ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add, hmb, Bool.or_true]),
              by simpa [hbit_add] using hr j le_rfl, fun b hb => by
                have h := hr b (by lia); rw [hbit_add] at h; simpa [show b ≠ j by lia] using h⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add] at hmb; simpa [show b ≠ j by lia] using hmb),
              fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · simp [hbit_add, hmj']
            · rw [hbit_add, hr b (by lia)]; simp [show b ≠ j by lia]
        have h0_iff : ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
            ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = false ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨hl, hmj ▸ hr j le_rfl, fun b hb => hr b (by lia)⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨hl, fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hmj', hmj]
            · exact hr b (by lia)
        have ht_iff : ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
            ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨fun b hb => hl b (by lia), hr⟩
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, hr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact hl b hlt hmb
            · rw [hmj] at hmb; exact absurd hmb Bool.false_ne_true
        simp only [h0_iff, h1_iff, ht_iff]
        have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (b : Bool) (x : ℤ),
            (if P ∧ b = false ∧ Q then x else 0) + (if P ∧ b = true ∧ Q then x else 0) =
              if P ∧ Q then x else 0 := by
          intro P Q _ _ b x; cases b <;> by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        exact hite _ _ (m'.testBit j) _
      · have hmjt : m.testBit j = true := by cases hm_eq : m.testBit j <;> simp_all
        have hmod1 : ¬ (m / 2 ^ j) % 2 = 0 := fun h => hmj (hbit_iff.mp h)
        simp only [hmod1, ↓reduceIte]
        rw [hcur m hm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hiff : ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
            ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, fun b hb => hr b (by lia)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | hbeq
            · exact hl b hlt hmb
            · rw [hbeq, hr j le_rfl, hmjt]
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb => hl b (by lia), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hl j (Nat.lt_succ_self j) hmjt, hmjt]
            · exact hr b (by lia)
        simp [hiff]
  have h0 := hpass d 0 xs (Nat.zero_add d) hlen (fun m hm => by
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne
      have hne_b : ¬ ((∀ b < 0, m.testBit b = true → m'.testBit b = true) ∧
          ∀ b, 0 ≤ b → m'.testBit b = m.testBit b) := fun hall =>
        hne (Nat.eq_of_testBit_eq fun b => hall.2 b (Nat.zero_le b))
      simp only [hne_b, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot)
  simpa [sosSuperset] using h0

private theorem buildHeadMasks_spec (block : List (ℕ × ℕ))
    (hnod : (block.map Prod.fst).Nodup) (h3 : ∀ q ∈ block, 3 ≤ q.1) :
    let entries := buildHeadMasks block
    entries.length = 2 ^ block.length ∧
    ∀ m < 2 ^ block.length,
      let e := entries.getD m (1, 0, 1, 0, 0, 1)
      let c := maskSubset block m
      e.1 = ∏ p ∈ c, (p - 1) ∧
      e.2.1 = (block.map fun q => if q.1 ∈ c then q.2 else 0).sum ∧
      e.2.2.1 = (-1 : ℤ) ^ c.card ∧
      e.2.2.2.2.2 = ∏ p ∈ c, (p - 2) ∧
      (∀ k : ℕ, rosserDivisorCoeff false k block.reverse c =
        if e.2.2.2.1 ≤ k then (e.2.2.1 : ℝ) / (e.1 : ℝ) else 0) ∧
      (∀ k : ℕ, rosserDivisorCoeff true k block.reverse c =
        if e.2.2.2.2.1 ≤ k then (e.2.2.1 : ℝ) / (e.1 : ℝ) else 0) := by
  induction block using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [buildHeadMasks], fun m hm => ?_⟩
    have hm0 : m = 0 := by simp at hm; lia
    subst hm0
    simp [buildHeadMasks, maskSubset, rosserDivisorCoeff]
  | append_singleton bs hd ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_append, List.map_singleton, List.nodup_append, List.mem_singleton] at hnod
    have hp_not_bs : p ∉ bs.map Prod.fst := fun hm => hnod.2.2 p hm p rfl rfl
    have hnod_bs : (bs.map Prod.fst).Nodup := hnod.1
    have h3_bs : ∀ q ∈ bs, 3 ≤ q.1 := fun q hq => h3 q (List.mem_append_left _ hq)
    have hp3 : 3 ≤ p := h3 (p, cost) (List.mem_append_right _ List.mem_cons_self)
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨hlen_bs, hspec_bs⟩ := ih hnod_bs h3_bs
    have hbm_step : buildHeadMasks (bs ++ [(p, cost)]) =
        let acc := buildHeadMasks bs
        acc ++ acc.map fun ⟨ph, deg, sgn, tU, tL, pc⟩ =>
          ((p - 1) * ph, cost + deg, -sgn, max (3 * cost + 1) (cost + tL), cost + tU, (p - 2) * pc) := by
      unfold buildHeadMasks; rw [List.foldl_append]; rfl
    have hlen_new : (buildHeadMasks (bs ++ [(p, cost)])).length = 2 ^ (bs ++ [(p, cost)]).length := by
      rw [hbm_step, List.length_append, List.length_map, hlen_bs, List.length_append, List.length_singleton,
        pow_succ]; ring
    refine ⟨hlen_new, fun m hm => ?_⟩
    simp only [List.length_append, List.length_singleton] at hm
    have hpow2 : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by rw [pow_succ]; ring
    have hget_bs : ∀ i < bs.length, ((bs ++ [(p, cost)]).getD i (0, 0)).1 = (bs.getD i (0, 0)).1 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; lia), List.getElem_append_left hi, ← List.getD_eq_getElem _ _ hi]
    have hget_last : ((bs ++ [(p, cost)]).getD bs.length (0, 0)).1 = p := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
    by_cases hmlt : m < 2 ^ bs.length
    · have hbit_f : m.testBit bs.length = false := Nat.testBit_lt_two_pow hmlt
      have hmask_eq : maskSubset (bs ++ [(p, cost)]) m = maskSubset bs m := by
        unfold maskSubset
        rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
        simp only [hbit_f, Bool.false_eq_true, ↓reduceIte]
        refine Finset.image_congr fun i hi => hget_bs i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hpn_c : p ∉ maskSubset bs m := by
        intro hpm
        rcases Finset.mem_image.mp hpm with ⟨i, hi, hi_eq⟩
        have hilt : i < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [List.getD_eq_getElem _ _ hilt] at hi_eq
        exact hp_not_bs (hi_eq ▸ List.mem_map.mpr ⟨bs[i], List.getElem_mem hilt, rfl⟩)
      have he_eq : (buildHeadMasks (bs ++ [(p, cost)])).getD m (1, 0, 1, 0, 0, 1) =
          (buildHeadMasks bs).getD m (1, 0, 1, 0, 0, 1) := by
        rw [hbm_step, List.getD_eq_getElem _ _ (by simp [hlen_bs]; lia),
          List.getElem_append_left (by rw [hlen_bs]; exact hmlt),
          ← List.getD_eq_getElem _ _ (by rw [hlen_bs]; exact hmlt)]
      obtain ⟨h1, h2, h3s, h4, h5, h6⟩ := hspec_bs m hmlt
      rw [he_eq, hmask_eq]
      refine ⟨h1, ?_, h3s, h4, ?_, ?_⟩
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
          hpn_c, ↓reduceIte, add_zero]; exact h2
      · intro k; rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, hpn_c, and_false, ↓reduceIte, sub_zero]; exact h5 k
      · intro k; rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, hpn_c, and_false, ↓reduceIte, sub_zero]; exact h6 k
    · set m0 := m - 2 ^ bs.length
      have hm0_lt : m0 < 2 ^ bs.length := by lia
      have hm_eq : m = 2 ^ bs.length + m0 := by lia
      have hbit_m0_f : m0.testBit bs.length = false := Nat.testBit_lt_two_pow hm0_lt
      have hbit_m : ∀ b, m.testBit b = (decide (bs.length = b) || m0.testBit b) := fun b => by
        rw [hm_eq]; exact testBit_two_pow_add_audit bs.length m0 b hbit_m0_f
      have hpn_c0 : p ∉ maskSubset bs m0 := by
        intro hpm
        rcases Finset.mem_image.mp hpm with ⟨i, hi, hi_eq⟩
        have hilt : i < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [List.getD_eq_getElem _ _ hilt] at hi_eq
        exact hp_not_bs (hi_eq ▸ List.mem_map.mpr ⟨bs[i], List.getElem_mem hilt, rfl⟩)
      have hmask_eq : maskSubset (bs ++ [(p, cost)]) m = insert p (maskSubset bs m0) := by
        unfold maskSubset
        rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
        have hbt : m.testBit bs.length = true := by rw [hbit_m]; simp
        simp only [hbt, ↓reduceIte, Finset.image_insert, hget_last]
        congr 1
        have hfilt : (Finset.range bs.length).filter (fun i => m.testBit i) =
            (Finset.range bs.length).filter (fun i => m0.testBit i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> rintro ⟨hi, hb⟩ <;> refine ⟨hi, ?_⟩
          · rw [hbit_m, decide_eq_false (show bs.length ≠ i by lia), Bool.false_or] at hb; exact hb
          · rw [hbit_m, hb, Bool.or_true]
        rw [hfilt]
        refine Finset.image_congr fun i hi => hget_bs i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have he_eq : (buildHeadMasks (bs ++ [(p, cost)])).getD m (1, 0, 1, 0, 0, 1) =
          let e0 := (buildHeadMasks bs).getD m0 (1, 0, 1, 0, 0, 1)
          ((p - 1) * e0.1, cost + e0.2.1, -e0.2.2.1,
           max (3 * cost + 1) (cost + e0.2.2.2.2.1), cost + e0.2.2.2.1, (p - 2) * e0.2.2.2.2.2) := by
        rw [hbm_step, List.getD_eq_getElem _ _ (by simp [hlen_bs]; lia),
          List.getElem_append_right (by rw [hlen_bs]; lia),
          List.getElem_map]
        have hm0_idx : m - (buildHeadMasks bs).length = m0 := by rw [hlen_bs]
        have hm0_get : (buildHeadMasks bs)[m - (buildHeadMasks bs).length]'(by rw [hlen_bs]; lia) =
            (buildHeadMasks bs).getD m0 (1, 0, 1, 0, 0, 1) := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen_bs]; exact hm0_lt)]; congr 1
        rw [hm0_get]
      obtain ⟨h1, h2, h3s, h4, h5, h6⟩ := hspec_bs m0 hm0_lt
      rw [he_eq, hmask_eq]
      dsimp only
      set e0 := (buildHeadMasks bs).getD m0 (1, 0, 1, 0, 0, 1)
      have hnot_sub_bs : ¬ insert p (maskSubset bs m0) ⊆ (bs.reverse.map Prod.fst).toFinset := fun hs => by
        have hpm := hs (Finset.mem_insert_self p _)
        simp only [List.map_reverse, List.mem_toFinset, List.mem_reverse] at hpm
        exact hp_not_bs hpm
      have hsum_bs : (bs.map fun q => if q.1 ∈ insert p (maskSubset bs m0) then q.2 else 0).sum =
          (bs.map fun q => if q.1 ∈ maskSubset bs m0 then q.2 else 0).sum := by
        congr 1; refine List.map_congr_left fun q hq => ?_
        have hqp : q.1 ≠ p := fun heq => hp_not_bs (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp [Finset.mem_insert, hqp]
      have hcast_p1 : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      refine ⟨by rw [Finset.prod_insert hpn_c0, h1], ?_,
        by rw [Finset.card_insert_of_notMem hpn_c0, pow_succ', neg_one_mul, h3s],
        by rw [Finset.prod_insert hpn_c0, h4], ?_, ?_⟩
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
          Finset.mem_insert_self, ↓reduceIte, add_zero, hsum_bs, h2]; lia
      · intro k
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, rosserDivisorCoeff_eq_zero_of_not_subset bs.reverse false k _ hnot_sub_bs,
          zero_sub, Finset.mem_insert_self, and_true, Finset.erase_insert hpn_c0, h6]
        have hiff : max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k ↔
            (cost ≤ k ∧ 3 * cost < k) ∧ e0.2.2.2.2.1 ≤ k - cost := by lia
        by_cases hcond : cost ≤ k ∧ 3 * cost < k
        · by_cases htl : e0.2.2.2.2.1 ≤ k - cost
          · have hmax : max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k := hiff.mpr ⟨hcond, htl⟩
            simp only [hcond.1, hcond.2, htl, hmax, and_self, ↓reduceIte, Int.cast_neg, Nat.cast_mul, hcast_p1,
              div_eq_mul_inv, mul_inv]
            ring
          · have hmax : ¬ max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k := fun hm => htl (hiff.mp hm).2
            simp [hcond.1, hcond.2, htl, hmax]
        · have hmax : ¬ max (3 * cost + 1) (cost + e0.2.2.2.2.1) ≤ k := fun hm => hcond (hiff.mp hm).1
          simp only [hmax, ↓reduceIte]
          by_cases hc1 : cost ≤ k
          · have hc2 : ¬ 3 * cost < k := fun h => hcond ⟨hc1, h⟩
            simp [hc1, hc2]
          · simp [hc1]
      · intro k
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp only [rosserDivisorCoeff, rosserDivisorCoeff_eq_zero_of_not_subset bs.reverse true k _ hnot_sub_bs,
          zero_sub, Finset.mem_insert_self, and_true, Finset.erase_insert hpn_c0, h5]
        have hiff : cost + e0.2.2.2.1 ≤ k ↔ cost ≤ k ∧ e0.2.2.2.1 ≤ k - cost := by lia
        by_cases hcond : cost ≤ k
        · by_cases htu : e0.2.2.2.1 ≤ k - cost
          · have hsum_le : cost + e0.2.2.2.1 ≤ k := hiff.mpr ⟨hcond, htu⟩
            simp only [hcond, htu, hsum_le, ↓reduceIte, Int.cast_neg, Nat.cast_mul, hcast_p1,
              div_eq_mul_inv, mul_inv]
            ring
          · have hsum_le : ¬ cost + e0.2.2.2.1 ≤ k := fun hs => htu (hiff.mp hs).2
            simp [hcond, htu, hsum_le]
        · have hsum_le : ¬ cost + e0.2.2.2.1 ≤ k := fun hs => hcond (hiff.mp hs).1
          simp [hcond, hsum_le]

set_option maxHeartbeats 600000 in
/-- **Exact Soundness of `evalHeadProfileAt` (`evalHeadProfileAt_sound`)**:
    for any duplicate-free odd-prime head block `block`, `evalHeadProfileAt block (0/1) prim k`
    returns nonnegative `(massHi18, degHi18)` whose quotients by `OrdS18 = 10^18` upper-bound
    `headProfileMass block side prim k` and `headProfileDeg block side prim k`! -/
theorem evalHeadProfileAt_sound (block : List (ℕ × ℕ))
    (hnod : (block.map Prod.fst).Nodup) (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (side : Bool) (prim : Bool) (k : ℕ) :
    let pr := evalHeadProfileAt block (if side then 1 else 0) prim k
    0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
    headProfileMass block side prim k ≤ (pr.1 : ℝ) / (OrdS18 : ℝ) ∧
    headProfileDeg block side prim k ≤ (pr.2 : ℝ) / (OrdS18 : ℝ) := by
  set E := (block.map Prod.fst).toFinset
  set entries := buildHeadMasks block
  obtain ⟨hlen_e, hspec_e⟩ := buildHeadMasks_spec block hnod h3
  change entries.length = 2 ^ block.length at hlen_e
  have h2d_pos : 0 < 2 ^ block.length := Nat.one_le_two_pow
  -- Full mask `2^d - 1` has `maskSubset block (2^d - 1) = E`!
  have hfull_mask : maskSubset block (2 ^ block.length - 1) = E := by
    unfold maskSubset E
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, ⟨hi, _⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hi]
      exact ⟨block[i], List.getElem_mem hi, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      refine ⟨i, ⟨hi, ?_⟩, by rw [List.getD_eq_getElem _ _ hi]⟩
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hrev_cons : ∃ last tl, entries.reverse = last :: tl ∧ last.1 = ∏ p ∈ E, (p - 1) := by
    have hne : entries ≠ [] := by intro h; rw [h] at hlen_e; simp at hlen_e; lia
    have hlast_idx : 2 ^ block.length - 1 < entries.length := by lia
    cases hrev : entries.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
    | cons last tl =>
      refine ⟨last, tl, rfl, ?_⟩
      have hget0 : entries.reverse[0]? = some last := by rw [hrev]; rfl
      rw [List.getElem?_reverse (by rw [hlen_e]; lia)] at hget0
      have hsub : entries.length - 1 - 0 = 2 ^ block.length - 1 := by rw [hlen_e]; lia
      rw [hsub, List.getElem?_eq_getElem hlast_idx, Option.some.injEq] at hget0
      have hlast_eq : last = entries.getD (2 ^ block.length - 1) (1, 0, 1, 0, 0, 1) := by
        rw [List.getD_eq_getElem _ _ hlast_idx, hget0]
      rw [hlast_eq, (hspec_e (2 ^ block.length - 1) (by lia)).1, hfull_mask]
  set denomNat : ℕ := ∏ p ∈ E, (p - 1)
  have hdenom_pos : 0 < denomNat := Finset.prod_pos fun p hp => by
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨q, hq, rfl⟩
    have := h3 q hq; lia
  have hdenomZ_pos : (0 : ℤ) < (denomNat : ℤ) := Int.natCast_pos.mpr hdenom_pos
  have hdenomR_pos : (0 : ℝ) < (denomNat : ℝ) := Nat.cast_pos.mpr hdenom_pos
  -- Bijection `maskSubset block : range (2^d) ≃ E.powerset`!
  have hmask_sub : ∀ m < 2 ^ block.length, maskSubset block m ⊆ E := fun m _ p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hilt : i < block.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [List.getD_eq_getElem _ _ hilt]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨block[i], List.getElem_mem hilt, rfl⟩)
  have hmask_inj : ∀ m1 < 2 ^ block.length, ∀ m2 < 2 ^ block.length,
      maskSubset block m1 = maskSubset block m2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 heq
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < block.length
    · have hiff : ∀ m, m.testBit b = true ↔ (block.getD b (0, 0)).1 ∈ maskSubset block m := fun m => by
        unfold maskSubset; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro htb; exact ⟨b, ⟨hb, htb⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hti⟩, hieq⟩
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hb] at hieq
          have hib : i = b := by
            by_contra hne
            have hget_m : (block.map Prod.fst)[i]'(by simp; exact hi) = (block.map Prod.fst)[b]'(by simp; exact hb) := by
              simpa using hieq
            exact hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnod)
              (a₁ := ⟨i, by simp; exact hi⟩) (a₂ := ⟨b, by simp; exact hb⟩) hget_m))
          rwa [← hib]
      have h12 : m1.testBit b = true ↔ m2.testBit b = true := by rw [hiff, hiff, heq]
      cases hm1b : m1.testBit b <;> cases hm2b : m2.testBit b <;> simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by norm_num) (by lia))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by norm_num) (by lia)))]
  have hmask_surj : ∀ u ⊆ E, ∃ m < 2 ^ block.length, maskSubset block m = u := by
    intro u hu
    set idxSet := (Finset.range block.length).filter (fun i => (block.getD i (0, 0)).1 ∈ u)
    set m := ∑ i ∈ idxSet, 2 ^ i
    have hm_tb : ∀ b, m.testBit b = decide (b ∈ idxSet) := by
      have htb_add : ∀ (a n k : ℕ), n.testBit a = false →
          (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k) := by
        intro a; induction a with
        | zero =>
          intro n k hn
          have hev : n % 2 = 0 := by
            rw [Nat.testBit_zero] at hn; simp only [decide_eq_false_iff_not] at hn; lia
          cases k with
          | zero =>
            simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
            have : (1 + n) % 2 = 1 := by lia
            simp [this]
          | succ k' =>
            simp only [pow_zero, Nat.testBit_succ, Nat.reduceEqDiff, decide_false, Bool.false_or]
            have hdiv : (1 + n) / 2 = n / 2 := by lia
            rw [hdiv]
        | succ a' iha =>
          intro n k hn
          rw [Nat.testBit_succ] at hn
          have hpow : 2 ^ (a' + 1) = 2 * 2 ^ a' := by rw [pow_succ']
          cases k with
          | zero =>
            simp only [hpow, Nat.testBit_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              decide_false, Bool.false_or]
            have : (2 * 2 ^ a' + n) % 2 = n % 2 := by lia
            rw [this]
          | succ k' =>
            simp only [hpow, Nat.testBit_succ, Nat.succ.injEq]
            have hdiv : (2 * 2 ^ a' + n) / 2 = 2 ^ a' + n / 2 := by lia
            rw [hdiv]
            exact iha (n / 2) k' hn
      have hgen : ∀ s : Finset ℕ, ∀ b, (∑ i ∈ s, 2 ^ i).testBit b = decide (b ∈ s) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro b; simp
        | @insert a t ha iht =>
          intro b
          rw [Finset.sum_insert ha, htb_add a _ b (by rw [iht]; simp [ha]), iht]
          by_cases hba : b = a
          · subst hba; simp
          · simp [Finset.mem_insert, hba, Ne.symm hba]
      exact hgen idxSet
    have hm_lt : m < 2 ^ block.length := by
      have hle : m ≤ ∑ i ∈ Finset.range block.length, 2 ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
      have hgeom : ∀ n, (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := fun n => by
        induction n with | zero => simp | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; lia
      have := hgeom block.length; lia
    refine ⟨m, hm_lt, ?_⟩
    unfold maskSubset
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, hm_tb, decide_eq_true_eq, idxSet]
    constructor
    · rintro ⟨i, ⟨_, _, hpu⟩, rfl⟩; exact hpu
    · intro hpu
      rcases List.mem_map.mp (List.mem_toFinset.mp (hu hpu)) with ⟨q, hq, rfl⟩
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      exact ⟨i, ⟨hi, hi, by rw [List.getD_eq_getElem _ _ hi]; exact hpu⟩, by rw [List.getD_eq_getElem _ _ hi]⟩
  have hmask_sub_iff : ∀ m1 < 2 ^ block.length, ∀ m2 < 2 ^ block.length,
      (∀ b < block.length, m1.testBit b = true → m2.testBit b = true) ↔
        maskSubset block m1 ⊆ maskSubset block m2 := by
    intro m1 hm1 m2 hm2
    constructor
    · intro hbits p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_b⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_r, hbits i (Finset.mem_range.mp hi_r) hi_b⟩, rfl⟩
    · intro hsub b hb htb
      have hmem : (block.getD b (0, 0)).1 ∈ maskSubset block m2 :=
        hsub (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, htb⟩, rfl⟩)
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hieq⟩
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_b⟩
      have hi_lt := Finset.mem_range.mp hi_r
      rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hb] at hieq
      have hib : i = b := by
        by_contra hne
        have hget_m : (block.map Prod.fst)[i]'(by simp; exact hi_lt) = (block.map Prod.fst)[b]'(by simp; exact hb) := by
          simpa using hieq
        exact hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnod)
          (a₁ := ⟨i, by simp; exact hi_lt⟩) (a₂ := ⟨b, by simp; exact hb⟩) hget_m))
      rwa [← hib]
  -- Evaluate `evalHeadProfileAt` via `sosSuperset_spec` and `sumW`!
  unfold evalHeadProfileAt
  dsimp only
  rcases hrev_cons with ⟨last, tl, hrev_eq, hlast_eq⟩
  dsimp only [entries] at hrev_eq
  rw [hrev_eq]
  dsimp only
  rw [show last.1 = denomNat from hlast_eq]
  set rawCoeff : List ℤ := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if (if side then 1 else 0) == 0 then tU else tL
    if th ≤ k then sgn * ((denomNat : ℤ) / (ph : ℤ)) else 0
  have hraw_len : rawCoeff.length = 2 ^ block.length := by simp [rawCoeff, hlen_e]
  have hraw_val : ∀ m < 2 ^ block.length,
      (rawCoeff.getD m 0 : ℝ) = (denomNat : ℝ) * rosserDivisorCoeff side k block.reverse (maskSubset block m) := by
    intro m hm
    obtain ⟨h1, _, h3s, _, h5, h6⟩ := hspec_e m hm
    rw [List.getD_eq_getElem _ _ (by rw [hraw_len]; exact hm)]
    set e := entries.getD m (1, 0, 1, 0, 0, 1)
    have he_eq : entries[m]'(by rw [hlen_e]; exact hm) = e :=
      (List.getD_eq_getElem entries (1, 0, 1, 0, 0, 1) (by rw [hlen_e]; exact hm)).symm
    simp only [rawCoeff, List.getElem_map, he_eq]
    have he1_dvd : e.1 ∣ denomNat := by
      rw [h1]; exact Finset.prod_dvd_prod_of_subset (maskSubset block m) E (fun p => p - 1) (hmask_sub m hm)
    have he1_pos : 0 < e.1 := by
      rw [h1]; exact Finset.prod_pos fun p hp => by
        rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm hp)) with ⟨q, hq, rfl⟩
        have := h3 q hq; lia
    have hdiv_exact : (((denomNat : ℤ) / (e.1 : ℤ) : ℤ) : ℝ) = (denomNat : ℝ) / (e.1 : ℝ) := by
      rcases he1_dvd with ⟨q, hq⟩
      have hqZ : (denomNat : ℤ) = (e.1 : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [hqZ, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr he1_pos.ne')]
      push_cast; field_simp [Nat.cast_ne_zero.mpr he1_pos.ne']; rw [hq]; push_cast; ring
    cases side with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, h5 k]
      by_cases hle : e.2.2.2.1 ≤ k
      · simp only [hle, ↓reduceIte, Int.cast_mul, hdiv_exact]; ring
      · simp only [hle, ↓reduceIte, Int.cast_zero, mul_zero]
    | true =>
      simp only [↓reduceIte, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, h6 k]
      by_cases hle : e.2.2.2.2.1 ≤ k
      · simp only [hle, ↓reduceIte, Int.cast_mul, hdiv_exact]; ring
      · simp only [hle, ↓reduceIte, Int.cast_zero, mul_zero]
  set signed := sosSuperset block.length rawCoeff
  obtain ⟨hsig_len, hsig_get⟩ := sosSuperset_spec block.length rawCoeff hraw_len
  have hsig_val : ∀ m < 2 ^ block.length,
      (signed.getD m 0 : ℝ) =
        (denomNat : ℝ) * upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E (maskSubset block m) := by
    intro m hm
    rw [hsig_get m hm, Int.cast_sum]
    unfold upperConductorCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (maskSubset block) ?_ ?_ ?_ ?_
    · intro m' hm'; exact Finset.mem_powerset.mpr (hmask_sub m' (Finset.mem_range.mp hm'))
    · intro m1 hm1 m2 hm2 heq; exact hmask_inj m1 (Finset.mem_range.mp hm1) m2 (Finset.mem_range.mp hm2) heq
    · intro c hc
      obtain ⟨m', hm', hcm⟩ := hmask_surj c (Finset.mem_powerset.mp (Finset.mem_coe.mp hc))
      exact ⟨m', Finset.mem_coe.mpr (Finset.mem_range.mpr hm'), hcm⟩
    · intro m' hm'
      have hm'_lt : m' < 2 ^ block.length := Finset.mem_range.mp hm'
      simp only [hmask_sub_iff m hm m' hm'_lt]
      by_cases hsub : maskSubset block m ⊆ maskSubset block m'
      · simp only [hsub, ↓reduceIte, hraw_val m' hm'_lt]
      · simp only [hsub, ↓reduceIte, Int.cast_zero, mul_zero]
  -- Evaluate `sumW` across all `2^d` indices!
  have hsumW : ∀ (rem idx : ℕ) (sgs : List ℤ) (es : List (ℕ × ℕ × ℤ × ℕ × ℕ × ℕ)) (ms mm : ℤ),
      idx + rem = 2 ^ block.length →
      sgs = signed.drop idx → es = entries.drop idx →
      evalHeadProfileAt.sumW prim (denomNat : ℤ) sgs es ms mm =
        (ceilDiv ((ms + ∑ t ∈ Finset.range rem,
            let m := idx + t
            let e := entries.getD m (1, 0, 1, 0, 0, 1)
            (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ))) * OrdS18) (denomNat : ℤ),
         ceilDiv ((mm + ∑ t ∈ Finset.range rem,
            let m := idx + t
            let e := entries.getD m (1, 0, 1, 0, 0, 1)
            (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ)) * (e.2.1 : ℤ)) * OrdS18) (denomNat : ℤ)) := by
    intro rem
    induction rem with
    | zero =>
      intro idx sgs es ms mm hsum hsgs hes
      have hs0 : sgs = [] := by rw [hsgs, List.drop_eq_nil_iff, hsig_len]; lia
      subst hs0
      simp [evalHeadProfileAt.sumW]
    | succ r ih =>
      intro idx sgs es ms mm hsum hsgs hes
      have hidx_lt : idx < 2 ^ block.length := by lia
      have hsgs_ne : sgs ≠ [] := by
        intro h; have := congrArg List.length hsgs; rw [h, List.length_drop] at this
        dsimp only [signed] at this; rw [hsig_len] at this; simp at this; lia
      have hes_ne : es ≠ [] := by
        intro h; have := congrArg List.length hes; rw [h] at this; simp [hlen_e] at this; lia
      rcases List.exists_cons_of_ne_nil hsgs_ne with ⟨sg, sgs', hsg_eq⟩
      rcases List.exists_cons_of_ne_nil hes_ne with ⟨e, es', he_eq⟩
      have hsg_val : sg = signed.getD idx 0 := by
        have h1 : (signed.drop idx)[0]? = some sg := by rw [← hsgs, hsg_eq]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
      have he_val : e = entries.getD idx (1, 0, 1, 0, 0, 1) := by
        have h1 : (entries.drop idx)[0]? = some e := by rw [← hes, he_eq]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
      have hsgs'_eq : sgs' = signed.drop (idx + 1) := by
        have := congrArg List.tail hsgs; rw [hsg_eq] at this; simpa [List.tail_drop] using this
      have hes'_eq : es' = entries.drop (idx + 1) := by
        have := congrArg List.tail hes; rw [he_eq] at this; simpa [List.tail_drop] using this
      rw [hsg_eq, he_eq]
      rcases e with ⟨ph, deg, sgn, tU, tL, pc⟩
      unfold evalHeadProfileAt.sumW
      dsimp only
      rw [ih (idx + 1) sgs' es' _ _ (by lia) hsgs'_eq hes'_eq]
      have hsum_shift : ∀ F : ℕ → ℤ,
          (∑ t ∈ Finset.range (r + 1), F (idx + t)) = F idx + ∑ t ∈ Finset.range r, F (idx + 1 + t) := fun F => by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, add_comm (F idx)]
        congr 1; refine Finset.sum_congr rfl fun t _ => by congr 1; lia
      have h1 := hsum_shift (fun m =>
        let e' := entries.getD m (1, 0, 1, 0, 0, 1)
        (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e'.2.2.2.2.2 : ℤ) else (e'.1 : ℤ)))
      have h2 := hsum_shift (fun m =>
        let e' := entries.getD m (1, 0, 1, 0, 0, 1)
        (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e'.2.2.2.2.2 : ℤ) else (e'.1 : ℤ)) * (e'.2.1 : ℤ))
      rw [h1, h2, ← hsg_val, ← he_val]
      simp only [add_assoc]
  have hSW := hsumW (2 ^ block.length) 0 signed entries 0 0 (Nat.zero_add _) (by simp) (by simp)
  rw [hSW]
  simp only [zero_add]
  set MS : ℤ := ∑ m ∈ Finset.range (2 ^ block.length),
    let e := entries.getD m (1, 0, 1, 0, 0, 1)
    (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ))
  set MM : ℤ := ∑ m ∈ Finset.range (2 ^ block.length),
    let e := entries.getD m (1, 0, 1, 0, 0, 1)
    (Int.natAbs (signed.getD m 0) : ℤ) * (if prim then (e.2.2.2.2.2 : ℤ) else (e.1 : ℤ)) * (e.2.1 : ℤ)
  have hMS_nn : 0 ≤ MS := Finset.sum_nonneg fun m _ =>
    mul_nonneg (Int.natCast_nonneg _) (by split_ifs <;> exact Int.natCast_nonneg _)
  have hMM_nn : 0 ≤ MM := Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (by split_ifs <;> exact Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have hcd_nn1 : 0 ≤ ceilDiv (MS * OrdS18) (denomNat : ℤ) := by
    have := self_le_ceilDiv_mul (MS * OrdS18) hdenomZ_pos
    nlinarith [mul_nonneg hMS_nn (le_of_lt S18_pos), hdenomZ_pos]
  have hcd_nn2 : 0 ≤ ceilDiv (MM * OrdS18) (denomNat : ℤ) := by
    have := self_le_ceilDiv_mul (MM * OrdS18) hdenomZ_pos
    nlinarith [mul_nonneg hMM_nn (le_of_lt S18_pos), hdenomZ_pos]
  -- Exact identity `(MS : ℝ) = denomNat * headProfileMass`, `(MM : ℝ) = denomNat * headProfileDeg`!
  have hMS_eq : (MS : ℝ) = (denomNat : ℝ) * headProfileMass block side prim k := by
    unfold headProfileMass fullConductorSum
    rw [Finset.mul_sum]
    dsimp only [MS]; rw [Int.cast_sum]
    refine Finset.sum_nbij (maskSubset block) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_powerset.mpr (hmask_sub m (Finset.mem_range.mp hm))
    · intro m1 hm1 m2 hm2 heq; exact hmask_inj m1 (Finset.mem_range.mp hm1) m2 (Finset.mem_range.mp hm2) heq
    · intro c hc
      obtain ⟨m, hm, hcm⟩ := hmask_surj c (Finset.mem_powerset.mp (Finset.mem_coe.mp hc))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), hcm⟩
    · intro m hm
      have hm_lt := Finset.mem_range.mp hm
      obtain ⟨h1, _, _, h4, _, _⟩ := hspec_e m hm_lt
      have habs : ((Int.natAbs (signed.getD m 0) : ℤ) : ℝ) =
          (denomNat : ℝ) * |upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E (maskSubset block m)| := by
        rw [Int.natCast_natAbs, Int.cast_abs, hsig_val m hm_lt, abs_mul, abs_of_pos hdenomR_pos]
      have hw_eq : (((if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
          else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) : ℤ) : ℝ) =
          ∏ p ∈ maskSubset block m, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1) := by
        dsimp only [entries]
        cases prim with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Int.cast_natCast, h1, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia), Nat.cast_one]
        | true =>
          simp only [↓reduceIte]
          rw [Int.cast_natCast, h4, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia)]; push_cast; rfl
      rw [Int.cast_mul, habs, hw_eq]; ring
  have hMM_eq : (MM : ℝ) = (denomNat : ℝ) * headProfileDeg block side prim k := by
    unfold headProfileDeg fullConductorSum
    rw [Finset.mul_sum]
    dsimp only [MM]; rw [Int.cast_sum]
    refine Finset.sum_nbij (maskSubset block) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_powerset.mpr (hmask_sub m (Finset.mem_range.mp hm))
    · intro m1 hm1 m2 hm2 heq; exact hmask_inj m1 (Finset.mem_range.mp hm1) m2 (Finset.mem_range.mp hm2) heq
    · intro c hc
      obtain ⟨m, hm, hcm⟩ := hmask_surj c (Finset.mem_powerset.mp (Finset.mem_coe.mp hc))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), hcm⟩
    · intro m hm
      have hm_lt := Finset.mem_range.mp hm
      obtain ⟨h1, h2, _, h4, _, _⟩ := hspec_e m hm_lt
      have habs : ((Int.natAbs (signed.getD m 0) : ℤ) : ℝ) =
          (denomNat : ℝ) * |upperConductorCoeff (rosserDivisorCoeff side k block.reverse) E (maskSubset block m)| := by
        rw [Int.natCast_natAbs, Int.cast_abs, hsig_val m hm_lt, abs_mul, abs_of_pos hdenomR_pos]
      have hw_eq : (((if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
          else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) : ℤ) : ℝ) =
          ∏ p ∈ maskSubset block m, (if prim then (p : ℝ) - 2 else (p : ℝ) - 1) := by
        dsimp only [entries]
        cases prim with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Int.cast_natCast, h1, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia), Nat.cast_one]
        | true =>
          simp only [↓reduceIte]
          rw [Int.cast_natCast, h4, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp (hmask_sub m hm_lt hp)) with ⟨q, hq, rfl⟩
          have := h3 q hq; rw [Nat.cast_sub (by lia)]; push_cast; rfl
      have hdeg_eq : (((entries.getD m (1, 0, 1, 0, 0, 1)).2.1 : ℤ) : ℝ) =
          (block.map fun q => if q.1 ∈ maskSubset block m then (q.2 : ℝ) else 0).sum := by
        rw [Int.cast_natCast, h2, Nat.cast_list_sum, List.map_map]
        congr 1; refine List.map_congr_left fun q _ => by dsimp [Function.comp]; split_ifs <;> simp
      rw [Int.cast_mul, Int.cast_mul, habs, hw_eq, hdeg_eq]; ring
  refine ⟨hcd_nn1, hcd_nn2, ?_, ?_⟩
  · have hcd : (MS : ℝ) * (OrdS18 : ℝ) ≤ (ceilDiv (MS * OrdS18) (denomNat : ℤ) : ℝ) * (denomNat : ℝ) := by
      exact_mod_cast self_le_ceilDiv_mul (MS * OrdS18) hdenomZ_pos
    rw [le_div_iff₀ S18_real_pos]
    rw [hMS_eq] at hcd
    nlinarith [hdenomR_pos]
  · have hcd : (MM : ℝ) * (OrdS18 : ℝ) ≤ (ceilDiv (MM * OrdS18) (denomNat : ℤ) : ℝ) * (denomNat : ℝ) := by
      exact_mod_cast self_le_ceilDiv_mul (MM * OrdS18) hdenomZ_pos
    rw [le_div_iff₀ S18_real_pos]
    rw [hMM_eq] at hcd
    nlinarith [hdenomR_pos]


end BuchstabSwitchingK2.FiniteSlabs.HeadProfile16Fold47Real
