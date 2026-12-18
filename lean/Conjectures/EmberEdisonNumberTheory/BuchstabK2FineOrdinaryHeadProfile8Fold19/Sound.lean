import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.PackedArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

open HeadProfSwar

section EvalEquivalence

private lemma buildHeadMasks_invariants (block : List (ℕ × ℕ)) (h3 : ∀ q ∈ block, 3 ≤ q.1) :
    let entries := buildHeadMasks block
    let denom := (block.map (fun q => q.1 - 1)).prod
    entries.length = 2 ^ block.length ∧
    (∃ last tl, entries.reverse = last :: tl ∧ last.1 = denom) ∧
    (∀ e ∈ entries,
      0 < e.1 ∧ e.1 ∣ denom ∧ e.2.2.2.2.2 ≤ e.1 ∧
      e.2.1 ≤ (block.map Prod.snd).sum ∧
      (e.2.2.1 = 1 ∨ e.2.2.1 = -1) ∧
      e.2.2.2.1 ≤ (maxThreshUB block).1 ∧ e.2.2.2.2.1 ≤ (maxThreshUB block).2) ∧
    (entries.map (fun e => denom / e.1)).sum = (block.map Prod.fst).prod := by
  induction block using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [buildHeadMasks], ⟨(1, 0, 1, 0, 0, 1), [], by simp [buildHeadMasks]⟩,
      fun e he => by simp [buildHeadMasks, maxThreshUB] at he ⊢; rcases he with rfl; simp,
      by simp [buildHeadMasks]⟩
  | append_singleton bs item ih =>
    rcases item with ⟨p, cost⟩
    have h3_bs : ∀ q ∈ bs, 3 ≤ q.1 := fun q hq => h3 q (List.mem_append_left _ hq)
    have hp3 : 3 ≤ p := h3 (p, cost) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hlen, ⟨last0, tl0, hrev0, hlast0⟩, hinv, hsum⟩ := ih h3_bs
    have hbm : buildHeadMasks (bs ++ [(p, cost)]) =
        buildHeadMasks bs ++ (buildHeadMasks bs).map (stepMask (p, cost)) := by
      unfold buildHeadMasks; rw [List.foldl_append]; rfl
    have hmt : maxThreshUB (bs ++ [(p, cost)]) =
        (max (maxThreshUB bs).1 (max (3 * cost + 1) (cost + (maxThreshUB bs).2)),
         max (maxThreshUB bs).2 (cost + (maxThreshUB bs).1)) := by
      unfold maxThreshUB; rw [List.foldl_append]; rfl
    have hden : ((bs ++ [(p, cost)]).map (fun q => q.1 - 1)).prod =
        (bs.map (fun q => q.1 - 1)).prod * (p - 1) := by
      simp [List.map_append, List.prod_append]
    set D0 := (bs.map (fun q => q.1 - 1)).prod
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbm, List.length_append, List.length_map, hlen, List.length_append, List.length_singleton,
        pow_succ]; ring
    · refine ⟨stepMask (p, cost) last0, tl0.map (stepMask (p, cost)) ++ (buildHeadMasks bs).reverse, ?_, ?_⟩
      · rw [hbm, List.reverse_append, ← List.map_reverse, hrev0, List.map_cons, List.cons_append]
      · rw [hden]; simp [stepMask, hlast0, mul_comm]
    · intro e he
      rw [hbm, List.mem_append] at he
      rw [hden, hmt]
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rcases he with he0 | he1
      · obtain ⟨hpos, hdvd, hpc, hdeg, hsgn, htU, htL⟩ := hinv e he0
        exact ⟨hpos, dvd_mul_of_dvd_left hdvd (p - 1), hpc, by lia, hsgn,
          le_trans htU (le_max_left _ _), le_trans htL (le_max_left _ _)⟩
      · rcases List.mem_map.mp he1 with ⟨e0, he0, rfl⟩
        obtain ⟨hpos, hdvd, hpc, hdeg, hsgn, htU, htL⟩ := hinv e0 he0
        refine ⟨Nat.mul_pos (by lia) hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [mul_comm D0 (p - 1)]; exact mul_dvd_mul_left (p - 1) hdvd
        · exact Nat.mul_le_mul (by lia) hpc
        · simp [stepMask]; lia
        · simp only [stepMask]; rcases hsgn with h | h <;> simp [h]
        · simp only [stepMask]
          exact le_trans (max_le_max_left _ (Nat.add_le_add_left htL cost)) (le_max_right _ _)
        · simp only [stepMask]
          exact le_trans (Nat.add_le_add_left htU cost) (le_max_right _ _)
    · rw [hbm, hden, List.map_append, List.sum_append, List.map_map]
      have h1 : ((buildHeadMasks bs).map fun e => D0 * (p - 1) / e.1).sum =
          (p - 1) * ((buildHeadMasks bs).map fun e => D0 / e.1).sum := by
        have hcongr : (buildHeadMasks bs).map (fun e => D0 * (p - 1) / e.1) =
            (buildHeadMasks bs).map (fun e => (p - 1) * (D0 / e.1)) := by
          refine List.map_congr_left fun e he => ?_
          rcases (hinv e he).2.1 with ⟨q, hq⟩
          have hepos := (hinv e he).1
          rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hepos,
            Nat.mul_div_cancel_left _ hepos, mul_comm]
        rw [hcongr]
        clear hcongr
        induction buildHeadMasks bs with
        | nil => simp
        | cons x xs ihx => simp [ihx, mul_add]
      have h2 : ((buildHeadMasks bs).map ((fun e => D0 * (p - 1) / e.1) ∘ stepMask (p, cost))).sum =
          ((buildHeadMasks bs).map fun e => D0 / e.1).sum := by
        congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp_apply, stepMask, mul_comm D0 (p - 1), Nat.mul_div_mul_left _ _ (by lia : 0 < p - 1)]
      rw [h1, h2, hsum]
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      have : (p - 1) * (bs.map Prod.fst).prod + (bs.map Prod.fst).prod =
          (bs.map Prod.fst).prod * p := by
        zify [show 1 ≤ p by lia]; ring
      exact this

private lemma sosChunk_spec_local (hb : ℕ) (hhb : 0 < hb) :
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
            have hq1 : t / hb = 1 := Nat.div_eq_of_lt_le (by lia) (by lia)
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
            rw [hstep, show t' + 2 * hb = t' + hb * 2 by ring, Nat.add_mul_div_left _ _ hhb,
              Nat.add_mod_right]
          rw [List.getD_eq_getElem _ _ (by simp [hlo'_len, hhi_len, hrec.1, hrest2_len]; lia),
            List.getElem_append_right (by simp [hlo'_len, hhi_len]; lia),
            ← List.getD_eq_getElem _ _ (by rw [hrec.1]; simp [hlo'_len, hhi_len]; lia)]
          have hsub : t - (lo' ++ hi).length = t' := by simp [hlo'_len, hhi_len, t']; lia
          rw [hsub, hrec.2 t' ht'_lt, hdiv_eq]
          have hrest2_get : ∀ u, u < rest2.length → rest2.getD u 0 = l.getD (u + 2 * hb) 0 := fun u hu => by
            rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ (by lia)]
            simp only [rest2, rest1, List.getElem_drop]; congr 1; lia
          by_cases hpar : (t / hb) % 2 = 0
          · have ht'hb : t' + hb < rest2.length := by
              have hq_even : (t' / hb) % 2 = 0 := by rwa [hdiv_eq]
              have hq_lt : t' / hb < 2 * q' := by
                have ht'_lt' : t' < (2 * q') * hb := by rw [hrest2_len] at ht'_lt; linarith
                exact (Nat.div_lt_iff_lt_mul hhb).mpr ht'_lt'
              have hdm := Nat.div_add_mod t' hb
              have hmod_lt := Nat.mod_lt t' hhb
              have h1 : hb * (t' / hb + 2) ≤ hb * (2 * q') := Nat.mul_le_mul_left hb (by lia)
              have h2 : hb * (t' / hb + 2) = hb * (t' / hb) + hb + hb := by ring
              have h3 : 2 * hb * q' = hb * (2 * q') := by ring
              lia
            simp only [hpar, ↓reduceIte, hrest2_get t' ht'_lt, hrest2_get (t' + hb) ht'hb]
            congr 2 <;> lia
          · simp only [hpar, ↓reduceIte, hrest2_get t' ht'_lt]
            congr 1; lia

private lemma sosSuperset_spec_local (d : ℕ) (xs : List ℤ) (hlen : xs.length = 2 ^ d) :
    (sosSuperset d xs).length = 2 ^ d ∧
    ∀ m < 2 ^ d,
      (sosSuperset d xs).getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
  classical
  have hpass : ∀ (rem j : ℕ) (cur : List ℤ), j + rem = d → cur.length = 2 ^ d →
      (∀ m < 2 ^ d, cur.getD m 0 = ∑ m' ∈ Finset.range (2 ^ d),
        if (∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
           (∀ b, j ≤ b → m'.testBit b = m.testBit b)
        then xs.getD m' 0 else 0) →
      (sosSuperset.pass rem (2 ^ j) cur).length = 2 ^ d ∧
      ∀ m < 2 ^ d, (sosSuperset.pass rem (2 ^ j) cur).getD m 0 =
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then xs.getD m' 0 else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j cur hjd hcl hcur
      have hjeq : j = d := by lia
      subst j
      refine ⟨by simpa [sosSuperset.pass] using hcl, fun m hm => ?_⟩
      simp only [sosSuperset.pass]
      rw [hcur m hm]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ d := Finset.mem_range.mp hm'
      have hhi : ∀ b, d ≤ b → m'.testBit b = m.testBit b := fun b hb => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by decide) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hb))]
      have hiff : ((∀ b < d, m.testBit b = true → m'.testBit b = true) ∧
          (∀ b, d ≤ b → m'.testBit b = m.testBit b)) ↔
          (∀ b < d, m.testBit b = true → m'.testBit b = true) := ⟨And.left, fun h => ⟨h, hhi⟩⟩
      simp only [hiff]
    | succ rem' ih =>
      intro j cur hjd hcl hcur
      unfold sosSuperset.pass
      have hhb_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hlen_mul : cur.length = 2 * 2 ^ j * 2 ^ rem' := by
        rw [hcl, ← hjd, pow_add, pow_succ']; ring
      have hq_le : 2 ^ rem' ≤ cur.length + 1 := by
        have h1 : 1 ≤ 2 * 2 ^ j := by lia
        have h2 := Nat.mul_le_mul_right (2 ^ rem') h1
        lia
      have hchk := sosChunk_spec_local (2 ^ j) hhb_pos (2 ^ rem') (cur.length + 1) cur hlen_mul hq_le
      rw [show 2 ^ j * 2 = 2 ^ (j + 1) by rw [pow_succ]]
      refine ih (j + 1) _ (by lia) (hchk.1.trans hcl) fun m hm => ?_
      rw [hchk.2 m (by lia)]
      have hbit_iff : (m / 2 ^ j) % 2 = 0 ↔ m.testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false_iff_not]; lia
      by_cases hmj : m.testBit j = false
      · have hmod0 : (m / 2 ^ j) % 2 = 0 := hbit_iff.mpr hmj
        simp only [hmod0, ↓reduceIte]
        have hm2_lt : m + 2 ^ j < 2 ^ d := by
          have hq_lt : m / 2 ^ j < 2 * 2 ^ rem' := by
            rw [← hcl, hlen_mul] at hm
            exact (Nat.div_lt_iff_lt_mul hhb_pos).mpr (by rw [mul_comm, ← mul_assoc, mul_comm (2 ^ j)]; exact hm)
          have hdm := Nat.div_add_mod m (2 ^ j)
          have hmod_lt := Nat.mod_lt m hhb_pos
          have h1 : 2 ^ j * (m / 2 ^ j + 2) ≤ 2 ^ j * (2 * 2 ^ rem') := Nat.mul_le_mul_left _ (by lia)
          have h2 : 2 ^ j * (m / 2 ^ j + 2) = 2 ^ j * (m / 2 ^ j) + 2 ^ j + 2 ^ j := by ring
          have h3 : 2 * 2 ^ j * 2 ^ rem' = 2 ^ j * (2 * 2 ^ rem') := by ring
          rw [← hcl, hlen_mul]; lia
        have hbit_add : ∀ b, (m + 2 ^ j).testBit b = (decide (b = j) || m.testBit b) := fun b => by
          rw [Nat.add_comm]
          simpa [eq_comm] using testBit_two_pow_add_local j m b hmj
        rw [hcur m hm, hcur (m + 2 ^ j) hm2_lt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1_iff :
            ((∀ b < j, (m + 2 ^ j).testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = (m + 2 ^ j).testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = true ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add, hmb, Bool.or_true]),
              by simpa [hbit_add] using hr j le_rfl, fun b hb => by
                have h := hr b (by lia); rw [hbit_add] at h
                simpa [show b ≠ j by lia] using h⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨fun b hb hmb => hl b hb (by
              rw [hbit_add] at hmb; simpa [show b ≠ j by lia] using hmb), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · simp [hbit_add, hmj']
            · rw [hbit_add, hr b (by lia)]; simp [show b ≠ j by lia]
        have h0_iff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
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
        have ht_iff :
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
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
        cases hmj' : m'.testBit j <;> by_cases hP : ∀ b < j, m.testBit b = true → m'.testBit b = true <;>
          by_cases hQ : ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b <;> simp [hP]
      · have hmjt : m.testBit j = true := by cases hm_eq : m.testBit j <;> simp_all
        have hmod1 : ¬ (m / 2 ^ j) % 2 = 0 := fun h => hmj (hbit_iff.mp h)
        simp only [hmod1, ↓reduceIte]
        rw [hcur m hm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hiff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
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
  exact hpass d 0 xs (Nat.zero_add d) hlen fun m hm => by
    rw [Finset.sum_eq_single m]
    · split_ifs with h
      · rfl
      · exact absurd ⟨fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ => rfl⟩ h
    · intro m' _ hne
      split_ifs with h
      · exact absurd (Nat.eq_of_testBit_eq fun b => h.2 b (Nat.zero_le b)) hne
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot

/-- Exact `σ = 0` head-profile evaluation with strict threshold `< k` (equals `evalHeadProfileAt` at `k - 1`
    for `k > 0`, and evaluates to `(0, 0)` at `k = 0`). -/
private def evalHeadProfileLt (block : List (ℕ × ℕ)) (side : ℕ) (prim : Bool) (k : ℕ) : ℤ × ℤ :=
  let entries := buildHeadMasks block
  let denom : ℤ :=
    match entries.reverse with
    | [] => 1
    | last :: _ => (last.1 : ℤ)
  let rawCoeff : List ℤ := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if side == 0 then tU else tL
    if th < k then sgn * (denom / (ph : ℤ)) else 0
  let signed := sosSuperset block.length rawCoeff
  evalHeadProfileAt.sumW prim denom signed entries 0 0

private lemma evalHeadProfileLt_succ (block : List (ℕ × ℕ)) (side : ℕ) (prim : Bool) (k : ℕ) :
    evalHeadProfileLt block side prim (k + 1) = evalHeadProfileAt block side prim k := by
  unfold evalHeadProfileLt evalHeadProfileAt
  dsimp only
  congr 2
  refine List.map_congr_left fun e _ => ?_
  rcases e with ⟨ph, deg, sgn, tU, tL, pc⟩
  by_cases h : (if side == 0 then tU else tL) ≤ k
  · have h' : (if side == 0 then tU else tL) < k + 1 := Nat.lt_succ_iff.mpr h
    simp only [h, h', ↓reduceIte]
    cases (buildHeadMasks block).reverse <;> rfl
  · have h' : ¬ (if side == 0 then tU else tL) < k + 1 := fun hlt => h (Nat.lt_succ_iff.mp hlt)
    simp only [h, h', ↓reduceIte]

private lemma sumW_spec (prim : Bool) (denom : ℤ) :
    ∀ (sgs : List ℤ) (es : List MaskEntry) (ms mm : ℤ),
      sgs.length = es.length →
      evalHeadProfileAt.sumW prim denom sgs es ms mm =
        (ceilDiv ((ms + ∑ m ∈ Finset.range es.length,
          (Int.natAbs (sgs.getD m 0) : ℤ) *
            (if prim then ((es.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((es.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ))) * OrdS18) denom,
         ceilDiv ((mm + ∑ m ∈ Finset.range es.length,
          (Int.natAbs (sgs.getD m 0) : ℤ) *
            (if prim then ((es.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((es.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) *
            ((es.getD m (1, 0, 1, 0, 0, 1)).2.1 : ℤ)) * OrdS18) denom) := by
  intro sgs
  induction sgs with
  | nil =>
    intro es ms mm hlen
    cases es with
    | nil => simp [evalHeadProfileAt.sumW]
    | cons _ _ => simp at hlen
  | cons sg sgs' ih =>
    intro es ms mm hlen
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [evalHeadProfileAt.sumW]
      rw [ih es' _ _ hlen]
      simp only [List.length_cons, Finset.sum_range_succ']
      have h0 : (sg :: sgs').getD 0 0 = sg := rfl
      have h0e : (e :: es').getD 0 (1, 0, 1, 0, 0, 1) = e := rfl
      have hs : ∀ m, (sg :: sgs').getD (m + 1) 0 = sgs'.getD m 0 := fun _ => rfl
      have hse : ∀ m, (e :: es').getD (m + 1) (1, 0, 1, 0, 0, 1) = es'.getD m (1, 0, 1, 0, 0, 1) := fun _ => rfl
      simp only [h0, h0e, hs, hse]
      congr 2 <;> ring

private def rawPosFn (block : List (ℕ × ℕ)) (denom side k : ℕ) (j : ℕ) : ℕ :=
  let e := entryAt block (1, 0, 1, 0, 0, 1) j
  if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < k ∧ e.2.2.1 = 1 then denom / e.1 else 0

private def rawNegFn (block : List (ℕ × ℕ)) (denom side k : ℕ) (j : ℕ) : ℕ :=
  let e := entryAt block (1, 0, 1, 0, 0, 1) j
  if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < k ∧ e.2.2.1 = -1 then denom / e.1 else 0

private def sosFn (d : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ j' ∈ Finset.range (2 ^ d),
    if (∀ b < d, j.testBit b = true → j'.testBit b = true) then f j' else 0

private lemma swarStep_eq_evalHeadProfileLt
    (block : List (ℕ × ℕ)) (denom side k : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (hdot_lt : 2 ^ block.length * HALF_BIAS * (denom * max 1 (block.map Prod.snd).sum) < 2 ^ B) :
    let d := block.length
    let N := 2 ^ d
    let ws := packWeightsRec block (N * B) 1 0 1
    let allMask := (1 <<< (N * B)) - 1
    let biasVec := repLane N HALF_BIAS
    let signMask := repLane N (1 <<< SIGN_BIT)
    let curPos := packVec N (sosFn d (rawPosFn block denom side k))
    let curNeg := packVec N (sosFn d (rawNegFn block denom side k))
    let ab := absDiffPacked allMask biasVec signMask curPos curNeg
    (ceilDiv ((dotPacked N ab ws.m0 : ℤ) * OrdS18) (denom : ℤ),
     ceilDiv ((dotPacked N ab ws.d0 : ℤ) * OrdS18) (denom : ℤ)) =
      evalHeadProfileLt block side false k ∧
    (ceilDiv ((dotPacked N ab ws.mP : ℤ) * OrdS18) (denom : ℤ),
     ceilDiv ((dotPacked N ab ws.dP : ℤ) * OrdS18) (denom : ℤ)) =
      evalHeadProfileLt block side true k := by
  set d := block.length
  set N := 2 ^ d
  have hN_pos : 0 < N := Nat.two_pow_pos d
  obtain ⟨hlen_e, ⟨last, tl, hrev, hlast⟩, hinv, hsum_den⟩ := buildHeadMasks_invariants block h3
  have hlast_eq : last.1 = denom := hlast.trans hden.symm
  have hentry_mem : ∀ j < N, entryAt block (1, 0, 1, 0, 0, 1) j ∈ buildHeadMasks block := fun j _ => by
    unfold entryAt
    rw [← buildHeadMasks_eq_from]
    have hlt : bitRev d j < (buildHeadMasks block).length := by rw [hlen_e]; exact bitRev_lt d j
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  -- Total sum of `denom / e.1` over all `j < N` equals `prod_p < HALF_BIAS`
  have hsum_all :
      (∑ j ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
        (block.map Prod.fst).prod := by
    rw [← hsum_den, hden]
    have h1 : (∑ j ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
      (∑ m ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1) := by
      simpa [entryAt, buildHeadMasks_eq_from] using sum_bitRev d
        (fun m => (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1)
    rw [h1]
    have hlist : ∀ (l : List MaskEntry) (f : MaskEntry → ℕ),
        (l.map f).sum = ∑ m ∈ Finset.range l.length, f (l.getD m (1, 0, 1, 0, 0, 1)) := by
      intro l f
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
        rw [add_comm, ih]; rfl
    rw [hlist (buildHeadMasks block) _, hlen_e]
  have hsos_pos_lt : ∀ j < N, sosFn d (rawPosFn block denom side k) j < HALF_BIAS := fun j _ => by
    calc sosFn d (rawPosFn block denom side k) j
        ≤ ∑ j' ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j').1 := by
          refine Finset.sum_le_sum fun j' _ => ?_
          dsimp only [rawPosFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
      _ = (block.map Prod.fst).prod := hsum_all
      _ < HALF_BIAS := hprod_lt
  have hsos_neg_lt : ∀ j < N, sosFn d (rawNegFn block denom side k) j < HALF_BIAS := fun j _ => by
    calc sosFn d (rawNegFn block denom side k) j
        ≤ ∑ j' ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j').1 := by
          refine Finset.sum_le_sum fun j' _ => ?_
          dsimp only [rawNegFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
      _ = (block.map Prod.fst).prod := hsum_all
      _ < HALF_BIAS := hprod_lt
  have hab_eq := absDiffPacked_sound N
    (sosFn d (rawPosFn block denom side k)) (sosFn d (rawNegFn block denom side k))
    hsos_pos_lt hsos_neg_lt
  set abFn : ℕ → ℕ := fun j =>
    ((sosFn d (rawPosFn block denom side k) j : ℤ) -
     (sosFn d (rawNegFn block denom side k) j : ℤ)).natAbs
  have hab_le : ∀ j < N, abFn j ≤ HALF_BIAS := fun j hj => by
    have h1 := hsos_pos_lt j hj
    have h2 := hsos_neg_lt j hj
    dsimp only [abFn]; lia
  set Mw : ℕ := denom * max 1 (block.map Prod.snd).sum
  have hw_specs := packWeightsRec_spec block 1 0 1
  have hmax1 : 1 ≤ max 1 (block.map Prod.snd).sum := le_max_left _ _
  have hmaxS : (block.map Prod.snd).sum ≤ max 1 (block.map Prod.snd).sum := le_max_right _ _
  have hden_pos : 0 < denom := by
    rw [hden]
    have : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, 3 ≤ q.1) → 0 < (l.map (fun q => q.1 - 1)).prod := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hx := hl x List.mem_cons_self
        exact Nat.mul_pos (by lia) (ih fun q hq => hl q (List.mem_cons_of_mem x hq))
    exact this block h3
  have hw_le : ∀ j < N,
      let e := entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)
      e.1 ≤ Mw ∧ e.1 * e.2.1 ≤ Mw ∧ e.2.2.2.2.2 ≤ Mw ∧ e.2.2.2.2.2 * e.2.1 ≤ Mw := by
    intro j hj
    have he := hinv _ (hentry_mem (N - 1 - j) (by lia))
    have he1_le : (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)).1 ≤ denom :=
      Nat.le_of_dvd hden_pos (hden.symm ▸ he.2.1)
    have hpc_le : (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)).2.2.2.2.2 ≤ denom :=
      le_trans he.2.2.1 he1_le
    have hdeg_le : (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - j)).2.1 ≤ max 1 (block.map Prod.snd).sum :=
      le_trans he.2.2.2.1 hmaxS
    refine ⟨le_trans he1_le (Nat.le_mul_of_pos_right denom (by lia)),
            Nat.mul_le_mul he1_le hdeg_le,
            le_trans hpc_le (Nat.le_mul_of_pos_right denom (by lia)),
            Nat.mul_le_mul hpc_le hdeg_le⟩
  have hdot_m0 := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).1) hdot_lt
  have hdot_d0 := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).2.1) hdot_lt
  have hdot_mP := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).2.2.1) hdot_lt
  have hdot_dP := dotPacked_sound N hN_pos abFn _ HALF_BIAS Mw hab_le (fun j hj => (hw_le j hj).2.2.2) hdot_lt
  -- Connect `abFn (bitRev d m)` to `Int.natAbs ((sosSuperset d rawCoeff).getD m 0)`
  set entries := buildHeadMasks block
  set rawCoeff : List ℤ := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if side == 0 then tU else tL
    if th < k then sgn * ((denom : ℤ) / (ph : ℤ)) else 0
  have hraw_len : rawCoeff.length = N := by dsimp only [rawCoeff, entries, N]; rw [List.length_map, hlen_e]
  have hsos_spec := sosSuperset_spec_local d rawCoeff hraw_len
  have hab_match : ∀ m < N,
      abFn (bitRev d m) = Int.natAbs ((sosSuperset d rawCoeff).getD m 0) := by
    intro m hm
    rw [hsos_spec.2 m hm]
    dsimp only [abFn, sosFn]
    congr 1
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hrew := sum_bitRev d (fun j' =>
      ((if ∀ b < d, (bitRev d m).testBit b = true → j'.testBit b = true then rawPosFn block denom side k j' else 0 : ℕ) : ℤ) -
      ((if ∀ b < d, (bitRev d m).testBit b = true → j'.testBit b = true then rawNegFn block denom side k j' else 0 : ℕ) : ℤ))
    rw [← hrew]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    have hm'_lt : m' < N := Finset.mem_range.mp hm'
    by_cases hsub : ∀ b < d, m.testBit b = true → m'.testBit b = true
    · have hsub' : ∀ b < d, (bitRev d m).testBit b = true → (bitRev d m').testBit b = true :=
        (bitRev_superset_iff d m m').mp hsub
      simp only [eq_true hsub, eq_true hsub', ↓reduceIte]
      have hget_raw : rawCoeff.getD m' 0 =
          let e := entries.getD m' (1, 0, 1, 0, 0, 1)
          let th := if side == 0 then e.2.2.2.1 else e.2.2.2.2.1
          if th < k then e.2.2.1 * ((denom : ℤ) / (e.1 : ℤ)) else 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hraw_len]; exact hm'_lt),
          List.getD_eq_getElem _ _ (by rw [hlen_e]; exact hm'_lt)]
        simp [rawCoeff]
      rw [hget_raw]
      have he_eq : entryAt block (1, 0, 1, 0, 0, 1) (bitRev d m') = entries.getD m' (1, 0, 1, 0, 0, 1) := by
        unfold entryAt
        rw [← buildHeadMasks_eq_from, bitRev_invol d m' hm'_lt]
      dsimp only [rawPosFn, rawNegFn]
      rw [he_eq]
      set e := entries.getD m' (1, 0, 1, 0, 0, 1)
      have hsgn := (hinv e (by
        dsimp only [e]
        rw [List.getD_eq_getElem _ _ (by rw [hlen_e]; exact hm'_lt)]
        exact List.getElem_mem _)).2.2.2.2.1
      have hdiv_cast : ((denom / e.1 : ℕ) : ℤ) = (denom : ℤ) / (e.1 : ℤ) := Int.natCast_ediv denom e.1
      set th := if side == 0 then e.2.2.2.1 else e.2.2.2.2.1
      by_cases hth : th < k
      · rcases hsgn with h1 | h1 <;> simp [hth, h1, hdiv_cast]
      · simp [hth]
    · have hsub' : ¬ (∀ b < d, (bitRev d m).testBit b = true → (bitRev d m').testBit b = true) :=
        fun h => hsub ((bitRev_superset_iff d m m').mpr h)
      simp only [eq_false hsub, eq_false hsub', ↓reduceIte, Nat.cast_zero, sub_self]
  -- Helper matching a `dotPacked` sum with `sumW`
  have hsum_bridge : ∀ (G : MaskEntry → ℕ),
      ((∑ j ∈ Finset.range N,
        abFn j * G (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range N,
        (Int.natAbs ((sosSuperset d rawCoeff).getD m 0) : ℤ) *
          (G (entries.getD m (1, 0, 1, 0, 0, 1)) : ℤ) := by
    intro G
    rw [Nat.cast_sum]
    have h1 := sum_bitRev d (fun j =>
      ((abFn j * G (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))) : ℕ) : ℤ))
    rw [← h1]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hbr_lt : bitRev d m < N := bitRev_lt d m
    rw [show N - 1 - (N - 1 - bitRev d m) = bitRev d m by lia, Nat.cast_mul, hab_match m hm_lt]
    have he_eq : entryAt block (1, 0, 1, 0, 0, 1) (bitRev d m) = entries.getD m (1, 0, 1, 0, 0, 1) := by
      unfold entryAt; rw [← buildHeadMasks_eq_from, bitRev_invol d m hm_lt]
    rw [he_eq]
  -- Close both `prim = false` and `prim = true`
  have heval_eq : ∀ prim : Bool,
      evalHeadProfileLt block side prim k =
        (ceilDiv ((∑ m ∈ Finset.range N,
          (Int.natAbs ((sosSuperset d rawCoeff).getD m 0) : ℤ) *
            (if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ))) * OrdS18) (denom : ℤ),
         ceilDiv ((∑ m ∈ Finset.range N,
          (Int.natAbs ((sosSuperset d rawCoeff).getD m 0) : ℤ) *
            (if prim then ((entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 : ℤ)
             else ((entries.getD m (1, 0, 1, 0, 0, 1)).1 : ℤ)) *
            ((entries.getD m (1, 0, 1, 0, 0, 1)).2.1 : ℤ)) * OrdS18) (denom : ℤ)) := by
    intro prim
    unfold evalHeadProfileLt
    dsimp only
    rw [show (buildHeadMasks block).reverse = last :: tl from hrev]
    dsimp only
    rw [hlast_eq]
    have hsw := sumW_spec prim (denom : ℤ) (sosSuperset d rawCoeff) entries 0 0
      (by rw [hsos_spec.1, hlen_e])
    rw [hlen_e, zero_add, zero_add] at hsw
    exact hsw
  dsimp only
  rw [hab_eq, hw_specs.1, hw_specs.2.1, hw_specs.2.2.1, hw_specs.2.2.2,
    hdot_m0, hdot_d0, hdot_mP, hdot_dP, heval_eq false, heval_eq true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · rw [hsum_bridge (fun e => e.1)]
  · rw [show ((∑ j ∈ Finset.range N, abFn j * ((entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).1 *
      (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).2.1) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range N, ↑((sosSuperset d rawCoeff).getD m 0).natAbs *
        ↑(entries.getD m (1, 0, 1, 0, 0, 1)).1 * ↑(entries.getD m (1, 0, 1, 0, 0, 1)).2.1 from by
      simpa [Nat.cast_mul, mul_assoc] using hsum_bridge (fun e => e.1 * e.2.1)]
  · rw [hsum_bridge (fun e => e.2.2.2.2.2)]
  · rw [show ((∑ j ∈ Finset.range N, abFn j * ((entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).2.2.2.2.2 *
      (entryAt block (1, 0, 1, 0, 0, 1) (N - 1 - (N - 1 - j))).2.1) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range N, ↑((sosSuperset d rawCoeff).getD m 0).natAbs *
        ↑(entries.getD m (1, 0, 1, 0, 0, 1)).2.2.2.2.2 * ↑(entries.getD m (1, 0, 1, 0, 0, 1)).2.1 from by
      simpa [Nat.cast_mul, mul_assoc] using hsum_bridge (fun e => e.2.2.2.2.2 * e.2.1)]

private lemma rawPosFn_succ (block : List (ℕ × ℕ)) (denom side k j : ℕ) :
    rawPosFn block denom side (k + 1) j =
      rawPosFn block denom side k j +
        (let e := entryAt block (1, 0, 1, 0, 0, 1) j
         if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = 1 then denom / e.1 else 0) := by
  dsimp only [rawPosFn]
  set th := if side == 0 then (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.1
            else (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.2.1
  by_cases hlt : th < k
  · have h1 : th < k + 1 := by lia
    have h2 : th ≠ k := by lia
    simp [hlt, h1, h2]
  · by_cases heq : th = k
    · have h1 : th < k + 1 := by lia
      simp only [eq_false hlt, eq_true heq, eq_true h1, ↓reduceIte, true_and, false_and, Nat.zero_add]
    · have h1 : ¬ th < k + 1 := by lia
      simp only [eq_false hlt, eq_false heq, eq_false h1, ↓reduceIte, false_and, Nat.add_zero]

private lemma rawNegFn_succ (block : List (ℕ × ℕ)) (denom side k j : ℕ) :
    rawNegFn block denom side (k + 1) j =
      rawNegFn block denom side k j +
        (let e := entryAt block (1, 0, 1, 0, 0, 1) j
         if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = -1 then denom / e.1 else 0) := by
  dsimp only [rawNegFn]
  set th := if side == 0 then (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.1
            else (entryAt block (1, 0, 1, 0, 0, 1) j).2.2.2.2.1
  by_cases hlt : th < k
  · have h1 : th < k + 1 := by lia
    have h2 : th ≠ k := by lia
    simp [hlt, h1, h2]
  · by_cases heq : th = k
    · have h1 : th < k + 1 := by lia
      simp only [eq_false hlt, eq_true heq, eq_true h1, ↓reduceIte, true_and, false_and, Nat.zero_add]
    · have h1 : ¬ th < k + 1 := by lia
      simp only [eq_false hlt, eq_false heq, eq_false h1, ↓reduceIte, false_and, Nat.add_zero]

private lemma packVec_eq_zero_iff_all_zero (N : ℕ) (f : ℕ → ℕ) (h0 : packVec N f = 0) :
    ∀ j < N, f j = 0 := by
  intro j hj
  by_contra hne
  have hpos : 0 < f j * (2 ^ B) ^ j := Nat.mul_pos (Nat.pos_of_ne_zero hne) (pow_pos (Nat.two_pow_pos B) j)
  have hle : f j * (2 ^ B) ^ j ≤ packVec N f :=
    Finset.single_le_sum (f := fun i => f i * (2 ^ B) ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  lia

private lemma sos_apply_of_dom (block : List (ℕ × ℕ)) (denom : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (f : ℕ → ℕ)
    (hf : ∀ j < 2 ^ block.length, f j ≤ denom / (entryAt block (1, 0, 1, 0, 0, 1) j).1) :
    (if packVec (2 ^ block.length) f == 0 then 0
     else sosWithMasks (mkHiMasks block.length) (packVec (2 ^ block.length) f)) =
      packVec (2 ^ block.length) (sosFn block.length f) := by
  set d := block.length
  set N := 2 ^ d
  obtain ⟨hlen_e, _, _, hsum_den⟩ := buildHeadMasks_invariants block h3
  have hsum_all :
      (∑ j ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
        (block.map Prod.fst).prod := by
    rw [← hsum_den, hden]
    have h1 : (∑ j ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / (entryAt block (1, 0, 1, 0, 0, 1) j).1) =
      (∑ m ∈ Finset.range N,
        (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1) := by
      simpa [entryAt, buildHeadMasks_eq_from] using sum_bitRev d
        (fun m => (block.map (fun q => q.1 - 1)).prod / ((buildHeadMasks block).getD m (1, 0, 1, 0, 0, 1)).1)
    rw [h1]
    have hlist : ∀ (l : List MaskEntry) (g : MaskEntry → ℕ),
        (l.map g).sum = ∑ m ∈ Finset.range l.length, g (l.getD m (1, 0, 1, 0, 0, 1)) := by
      intro l g
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
        rw [add_comm, ih]; rfl
    rw [hlist (buildHeadMasks block) _, hlen_e]
  have hlt : ∀ m < N, sosFn d f m < 2 ^ B := fun m _ => by
    calc sosFn d f m ≤ ∑ j' ∈ Finset.range N, denom / (entryAt block (1, 0, 1, 0, 0, 1) j').1 := by
          refine Finset.sum_le_sum fun j' hj' => ?_
          split_ifs
          · exact hf j' (Finset.mem_range.mp hj')
          · exact Nat.zero_le _
      _ = (block.map Prod.fst).prod := hsum_all
      _ < HALF_BIAS := hprod_lt
      _ < 2 ^ B := halfBias_lt_two_pow_B
  by_cases h0 : (packVec N f == 0) = true
  · simp only [h0, ↓reduceIte]
    have hf0 := packVec_eq_zero_iff_all_zero N f (beq_iff_eq.mp h0)
    symm
    rw [show (0 : ℕ) = packVec N (fun _ => 0) by simp [packVec, packW]]
    refine packW_congr fun m _ => ?_
    dsimp only [sosFn]
    refine Finset.sum_eq_zero fun j' hj' => ?_
    split_ifs
    · exact hf0 j' (Finset.mem_range.mp hj')
    · rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact sosWithMasks_sound d f hlt

private lemma sos_step_add_pos (block : List (ℕ × ℕ)) (denom side k : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS) :
    let d := block.length
    let N := 2 ^ d
    let vP := packVec N (fun j =>
      let e := entryAt block (1, 0, 1, 0, 0, 1) j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = 1 then denom / e.1 else 0)
    (if vP == 0 then packVec N (sosFn d (rawPosFn block denom side k))
     else packVec N (sosFn d (rawPosFn block denom side k)) + sosWithMasks (mkHiMasks d) vP) =
      packVec N (sosFn d (rawPosFn block denom side (k + 1))) := by
  dsimp only
  set d := block.length
  set N := 2 ^ d
  set fP : ℕ → ℕ := fun j =>
    let e := entryAt block (1, 0, 1, 0, 0, 1) j
    if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = 1 then denom / e.1 else 0
  have hsos := sos_apply_of_dom block denom h3 hden hprod_lt fP
    (fun j _ => by dsimp only [fP]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  have hsum :
      packVec N (sosFn d (rawPosFn block denom side k)) + packVec N (sosFn d fP) =
        packVec N (sosFn d (rawPosFn block denom side (k + 1))) := by
    rw [packW_add]
    refine packW_congr fun m _ => ?_
    dsimp only [sosFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hsub : ∀ b < d, m.testBit b = true → j'.testBit b = true
    · simp only [eq_true hsub, ↓reduceIte]
      exact (rawPosFn_succ block denom side k j').symm
    · simp only [eq_false hsub, ↓reduceIte, Nat.add_zero]
  change (if (packVec N fP == 0) = true then 0 else sosWithMasks (mkHiMasks d) (packVec N fP)) =
    packVec N (sosFn d fP) at hsos
  by_cases hz : (packVec N fP == 0) = true
  · simp only [hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos, Nat.add_zero]
  · simp only [eq_false hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos]

private lemma sos_step_add_neg (block : List (ℕ × ℕ)) (denom side k : ℕ)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS) :
    let d := block.length
    let N := 2 ^ d
    let vN := packVec N (fun j =>
      let e := entryAt block (1, 0, 1, 0, 0, 1) j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = -1 then denom / e.1 else 0)
    (if vN == 0 then packVec N (sosFn d (rawNegFn block denom side k))
     else packVec N (sosFn d (rawNegFn block denom side k)) + sosWithMasks (mkHiMasks d) vN) =
      packVec N (sosFn d (rawNegFn block denom side (k + 1))) := by
  dsimp only
  set d := block.length
  set N := 2 ^ d
  set fN : ℕ → ℕ := fun j =>
    let e := entryAt block (1, 0, 1, 0, 0, 1) j
    if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = k ∧ e.2.2.1 = -1 then denom / e.1 else 0
  have hsos := sos_apply_of_dom block denom h3 hden hprod_lt fN
    (fun j _ => by dsimp only [fN]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  have hsum :
      packVec N (sosFn d (rawNegFn block denom side k)) + packVec N (sosFn d fN) =
        packVec N (sosFn d (rawNegFn block denom side (k + 1))) := by
    rw [packW_add]
    refine packW_congr fun m _ => ?_
    dsimp only [sosFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hsub : ∀ b < d, m.testBit b = true → j'.testBit b = true
    · simp only [eq_true hsub, ↓reduceIte]
      exact (rawNegFn_succ block denom side k j').symm
    · simp only [eq_false hsub, ↓reduceIte, Nat.add_zero]
  change (if (packVec N fN == 0) = true then 0 else sosWithMasks (mkHiMasks d) (packVec N fN)) =
    packVec N (sosFn d fN) at hsos
  by_cases hz : (packVec N fN == 0) = true
  · simp only [hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos, Nat.add_zero]
  · simp only [eq_false hz, ↓reduceIte] at hsos ⊢
    rw [← hsum, ← hsos]

private lemma sweepSlice_sound
    (block : List (ℕ × ℕ)) (denom side kLo kHi : ℕ) (prof0 profP : List (ℤ × ℤ))
    (masks : List (ℕ × ℕ)) (allMask biasVec signMask : ℕ) (ws : W4)
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (hdot_lt : 2 ^ block.length * HALF_BIAS * (denom * max 1 (block.map Prod.snd).sum) < 2 ^ B)
    (hws : ws = packWeightsRec block (2 ^ block.length * B) 1 0 1)
    (hmasks : masks = mkHiMasks block.length)
    (hallMask : allMask = (1 <<< (2 ^ block.length * B)) - 1)
    (hbiasVec : biasVec = repLane (2 ^ block.length) HALF_BIAS)
    (hsignMask : signMask = repLane (2 ^ block.length) (1 <<< SIGN_BIT)) :
    ∀ (p0 pP : List (ℤ × ℤ)) (k : ℕ) (bs : List BucketNode) (m0 d0 mP dP : ℤ),
      p0.length = pP.length →
      kLo ≤ k →
      k + p0.length = kHi + 1 →
      (∀ j < p0.length, p0.getD j (0, 0) = prof0.getD (k + j) (0, 0) ∧
                        pP.getD j (0, 0) = profP.getD (k + j) (0, 0)) →
      bs.Pairwise (fun a b => a.t < b.t) →
      (∀ b ∈ bs, k ≤ b.t ∧ b.t ≤ kHi) →
      (∀ t, k ≤ t → t ≤ kHi →
        buckPosAt bs t = packVec (2 ^ block.length) (fun j =>
          let e := entryAt block (1, 0, 1, 0, 0, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
        buckNegAt bs t = packVec (2 ^ block.length) (fun j =>
          let e := entryAt block (1, 0, 1, 0, 0, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0)) →
      (m0, d0) = evalHeadProfileLt block side false k →
      (mP, dP) = evalHeadProfileLt block side true k →
      sweepSlice denom (2 ^ block.length) masks allMask biasVec signMask ws
        k (packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)))
          (packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)))
          m0 d0 mP dP bs p0 pP = true →
      ∀ j < p0.length,
        prof0.getD (k + j) (0, 0) = evalHeadProfileAt block side false (k + j) ∧
        profP.getD (k + j) (0, 0) = evalHeadProfileAt block side true (k + j) := by
  intro p0
  induction p0 with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; simp at hj
  | cons q0 r0 ih =>
    intro pP k bs m0 d0 mP dP hlen hklo hkend hslice hsort hbr hbat hm0 hmP hsw
    cases pP with
    | nil => simp at hlen
    | cons qP rP =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hq_eq := hslice 0 (by simp)
      have hq0_eq : q0 = prof0.getD k (0, 0) := by simpa using hq_eq.1
      have hqP_eq : qP = profP.getD k (0, 0) := by simpa using hq_eq.2
      have hslice_tl : ∀ j < r0.length,
          r0.getD j (0, 0) = prof0.getD (k + 1 + j) (0, 0) ∧
          rP.getD j (0, 0) = profP.getD (k + 1 + j) (0, 0) := fun j hj => by
        have := hslice (j + 1) (by simp only [List.length_cons]; lia)
        simpa [show k + (j + 1) = k + 1 + j by lia] using this
      have hk_le_hi : k ≤ kHi := by simp only [List.length_cons] at hkend; lia
      have hkend_next : k + 1 + r0.length = kHi + 1 := by simp only [List.length_cons] at hkend; lia
      have hno_buck :
          buckPosAt bs k = 0 → buckNegAt bs k = 0 →
          (((m0 == q0.1) && (d0 == q0.2) && (mP == qP.1) && (dP == qP.2) &&
            sweepSlice denom (2 ^ block.length) masks allMask biasVec signMask ws (k + 1)
              (packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)))
              (packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)))
              m0 d0 mP dP bs r0 rP) = true) →
          (∀ b ∈ bs, k + 1 ≤ b.t ∧ b.t ≤ kHi) →
          ∀ j < (q0 :: r0).length,
            prof0.getD (k + j) (0, 0) = evalHeadProfileAt block side false (k + j) ∧
            profP.getD (k + j) (0, 0) = evalHeadProfileAt block side true (k + j) := by
        intro hbp0 hbn0 hcond hbr_next
        have hpos_zero := packVec_eq_zero_iff_all_zero (2 ^ block.length) _ ((hbat k le_rfl hk_le_hi).1.symm.trans hbp0)
        have hneg_zero := packVec_eq_zero_iff_all_zero (2 ^ block.length) _ ((hbat k le_rfl hk_le_hi).2.symm.trans hbn0)
        have hrawP_eq : packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side (k + 1))) =
            packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)) := by
          refine packW_congr fun m _ => Finset.sum_congr rfl fun j' hj' => ?_
          rw [rawPosFn_succ, hpos_zero j' (Finset.mem_range.mp hj'), Nat.add_zero]
        have hrawN_eq : packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side (k + 1))) =
            packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)) := by
          refine packW_congr fun m _ => Finset.sum_congr rfl fun j' hj' => ?_
          rw [rawNegFn_succ, hneg_zero j' (Finset.mem_range.mp hj'), Nat.add_zero]
        have hstep_k := swarStep_eq_evalHeadProfileLt block denom side k h3 hden hprod_lt hdot_lt
        have hstep_k1 := swarStep_eq_evalHeadProfileLt block denom side (k + 1) h3 hden hprod_lt hdot_lt
        have hev0_eq : evalHeadProfileLt block side false (k + 1) = evalHeadProfileLt block side false k := by
          rw [← hstep_k.1, ← hstep_k1.1, hrawP_eq, hrawN_eq]
        have hevP_eq : evalHeadProfileLt block side true (k + 1) = evalHeadProfileLt block side true k := by
          rw [← hstep_k.2, ← hstep_k1.2, hrawP_eq, hrawN_eq]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hm0q, hd0q⟩, hmPq⟩, hdPq⟩, hsw_next⟩
        rw [← hrawP_eq, ← hrawN_eq] at hsw_next
        have hrec := ih rP (k + 1) bs m0 d0 mP dP hlen (by lia) hkend_next
          hslice_tl hsort hbr_next (fun t ht1 ht2 => hbat t (by lia) ht2)
          (hm0.trans hev0_eq.symm) (hmP.trans hevP_eq.symm) hsw_next
        intro j hj
        cases j with
        | zero =>
          rw [Nat.add_zero, ← hq0_eq, ← hqP_eq, ← evalHeadProfileLt_succ, ← evalHeadProfileLt_succ,
            hev0_eq, hevP_eq, ← hm0, ← hmP]
          exact ⟨Prod.ext hm0q.symm hd0q.symm, Prod.ext hmPq.symm hdPq.symm⟩
        | succ j' =>
          have hj' : j' < r0.length := by simp only [List.length_cons] at hj; lia
          simpa [show k + (j' + 1) = k + 1 + j' by lia] using hrec j' hj'
      cases hbs : bs with
      | nil =>
        simp only [hbs, sweepSlice] at hsw
        exact hno_buck (by simp [hbs, buckPosAt]) (by simp [hbs, buckNegAt]) (hbs ▸ hsw) (by simp [hbs])
      | cons b bs1 =>
        simp only [hbs, sweepSlice] at hsw
        by_cases hbt : (b.t == k) = true
        · simp only [hbt, ↓reduceIte] at hsw
          have hbt_eq : b.t = k := beq_iff_eq.mp hbt
          have hbp_eq : b.pos = buckPosAt (b :: bs1) k := by simp [buckPosAt, hbt]
          have hbn_eq : b.neg = buckNegAt (b :: bs1) k := by simp [buckNegAt, hbt]
          have hbatk := hbat k le_rfl hk_le_hi
          rw [hbs] at hbatk
          have hnp_let :
              (if b.pos == 0 then packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k))
               else packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side k)) + sosWithMasks masks b.pos) =
              packVec (2 ^ block.length) (sosFn block.length (rawPosFn block denom side (k + 1))) := by
            rw [hbp_eq, hbatk.1, hmasks]
            exact sos_step_add_pos block denom side k h3 hden hprod_lt
          have hnn_let :
              (if b.neg == 0 then packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k))
               else packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side k)) + sosWithMasks masks b.neg) =
              packVec (2 ^ block.length) (sosFn block.length (rawNegFn block denom side (k + 1))) := by
            rw [hbn_eq, hbatk.2, hmasks]
            exact sos_step_add_neg block denom side k h3 hden hprod_lt
          rw [hnp_let, hnn_let] at hsw
          simp only [Bool.and_eq_true, beq_iff_eq] at hsw
          rcases hsw with ⟨⟨⟨⟨hnm0, hnd0⟩, hnmP⟩, hndP⟩, hsw_next⟩
          have hstep_k1 := swarStep_eq_evalHeadProfileLt block denom side (k + 1) h3 hden hprod_lt hdot_lt
          dsimp only at hstep_k1
          rw [← hws, ← hallMask, ← hbiasVec, ← hsignMask] at hstep_k1
          have hsort1 := (List.pairwise_cons.mp (hbs ▸ hsort))
          have hbr1 : ∀ c ∈ bs1, k + 1 ≤ c.t ∧ c.t ≤ kHi := fun c hc =>
            ⟨by have := hsort1.1 c hc; lia, (hbr c (hbs ▸ List.mem_cons_of_mem b hc)).2⟩
          have hbat1 : ∀ t, k + 1 ≤ t → t ≤ kHi →
              buckPosAt bs1 t = packVec (2 ^ block.length) (fun j =>
                let e := entryAt block (1, 0, 1, 0, 0, 1) j
                if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
              buckNegAt bs1 t = packVec (2 ^ block.length) (fun j =>
                let e := entryAt block (1, 0, 1, 0, 0, 1) j
                if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0) := by
            intro t ht1 ht2
            have hne : (b.t == t) = false := beq_false_of_ne (by lia)
            have hb' := hbat t (by lia) ht2
            simpa [hbs, buckPosAt, buckNegAt, List.find?_cons, hne] using hb'
          have hrec := ih rP (k + 1) bs1 _ _ _ _ hlen (by lia) hkend_next
            hslice_tl hsort1.2 hbr1 hbat1 hstep_k1.1 hstep_k1.2 hsw_next
          intro j hj
          cases j with
          | zero =>
            rw [Nat.add_zero, ← hq0_eq, ← hqP_eq, ← evalHeadProfileLt_succ, ← evalHeadProfileLt_succ,
              ← hstep_k1.1, ← hstep_k1.2]
            exact ⟨Prod.ext hnm0.symm hnd0.symm, Prod.ext hnmP.symm hndP.symm⟩
          | succ j' =>
            have hj' : j' < r0.length := by simp only [List.length_cons] at hj; lia
            simpa [show k + (j' + 1) = k + 1 + j' by lia] using hrec j' hj'
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte] at hsw
          have hbt_gt : k < b.t := by
            have hge := (hbr b (hbs ▸ List.mem_cons_self)).1
            have hne : b.t ≠ k := fun h => hbt (beq_iff_eq.mpr h)
            lia
          have hbr_next : ∀ c ∈ b :: bs1, k + 1 ≤ c.t ∧ c.t ≤ kHi := fun c hc => by
            have hrc := hbr c (hbs ▸ hc)
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨by lia, hrc.2⟩
            · have := (List.pairwise_cons.mp (hbs ▸ hsort)).1 c hc'
              exact ⟨by lia, hrc.2⟩
          exact hno_buck (hbs ▸ buckPosAt_cons_of_lt (hbs ▸ hsort) hbt_gt)
            (hbs ▸ buckNegAt_cons_of_lt (hbs ▸ hsort) hbt_gt) (hbs ▸ hsw) (hbs ▸ hbr_next)

theorem checkSlice_sound
    (block : List (ℕ × ℕ)) (denom side kLo kHi : ℕ) (prof0 profP : List (ℤ × ℤ))
    (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (hden : denom = (block.map (fun q => q.1 - 1)).prod)
    (hprod_lt : (block.map Prod.fst).prod < HALF_BIAS)
    (hdot_lt : 2 ^ block.length * HALF_BIAS * (denom * max 1 (block.map Prod.snd).sum) < 2 ^ B)
    (hlo_le : kLo ≤ kHi) (hhi0 : kHi < prof0.length) (hhiP : kHi < profP.length)
    (hchk : checkSlice block denom side kLo kHi prof0 profP = true) :
    ∀ k, kLo ≤ k → k ≤ kHi →
      prof0.getD k (0, 0) = evalHeadProfileAt block side false k ∧
      profP.getD k (0, 0) = evalHeadProfileAt block side true k := by
  set d := block.length
  set N := 2 ^ d
  obtain ⟨ws, hws⟩ : ∃ x, x = packWeightsRec block (N * B) 1 0 1 := ⟨_, rfl⟩
  obtain ⟨masks, hmasks⟩ : ∃ x, x = mkHiMasks d := ⟨_, rfl⟩
  obtain ⟨allMask, hallMask⟩ : ∃ x, x = (1 <<< (N * B)) - 1 := ⟨_, rfl⟩
  obtain ⟨biasVec, hbiasVec⟩ : ∃ x, x = repLane N HALF_BIAS := ⟨_, rfl⟩
  obtain ⟨signMask, hsignMask⟩ : ∃ x, x = repLane N (1 <<< SIGN_BIT) := ⟨_, rfl⟩
  obtain ⟨bucksAll, hbucksAll⟩ : ∃ x, x = buildBucketsRange side denom kLo kHi block (N * B) 1 true 0 0 := ⟨_, rfl⟩
  have hrawLt := buildRawLt_spec side denom kLo block 1 true 0 0
  have hbucks := buildBucketsRange_spec side denom kLo kHi block 1 true 0 0
  unfold checkSlice at hchk
  dsimp only at hchk
  rw [show (1 <<< block.length) = N from one_shiftLeft_eq_pow block.length,
    ← hws, ← hmasks, ← hallMask, ← hbiasVec, ← hsignMask, ← hbucksAll] at hchk
  have hcurP0 :
      (if (buildRawLt side denom kLo block (N * B) 1 true 0 0).pos == 0 then 0
       else sosWithMasks masks (buildRawLt side denom kLo block (N * B) 1 true 0 0).pos) =
      packVec N (sosFn d (rawPosFn block denom side kLo)) := by
    rw [hrawLt.1, hmasks]
    exact sos_apply_of_dom block denom h3 hden hprod_lt (rawPosFn block denom side kLo)
      (fun j _ => by dsimp only [rawPosFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  have hcurN0 :
      (if (buildRawLt side denom kLo block (N * B) 1 true 0 0).neg == 0 then 0
       else sosWithMasks masks (buildRawLt side denom kLo block (N * B) 1 true 0 0).neg) =
      packVec N (sosFn d (rawNegFn block denom side kLo)) := by
    rw [hrawLt.2, hmasks]
    exact sos_apply_of_dom block denom h3 hden hprod_lt (rawNegFn block denom side kLo)
      (fun j _ => by dsimp only [rawNegFn]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _)
  rw [hcurP0, hcurN0] at hchk
  have hstep0 := swarStep_eq_evalHeadProfileLt block denom side kLo h3 hden hprod_lt hdot_lt
  dsimp only at hstep0 hbucks
  rw [← hws, ← hallMask, ← hbiasVec, ← hsignMask] at hstep0
  rw [← hbucksAll] at hbucks
  set p0Slice := (prof0.drop kLo).take (kHi - kLo + 1)
  set pPSlice := (profP.drop kLo).take (kHi - kLo + 1)
  have hp0_len : p0Slice.length = kHi - kLo + 1 := by
    simp only [p0Slice, List.length_take, List.length_drop]; lia
  have hpP_len : pPSlice.length = kHi - kLo + 1 := by
    simp only [pPSlice, List.length_take, List.length_drop]; lia
  have hslice_get : ∀ j < p0Slice.length,
      p0Slice.getD j (0, 0) = prof0.getD (kLo + j) (0, 0) ∧
      pPSlice.getD j (0, 0) = profP.getD (kLo + j) (0, 0) := fun j hj => by
    have hj0 : kLo + j < prof0.length := by lia
    have hjP : j < pPSlice.length := by lia
    have hjP0 : kLo + j < profP.length := by lia
    constructor
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj0]
      simp [p0Slice]
    · rw [List.getD_eq_getElem _ _ hjP, List.getD_eq_getElem _ _ hjP0]
      simp [pPSlice]
  have hall := sweepSlice_sound block denom side kLo kHi prof0 profP masks allMask biasVec signMask ws
    h3 hden hprod_lt hdot_lt hws hmasks hallMask hbiasVec hsignMask
    p0Slice pPSlice kLo bucksAll _ _ _ _
    (hp0_len.trans hpP_len.symm) le_rfl (by rw [hp0_len]; lia) hslice_get hbucks.1 hbucks.2.1 hbucks.2.2
    hstep0.1 hstep0.2 hchk
  intro k hk1 hk2
  have hj : k - kLo < p0Slice.length := by lia
  simpa [show kLo + (k - kLo) = k by lia] using hall (k - kLo) hj

theorem evalHeadProfileAt_saturate (block : List (ℕ × ℕ)) (h3 : ∀ q ∈ block, 3 ≤ q.1)
    (side : ℕ) (prim : Bool) (kMax k : ℕ)
    (hmax : (if side == 0 then (maxThreshUB block).1 else (maxThreshUB block).2) ≤ kMax)
    (hk : kMax ≤ k) :
    evalHeadProfileAt block side prim kMax = evalHeadProfileAt block side prim k := by
  unfold evalHeadProfileAt
  dsimp only
  have hinv := (buildHeadMasks_invariants block h3).2.2.1
  congr 2
  refine List.map_congr_left fun e he => ?_
  obtain ⟨_, _, _, _, _, htU, htL⟩ := hinv e he
  rcases e with ⟨ph, deg, sgn, tU, tL, pc⟩
  have hth_le : (if side == 0 then tU else tL) ≤ kMax := by
    split_ifs at hmax ⊢ <;> lia
  have hth_le' : (if side == 0 then tU else tL) ≤ k := le_trans hth_le hk
  simp only [hth_le, hth_le', ↓reduceIte]

end EvalEquivalence

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof
