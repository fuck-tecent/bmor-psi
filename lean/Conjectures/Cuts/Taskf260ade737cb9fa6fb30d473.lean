import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.RowsProof
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine5D
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3CD
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Fine3E
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod47E
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod43B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod41A3
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod37C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod31A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod31A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod29B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23Ev
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23Od
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod23C
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod19A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod17A1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod17A2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod13A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod11B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod7A
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod7B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod1317B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod1931B
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Mod3741B

open scoped BigOperators
noncomputable section

namespace F260
namespace Fine35
open Finset PackedWord HistSieve RowSieve UBound FastUnpack PowerEngine Stream MicroGrid WheelCert
noncomputable section

theorem buildFineH1Slab_eq {d w : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hw : 16 ≤ w)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    buildFineH1Slab 3 d w rows = buildFineH1 d w rows := by
  have hbase := buildFineH1_sound hd1 hd2 hw hmono hlen hrows
  interval_cases d
  · set sp := fineSpec 1
    set cls := fineClasses 1
    let F (a i : ℕ) := cntW9 sp.q (leftF 1 (origF 1 + i)) (endpointF 1 (origF 1 + i)) a
    have ha_lt : ∀ c < 4, elemIdx sp c < sp.q := fun c hc => by
      dsimp [sp, fineSpec, spec5F]; interval_cases c <;> decide
    have hcnt : ∀ c (hc : c < 4) i (hi : i < 468 * NROW),
        (if c = 0 then F cls.1 i else if c = 1 then F cls.2.1 i else if c = 2 then F cls.2.2.1 i else F cls.2.2.2 i) =
        countQ sp.q BCUT (binF 1) 1 (elemIdx sp c) (origF 1 + i) := fun c hc i hi => by
      have hsel := fineClasses_eq_elemIdx (d := 1) (c := c) (by decide) (by decide) (by simpa [fineSpec, spec5F] using hc)
      have h1 := cntW9_eq_countQ1F (d := 1) (q := sp.q) (a := elemIdx sp c) (j := origF 1 + i)
        (by decide) (by decide) hmono (ha_lt c hc) (Nat.le_add_right _ _) (by simpa [nRowsF] using Nat.add_lt_add_left hi (origF 1))
      dsimp only [F, cls]
      rw [← h1, ← hsel]; split_ifs <;> rfl
    have hrv : ∀ r (hr : r < 468),
        let b := bF 1 r
        rows.getD r 0 = word (2 ^ (4 * b)) NROW (fun j => pack4Fn b (F cls.1) (F cls.2.1) (F cls.2.2.1) (F cls.2.2.2) (r * NROW + j)) ∧
        ∀ j < NROW, F cls.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.1 (r * NROW + j) < 2 ^ b ∧
          F cls.2.2.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.2.2 (r * NROW + j) < 2 ^ b := fun r hr => by
      obtain ⟨heq, hlt⟩ := hrows r (by simpa [nRowsF] using hr)
      refine ⟨heq.trans (word_congr fun j _ => by dsimp only [F, pack4Fn, sp, cls]; simp only [add_assoc]), fun j hj => by
        have := hlt j hj; dsimp only [F, sp, cls]; simpa only [add_assoc] using this⟩
    have hlen468 : rows.length = 468 := by simpa [nRowsF] using hlen
    have hsp_phi : sp.phi = 4 := by decide
    refine List.ext_getElem (by simp [buildFineH1Slab, hbase.1, hsp_phi]) fun c hc1 hc2 => ?_
    have hc4 : c < 4 := by simp [buildFineH1Slab] at hc1; exact hc1
    have hgt : (buildFineH1 1 w rows)[c]'hc2 = word (2 ^ w) (468 * NROW)
        (fun s => countQ sp.q BCUT (binF 1) 1 (elemIdx sp c) (origF 1 + s)) := by
      have h := (hbase.2 c (by rw [hsp_phi]; exact hc4)).1
      rw [List.getD_eq_getElem _ _ hc2] at h; simpa [nRowsF] using h
    rw [hgt]; simp only [buildFineH1Slab, ↓reduceIte, List.getElem_map, List.getElem_range]
    have hg2 := fine_slab_expand (slabPow := 3) (b := 2) (w := w) (r0 := 0) (cnt := 424)
      (sub := rows.take 424) (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2)
      (by decide) (Or.inl rfl) hw (by decide) (by simp [hlen468])
      (fun r hr => by
        rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by omega)]
        have h := (hrv r (by omega)).1
        have hb2 : bF 1 r = 2 := by unfold bF; simp [hr]
        simpa only [hb2, zero_add] using h)
      (fun i hi => by
        have hr : i / NROW < 424 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb2 : bF 1 (i / NROW) = 2 := by unfold bF; simp [hr]
        have h := (hrv (i / NROW) (by omega)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
        simp only [zero_mul, zero_add]; rwa [hb2, hdm] at h)
    have hg4 := fine_slab_expand (slabPow := 3) (b := 4) (w := w) (r0 := 424) (cnt := 44)
      (sub := rows.drop 424) (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2)
      (by decide) (Or.inr rfl) hw (by decide) (by simp [hlen468])
      (fun r hr => by
        rw [List.getElem_drop, ← List.getD_eq_getElem _ 0 (by omega)]
        have h := (hrv (424 + r) (by omega)).1
        have hb4 : bF 1 (424 + r) = 4 := by unfold bF; simp [show ¬ (424 + r < 424) by omega]
        simpa only [hb4] using h)
      (fun i hi => by
        have hr : i / NROW < 44 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb4 : bF 1 (424 + i / NROW) = 4 := by unfold bF; simp [Nat.not_lt.mpr (Nat.le_add_right 424 _)]
        have h := (hrv (424 + i / NROW) (Nat.add_lt_add_left hr 424)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : (424 + i / NROW) * NROW + i % NROW = 424 * NROW + i := by
          rw [add_mul, add_assoc, mul_comm (i / NROW), Nat.div_add_mod]
        rwa [hb4, hdm] at h)
    rw [show 15 + 3 = 18 by decide] at hg2 hg4
    change (((catVarTree (w * NROW) 10 _).2 >>> (c * 2)) &&& repW w (424 * NROW) 3) +
      ((((catVarTree (w * NROW) 10 _).2 >>> (c * 4)) &&& repW w (44 * NROW) 15) <<< (w * 424 * NROW)) = _
    rw [hg2, hg4]
    have he2 := extract_pack4_slot_w (w := w) (b := 2) (t := c) (n := 424 * NROW) (by decide) hc4 (by omega)
      (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2) (fun i hi => by
        have hr : i / NROW < 424 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb2 : bF 1 (i / NROW) = 2 := by unfold bF; simp [hr]
        have h := (hrv (i / NROW) (by omega)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
        rwa [hb2, hdm] at h)
    have he4 := extract_pack4_slot_w (w := w) (b := 4) (t := c) (n := 44 * NROW) (by decide) hc4 (by omega)
      (f0 := fun i => F cls.1 (424 * NROW + i)) (f1 := fun i => F cls.2.1 (424 * NROW + i))
      (f2 := fun i => F cls.2.2.1 (424 * NROW + i)) (f3 := fun i => F cls.2.2.2 (424 * NROW + i)) (fun i hi => by
        have hr : i / NROW < 44 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb4 : bF 1 (424 + i / NROW) = 4 := by unfold bF; simp [Nat.not_lt.mpr (Nat.le_add_right 424 _)]
        have h := (hrv (424 + i / NROW) (Nat.add_lt_add_left hr 424)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : (424 + i / NROW) * NROW + i % NROW = 424 * NROW + i := by
          rw [add_mul, add_assoc, mul_comm (i / NROW), Nat.div_add_mod]
        rwa [hb4, hdm] at h)
    have hpack4_shift : (fun i => pack4Fn 4 (F cls.1) (F cls.2.1) (F cls.2.2.1) (F cls.2.2.2) (424 * NROW + i)) =
        pack4Fn 4 (fun i => F cls.1 (424 * NROW + i)) (fun i => F cls.2.1 (424 * NROW + i))
          (fun i => F cls.2.2.1 (424 * NROW + i)) (fun i => F cls.2.2.2 (424 * NROW + i)) := rfl
    simp only [zero_mul, zero_add] at he2 ⊢
    rw [hpack4_shift, show (3 : ℕ) = 2 ^ 2 - 1 by decide, show (15 : ℕ) = 2 ^ 4 - 1 by decide]
    rw [he2, he4, Nat.shiftLeft_eq, show w * 424 * NROW = w * (424 * NROW) by ring, pow_mul, mul_comm (word (2 ^ w) _ _)]
    symm; rw [word_split (2 ^ w) (468 * NROW) (424 * NROW) (by omega), show 468 * NROW - 424 * NROW = 44 * NROW by omega]
    refine congrArg₂ (· + ·) ?_ (congrArg ((2 ^ w) ^ (424 * NROW) * ·) ?_)
    · exact word_congr fun s hs => (hcnt c hc4 s (by omega)).symm
    · exact word_congr fun s hs => (hcnt c hc4 (424 * NROW + s) (by omega)).symm
  · set sp := fineSpec 2
    set cls := fineClasses 2
    let F (a i : ℕ) := cntW9 sp.q (leftF 2 (origF 2 + i)) (endpointF 2 (origF 2 + i)) a
    have ha_lt : ∀ c < 2, elemIdx sp c < sp.q := fun c hc => by
      dsimp [sp, fineSpec, spec3F]; interval_cases c <;> decide
    have hcnt : ∀ c (hc : c < 2) i (hi : i < 935 * NROW),
        (if c = 0 then F cls.1 i else if c = 1 then F cls.2.1 i else if c = 2 then F cls.2.2.1 i else F cls.2.2.2 i) =
        countQ sp.q BCUT (binF 2) 1 (elemIdx sp c) (origF 2 + i) := fun c hc i hi => by
      have hsel := fineClasses_eq_elemIdx (d := 2) (c := c) (by decide) (by decide) (by simpa [fineSpec, spec3F] using hc)
      have h1 := cntW9_eq_countQ1F (d := 2) (q := sp.q) (a := elemIdx sp c) (j := origF 2 + i)
        (by decide) (by decide) hmono (ha_lt c hc) (Nat.le_add_right _ _) (by simpa [nRowsF] using Nat.add_lt_add_left hi (origF 2))
      dsimp only [F, cls]
      rw [← h1, ← hsel]; split_ifs <;> rfl
    have hrv : ∀ r (hr : r < 935),
        let b := bF 2 r
        rows.getD r 0 = word (2 ^ (4 * b)) NROW (fun j => pack4Fn b (F cls.1) (F cls.2.1) (F cls.2.2.1) (F cls.2.2.2) (r * NROW + j)) ∧
        ∀ j < NROW, F cls.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.1 (r * NROW + j) < 2 ^ b ∧
          F cls.2.2.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.2.2 (r * NROW + j) < 2 ^ b := fun r hr => by
      obtain ⟨heq, hlt⟩ := hrows r (by simpa [nRowsF] using hr)
      refine ⟨heq.trans (word_congr fun j _ => by dsimp only [F, pack4Fn, sp, cls]; simp only [add_assoc]), fun j hj => by
        have := hlt j hj; dsimp only [F, sp, cls]; simpa only [add_assoc] using this⟩
    have hlen935 : rows.length = 935 := by simpa [nRowsF] using hlen
    have hsp_phi : sp.phi = 2 := by decide
    refine List.ext_getElem (by simp [buildFineH1Slab, hbase.1, hsp_phi]) fun c hc1 hc2 => ?_
    have hc2' : c < 2 := by simp [buildFineH1Slab] at hc1; omega
    have hgt : (buildFineH1 2 w rows)[c]'hc2 = word (2 ^ w) (935 * NROW)
        (fun s => countQ sp.q BCUT (binF 2) 1 (elemIdx sp c) (origF 2 + s)) := by
      have h := (hbase.2 c (by rw [hsp_phi]; exact hc2')).1
      rw [List.getD_eq_getElem _ _ hc2] at h; simpa [nRowsF] using h
    rw [hgt]; simp only [buildFineH1Slab, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.getElem_map, List.getElem_range]
    have hg4 := fine_slab_expand (slabPow := 3) (b := 4) (w := w) (r0 := 0) (cnt := 935)
      (sub := rows) (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2)
      (by decide) (Or.inr rfl) hw (by decide) hlen935
      (fun r hr => by
        rw [← List.getD_eq_getElem _ 0 (by omega)]
        have h := (hrv r (by omega)).1
        have hb4 : bF 2 r = 4 := by unfold bF; simp
        simpa only [hb4, zero_add] using h)
      (fun i hi => by
        have hr : i / NROW < 935 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb4 : bF 2 (i / NROW) = 4 := by unfold bF; simp
        have h := (hrv (i / NROW) (by omega)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
        simp only [zero_mul, zero_add]; rwa [hb4, hdm] at h)
    rw [show 15 + 3 = 18 by decide] at hg4
    change ((catVarTree (w * NROW) 10 _).2 >>> (c * 4)) &&& repW w (935 * NROW) 15 = _
    rw [hg4]
    have he4 := extract_pack4_slot_w (w := w) (b := 4) (t := c) (n := 935 * NROW) (by decide) (by omega) (by omega)
      (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2) (fun i hi => by
        have hr : i / NROW < 935 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb4 : bF 2 (i / NROW) = 4 := by unfold bF; simp
        have h := (hrv (i / NROW) (by omega)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
        rwa [hb4, hdm] at h)
    simp only [zero_mul, zero_add] at he4 ⊢
    rw [show (15 : ℕ) = 2 ^ 4 - 1 by decide, he4]
    exact word_congr fun s hs => hcnt c hc2' s (by omega)

theorem buildFineH1Sh1Slab_eq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    buildFineH1Sh1Slab d rows = buildFineH1Sh1 d rows := by
  have hbase := buildFineH1Sh1_sound hd1 hd2 hmono hlen hrows
  interval_cases d
  · set sp := fineSpec 1
    set cls := fineClasses 1
    let F (a i : ℕ) := cntW9 sp.q (leftF 1 (origF 1 + i)) (endpointF 1 (origF 1 + i)) a
    have ha_lt : ∀ c < 4, elemIdx sp c < sp.q := fun c hc => by
      dsimp [sp, fineSpec, spec5F]; interval_cases c <;> decide
    have hcnt : ∀ c (hc : c < 4) i (hi : i < 468 * NROW),
        (if c = 0 then F cls.1 i else if c = 1 then F cls.2.1 i else if c = 2 then F cls.2.2.1 i else F cls.2.2.2 i) =
        countQ sp.q BCUT (binF 1) 1 (elemIdx sp c) (origF 1 + i) := fun c hc i hi => by
      have hsel := fineClasses_eq_elemIdx (d := 1) (c := c) (by decide) (by decide) (by simpa [fineSpec, spec5F] using hc)
      have h1 := cntW9_eq_countQ1F (d := 1) (q := sp.q) (a := elemIdx sp c) (j := origF 1 + i)
        (by decide) (by decide) hmono (ha_lt c hc) (Nat.le_add_right _ _) (by simpa [nRowsF] using Nat.add_lt_add_left hi (origF 1))
      dsimp only [F, cls]
      rw [← h1, ← hsel]; split_ifs <;> rfl
    have hrv : ∀ r (hr : r < 468),
        let b := bF 1 r
        rows.getD r 0 = word (2 ^ (4 * b)) NROW (fun j => pack4Fn b (F cls.1) (F cls.2.1) (F cls.2.2.1) (F cls.2.2.2) (r * NROW + j)) ∧
        ∀ j < NROW, F cls.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.1 (r * NROW + j) < 2 ^ b ∧
          F cls.2.2.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.2.2 (r * NROW + j) < 2 ^ b := fun r hr => by
      obtain ⟨heq, hlt⟩ := hrows r (by simpa [nRowsF] using hr)
      refine ⟨heq.trans (word_congr fun j _ => by dsimp only [F, pack4Fn, sp, cls]; simp only [add_assoc]), fun j hj => by
        have := hlt j hj; dsimp only [F, sp, cls]; simpa only [add_assoc] using this⟩
    have hlen468 : rows.length = 468 := by simpa [nRowsF] using hlen
    have hsp_phi : sp.phi = 4 := by decide
    refine List.ext_getElem (by simp [buildFineH1Sh1Slab, hbase.1, hsp_phi]) fun c hc1 hc2 => ?_
    have hc4 : c < 4 := by simp [buildFineH1Sh1Slab] at hc1; exact hc1
    have hgt : (buildFineH1Sh1 1 rows)[c]'hc2 = word (2 ^ 16) (totalLenQ 1)
        (fun s => countQ sp.q BCUT (MicroGrid.binQ 1) 1 (elemIdx sp c) (origQ 1 + s)) := by
      have h := (hbase.2 c (by rw [hsp_phi]; exact hc4)).1
      rwa [List.getD_eq_getElem _ _ hc2] at h
    rw [hgt]; simp only [buildFineH1Sh1Slab, ↓reduceIte, List.getElem_map, List.getElem_range]
    have he2 := fine_slab_fold_sh1 (d := 1) (b := 2) (r0 := 0) (cnt := 424)
      (sub := rows.take 424) (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2)
      (by decide) (by decide) (Or.inl rfl) (by decide) (by simp [hlen468])
      (fun r hr => by
        rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by omega)]
        have h := (hrv r (by omega)).1
        have hb2 : bF 1 r = 2 := by unfold bF; simp [hr]
        simpa only [hb2, zero_add] using h)
      (fun i hi => by
        have hr : i / NROW < 424 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb2 : bF 1 (i / NROW) = 2 := by unfold bF; simp [hr]
        have h := (hrv (i / NROW) (by omega)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
        simp only [zero_mul, zero_add]; rwa [hb2, hdm] at h) c hc4
    have he4 := fine_slab_fold_sh1 (d := 1) (b := 4) (r0 := 424) (cnt := 44)
      (sub := rows.drop 424) (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2)
      (by decide) (by decide) (Or.inr rfl) (by decide) (by simp [hlen468])
      (fun r hr => by
        rw [List.getElem_drop, ← List.getD_eq_getElem _ 0 (by omega)]
        have h := (hrv (424 + r) (by omega)).1
        have hb4 : bF 1 (424 + r) = 4 := by unfold bF; simp [show ¬ (424 + r < 424) by omega]
        simpa only [hb4] using h)
      (fun i hi => by
        have hr : i / NROW < 44 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb4 : bF 1 (424 + i / NROW) = 4 := by unfold bF; simp [Nat.not_lt.mpr (Nat.le_add_right 424 _)]
        have h := (hrv (424 + i / NROW) (Nat.add_lt_add_left hr 424)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : (424 + i / NROW) * NROW + i % NROW = 424 * NROW + i := by
          rw [add_mul, add_assoc, mul_comm (i / NROW), Nat.div_add_mod]
        rwa [hb4, hdm] at h) c hc4
    dsimp only at he2 he4
    rw [show NROW / 4 = 8192 by decide, show 16 * 8192 = 131072 by decide,
        show (4 * 2) * 2 ^ 2 = 32 by decide,
        show 2 ^ 2 - 1 = 3 by decide] at he2
    rw [show NROW / 4 = 8192 by decide, show 16 * 8192 = 131072 by decide,
        show (4 * 4) * 2 ^ 2 = 64 by decide,
        show 2 ^ 4 - 1 = 15 by decide] at he4
    change (catVarTree (16 * 8192) 10 _).2 + ((catVarTree (16 * 8192) 10 _).2 <<< (16 * 424 * 8192)) = _
    have hpow_sh : ∀ x k1 k2 : ℕ, x <<< (k1 * k2) = (2 ^ k1) ^ k2 * x := fun x k1 k2 => by
      rw [Nat.shiftLeft_eq, pow_mul, mul_comm]
    rw [he2, he4, show 16 * 424 * 8192 = 16 * (424 * 8192) by omega, hpow_sh]
    have htot : totalLenQ 1 = 468 * 8192 := by unfold totalLenQ rowLenQ NROW; decide
    rw [htot]; symm
    rw [word_split (2 ^ 16) (468 * 8192) (424 * 8192) (by omega), show 468 * 8192 - 424 * 8192 = 44 * 8192 by omega]
    refine congrArg₂ (· + ·) ?_ (congrArg ((2 ^ 16) ^ (424 * 8192) * ·) ?_)
    · refine word_congr fun s hs => ?_
      have hc1 := countQ1_sh1_eq_sum_fine (d := 1) (q := sp.q) (a := elemIdx sp c) (s := s) (by decide) (by decide) hmono
      simp only [coarseSh, ↓reduceIte] at hc1
      rw [hc1]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_range.mp hu
      simp only [zero_mul, zero_add]
      exact (hcnt c hc4 (s * 4 + u) (by unfold NROW; omega)).symm
    · refine word_congr fun s hs => ?_
      have hc1 := countQ1_sh1_eq_sum_fine (d := 1) (q := sp.q) (a := elemIdx sp c) (s := 424 * 8192 + s) (by decide) (by decide) hmono
      simp only [coarseSh, ↓reduceIte] at hc1
      rw [hc1]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_range.mp hu
      rw [show (424 * 8192 + s) * 4 + u = 424 * NROW + (s * 4 + u) by unfold NROW; ring]
      exact (hcnt c hc4 (424 * NROW + (s * 4 + u)) (by unfold NROW; omega)).symm
  · set sp := fineSpec 2
    set cls := fineClasses 2
    let F (a i : ℕ) := cntW9 sp.q (leftF 2 (origF 2 + i)) (endpointF 2 (origF 2 + i)) a
    have ha_lt : ∀ c < 2, elemIdx sp c < sp.q := fun c hc => by
      dsimp [sp, fineSpec, spec3F]; interval_cases c <;> decide
    have hcnt : ∀ c (hc : c < 2) i (hi : i < 935 * NROW),
        (if c = 0 then F cls.1 i else if c = 1 then F cls.2.1 i else if c = 2 then F cls.2.2.1 i else F cls.2.2.2 i) =
        countQ sp.q BCUT (binF 2) 1 (elemIdx sp c) (origF 2 + i) := fun c hc i hi => by
      have hsel := fineClasses_eq_elemIdx (d := 2) (c := c) (by decide) (by decide) (by simpa [fineSpec, spec3F] using hc)
      have h1 := cntW9_eq_countQ1F (d := 2) (q := sp.q) (a := elemIdx sp c) (j := origF 2 + i)
        (by decide) (by decide) hmono (ha_lt c hc) (Nat.le_add_right _ _) (by simpa [nRowsF] using Nat.add_lt_add_left hi (origF 2))
      dsimp only [F, cls]
      rw [← h1, ← hsel]; split_ifs <;> rfl
    have hrv : ∀ r (hr : r < 935),
        let b := bF 2 r
        rows.getD r 0 = word (2 ^ (4 * b)) NROW (fun j => pack4Fn b (F cls.1) (F cls.2.1) (F cls.2.2.1) (F cls.2.2.2) (r * NROW + j)) ∧
        ∀ j < NROW, F cls.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.1 (r * NROW + j) < 2 ^ b ∧
          F cls.2.2.1 (r * NROW + j) < 2 ^ b ∧ F cls.2.2.2 (r * NROW + j) < 2 ^ b := fun r hr => by
      obtain ⟨heq, hlt⟩ := hrows r (by simpa [nRowsF] using hr)
      refine ⟨heq.trans (word_congr fun j _ => by dsimp only [F, pack4Fn, sp, cls]; simp only [add_assoc]), fun j hj => by
        have := hlt j hj; dsimp only [F, sp, cls]; simpa only [add_assoc] using this⟩
    have hlen935 : rows.length = 935 := by simpa [nRowsF] using hlen
    have hsp_phi : sp.phi = 2 := by decide
    refine List.ext_getElem (by simp [buildFineH1Sh1Slab, hbase.1, hsp_phi]) fun c hc1 hc2 => ?_
    have hc2' : c < 2 := by simp [buildFineH1Sh1Slab] at hc1; omega
    have hgt : (buildFineH1Sh1 2 rows)[c]'hc2 = word (2 ^ 16) (totalLenQ 0)
        (fun s => countQ sp.q BCUT (MicroGrid.binQ 0) 1 (elemIdx sp c) (origQ 0 + s)) := by
      have h := (hbase.2 c (by rw [hsp_phi]; exact hc2')).1
      rwa [List.getD_eq_getElem _ _ hc2] at h
    rw [hgt]; simp only [buildFineH1Sh1Slab, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.getElem_map, List.getElem_range]
    have he4 := fine_slab_fold_sh1 (d := 2) (b := 4) (r0 := 0) (cnt := 935)
      (sub := rows) (f0 := F cls.1) (f1 := F cls.2.1) (f2 := F cls.2.2.1) (f3 := F cls.2.2.2)
      (by decide) (by decide) (Or.inr rfl) (by decide) hlen935
      (fun r hr => by
        rw [← List.getD_eq_getElem _ 0 (by omega)]
        have h := (hrv r (by omega)).1
        have hb4 : bF 2 r = 4 := by unfold bF; simp
        simpa only [hb4, zero_add] using h)
      (fun i hi => by
        have hr : i / NROW < 935 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hb4 : bF 2 (i / NROW) = 4 := by unfold bF; simp
        have h := (hrv (i / NROW) (by omega)).2 (i % NROW) (Nat.mod_lt i (by decide))
        have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
        simp only [zero_mul, zero_add]; rwa [hb4, hdm] at h) c (by omega)
    dsimp only at he4
    rw [show NROW / 4 = 8192 by decide, show 16 * 8192 = 131072 by decide,
        show (4 * 4) * 2 ^ 2 = 64 by decide, show 2 ^ 4 - 1 = 15 by decide] at he4
    change (catVarTree (16 * 8192) 10 _).2 = _
    rw [he4]
    have htot : totalLenQ 0 = 936 * 8192 := by unfold totalLenQ rowLenQ NROW; decide
    rw [htot]; symm
    rw [word_split (2 ^ 16) (936 * 8192) (935 * 8192) (by decide)]
    have htail0 : word (2 ^ 16) (936 * 8192 - 935 * 8192)
        (fun j => countQ sp.q BCUT (MicroGrid.binQ 0) 1 (elemIdx sp c) (origQ 0 + (935 * 8192 + j))) = 0 := by
      unfold word; apply Finset.sum_eq_zero; intro j _
      have hcz : countQ sp.q BCUT (MicroGrid.binQ 0) 1 (elemIdx sp c) (origQ 0 + (935 * 8192 + j)) = 0 := by
        have hc0 := countQ1_sh1_eq_sum_fine (d := 2) (q := sp.q) (a := elemIdx sp c) (s := 935 * 8192 + j)
          (by decide) (by decide) hmono
        simp only [coarseSh, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc0
        rw [hc0]
        apply Finset.sum_eq_zero; intro u _
        unfold countQ; apply Finset.sum_eq_zero; intro t _
        rw [ite_eq_right]; rintro ⟨heq, _⟩
        have h1 : tindex (binF 2) t = binF 2 (aval (t 0)) := by simp only [tindex, Fin.sum_univ_one]
        have h2 := binF_le_lastF (d := 2) (aval_le (t 0))
        have h3 : lastF 2 < origF 2 + 935 * 8192 * 4 := by unfold lastF last0 origF baseOrigin; decide
        omega
      dsimp only; rw [hcz, zero_mul]
    rw [htail0, mul_zero, add_zero]
    refine word_congr fun s hs => ?_
    have hc0 := countQ1_sh1_eq_sum_fine (d := 2) (q := sp.q) (a := elemIdx sp c) (s := s)
      (by decide) (by decide) hmono
    simp only [coarseSh, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc0
    rw [hc0]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.mp hu
    simp only [zero_mul, zero_add]
    exact (hcnt c hc2' (s * 4 + u) (by unfold NROW; omega)).symm

theorem evalFineKFast_eq {d k : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hmono : ∀ k', origF d - 1 ≤ k' → k' + 1 < origF d + nRowsF d * NROW →
      endpointF d k' ≤ endpointF d (k' + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    evalFineKFast d k rows = evalFineK d k rows := by
  unfold evalFineKFast evalFineK buildFineH1Fast
  have hw : 16 ≤ fineW k := by unfold fineW; interval_cases k <;> decide
  rw [buildFineH1Slab_eq hd1 hd2 hw hmono hlen hrows]

theorem evalFineCoarse1567Fast_eq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k', origF d - 1 ≤ k' → k' + 1 < origF d + nRowsF d * NROW →
      endpointF d k' ≤ endpointF d (k' + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    evalFineCoarse1567Fast d rows = evalFineCoarse1567 d rows := by
  unfold evalFineCoarse1567Fast evalFineCoarse1567 buildFineH1Sh1Fast
  rw [buildFineH1Sh1Slab_eq hd1 hd2 hmono hlen hrows]

theorem checkFineWithRows_sound {d aEnd prEnd pvEnd : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hsv : SpecValid (fineSpec d))
    (hwheel : WheelCert.ErrorBound W9 (fineSpec d).q (WheelCert.rhoQ (fineSpec d).q) (((fineSpec d).eNum : ℝ) / 10))
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ 7 →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {rows : List ℕ} (hfull : FineChunkOk d 0 (nRowsF d) aEnd prEnd pvEnd rows)
    (hrun : checkFineWithRows d logDs rows = true) :
    ∀ a x : ℕ, a < (fineSpec d).q → a.Coprime (fineSpec d).q → XLO ≤ x → x ≤ XHI →
      |psiMod x (fineSpec d).q a - (x : ℝ) / ((fineSpec d).q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hlen, hmono, hrows⟩ := fineChunkOk_full hfull
  unfold checkFineWithRows at hrun
  rw [evalFineKFast_eq hd1 hd2 (by decide) (by decide) hmono hlen hrows,
      evalFineKFast_eq hd1 hd2 (by decide) (by decide) hmono hlen hrows,
      evalFineKFast_eq hd1 hd2 (by decide) (by decide) hmono hlen hrows,
      evalFineCoarse1567Fast_eq hd1 hd2 hmono hlen hrows] at hrun
  dsimp only at hrun
  set c1567 := evalFineCoarse1567 d rows
  cases h1 : lookupTail (fineSpec d).st0 (coarseSh d) 16 1 c1567 with
  | none => simp [h1] at hrun
  | some l1 =>
    cases h5 : lookupTail (fineSpec d).st0 (coarseSh d) 16 5 c1567 with
    | none => simp [h1, h5] at hrun
    | some l5 =>
      cases h6 : lookupTail (fineSpec d).st0 (coarseSh d) 16 6 c1567 with
      | none => simp [h1, h5, h6] at hrun
      | some l6 =>
        cases h7 : lookupTail (fineSpec d).st0 (coarseSh d) 16 7 c1567 with
        | none => simp [h1, h5, h6, h7] at hrun
        | some l7 =>
          simp only [h1, h5, h6, h7] at hrun
          have he1 : LvlBatchOk (fineSpec d) 1 16 l1 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub (rfl : c1567 = evalFineCoarse1567 d rows) (by rw [h1]; rfl)
            rwa [h1, Option.getD_some] at h
          have he5 : LvlBatchOk (fineSpec d) 5 16 l5 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub (rfl : c1567 = evalFineCoarse1567 d rows) (by rw [h5]; rfl)
            rwa [h5, Option.getD_some] at h
          have he6 : LvlBatchOk (fineSpec d) 6 16 l6 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub (rfl : c1567 = evalFineCoarse1567 d rows) (by rw [h6]; rfl)
            rwa [h6, Option.getD_some] at h
          have he7 : LvlBatchOk (fineSpec d) 7 16 l7 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub (rfl : c1567 = evalFineCoarse1567 d rows) (by rw [h7]; rfl)
            rwa [h7, Option.getD_some] at h
          have hub0 : ∀ k', 1 ≤ k' → k' ≤ 4 → ∀ s' < lenK 0 k',
              countQ 1 BCUT (binQ 0) k' 0 (k' * origQ 0 + s') < 2 ^ ub 0 k' :=
            fun k' hk1 hk4 s' hs' => hub 1 0 0 k' (by decide) hk1 (by omega) s' hs'
          have hf2 := (evalFineK_sound (k := 2) hd1 hd2 (by decide) (by decide) hmono hub0 hlen hrows).2
          have hf3 := (evalFineK_sound (k := 3) hd1 hd2 (by decide) (by decide) hmono hub0 hlen hrows).2
          have hf4 := (evalFineK_sound (k := 4) hd1 hd2 (by decide) (by decide) hmono hub0 hlen hrows).2
          exact verifyFineMod_sound hd1 hd2 hsv hwheel hLog he1 hf2 hf3 hf4 he5 he6 he7
            (fun c hc => ⟨0, (fineSpec d).phi, Nat.zero_le c, by simpa using hc, hrun⟩)

end
end Fine35
end F260

namespace F260
namespace Certs
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

theorem checkFineClasses_sound {d aEnd prEnd pvEnd : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hsv : SpecValid (fineSpec d))
    (hwheel : WheelCert.ErrorBound W9 (fineSpec d).q (WheelCert.rhoQ (fineSpec d).q) (((fineSpec d).eNum : ℝ) / 10))
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ 7 →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {rows : List ℕ} (hfull : FineChunkOk d 0 (nRowsF d) aEnd prEnd pvEnd rows)
    {f2v f3v f4v : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)} {c1567 : List (List (List ℕ))} {kcs : List KnotChunk}
    (hf2e : f2v = (evalFineKFast d 2 rows).map encLS)
    (hf3e : f3v = (evalFineKFast d 3 rows).map encLS)
    (hf4e : f4v = (evalFineKFast d 4 rows).map encLS)
    (hc1567e : c1567 = evalFineCoarse1567Fast d rows)
    (hkcs : buildKnotChunks (fineSpec d).st0 = some kcs)
    (hall : ∀ c < (fineSpec d).phi, checkFinePreOne d kcs logDs f2v f3v f4v c1567 c = true) :
    ∀ a x : ℕ, a < (fineSpec d).q → a.Coprime (fineSpec d).q → XLO ≤ x → x ≤ XHI →
      |psiMod x (fineSpec d).q a - (x : ℝ) / ((fineSpec d).q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hlen, hmono, hrows⟩ := fineChunkOk_full hfull
  have hcomp : decLS ∘ encLS = id := funext decLS_encLS
  have h2eq : f2v.map decLS = evalFineK d 2 rows := by
    rw [hf2e, List.map_map, hcomp, List.map_id, evalFineKFast_eq hd1 hd2 (by decide) (by decide) hmono hlen hrows]
  have h3eq : f3v.map decLS = evalFineK d 3 rows := by
    rw [hf3e, List.map_map, hcomp, List.map_id, evalFineKFast_eq hd1 hd2 (by decide) (by decide) hmono hlen hrows]
  have h4eq : f4v.map decLS = evalFineK d 4 rows := by
    rw [hf4e, List.map_map, hcomp, List.map_id, evalFineKFast_eq hd1 hd2 (by decide) (by decide) hmono hlen hrows]
  have hceq : c1567 = evalFineCoarse1567 d rows :=
    hc1567e.trans (evalFineCoarse1567Fast_eq hd1 hd2 hmono hlen hrows)
  have h0 := hall 0 (sv_phi_pos hsv)
  unfold checkFinePreOne at h0
  cases h1 : lookupTail (fineSpec d).st0 (coarseSh d) 16 1 c1567 with
  | none => simp [h1] at h0
  | some l1 =>
    cases h5 : lookupTail (fineSpec d).st0 (coarseSh d) 16 5 c1567 with
    | none => simp [h1, h5] at h0
    | some l5 =>
      cases h6 : lookupTail (fineSpec d).st0 (coarseSh d) 16 6 c1567 with
      | none => simp [h1, h5, h6] at h0
      | some l6 =>
        cases h7 : lookupTail (fineSpec d).st0 (coarseSh d) 16 7 c1567 with
        | none => simp [h1, h5, h6, h7] at h0
        | some l7 =>
          have he1 : LvlBatchOk (fineSpec d) 1 16 l1 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub hceq (by rw [h1]; rfl)
            rwa [h1, Option.getD_some] at h
          have he5 : LvlBatchOk (fineSpec d) 5 16 l5 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub hceq (by rw [h5]; rfl)
            rwa [h5, Option.getD_some] at h
          have he6 : LvlBatchOk (fineSpec d) 6 16 l6 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub hceq (by rw [h6]; rfl)
            rwa [h6, Option.getD_some] at h
          have he7 : LvlBatchOk (fineSpec d) 7 16 l7 := by
            have h := evalFineCoarse1567_sound hd1 hd2 hsv hmono hlen hrows hub hceq (by rw [h7]; rfl)
            rwa [h7, Option.getD_some] at h
          have hub0 : ∀ k', 1 ≤ k' → k' ≤ 4 → ∀ s' < lenK 0 k',
              countQ 1 BCUT (MicroGrid.binQ 0) k' 0 (k' * origQ 0 + s') < 2 ^ ub 0 k' :=
            fun k' hk1 hk4 s' hs' => hub 1 0 0 k' (by decide) hk1 (by omega) s' hs'
          have hf2 := (evalFineK_sound (k := 2) hd1 hd2 (by decide) (by decide) hmono hub0 hlen hrows).2
          have hf3 := (evalFineK_sound (k := 3) hd1 hd2 (by decide) (by decide) hmono hub0 hlen hrows).2
          have hf4 := (evalFineK_sound (k := 4) hd1 hd2 (by decide) (by decide) hmono hub0 hlen hrows).2
          refine verifyFineMod_sound hd1 hd2 hsv hwheel hLog he1 hf2 hf3 hf4 he5 he6 he7 fun c hc => ?_
          refine ⟨c, 1, le_refl c, by omega, ?_⟩
          unfold checkClassRangeFineAuto; rw [hkcs]
          have hcc := hall c hc
          unfold checkFinePreOne at hcc
          simpa only [h1, h5, h6, h7, h2eq, h3eq, h4eq] using hcc

theorem hFine3_all : ∀ c < (fineSpec 2).phi,
    checkFinePreOne 2 (kcsF2_v.getD []) (kLogD_v.getD []) f3_k2_v f3_k3_v f3_k4_v f3_c1567_v c = true := by
  intro c hc; change c < 2 at hc
  interval_cases c
  · exact kFine3_c0.down
  · exact kFine3_c1.down

open F260.Fine35 in
theorem bound_3 :
    ∀ a x : ℕ, a < 3 → a.Coprime 3 → XLO ≤ x → x ≤ XHI →
      |psiMod x 3 a - (x : ℝ) / ((3 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hsv : SpecValid (fineSpec 2) := specValid_of_check (by decide)
  have hsm := f3_some.down
  have ⟨hsm, hs33⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs32⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs31⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs30⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs29⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs28⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs27⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs26⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs25⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs24⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs23⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs22⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs21⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs20⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs19⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs18⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs17⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs16⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs15⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs14⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs13⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs12⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs11⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs10⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs9⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs8⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs7⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs6⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs5⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs4⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs3⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs2⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs1⟩ := Bool.and_eq_true _ _ |>.mp hsm
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_base (d := 2) (by decide) (by decide) (by decide) f3_0q.down hsm
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_1q.down hs1
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_2q.down hs2
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_3q.down hs3
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_4q.down hs4
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_5q.down hs5
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_6q.down hs6
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_7q.down hs7
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_8q.down hs8
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_9q.down hs9
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_10q.down hs10
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_11q.down hs11
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_12q.down hs12
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_13q.down hs13
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_14q.down hs14
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_15q.down hs15
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_16q.down hs16
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_17q.down hs17
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_18q.down hs18
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_19q.down hs19
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_20q.down hs20
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_21q.down hs21
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_22q.down hs22
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_23q.down hs23
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_24q.down hs24
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_25q.down hs25
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_26q.down hs26
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_27q.down hs27
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_28q.down hs28
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_29q.down hs29
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_30q.down hs30
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_31q.down hs31
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_32q.down hs32
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 2) (by decide) (by decide) (by decide) hp hc f3_33q.down hs33
  exact checkFineClasses_sound (d := 2) (by decide) (by decide) hsv WheelCert.wheel_W9_3 hLogD_eq hub_all_full hc f3_k2_eq.down f3_k3_eq.down f3_k4_eq.down f3_c1567_eq.down hKcs2_eq hFine3_all

theorem hFine5_all : ∀ c < (fineSpec 1).phi,
    checkFinePreOne 1 (kcsF4_v.getD []) (kLogD_v.getD []) f5_k2_v f5_k3_v f5_k4_v f5_c1567_v c = true := by
  intro c hc; change c < 4 at hc
  interval_cases c
  · exact kFine5_c0.down
  · exact kFine5_c1.down
  · exact kFine5_c2.down
  · exact kFine5_c3.down

open F260.Fine35 in
theorem bound_5 :
    ∀ a x : ℕ, a < 5 → a.Coprime 5 → XLO ≤ x → x ≤ XHI →
      |psiMod x 5 a - (x : ℝ) / ((5 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hsv : SpecValid (fineSpec 1) := specValid_of_check (by decide)
  have hsm := f5_some.down
  have ⟨hsm, hs19⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs18⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs17⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs16⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs15⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs14⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs13⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs12⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs11⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs10⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs9⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs8⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs7⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs6⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs5⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs4⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs3⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs2⟩ := Bool.and_eq_true _ _ |>.mp hsm
  have ⟨hsm, hs1⟩ := Bool.and_eq_true _ _ |>.mp hsm
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_base (d := 1) (by decide) (by decide) (by decide) f5_0q.down hsm
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_1q.down hs1
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_2q.down hs2
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_3q.down hs3
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_4q.down hs4
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_5q.down hs5
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_6q.down hs6
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_7q.down hs7
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_8q.down hs8
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_9q.down hs9
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_10q.down hs10
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_11q.down hs11
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_12q.down hs12
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_13q.down hs13
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_14q.down hs14
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_15q.down hs15
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_16q.down hs16
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_17q.down hs17
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_18q.down hs18
  obtain ⟨a, pr, pv, hp, hc⟩ := fco_step (d := 1) (by decide) (by decide) (by decide) hp hc f5_19q.down hs19
  exact checkFineClasses_sound (d := 1) (by decide) (by decide) hsv WheelCert.wheel_W9_5 hLogD_eq hub_all_full hc f5_k2_eq.down f5_k3_eq.down f5_k4_eq.down f5_c1567_eq.down hKcs4_eq hFine5_all

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_7 : ∀ a x : ℕ, a < 7 → a.Coprime 7 → XLO ≤ x → x ≤ XHI →
    |psiMod x 7 a - (x : ℝ) / ((7 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 11 (by decide)
  have hsv : SpecValid spec7 := specValid_of_idx 11 (by decide)
  have he1 : LvlBatchOk spec7 1 17 l7_1 := lvlBatchOk_of_c2tailHalf_k1 hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) (s7_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 17 [2] false true) h1_7_0_17_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 17 [2] false true))) (all_get_ok kSome_7.down 0 (by decide))
  have he2 : LvlBatchOk spec7 2 17 l7_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s7_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 17 [2] false true) h1_7_0_17_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 17 [2] false true))) (s7_2_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 17 [2] true false) h1_7_0_17_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 17 [2] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_7.down 1 (by decide)) (all_get_ok kSome_7.down 2 (by decide))
  have he3 : LvlBatchOk spec7 3 18 l7_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s7_34_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 18 [3, 4] false false) h1_7_0_18_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 18 [3, 4] false false))) (s7_34_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 18 [3, 4] true false) h1_7_0_18_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 18 [3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_7.down 3 (by decide)) (all_get_ok kSome_7.down 4 (by decide))
  have he4 : LvlBatchOk spec7 4 18 l7_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s7_34_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 18 [3, 4] false false) h1_7_0_18_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 18 [3, 4] false false))) (s7_34_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec7 h 0 18 [3, 4] true false) h1_7_0_18_eq.down).trans (Stream.runC2TailHalfH1_eq spec7 (rowsForMod 11) 0 18 [3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_7.down 5 (by decide)) (all_get_ok kSome_7.down 6 (by decide))
  have he5 : LvlBatchOk spec7 5 17 l7_5 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s7_567_eq.down (all_get_ok kSome_7.down 7 (by decide))
  have he6 : LvlBatchOk spec7 6 17 l7_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s7_567_eq.down (all_get_ok kSome_7.down 8 (by decide))
  have he7 : LvlBatchOk spec7 7 17 l7_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s7_567_eq.down (all_get_ok kSome_7.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec7) hsv wheel_W9_7
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 6 at hc
  by_cases h0 : c < 1
  · exact ⟨0, 1, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcsF4_eq.down k_chk_7_g0.down))⟩
  by_cases h1 : c < 2
  · exact ⟨1, 1, by omega, h1, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcsF4_eq.down k_chk_7_g1.down))⟩
  by_cases h2 : c < 3
  · exact ⟨2, 1, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcsF4_eq.down k_chk_7_g2.down))⟩
  by_cases h3 : c < 4
  · exact ⟨3, 1, by omega, h3, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcsF4_eq.down k_chk_7_g0.down))⟩
  by_cases h4 : c < 5
  · exact ⟨4, 1, by omega, h4, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcsF4_eq.down k_chk_7_g1.down))⟩
  exact ⟨5, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcsF4_eq.down k_chk_7_g2.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_11 : ∀ a x : ℕ, a < 11 → a.Coprime 11 → XLO ≤ x → x ≤ XHI →
    |psiMod x 11 a - (x : ℝ) / ((11 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 10 (by decide)
  have hsv : SpecValid spec11 := specValid_of_idx 10 (by decide)
  have he1 : LvlBatchOk spec11 1 16 l11_1 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun _ ht => by cases ht) (fun _ => by decide) s11_1_eq.down (all_get_ok kSome_11.down 0 (by decide))
  have he2 : LvlBatchOk spec11 2 19 l11_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s11_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 1 19 [2, 3, 4] false false) h1_11_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 1 19 [2, 3, 4] false false))) (s11_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 1 19 [2, 3, 4] true false) h1_11_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_11.down 1 (by decide)) (all_get_ok kSome_11.down 2 (by decide))
  have he3 : LvlBatchOk spec11 3 19 l11_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s11_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 1 19 [2, 3, 4] false false) h1_11_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 1 19 [2, 3, 4] false false))) (s11_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 1 19 [2, 3, 4] true false) h1_11_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_11.down 3 (by decide)) (all_get_ok kSome_11.down 4 (by decide))
  have he4 : LvlBatchOk spec11 4 19 l11_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s11_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 1 19 [2, 3, 4] false false) h1_11_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 1 19 [2, 3, 4] false false))) (s11_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 1 19 [2, 3, 4] true false) h1_11_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_11.down 5 (by decide)) (all_get_ok kSome_11.down 6 (by decide))
  have he5 : LvlBatchOk spec11 5 18 l11_5 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s11_5_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 2 18 [5] false false) h1_11_2_18_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 2 18 [5] false false))) (s11_5_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec11 h 2 18 [5] true false) h1_11_2_18_eq.down).trans (Stream.runC2TailHalfH1_eq spec11 (rowsForMod 10) 2 18 [5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_11.down 7 (by decide)) (all_get_ok kSome_11.down 8 (by decide))
  have he6 : LvlBatchOk spec11 6 16 l11_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s11_67_eq.down (all_get_ok kSome_11.down 9 (by decide))
  have he7 : LvlBatchOk spec11 7 16 l11_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s11_67_eq.down (all_get_ok kSome_11.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec11) hsv wheel_W9_11
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 10 at hc
  by_cases h0 : c < 1
  · exact ⟨0, 1, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g0.down))⟩
  by_cases h1 : c < 2
  · exact ⟨1, 1, by omega, h1, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g1.down))⟩
  by_cases h2 : c < 3
  · exact ⟨2, 1, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g2.down))⟩
  by_cases h3 : c < 4
  · exact ⟨3, 1, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g3.down))⟩
  by_cases h4 : c < 5
  · exact ⟨4, 1, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g4.down))⟩
  by_cases h5 : c < 6
  · exact ⟨5, 1, by omega, h5, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g0.down))⟩
  by_cases h6 : c < 7
  · exact ⟨6, 1, by omega, h6, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g1.down))⟩
  by_cases h7 : c < 8
  · exact ⟨7, 1, by omega, h7, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g2.down))⟩
  by_cases h8 : c < 9
  · exact ⟨8, 1, by omega, h8, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g3.down))⟩
  exact ⟨9, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_11_g4.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_13 : ∀ a x : ℕ, a < 13 → a.Coprime 13 → XLO ≤ x → x ≤ XHI →
    |psiMod x 13 a - (x : ℝ) / ((13 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 9 (by decide)
  have hsv : SpecValid spec13 := specValid_of_idx 9 (by decide)
  have he1 : LvlBatchOk spec13 1 19 l13_1 := lvlBatchOk_of_c2tailHalf_k1 hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s13_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] false true) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] false true))) (all_get_ok kSome_13.down 0 (by decide))
  have he2 : LvlBatchOk spec13 2 19 l13_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s13_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] false true) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] false true))) (s13_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] true false) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_13.down 1 (by decide)) (all_get_ok kSome_13.down 2 (by decide))
  have he3 : LvlBatchOk spec13 3 19 l13_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s13_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] false true) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] false true))) (s13_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] true false) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_13.down 3 (by decide)) (all_get_ok kSome_13.down 4 (by decide))
  have he4 : LvlBatchOk spec13 4 19 l13_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s13_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] false true) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] false true))) (s13_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 1 19 [2, 3, 4] true false) h1_13_1_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_13.down 5 (by decide)) (all_get_ok kSome_13.down 6 (by decide))
  have he5 : LvlBatchOk spec13 5 19 l13_5 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s13_5_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 3 19 [5] false false) h1_13_3_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 3 19 [5] false false))) (s13_5_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec13 h 3 19 [5] true false) h1_13_3_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec13 (rowsForMod 9) 3 19 [5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_13.down 7 (by decide)) (all_get_ok kSome_13.down 8 (by decide))
  have he6 : LvlBatchOk spec13 6 16 l13_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s13_67_eq.down (all_get_ok kSome_13.down 9 (by decide))
  have he7 : LvlBatchOk spec13 7 16 l13_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s13_67_eq.down (all_get_ok kSome_13.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec13) hsv wheel_W9_13
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 12 at hc
  by_cases h0 : c < 1
  · exact ⟨0, 1, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g0.down))⟩
  by_cases h1 : c < 2
  · exact ⟨1, 1, by omega, h1, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g1.down))⟩
  by_cases h2 : c < 3
  · exact ⟨2, 1, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g2.down))⟩
  by_cases h3 : c < 4
  · exact ⟨3, 1, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g3.down))⟩
  by_cases h4 : c < 5
  · exact ⟨4, 1, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g4.down))⟩
  by_cases h5 : c < 6
  · exact ⟨5, 1, by omega, h5, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g5.down))⟩
  by_cases h6 : c < 7
  · exact ⟨6, 1, by omega, h6, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g0.down))⟩
  by_cases h7 : c < 8
  · exact ⟨7, 1, by omega, h7, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g1.down))⟩
  by_cases h8 : c < 9
  · exact ⟨8, 1, by omega, h8, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g2.down))⟩
  by_cases h9 : c < 10
  · exact ⟨9, 1, by omega, h9, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g3.down))⟩
  by_cases h10 : c < 11
  · exact ⟨10, 1, by omega, h10, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g4.down))⟩
  exact ⟨11, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_13_g5.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_17 : ∀ a x : ℕ, a < 17 → a.Coprime 17 → XLO ≤ x → x ≤ XHI →
    |psiMod x 17 a - (x : ℝ) / ((17 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 8 (by decide)
  have hsv : SpecValid spec17 := specValid_of_idx 8 (by decide)
  have he1 : LvlBatchOk spec17 1 16 l17_1 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun _ ht => by cases ht) (fun _ => by decide) s17_1_eq.down (all_get_ok kSome_17.down 0 (by decide))
  have he2 : LvlBatchOk spec17 2 18 l17_2 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (c16Chain23_eq spec17 rfl rfl rfl rfl (rowsForMod 8) 1 18 s17_23_b1_eq.down s17_23_b2_eq.down s17_23_s2_eq.down s17_23_s3_eq.down) (all_get_ok kSome_17.down 1 (by decide))
  have he3 : LvlBatchOk spec17 3 18 l17_3 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (c16Chain23_eq spec17 rfl rfl rfl rfl (rowsForMod 8) 1 18 s17_23_b1_eq.down s17_23_b2_eq.down s17_23_s2_eq.down s17_23_s3_eq.down) (all_get_ok kSome_17.down 2 (by decide))
  have he4 : LvlBatchOk spec17 4 19 l17_4 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) s17_4_eq.down (all_get_ok kSome_17.down 3 (by decide))
  have he5 : LvlBatchOk spec17 5 18 l17_5 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) s17_5_eq.down (all_get_ok kSome_17.down 4 (by decide))
  have he6 : LvlBatchOk spec17 6 16 l17_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s17_67_eq.down (all_get_ok kSome_17.down 5 (by decide))
  have he7 : LvlBatchOk spec17 7 16 l17_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s17_67_eq.down (all_get_ok kSome_17.down 6 (by decide))
  refine verifyModAuto_sound (sp := spec17) hsv wheel_W9_17
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 16 at hc
  by_cases h0 : c < 1
  · exact ⟨0, 1, by omega, h0, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g0.down)⟩
  by_cases h1 : c < 2
  · exact ⟨1, 1, by omega, h1, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g1.down)⟩
  by_cases h2 : c < 3
  · exact ⟨2, 1, by omega, h2, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g2.down)⟩
  by_cases h3 : c < 4
  · exact ⟨3, 1, by omega, h3, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g3.down)⟩
  by_cases h4 : c < 5
  · exact ⟨4, 1, by omega, h4, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g4.down)⟩
  by_cases h5 : c < 6
  · exact ⟨5, 1, by omega, h5, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g5.down)⟩
  by_cases h6 : c < 7
  · exact ⟨6, 1, by omega, h6, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g6.down)⟩
  by_cases h7 : c < 8
  · exact ⟨7, 1, by omega, h7, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g7.down)⟩
  by_cases h8 : c < 9
  · exact ⟨8, 1, by omega, h8, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g8.down)⟩
  by_cases h9 : c < 10
  · exact ⟨9, 1, by omega, h9, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g9.down)⟩
  by_cases h10 : c < 11
  · exact ⟨10, 1, by omega, h10, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g10.down)⟩
  by_cases h11 : c < 12
  · exact ⟨11, 1, by omega, h11, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g11.down)⟩
  by_cases h12 : c < 13
  · exact ⟨12, 1, by omega, h12, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g12.down)⟩
  by_cases h13 : c < 14
  · exact ⟨13, 1, by omega, h13, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g13.down)⟩
  by_cases h14 : c < 15
  · exact ⟨14, 1, by omega, h14, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g14.down)⟩
  exact ⟨15, 1, by omega, by omega, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_17_g15.down)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_19 : ∀ a x : ℕ, a < 19 → a.Coprime 19 → XLO ≤ x → x ≤ XHI →
    |psiMod x 19 a - (x : ℝ) / ((19 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 7 (by decide)
  have hsv : SpecValid spec19 := specValid_of_idx 7 (by decide)
  have he1 : LvlBatchOk spec19 1 19 l19_1 := lvlBatchOk_of_c2tailHalf_k1 hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (hfChain23_eq spec19 (rowsForMod 7) 1 19 false true famC9 id id 9 (fun _ => rfl) h1_19_23_ev_eq.down (fun _ => s19_23_ev_s1_eq.down) s19_23_ev_b1_eq.down s19_23_ev_b2_eq.down s19_23_ev_s2_eq.down s19_23_ev_s3_eq.down) (all_get_ok kSome_19.down 0 (by decide))
  have he2 : LvlBatchOk spec19 2 19 l19_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec19 (rowsForMod 7) 1 19 false true famC9 id id 9 (fun _ => rfl) h1_19_23_ev_eq.down (fun _ => s19_23_ev_s1_eq.down) s19_23_ev_b1_eq.down s19_23_ev_b2_eq.down s19_23_ev_s2_eq.down s19_23_ev_s3_eq.down) (hfChain23_eq spec19 (rowsForMod 7) 1 19 true false famC9 id id 9 (fun _ => rfl) (s1 := []) h1_19_23_ev_eq.down (fun h => nomatch h) s19_23_od_b1_eq.down s19_23_od_b2_eq.down s19_23_od_s2_eq.down s19_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_19.down 1 (by decide)) (all_get_ok kSome_19.down 2 (by decide))
  have he3 : LvlBatchOk spec19 3 19 l19_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec19 (rowsForMod 7) 1 19 false true famC9 id id 9 (fun _ => rfl) h1_19_23_ev_eq.down (fun _ => s19_23_ev_s1_eq.down) s19_23_ev_b1_eq.down s19_23_ev_b2_eq.down s19_23_ev_s2_eq.down s19_23_ev_s3_eq.down) (hfChain23_eq spec19 (rowsForMod 7) 1 19 true false famC9 id id 9 (fun _ => rfl) (s1 := []) h1_19_23_ev_eq.down (fun h => nomatch h) s19_23_od_b1_eq.down s19_23_od_b2_eq.down s19_23_od_s2_eq.down s19_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_19.down 3 (by decide)) (all_get_ok kSome_19.down 4 (by decide))
  have he4 : LvlBatchOk spec19 4 20 l19_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s19_4_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec19 h 2 20 [4] false false) h1_19_2_20_eq.down).trans (Stream.runC2TailHalfH1_eq spec19 (rowsForMod 7) 2 20 [4] false false))) (s19_4_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec19 h 2 20 [4] true false) h1_19_2_20_eq.down).trans (Stream.runC2TailHalfH1_eq spec19 (rowsForMod 7) 2 20 [4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_19.down 5 (by decide)) (all_get_ok kSome_19.down 6 (by decide))
  have he5 : LvlBatchOk spec19 5 19 l19_5 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s19_567_eq.down (all_get_ok kSome_19.down 7 (by decide))
  have he6 : LvlBatchOk spec19 6 19 l19_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s19_567_eq.down (all_get_ok kSome_19.down 8 (by decide))
  have he7 : LvlBatchOk spec19 7 19 l19_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s19_567_eq.down (all_get_ok kSome_19.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec19) hsv wheel_W9_19
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 18 at hc
  by_cases h0 : c < 2
  · exact ⟨0, 2, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g0.down))⟩
  by_cases h2 : c < 4
  · exact ⟨2, 2, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g1.down))⟩
  by_cases h4 : c < 6
  · exact ⟨4, 2, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g2.down))⟩
  by_cases h6 : c < 8
  · exact ⟨6, 2, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g3.down))⟩
  by_cases h8 : c < 9
  · exact ⟨8, 1, by omega, h8, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g4.down))⟩
  by_cases h9 : c < 11
  · exact ⟨9, 2, by omega, h9, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g0.down))⟩
  by_cases h11 : c < 13
  · exact ⟨11, 2, by omega, h11, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g1.down))⟩
  by_cases h13 : c < 15
  · exact ⟨13, 2, by omega, h13, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g2.down))⟩
  by_cases h15 : c < 17
  · exact ⟨15, 2, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g3.down))⟩
  exact ⟨17, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_19_g4.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_23 : ∀ a x : ℕ, a < 23 → a.Coprime 23 → XLO ≤ x → x ≤ XHI →
    |psiMod x 23 a - (x : ℝ) / ((23 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 6 (by decide)
  have hsv : SpecValid spec23 := specValid_of_idx 6 (by decide)
  have he1 : LvlBatchOk spec23 1 16 l23_1 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun _ ht => by cases ht) (fun _ => by decide) s23_1_eq.down (all_get_ok kSome_23.down 0 (by decide))
  have he2 : LvlBatchOk spec23 2 20 l23_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c11Chain234_eq spec23 rfl rfl rfl (rowsForMod 6) 2 20 false s23_234_ev_b1_eq.down s23_234_ev_b2_eq.down s23_234_ev_s2_eq.down s23_234_ev_s3_eq.down s23_234_ev_s4_eq.down) (c11Chain234_eq spec23 rfl rfl rfl (rowsForMod 6) 2 20 true s23_234_od_b1_eq.down s23_234_od_b2_eq.down s23_234_od_s2_eq.down s23_234_od_s3_eq.down s23_234_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_23.down 1 (by decide)) (all_get_ok kSome_23.down 2 (by decide))
  have he3 : LvlBatchOk spec23 3 20 l23_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c11Chain234_eq spec23 rfl rfl rfl (rowsForMod 6) 2 20 false s23_234_ev_b1_eq.down s23_234_ev_b2_eq.down s23_234_ev_s2_eq.down s23_234_ev_s3_eq.down s23_234_ev_s4_eq.down) (c11Chain234_eq spec23 rfl rfl rfl (rowsForMod 6) 2 20 true s23_234_od_b1_eq.down s23_234_od_b2_eq.down s23_234_od_s2_eq.down s23_234_od_s3_eq.down s23_234_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_23.down 3 (by decide)) (all_get_ok kSome_23.down 4 (by decide))
  have he4 : LvlBatchOk spec23 4 20 l23_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c11Chain234_eq spec23 rfl rfl rfl (rowsForMod 6) 2 20 false s23_234_ev_b1_eq.down s23_234_ev_b2_eq.down s23_234_ev_s2_eq.down s23_234_ev_s3_eq.down s23_234_ev_s4_eq.down) (c11Chain234_eq spec23 rfl rfl rfl (rowsForMod 6) 2 20 true s23_234_od_b1_eq.down s23_234_od_b2_eq.down s23_234_od_s2_eq.down s23_234_od_s3_eq.down s23_234_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_23.down 5 (by decide)) (all_get_ok kSome_23.down 6 (by decide))
  have he5 : LvlBatchOk spec23 5 19 l23_5 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s23_567_eq.down (all_get_ok kSome_23.down 7 (by decide))
  have he6 : LvlBatchOk spec23 6 19 l23_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s23_567_eq.down (all_get_ok kSome_23.down 8 (by decide))
  have he7 : LvlBatchOk spec23 7 19 l23_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s23_567_eq.down (all_get_ok kSome_23.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec23) hsv wheel_W9_23
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 22 at hc
  by_cases h0 : c < 2
  · exact ⟨0, 2, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g0.down))⟩
  by_cases h2 : c < 4
  · exact ⟨2, 2, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g1.down))⟩
  by_cases h4 : c < 6
  · exact ⟨4, 2, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g2.down))⟩
  by_cases h6 : c < 8
  · exact ⟨6, 2, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g3.down))⟩
  by_cases h8 : c < 10
  · exact ⟨8, 2, by omega, h8, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g4.down))⟩
  by_cases h10 : c < 11
  · exact ⟨10, 1, by omega, h10, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g5.down))⟩
  by_cases h11 : c < 13
  · exact ⟨11, 2, by omega, h11, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g0.down))⟩
  by_cases h13 : c < 15
  · exact ⟨13, 2, by omega, h13, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g1.down))⟩
  by_cases h15 : c < 17
  · exact ⟨15, 2, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g2.down))⟩
  by_cases h17 : c < 19
  · exact ⟨17, 2, by omega, h17, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g3.down))⟩
  by_cases h19 : c < 21
  · exact ⟨19, 2, by omega, h19, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g4.down))⟩
  exact ⟨21, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_23_g5.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_29 : ∀ a x : ℕ, a < 29 → a.Coprime 29 → XLO ≤ x → x ≤ XHI →
    |psiMod x 29 a - (x : ℝ) / ((29 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 5 (by decide)
  have hsv : SpecValid spec29 := specValid_of_idx 5 (by decide)
  have he1 : LvlBatchOk spec29 1 20 l29_1 := lvlBatchOk_of_c2tailHalf_k1 hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (hfChain23_eq spec29 (rowsForMod 5) 2 20 false true (famC2 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 (fun _ => rfl) h1_29_23_ev_eq.down (fun _ => s29_23_ev_s1_eq.down) s29_23_ev_b1_eq.down s29_23_ev_b2_eq.down s29_23_ev_s2_eq.down s29_23_ev_s3_eq.down) (all_get_ok kSome_29.down 0 (by decide))
  have he2 : LvlBatchOk spec29 2 20 l29_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec29 (rowsForMod 5) 2 20 false true (famC2 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 (fun _ => rfl) h1_29_23_ev_eq.down (fun _ => s29_23_ev_s1_eq.down) s29_23_ev_b1_eq.down s29_23_ev_b2_eq.down s29_23_ev_s2_eq.down s29_23_ev_s3_eq.down) (hfChain23_eq spec29 (rowsForMod 5) 2 20 true false (famI (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 (fun _ => rfl) (s1 := []) h1_29_23_ev_eq.down (fun h => nomatch h) s29_23_od_b1_eq.down s29_23_od_b2_eq.down s29_23_od_s2_eq.down s29_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_29.down 1 (by decide)) (all_get_ok kSome_29.down 2 (by decide))
  have he3 : LvlBatchOk spec29 3 20 l29_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec29 (rowsForMod 5) 2 20 false true (famC2 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 (fun _ => rfl) h1_29_23_ev_eq.down (fun _ => s29_23_ev_s1_eq.down) s29_23_ev_b1_eq.down s29_23_ev_b2_eq.down s29_23_ev_s2_eq.down s29_23_ev_s3_eq.down) (hfChain23_eq spec29 (rowsForMod 5) 2 20 true false (famI (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 (fun _ => rfl) (s1 := []) h1_29_23_ev_eq.down (fun h => nomatch h) s29_23_od_b1_eq.down s29_23_od_b2_eq.down s29_23_od_s2_eq.down s29_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_29.down 3 (by decide)) (all_get_ok kSome_29.down 4 (by decide))
  have he4 : LvlBatchOk spec29 4 20 l29_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s29_45_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec29 h 3 21 [4, 5] false false) h1_29_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec29 (rowsForMod 5) 3 21 [4, 5] false false))) (s29_45_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec29 h 3 21 [4, 5] true false) h1_29_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec29 (rowsForMod 5) 3 21 [4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_29.down 5 (by decide)) (all_get_ok kSome_29.down 6 (by decide))
  have he5 : LvlBatchOk spec29 5 20 l29_5 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s29_45_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec29 h 3 21 [4, 5] false false) h1_29_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec29 (rowsForMod 5) 3 21 [4, 5] false false))) (s29_45_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec29 h 3 21 [4, 5] true false) h1_29_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec29 (rowsForMod 5) 3 21 [4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_29.down 7 (by decide)) (all_get_ok kSome_29.down 8 (by decide))
  have he6 : LvlBatchOk spec29 6 16 l29_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s29_67_eq.down (all_get_ok kSome_29.down 9 (by decide))
  have he7 : LvlBatchOk spec29 7 16 l29_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s29_67_eq.down (all_get_ok kSome_29.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec29) hsv wheel_W9_29
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 28 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g3.down))⟩
  by_cases h12 : c < 14
  · exact ⟨12, 2, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g4.down))⟩
  by_cases h14 : c < 17
  · exact ⟨14, 3, by omega, h14, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g0.down))⟩
  by_cases h17 : c < 20
  · exact ⟨17, 3, by omega, h17, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g1.down))⟩
  by_cases h20 : c < 23
  · exact ⟨20, 3, by omega, h20, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g2.down))⟩
  by_cases h23 : c < 26
  · exact ⟨23, 3, by omega, h23, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g3.down))⟩
  exact ⟨26, 2, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_29_g4.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_31 : ∀ a x : ℕ, a < 31 → a.Coprime 31 → XLO ≤ x → x ≤ XHI →
    |psiMod x 31 a - (x : ℝ) / ((31 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 4 (by decide)
  have hsv : SpecValid spec31 := specValid_of_idx 4 (by decide)
  have he1 : LvlBatchOk spec31 1 20 l31_1 := lvlBatchOk_of_c2tailHalf_k1 hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (hfChain23_eq spec31 (rowsForMod 4) 2 20 false true (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 (fun _ => rfl) h1_31_23_ev_eq.down (fun _ => s31_23_ev_s1_eq.down) s31_23_ev_b1_eq.down s31_23_ev_b2_eq.down s31_23_ev_s2_eq.down s31_23_ev_s3_eq.down) (all_get_ok kSome_31.down 0 (by decide))
  have he2 : LvlBatchOk spec31 2 20 l31_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec31 (rowsForMod 4) 2 20 false true (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 (fun _ => rfl) h1_31_23_ev_eq.down (fun _ => s31_23_ev_s1_eq.down) s31_23_ev_b1_eq.down s31_23_ev_b2_eq.down s31_23_ev_s2_eq.down s31_23_ev_s3_eq.down) (hfChain23_eq spec31 (rowsForMod 4) 2 20 true false (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 (fun _ => rfl) (s1 := []) h1_31_23_ev_eq.down (fun h => nomatch h) s31_23_od_b1_eq.down s31_23_od_b2_eq.down s31_23_od_s2_eq.down s31_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_31.down 1 (by decide)) (all_get_ok kSome_31.down 2 (by decide))
  have he3 : LvlBatchOk spec31 3 20 l31_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec31 (rowsForMod 4) 2 20 false true (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 (fun _ => rfl) h1_31_23_ev_eq.down (fun _ => s31_23_ev_s1_eq.down) s31_23_ev_b1_eq.down s31_23_ev_b2_eq.down s31_23_ev_s2_eq.down s31_23_ev_s3_eq.down) (hfChain23_eq spec31 (rowsForMod 4) 2 20 true false (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 (fun _ => rfl) (s1 := []) h1_31_23_ev_eq.down (fun h => nomatch h) s31_23_od_b1_eq.down s31_23_od_b2_eq.down s31_23_od_s2_eq.down s31_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_31.down 3 (by decide)) (all_get_ok kSome_31.down 4 (by decide))
  have he4 : LvlBatchOk spec31 4 20 l31_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s31_45_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec31 h 3 21 [4, 5] false false) h1_31_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec31 (rowsForMod 4) 3 21 [4, 5] false false))) (s31_45_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec31 h 3 21 [4, 5] true false) h1_31_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec31 (rowsForMod 4) 3 21 [4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_31.down 5 (by decide)) (all_get_ok kSome_31.down 6 (by decide))
  have he5 : LvlBatchOk spec31 5 20 l31_5 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s31_45_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec31 h 3 21 [4, 5] false false) h1_31_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec31 (rowsForMod 4) 3 21 [4, 5] false false))) (s31_45_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec31 h 3 21 [4, 5] true false) h1_31_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec31 (rowsForMod 4) 3 21 [4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_31.down 7 (by decide)) (all_get_ok kSome_31.down 8 (by decide))
  have he6 : LvlBatchOk spec31 6 16 l31_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s31_67_eq.down (all_get_ok kSome_31.down 9 (by decide))
  have he7 : LvlBatchOk spec31 7 16 l31_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s31_67_eq.down (all_get_ok kSome_31.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec31) hsv wheel_W9_31
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 30 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g4.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g0.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g1.down))⟩
  by_cases h21 : c < 24
  · exact ⟨21, 3, by omega, h21, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g2.down))⟩
  by_cases h24 : c < 27
  · exact ⟨24, 3, by omega, h24, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g3.down))⟩
  exact ⟨27, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_31_g4.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_37 : ∀ a x : ℕ, a < 37 → a.Coprime 37 → XLO ≤ x → x ≤ XHI →
    |psiMod x 37 a - (x : ℝ) / ((37 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 3 (by decide)
  have hsv : SpecValid spec37 := specValid_of_idx 3 (by decide)
  have he1 : LvlBatchOk spec37 1 20 l37_1 := lvlBatchOk_of_c2tailHalf_k1 hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (hfChain23_eq spec37 (rowsForMod 3) 2 20 false true (famC2 famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 (fun _ => rfl) h1_37_23_ev_eq.down (fun _ => s37_23_ev_s1_eq.down) s37_23_ev_b1_eq.down s37_23_ev_b2_eq.down s37_23_ev_s2_eq.down s37_23_ev_s3_eq.down) (all_get_ok kSome_37.down 0 (by decide))
  have he2 : LvlBatchOk spec37 2 20 l37_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec37 (rowsForMod 3) 2 20 false true (famC2 famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 (fun _ => rfl) h1_37_23_ev_eq.down (fun _ => s37_23_ev_s1_eq.down) s37_23_ev_b1_eq.down s37_23_ev_b2_eq.down s37_23_ev_s2_eq.down s37_23_ev_s3_eq.down) (hfChain23_eq spec37 (rowsForMod 3) 2 20 true false (famI famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 (fun _ => rfl) (s1 := []) h1_37_23_ev_eq.down (fun h => nomatch h) s37_23_od_b1_eq.down s37_23_od_b2_eq.down s37_23_od_s2_eq.down s37_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_37.down 1 (by decide)) (all_get_ok kSome_37.down 2 (by decide))
  have he3 : LvlBatchOk spec37 3 20 l37_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (hfChain23_eq spec37 (rowsForMod 3) 2 20 false true (famC2 famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 (fun _ => rfl) h1_37_23_ev_eq.down (fun _ => s37_23_ev_s1_eq.down) s37_23_ev_b1_eq.down s37_23_ev_b2_eq.down s37_23_ev_s2_eq.down s37_23_ev_s3_eq.down) (hfChain23_eq spec37 (rowsForMod 3) 2 20 true false (famI famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 (fun _ => rfl) (s1 := []) h1_37_23_ev_eq.down (fun h => nomatch h) s37_23_od_b1_eq.down s37_23_od_b2_eq.down s37_23_od_s2_eq.down s37_23_od_s3_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_37.down 3 (by decide)) (all_get_ok kSome_37.down 4 (by decide))
  have he4 : LvlBatchOk spec37 4 20 l37_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s37_4_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec37 h 3 21 [4] false false) h1_37_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec37 (rowsForMod 3) 3 21 [4] false false))) (s37_4_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec37 h 3 21 [4] true false) h1_37_3_21_eq.down).trans (Stream.runC2TailHalfH1_eq spec37 (rowsForMod 3) 3 21 [4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_37.down 5 (by decide)) (all_get_ok kSome_37.down 6 (by decide))
  have he5 : LvlBatchOk spec37 5 19 l37_5 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s37_567_eq.down (all_get_ok kSome_37.down 7 (by decide))
  have he6 : LvlBatchOk spec37 6 19 l37_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s37_567_eq.down (all_get_ok kSome_37.down 8 (by decide))
  have he7 : LvlBatchOk spec37 7 19 l37_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s37_567_eq.down (all_get_ok kSome_37.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec37) hsv wheel_W9_37
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 36 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g4.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g5.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g0.down))⟩
  by_cases h21 : c < 24
  · exact ⟨21, 3, by omega, h21, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g1.down))⟩
  by_cases h24 : c < 27
  · exact ⟨24, 3, by omega, h24, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g2.down))⟩
  by_cases h27 : c < 30
  · exact ⟨27, 3, by omega, h27, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g3.down))⟩
  by_cases h30 : c < 33
  · exact ⟨30, 3, by omega, h30, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g4.down))⟩
  exact ⟨33, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_37_g5.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_41 : ∀ a x : ℕ, a < 41 → a.Coprime 41 → XLO ≤ x → x ≤ XHI →
    |psiMod x 41 a - (x : ℝ) / ((41 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 2 (by decide)
  have hsv : SpecValid spec41 := specValid_of_idx 2 (by decide)
  have he1 : LvlBatchOk spec41 1 16 l41_1 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun _ ht => by cases ht) (fun _ => by decide) s41_1_eq.down (all_get_ok kSome_41.down 0 (by decide))
  have he2 : LvlBatchOk spec41 2 19 l41_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s41_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec41 h 2 19 [2] false false) h1_41_2_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec41 (rowsForMod 2) 2 19 [2] false false))) (s41_2_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec41 h 2 19 [2] true false) h1_41_2_19_eq.down).trans (Stream.runC2TailHalfH1_eq spec41 (rowsForMod 2) 2 19 [2] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_41.down 1 (by decide)) (all_get_ok kSome_41.down 2 (by decide))
  have he3 : LvlBatchOk spec41 3 20 l41_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (hfChain34_eq spec41 (rowsForMod 2) 3 21 false (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 (fun _ => rfl) h1_41_3_21_eq.down s41_34_ev_b1_eq.down s41_34_ev_b2_eq.down s41_34_ev_s3_eq.down s41_34_ev_s4_eq.down) (hfChain34_eq spec41 (rowsForMod 2) 3 21 true (famNeg4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 (fun _ => rfl) h1_41_3_21_eq.down s41_34_od_b1_eq.down s41_34_od_b2_eq.down s41_34_od_s3_eq.down s41_34_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_41.down 3 (by decide)) (all_get_ok kSome_41.down 4 (by decide))
  have he4 : LvlBatchOk spec41 4 20 l41_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (hfChain34_eq spec41 (rowsForMod 2) 3 21 false (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 (fun _ => rfl) h1_41_3_21_eq.down s41_34_ev_b1_eq.down s41_34_ev_b2_eq.down s41_34_ev_s3_eq.down s41_34_ev_s4_eq.down) (hfChain34_eq spec41 (rowsForMod 2) 3 21 true (famNeg4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 (fun _ => rfl) h1_41_3_21_eq.down s41_34_od_b1_eq.down s41_34_od_b2_eq.down s41_34_od_s3_eq.down s41_34_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_41.down 5 (by decide)) (all_get_ok kSome_41.down 6 (by decide))
  have he5 : LvlBatchOk spec41 5 19 l41_5 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s41_567_eq.down (all_get_ok kSome_41.down 7 (by decide))
  have he6 : LvlBatchOk spec41 6 19 l41_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s41_567_eq.down (all_get_ok kSome_41.down 8 (by decide))
  have he7 : LvlBatchOk spec41 7 19 l41_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s41_567_eq.down (all_get_ok kSome_41.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec41) hsv wheel_W9_41
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 40 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g4.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g5.down))⟩
  by_cases h18 : c < 20
  · exact ⟨18, 2, by omega, h18, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g6.down))⟩
  by_cases h20 : c < 23
  · exact ⟨20, 3, by omega, h20, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g0.down))⟩
  by_cases h23 : c < 26
  · exact ⟨23, 3, by omega, h23, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g1.down))⟩
  by_cases h26 : c < 29
  · exact ⟨26, 3, by omega, h26, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g2.down))⟩
  by_cases h29 : c < 32
  · exact ⟨29, 3, by omega, h29, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g3.down))⟩
  by_cases h32 : c < 35
  · exact ⟨32, 3, by omega, h32, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g4.down))⟩
  by_cases h35 : c < 38
  · exact ⟨35, 3, by omega, h35, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g5.down))⟩
  exact ⟨38, 2, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_41_g6.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_43 : ∀ a x : ℕ, a < 43 → a.Coprime 43 → XLO ≤ x → x ≤ XHI →
    |psiMod x 43 a - (x : ℝ) / ((43 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 1 (by decide)
  have hsv : SpecValid spec43 := specValid_of_idx 1 (by decide)
  have he1 : LvlBatchOk spec43 1 16 l43_1 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun _ ht => by cases ht) (fun _ => by decide) s43_1_eq.down (all_get_ok kSome_43.down 0 (by decide))
  have he2 : LvlBatchOk spec43 2 20 l43_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 false s43_2345_ev_b1_eq.down s43_2345_ev_b2_eq.down s43_2345_ev_s2_eq.down s43_2345_ev_s3_eq.down s43_2345_ev_b4_eq.down s43_2345_ev_s4_eq.down s43_2345_ev_s5_eq.down) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 true s43_2345_od_b1_eq.down s43_2345_od_b2_eq.down s43_2345_od_s2_eq.down s43_2345_od_s3_eq.down s43_2345_od_b4_eq.down s43_2345_od_s4_eq.down s43_2345_od_s5_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_43.down 1 (by decide)) (all_get_ok kSome_43.down 2 (by decide))
  have he3 : LvlBatchOk spec43 3 20 l43_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 false s43_2345_ev_b1_eq.down s43_2345_ev_b2_eq.down s43_2345_ev_s2_eq.down s43_2345_ev_s3_eq.down s43_2345_ev_b4_eq.down s43_2345_ev_s4_eq.down s43_2345_ev_s5_eq.down) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 true s43_2345_od_b1_eq.down s43_2345_od_b2_eq.down s43_2345_od_s2_eq.down s43_2345_od_s3_eq.down s43_2345_od_b4_eq.down s43_2345_od_s4_eq.down s43_2345_od_s5_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_43.down 3 (by decide)) (all_get_ok kSome_43.down 4 (by decide))
  have he4 : LvlBatchOk spec43 4 20 l43_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 false s43_2345_ev_b1_eq.down s43_2345_ev_b2_eq.down s43_2345_ev_s2_eq.down s43_2345_ev_s3_eq.down s43_2345_ev_b4_eq.down s43_2345_ev_s4_eq.down s43_2345_ev_s5_eq.down) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 true s43_2345_od_b1_eq.down s43_2345_od_b2_eq.down s43_2345_od_s2_eq.down s43_2345_od_s3_eq.down s43_2345_od_b4_eq.down s43_2345_od_s4_eq.down s43_2345_od_s5_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_43.down 5 (by decide)) (all_get_ok kSome_43.down 6 (by decide))
  have he5 : LvlBatchOk spec43 5 20 l43_5 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 false s43_2345_ev_b1_eq.down s43_2345_ev_b2_eq.down s43_2345_ev_s2_eq.down s43_2345_ev_s3_eq.down s43_2345_ev_b4_eq.down s43_2345_ev_s4_eq.down s43_2345_ev_s5_eq.down) (c43Chain2345_eq spec43 rfl rfl rfl (rowsForMod 1) 3 21 true s43_2345_od_b1_eq.down s43_2345_od_b2_eq.down s43_2345_od_s2_eq.down s43_2345_od_s3_eq.down s43_2345_od_b4_eq.down s43_2345_od_s4_eq.down s43_2345_od_s5_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_43.down 7 (by decide)) (all_get_ok kSome_43.down 8 (by decide))
  have he6 : LvlBatchOk spec43 6 16 l43_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s43_67_eq.down (all_get_ok kSome_43.down 9 (by decide))
  have he7 : LvlBatchOk spec43 7 16 l43_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s43_67_eq.down (all_get_ok kSome_43.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec43) hsv wheel_W9_43
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 42 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g4.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g5.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g6.down))⟩
  by_cases h21 : c < 24
  · exact ⟨21, 3, by omega, h21, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g0.down))⟩
  by_cases h24 : c < 27
  · exact ⟨24, 3, by omega, h24, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g1.down))⟩
  by_cases h27 : c < 30
  · exact ⟨27, 3, by omega, h27, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g2.down))⟩
  by_cases h30 : c < 33
  · exact ⟨30, 3, by omega, h30, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g3.down))⟩
  by_cases h33 : c < 36
  · exact ⟨33, 3, by omega, h33, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g4.down))⟩
  by_cases h36 : c < 39
  · exact ⟨36, 3, by omega, h36, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g5.down))⟩
  exact ⟨39, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_43_g6.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_47 : ∀ a x : ℕ, a < 47 → a.Coprime 47 → XLO ≤ x → x ≤ XHI →
    |psiMod x 47 a - (x : ℝ) / ((47 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 0 (by decide)
  have hsv : SpecValid spec47 := specValid_of_idx 0 (by decide)
  have he1 : LvlBatchOk spec47 1 16 l47_1 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun _ ht => by cases ht) (fun _ => by decide) s47_1_eq.down (all_get_ok kSome_47.down 0 (by decide))
  have he2 : LvlBatchOk spec47 2 20 l47_2 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c23Chain234_eq spec47 rfl rfl rfl (rowsForMod 0) 3 21 false s47_234_ev_b1_eq.down s47_234_ev_b2_eq.down s47_234_ev_s2_eq.down s47_234_ev_s3_eq.down s47_234_ev_s4_eq.down) (c23Chain234_eq spec47 rfl rfl rfl (rowsForMod 0) 3 21 true s47_234_od_b1_eq.down s47_234_od_b2_eq.down s47_234_od_s2_eq.down s47_234_od_s3_eq.down s47_234_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_47.down 1 (by decide)) (all_get_ok kSome_47.down 2 (by decide))
  have he3 : LvlBatchOk spec47 3 20 l47_3 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c23Chain234_eq spec47 rfl rfl rfl (rowsForMod 0) 3 21 false s47_234_ev_b1_eq.down s47_234_ev_b2_eq.down s47_234_ev_s2_eq.down s47_234_ev_s3_eq.down s47_234_ev_s4_eq.down) (c23Chain234_eq spec47 rfl rfl rfl (rowsForMod 0) 3 21 true s47_234_od_b1_eq.down s47_234_od_b2_eq.down s47_234_od_s2_eq.down s47_234_od_s3_eq.down s47_234_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_47.down 3 (by decide)) (all_get_ok kSome_47.down 4 (by decide))
  have he4 : LvlBatchOk spec47 4 20 l47_4 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (c23Chain234_eq spec47 rfl rfl rfl (rowsForMod 0) 3 21 false s47_234_ev_b1_eq.down s47_234_ev_b2_eq.down s47_234_ev_s2_eq.down s47_234_ev_s3_eq.down s47_234_ev_s4_eq.down) (c23Chain234_eq spec47 rfl rfl rfl (rowsForMod 0) 3 21 true s47_234_od_b1_eq.down s47_234_od_b2_eq.down s47_234_od_s2_eq.down s47_234_od_s3_eq.down s47_234_od_s4_eq.down) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_47.down 5 (by decide)) (all_get_ok kSome_47.down 6 (by decide))
  have he5 : LvlBatchOk spec47 5 20 l47_5 := lvlBatchOk_of_c2tailHalf hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s47_5_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec47 h 4 20 [5] false false) h1_47_4_20_eq.down).trans (Stream.runC2TailHalfH1_eq spec47 (rowsForMod 0) 4 20 [5] false false))) (s47_5_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec47 h 4 20 [5] true false) h1_47_4_20_eq.down).trans (Stream.runC2TailHalfH1_eq spec47 (rowsForMod 0) 4 20 [5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_47.down 7 (by decide)) (all_get_ok kSome_47.down 8 (by decide))
  have he6 : LvlBatchOk spec47 6 16 l47_6 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s47_67_eq.down (all_get_ok kSome_47.down 9 (by decide))
  have he7 : LvlBatchOk spec47 7 16 l47_7 := lvlBatchOk_of_tail hsv hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s47_67_eq.down (all_get_ok kSome_47.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec47) hsv wheel_W9_47
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 46 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g4.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g5.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g6.down))⟩
  by_cases h21 : c < 23
  · exact ⟨21, 2, by omega, h21, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g7.down))⟩
  by_cases h23 : c < 26
  · exact ⟨23, 3, by omega, h23, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g0.down))⟩
  by_cases h26 : c < 29
  · exact ⟨26, 3, by omega, h26, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g1.down))⟩
  by_cases h29 : c < 32
  · exact ⟨29, 3, by omega, h29, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g2.down))⟩
  by_cases h32 : c < 35
  · exact ⟨32, 3, by omega, h32, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g3.down))⟩
  by_cases h35 : c < 38
  · exact ⟨35, 3, by omega, h35, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g4.down))⟩
  by_cases h38 : c < 41
  · exact ⟨38, 3, by omega, h38, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g5.down))⟩
  by_cases h41 : c < 44
  · exact ⟨41, 3, by omega, h41, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g6.down))⟩
  exact ⟨44, 2, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_47_g7.down))⟩

end Certs
end F260

theorem Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473 :
  ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 := by
  intro q a x h3 h52 hodd hp ha hcop hxlo hxhi
  have hlo : F260.XLO ≤ x := by simpa [F260.XLO] using hxlo
  have hhi : x ≤ F260.XHI := by simpa [F260.XHI] using hxhi
  have hsum : (∑ k ∈ Finset.range (x + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) = F260.psiMod x q a := rfl
  rw [hsum]
  rcases F260.oddPrime14_cases h3 h52 hodd hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact F260.Certs.bound_3 a x ha hcop hlo hhi
  · exact F260.Certs.bound_5 a x ha hcop hlo hhi
  · exact F260.Certs.bound_7 a x ha hcop hlo hhi
  · exact F260.Certs.bound_11 a x ha hcop hlo hhi
  · exact F260.Certs.bound_13 a x ha hcop hlo hhi
  · exact F260.Certs.bound_17 a x ha hcop hlo hhi
  · exact F260.Certs.bound_19 a x ha hcop hlo hhi
  · exact F260.Certs.bound_23 a x ha hcop hlo hhi
  · exact F260.Certs.bound_29 a x ha hcop hlo hhi
  · exact F260.Certs.bound_31 a x ha hcop hlo hhi
  · exact F260.Certs.bound_37 a x ha hcop hlo hhi
  · exact F260.Certs.bound_41 a x ha hcop hlo hhi
  · exact F260.Certs.bound_43 a x ha hcop hlo hhi
  · exact F260.Certs.bound_47 a x ha hcop hlo hhi
