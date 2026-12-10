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
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP11

open scoped BigOperators
noncomputable section

namespace F260
namespace RowSieve
open Finset PackedWord HistSieve
noncomputable section

theorem pack32_fused_eq {S M K : ℕ} (hS : 156 ≤ S)
    {S_w : ℕ} {L0 L1 L2 L3 : ℕ → ℕ → ℕ}
    (hL : ∀ t < K, ∀ q < M, L0 t q ≤ 1 ∧ L1 t q ≤ 1 ∧ L2 t q ≤ 1 ∧ L3 t q ≤ 1)
    (hbit : ∀ q < M, ∀ u < 128,
      S_w.testBit (S * q + u) =
        decide (u % 4 = 0 ∧ (u % 32) / 4 < K ∧
          (match u / 32 with | 0 => L0 | 1 => L1 | 2 => L2 | _ => L3) ((u % 32) / 4) q = 1)) :
    let q1 := S_w ||| (S_w >>> 31)
    (q1 ||| (q1 >>> 62)) &&& repW S M 0xffffffff =
      word (2 ^ S) M (fun q => word (2 ^ 4) 8 (fun t => if t < K then pack4Fn 1 (L0 t) (L1 t) (L2 t) (L3 t) q else 0)) := by
  intro q1
  have hSpos : 0 < S := by omega
  have hm32 : (0xffffffff : ℕ) < 2 ^ S :=
    lt_of_lt_of_le (by decide : 0xffffffff < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
  let g : ℕ → ℕ → ℕ := fun q t => if t < K then pack4Fn 1 (L0 t) (L1 t) (L2 t) (L3 t) q else 0
  have hg_lt : ∀ q < M, ∀ t < 8, g q t < 2 ^ 4 := fun q hq t _ => by
    dsimp [g]; split_ifs with ht
    · have := hL t ht q hq; unfold pack4Fn; omega
    · decide
  have hP_lt : ∀ q < M, word (2 ^ 4) 8 (g q) < 2 ^ 32 := fun q hq => by
    have := word_bound (2 ^ 4) 8 (g q) (by decide) (hg_lt q hq)
    rwa [show (2 ^ 4) ^ 8 = 2 ^ 32 by decide] at this
  have hP_S : ∀ q < M, word (2 ^ 4) 8 (g q) < 2 ^ S := fun q hq =>
    (hP_lt q hq).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro idx
  by_cases hidx : idx < S * M
  · set q := idx / S; set b := idx % S
    have hq : q < M := (Nat.div_lt_iff_lt_mul hSpos).2 (by simpa [mul_comm] using hidx)
    have hb : b < S := Nat.mod_lt idx hSpos
    have heq : S * q + b = idx := Nat.div_add_mod idx S
    rw [← heq, Nat.testBit_and, repW_bit S M 0xffffffff q b hSpos hm32 hq hb, word_testBit hP_S hq hb]
    by_cases hb32 : b < 32
    · have hm_t : (0xffffffff : ℕ).testBit b = true := by
        rw [show (0xffffffff : ℕ) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hb32]
      rw [hm_t, Bool.and_true]
      dsimp only [q1]
      simp only [Nat.testBit_or, Nat.testBit_shiftRight,
        show 31 + (S * q + b) = S * q + (b + 31) by omega,
        show 62 + (S * q + b) = S * q + (b + 62) by omega,
        show 31 + (S * q + (b + 62)) = S * q + (b + 93) by omega]
      rw [hbit q hq b (by omega), hbit q hq (b + 31) (by omega),
        hbit q hq (b + 62) (by omega), hbit q hq (b + 93) (by omega)]
      set t := b / 4; set j := b % 4
      have ht8 : t < 8 := by omega
      have hj4 : j < 4 := Nat.mod_lt b (by decide)
      have hbeq : b = 4 * t + j := (Nat.div_add_mod b 4).symm
      rw [hbeq, word_testBit (hg_lt q hq) ht8 hj4]
      have hp4_bit : ∀ (a0 a1 a2 a3 r : ℕ), a0 ≤ 1 → a1 ≤ 1 → a2 ≤ 1 → a3 ≤ 1 → r < 4 →
          (a0 + 2 * a1 + 4 * a2 + 8 * a3).testBit r =
            decide ((match r with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) = 1) := fun a0 a1 a2 a3 r h0 h1 h2 h3 hr => by
        interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> interval_cases r <;> decide
      have hmod_f : ∀ (u : ℕ) (P : Prop) [Decidable P], u % 4 ≠ 0 → decide (u % 4 = 0 ∧ P) = false :=
        fun _ _ _ h => decide_eq_false fun h' => h h'.1
      have hmod_t : ∀ (u : ℕ) (P : Prop) [Decidable P], u % 4 = 0 → decide (u % 4 = 0 ∧ P) = decide P :=
        fun _ _ _ h => by simp [h]
      interval_cases j
      · rw [hmod_f (4 * t + 0 + 31) _ (by omega),
          hmod_f (4 * t + 0 + 62) _ (by omega), hmod_f (4 * t + 0 + 93) _ (by omega)]
        simp only [true_and, Bool.or_false]
        have hd1 : (4 * t + 0) % 32 / 4 = t := by omega
        have hd2 : (4 * t + 0) / 32 = 0 := by omega
        rw [hd1, hd2]
        dsimp [g]; split_ifs with htK
        · have hl := hL t htK q hq
          simpa [pack4Fn, htK] using (hp4_bit _ _ _ _ 0 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 (by decide)).symm
        · simp [htK]
      · rw [hmod_t (4 * t + 1 + 31) _ (by omega),
          hmod_f (4 * t + 1 + 62) _ (by omega), hmod_f (4 * t + 1 + 93) _ (by omega)]
        simp only [OfNat.one_ne_ofNat, false_and, decide_false, Bool.false_or, Bool.or_false]
        have hd1 : (4 * t + 1 + 31) % 32 / 4 = t := by omega
        have hd2 : (4 * t + 1 + 31) / 32 = 1 := by omega
        rw [hd1, hd2]
        dsimp [g]; split_ifs with htK
        · have hl := hL t htK q hq
          simpa [pack4Fn, htK] using (hp4_bit _ _ _ _ 1 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 (by decide)).symm
        · simp [htK]
      · rw [hmod_f (4 * t + 2 + 31) _ (by omega),
          hmod_t (4 * t + 2 + 62) _ (by omega), hmod_f (4 * t + 2 + 93) _ (by omega)]
        simp only [Nat.reduceEqDiff, false_and, decide_false, Bool.false_or, Bool.or_false]
        have hd1 : (4 * t + 2 + 62) % 32 / 4 = t := by omega
        have hd2 : (4 * t + 2 + 62) / 32 = 2 := by omega
        rw [hd1, hd2]
        dsimp [g]; split_ifs with htK
        · have hl := hL t htK q hq
          simpa [pack4Fn, htK] using (hp4_bit _ _ _ _ 2 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 (by decide)).symm
        · simp [htK]
      · rw [hmod_f (4 * t + 3 + 31) _ (by omega),
          hmod_f (4 * t + 3 + 62) _ (by omega), hmod_t (4 * t + 3 + 93) _ (by omega)]
        simp only [Nat.reduceEqDiff, false_and, decide_false, Bool.false_or, Bool.or_false]
        have hd1 : (4 * t + 3 + 93) % 32 / 4 = t := by omega
        have hd2 : (4 * t + 3 + 93) / 32 = 3 := by omega
        rw [hd1, hd2]
        dsimp [g]; split_ifs with htK
        · have hl := hL t htK q hq
          simpa [pack4Fn, htK] using (hp4_bit _ _ _ _ 3 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 (by decide)).symm
        · simp [htK]
    · rw [Nat.testBit_lt_two_pow ((by decide : 0xffffffff < 2 ^ 32).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.and_false,
        Nat.testBit_lt_two_pow ((hP_lt q hq).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · rw [Nat.testBit_and, repW_eq S M 0xffffffff hSpos, high_word _ (fun _ _ => hm32) (by omega),
      Bool.and_false, high_word _ hP_S (by omega)]

theorem extract_nib32_word {M off : ℕ} (hoff : off < 8) {g : ℕ → ℕ → ℕ}
    (hg : ∀ t < 8, ∀ q < M, g t q < 2 ^ 4) :
    (word (2 ^ 32) M (fun q => word (2 ^ 4) 8 (fun t => g t q)) >>> (4 * off)) &&& repW 32 M 15 =
      word (2 ^ 32) M (fun q => g off q) := by
  have hP : ∀ q < M, word (2 ^ 4) 8 (fun t => g t q) < 2 ^ 32 := fun q hq => by
    have := word_bound (2 ^ 4) 8 (fun t => g t q) (by decide) (fun t ht => hg t ht q hq)
    rwa [show (2 ^ 4) ^ 8 = 2 ^ 32 by decide] at this
  have hgoff : ∀ q < M, g off q < 2 ^ 32 := fun q hq => (hg off hoff q hq).trans (by decide)
  apply Nat.eq_of_testBit_eq; intro idx
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hidx : idx < 32 * M
  · set q := idx / 32; set b := idx % 32
    have hq : q < M := by omega
    have hb : b < 32 := Nat.mod_lt idx (by decide)
    have heq : 32 * q + b = idx := Nat.div_add_mod idx 32
    rw [← heq, repW_bit 32 M 15 q b (by decide) (by decide) hq hb, word_testBit hgoff hq hb]
    by_cases hb4 : b < 4
    · have h15t : (15 : ℕ).testBit b = true := by interval_cases b <;> decide
      rw [h15t, Bool.and_true, show 4 * off + (32 * q + b) = 32 * q + (4 * off + b) by omega,
        word_testBit hP hq (by omega), word_testBit (fun t ht => hg t ht q hq) hoff hb4]
    · rw [Nat.testBit_lt_two_pow ((by decide : 15 < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.and_false,
        Nat.testBit_lt_two_pow ((hg off hoff q hq).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · rw [repW_eq 32 M 15 (by decide), high_word _ (fun _ _ => (by decide : 15 < 2 ^ 32)) (by omega),
      Bool.and_false, high_word _ hgoff (by omega)]

end
end RowSieve
end F260

namespace F260
namespace Fine35
open Finset PackedWord MicroGrid ZModEngine HistSieve RowSieve UBound FastUnpack PowerEngine F260.Stream
noncomputable section

set_option maxHeartbeats 3200000 in
theorem checkOneClassFine_sound {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hsv : SpecValid (fineSpec d))
    (hwheel : WheelCert.ErrorBound W9 (fineSpec d).q (WheelCert.rhoQ (fineSpec d).q) (((fineSpec d).eNum : ℝ) / 10))
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {kcs : List KnotChunk} (hkcs_len : kcs.length = nChunkW (fineSpec d).st0)
    (hkcs_v : ∀ ch < nChunkW (fineSpec d).st0, KnotChunkValid (fineSpec d).st0 ch (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩))
    {h1Totals : List ℕ} (h1len : h1Totals.length = (fineSpec d).phi)
    (h1get : ∀ c (hc : c < (fineSpec d).phi), h1Totals[c]'(h1len ▸ hc) = wheelCountQ W9 (fineSpec d).q (elemIdx (fineSpec d) c) BCUT)
    {l1 f2 f3 f4 l5 l6 l7 : List LevelSum}
    {w5 w6 w7 : ℕ}
    (hw_bd : 16 ≤ w5 ∧ w5 ≤ 20 ∧ 16 ≤ w6 ∧ w6 ≤ 20 ∧ 16 ≤ w7 ∧ w7 ≤ 20)
    {c : ℕ} (hc : c < (fineSpec d).phi)
    (hs1 : ∀ m, jloQ (shOf (fineSpec d) 1) - 1 ≤ m →
      (∑ i ∈ range (m + 1), cntC (fineSpec d) c 1 i) = (l1.getD c emptyLevelSum).cbL ∧
      (∑ i ∈ range (m + 1), i * cntC (fineSpec d) c 1 i) = (l1.getD c emptyLevelSum).w0L)
    (hf2 : FineLevelValid d c 2 (fineW 2) (f2.getD c emptyLevelSum))
    (hf3 : FineLevelValid d c 3 (fineW 3) (f3.getD c emptyLevelSum))
    (hf4 : FineLevelValid d c 4 (fineW 4) (f4.getD c emptyLevelSum))
    (hsK : ∀ (k w : ℕ) (ls : LevelSum),
      ((k = 5 ∧ w = w5 ∧ ls = l5.getD c emptyLevelSum) ∨
       (k = 6 ∧ w = w6 ∧ ls = l6.getD c emptyLevelSum) ∨
       (k = 7 ∧ w = w7 ∧ ls = l7.getD c emptyLevelSum)) →
      let sp := fineSpec d; let sh := shOf sp k; let st := sp.st0 >>> sh
      let sLoU := jloQ sh - st + 1; let sLoL := sLoU - k
      ls.cbL = ∑ i ∈ range sLoL, gTruncC sp c k i ∧
      ls.w0L = ∑ i ∈ range sLoL, i * gTruncC sp c k i ∧
      ls.cbU = ∑ i ∈ range sLoU, gTruncC sp c k i ∧
      ls.w0U = ∑ i ∈ range sLoU, i * gTruncC sp c k i ∧
      ls.prevK0 = word (2 ^ w) k (fun t => gTruncC sp c k (sLoL + t)) ∧
      ls.chunks.length = nChunkW sp.st0 ∧
      (∀ ch < nChunkW sp.st0,
        ls.chunks.getD ch 0 = word (2 ^ w) (st * KW) (fun u => gTruncC sp c k (sLoU + st * KW * ch + u))) ∧
      (∀ i, gTruncC sp c k i < 2 ^ w))
    (hrun : checkOneClassFine d (mkFineMasks d w5 w6 w7)
      kcs (kcs.map (mkChunkPrep (fineSpec d) logDs)) logDs h1Totals l1 f2 f3 f4 l5 l6 l7 c = true) :
    let sp := fineSpec d
    let xOf := fun r => MicroGrid.node0 (jlo0Const + sp.st0 * r)
    (∀ r < nKnotsOf sp.st0,
      (xOf (r + 1) : ℝ) / (sp.phi : ℝ) - 4 * √(xOf r : ℝ) ≤ psiMod (xOf r) sp.q (elemIdx sp c)) ∧
    (∀ r, 1 ≤ r → r < nKnotsOf sp.st0 →
      psiMod (xOf r) sp.q (elemIdx sp c) ≤ (xOf (r - 1) : ℝ) / (sp.phi : ℝ) + 4 * √(xOf (r - 1) : ℝ)) := by
  intro sp xOf
  set cm := mkFineMasks d w5 w6 w7
  have hst0_eq : sp.st0 = if d = 1 then 4 else 2 := by dsimp [sp]; unfold fineSpec spec5F spec3F; interval_cases d <;> rfl
  have hst0 : sp.st0 = 2 ∨ sp.st0 = 4 ∨ sp.st0 = 8 ∨ sp.st0 = 16 ∨ sp.st0 = 32 ∨ sp.st0 = 64 := sv_st0 hsv
  have hst_le8 : ∀ k, 5 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8 := fun k hk5 hk7 => by
    dsimp [sp]; unfold fineSpec spec5F spec3F shOf; interval_cases d <;> interval_cases k <;> decide
  have hst_vals : ∀ k, 5 ≤ k → k ≤ 7 →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      (st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8) ∧ (1 <<< sh) * st = sp.st0 ∧ 16 ≤ jloQ sh ∧ k ≤ st * KW := fun k hk5 hk7 => by
    dsimp [sp]; unfold fineSpec spec5F spec3F shOf jloQ jlo0Const KW
    interval_cases d <;> interval_cases k <;> decide
  have hpk_le8 : ∀ k, 5 ≤ k → k ≤ 7 → (1 : ℕ) <<< shOf sp k ≤ 8 := fun k hk5 hk7 => by
    dsimp [sp]; unfold fineSpec spec5F spec3F shOf; interval_cases d <;> interval_cases k <;> decide
  have hjlo_mul : ∀ k, 5 ≤ k → k ≤ 7 → (1 <<< shOf sp k) * jloQ (shOf sp k) = jlo0Const := fun k hk5 hk7 => by
    dsimp [sp]; unfold fineSpec spec5F spec3F shOf jloQ jlo0Const; interval_cases d <;> interval_cases k <;> decide
  have hfine_mk : ∀ {k : ℕ} {ls : LevelSum} (hk2 : 2 ≤ k) (hk4 : k ≤ 4),
      FineLevelValid d c k (fineW k) ls →
      let jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
      let sLoU := jloF - 7; let sLoL := sLoU - (k + 1)
      ls.cbL = ∑ i ∈ range sLoL, gTruncF d c k i ∧
      ls.w0L = ∑ i ∈ range sLoL, i * gTruncF d c k i ∧
      ls.cbU = ∑ i ∈ range sLoU, gTruncF d c k i ∧
      ls.w0U = ∑ i ∈ range sLoU, i * gTruncF d c k i ∧
      ls.prevK0 = word (2 ^ fineW k) (k + 1) (fun t => gTruncF d c k (sLoL + t)) ∧
      ls.chunks.length = nChunkW sp.st0 ∧
      (∀ ch < nChunkW sp.st0,
        ls.chunks.getD ch 0 = word (2 ^ fineW k) (8 * KW) (fun u => gTruncF d c k (sLoU + 8 * KW * ch + u))) ∧
      (∀ i, gTruncF d c k i < 2 ^ fineW k) := by
    intro k ls hk2 hk4 hfv
    unfold FineLevelValid at hfv; dsimp only at hfv ⊢
    rw [← hst0_eq] at hfv
    have hlt_sLoU : 2 ^ d * jlo0Const + 2 ^ (d - 1) - 7 ≤ k * origF d + lenF d k := by
      unfold origF lenF jlo0Const jhi0Const baseOrigin; interval_cases d <;> interval_cases k <;> decide
    have hlo_eq : ∀ i, i < 2 ^ d * jlo0Const + 2 ^ (d - 1) - 7 → cntF d c k i = gTruncF d c k i := fun i hi => by
      dsimp [gTruncF]; rw [ite_eq_left (by omega)]
    refine ⟨hfv.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (by have := mem_range.mp hi; omega)),
      hfv.2.1.trans (Finset.sum_congr rfl fun i hi => congrArg (i * ·) (hlo_eq i (by have := mem_range.mp hi; omega))),
      hfv.2.2.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (mem_range.mp hi)),
      hfv.2.2.2.1.trans (Finset.sum_congr rfl fun i hi => congrArg (i * ·) (hlo_eq i (mem_range.mp hi))),
      hfv.2.2.2.2.1.trans (word_congr fun t ht => hlo_eq _ (by
        have : 16 ≤ 2 ^ d * jlo0Const + 2 ^ (d - 1) := by unfold jlo0Const; interval_cases d <;> decide
        omega)),
      hfv.2.2.2.2.2.1,
      fun ch hch => (hfv.2.2.2.2.2.2.1 ch hch).trans (word_congr fun u _ => by
        dsimp only [gTruncF, cntF]
        exact congrArg (fun idx => if idx < k * origF d + lenF d k then countQ (fineSpec d).q BCUT (binF d) k (elemIdx (fineSpec d) c) idx else 0) (by ring)),
      fun i => by
        dsimp [gTruncF, cntF]; split_ifs with hi
        · by_cases hge : k * origF d ≤ i
          · simpa only [show k * origF d + (i - k * origF d) = i by omega] using hfv.2.2.2.2.2.2.2 (i - k * origF d) (by omega)
          · have hz : countQ (fineSpec d).q BCUT (binF d) k (elemIdx (fineSpec d) c) i = 0 := by
              unfold countQ; apply Finset.sum_eq_zero; intro t _
              rw [ite_eq_right]; rintro ⟨heq, _⟩; have := tindexF_ge_orig hd2 t; omega
            rw [hz]; exact Nat.two_pow_pos _
        · exact Nat.two_pow_pos _⟩
  set s1 := l1.getD c emptyLevelSum
  let b1Lo : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) - 1260 * (s1.cbL : ℝ))
  let b1Hi : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) + (1260 * 4096 : ℝ) * (s1.cbL : ℝ))
  have h2 := hfine_mk (by decide) (by decide) hf2
  have h3 := hfine_mk (by decide) (by decide) hf3
  have h4 := hfine_mk (by decide) (by decide) hf4
  have h5 := hsK 5 w5 (l5.getD c emptyLevelSum) (Or.inl ⟨rfl, rfl, rfl⟩)
  have h6 := hsK 6 w6 (l6.getD c emptyLevelSum) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have h7 := hsK 7 w7 (l7.getD c emptyLevelSum) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  set jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
  have hloop : ∀ (remCh ch dCur scLP scLN scHP scHN p2 p3 p4 p5 p6 p7 : ℕ)
      (cur : LongEntry) (rem : List (ℕ × LongEntry)),
      ch + remCh = nChunkW sp.st0 →
      JumpTableValid sp c ((dCur, cur) :: rem) →
      (ch < nChunkW sp.st0 → dCur ≤ xOf (KW * ch) / (BCUT + 1)) →
      ((scLP : ℝ) - (scLN : ℝ) = b1Lo - baseHiF d c 2 ch + baseLoF d c 3 ch - baseHiF d c 4 ch +
        baseLoC sp c 5 ch - baseHiC sp c 6 ch + baseLoC sp c 7 ch) →
      ((scHP : ℝ) - (scHN : ℝ) = b1Hi - baseLoF d c 2 ch + baseHiF d c 3 ch - baseLoF d c 4 ch +
        baseHiC sp c 5 ch - baseLoC sp c 6 ch + baseHiC sp c 7 ch) →
      p2 = word (2 ^ fineW 2) 3 (fun t => gTruncF d c 2 (jloF - 7 - 3 + 8 * KW * ch + t)) →
      p3 = word (2 ^ fineW 3) 4 (fun t => gTruncF d c 3 (jloF - 7 - 4 + 8 * KW * ch + t)) →
      p4 = word (2 ^ fineW 4) 5 (fun t => gTruncF d c 4 (jloF - 7 - 5 + 8 * KW * ch + t)) →
      p5 = word (2 ^ w5) 5 (fun t => gTruncC sp c 5 (jloQ (shOf sp 5) - (sp.st0 >>> shOf sp 5) + 1 - 5 + (sp.st0 >>> shOf sp 5) * KW * ch + t)) →
      p6 = word (2 ^ w6) 6 (fun t => gTruncC sp c 6 (jloQ (shOf sp 6) - (sp.st0 >>> shOf sp 6) + 1 - 6 + (sp.st0 >>> shOf sp 6) * KW * ch + t)) →
      p7 = word (2 ^ w7) 7 (fun t => gTruncC sp c 7 (jloQ (shOf sp 7) - (sp.st0 >>> shOf sp 7) + 1 - 7 + (sp.st0 >>> shOf sp 7) * KW * ch + t)) →
      checkClassStreamFine d cm (kcs.drop ch) ((kcs.map (mkChunkPrep sp logDs)).drop ch) cur rem scLP scLN scHP scHN p2 p3 p4 p5 p6 p7
        ((f2.getD c emptyLevelSum).chunks.drop ch)
        ((f3.getD c emptyLevelSum).chunks.drop ch)
        ((f4.getD c emptyLevelSum).chunks.drop ch)
        ((l5.getD c emptyLevelSum).chunks.drop ch)
        ((l6.getD c emptyLevelSum).chunks.drop ch)
        ((l7.getD c emptyLevelSum).chunks.drop ch) = true →
      (∀ r, KW * ch ≤ r → r < nKnotsOf sp.st0 →
        (xOf (r + 1) : ℝ) / (sp.phi : ℝ) - 4 * √(xOf r : ℝ) ≤ psiMod (xOf r) sp.q (elemIdx sp c)) ∧
      (∀ r, KW * ch ≤ r → 1 ≤ r → r < nKnotsOf sp.st0 →
        psiMod (xOf r) sp.q (elemIdx sp c) ≤ (xOf (r - 1) : ℝ) / (sp.phi : ℝ) + 4 * √(xOf (r - 1) : ℝ)) := by
    intro remCh; induction remCh with
    | zero =>
      intro ch _ _ _ _ _ _ _ _ _ _ _ _ _ hsum _ _ _ _ _ _ _ _ _ _ _
      have hge : nKnotsOf sp.st0 ≤ KW * ch := by
        rw [show ch = nChunkW sp.st0 by omega]
        unfold nChunkW nKnotsOf jhi0Const jlo0Const KW
        rcases hst0 with h | h | h | h | h | h <;> rw [h] <;> decide
      exact ⟨fun r hr1 hr2 => by omega, fun r hr1 _ hr2 => by omega⟩
    | succ remCh ih =>
      intro ch dCur scLP scLN scHP scHN p2 p3 p4 p5 p6 p7 cur rem hsum hjtv hdle hInvL hInvH
        hp2 hp3 hp4 hp5 hp6 hp7 hst_run
      have hch_lt : ch < nChunkW sp.st0 := by omega
      have hkcs_cons : kcs.drop ch = (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩) :: kcs.drop (ch + 1) := by
        rw [List.getD_eq_getElem _ _ (hkcs_len.symm ▸ hch_lt)]
        exact List.drop_eq_getElem_cons (hkcs_len.symm ▸ hch_lt)
      have hdrop_hd : ∀ (xs : List ℕ), xs.length = nChunkW sp.st0 →
          (xs.drop ch).headD 0 = xs.getD ch 0 ∧ (xs.drop ch).tail = xs.drop (ch + 1) := fun xs hxl => by
        rw [List.drop_eq_getElem_cons (hxl.symm ▸ hch_lt), List.getD_eq_getElem _ _ (hxl.symm ▸ hch_lt)]
        exact ⟨rfl, rfl⟩
      set kc := kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩
      have hpreps_cons : (kcs.map (mkChunkPrep sp logDs)).drop ch =
          mkChunkPrep sp logDs kc :: (kcs.map (mkChunkPrep sp logDs)).drop (ch + 1) := by
        rw [← List.map_drop, hkcs_cons, List.map_cons, List.map_drop]
      rw [hkcs_cons, hpreps_cons] at hst_run
      unfold checkClassStreamFine at hst_run
      dsimp only at hst_run
      by_cases hsc_ok : (Nat.ble (scLP + 1) ((1 : ℕ) <<< 94) && Nat.ble (scLN + 1) ((1 : ℕ) <<< 94) &&
          Nat.ble (scHP + 1) ((1 : ℕ) <<< 94) && Nat.ble (scHN + 1) ((1 : ℕ) <<< 94)) = true
      swap
      · rw [Bool.eq_false_iff.mpr hsc_ok] at hst_run; simp at hst_run
      rw [hsc_ok] at hst_run
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst_run
      simp only [Bool.and_eq_true, Nat.one_shiftLeft] at hsc_ok
      have hscLP_lt : scLP < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.1.1.1
      have hscLN_lt : scLN < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.1.1.2
      have hscHP_lt : scHP < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.1.2
      have hscHN_lt : scHN < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.2
      have hstepF : ∀ (k pkPrev : ℕ) (ls : LevelSum),
          2 ≤ k → k ≤ 4 →
          ls.chunks.length = nChunkW sp.st0 →
          ls.chunks.getD ch 0 = word (2 ^ fineW k) (8 * KW) (fun t => gTruncF d c k (jloF - 7 + 8 * KW * ch + t)) →
          pkPrev = word (2 ^ fineW k) (k + 1) (fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t)) →
          (∀ i, gTruncF d c k i < 2 ^ fineW k) →
          let lm := mkLevelMasks 8 (k + 1) 0 (fineW k)
          let rawU := (ls.chunks.drop ch).headD 0
          let sd := stepDelta lm pkPrev rawU
          let aU := fun t => gTruncF d c k (jloF - 7 + 8 * KW * ch + t)
          let aL := fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t)
          sd.2.2 = word (2 ^ fineW k) (k + 1) (fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * (ch + 1) + t)) ∧
          sd.1.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range 8, aU (8 * u + v)) ∧
          sd.1.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range 8, (7 - v) * aU (8 * u + v)) ∧
          sd.2.1.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range 8, aL (8 * u + v)) ∧
          sd.2.1.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range 8, (7 - v) * aL (8 * u + v)) ∧
          (∀ u < KW, (∑ v ∈ range 8, aU (8 * u + v)) < 8 * 2 ^ 20) ∧
          (∀ u < KW, (∑ v ∈ range 8, (7 - v) * aU (8 * u + v)) < 28 * 2 ^ 20) ∧
          (∀ u < KW, (∑ v ∈ range 8, aL (8 * u + v)) < 8 * 2 ^ 20) ∧
          (∀ u < KW, (∑ v ∈ range 8, (7 - v) * aL (8 * u + v)) < 28 * 2 ^ 20) := by
        intro k pkPrev ls hk2 hk4 hcl hcg hpk hgbd
        have hw1 : 16 ≤ fineW k := by unfold fineW; split_ifs <;> decide
        have hw2 : fineW k ≤ 20 := by unfold fineW; split_ifs <;> decide
        have hhd := (hdrop_hd ls.chunks hcl).1
        have hsd_eq := stepDelta_eq (st0 := 8) (k := k + 1) (sh := 0) (w := fineW k) (by omega) (by omega) hw1 hw2
          (Or.inr (Or.inr (Or.inr rfl)))
          (fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t))
          (fun t => gTruncF d c k (jloF - 7 + 8 * KW * ch + t))
          (fun t _ => hgbd _) (fun t _ => hgbd _)
        simp only [show (8 : ℕ) >>> 0 = 8 by decide] at hsd_eq
        dsimp only
        rw [hhd, hcg, hpk, hsd_eq]
        dsimp only
        have hd := delayChunk_spec (st0 := 8) (k := k + 1) (sh := 0) (w := fineW k) (by unfold KW; omega)
          (fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t))
          (fun t => gTruncF d c k (jloF - 7 + 8 * KW * ch + t))
          (fun t _ => hgbd _) (fun t _ => hgbd _)
        simp only [show (8 : ℕ) >>> 0 = 8 by decide] at hd
        have h16F : 16 ≤ jloF := by dsimp [jloF]; unfold jlo0Const; interval_cases d <;> decide
        have hdl_eq : (delayChunk (mkLevelMasks 8 (k + 1) 0 (fineW k))
            (word (2 ^ fineW k) (k + 1) fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t))
            (word (2 ^ fineW k) (8 * KW) fun t => gTruncF d c k (jloF - 7 + 8 * KW * ch + t))).1 =
            word (2 ^ fineW k) (8 * KW) (fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t)) := by
          rw [hd.1]; exact word_congr fun t _ => by split_ifs with ht; rfl; exact congrArg (gTruncF d c k) (by omega)
        have hfu := foldDelta_spec (st0 := 8) (k := k + 1) (sh := 0) hw1 hw2 (Or.inr (Or.inr (Or.inr rfl)))
          (fun t => gTruncF d c k (jloF - 7 + 8 * KW * ch + t)) (fun t _ => hgbd _)
        have hfl := foldDelta_spec (st0 := 8) (k := k + 1) (sh := 0) hw1 hw2 (Or.inr (Or.inr (Or.inr rfl)))
          (fun t => gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + t)) (fun t _ => hgbd _)
        rw [hdl_eq]
        have h2w : 2 ^ fineW k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw2
        refine ⟨?_, hfu.1, hfu.2.1, hfl.1, hfl.2.1,
          fun u hu => (hfu.2.2.1 u hu).trans_le (Nat.mul_le_mul_left 8 h2w),
          fun u hu => (hfu.2.2.2 u hu).trans_le (Nat.mul_le_mul_left 28 h2w),
          fun u hu => (hfl.2.2.1 u hu).trans_le (Nat.mul_le_mul_left 8 h2w),
          fun u hu => (hfl.2.2.2 u hu).trans_le (Nat.mul_le_mul_left 28 h2w)⟩
        rw [hd.2]; exact word_congr fun t _ => congrArg (gTruncF d c k) (by
          have hmul : 8 * KW * (ch + 1) = 8 * KW * ch + 8 * KW := by ring
          unfold KW at *; omega)
      have hstepC : ∀ (k w pkPrev : ℕ) (ls : LevelSum),
          5 ≤ k → k ≤ 7 → 16 ≤ w → w ≤ 20 →
          ls.chunks.length = nChunkW sp.st0 →
          ls.chunks.getD ch 0 = word (2 ^ w) ((sp.st0 >>> shOf sp k) * KW)
            (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t)) →
          pkPrev = word (2 ^ w) k
            (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t)) →
          (∀ i, gTruncC sp c k i < 2 ^ w) →
          let lm := mkLevelMasks sp.st0 k (shOf sp k) w
          let st := sp.st0 >>> shOf sp k
          let rawU := (ls.chunks.drop ch).headD 0
          let sd := stepDelta lm pkPrev rawU
          let aU := fun t => gTruncC sp c k (jloQ (shOf sp k) - st + 1 + st * KW * ch + t)
          let aL := fun t => gTruncC sp c k (jloQ (shOf sp k) - st + 1 - k + st * KW * ch + t)
          sd.2.2 = word (2 ^ w) k (fun t => gTruncC sp c k (jloQ (shOf sp k) - st + 1 - k + st * KW * (ch + 1) + t)) ∧
          sd.1.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, aU (st * u + v)) ∧
          sd.1.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * aU (st * u + v)) ∧
          sd.2.1.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, aL (st * u + v)) ∧
          sd.2.1.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) ∧
          (∀ u < KW, (∑ v ∈ range st, aU (st * u + v)) < 8 * 2 ^ 20) ∧
          (∀ u < KW, (∑ v ∈ range st, (st - 1 - v) * aU (st * u + v)) < 28 * 2 ^ 20) ∧
          (∀ u < KW, (∑ v ∈ range st, aL (st * u + v)) < 8 * 2 ^ 20) ∧
          (∀ u < KW, (∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) < 28 * 2 ^ 20) := by
        intro k w pkPrev ls hk5 hk7 hw1 hw2 hcl hcg hpk hgbd
        have hv := hst_vals k hk5 hk7
        have hhd := (hdrop_hd ls.chunks hcl).1
        dsimp only
        rw [hhd, hcg, hpk, stepDelta_eq (by omega) hk7 hw1 hw2 hv.1 _ _ (fun t _ => hgbd _) (fun t _ => hgbd _)]
        dsimp only
        have hd := delayChunk_spec (st0 := sp.st0) (k := k) (sh := shOf sp k) (w := w) hv.2.2.2
          (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t))
          (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t))
          (fun t _ => hgbd _) (fun t _ => hgbd _)
        have hst8 := hst_le8 k hk5 hk7; have h16 := hv.2.2.1
        have hdl_eq : (delayChunk (mkLevelMasks sp.st0 k (shOf sp k) w)
            (word (2 ^ w) k fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t))
            (word (2 ^ w) ((sp.st0 >>> shOf sp k) * KW) fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t))).1 =
            word (2 ^ w) ((sp.st0 >>> shOf sp k) * KW)
              (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t)) := by
          rw [hd.1]; exact word_congr fun t _ => by split_ifs with ht; rfl; exact congrArg (gTruncC sp c k) (by omega)
        have hfu := foldDelta_spec (st0 := sp.st0) (k := k) (sh := shOf sp k) hw1 hw2 hv.1
          (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t)) (fun t _ => hgbd _)
        have hfl := foldDelta_spec (st0 := sp.st0) (k := k) (sh := shOf sp k) hw1 hw2 hv.1
          (fun t => gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t)) (fun t _ => hgbd _)
        rw [hdl_eq]
        have h2w : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw2
        refine ⟨?_, hfu.1, hfu.2.1, hfl.1, hfl.2.1,
          fun u hu => (hfu.2.2.1 u hu).trans_le (Nat.mul_le_mul hst8 h2w),
          fun u hu => (hfu.2.2.2 u hu).trans_le (Nat.mul_le_mul_left 28 h2w),
          fun u hu => (hfl.2.2.1 u hu).trans_le (Nat.mul_le_mul hst8 h2w),
          fun u hu => (hfl.2.2.2 u hu).trans_le (Nat.mul_le_mul_left 28 h2w)⟩
        rw [hd.2]; exact word_congr fun t _ => congrArg (gTruncC sp c k) (by
          have hmul : (sp.st0 >>> shOf sp k) * KW * (ch + 1) = (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * KW := by ring
          have hkl := hv.2.2.2; omega)
      have hs2 := hstepF 2 p2 (f2.getD c emptyLevelSum) (by decide) (by decide) h2.2.2.2.2.2.1 (h2.2.2.2.2.2.2.1 ch hch_lt) hp2 h2.2.2.2.2.2.2.2
      have hs3 := hstepF 3 p3 (f3.getD c emptyLevelSum) (by decide) (by decide) h3.2.2.2.2.2.1 (h3.2.2.2.2.2.2.1 ch hch_lt) hp3 h3.2.2.2.2.2.2.2
      have hs4 := hstepF 4 p4 (f4.getD c emptyLevelSum) (by decide) (by decide) h4.2.2.2.2.2.1 (h4.2.2.2.2.2.2.1 ch hch_lt) hp4 h4.2.2.2.2.2.2.2
      have hs5 := hstepC 5 w5 p5 (l5.getD c emptyLevelSum) (by decide) (by decide) hw_bd.1 hw_bd.2.1 h5.2.2.2.2.2.1 (h5.2.2.2.2.2.2.1 ch hch_lt) hp5 h5.2.2.2.2.2.2.2
      have hs6 := hstepC 6 w6 p6 (l6.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.1 hw_bd.2.2.2.1 h6.2.2.2.2.2.1 (h6.2.2.2.2.2.2.1 ch hch_lt) hp6 h6.2.2.2.2.2.2.2
      have hs7 := hstepC 7 w7 p7 (l7.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.2.2.1 hw_bd.2.2.2.2.2 h7.2.2.2.2.2.1 (h7.2.2.2.2.2.2.1 ch hch_lt) hp7 h7.2.2.2.2.2.2.2
      let dCUF := fun k u => ∑ v ∈ range 8, gTruncF d c k (jloF - 7 + 8 * KW * ch + (8 * u + v))
      let dWUF := fun k u => ∑ v ∈ range 8, (7 - v) * gTruncF d c k (jloF - 7 + 8 * KW * ch + (8 * u + v))
      let dCLF := fun k u => ∑ v ∈ range 8, gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + (8 * u + v))
      let dWLF := fun k u => ∑ v ∈ range 8, (7 - v) * gTruncF d c k (jloF - 7 - (k + 1) + 8 * KW * ch + (8 * u + v))
      let dCUC := fun k u => ∑ v ∈ range (sp.st0 >>> shOf sp k),
        gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))
      let dWUC := fun k u => ∑ v ∈ range (sp.st0 >>> shOf sp k),
        ((sp.st0 >>> shOf sp k) - 1 - v) * gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))
      let dCLC := fun k u => ∑ v ∈ range (sp.st0 >>> shOf sp k),
        gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))
      let dWLC := fun k u => ∑ v ∈ range (sp.st0 >>> shOf sp k),
        ((sp.st0 >>> shOf sp k) - 1 - v) * gTruncC sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))
      let pk := fun k => (1 : ℕ) <<< shOf sp k
      let ck := fun k => (1260 / k) * 4096
      let gOL := fun u => ck 3 * dCLF 3 u + ck 5 * dCLC 5 u + ck 7 * dCLC 7 u
      let gEU := fun u => ck 2 * dCUF 2 u + ck 4 * dCUF 4 u + ck 6 * dCUC 6 u
      let gOU := fun u => ck 3 * dCUF 3 u + ck 5 * dCUC 5 u + ck 7 * dCUC 7 u
      let gEL := fun u => ck 2 * dCLF 2 u + ck 4 * dCLF 4 u + ck 6 * dCLC 6 u
      let gqLP := fun u => ckF d 2 * dWUF 2 u + ckF d 4 * dWUF 4 u + pk 6 * ck 6 * dWUC 6 u
      let gqLN := fun u => (cL_sub d 3 * dCLF 3 u + ckF d 3 * dWLF 3 u) +
        pk 5 * (1260 * 4097 * dCLC 5 u + ck 5 * dWLC 5 u) +
        pk 7 * (1260 * 4097 * dCLC 7 u + ck 7 * dWLC 7 u) +
        cU_add d 2 * dCUF 2 u + cU_add d 4 * dCUF 4 u + pk 6 * (1260 * 4096) * dCUC 6 u
      let gqHP := fun u => cU_add d 3 * dCUF 3 u + pk 5 * (1260 * 4096) * dCUC 5 u + pk 7 * (1260 * 4096) * dCUC 7 u +
        (cL_sub d 2 * dCLF 2 u + ckF d 2 * dWLF 2 u) +
        (cL_sub d 4 * dCLF 4 u + ckF d 4 * dWLF 4 u) +
        pk 6 * (1260 * 4097 * dCLC 6 u + ck 6 * dWLC 6 u)
      let gqHN := fun u => ckF d 3 * dWUF 3 u + pk 5 * ck 5 * dWUC 5 u + pk 7 * ck 7 * dWUC 7 u
      dsimp only [cm, mkFineMasks] at hst_run
      rw [hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2.1,
          hs3.2.1, hs3.2.2.1, hs3.2.2.2.1, hs3.2.2.2.2.1,
          hs4.2.1, hs4.2.2.1, hs4.2.2.2.1, hs4.2.2.2.2.1,
          hs5.2.1, hs5.2.2.1, hs5.2.2.2.1, hs5.2.2.2.2.1,
          hs6.2.1, hs6.2.2.1, hs6.2.2.2.1, hs6.2.2.2.2.1,
          hs7.2.1, hs7.2.2.1, hs7.2.2.2.1, hs7.2.2.2.2.1] at hst_run
      simp only [mkLevelMasks, word_mul_left, word_add] at hst_run
      have htot_bd : ∀ (g : ℕ → ℕ) (B : ℕ), (∀ u < KW, g u < B) → total g KW < KW * B := fun g B hB => by
        have hle : total g KW ≤ ∑ _u ∈ range KW, (B - 1) :=
          Finset.sum_le_sum fun u hu => Nat.le_pred_of_lt (hB u (mem_range.mp hu))
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
        have hBp : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hB 0 (by decide))
        rw [Nat.mul_sub_left_distrib, mul_one] at hle; unfold KW at *; omega
      have hp58 := hpk_le8 5 (by decide) (by decide); have hp68 := hpk_le8 6 (by decide) (by decide); have hp78 := hpk_le8 7 (by decide) (by decide)
      have hckF_le : ∀ k, 2 ≤ k → k ≤ 4 → ckF d k ≤ 2 ^ 21 ∧ cL_sub d k ≤ 2 ^ 22 ∧ cU_add d k ≤ 2 ^ 22 := fun k hk2 hk4 => by
        unfold ckF cL_sub cU_add uKF; interval_cases d <;> interval_cases k <;> decide
      have hOL_lt : total gOL KW < 2 ^ 60 := (htot_bd gOL (2 ^ 50) fun u hu => by
        have c3 := hs3.2.2.2.2.2.2.2.1 u hu; have c5 := hs5.2.2.2.2.2.2.2.1 u hu; have c7 := hs7.2.2.2.2.2.2.2.1 u hu
        dsimp only [gOL, ck, dCLF, dCLC] at *; omega).trans_le (by decide)
      have hEU_lt : total gEU KW < 2 ^ 60 := (htot_bd gEU (2 ^ 50) fun u hu => by
        have u2 := hs2.2.2.2.2.2.1 u hu; have u4 := hs4.2.2.2.2.2.1 u hu; have u6 := hs6.2.2.2.2.2.1 u hu
        dsimp only [gEU, ck, dCUF, dCUC] at *; omega).trans_le (by decide)
      have hOU_lt : total gOU KW < 2 ^ 60 := (htot_bd gOU (2 ^ 50) fun u hu => by
        have u3 := hs3.2.2.2.2.2.1 u hu; have u5 := hs5.2.2.2.2.2.1 u hu; have u7 := hs7.2.2.2.2.2.1 u hu
        dsimp only [gOU, ck, dCUF, dCUC] at *; omega).trans_le (by decide)
      have hEL_lt : total gEL KW < 2 ^ 60 := (htot_bd gEL (2 ^ 50) fun u hu => by
        have c2 := hs2.2.2.2.2.2.2.2.1 u hu; have c4 := hs4.2.2.2.2.2.2.2.1 u hu; have c6 := hs6.2.2.2.2.2.2.2.1 u hu
        dsimp only [gEL, ck, dCLF, dCLC] at *; omega).trans_le (by decide)
      have hqLP_lt : total gqLP KW < 2 ^ 68 := (htot_bd gqLP (2 ^ 58) fun u hu => by
        have b2 := (hckF_le 2 (by decide) (by decide)).1; have b4 := (hckF_le 4 (by decide) (by decide)).1
        have w2 := Nat.mul_le_mul b2 (hs2.2.2.2.2.2.2.1 u hu).le
        have w4 := Nat.mul_le_mul b4 (hs4.2.2.2.2.2.2.1 u hu).le
        have w6 := Nat.mul_le_mul (Nat.mul_le_mul_right (ck 6) hp68) (hs6.2.2.2.2.2.2.1 u hu).le
        exact (Nat.add_le_add (Nat.add_le_add w2 w4) w6).trans_lt (by decide)).trans_le (by decide)
      have hqHN_lt : total gqHN KW < 2 ^ 68 := (htot_bd gqHN (2 ^ 58) fun u hu => by
        have b3 := (hckF_le 3 (by decide) (by decide)).1
        have w3 := Nat.mul_le_mul b3 (hs3.2.2.2.2.2.2.1 u hu).le
        have w5 := Nat.mul_le_mul (Nat.mul_le_mul_right (ck 5) hp58) (hs5.2.2.2.2.2.2.1 u hu).le
        have w7 := Nat.mul_le_mul (Nat.mul_le_mul_right (ck 7) hp78) (hs7.2.2.2.2.2.2.1 u hu).le
        exact (Nat.add_le_add (Nat.add_le_add w3 w5) w7).trans_lt (by decide)).trans_le (by decide)
      have hqLN_lt : total gqLN KW < 2 ^ 68 := (htot_bd gqLN (2 ^ 58) fun u hu => by
        have b2 := hckF_le 2 (by decide) (by decide); have b3 := hckF_le 3 (by decide) (by decide); have b4 := hckF_le 4 (by decide) (by decide)
        have t3 := Nat.add_le_add (Nat.mul_le_mul b3.2.1 (hs3.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul b3.1 (hs3.2.2.2.2.2.2.2.2 u hu).le)
        have t5 := Nat.mul_le_mul hp58 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs5.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 5) (hs5.2.2.2.2.2.2.2.2 u hu).le))
        have t7 := Nat.mul_le_mul hp78 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs7.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 7) (hs7.2.2.2.2.2.2.2.2 u hu).le))
        have t2 := Nat.mul_le_mul b2.2.2 (hs2.2.2.2.2.2.1 u hu).le
        have t4 := Nat.mul_le_mul b4.2.2 (hs4.2.2.2.2.2.1 u hu).le
        have t6 := Nat.mul_le_mul (Nat.mul_le_mul_right (1260 * 4096) hp68) (hs6.2.2.2.2.2.1 u hu).le
        exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t3 t5) t7) t2) t4) t6).trans_lt (by decide)).trans_le (by decide)
      have hqHP_lt : total gqHP KW < 2 ^ 68 := (htot_bd gqHP (2 ^ 58) fun u hu => by
        have b2 := hckF_le 2 (by decide) (by decide); have b3 := hckF_le 3 (by decide) (by decide); have b4 := hckF_le 4 (by decide) (by decide)
        have t3 := Nat.mul_le_mul b3.2.2 (hs3.2.2.2.2.2.1 u hu).le
        have t5 := Nat.mul_le_mul (Nat.mul_le_mul_right (1260 * 4096) hp58) (hs5.2.2.2.2.2.1 u hu).le
        have t7 := Nat.mul_le_mul (Nat.mul_le_mul_right (1260 * 4096) hp78) (hs7.2.2.2.2.2.1 u hu).le
        have t2 := Nat.add_le_add (Nat.mul_le_mul b2.2.1 (hs2.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul b2.1 (hs2.2.2.2.2.2.2.2.2 u hu).le)
        have t4 := Nat.add_le_add (Nat.mul_le_mul b4.2.1 (hs4.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul b4.1 (hs4.2.2.2.2.2.2.2.2 u hu).le)
        have t6 := Nat.mul_le_mul hp68 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs6.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 6) (hs6.2.2.2.2.2.2.2.2 u hu).le))
        exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t3 t5) t7) t2) t4) t6).trans_lt (by decide)).trans_le (by decide)
      have h60_116 : 2 ^ 60 < 2 ^ 116 := by decide
      have h68_128 : 2 ^ 68 < 2 ^ 128 - 1 := by decide
      have hpOL := pfx2W_spec (g := gOL) (hOL_lt.trans h60_116)
      have hpEU := pfx2W_spec (g := gEU) (hEU_lt.trans h60_116)
      have hpOU := pfx2W_spec (g := gOU) (hOU_lt.trans h60_116)
      have hpEL := pfx2W_spec (g := gEL) (hEL_lt.trans h60_116)
      have hqLP := pfx1W_spec (g := gqLP) (hqLP_lt.trans h68_128)
      have hqLN := pfx1W_spec (g := gqLN) (hqLN_lt.trans h68_128)
      have hqHP := pfx1W_spec (g := gqHP) (hqHP_lt.trans h68_128)
      have hqHN := pfx1W_spec (g := gqHN) (hqHN_lt.trans h68_128)
      let fAlP := fun u => total gOL (u + 1)
      let fAlN := fun u => total gEU (u + 1)
      let fAhP := fun u => total gOU (u + 1)
      let fAhN := fun u => total gEL (u + 1)
      let fBlP := fun u => sp.st0 * (∑ v ∈ range u, total gEU (v + 1)) + total gqLP (u + 1)
      let fBlN := fun u => sp.st0 * (∑ v ∈ range u, total gOL (v + 1)) + total gqLN (u + 1)
      let fBhP := fun u => sp.st0 * (∑ v ∈ range u, total gEL (v + 1)) + total gqHP (u + 1)
      let fBhN := fun u => sp.st0 * (∑ v ∈ range u, total gOU (v + 1)) + total gqHN (u + 1)
      have mkP4 : ∀ {x : ℕ × ℕ × ℕ × ℕ} {a b c d : ℕ},
          x.1 = a ∧ x.2.1 = b ∧ x.2.2.1 = c ∧ x.2.2.2 = d → x = (a, b, c, d) := by
        rintro ⟨_, _, _, _⟩ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩; rfl
      have mkP2 : ∀ {x : ℕ × ℕ} {a b : ℕ}, x.1 = a ∧ x.2 = b → x = (a, b) := by
        rintro ⟨_, _⟩ _ _ ⟨rfl, rfl⟩; rfl
      rw [mkP4 hpOL, mkP4 hpEU, mkP4 hpOU, mkP4 hpEL,
          mkP2 hqLP, mkP2 hqLN, mkP2 hqHP, mkP2 hqHN] at hst_run
      dsimp only at hst_run
      simp only [word_mul_left, word_add] at hst_run
      generalize htop : checkTopChunk sp sp.st0 scLP scLN scHP scHN kc (mkChunkPrep sp logDs kc)
          (word (2 ^ 128) KW fAlP) (word (2 ^ 128) KW fAlN)
          (word (2 ^ 128) KW fBlP) (word (2 ^ 128) KW fBlN)
          (word (2 ^ 128) KW fAhP) (word (2 ^ 128) KW fAhN)
          (word (2 ^ 128) KW fBhP) (word (2 ^ 128) KW fBhN) cur rem = topOpt at hst_run
      rcases topOpt with _ | ⟨cur', rem'⟩
      · simp at hst_run
      · dsimp only at hst_run
        have hstep_alg : ∀ u, u < KW →
            let j0u := jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u
            let mUF := jloF + 8 * KW * ch
            let mLF := fun k => mUF - (k + 1)
            let loF := fun k => (ckF d k : ℝ) * ((∑ i ∈ range (mLF k + 8 * u + 1), i * gTruncF d c k i : ℕ) : ℝ) -
              1260 * ((∑ i ∈ range (mLF k + 8 * u + 1), gTruncF d c k i : ℕ) : ℝ)
            let hiF := fun k => (ckF d k : ℝ) * ((∑ i ∈ range (mUF + 8 * u + 1), i * gTruncF d c k i : ℕ) : ℝ) +
              (uKF d : ℝ) * ((∑ i ∈ range (mUF + 8 * u + 1), gTruncF d c k i : ℕ) : ℝ)
            let mUC := fun k => jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch
            let mLC := fun k => mUC k - k
            let loC := fun k => (pk k : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range (mLC k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncC sp c k i : ℕ) : ℝ) -
              1260 * ((∑ i ∈ range (mLC k + (sp.st0 >>> shOf sp k) * u + 1), gTruncC sp c k i : ℕ) : ℝ))
            let hiC := fun k => (pk k : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range (mUC k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncC sp c k i : ℕ) : ℝ) +
              (1260 * 4096 : ℝ) * ((∑ i ∈ range (mUC k + (sp.st0 >>> shOf sp k) * u + 1), gTruncC sp c k i : ℕ) : ℝ))
            ((scLP + j0u * fAlP u + fBlP u : ℕ) : ℝ) - ((scLN + j0u * fAlN u + fBlN u : ℕ) : ℝ) =
              b1Lo - hiF 2 + loF 3 - hiF 4 + loC 5 - hiC 6 + loC 7 ∧
            ((scHP + j0u * fAhP u + fBhP u : ℕ) : ℝ) - ((scHN + j0u * fAhN u + fBhN u : ℕ) : ℝ) =
              b1Hi - loF 2 + hiF 3 - loF 4 + hiC 5 - loC 6 + hiC 7 := by
          intro u _ j0u mUF mLF loF hiF mUC mLC loC hiC
          have h2d_st0 : 2 ^ d * sp.st0 = 8 := by dsimp [sp]; unfold fineSpec spec5F spec3F; interval_cases d <;> decide
          have hmUF_eq : mUF = 2 ^ d * (jlo0Const + sp.st0 * (KW * ch)) + 2 ^ (d - 1) := by
            dsimp [mUF, jloF]; rw [mul_add, ← mul_assoc, h2d_st0]; ring
          have h16F : 16 ≤ jloF := by dsimp [jloF]; unfold jlo0Const; interval_cases d <;> decide
          have hLF : ∀ k, 2 ≤ k → k ≤ 4 →
              loF k = baseLoF d c k ch +
                (j0u : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range (u + 1), dCLF k i : ℕ) : ℝ)) -
                (sp.st0 : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range u, ∑ r ∈ range (i + 1), dCLF k r : ℕ) : ℝ)) -
                ((cL_sub d k : ℝ) * ((∑ i ∈ range (u + 1), dCLF k i : ℕ) : ℝ) +
                  (ckF d k : ℝ) * ((∑ i ∈ range (u + 1), dWLF k i : ℕ) : ℝ)) := fun k hk2 hk4 => by
            have hcut : mLF k - 7 = jloF - 7 - (k + 1) + 8 * KW * ch := by dsimp only [mLF, mUF]; clear * - h16F hk4; omega
            have h := level_L_step_real_fine hd1 hd2 hk2 hk4 (m0 := mLF k) (j0Base := jlo0Const + sp.st0 * (KW * ch))
              (by dsimp only [mLF, mUF]; clear * - h16F hk4; omega) (by dsimp only [mLF]; clear * - h16F hk4 hmUF_eq; omega) (gTruncF d c k) u
            dsimp only at h; rw [hcut] at h; exact h
          have hUF : ∀ k, 2 ≤ k → k ≤ 4 →
              hiF k = baseHiF d c k ch +
                (j0u : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range (u + 1), dCUF k i : ℕ) : ℝ)) -
                (sp.st0 : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range u, ∑ r ∈ range (i + 1), dCUF k r : ℕ) : ℝ)) +
                (cU_add d k : ℝ) * ((∑ i ∈ range (u + 1), dCUF k i : ℕ) : ℝ) -
                (ckF d k : ℝ) * ((∑ i ∈ range (u + 1), dWUF k i : ℕ) : ℝ) := fun k hk2 hk4 => by
            have hcut : mUF - 7 = jloF - 7 + 8 * KW * ch := by dsimp only [mUF]; clear * - h16F; omega
            have h := level_U_step_real_fine hd1 hd2 hk2 hk4 (m0 := mUF) (j0Base := jlo0Const + sp.st0 * (KW * ch))
              (by dsimp only [mUF]; clear * - h16F; omega) hmUF_eq (gTruncF d c k) u
            dsimp only at h; rw [hcut] at h; exact h
          have hLC : ∀ k, 5 ≤ k → k ≤ 7 →
              loC k = baseLoC sp c k ch +
                (j0u : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range (u + 1), dCLC k i : ℕ) : ℝ)) -
                (sp.st0 : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range u, ∑ r ∈ range (i + 1), dCLC k r : ℕ) : ℝ)) -
                (pk k : ℝ) * ((1260 * 4097 : ℝ) * ((∑ i ∈ range (u + 1), dCLC k i : ℕ) : ℝ) +
                  (ck k : ℝ) * ((∑ i ∈ range (u + 1), dWLC k i : ℕ) : ℝ)) := fun k hk5 hk7 => by
            have hv := hst_vals k hk5 hk7; have hst8 := hst_le8 k hk5 hk7
            have hck_k : ck k * k = 1260 * 4096 := by dsimp [ck]; interval_cases k <;> decide
            have hm_ge : sp.st0 >>> shOf sp k - 1 ≤ mLC k := by have h16 := hv.2.2.1; dsimp only [mLC, mUC]; clear * - hst8 h16 hk7; omega
            have hcut : mLC k - (sp.st0 >>> shOf sp k - 1) =
                jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch := by
              have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by rcases hv.1 with h | h | h | h <;> omega
              have h16 := hv.2.2.1; dsimp only [mLC, mUC]; clear * - hst1 hst8 h16 hk7; omega
            have hj0_k : pk k * (mLC k + k) + sp.st0 * u = j0u := by
              have hmk : mLC k + k = mUC k := by have h16 := hv.2.2.1; dsimp only [mLC, mUC]; clear * - h16 hk7; omega
              rw [hmk]; dsimp [mUC, j0u, pk]; rw [mul_add, hjlo_mul k hk5 hk7]
              have : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * KW * ch) = sp.st0 * (KW * ch) := by
                calc _ = ((1 <<< shOf sp k) * (sp.st0 >>> shOf sp k)) * (KW * ch) := by ring
                  _ = sp.st0 * (KW * ch) := by rw [hv.2.1]
              omega
            have h := level_L_step_real (pk := pk k) (ck := ck k) (st0 := sp.st0) (st := sp.st0 >>> shOf sp k)
              (m0 := mLC k) (by rcases hv.1 with h | h | h | h <;> omega) hm_ge hv.2.1 k hck_k (gTruncC sp c k) u
            dsimp only at h; rw [hcut, hj0_k] at h; exact h
          have hUC : ∀ k, 5 ≤ k → k ≤ 7 →
              hiC k = baseHiC sp c k ch +
                (j0u : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range (u + 1), dCUC k i : ℕ) : ℝ)) -
                (sp.st0 : ℝ) * ((ck k : ℝ) * ((∑ i ∈ range u, ∑ r ∈ range (i + 1), dCUC k r : ℕ) : ℝ)) +
                (pk k : ℝ) * (1260 * 4096 : ℝ) * ((∑ i ∈ range (u + 1), dCUC k i : ℕ) : ℝ) -
                (pk k : ℝ) * (ck k : ℝ) * ((∑ i ∈ range (u + 1), dWUC k i : ℕ) : ℝ) := fun k hk5 hk7 => by
            have hv := hst_vals k hk5 hk7; have hst8 := hst_le8 k hk5 hk7
            have hm_ge : sp.st0 >>> shOf sp k - 1 ≤ mUC k := by have h16 := hv.2.2.1; dsimp only [mUC]; clear * - hst8 h16; omega
            have hcut : mUC k - (sp.st0 >>> shOf sp k - 1) =
                jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch := by
              have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by rcases hv.1 with h | h | h | h <;> omega
              have h16 := hv.2.2.1; dsimp only [mUC]; clear * - hst1 hst8 h16; omega
            have hj0_k : pk k * mUC k + sp.st0 * u = j0u := by
              dsimp [mUC, j0u, pk]; rw [mul_add, hjlo_mul k hk5 hk7]
              have : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * KW * ch) = sp.st0 * (KW * ch) := by
                calc _ = ((1 <<< shOf sp k) * (sp.st0 >>> shOf sp k)) * (KW * ch) := by ring
                  _ = sp.st0 * (KW * ch) := by rw [hv.2.1]
              omega
            have h := level_U_step_real (pk := pk k) (ck := ck k) (st0 := sp.st0) (st := sp.st0 >>> shOf sp k)
              (m0 := mUC k) (by rcases hv.1 with h | h | h | h <;> omega) hm_ge hv.2.1 (gTruncC sp c k) u
            dsimp only at h; rw [hcut, hj0_k] at h; exact h
          have hP1_lin : ∀ (a b c_ : ℕ → ℕ) (ca cb cc n : ℕ),
              total (fun i => ca * a i + cb * b i + cc * c_ i) n =
                ca * total a n + cb * total b n + cc * total c_ n := fun a b c_ ca cb cc n => by
            unfold total; simp only [Finset.sum_add_distrib, Finset.mul_sum]
          have hP2_lin : ∀ (a b c_ : ℕ → ℕ) (ca cb cc n : ℕ),
              (∑ v ∈ range n, total (fun i => ca * a i + cb * b i + cc * c_ i) (v + 1)) =
                ca * (∑ v ∈ range n, total a (v + 1)) + cb * (∑ v ∈ range n, total b (v + 1)) +
                cc * (∑ v ∈ range n, total c_ (v + 1)) := fun a b c_ ca cb cc n => by
            simp only [hP1_lin, Finset.sum_add_distrib, Finset.mul_sum]
          have eOL1 := hP1_lin (dCLF 3) (dCLC 5) (dCLC 7) (ck 3) (ck 5) (ck 7) (u + 1)
          have eEU1 := hP1_lin (dCUF 2) (dCUF 4) (dCUC 6) (ck 2) (ck 4) (ck 6) (u + 1)
          have eOU1 := hP1_lin (dCUF 3) (dCUC 5) (dCUC 7) (ck 3) (ck 5) (ck 7) (u + 1)
          have eEL1 := hP1_lin (dCLF 2) (dCLF 4) (dCLC 6) (ck 2) (ck 4) (ck 6) (u + 1)
          have eOL2 := hP2_lin (dCLF 3) (dCLC 5) (dCLC 7) (ck 3) (ck 5) (ck 7) u
          have eEU2 := hP2_lin (dCUF 2) (dCUF 4) (dCUC 6) (ck 2) (ck 4) (ck 6) u
          have eOU2 := hP2_lin (dCUF 3) (dCUC 5) (dCUC 7) (ck 3) (ck 5) (ck 7) u
          have eEL2 := hP2_lin (dCLF 2) (dCLF 4) (dCLC 6) (ck 2) (ck 4) (ck 6) u
          have eqLP : total gqLP (u + 1) = ckF d 2 * total (dWUF 2) (u + 1) +
              ckF d 4 * total (dWUF 4) (u + 1) + pk 6 * ck 6 * total (dWUC 6) (u + 1) := by
            unfold total gqLP; simp only [Finset.sum_add_distrib, Finset.mul_sum]
          have eqHN : total gqHN (u + 1) = ckF d 3 * total (dWUF 3) (u + 1) +
              pk 5 * ck 5 * total (dWUC 5) (u + 1) + pk 7 * ck 7 * total (dWUC 7) (u + 1) := by
            unfold total gqHN; simp only [Finset.sum_add_distrib, Finset.mul_sum]
          have eqLN : total gqLN (u + 1) =
              (cL_sub d 3 * total (dCLF 3) (u + 1) + ckF d 3 * total (dWLF 3) (u + 1)) +
              pk 5 * (1260 * 4097 * total (dCLC 5) (u + 1) + ck 5 * total (dWLC 5) (u + 1)) +
              pk 7 * (1260 * 4097 * total (dCLC 7) (u + 1) + ck 7 * total (dWLC 7) (u + 1)) +
              cU_add d 2 * total (dCUF 2) (u + 1) + cU_add d 4 * total (dCUF 4) (u + 1) +
              pk 6 * (1260 * 4096) * total (dCUC 6) (u + 1) := by
            unfold total gqLN; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          have eqHP : total gqHP (u + 1) =
              cU_add d 3 * total (dCUF 3) (u + 1) +
              pk 5 * (1260 * 4096) * total (dCUC 5) (u + 1) +
              pk 7 * (1260 * 4096) * total (dCUC 7) (u + 1) +
              (cL_sub d 2 * total (dCLF 2) (u + 1) + ckF d 2 * total (dWLF 2) (u + 1)) +
              (cL_sub d 4 * total (dCLF 4) (u + 1) + ckF d 4 * total (dWLF 4) (u + 1)) +
              pk 6 * (1260 * 4097 * total (dCLC 6) (u + 1) + ck 6 * total (dWLC 6) (u + 1)) := by
            unfold total gqHP; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          constructor
          · rw [hUF 2 (by decide) (by decide), hLF 3 (by decide) (by decide),
                hUF 4 (by decide) (by decide), hLC 5 (by decide) (by decide),
                hUC 6 (by decide) (by decide), hLC 7 (by decide) (by decide)]
            dsimp only [fAlP, fAlN, fBlP, fBlN]
            rw [eOL1, eEU1, eOL2, eEU2, eqLP, eqLN]; unfold total
            push_cast; linarith only [hInvL]
          · rw [hLF 2 (by decide) (by decide), hUF 3 (by decide) (by decide),
                hLF 4 (by decide) (by decide), hUC 5 (by decide) (by decide),
                hLC 6 (by decide) (by decide), hUC 7 (by decide) (by decide)]
            dsimp only [fAhP, fAhN, fBhP, fBhN]
            rw [eOU1, eEL1, eOU2, eEL2, eqHP, eqHN]; unfold total
            push_cast; linarith only [hInvH]
        have hfb_le : ∀ (g : ℕ → ℕ) (B : ℕ) (u : ℕ), u < KW → total g KW < B →
            total g (u + 1) < B ∧ (∑ v ∈ range u, total g (v + 1)) < KW * B := fun g B u hu hB => by
          have h1 : total g (u + 1) ≤ total g KW := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          have h2 : ∑ v ∈ range u, total g (v + 1) ≤ ∑ _v ∈ range u, total g KW :=
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum_of_subset (Finset.range_mono (by have := mem_range.mp hv; omega))
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
          have h3 : u * total g KW ≤ KW * total g KW := Nat.mul_le_mul_right _ hu.le
          have h4 : KW * total g KW < KW * B := Nat.mul_lt_mul_of_pos_left hB (by decide)
          exact ⟨lt_of_le_of_lt h1 hB, lt_of_le_of_lt (h2.trans h3) h4⟩
        have hst0_le64 : sp.st0 ≤ 64 := by rcases hst0 with h | h | h | h | h | h <;> omega
        have hSbd_tight : ∀ u < KW,
            fAlP u < 2 ^ 66 ∧ fAlN u < 2 ^ 66 ∧ fBlP u < 2 ^ 88 ∧ fBlN u < 2 ^ 88 ∧
            fAhP u < 2 ^ 66 ∧ fAhN u < 2 ^ 66 ∧ fBhP u < 2 ^ 88 ∧ fBhN u < 2 ^ 88 := fun u hu => by
          have bOL := hfb_le gOL (2 ^ 60) u hu hOL_lt; have bEU := hfb_le gEU (2 ^ 60) u hu hEU_lt
          have bOU := hfb_le gOU (2 ^ 60) u hu hOU_lt; have bEL := hfb_le gEL (2 ^ 60) u hu hEL_lt
          have bLP := (hfb_le gqLP (2 ^ 68) u hu hqLP_lt).1; have bLN := (hfb_le gqLN (2 ^ 68) u hu hqLN_lt).1
          have bHP := (hfb_le gqHP (2 ^ 68) u hu hqHP_lt).1; have bHN := (hfb_le gqHN (2 ^ 68) u hu hqHN_lt).1
          have h60_66 : 2 ^ 60 < 2 ^ 66 := by decide
          have hBmk : ∀ {s q : ℕ}, s < KW * 2 ^ 60 → q < 2 ^ 68 → sp.st0 * s + q < 2 ^ 88 := fun {s q} hs hq =>
            calc sp.st0 * s + q ≤ 64 * (KW * 2 ^ 60) + 2 ^ 68 := Nat.add_le_add (Nat.mul_le_mul hst0_le64 hs.le) hq.le
              _ < 2 ^ 88 := by decide
          exact ⟨bOL.1.trans h60_66, bEU.1.trans h60_66, hBmk bEU.2 bLP, hBmk bOL.2 bLN,
            bOU.1.trans h60_66, bEL.1.trans h60_66, hBmk bEL.2 bHP, hBmk bOU.2 bHN⟩
        have hkcv : KnotChunkValid sp.st0 ch (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩) := hkcs_v ch hch_lt
        obtain ⟨hvc_eq, hj0_eq, hX_eq, hmulX_eq, hXp_eq, hXn_eq, hX40, hXmono⟩ := hkcv
        have hj_le_jhi : ∀ u < kc.validCnt, jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u ≤ jhi0Const := fun u hu => by
          rw [hvc_eq] at hu
          have hru : KW * ch + u < nKnotsOf sp.st0 := by clear * - hu; omega
          have hdiv : (jhi0Const - jlo0Const) / sp.st0 * sp.st0 = jhi0Const - jlo0Const := by
            unfold jhi0Const jlo0Const; rcases hst0 with h | h | h | h | h | h <;> rw [h] <;> decide
          unfold nKnotsOf at hru
          have : sp.st0 * (KW * ch + u) ≤ (jhi0Const - jlo0Const) / sp.st0 * sp.st0 := by
            rw [mul_comm sp.st0]; exact Nat.mul_le_mul_right _ (by omega)
          rw [hdiv] at this; unfold jhi0Const jlo0Const at *; linarith only [this]
        have hshort_u : ∀ u < kc.validCnt, ShortAt0 sp c (kc.j0Base + sp.st0 * u)
            (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN := fun u hu => by
          have huW : u < KW := by rw [hvc_eq] at hu; exact lt_of_lt_of_le hu (min_le_right ..)
          have hbt := hSbd_tight u huW
          refine ⟨hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbt.2.2.2.2.1, hbt.2.2.2.2.2.1,
            hbt.2.2.2.2.2.2.1, hbt.2.2.2.2.2.2.2, hscLP_lt, hscLN_lt, hscHP_lt, hscHN_lt, ?_⟩
          intro V hV hj15 hx7 hxM
          rw [hj0_eq] at hj15 hx7 hxM ⊢
          set j0u := jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u
          have hj0_dvd : ∀ k, 1 ≤ k → k ≤ 7 → 2 ^ shOf sp k ∣ j0u := fun k hk1 hk7 => by
            have hsh := (sv_sh_ok hsv hk1 hk7).2.1; have hd_st := (sv_sh_ok hsv hk1 hk7).2.2
            have hd_jlo : 2 ^ shOf sp k ∣ jlo0Const := by unfold jlo0Const; interval_cases (shOf sp k) <;> decide
            exact dvd_add (dvd_add hd_jlo (dvd_mul_of_dvd_left hd_st _)) (dvd_mul_of_dvd_left hd_st _)
          have hju_eq : ∀ k, 5 ≤ k → k ≤ 7 →
              j0u / 2 ^ shOf sp k = jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u := fun k hk5 hk7 => by
            have hv := hst_vals k hk5 hk7
            have hmul : (1 <<< shOf sp k) * (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u) = j0u := by
              rw [mul_add, mul_add, hjlo_mul k hk5 hk7]
              have h1 : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * KW * ch) = sp.st0 * (KW * ch) := by
                calc _ = ((1 <<< shOf sp k) * (sp.st0 >>> shOf sp k)) * (KW * ch) := by ring
                  _ = sp.st0 * (KW * ch) := by rw [hv.2.1]
              have h2 : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * u) = sp.st0 * u := by rw [← mul_assoc, hv.2.1]
              rw [h1, h2]
            rw [Nat.one_shiftLeft] at hmul; rw [← hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          have hju_le : ∀ k, 5 ≤ k → k ≤ 7 → j0u / 2 ^ shOf sp k ≤ jhiQ (shOf sp k) := fun k _ _ => by
            unfold jhiQ; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (hj_le_jhi u hu)
          have h2d_st0 : 2 ^ d * sp.st0 = 8 := by dsimp [sp]; unfold fineSpec spec5F spec3F; interval_cases d <;> decide
          have hjF_eq : 2 ^ d * j0u + 2 ^ (d - 1) = jloF + 8 * KW * ch + 8 * u := by
            have h1 : 2 ^ d * (sp.st0 * (KW * ch)) = 8 * KW * ch := by
              calc 2 ^ d * (sp.st0 * (KW * ch)) = (2 ^ d * sp.st0) * (KW * ch) := by ring
                _ = 8 * (KW * ch) := by rw [h2d_st0]
                _ = 8 * KW * ch := by ring
            have h2 : 2 ^ d * (sp.st0 * u) = 8 * u := by
              calc 2 ^ d * (sp.st0 * u) = (2 ^ d * sp.st0) * u := by ring
                _ = 8 * u := by rw [h2d_st0]
            dsimp only [j0u, jloF]
            rw [mul_add, mul_add, h1, h2]; ring
          have hjF_lt : ∀ k, 2 ≤ k → k ≤ 4 → 2 ^ d * j0u + 2 ^ (d - 1) < k * origF d + lenF d k := fun k hk2 hk4 => by
            have h1 := hj_le_jhi u hu
            have h2 : 2 ^ d * j0u + 2 ^ (d - 1) ≤ 2 ^ d * jhi0Const + 2 ^ (d - 1) := by
              exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ d) h1) _
            have h3 : k * origF d ≤ 2 ^ d * jhi0Const + 2 ^ (d - 1) := by
              unfold origF jhi0Const baseOrigin; interval_cases d <;> interval_cases k <;> decide
            unfold lenF; omega
          have htruncF_eq : ∀ k m, 2 ≤ k → k ≤ 4 → m < k * origF d + lenF d k →
              (∑ i ∈ range (m + 1), gTruncF d c k i) = (∑ i ∈ range (m + 1), cntF d c k i) ∧
              (∑ i ∈ range (m + 1), i * gTruncF d c k i) = (∑ i ∈ range (m + 1), i * cntF d c k i) := fun k m _ _ hm => by
            constructor
            · exact Finset.sum_congr rfl fun i hi => by dsimp [gTruncF]; rw [ite_eq_left (by have := mem_range.mp hi; omega)]
            · exact Finset.sum_congr rfl fun i hi => by dsimp [gTruncF]; rw [ite_eq_left (by have := mem_range.mp hi; omega)]
          have htruncC_eq : ∀ k m, m ≤ jhiQ (shOf sp k) →
              (∑ i ∈ range (m + 1), gTruncC sp c k i) = (∑ i ∈ range (m + 1), cntC sp c k i) ∧
              (∑ i ∈ range (m + 1), i * gTruncC sp c k i) = (∑ i ∈ range (m + 1), i * cntC sp c k i) := fun k m hm => by
            constructor
            · exact Finset.sum_congr rfl fun i hi => by dsimp [gTruncC]; rw [ite_eq_left (by have := mem_range.mp hi; omega)]
            · exact Finset.sum_congr rfl fun i hi => by dsimp [gTruncC]; rw [ite_eq_left (by have := mem_range.mp hi; omega)]
          have hb1 := level_real_bound hsv (c := c) (k := 1) (by decide) (by decide) hj15 (by omega) (hj0_dvd 1 (by decide) (by decide)) hx7
          have hb2 := level_real_bound_fine_div (d := d) (c := c) (k := 2) hd1 hd2 (by decide) (by decide) hj15 (by omega) hx7
          have hb3 := level_real_bound_fine_div (d := d) (c := c) (k := 3) hd1 hd2 (by decide) (by decide) hj15 (by omega) hx7
          have hb4 := level_real_bound_fine_div (d := d) (c := c) (k := 4) hd1 hd2 (by decide) (by decide) hj15 (by omega) hx7
          have hb5 := level_real_bound hsv (c := c) (k := 5) (by decide) (by decide) hj15 (by omega) (hj0_dvd 5 (by decide) (by decide)) hx7
          have hb6 := level_real_bound hsv (c := c) (k := 6) (by decide) (by decide) hj15 (by omega) (hj0_dvd 6 (by decide) (by decide)) hx7
          have hb7 := level_real_bound hsv (c := c) (k := 7) (by decide) (by decide) hj15 (by omega) (hj0_dvd 7 (by decide) (by decide)) hx7
          have hj1_ge : jloQ (shOf sp 1) ≤ j0u / 2 ^ shOf sp 1 := by
            unfold jloQ; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (by omega)
          have hs1' : ∀ m, jloQ (shOf sp 1) - 1 ≤ m →
              (∑ i ∈ range (m + 1), cntC sp c 1 i) = s1.cbL ∧
              (∑ i ∈ range (m + 1), i * cntC sp c 1 i) = s1.w0L := hs1
          have h1u := hs1' (j0u / 2 ^ shOf sp 1) (by omega)
          have h1l := hs1' (j0u / 2 ^ shOf sp 1 - 1) (by omega)
          have h16F : 16 ≤ jloF := by dsimp [jloF]; unfold jlo0Const; interval_cases d <;> decide
          have hconvFL : ∀ k, 2 ≤ k → k ≤ 4 →
              (∑ i ∈ range (2 ^ d * j0u + 2 ^ (d - 1) - (k + 1) + 1), cntF d c k i) =
                (∑ i ∈ range (jloF + 8 * KW * ch - (k + 1) + 8 * u + 1), gTruncF d c k i) ∧
              (∑ i ∈ range (2 ^ d * j0u + 2 ^ (d - 1) - (k + 1) + 1), i * cntF d c k i) =
                (∑ i ∈ range (jloF + 8 * KW * ch - (k + 1) + 8 * u + 1), i * gTruncF d c k i) := fun k hk2 hk4 => by
            have heq : 2 ^ d * j0u + 2 ^ (d - 1) - (k + 1) = jloF + 8 * KW * ch - (k + 1) + 8 * u := by rw [hjF_eq]; clear * - h16F hk4; omega
            rw [← heq]
            have ht := htruncF_eq k (2 ^ d * j0u + 2 ^ (d - 1) - (k + 1)) hk2 hk4 (lt_of_le_of_lt (Nat.sub_le ..) (hjF_lt k hk2 hk4))
            exact ⟨ht.1.symm, ht.2.symm⟩
          have hconvFU : ∀ k, 2 ≤ k → k ≤ 4 →
              (∑ i ∈ range (2 ^ d * j0u + 2 ^ (d - 1) + 1), cntF d c k i) =
                (∑ i ∈ range (jloF + 8 * KW * ch + 8 * u + 1), gTruncF d c k i) ∧
              (∑ i ∈ range (2 ^ d * j0u + 2 ^ (d - 1) + 1), i * cntF d c k i) =
                (∑ i ∈ range (jloF + 8 * KW * ch + 8 * u + 1), i * gTruncF d c k i) := fun k hk2 hk4 => by
            rw [← hjF_eq]
            have ht := htruncF_eq k (2 ^ d * j0u + 2 ^ (d - 1)) hk2 hk4 (hjF_lt k hk2 hk4)
            exact ⟨ht.1.symm, ht.2.symm⟩
          have hconvCL : ∀ k, 5 ≤ k → k ≤ 7 →
              (∑ i ∈ range (j0u / 2 ^ shOf sp k - k + 1), cntC sp c k i) =
                (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * u + 1), gTruncC sp c k i) ∧
              (∑ i ∈ range (j0u / 2 ^ shOf sp k - k + 1), i * cntC sp c k i) =
                (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncC sp c k i) := fun k hk5 hk7 => by
            have hv := hst_vals k hk5 hk7
            have heq : j0u / 2 ^ shOf sp k - k = jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * u := by
              rw [hju_eq k hk5 hk7]; have h16 := hv.2.2.1; clear * - h16 hk7; omega
            rw [← heq]
            have ht := htruncC_eq k (j0u / 2 ^ shOf sp k - k) (le_trans (Nat.sub_le ..) (hju_le k hk5 hk7))
            exact ⟨ht.1.symm, ht.2.symm⟩
          have hconvCU : ∀ k, 5 ≤ k → k ≤ 7 →
              (∑ i ∈ range (j0u / 2 ^ shOf sp k + 1), cntC sp c k i) =
                (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u + 1), gTruncC sp c k i) ∧
              (∑ i ∈ range (j0u / 2 ^ shOf sp k + 1), i * cntC sp c k i) =
                (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncC sp c k i) := fun k hk5 hk7 => by
            rw [← hju_eq k hk5 hk7]
            have ht := htruncC_eq k (j0u / 2 ^ shOf sp k) (hju_le k hk5 hk7)
            exact ⟨ht.1.symm, ht.2.symm⟩
          have hS_exp : (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c),
                (F260.D (shortFactors (rough W9 ArithmeticFunction.zeta) BCUT) * V) n) =
              (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) -
              (1 / 2) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 2) n) +
              (1 / 3) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 3) n) -
              (1 / 4) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 4) n) +
              (1 / 5) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 5) n) -
              (1 / 6) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 6) n) +
              (1 / 7) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 7) n) := by
            have hpt : ∀ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c),
                (F260.D (shortFactors (rough W9 ArithmeticFunction.zeta) BCUT) * V) n =
                  ∑ m ∈ range 7, (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (atoms BCUT ^ (m + 1)) n := fun n hn => by
              simp only [residueRange, mem_filter, mem_range] at hn
              exact short_expansion BCUT (by decide) V hV n (by omega)
            rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            have hpull : ∀ (coef : ℝ) (k : ℕ),
                (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), coef * Real.log n * (atoms BCUT ^ k) n) =
                  coef * ∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ k) n := fun coef k => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
            norm_num; simp only [hpull]; ring
          dsimp only at hb1 hb2 hb3 hb4 hb5 hb6 hb7
          change _ ≤ (S0_0 : ℝ) * (1 / 1 * _) ∧ (S0_0 : ℝ) * (1 / 1 * _) ≤ _ at hb1
          rw [show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 - 1 + 1), countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.cbL from h1l.1,
              show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 - 1 + 1), i * countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.w0L from h1l.2,
              show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 + 1), countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.cbL from h1u.1,
              show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 + 1), i * countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.w0L from h1u.2] at hb1
          have h2L := hconvFL 2 (by decide) (by decide); have h2U := hconvFU 2 (by decide) (by decide)
          have h3L := hconvFL 3 (by decide) (by decide); have h3U := hconvFU 3 (by decide) (by decide)
          have h4L := hconvFL 4 (by decide) (by decide); have h4U := hconvFU 4 (by decide) (by decide)
          have h5L := hconvCL 5 (by decide) (by decide); have h5U := hconvCU 5 (by decide) (by decide)
          have h6L := hconvCL 6 (by decide) (by decide); have h6U := hconvCU 6 (by decide) (by decide)
          have h7L := hconvCL 7 (by decide) (by decide); have h7U := hconvCU 7 (by decide) (by decide)
          have halg := hstep_alg u huW
          dsimp only [cntF, cntC] at h2L h2U h3L h3U h4L h4U h5L h5U h6L h6U h7L h7U
          rw [h2L.1, h2L.2, h2U.1, h2U.2] at hb2
          rw [h3L.1, h3L.2, h3U.1, h3U.2] at hb3
          rw [h4L.1, h4L.2, h4U.1, h4U.2] at hb4
          rw [h5L.1, h5L.2, h5U.1, h5U.2] at hb5
          rw [h6L.1, h6L.2, h6U.1, h6U.2] at hb6
          rw [h7L.1, h7L.2, h7U.1, h7U.2] at hb7
          have hcomb : ∀ {l1 m1 u1 l2 m2 u2 l3 m3 u3 l4 m4 u4 l5 m5 u5 l6 m6 u6 l7 m7 u7 : ℝ},
              l1 ≤ m1 ∧ m1 ≤ u1 → l2 ≤ m2 ∧ m2 ≤ u2 → l3 ≤ m3 ∧ m3 ≤ u3 →
              l4 ≤ m4 ∧ m4 ≤ u4 → l5 ≤ m5 ∧ m5 ≤ u5 → l6 ≤ m6 ∧ m6 ≤ u6 → l7 ≤ m7 ∧ m7 ≤ u7 →
              l1 - u2 + l3 - u4 + l5 - u6 + l7 ≤ m1 - m2 + m3 - m4 + m5 - m6 + m7 ∧
              m1 - m2 + m3 - m4 + m5 - m6 + m7 ≤ u1 - l2 + u3 - l4 + u5 - l6 + u7 := by
            intro l1 m1 u1 l2 m2 u2 l3 m3 u3 l4 m4 u4 l5 m5 u5 l6 m6 u6 l7 m7 u7 h1 h2 h3 h4 h5 h6 h7
            exact ⟨by linarith only [h1.1, h2.2, h3.1, h4.2, h5.1, h6.2, h7.1],
                   by linarith only [h1.2, h2.1, h3.2, h4.1, h5.2, h6.1, h7.2]⟩
          have h1eq : (1 / (1 : ℝ)) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) =
              ∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n := by norm_num
          rw [h1eq] at hb1
          have hb1' : b1Lo ≤ (S0_0 : ℝ) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) ∧
              (S0_0 : ℝ) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) ≤ b1Hi := by
            simpa only [b1Lo, b1Hi, show (1260 / 1) * 4096 = 1260 * 4096 from rfl, Nat.cast_mul, Nat.cast_ofNat] using hb1
          dsimp only; rw [hS_exp]
          simp only [mul_add, mul_sub]
          rw [halg.1, halg.2]
          have hc := hcomb hb1' hb2 hb3 hb4 hb5 hb6 hb7
          simpa only [pk, ck, Nat.cast_ofNat] using hc
        obtain ⟨dCur', hjtv', hd_end, hpts⟩ := checkTopChunk_sound hsv
          (mkChunkPrep_xlLo sp logDs kc) (mkChunkPrep_s0pXn sp logDs kc) (mkChunkPrep_s0pXp sp logDs kc)
          (by rw [hvc_eq]; exact min_le_right ..) hX_eq hmulX_eq hXp_eq hXn_eq hX40
          (fun u hu => by
            have b := hSbd_tight u hu
            have h66 : 2 ^ 66 < 2 ^ 128 := by decide
            have h88 : 2 ^ 88 < 2 ^ 128 := by decide
            exact ⟨b.1.trans h66, b.2.1.trans h66, b.2.2.1.trans h88, b.2.2.2.1.trans h88,
              b.2.2.2.2.1.trans h66, b.2.2.2.2.2.1.trans h66, b.2.2.2.2.2.2.1.trans h88, b.2.2.2.2.2.2.2.trans h88⟩)
          (fun u _ => by dsimp only [xOf]; rw [hj0_eq]; exact congrArg MicroGrid.node0 (by ring))
          (fun u _ => by dsimp only; rw [ite_eq_right (by clear * -; omega)]; exact congrArg xOf (by clear * -; omega))
          hXmono
          (fun u hu => by rw [hj0_eq]; exact (hj_le_jhi u hu).trans (by decide))
          (by rw [hj0_eq]; omega)
          hjtv
          (fun _ => by simpa only [add_zero] using hdle hch_lt)
          hshort_u htop
        have hlast_alg := hstep_alg (KW - 1) (by decide)
        have h16F : 16 ≤ jloF := by dsimp [jloF]; unfold jlo0Const; interval_cases d <;> decide
        have hcutF : ∀ k, 2 ≤ k → k ≤ 4 →
            jloF + 8 * KW * ch + 8 * (KW - 1) + 1 = jloF - 7 + 8 * KW * (ch + 1) ∧
            jloF + 8 * KW * ch - (k + 1) + 8 * (KW - 1) + 1 = jloF - 7 - (k + 1) + 8 * KW * (ch + 1) := fun k _ hk4 => by
          have hmul : 8 * KW * (ch + 1) = 8 * KW * ch + 8 * (KW - 1) + 8 := by unfold KW; ring
          clear * - h16F hmul hk4; omega
        have hcutC : ∀ k, 5 ≤ k → k ≤ 7 →
            jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * (KW - 1) + 1 =
              jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * (ch + 1) ∧
            jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * (KW - 1) + 1 =
              jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * (ch + 1) := fun k hk5 hk7 => by
          have hv := hst_vals k hk5 hk7
          have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by rcases hv.1 with h | h | h | h <;> omega
          have hst8 := hst_le8 k hk5 hk7; have h16 := hv.2.2.1
          have hmul : (sp.st0 >>> shOf sp k) * KW * (ch + 1) =
              (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * (KW - 1) + (sp.st0 >>> shOf sp k) := by
            unfold KW; ring
          clear * - hst1 hst8 h16 hmul hk7; omega
        have hInvL' : ((scLP + (kc.j0Base + sp.st0 * (KW - 1)) * total gOL KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gEU (u + 1)) + total gqLP KW : ℕ) : ℝ) -
            ((scLN + (kc.j0Base + sp.st0 * (KW - 1)) * total gEU KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gOL (u + 1)) + total gqLN KW : ℕ) : ℝ) =
            b1Lo - baseHiF d c 2 (ch + 1) + baseLoF d c 3 (ch + 1) - baseHiF d c 4 (ch + 1) +
            baseLoC sp c 5 (ch + 1) - baseHiC sp c 6 (ch + 1) + baseLoC sp c 7 (ch + 1) := by
          have h := hlast_alg.1
          rw [hj0_eq, add_assoc (scLP + _), add_assoc (scLN + _)]
          simp only [show KW - 1 + 1 = KW by decide,
            (hcutF 2 (by decide) (by decide)).1, (hcutF 3 (by decide) (by decide)).2,
            (hcutF 4 (by decide) (by decide)).1, (hcutC 5 (by decide) (by decide)).2,
            (hcutC 6 (by decide) (by decide)).1, (hcutC 7 (by decide) (by decide)).2] at h
          exact h
        have hInvH' : ((scHP + (kc.j0Base + sp.st0 * (KW - 1)) * total gOU KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gEL (u + 1)) + total gqHP KW : ℕ) : ℝ) -
            ((scHN + (kc.j0Base + sp.st0 * (KW - 1)) * total gEL KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gOU (u + 1)) + total gqHN KW : ℕ) : ℝ) =
            b1Hi - baseLoF d c 2 (ch + 1) + baseHiF d c 3 (ch + 1) - baseLoF d c 4 (ch + 1) +
            baseHiC sp c 5 (ch + 1) - baseLoC sp c 6 (ch + 1) + baseHiC sp c 7 (ch + 1) := by
          have h := hlast_alg.2
          rw [hj0_eq, add_assoc (scHP + _), add_assoc (scHN + _)]
          simp only [show KW - 1 + 1 = KW by decide,
            (hcutF 2 (by decide) (by decide)).2, (hcutF 3 (by decide) (by decide)).1,
            (hcutF 4 (by decide) (by decide)).2, (hcutC 5 (by decide) (by decide)).1,
            (hcutC 6 (by decide) (by decide)).2, (hcutC 7 (by decide) (by decide)).1] at h
          exact h
        rw [(hdrop_hd _ h2.2.2.2.2.2.1).2, (hdrop_hd _ h3.2.2.2.2.2.1).2,
            (hdrop_hd _ h4.2.2.2.2.2.1).2, (hdrop_hd _ h5.2.2.2.2.2.1).2,
            (hdrop_hd _ h6.2.2.2.2.2.1).2, (hdrop_hd _ h7.2.2.2.2.2.1).2] at hst_run
        have hd_next : ch + 1 < nChunkW sp.st0 → dCur' ≤ xOf (KW * (ch + 1)) / (BCUT + 1) := fun hch1 => by
          have hfull_prev : KW ≤ nKnotsOf sp.st0 - KW * ch := by
            have : KW * (ch + 1) < nKnotsOf sp.st0 := kw_succ_lt_nKnots hst0 hch1
            rw [mul_add, mul_one] at this; clear * - this; omega
          have hvcW : kc.validCnt = KW := by rw [hvc_eq, min_eq_right hfull_prev]
          have hde := hd_end (by rw [hvcW]; decide)
          rw [hvcW] at hde
          have hkcv1 : KnotChunkValid sp.st0 (ch + 1) (kcs.getD (ch + 1) ⟨0, 0, 0, 0, 0, 0⟩) := hkcs_v (ch + 1) hch1
          have hvc1_pos : 0 < (kcs.getD (ch + 1) ⟨0, 0, 0, 0, 0, 0⟩).validCnt := by
            rw [hkcv1.1]
            have : KW * (ch + 1) < nKnotsOf sp.st0 := kw_succ_lt_nKnots hst0 hch1
            exact lt_min (by clear * - this; omega) (by decide)
          have hstep_x := (hkcv1.2.2.2.2.2.2.2 0 hvc1_pos).1
          dsimp only at hstep_x
          rw [ite_eq_right (by clear * -; unfold KW; omega), add_zero] at hstep_x
          have hidx_eq : KW * ch + (KW - 1) = KW * (ch + 1) - 1 := by clear * -; unfold KW; omega
          rw [hidx_eq] at hde
          exact hde.trans (Nat.div_le_div_right hstep_x)
        obtain ⟨hlo_t, hhi_t⟩ := ih (ch + 1) dCur' _ _ _ _ _ _ _ _ _ _ cur' rem'
          (by omega) hjtv' hd_next hInvL' hInvH'
          hs2.1 hs3.1 hs4.1 hs5.1 hs6.1 hs7.1 hst_run
        constructor
        · intro r hr1 hr2
          by_cases hrc : r < KW * (ch + 1)
          · have hu : r - KW * ch < kc.validCnt := by clear * - hvc_eq hr1 hr2 hrc; rw [hvc_eq]; unfold KW at *; omega
            have hp := (hpts (r - KW * ch) hu).1
            rwa [show KW * ch + (r - KW * ch) = r by clear * - hr1; omega] at hp
          · exact hlo_t r (by clear * - hrc; omega) hr2
        · intro r hr1 hrpos hr2
          by_cases hrc : r < KW * (ch + 1)
          · have hu : r - KW * ch < kc.validCnt := by clear * - hvc_eq hr1 hr2 hrc; rw [hvc_eq]; unfold KW at *; omega
            have hp := (hpts (r - KW * ch) hu).2
            have heq_r : KW * ch + (r - KW * ch) = r := by clear * - hr1; omega
            have hne_r : r ≠ 0 := by clear * - hrpos; omega
            dsimp only at hp
            rw [heq_r, ite_eq_right hne_r] at hp
            exact hp
          · exact hhi_t r (by clear * - hrc; omega) hrpos hr2
  unfold checkOneClassFine at hrun
  dsimp only at hrun
  generalize hlt : buildLongTable (fineSpec d) logDs h1Totals c = tabOpt at hrun
  rcases tabOpt with _ | tab
  · simp at hrun
  · obtain ⟨e0, rest, htab_eq, hjtv⟩ := buildLongTable_sound hsv hwheel hc hLog h1len h1get hlt
    rw [htab_eq] at hrun hjtv
    dsimp only at hrun
    let s2 := f2.getD c emptyLevelSum; let s3 := f3.getD c emptyLevelSum
    let s4 := f4.getD c emptyLevelSum; let s5 := l5.getD c emptyLevelSum
    let s6 := l6.getD c emptyLevelSum; let s7 := l7.getD c emptyLevelSum
    let k4096 := 1260 * 4096; let p1 := 1 <<< shOf sp 1
    let scLP0 := p1 * k4096 * s1.w0L +
      ckF d 3 * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN0 := p1 * 1260 * s1.cbL +
      (ckF d 2 * s2.w0U + uKF d * s2.cbU) + 1260 * s3.cbL +
      (ckF d 4 * s4.w0U + uKF d * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP0 := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      1260 * s2.cbL + (ckF d 3 * s3.w0U + uKF d * s3.cbU) +
      1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN0 := ckF d 2 * s2.w0L + ckF d 4 * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    have hcm_eq : cm.m5.pk = 1 <<< shOf sp 5 ∧ cm.m5.ck = (1260 / 5) * 4096 ∧
        cm.m6.pk = 1 <<< shOf sp 6 ∧ cm.m6.ck = (1260 / 6) * 4096 ∧
        cm.m7.pk = 1 <<< shOf sp 7 ∧ cm.m7.ck = (1260 / 7) * 4096 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hInvL0 : (scLP0 : ℝ) - (scLN0 : ℝ) =
        b1Lo - baseHiF d c 2 0 + baseLoF d c 3 0 - baseHiF d c 4 0 +
        baseLoC sp c 5 0 - baseHiC sp c 6 0 + baseLoC sp c 7 0 := by
      dsimp only [scLP0, scLN0, k4096, p1, b1Lo, baseLoF, baseHiF, baseLoC, baseHiC, s1, s2, s3, s4, s5, s6, s7]
      rw [hcm_eq.1, hcm_eq.2.1, hcm_eq.2.2.1, hcm_eq.2.2.2.1, hcm_eq.2.2.2.2.1, hcm_eq.2.2.2.2.2]
      simp only [mul_zero, add_zero]
      rw [← h2.2.2.1, ← h2.2.2.2.1, ← h3.1, ← h3.2.1, ← h4.2.2.1, ← h4.2.2.2.1,
          ← h5.1, ← h5.2.1, ← h6.2.2.1, ← h6.2.2.2.1, ← h7.1, ← h7.2.1]
      push_cast; ring
    have hInvH0 : (scHP0 : ℝ) - (scHN0 : ℝ) =
        b1Hi - baseLoF d c 2 0 + baseHiF d c 3 0 - baseLoF d c 4 0 +
        baseHiC sp c 5 0 - baseLoC sp c 6 0 + baseHiC sp c 7 0 := by
      dsimp only [scHP0, scHN0, k4096, p1, b1Hi, baseLoF, baseHiF, baseLoC, baseHiC, s1, s2, s3, s4, s5, s6, s7]
      rw [hcm_eq.1, hcm_eq.2.1, hcm_eq.2.2.1, hcm_eq.2.2.2.1, hcm_eq.2.2.2.2.1, hcm_eq.2.2.2.2.2]
      simp only [mul_zero, add_zero]
      rw [← h2.1, ← h2.2.1, ← h3.2.2.1, ← h3.2.2.2.1, ← h4.1, ← h4.2.1,
          ← h5.2.2.1, ← h5.2.2.2.1, ← h6.1, ← h6.2.1, ← h7.2.2.1, ← h7.2.2.2.1]
      push_cast; ring
    have hd0 : 0 < nChunkW sp.st0 → 1 ≤ xOf (KW * 0) / (BCUT + 1) := fun _ => coc_hd0
    have hres := hloop (nChunkW sp.st0) 0 1 scLP0 scLN0 scHP0 scHN0 s2.prevK0 s3.prevK0 s4.prevK0 s5.prevK0 s6.prevK0 s7.prevK0 e0 rest
      (Nat.zero_add _) hjtv hd0 hInvL0 hInvH0
      (coc_prevK0_zero h2.2.2.2.2.1)
      (coc_prevK0_zero h3.2.2.2.2.1)
      (coc_prevK0_zero h4.2.2.2.2.1)
      (coc_prevK0_zero h5.2.2.2.2.1)
      (coc_prevK0_zero h6.2.2.2.2.1)
      (coc_prevK0_zero h7.2.2.2.2.1)
      hrun
    exact ⟨fun r hr => hres.1 r (coc_kw0_le r) hr, fun r hr1 hr2 => hres.2 r (coc_kw0_le r) hr1 hr2⟩


theorem checkClassRangeFine_sound {d w5 w6 w7 : ℕ} {kcs : List KnotChunk}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {l1 f2 f3 f4 l5 l6 l7 : List LevelSum} {lo cnt : ℕ}
    (h : checkClassRangeFine d w5 w6 w7 kcs logDs l1 f2 f3 f4 l5 l6 l7 lo cnt = true) :
    ∀ c, lo ≤ c → c < lo + cnt →
      checkOneClassFine d (mkFineMasks d w5 w6 w7) kcs (kcs.map (mkChunkPrep (fineSpec d) logDs))
        logDs (mkH1Totals (fineSpec d) l1) l1 f2 f3 f4 l5 l6 l7 c = true := by
  unfold checkClassRangeFine at h; dsimp only at h
  have hloop : ∀ r i,
      checkClassLoopFine d (mkFineMasks d w5 w6 w7) kcs (kcs.map (mkChunkPrep (fineSpec d) logDs))
        logDs (mkH1Totals (fineSpec d) l1) l1 f2 f3 f4 l5 l6 l7 i r = true →
      ∀ c, i ≤ c → c < i + r →
        checkOneClassFine d (mkFineMasks d w5 w6 w7) kcs (kcs.map (mkChunkPrep (fineSpec d) logDs))
          logDs (mkH1Totals (fineSpec d) l1) l1 f2 f3 f4 l5 l6 l7 c = true := by
    intro r; induction r with
    | zero => intro i _ c h1 h2; omega
    | succ r ih =>
      intro i hl c h1 h2
      unfold checkClassLoopFine at hl
      split_ifs at hl with hc
      by_cases hci : c = i
      · rwa [hci]
      · exact ih (i + 1) hl c (by omega) (by omega)
  exact hloop cnt lo h


theorem verifyFineMod_sound {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hsv : SpecValid (fineSpec d))
    (hwheel : WheelCert.ErrorBound W9 (fineSpec d).q (WheelCert.rhoQ (fineSpec d).q) (((fineSpec d).eNum : ℝ) / 10))
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {w1 w5 w6 w7 : ℕ} {l1 f2 f3 f4 l5 l6 l7 : List LevelSum}
    (he1 : LvlBatchOk (fineSpec d) 1 w1 l1)
    (hf2 : ∀ c < (fineSpec d).phi, FineLevelValid d c 2 (fineW 2) (f2.getD c emptyLevelSum))
    (hf3 : ∀ c < (fineSpec d).phi, FineLevelValid d c 3 (fineW 3) (f3.getD c emptyLevelSum))
    (hf4 : ∀ c < (fineSpec d).phi, FineLevelValid d c 4 (fineW 4) (f4.getD c emptyLevelSum))
    (he5 : LvlBatchOk (fineSpec d) 5 w5 l5) (he6 : LvlBatchOk (fineSpec d) 6 w6 l6)
    (he7 : LvlBatchOk (fineSpec d) 7 w7 l7)
    (hranges : ∀ c < (fineSpec d).phi, ∃ lo cnt, lo ≤ c ∧ c < lo + cnt ∧
      checkClassRangeFineAuto d w5 w6 w7 logDs l1 f2 f3 f4 l5 l6 l7 lo cnt = true) :
    ∀ a x : ℕ, a < (fineSpec d).q → a.Coprime (fineSpec d).q → XLO ≤ x → x ≤ XHI →
      |psiMod x (fineSpec d).q a - (x : ℝ) / ((fineSpec d).q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  set sp := fineSpec d
  have hphi_pos := sv_phi_pos hsv
  obtain ⟨lo0, cnt0, _, _, hr0⟩ := hranges 0 hphi_pos
  unfold checkClassRangeFineAuto at hr0
  change (match buildKnotChunks sp.st0 with | none => false | some _ => _) = true at hr0
  cases hkcs : buildKnotChunks sp.st0 with
  | none => simp [hkcs] at hr0
  | some kcs =>
    have hst0 : sp.st0 = 2 ∨ sp.st0 = 4 ∨ sp.st0 = 8 ∨ sp.st0 = 16 ∨ sp.st0 = 32 ∨ sp.st0 = 64 := sv_st0 hsv
    obtain ⟨hkcs_len, hkcs_v, hXHI⟩ := buildKnotChunks_sound hst0 hkcs
    have hgetD_eq : ∀ {l : List LevelSum} (hll : l.length = sp.phi) (c : ℕ) (hc : c < sp.phi) (defv : LevelSum),
        l.getD c emptyLevelSum = l.getD c defv := fun hll c hc defv => by
      rw [List.getD_eq_getElem _ _ (hll.symm ▸ hc), List.getD_eq_getElem _ _ (hll.symm ▸ hc)]
    have h1spec : ∀ c < sp.phi,
        (l1.getD c emptyLevelSum).cbL = ∑ s ∈ range (totalLenQ (shOf sp 1)), cntC sp c 1 (origQ (shOf sp 1) + s) ∧
        ∀ m, jloQ (shOf sp 1) - 1 ≤ m →
          (∑ i ∈ range (m + 1), cntC sp c 1 i) = (l1.getD c emptyLevelSum).cbL ∧
          (∑ i ∈ range (m + 1), i * cntC sp c 1 i) = (l1.getD c emptyLevelSum).w0L := fun c hc => by
      obtain ⟨hlen1, hw1, _, hg1⟩ := he1
      obtain ⟨heq1, hbd1⟩ := hg1 c hc
      have hs := summarizeLevel1_spec (q := sp.q) (a := elemIdx sp c) (sv_sh_ok hsv (k := 1) (by decide) (by decide)).2.1 hw1 sp.st0
        (fun s hs => by simpa [lenK] using hbd1 s (by simpa [lenK] using hs))
      rw [hgetD_eq hlen1 c hc (summarizeLevel sp.st0 1 (shOf sp 1) w1 0), heq1]
      dsimp only at hs; simp only [lenK, ↓reduceIte, one_mul]; exact hs
    set h1Totals := mkH1Totals sp l1
    have h1len : h1Totals.length = sp.phi := by simp [h1Totals, mkH1Totals]
    have h1get : ∀ c (hc : c < sp.phi), h1Totals[c]'(h1len ▸ hc) = wheelCountQ W9 sp.q (elemIdx sp c) BCUT := fun c hc => by
      simp only [h1Totals, mkH1Totals, List.getElem_map, List.getElem_range]
      rw [(h1spec c hc).1]
      have he := sv_elem_prop hsv c hc
      have hwc := sum_countQ1_eq_wheelCountQ (q := sp.q) (sh := shOf sp 1) (a := elemIdx sp c)
        (by have := hsv.1; omega) he.2.1 (sv_sh_ok hsv (k := 1) (by decide) (by decide)).2.1
      dsimp [cntC]; rw [hwc]
      by_cases h1 : elemIdx sp c = 1 <;> simp [h1]
    have hst_le8 : ∀ k, 5 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8 := fun k hk5 hk7 => by
      dsimp [sp]; unfold fineSpec spec5F spec3F shOf; interval_cases d <;> interval_cases k <;> decide
    have hK_mk : ∀ {k w : ℕ} {l : List LevelSum} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (c : ℕ) (hc : c < sp.phi),
        LvlBatchOk sp k w l →
        let sh := shOf sp k; let st := sp.st0 >>> sh; let ls := l.getD c emptyLevelSum
        ls.cbL = ∑ i ∈ range (jloQ sh - st + 1 - k), gTruncC sp c k i ∧
        ls.w0L = ∑ i ∈ range (jloQ sh - st + 1 - k), i * gTruncC sp c k i ∧
        ls.cbU = ∑ i ∈ range (jloQ sh - st + 1), gTruncC sp c k i ∧
        ls.w0U = ∑ i ∈ range (jloQ sh - st + 1), i * gTruncC sp c k i ∧
        ls.prevK0 = word (2 ^ w) k (fun t => gTruncC sp c k (jloQ sh - st + 1 - k + t)) ∧
        ls.chunks.length = nChunkW sp.st0 ∧
        (∀ ch < nChunkW sp.st0,
          ls.chunks.getD ch 0 = word (2 ^ w) (st * KW) (fun u => gTruncC sp c k (jloQ sh - st + 1 + st * KW * ch + u))) ∧
        (∀ i, gTruncC sp c k i < 2 ^ w) := by
      intro k w l hk5 hk7 c hc ⟨hll, hw1, _, hgl⟩
      obtain ⟨heq, hbd⟩ := hgl c hc
      have hsh := (sv_sh_ok hsv (by omega) hk7).2.1
      have hdvd := (sv_sh_ok hsv (by omega) hk7).2.2
      have hspec := summarizeLevelK_spec (q := sp.q) (a := elemIdx sp c) hst0 (by omega) hk7 hsh hdvd (hst_le8 k hk5 hk7) hw1 hbd
      dsimp only
      rw [hgetD_eq hll c hc (summarizeLevel sp.st0 k (shOf sp k) w 0), heq]
      have hjlo_le : jloQ (shOf sp k) ≤ jhiQ (shOf sp k) := by
        unfold jloQ jhiQ jlo0Const jhi0Const; interval_cases (shOf sp k) <;> decide
      have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by
        rw [Nat.shiftRight_eq_div_pow]
        rcases hst0 with h | h | h | h | h | h <;> rw [h] at hdvd ⊢ <;> interval_cases (shOf sp k) <;> first | omega | decide
      have hlo_eq : ∀ i, i < jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 →
          countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) i = gTruncC sp c k i := fun i hi => by
        dsimp [gTruncC, cntC]; rw [ite_eq_left (by omega)]
      have hlenK : lenK (shOf sp k) k = jhiQ (shOf sp k) - k * origQ (shOf sp k) + 1 := by
        unfold lenK; rw [ite_eq_right (by omega)]
      refine ⟨hspec.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (by have := mem_range.mp hi; omega)),
        hspec.2.1.trans (Finset.sum_congr rfl fun i hi => by dsimp only; rw [hlo_eq i (by have := mem_range.mp hi; omega)]),
        hspec.2.2.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (mem_range.mp hi)),
        hspec.2.2.2.1.trans (Finset.sum_congr rfl fun i hi => by dsimp only; rw [hlo_eq i (mem_range.mp hi)]),
        hspec.2.2.2.2.1.trans (word_congr fun t ht => hlo_eq _ (by
          have h16 : 16 ≤ jloQ (shOf sp k) := by unfold jloQ jlo0Const; interval_cases (shOf sp k) <;> decide
          have hst8 := hst_le8 k hk5 hk7; omega)),
        hspec.2.2.2.2.2.1,
        fun ch hch => (hspec.2.2.2.2.2.2.1 ch hch).trans (word_congr fun u _ => by
          dsimp only [gTruncC, cntC]
          exact congrArg (fun idx => if idx ≤ jhiQ (shOf sp k) then countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) idx else 0) (by ring)),
        fun i => by
          dsimp [gTruncC, cntC]; split_ifs with hi
          · by_cases hge : k * origQ (shOf sp k) ≤ i
            · simpa only [show k * origQ (shOf sp k) + (i - k * origQ (shOf sp k)) = i by omega] using
                hbd (i - k * origQ (shOf sp k)) (by rw [hlenK]; omega)
            · rw [countQ_zero_below (by omega)]; exact Nat.two_pow_pos _
          · exact Nat.two_pow_pos _⟩
    intro a x ha hacop hxlo hxhi
    obtain ⟨c, hc, hca⟩ := sv_elem_surj hsv a ha hacop
    rw [← hca, hsv.2.2.2.1]
    obtain ⟨lo, cnt, hlo, hhi, hrc⟩ := hranges c hc
    unfold checkClassRangeFineAuto at hrc; rw [hkcs] at hrc
    have hc_ok := checkClassRangeFine_sound hrc c hlo hhi
    obtain ⟨hlo_k, hhi_k⟩ := checkOneClassFine_sound hd1 hd2 hsv hwheel hLog hkcs_len hkcs_v h1len h1get
      ⟨he5.2.1, he5.2.2.1, he6.2.1, he6.2.2.1, he7.2.1, he7.2.2.1⟩
      hc (h1spec c hc).2 (hf2 c hc) (hf3 c hc) (hf4 c hc)
      (fun k w ls hcases => by
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hK_mk (by decide) (by decide) c hc he5
        · exact hK_mk (by decide) (by decide) c hc he6
        · exact hK_mk (by decide) (by decide) c hc he7)
      hc_ok
    let xOf := fun r => MicroGrid.node0 (jlo0Const + sp.st0 * r)
    have hlo_k' : ∀ r < nKnotsOf sp.st0,
        (xOf (r + 1) : ℝ) / (sp.phi : ℝ) - 4 * √(xOf r : ℝ) ≤ psiMod (xOf r) sp.q (elemIdx sp c) := hlo_k
    have hhi_k' : ∀ r, 1 ≤ r → r < nKnotsOf sp.st0 →
        psiMod (xOf r) sp.q (elemIdx sp c) ≤ (xOf (r - 1) : ℝ) / (sp.phi : ℝ) + 4 * √(xOf (r - 1) : ℝ) := hhi_k
    have hmono_x : ∀ r, r + 1 < nKnotsOf sp.st0 → xOf r ≤ xOf (r + 1) := fun r hr => by
      let ch := (r + 1) / KW; let u := (r + 1) % KW
      have hch : ch < nChunkW sp.st0 := by dsimp [ch]; unfold nChunkW KW; omega
      have hkv := hkcs_v ch hch
      have hru : KW * ch + u = r + 1 := Nat.div_add_mod (r + 1) KW
      have hu : u < (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩).validCnt := by
        rw [hkv.1]; exact lt_min (by omega) (Nat.mod_lt _ (by decide))
      have hm := (hkv.2.2.2.2.2.2.2 u hu).1
      dsimp only at hm
      rw [hru, ite_eq_right (by omega), Nat.add_sub_cancel] at hm
      exact hm
    have hx0_le : xOf 0 ≤ x := by dsimp [xOf]; simpa using kKnotAnchor.down.2.1.trans hxlo
    have hphi_pos' : (0 : ℝ) < (sp.phi : ℝ) := by exact_mod_cast hphi_pos
    have hN_ge2 : 2 ≤ nKnotsOf sp.st0 := by
      unfold nKnotsOf jhi0Const jlo0Const; rcases hst0 with h | h | h | h | h | h <;> rw [h] <;> decide
    have hex : ∃ r, r < nKnotsOf sp.st0 ∧ x ≤ xOf r := ⟨nKnotsOf sp.st0 - 1, by omega, hxhi.trans hXHI⟩
    classical
    let r := Nat.find hex
    obtain ⟨hr_lt, hx_le_r⟩ := Nat.find_spec hex
    by_cases hr0 : r = 0
    · have hxeq : x = xOf 0 := le_antisymm (hr0 ▸ hx_le_r) hx0_le
      rw [hxeq]
      have h01 : xOf 0 ≤ xOf 1 := hmono_x 0 (by omega)
      have hL := hlo_k' 0 (by omega)
      have hU := (psiMod_mono sp.q (elemIdx sp c) h01).trans (hhi_k' 1 le_rfl (by omega))
      have hdiv_le : (xOf 0 : ℝ) / (sp.phi : ℝ) ≤ (xOf 1 : ℝ) / (sp.phi : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h01) hphi_pos'.le
      simp only [Nat.sub_self] at hU
      exact abs_le.mpr ⟨by linarith only [hL, hdiv_le], by linarith only [hU]⟩
    · have hrm1_lt : xOf (r - 1) < x := by
        by_contra! hge
        exact Nat.find_min hex (show r - 1 < r by omega) ⟨by omega, hge⟩
      have hL1 := (hlo_k' (r - 1) (by omega)).trans (psiMod_mono sp.q (elemIdx sp c) hrm1_lt.le)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hL1
      have hU1 := (psiMod_mono sp.q (elemIdx sp c) hx_le_r).trans (hhi_k' r (by omega) hr_lt)
      have hsq_le : √(xOf (r - 1) : ℝ) ≤ √(x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrm1_lt.le)
      have hd_lo : (x : ℝ) / (sp.phi : ℝ) ≤ (xOf r : ℝ) / (sp.phi : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hx_le_r) hphi_pos'.le
      have hd_hi : (xOf (r - 1) : ℝ) / (sp.phi : ℝ) ≤ (x : ℝ) / (sp.phi : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hrm1_lt.le) hphi_pos'.le
      exact abs_le.mpr ⟨by linarith only [hL1, hsq_le, hd_lo], by linarith only [hU1, hsq_le, hd_hi]⟩


theorem endpointF_mono_le {d a b : ℕ}
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    (ha : origF d - 1 ≤ a) (hab : a ≤ b) (hb : b < origF d + nRowsF d * NROW) :
    endpointF d a ≤ endpointF d b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (hmono m (by omega) hb)


theorem binQ1_eq_binF_div {d m : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    (hl : 29 ≤ m) (ht : m ≤ BCUT) :
    MicroGrid.binQ (coarseSh d) m = binF d m / 4 := by
  have hge := binF_ge_firstF hd2 hl ht
  have hle := binF_le_lastF (d := d) ht
  have h2p : 0 < 2 ^ d := Nat.two_pow_pos d
  have hfirst_ge : origF d ≤ firstF d := by
    unfold origF firstF first0 baseOrigin; interval_cases d <;> decide
  have hlast_lt : lastF d < origF d + nRowsF d * NROW := by
    unfold lastF last0 origF nRowsF baseOrigin NROW; interval_cases d <;> decide
  have hbin0 : MicroGrid.bin0 m = binF d m / 2 ^ d := by
    apply le_antisymm
    · apply MicroGrid.bin0_minimal ht
      have hj_le : binF d m ≤ 2 ^ d * (binF d m / 2 ^ d) + (2 ^ d - 1) := by
        have hdm := Nat.div_add_mod (binF d m) (2 ^ d)
        have hlt := Nat.mod_lt (binF d m) h2p
        omega
      have hj_lt : 2 ^ d * (binF d m / 2 ^ d) + (2 ^ d - 1) < origF d + nRowsF d * NROW := by
        have htop : 2 ^ d * last0 + (2 ^ d - 1) = lastF d := by unfold lastF; omega
        have hdiv_le : binF d m / 2 ^ d ≤ last0 := by
          have hlt' : binF d m < 2 ^ d * (last0 + 1) := by rw [mul_add, mul_one]; omega
          have := Nat.div_lt_of_lt_mul hlt'
          omega
        have := Nat.mul_le_mul_left (2 ^ d) hdiv_le
        omega
      have hmono_step := endpointF_mono_le hmono (by omega) hj_le hj_lt
      rw [endpointF_coarse] at hmono_step
      exact (binF_within ht).trans hmono_step
    · have h1 : binF d m ≤ 2 ^ d * MicroGrid.bin0 m + (2 ^ d - 1) := by
        apply binF_minimal ht
        rw [endpointF_coarse]
        exact MicroGrid.bin0_within ht
      have hlt' : binF d m < 2 ^ d * (MicroGrid.bin0 m + 1) := by rw [mul_add, mul_one]; omega
      have := Nat.div_lt_of_lt_mul hlt'
      omega
  unfold MicroGrid.binQ coarseSh
  interval_cases d
  · simp only [↓reduceIte, Nat.shiftRight_eq_div_pow, pow_one]
    rw [hbin0, Nat.div_div_eq_div_mul]; rfl
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.shiftRight_zero]
    exact hbin0


theorem countQ1_sh1_eq_sum_fine {d q a s : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1)) :
    countQ q BCUT (MicroGrid.binQ (coarseSh d)) 1 a (origQ (coarseSh d) + s) =
      ∑ u ∈ range 4, countQ q BCUT (binF d) 1 a (origF d + (s * 4 + u)) := by
  classical
  unfold countQ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have h1 : tindex (MicroGrid.binQ (coarseSh d)) t = MicroGrid.binQ (coarseSh d) (aval (t 0)) := by
    simp only [tindex, Fin.sum_univ_one]
  have h2 : tindex (binF d) t = binF d (aval (t 0)) := by
    simp only [tindex, Fin.sum_univ_one]
  have hdiv : MicroGrid.binQ (coarseSh d) (aval (t 0)) = binF d (aval (t 0)) / 4 :=
    binQ1_eq_binF_div hd1 hd2 hmono (aval_ge29 (t 0)) (aval_le (t 0))
  have horig : origF d = origQ (coarseSh d) * 4 := by
    unfold origF origQ coarseSh baseOrigin; interval_cases d <;> decide
  have h2p : 0 < 4 := by decide
  rw [h1, h2, hdiv]
  by_cases hmod : tprod t % q = a % q
  · by_cases hq : binF d (aval (t 0)) / 4 = origQ (coarseSh d) + s
    · rw [ite_eq_left ⟨hq, hmod⟩]
      have hdm := Nat.div_add_mod (binF d (aval (t 0))) 4
      have hrm := Nat.mod_lt (binF d (aval (t 0))) h2p
      rw [Finset.sum_eq_single (binF d (aval (t 0)) % 4)]
      · rw [ite_eq_left ⟨by rw [horig]; nlinarith, hmod⟩]
      · intro u hu hne
        rw [Finset.mem_range] at hu
        rw [ite_eq_right]; rintro ⟨heq, _⟩; rw [horig] at heq; rw [hq] at hdm
        exact hne (by linarith)
      · intro hnot; exact (hnot (Finset.mem_range.mpr hrm)).elim
    · rw [ite_eq_right (fun h => hq h.1)]
      symm; apply Finset.sum_eq_zero; intro u hu
      rw [Finset.mem_range] at hu
      rw [ite_eq_right]; rintro ⟨heq, _⟩
      rw [horig] at heq
      have hdiv' : binF d (aval (t 0)) / 4 = origQ (coarseSh d) + s := by
        have : binF d (aval (t 0)) = 4 * (origQ (coarseSh d) + s) + u := by linarith
        rw [this, Nat.mul_add_div h2p, Nat.div_eq_of_lt hu, add_zero]
      exact hq hdiv'
  · rw [ite_eq_right (fun h => hmod h.2)]
    symm; apply Finset.sum_eq_zero; intro u _
    rw [ite_eq_right (fun h => hmod h.2)]


theorem buildFineH1Sh1_sound {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    let sp := fineSpec d
    let sh := coarseSh d
    let hs := buildFineH1Sh1 d rows
    hs.length = sp.phi ∧
    ∀ c < sp.phi,
      hs.getD c 0 = word (2 ^ 16) (totalLenQ sh)
        (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)) ∧
      ∀ s < totalLenQ sh, countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s) < 2 ^ 16 := by
  intro sp sh hs
  have hphi4 : sp.phi ≤ 4 := by dsimp [sp, fineSpec, spec5F, spec3F]; interval_cases d <;> decide
  have ha_lt : ∀ c < sp.phi, elemIdx sp c < sp.q := fun c hc => by
    dsimp [sp, fineSpec, spec5F, spec3F] at hc ⊢
    interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hc ⊢; interval_cases c <;> decide)
  have hlt16 : ∀ c < sp.phi, ∀ i < nRowsF d * NROW,
      countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + i) < 16 := fun c hc i hi => by
    have hfv := hrows (i / NROW) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
    have hdm : i / NROW * NROW + i % NROW = i := by rw [mul_comm]; exact Nat.div_add_mod i NROW
    rw [← cntW9_eq_countQ1F hd1 hd2 hmono (ha_lt c hc) (by omega) (by omega), ← hdm, ← add_assoc]
    have h4 := hfv.2 (i % NROW) (Nat.mod_lt i (by decide))
    have hble : 2 ^ bF d (i / NROW) ≤ 16 := by unfold bF; interval_cases d <;> split_ifs <;> decide
    have hsel := fineClasses_eq_elemIdx hd1 hd2 hc
    rw [← hsel]; dsimp only [sp] at h4 ⊢; split_ifs <;> omega
  have hmap_row : ∀ c (hc : c < sp.phi) (r : ℕ) (hr : r < nRowsF d),
      ((mapFineRows d 16 c (repW 8 NROW 3) (repW 16 NROW 15) (mkExpandMasks 16 8 15 1) (mkExpandMasks 16 16 15 1) 0 rows).getD r 0) =
        word (2 ^ 16) NROW (fun j => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (r * NROW + j))) := by
    intro c hc r hr
    obtain ⟨hl, hg⟩ := mapFineRows_spec (w := 16) hd1 hd2 (by decide) rfl rfl rfl rfl hmono hlen hrows hc
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hg r hr
  have hmlen : ∀ c, (mapFineRows d 16 c (repW 8 NROW 3) (repW 16 NROW 15) (mkExpandMasks 16 8 15 1) (mkExpandMasks 16 16 15 1) 0 rows).length = nRowsF d := by
    intro c
    have haux : ∀ base ys, (mapFineRows d 16 c (repW 8 NROW 3) (repW 16 NROW 15) (mkExpandMasks 16 8 15 1) (mkExpandMasks 16 16 15 1) base ys).length = ys.length := by
      intro base ys; induction ys generalizing base with
      | nil => rfl
      | cons _ _ ih => simp [mapFineRows, ih]
    rw [haux, hlen]
  have hlen_hs : hs.length = sp.phi := by dsimp only [hs, sp, buildFineH1Sh1]; simp
  refine ⟨hlen_hs, fun c hc => ?_⟩
  have hrow_fold : ∀ r < nRowsF d,
      foldFineRowToSh1 (mkCompactMasks 64 16 8192 0 13)
        ((mapFineRows d 16 c (repW 8 NROW 3) (repW 16 NROW 15) (mkExpandMasks 16 8 15 1) (mkExpandMasks 16 16 15 1) 0 rows).getD r 0) =
      word (2 ^ 16) (NROW / 4)
        (fun j => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r * (NROW / 4) + j))) := by
    intro r hr
    rw [hmap_row c hc r hr]
    have hf_lt16 : ∀ i < NROW, countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (r * NROW + i)) < 16 := fun i hi => by
      have : r * NROW + i < nRowsF d * NROW := by
        have h1 : (r + 1) * NROW ≤ nRowsF d * NROW := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at h1; omega
      exact hlt16 c hc (r * NROW + i) this
    unfold foldFineRowToSh1
    have hN : NROW = 8192 * 2 ^ 2 := by decide
    have hdiv : NROW / 4 = 8192 := by decide
    rw [hdiv]
    have hf := foldInPlace_word 2 16 8192 (fun i => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (r * NROW + i)))
      (by decide) (fun i hi => (hf_lt16 i (hN.symm ▸ hi)).trans (by decide))
    rw [← hN, show 16 * 2 ^ 2 = 64 by decide] at hf; rw [hf]
    have h8192 : (8192 : ℕ) = 2 ^ 13 := by decide
    rw [h8192, compactWithMasks_zero]
    rw [compactN_word (S := 64) (w := 16) (d := 13) (by decide) (by decide) (by decide) _ (fun j hj => by
      have hsum : (∑ u ∈ range (2 ^ 2), countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (r * NROW + (j * 2 ^ 2 + u)))) ≤
          ∑ _u ∈ range (2 ^ 2), 15 := Finset.sum_le_sum fun u hu => Nat.le_pred_of_lt (hf_lt16 _ (by
        rw [Finset.mem_range] at hu; unfold NROW; omega))
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum; omega)]
    rw [← h8192]
    exact word_congr fun j _ => by
      dsimp only [sh]
      rw [countQ1_sh1_eq_sum_fine hd1 hd2 hmono]
      exact Finset.sum_congr rfl fun u _ => congrArg (countQ sp.q BCUT (binF d) 1 (elemIdx sp c)) (by unfold NROW; ring)
  have hzero_above : ∀ i, lastF d < origF d + i → countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + i) = 0 := fun i hi => by
    unfold countQ; apply Finset.sum_eq_zero; intro t _
    rw [ite_eq_right]; rintro ⟨heq, _⟩
    have h1 : tindex (binF d) t = binF d (aval (t 0)) := by simp only [tindex, Fin.sum_univ_one]
    have h2 := binF_le_lastF (d := d) (aval_le (t 0))
    omega
  dsimp only [hs, buildFineH1Sh1]
  rw [List.getD_eq_getElem _ _ (by simp; exact hc), List.getElem_map, List.getElem_range]
  set frows := (mapFineRows d 16 c (repW 8 NROW 3) (repW 16 NROW 15) (mkExpandMasks 16 8 15 1) (mkExpandMasks 16 16 15 1) 0 rows).map
    (foldFineRowToSh1 (mkCompactMasks 64 16 8192 0 13))
  set padded := if d = 1 then frows else frows ++ [0]
  have hplen : padded.length = if d = 1 then 468 else 936 := by
    dsimp [padded, frows]; interval_cases d <;> simp [hmlen, nRowsF]
  have hptot : padded.length * (NROW / 4) = totalLenQ sh := by
    rw [hplen]; dsimp only [sh]; unfold totalLenQ rowLenQ coarseSh NROW; interval_cases d <;> decide
  have hcat := catTree_spec 16 (NROW / 4) padded
    (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s))
    (fun r hr => by
      by_cases hlt : r < nRowsF d
      · have hget : padded[r]'hr = foldFineRowToSh1 (mkCompactMasks 64 16 8192 0 13)
            ((mapFineRows d 16 c (repW 8 NROW 3) (repW 16 NROW 15) (mkExpandMasks 16 8 15 1) (mkExpandMasks 16 16 15 1) 0 rows).getD r 0) := by
          have hfl : frows.length = nRowsF d := by simp [frows, hmlen]
          dsimp only [padded]
          split_ifs with hd1_eq
          · simp only [frows, List.getElem_map]
            rw [List.getD_eq_getElem _ _ (by rw [hmlen]; exact hlt)]
          · rw [List.getElem_append_left (by rw [hfl]; exact hlt)]
            simp only [frows, List.getElem_map]
            rw [List.getD_eq_getElem _ _ (by rw [hmlen]; exact hlt)]
        rw [hget]; exact hrow_fold r hlt
      · have hd2_eq : d = 2 := by
          have : padded.length = if d = 1 then 468 else 936 := hplen
          unfold nRowsF at hlt; interval_cases d <;> simp at this hlt hr <;> omega
        subst hd2_eq
        have hr935 : r = 935 := by simp [nRowsF] at hlt; simp at hplen; omega
        have hfl : frows.length = 935 := by simp [frows, hmlen, nRowsF]
        have hget0 : padded[r]'hr = 0 := by
          dsimp only [padded]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          rw [List.getElem_append_right (by omega)]
          simp [hfl, hr935]
        rw [hget0]; symm; unfold word; apply Finset.sum_eq_zero; intro j hj
        have hcz : countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r * (NROW / 4) + j)) = 0 := by
          dsimp only [sh]
          rw [countQ1_sh1_eq_sum_fine (d := 2) (by decide) (by decide) hmono]
          apply Finset.sum_eq_zero; intro u _
          apply hzero_above
          have hlast : lastF 2 < origF 2 + 935 * 8192 * 4 := by
            unfold lastF last0 origF baseOrigin; decide
          have : 935 * 8192 * 4 ≤ (r * (NROW / 4) + j) * 4 + u := by
            rw [hr935, show NROW / 4 = 8192 by decide]; omega
          omega
        dsimp only; rw [hcz, zero_mul])
  refine ⟨by rw [hcat.2, hptot], fun s hs_lt => ?_⟩
  dsimp only [sh]
  rw [countQ1_sh1_eq_sum_fine hd1 hd2 hmono]
  have hsum : (∑ u ∈ range 4, countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (s * 4 + u))) ≤
      ∑ _u ∈ range 4, 15 := Finset.sum_le_sum fun u hu => by
    by_cases hin : s * 4 + u < nRowsF d * NROW
    · exact Nat.le_pred_of_lt (hlt16 c hc _ hin)
    · have hgt : lastF d < origF d + (s * 4 + u) := by
        have : lastF d < origF d + nRowsF d * NROW := by
          unfold lastF last0 origF nRowsF baseOrigin NROW; interval_cases d <;> decide
        omega
      rw [hzero_above _ hgt]; exact Nat.zero_le _
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  omega


theorem uTail_summarizeTailF (st0 k sh w Hk : ℕ) :
    uTail st0 sh w (summarizeTail st0 k sh w Hk) = summarizeLevel st0 k sh w Hk := by
  unfold summarizeTail summarizeLevel; split_ifs <;> rfl

theorem lookupTail_memF {st0 sh w k : ℕ} {rs : List (ℕ × List (List ℕ))} {out : List LevelSum}
    (h : lookupTail st0 sh w k (rs.map fun p => [p.1] :: p.2) = some out) :
    ∃ xs, (k, xs) ∈ rs ∧ out = xs.map (uTail st0 sh w) := by
  induction rs with
  | nil => simp [lookupTail] at h
  | cons p rest ih =>
    simp only [List.map_cons, lookupTail] at h
    split_ifs at h with hk
    · injection h with h'; subst hk; exact ⟨p.2, by simp, h'.symm⟩
    · obtain ⟨xs, hm, he⟩ := ih h; exact ⟨xs, List.mem_cons_of_mem _ hm, he⟩


theorem evalFineCoarse1567_sound {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hsv : SpecValid (fineSpec d))
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0))
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ 7 →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {packed : List (List (List ℕ))} (hp : packed = evalFineCoarse1567 d rows)
    {k : ℕ} (hsome : (lookupTail (fineSpec d).st0 (coarseSh d) 16 k packed).isSome = true) :
    LvlBatchOk (fineSpec d) k 16 ((lookupTail (fineSpec d).st0 (coarseSh d) 16 k packed).getD []) := by
  set sp := fineSpec d
  set sh := coarseSh d
  obtain ⟨hh1len, hh1get⟩ : (buildFineH1Sh1 d rows).length = sp.phi ∧
      ∀ c < sp.phi,
        (buildFineH1Sh1 d rows).getD c 0 = word (2 ^ 16) (totalLenQ sh)
          (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)) ∧
        ∀ s < totalLenQ sh, countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s) < 2 ^ 16 :=
    buildFineH1Sh1_sound hd1 hd2 hmono hlen hrows
  have hsh_le3 : sh ≤ 4 := by dsimp [sh]; unfold coarseSh; interval_cases d <;> decide
  have hks_bd : ∀ t ∈ ([5, 6, 7] : List ℕ), ∀ c < sp.phi, ∀ s < lenK sh t,
      countQ sp.q BCUT (MicroGrid.binQ sh) t (elemIdx sp c) (t * origQ sh + s) < 2 ^ 16 := by
    intro t ht c _ s hs
    have ht_cases : t = 5 ∨ t = 6 ∨ t = 7 := by simp at ht; exact ht
    have h1 := hub sp.q (elemIdx sp c) sh t hsh_le3 (by rcases ht_cases with rfl | rfl | rfl <;> decide)
      (by rcases ht_cases with rfl | rfl | rfl <;> decide) s hs
    have hub_le : ub sh t ≤ 16 := by
      dsimp [sh]; unfold coarseSh; rcases ht_cases with rfl | rfl | rfl <;> interval_cases d <;> decide
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) hub_le)
  have hchain := runModChain_sound hsv (sh := sh) (w := 16) hsh_le3
    (fun c hc => (hh1get c hc).1) hks_bd (summarizeTail sp.st0)
  have hev_mem : ∀ p ∈ evalModBatchH1 sp (buildFineH1Sh1 d rows) sh 16 [5, 6, 7] true (summarizeTail sp.st0),
      (p.1 = 1 ∨ p.1 ∈ ([5, 6, 7] : List ℕ)) ∧ p.2.length = sp.phi ∧ ∀ c < sp.phi,
        p.2.getD c (summarizeTail sp.st0 p.1 sh 16 0) =
          summarizeTail sp.st0 p.1 sh 16 (word (2 ^ 16) (lenK sh p.1)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp c) (p.1 * origQ sh + s))) ∧
        ∀ s < lenK sh p.1, countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp c) (p.1 * origQ sh + s) < 2 ^ 16 := by
    intro p hpm
    unfold evalModBatchH1 at hpm
    simp only [↓reduceIte, List.mem_cons] at hpm
    rcases hpm with rfl | hpm
    · refine ⟨Or.inl rfl, by simp [hh1len], fun c hc => ?_⟩
      refine ⟨?_, fun s hs => by
        have hlen1 : lenK sh 1 = totalLenQ sh := rfl
        rw [hlen1] at hs; simpa only [one_mul] using (hh1get c hc).2 s hs⟩
      rw [List.getD_eq_getElem _ _ (by simp [hh1len]; exact hc), List.getElem_map]
      have hg := (hh1get c hc).1
      rw [List.getD_eq_getElem _ _ (by omega)] at hg
      simpa only [lenK, ↓reduceIte, one_mul] using congrArg (summarizeTail sp.st0 1 sh 16) hg
    · obtain ⟨hpk, hpl, hpg⟩ := hchain p hpm
      exact ⟨Or.inr hpk, hpl, fun c hc => ⟨hpg c hc, hks_bd p.1 hpk c hc⟩⟩
  have hsh_eq : ∀ t, (t = 1 ∨ t ∈ ([5, 6, 7] : List ℕ)) → shOf sp t = sh := fun t ht => by
    have : t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by simp at ht; exact ht
    dsimp [sp, sh]; unfold fineSpec spec5F spec3F shOf coarseSh
    rcases this with rfl | rfl | rfl | rfl <;> interval_cases d <;> decide
  cases hl : lookupTail sp.st0 sh 16 k packed with
  | none => simp [hl] at hsome
  | some out =>
    simp only [Option.getD_some]
    rw [hp] at hl
    obtain ⟨xs, hmem, rfl⟩ := lookupTail_memF hl
    obtain ⟨hkind, hpl, hpg⟩ := hev_mem (k, xs) hmem
    have hsheq : shOf sp k = sh := hsh_eq k hkind
    refine ⟨by simp [hpl], by decide, by decide, fun c hc => ?_⟩
    obtain ⟨hg, hbd⟩ := hpg c hc
    rw [← hsheq] at hg hbd
    refine ⟨?_, hbd⟩
    rw [List.getD_eq_getElem _ _ (by simp [hpl]; exact hc), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by omega)] at hg
    rw [hg, ← hsheq, uTail_summarizeTailF]


set_option maxRecDepth 200000 in
end
end Fine35
end F260

namespace F260
namespace RowSieve
open Finset PackedWord HistSieve
noncomputable section

theorem mulPowStep_mul (s : ℕ) : ∀ k acc, mulPowStep s k acc = acc * mulPowStep s k 1
  | 0, acc => (mul_one acc).symm
  | k + 1, acc => by
    simp only [mulPowStep, Nat.shiftLeft_eq]
    rw [mulPowStep_mul (2 * s) k, mulPowStep_mul (2 * s) k (1 + 1 * 2 ^ s)]
    ring
theorem sum_range_two_mul (n : ℕ) (g : ℕ → ℕ) :
    ∑ t ∈ range (2 * n), g t = ∑ t ∈ range n, (g (2 * t) + g (2 * t + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

theorem mulPowStep_eq (s : ℕ) : ∀ k, mulPowStep s k 1 = ∑ t ∈ range (2 ^ k), 2 ^ (t * s)
  | 0 => by simp [mulPowStep]
  | k + 1 => by
    simp only [mulPowStep, Nat.shiftLeft_eq]
    rw [mulPowStep_mul, mulPowStep_eq (2 * s) k, one_mul, add_mul, one_mul, Finset.mul_sum,
      pow_succ', sum_range_two_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by rw [show t * (2 * s) = 2 * t * s by ring]
    · refine Finset.sum_congr rfl fun t _ => by
        rw [← pow_add, show s + t * (2 * s) = (2 * t + 1) * s by ring]

theorem word_flatten {w k1 k2 : ℕ} (f : ℕ → ℕ) :
    word (2 ^ (2 ^ k1 * w)) (2 ^ k2) (fun q => word (2 ^ w) (2 ^ k1) (fun r => f (q * 2 ^ k1 + r))) =
    word (2 ^ w) (2 ^ (k1 + k2)) f := by
  unfold word
  rw [show 2 ^ (k1 + k2) = 2 ^ k2 * 2 ^ k1 by rw [pow_add, mul_comm]]
  induction (2 ^ k2) with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 2; ring

theorem mulBlock_word {S w k n : ℕ} (hw : 0 < w) (hKS : 2 ^ k * w ≤ S) (hdiv : 2 ^ k ∣ n)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    (((word (2 ^ S) n f * mulPowStep (S - w) k 1) >>> ((2 ^ k - 1) * (S - w))) &&&
      repW (2 ^ k * S) (n / 2 ^ k) ((1 <<< (2 ^ k * w)) - 1)) =
    word (2 ^ (2 ^ k * S)) (n / 2 ^ k) (fun q => word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r))) := by
  set K := 2 ^ k with hK_def
  have hKpos : 0 < K := Nat.two_pow_pos k
  have hKw_le_S : K * w ≤ S := hKS
  have hw_le_S : w ≤ S := le_trans (Nat.le_mul_of_pos_left w hKpos) hKS
  have hSpos : 0 < S := lt_of_lt_of_le hw hw_le_S
  have hKSpos : 0 < K * S := Nat.mul_pos hKpos hSpos
  have hKw_lt_KS : 2 ^ (K * w) - 1 < 2 ^ (K * S) := by
    have h1 : 2 ^ (K * w) - 1 < 2 ^ (K * w) := Nat.sub_lt (Nat.two_pow_pos _) one_pos
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K hw_le_S))
  have hblock_lt : ∀ q < n / K, word (2 ^ w) K (fun r => f (q * K + r)) < 2 ^ (K * w) := fun q hq => by
    have hqK : q * K + K ≤ n := by
      obtain ⟨m, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left _ hKpos] at hq
      nlinarith
    have h1 := word_bound (2 ^ w) K (fun r => f (q * K + r)) (Nat.two_pow_pos w)
      (fun r hr => hf _ (by omega))
    rwa [← pow_mul, mul_comm w K] at h1
  have hblock_lt_KS : ∀ q < n / K, word (2 ^ w) K (fun r => f (q * K + r)) < 2 ^ (K * S) := fun q hq =>
    (hblock_lt q hq).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K hw_le_S))
  let c : ℕ → ℕ := fun m =>
    ∑ r ∈ range K, (if K - 1 - r ≤ m ∧ m + r < n + K - 1 then f (m + r + 1 - K) else 0) * 2 ^ (r * w)
  have hc_lt : ∀ m, c m < 2 ^ S := fun m => by
    have h1 : c m = word (2 ^ w) K (fun r => if K - 1 - r ≤ m ∧ m + r < n + K - 1 then f (m + r + 1 - K) else 0) := by
      unfold word; refine Finset.sum_congr rfl fun r _ => by rw [← pow_mul, mul_comm w r]
    have h2 : c m < (2 ^ w) ^ K := by
      rw [h1]; exact word_bound (2 ^ w) K _ (Nat.two_pow_pos w) (fun r hr => by
        split_ifs with h
        · exact hf _ (by omega)
        · exact Nat.two_pow_pos w)
    rw [← pow_mul, mul_comm w K] at h2
    exact h2.trans_le (Nat.pow_le_pow_right (by decide) hKw_le_S)
  have hprod : 2 ^ ((K - 1) * w) * (word (2 ^ S) n f * mulPowStep (S - w) k 1) =
      word (2 ^ S) (n + K - 1) c := by
    rw [mulPowStep_eq]
    unfold word
    dsimp only [c]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hRHS_comm : (∑ m ∈ range (n + K - 1), ∑ r ∈ range K,
        (if K - 1 - r ≤ m ∧ m + r < n + K - 1 then f (m + r + 1 - K) else 0) * 2 ^ (r * w) * (2 ^ S) ^ m) =
        ∑ t ∈ range K, ∑ m ∈ range (n + K - 1),
        (if K - 1 - (K - 1 - t) ≤ m ∧ m + (K - 1 - t) < n + K - 1 then f (m + (K - 1 - t) + 1 - K) else 0) *
          2 ^ ((K - 1 - t) * w) * (2 ^ S) ^ m := by
      rw [Finset.sum_comm]
      exact (Finset.sum_range_reflect (fun r => ∑ m ∈ range (n + K - 1),
        (if K - 1 - r ≤ m ∧ m + r < n + K - 1 then f (m + r + 1 - K) else 0) * 2 ^ (r * w) * (2 ^ S) ^ m) K).symm
    rw [hRHS_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htK : t < K := mem_range.mp ht
    have hinner : ∑ m ∈ range (n + K - 1),
        (if K - 1 - (K - 1 - t) ≤ m ∧ m + (K - 1 - t) < n + K - 1
          then f (m + (K - 1 - t) + 1 - K) else 0) * 2 ^ ((K - 1 - t) * w) * (2 ^ S) ^ m =
        ∑ i ∈ range n, f i * 2 ^ ((K - 1 - t) * w) * (2 ^ S) ^ (i + t) := by
      have hsub : ∀ m, (if K - 1 - (K - 1 - t) ≤ m ∧ m + (K - 1 - t) < n + K - 1
          then f (m + (K - 1 - t) + 1 - K) else 0) * 2 ^ ((K - 1 - t) * w) * (2 ^ S) ^ m =
          if t ≤ m ∧ m < t + n then f (m - t) * 2 ^ ((K - 1 - t) * w) * (2 ^ S) ^ m else 0 := fun m => by
        by_cases h : t ≤ m ∧ m < t + n
        · rw [ite_eq_left (by omega), ite_eq_left h, show m + (K - 1 - t) + 1 - K = m - t by omega]
        · rw [ite_eq_right (by omega), ite_eq_right h, zero_mul, zero_mul]
      simp_rw [hsub, ← Finset.sum_filter]
      symm
      refine Finset.sum_nbij' (fun i => i + t) (fun m => m - t)
        (fun i hi => by rw [mem_filter, mem_range]; rw [mem_range] at hi; omega)
        (fun m hm => by rw [mem_filter, mem_range] at hm; rw [mem_range]; omega)
        (fun i _ => by omega)
        (fun m hm => by rw [mem_filter] at hm; omega)
        (fun i _ => by rw [Nat.add_sub_cancel])
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : (K - 1) * w + (i * S + t * (S - w)) = (K - 1 - t) * w + (i + t) * S := by
      have h1 : t * (S - w) + t * w = t * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hw_le_S]
      have h2 : (K - 1 - t) * w + t * w = (K - 1) * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      nlinarith
    calc 2 ^ ((K - 1) * w) * (f i * (2 ^ S) ^ i * 2 ^ (t * (S - w)))
        = f i * 2 ^ ((K - 1) * w + (i * S + t * (S - w))) := by
          rw [pow_add, pow_add, ← pow_mul, mul_comm S i]; ring
      _ = f i * 2 ^ ((K - 1 - t) * w + (i + t) * S) := by rw [hexp]
      _ = f i * (2 ^ ((K - 1 - t) * w) * 2 ^ ((i + t) * S)) := by rw [pow_add]
      _ = f i * 2 ^ ((K - 1 - t) * w) * (2 ^ S) ^ (i + t) := by rw [← pow_mul, mul_comm S (i + t), mul_assoc]
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft]
  by_cases hp : p < (n / K) * (K * S)
  · set q := p / (K * S)
    set u := p % (K * S)
    have hq : q < n / K := (Nat.div_lt_iff_lt_mul hKSpos).2 (by simpa [mul_comm] using hp)
    have hu : u < K * S := Nat.mod_lt p hKSpos
    have hp_eq : K * S * q + u = p := Nat.div_add_mod p (K * S)
    rw [← hp_eq, repW_bit (K * S) (n / K) (2 ^ (K * w) - 1) q u hKSpos hKw_lt_KS hq hu,
      word_testBit hblock_lt_KS hq hu, Nat.testBit_two_pow_sub_one]
    by_cases huw : u < K * w
    · rw [decide_eq_true huw, Bool.and_true]
      have hshift : (word (2 ^ S) n f * mulPowStep (S - w) k 1).testBit ((K - 1) * (S - w) + (K * S * q + u)) =
          (2 ^ ((K - 1) * w) * (word (2 ^ S) n f * mulPowStep (S - w) k 1)).testBit
            ((K - 1) * w + ((K - 1) * (S - w) + (K * S * q + u))) := by
        rw [mul_comm (2 ^ ((K - 1) * w)), ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
          decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left]
      rw [hshift, hprod]
      have hidx : (K - 1) * w + ((K - 1) * (S - w) + (K * S * q + u)) =
          S * (q * K + (K - 1)) + u := by
        have h1 : (K - 1) * w + (K - 1) * (S - w) = (K - 1) * S := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hw_le_S]
        linarith
      have hqK_le : q * K + K ≤ n := by
        obtain ⟨m, rfl⟩ := hdiv
        rw [Nat.mul_div_cancel_left _ hKpos] at hq
        nlinarith
      have hm_lt : q * K + (K - 1) < n + K - 1 := by omega
      rw [hidx, word_testBit (fun m _ => hc_lt m) hm_lt (huw.trans_le hKw_le_S)]
      congr 1
      dsimp only [c]; unfold word
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrK : r < K := mem_range.mp hr
      rw [ite_eq_left (by omega), show q * K + (K - 1) + r + 1 - K = q * K + r by omega, ← pow_mul, mul_comm w r]
    · rw [decide_eq_false huw, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hblock_lt q hq).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · have hge : K * S * (n / K) ≤ p := by rw [mul_comm]; omega
    rw [repW_eq _ _ _ hKSpos, high_word _ (fun _ _ => hKw_lt_KS) hge, Bool.and_false,
      high_word _ hblock_lt_KS hge]

theorem dblOrShift_testBit (δ : ℕ) : ∀ k y p,
    (dblOrShift δ k y).testBit p = decide (∃ t < 2 ^ k, y.testBit (p + t * δ) = true)
  | 0, y, p => by
    simp only [dblOrShift, pow_zero, Nat.lt_one_iff, exists_eq_left, zero_mul, add_zero, Bool.decide_eq_true]
  | k + 1, y, p => by
    simp only [dblOrShift]
    rw [dblOrShift_testBit (2 * δ) k (y ||| (y >>> δ)) p]
    simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨t, ht, h | h⟩
      · exact ⟨2 * t, by rw [pow_succ']; omega, by rwa [show p + 2 * t * δ = p + t * (2 * δ) by ring]⟩
      · exact ⟨2 * t + 1, by rw [pow_succ']; omega, by rwa [show p + (2 * t + 1) * δ = δ + (p + t * (2 * δ)) by ring]⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨u / 2, by rw [pow_succ'] at hu; omega, ?_⟩
      by_cases he : u % 2 = 0
      · left; rwa [show p + u / 2 * (2 * δ) = p + u * δ by rw [show u / 2 * (2 * δ) = (2 * (u / 2)) * δ by ring, show 2 * (u / 2) = u by omega]]
      · right
        have hu2 : 2 * (u / 2) + 1 = u := by omega
        have heq : δ + (p + u / 2 * (2 * δ)) = p + u * δ := by
          calc δ + (p + u / 2 * (2 * δ)) = p + (2 * (u / 2) + 1) * δ := by ring
            _ = p + u * δ := by rw [hu2]
        rwa [heq]

theorem dblBlock_word {S w k n : ℕ} (hw : 0 < w) (hKS : 2 ^ k * w ≤ S) (hdiv : 2 ^ k ∣ n)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    (dblOrShift (S - w) k (word (2 ^ S) n f) &&&
      repW (2 ^ k * S) (n / 2 ^ k) ((1 <<< (2 ^ k * w)) - 1)) =
    word (2 ^ (2 ^ k * S)) (n / 2 ^ k) (fun q => word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r))) := by
  set K := 2 ^ k
  have hKpos : 0 < K := Nat.two_pow_pos k
  have hw_le_S : w ≤ S := le_trans (Nat.le_mul_of_pos_left w hKpos) hKS
  have hSpos : 0 < S := lt_of_lt_of_le hw hw_le_S
  have hKSpos : 0 < K * S := Nat.mul_pos hKpos hSpos
  have hKw_lt_KS : 2 ^ (K * w) - 1 < 2 ^ (K * S) := by
    have h1 : 2 ^ (K * w) - 1 < 2 ^ (K * w) := Nat.sub_lt (Nat.two_pow_pos _) one_pos
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K hw_le_S))
  have hfS : ∀ i < n, f i < 2 ^ S := fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hw_le_S)
  have hblock_lt : ∀ q < n / K, word (2 ^ w) K (fun r => f (q * K + r)) < 2 ^ (K * w) := fun q hq => by
    have hqK : q * K + K ≤ n := by
      obtain ⟨m, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left _ hKpos] at hq; nlinarith
    have h1 := word_bound (2 ^ w) K (fun r => f (q * K + r)) (Nat.two_pow_pos w) (fun r hr => hf _ (by omega))
    rwa [← pow_mul, mul_comm w K] at h1
  have hblock_lt_KS : ∀ q < n / K, word (2 ^ w) K (fun r => f (q * K + r)) < 2 ^ (K * S) := fun q hq =>
    (hblock_lt q hq).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K hw_le_S))
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.one_shiftLeft]
  by_cases hp : p < (n / K) * (K * S)
  · set q := p / (K * S)
    set u := p % (K * S)
    have hq : q < n / K := (Nat.div_lt_iff_lt_mul hKSpos).2 (by simpa [mul_comm] using hp)
    have hu : u < K * S := Nat.mod_lt p hKSpos
    have hp_eq : K * S * q + u = p := Nat.div_add_mod p (K * S)
    rw [← hp_eq, repW_bit (K * S) (n / K) (2 ^ (K * w) - 1) q u hKSpos hKw_lt_KS hq hu,
      word_testBit hblock_lt_KS hq hu, Nat.testBit_two_pow_sub_one]
    by_cases huw : u < K * w
    · rw [decide_eq_true huw, Bool.and_true, dblOrShift_testBit]
      set r := u / w
      set b := u % w
      have hr : r < K := (Nat.div_lt_iff_lt_mul hw).2 (by simpa [mul_comm] using huw)
      have hb : b < w := Nat.mod_lt u hw
      have hu_eq : w * r + b = u := Nat.div_add_mod u w
      have hqK_le : q * K + K ≤ n := by
        obtain ⟨m, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left _ hKpos] at hq; nlinarith
      rw [← hu_eq, word_testBit (fun r' hr' => hf _ (by omega)) hr hb]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, hbit⟩
        by_cases htr : t = r
        · subst htr
          have heq : K * S * q + (w * r + b) + r * (S - w) = S * (q * K + r) + b := by
            have h1 : r * (S - w) + r * w = r * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hw_le_S]
            linarith
          rw [heq, word_testBit hfS (by omega) (hb.trans_le hw_le_S)] at hbit
          exact hbit
        · exfalso
          by_cases hlt : t < r
          · have heq : K * S * q + (w * r + b) + t * (S - w) = S * (q * K + t) + (w * (r - t) + b) := by
              have h1 : t * (S - w) + t * w = t * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hw_le_S]
              have h2 : w * (r - t) + w * t = w * r := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              linarith
            have hrt_le : r - t + 1 ≤ K := by omega
            have hoff_lt : w * (r - t) + b < S := by
              have : w * (r - t + 1) ≤ w * K := Nat.mul_le_mul_left w hrt_le
              rw [mul_add, mul_one] at this; linarith
            have hoff_ge : w ≤ w * (r - t) + b := by
              have : w * 1 ≤ w * (r - t) := Nat.mul_le_mul_left w (by omega)
              linarith
            rw [heq, word_testBit hfS (by omega) hoff_lt,
              Nat.testBit_lt_two_pow ((hf _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hoff_ge))] at hbit
            exact Bool.false_ne_true hbit
          · have hgt : r < t := by omega
            have htK : t < K := ht
            have htr_le : t - r + 1 ≤ K := Nat.add_one_le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le t r) htK)
            have h3 : w * (t - r) + w ≤ S := by
              have : w * (t - r + 1) ≤ w * K := Nat.mul_le_mul_left w htr_le
              rw [mul_add, mul_one] at this; linarith
            have heq : K * S * q + (w * r + b) + t * (S - w) = S * (q * K + t - 1) + (S - w * (t - r) + b) := by
              have h1 : t * (S - w) + t * w = t * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hw_le_S]
              have h2 : w * (t - r) + w * r = w * t := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have h4 : S * (q * K + t - 1) + S = S * (q * K + t) := by
                have hpos : 1 ≤ q * K + t := Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hgt)) (Nat.le_add_left t (q * K))
                calc S * (q * K + t - 1) + S = S * (q * K + t - 1 + 1) := by ring
                  _ = S * (q * K + t) := by rw [Nat.sub_add_cancel hpos]
              have hle_wt : w * (t - r) ≤ S := by omega
              have h5 : S - w * (t - r) + w * (t - r) = S := Nat.sub_add_cancel hle_wt
              have hle_S : S * (q * K + t - 1) + S = S * (q * K) + S * t := by rw [h4, mul_add]
              have hKSq : K * S * q = S * (q * K) := by ring
              linarith
            have hwt_ge : w ≤ w * (t - r) := by
              have : w * 1 ≤ w * (t - r) := Nat.mul_le_mul_left w (by omega)
              omega
            have hoff_lt : S - w * (t - r) + b < S := by omega
            have hoff_ge : w ≤ S - w * (t - r) + b := by omega
            have hidx_lt : q * K + t - 1 < n := by omega
            rw [heq, word_testBit hfS hidx_lt hoff_lt,
              Nat.testBit_lt_two_pow ((hf _ hidx_lt).trans_le (Nat.pow_le_pow_right (by decide) hoff_ge))] at hbit
            exact Bool.false_ne_true hbit
      · intro hfb
        refine ⟨r, hr, ?_⟩
        have heq : K * S * q + (w * r + b) + r * (S - w) = S * (q * K + r) + b := by
          have h1 : r * (S - w) + r * w = r * S := by rw [← Nat.mul_add, Nat.sub_add_cancel hw_le_S]
          linarith
        rw [heq, word_testBit hfS (by omega) (hb.trans_le hw_le_S)]
        exact hfb
    · rw [decide_eq_false huw, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hblock_lt q hq).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · have hge : K * S * (n / K) ≤ p := by rw [mul_comm]; omega
    rw [repW_eq _ _ _ hKSpos, high_word _ (fun _ _ => hKw_lt_KS) hge, Bool.and_false,
      high_word _ hblock_lt_KS hge]


end
end RowSieve
end F260
