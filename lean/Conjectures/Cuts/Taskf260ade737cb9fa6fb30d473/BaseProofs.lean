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
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP12

open scoped BigOperators
noncomputable section

namespace F260
namespace RowSieve
open Finset PackedWord HistSieve
noncomputable section

theorem pop32V2Core_step (m55 m33 m0f m15 x h0 t0 b0 b10 res : ℕ)
    (hh : x - ((x >>> 1) &&& m55) = h0)
    (ht : (h0 &&& m33) + ((h0 >>> 2) &&& m33) = t0)
    (hb : (t0 + (t0 >>> 4)) &&& m0f = b0)
    (hb1 : b0 + (b0 >>> 8) = b10)
    (hres : (b10 + (b10 >>> 16)) &&& m15 = res) :
    pop32V2Core m55 m33 m0f m15 x = res := by
  unfold pop32V2Core; dsimp only; rw [hh, ht, hb, hb1, hres]
theorem word_shiftRight_one {W N : ℕ} (hW : 0 < W) (g : ℕ → ℕ) (hg : ∀ i < N, g i < 2 ^ W) :
    word (2 ^ W) N g >>> W = word (2 ^ W) N (fun i => if i + 1 < N then g (i + 1) else 0) := by
  simpa [one_mul] using word_shiftRight_lane hW g hg 1

theorem word_rechunk {w k M : ℕ} (hw : 0 < w) (hk : 0 < k) (g : ℕ → ℕ) (hg : ∀ i < k * M, g i < 2 ^ w) :
    word (2 ^ (k * w)) M (fun q => word (2 ^ w) k (fun r => g (q * k + r))) = word (2 ^ w) (k * M) g := by
  have hblk : ∀ q < M, word (2 ^ w) k (fun r => g (q * k + r)) < 2 ^ (k * w) := fun q hq => by
    have h1 := word_bound (2 ^ w) k (fun r => g (q * k + r)) (Nat.two_pow_pos w)
      (fun r hr => hg _ (by nlinarith))
    rwa [← pow_mul, mul_comm w k] at h1
  apply Nat.eq_of_testBit_eq; intro p
  by_cases hp : p < w * (k * M)
  · have hkw : 0 < k * w := Nat.mul_pos hk hw
    set q := p / (k * w); set u := p % (k * w)
    have hq : q < M := (Nat.div_lt_iff_lt_mul hkw).2 (by linarith)
    have hu : u < k * w := Nat.mod_lt p hkw
    set r := u / w; set b := u % w
    have hr : r < k := (Nat.div_lt_iff_lt_mul hw).2 (by linarith)
    have hb : b < w := Nat.mod_lt u hw
    have hp1 : k * w * q + u = p := Nat.div_add_mod p (k * w)
    have hu1 : w * r + b = u := Nat.div_add_mod u w
    rw [← hp1, word_testBit hblk hq hu, ← hu1, word_testBit (fun r' hr' => hg _ (by nlinarith)) hr hb]
    have hidx : k * w * q + (w * r + b) = w * (q * k + r) + b := by ring
    rw [hidx, word_testBit hg (by nlinarith) hb]
  · rw [high_word _ hblk (by linarith), high_word g hg (by omega)]

theorem ones128_mul_word (m : ℕ) : ones128 * m = W128 (fun _ => m) := by
  rw [ones128_eq]; unfold W128; rw [word_scale]; exact word_congr fun _ _ => one_mul m
theorem ones32_mul_word (m : ℕ) : ones32 * m = word (2 ^ 32) (4 * NROW) (fun _ => m) := by
  rw [ones32_eq, word_scale]; exact word_congr fun _ _ => one_mul m

theorem pop32Scalar_eq_nib_sum (v : ℕ) :
    let h := v - ((v >>> 1) &&& 0x55555555)
    let t := (h &&& 0x33333333) + ((h >>> 2) &&& 0x33333333)
    let nib (r : ℕ) := (t >>> (4 * r)) % (2 ^ 4)
    (∀ r < 8, nib r ≤ 6) ∧
    pop32Scalar v = nib 0 + nib 1 + nib 2 + nib 3 + nib 4 + nib 5 + nib 6 + nib 7 := by
  intro h t nib
  have ha_nib : ∀ (z k : ℕ), k < 8 → ((z &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) ≤ 3 := fun z k hk => by
    rw [← Nat.and_two_pow_sub_one_eq_mod _ 4, show 2 ^ 4 - 1 = 15 by decide]
    have hsh : ((z &&& 0x33333333) >>> (4 * k)) &&& 15 = (z >>> (4 * k)) &&& ((0x33333333 >>> (4 * k)) &&& 15) := by
      apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_assoc]
    have hm3 : (0x33333333 >>> (4 * k)) &&& 15 = 3 := by
      rw [Nat.shiftRight_eq_div_pow, show (15 : ℕ) = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      interval_cases k <;> norm_num
    rw [hsh, hm3]; exact Nat.and_le_right
  have hre : ∀ z : ℕ, z &&& 0x33333333 = word (2 ^ 4) 8 (fun k => ((z &&& 0x33333333) >>> (4 * k)) % (2 ^ 4)) := fun z => by
    have hlt : z &&& 0x33333333 < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
    have hmlt : ∀ k < 8, ((z &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) < 2 ^ 4 := fun _ _ => Nat.mod_lt _ (by decide)
    apply Nat.eq_of_testBit_eq; intro p
    by_cases hp : p < 32
    · have hp_eq : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
      rw [← hp_eq, word_testBit hmlt (by omega : p / 4 < 8) (Nat.mod_lt p (by decide)),
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (Nat.mod_lt p (by decide)), Bool.true_and]
    · rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        high_word _ hmlt (by omega)]
  have ht_w : t = word (2 ^ 4) 8 (fun k => ((h &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) + (((h >>> 2) &&& 0x33333333) >>> (4 * k)) % (2 ^ 4)) := by
    change (h &&& 0x33333333) + ((h >>> 2) &&& 0x33333333) = _
    conv_lhs => rw [hre h, hre (h >>> 2)]
    rw [word_add]
  have hsum_le6 : ∀ k < 8, ((h &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) + (((h >>> 2) &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) ≤ 6 :=
    fun k hk => by have := ha_nib h k hk; have := ha_nib (h >>> 2) k hk; omega
  have hnib_eq : ∀ k < 8, nib k = ((h &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) + (((h >>> 2) &&& 0x33333333) >>> (4 * k)) % (2 ^ 4) := fun k hk => by
    dsimp only [nib]; rw [ht_w]
    apply Nat.eq_of_testBit_eq; intro p
    by_cases hp : p < 4
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and, Nat.testBit_shiftRight,
        word_testBit (fun j hj => (hsum_le6 j hj).trans_lt (by decide : 6 < 2 ^ 4)) hk hp]
    · rw [Nat.testBit_mod_two_pow, decide_eq_false hp, Bool.false_and,
        Nat.testBit_lt_two_pow (((hsum_le6 k hk).trans_lt (by decide : 6 < 2 ^ 4)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hnib_le6 : ∀ k < 8, nib k ≤ 6 := fun k hk => by rw [hnib_eq k hk]; exact hsum_le6 k hk
  refine ⟨hnib_le6, ?_⟩
  have h0 := hnib_le6 0 (by decide); have h1 := hnib_le6 1 (by decide)
  have h2 := hnib_le6 2 (by decide); have h3 := hnib_le6 3 (by decide)
  have h4 := hnib_le6 4 (by decide); have h5 := hnib_le6 5 (by decide)
  have h6 := hnib_le6 6 (by decide); have h7 := hnib_le6 7 (by decide)
  have hand15 : ∀ u ≤ 6, u &&& 15 = u := fun u hu => by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
  have hm0f : (0x0f0f0f0f : ℕ) = word (2 ^ 4) 8 (fun k => if k % 2 = 0 then 15 else 0) := by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have ht_and_0f : t &&& 0x0f0f0f0f = nib 0 + 256 * nib 2 + 65536 * nib 4 + 16777216 * nib 6 := by
    rw [ht_w, word_congr fun k hk => (hnib_eq k hk).symm, hm0f,
      word_and _ _ (fun k hk => (hnib_le6 k hk).trans_lt (by decide)) (fun _ _ => by split_ifs <;> decide)]
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, Nat.and_zero, Nat.zero_mul, zero_add, add_zero]
    rw [hand15 _ h0, hand15 _ h2, hand15 _ h4, hand15 _ h6]; ring
  have ht_sh4_0f : (t >>> 4) &&& 0x0f0f0f0f = nib 1 + 256 * nib 3 + 65536 * nib 5 + 16777216 * nib 7 := by
    rw [ht_w, word_congr fun k hk => (hnib_eq k hk).symm,
      word_shiftRight_one (by decide) nib (fun k hk => (hnib_le6 k hk).trans_lt (by decide)), hm0f,
      word_and _ _ (fun k _ => by split_ifs with hk; exact (hnib_le6 _ hk).trans_lt (by decide); decide)
        (fun _ _ => by split_ifs <;> decide)]
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
      Nat.reduceLT, ↓reduceIte, Nat.and_zero, Nat.zero_mul, zero_add, add_zero]
    rw [hand15 _ h1, hand15 _ h3, hand15 _ h5, hand15 _ h7]; ring
  have hb_eq : (t &&& 0x0f0f0f0f) + ((t >>> 4) &&& 0x0f0f0f0f) =
      (nib 0 + nib 1) + 256 * (nib 2 + nib 3) + 65536 * (nib 4 + nib 5) + 16777216 * (nib 6 + nib 7) := by
    rw [ht_and_0f, ht_sh4_0f]; ring
  unfold pop32Scalar; dsimp only
  change (let b := (t &&& 0x0f0f0f0f) + ((t >>> 4) &&& 0x0f0f0f0f)
    let b1 := (b &&& 0x00ff00ff) + ((b >>> 8) &&& 0x00ff00ff)
    (b1 &&& 0x0000ffff) + ((b1 >>> 16) &&& 0x0000ffff)) = _
  dsimp only; rw [hb_eq]
  set c0 := nib 0 + nib 1; set c1 := nib 2 + nib 3; set c2 := nib 4 + nib 5; set c3 := nib 6 + nib 7
  have hc_lt : c0 < 256 ∧ c1 < 256 ∧ c2 < 256 ∧ c3 < 256 := by omega
  have hb_w : c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 = word (2 ^ 8) 4 (fun i => if i = 0 then c0 else if i = 1 then c1 else if i = 2 then c2 else c3) := by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, ↓reduceIte]; ring
  have hm_ff : (0x00ff00ff : ℕ) = word (2 ^ 8) 4 (fun i => if i % 2 = 0 then 255 else 0) := by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hb_and : (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) &&& 0x00ff00ff = c0 + 65536 * c2 := by
    rw [hb_w, hm_ff, word_and _ _ (fun i _ => by split_ifs <;> omega) (fun _ _ => by split_ifs <;> decide)]
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, Nat.and_zero, Nat.zero_mul, zero_add, add_zero]
    rw [show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow hc_lt.1,
      Nat.and_two_pow_sub_one_of_lt_two_pow hc_lt.2.2.1]; ring
  have hb_sh8 : ((c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) >>> 8) &&& 0x00ff00ff = c1 + 65536 * c3 := by
    rw [hb_w, word_shiftRight_one (by decide) _ (fun i _ => by split_ifs <;> omega),
      hm_ff, word_and _ _ (fun i _ => by split_ifs <;> omega) (fun _ _ => by split_ifs <;> decide)]
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
      Nat.reduceLT, ↓reduceIte, Nat.and_zero, Nat.zero_mul, zero_add, add_zero]
    rw [show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_of_lt_two_pow hc_lt.2.1,
      Nat.and_two_pow_sub_one_of_lt_two_pow hc_lt.2.2.2]; ring
  rw [hb_and, hb_sh8, show (c0 + 65536 * c2) + (c1 + 65536 * c3) = (c0 + c1) + 2 ^ 16 * (c2 + c3) by ring]
  rw [show (0x0000ffff : ℕ) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : c0 + c1 < 2 ^ 16),
    Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 16),
    Nat.div_eq_of_lt (by omega : c0 + c1 < 2 ^ 16), Nat.zero_add,
    Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : c2 + c3 < 2 ^ 16)]
  omega

theorem pop32V2_eq_gen (N : ℕ) {f : ℕ → ℕ} (hf : ∀ i < N, f i < 2 ^ 32) :
    pop32V2Core (word (2 ^ 32) N (fun _ => 0x55555555))
      (word (2 ^ 32) N (fun _ => 0x33333333))
      (word (2 ^ 32) N (fun _ => 0x0f0f0f0f))
      (word (2 ^ 32) N (fun _ => 15))
      (word (2 ^ 32) N f) =
      word (2 ^ 32) N (fun i => pop32Scalar (f i) &&& 15) := by
  have mask32 : ∀ (g : ℕ → ℕ) (m : ℕ), (∀ i < N, g i < 2 ^ 32) → m < 2 ^ 32 →
      word (2 ^ 32) N g &&& word (2 ^ 32) N (fun _ => m) = word (2 ^ 32) N (fun i => g i &&& m) := fun g m hg hm =>
    word_and _ _ hg (fun _ _ => hm)
  have shift_and32 : ∀ (g : ℕ → ℕ) (s m : ℕ), (∀ i < N, g i < 2 ^ 32) → m < 2 ^ 32 →
      s ≤ 32 → (m &&& (2 ^ (32 - s) - 1)) = m →
      (word (2 ^ 32) N g >>> s) &&& word (2 ^ 32) N (fun _ => m) = word (2 ^ 32) N (fun i => (g i >>> s) &&& m) := by
    intro g s m hg hm hs hfit
    apply Nat.eq_of_testBit_eq; intro t
    have hq : t = 32 * (t / 32) + t % 32 := (Nat.div_add_mod t 32).symm
    have hr : t % 32 < 32 := Nat.mod_lt t (by decide)
    have hres : ∀ i < N, (g i >>> s) &&& m < 2 ^ 32 := fun i _ => Nat.and_lt_two_pow _ hm
    rw [hq, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : t / 32 < N
    · rw [word_testBit (fun _ _ => hm) hi hr, word_testBit hres hi hr, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hmt : m.testBit (t % 32)
      · have hs_lt : t % 32 + s < 32 := by
          by_contra! hge
          have hbit := congrArg (fun z : ℕ => z.testBit (t % 32)) hfit
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
            decide_eq_false (by omega : ¬(t % 32 < 32 - s)), Bool.and_false] at hbit
          rw [hmt] at hbit; exact Bool.false_ne_true hbit
        rw [show s + (32 * (t / 32) + t % 32) = 32 * (t / 32) + (s + t % 32) by ring,
          word_testBit hg hi (by omega), hmt, Bool.and_true]
      · simp [hmt]
    · have hbig : 32 * N ≤ 32 * (t / 32) + t % 32 := le_trans (Nat.mul_le_mul_left 32 (by omega)) (Nat.le_add_right _ _)
      rw [high_word _ (fun _ _ => hm) hbig, high_word _ hres hbig, Bool.and_false]
  let h := fun i => f i - ((f i >>> 1) &&& 0x55555555)
  let t := fun i => (h i &&& 0x33333333) + ((h i >>> 2) &&& 0x33333333)
  have hh_le : ∀ i < N, (f i >>> 1) &&& 0x55555555 ≤ f i := fun i _ =>
    Nat.and_le_left.trans (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hh_lt : ∀ i < N, h i < 2 ^ 32 := fun i hi => (Nat.sub_le _ _).trans_lt (hf i hi)
  have ht_lt : ∀ i < N, t i < 2 ^ 32 := fun i _ => by
    have : h i &&& 0x33333333 ≤ 0x33333333 := Nat.and_le_right
    have : (h i >>> 2) &&& 0x33333333 ≤ 0x33333333 := Nat.and_le_right
    dsimp [t]; omega
  let nib : ℕ → ℕ := fun u => (t (u / 8) >>> (4 * (u % 8))) % (2 ^ 4)
  have hnib_le6 : ∀ u, nib u ≤ 6 := fun u => (pop32Scalar_eq_nib_sum (f (u / 8))).1 (u % 8) (Nat.mod_lt u (by decide))
  have ht_nib : word (2 ^ 32) N t = word (2 ^ 4) (8 * N) nib := by
    rw [← word_rechunk (w := 4) (k := 8) (M := N) (by decide) (by decide) nib (fun u _ => (hnib_le6 u).trans_lt (by decide : 6 < 2 ^ 4))]
    refine word_congr fun i hi => ?_
    apply Nat.eq_of_testBit_eq; intro p
    by_cases hp : p < 32
    · have hp_eq : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
      rw [← hp_eq, word_testBit (fun _ _ => (hnib_le6 _).trans_lt (by decide : 6 < 2 ^ 4)) (by omega : p / 4 < 8) (Nat.mod_lt p (by decide))]
      dsimp only [nib]
      rw [show (i * 8 + p / 4) / 8 = i by omega, show (i * 8 + p / 4) % 8 = p / 4 by omega,
        Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt p (by decide)), Bool.true_and, Nat.testBit_shiftRight]
    · rw [Nat.testBit_lt_two_pow ((ht_lt i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        high_word _ (fun _ _ => (hnib_le6 _).trans_lt (by decide : 6 < 2 ^ 4)) (by omega)]
  have hm0f_nib : word (2 ^ 32) N (fun _ => 0x0f0f0f0f) = word (2 ^ 4) (8 * N) (fun u => if u % 2 = 0 then 15 else 0) := by
    rw [← word_rechunk (w := 4) (k := 8) (M := N) (by decide) (by decide) _ (fun _ _ => by split_ifs <;> decide)]
    refine word_congr fun i _ => ?_
    have : word (2 ^ 4) 8 (fun r => if (i * 8 + r) % 2 = 0 then 15 else 0) = word (2 ^ 4) 8 (fun r => if r % 2 = 0 then 15 else 0) :=
      word_congr fun r _ => by rw [show (i * 8 + r) % 2 = r % 2 by omega]
    rw [this]; unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hm15_byte : word (2 ^ 32) N (fun _ => 15) = word (2 ^ 8) (4 * N) (fun q => if q % 4 = 0 then 15 else 0) := by
    rw [← word_rechunk (w := 8) (k := 4) (M := N) (by decide) (by decide) _ (fun _ _ => by split_ifs <;> decide)]
    refine word_congr fun i _ => ?_
    have : word (2 ^ 8) 4 (fun r => if (i * 4 + r) % 4 = 0 then 15 else 0) = word (2 ^ 8) 4 (fun r => if r % 4 = 0 then 15 else 0) :=
      word_congr fun r _ => by rw [show (i * 4 + r) % 4 = r % 4 by omega]
    rw [this]; unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  let bf : ℕ → ℕ := fun q => nib (2 * q) + nib (2 * q + 1)
  have hbf_le12 : ∀ q, bf q ≤ 12 := fun q => by dsimp only [bf]; have := hnib_le6 (2 * q); have := hnib_le6 (2 * q + 1); omega
  let b1f : ℕ → ℕ := fun q => bf q + if q + 1 < 4 * N then bf (q + 1) else 0
  have hb1f_le24 : ∀ q, b1f q ≤ 24 := fun q => by dsimp only [b1f]; have := hbf_le12 q; split_ifs; have := hbf_le12 (q + 1); omega; omega
  have hh_eq : word (2 ^ 32) N f - ((word (2 ^ 32) N f >>> 1) &&& word (2 ^ 32) N (fun _ => 0x55555555)) = word (2 ^ 32) N h := by
    rw [shift_and32 f 1 0x55555555 hf (by norm_num) (by decide) (Nat.and_two_pow_sub_one_of_lt_two_pow (by norm_num)),
      word_sub _ _ _ _ hh_le]
  have ht_eq : (word (2 ^ 32) N h &&& word (2 ^ 32) N (fun _ => 0x33333333)) +
      ((word (2 ^ 32) N h >>> 2) &&& word (2 ^ 32) N (fun _ => 0x33333333)) = word (2 ^ 32) N t := by
    rw [mask32 h 0x33333333 hh_lt (by norm_num),
      shift_and32 h 2 0x33333333 hh_lt (by norm_num) (by decide) (Nat.and_two_pow_sub_one_of_lt_two_pow (by norm_num)), word_add]
  have hb_step : (word (2 ^ 32) N t + (word (2 ^ 32) N t >>> 4)) &&& word (2 ^ 32) N (fun _ => 0x0f0f0f0f) = word (2 ^ 8) (4 * N) bf := by
    rw [ht_nib, word_shiftRight_one (by decide) nib (fun u _ => (hnib_le6 u).trans_lt (by decide : 6 < 2 ^ 4)),
      word_add, hm0f_nib, word_and _ _ (fun u _ => by have := hnib_le6 u; split_ifs; have := hnib_le6 (u + 1); omega; omega)
        (fun _ _ => by split_ifs <;> decide)]
    rw [show 8 * N = 2 * (4 * N) by ring, ← word_rechunk (w := 4) (k := 2) (M := 4 * N) (by decide) (by decide) _
      (fun u _ => Nat.and_lt_two_pow _ (by split_ifs <;> decide))]
    refine word_congr fun q hq => ?_
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, mul_one, pow_one,
      show (q * 2) % 2 = 0 by omega, show (q * 2 + 1) % 2 = 1 by omega, ↓reduceIte, Nat.one_ne_zero, Nat.and_zero, zero_mul, add_zero]
    rw [ite_eq_left (by omega : q * 2 + 1 < 2 * (4 * N)), show q * 2 = 2 * q by ring,
      show (15 : ℕ) = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_of_lt_two_pow (by have := hnib_le6 (2 * q); have := hnib_le6 (2 * q + 1); omega)]
  have hb1_step : word (2 ^ 8) (4 * N) bf + (word (2 ^ 8) (4 * N) bf >>> 8) = word (2 ^ 8) (4 * N) b1f := by
    rw [word_shiftRight_one (by decide) bf (fun q _ => (hbf_le12 q).trans_lt (by decide : 12 < 2 ^ 8)), word_add]
  have hb1f_lt : ∀ q < 4 * N, b1f q + (if q + 2 < 4 * N then b1f (q + 2) else 0) < 2 ^ 8 := fun q _ => by
    have := hb1f_le24 q; split_ifs; have := hb1f_le24 (q + 2); omega; omega
  have hfin : (word (2 ^ 8) (4 * N) b1f + (word (2 ^ 8) (4 * N) b1f >>> 16)) &&& word (2 ^ 32) N (fun _ => 15) =
      word (2 ^ 32) N (fun i => pop32Scalar (f i) &&& 15) := by
    have hsh16 : word (2 ^ 8) (4 * N) b1f >>> 16 = word (2 ^ 8) (4 * N) (fun q => if q + 2 < 4 * N then b1f (q + 2) else 0) :=
      word_shiftRight_lane (by decide) b1f (fun q _ => (hb1f_le24 q).trans_lt (by decide : 24 < 2 ^ 8)) 2
    rw [hsh16,
      word_add, hm15_byte, word_and _ _ hb1f_lt (fun _ _ => by split_ifs <;> decide)]
    rw [← word_rechunk (w := 8) (k := 4) (M := N) (by decide) (by decide) _
      (fun q _ => Nat.and_lt_two_pow _ (by split_ifs <;> decide))]
    refine word_congr fun i hi => ?_
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, mul_one,
      show (i * 4) % 4 = 0 by omega, show (i * 4 + 1) % 4 = 1 by omega, show (i * 4 + 2) % 4 = 2 by omega,
      show (i * 4 + 3) % 4 = 3 by omega, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff, Nat.and_zero, zero_mul, add_zero]
    rw [ite_eq_left (by omega : i * 4 + 2 < 4 * N)]
    dsimp only [b1f, bf]
    rw [ite_eq_left (by omega : i * 4 + 1 < 4 * N), ite_eq_left (by omega : i * 4 + 2 + 1 < 4 * N)]
    have hsum := (pop32Scalar_eq_nib_sum (f i)).2
    dsimp only [nib] at hsum ⊢
    have hn : ∀ r < 8, (t ((i * 8 + r) / 8) >>> (4 * ((i * 8 + r) % 8))) % (2 ^ 4) = (t i >>> (4 * r)) % (2 ^ 4) := fun r hr => by
      have hd : (i * 8 + r) / 8 = i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hr, Nat.zero_add]
      have hm : (i * 8 + r) % 8 = r := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [hd, hm]
    have h2 : 2 * (i * 4) = i * 8 + 0 ∧ 2 * (i * 4) + 1 = i * 8 + 1 ∧ 2 * (i * 4 + 1) = i * 8 + 2 ∧ 2 * (i * 4 + 1) + 1 = i * 8 + 3 ∧
        2 * (i * 4 + 2) = i * 8 + 4 ∧ 2 * (i * 4 + 2) + 1 = i * 8 + 5 ∧ 2 * (i * 4 + 2 + 1) = i * 8 + 6 ∧ 2 * (i * 4 + 2 + 1) + 1 = i * 8 + 7 :=
      ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    rw [h2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.1, h2.2.2.1, h2.2.1, h2.1,
      hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
      hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn 7 (by decide)]
    congr 1; rw [hsum]; ring
  exact pop32V2Core_step _ _ _ _ _ _ _ _ _ _ hh_eq ht_eq hb_step hb1_step hfin

theorem pop32F_eq {b : ℕ} {f : ℕ → ℕ} (hf : ∀ i < 4 * NROW, f i < 2 ^ 32) :
    pop32F (mkRowMasks b) (word (2 ^ 32) (4 * NROW) f) =
      word (2 ^ 32) (4 * NROW) (fun i => pop32Scalar (f i) &&& 15) := by
  have hm55 : (mkRowMasks b).m55 = word (2 ^ 32) (4 * NROW) (fun _ => 0x55555555) := ones32_mul_word 0x55555555
  have hm33 : (mkRowMasks b).m33 = word (2 ^ 32) (4 * NROW) (fun _ => 0x33333333) := ones32_mul_word 0x33333333
  have hm0f : (mkRowMasks b).m0f = word (2 ^ 32) (4 * NROW) (fun _ => 0x0f0f0f0f) := ones32_mul_word 0x0f0f0f0f
  have hm15 : (mkRowMasks b).m15_32 = word (2 ^ 32) (4 * NROW) (fun _ => 15) := ones32_mul_word 15
  unfold pop32F; rw [hm55, hm33, hm0f, hm15]
  exact pop32V2_eq_gen (4 * NROW) hf

theorem pack4_32to16_gen (M : ℕ) {v : ℕ → ℕ} (hv : ∀ j < 4 * M, v j < 16) :
    pack4Core (word (2 ^ 128) M (fun _ => 0xffff)) (word (2 ^ 32) (4 * M) v) =
      word (2 ^ 128) M (fun i => v (4 * i) + 16 * v (4 * i + 1) + 256 * v (4 * i + 2) + 4096 * v (4 * i + 3)) := by
  have h4r : ∀ r < 4,
      (4 ≤ 28 + r ∧ 28 + r < 32) ∧ (4 ≤ 24 + r ∧ 24 + r < 32) ∧ (4 ≤ 20 + r ∧ 20 + r < 32) ∧
      (4 ≤ 4 + r ∧ 4 + r < 32) ∧ (4 ≤ 8 + r ∧ 8 + r < 32) ∧ (4 ≤ 12 + r ∧ 12 + r < 32) := fun r hr => by omega
  have hv32 : ∀ j < 4 * M, v j < 2 ^ 32 := fun j hj => (hv j hj).trans (by decide)
  have hrhs_lt : ∀ i < M, v (4 * i) + 16 * v (4 * i + 1) + 256 * v (4 * i + 2) + 4096 * v (4 * i + 3) < 2 ^ 16 := fun i hi => by
    have h0 := hv (4 * i) (by omega); have h1 := hv (4 * i + 1) (by omega)
    have h2 := hv (4 * i + 2) (by omega); have h3 := hv (4 * i + 3) (by omega); omega
  have hrhs_128 : ∀ i < M, v (4 * i) + 16 * v (4 * i + 1) + 256 * v (4 * i + 2) + 4096 * v (4 * i + 3) < 2 ^ 128 :=
    fun i hi => (hrhs_lt i hi).trans (by decide : 2 ^ 16 < 2 ^ 128)
  have hffff_lt : ∀ _ : ℕ, (0xffff : ℕ) < 2 ^ 128 := fun _ => by decide
  unfold pack4Core
  set p := word (2 ^ 32) (4 * M) v
  set q1 := p ||| (p >>> 28)
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and]
  by_cases ht : t < 128 * M
  · set i := t / 128; set u := t % 128
    have hi : i < M := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [mul_comm] using ht)
    have hu : u < 128 := Nat.mod_lt t (by decide)
    have ht_eq : 128 * i + u = t := Nat.div_add_mod t 128
    rw [← ht_eq, word_testBit (fun _ _ => hffff_lt 0) hi hu, word_testBit hrhs_128 hi hu]
    by_cases hu16 : u < 16
    · have hmf : (0xffff : ℕ).testBit u = true := by
        rw [show (0xffff : ℕ) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hu16]
      rw [hmf, Bool.and_true]
      dsimp only [q1]; simp only [Nat.testBit_or, Nat.testBit_shiftRight]
      have hrhs_w : v (4 * i) + 16 * v (4 * i + 1) + 256 * v (4 * i + 2) + 4096 * v (4 * i + 3) =
          word (2 ^ 4) 4 (fun c => v (4 * i + c)) := by
        unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero]; ring
      rw [hrhs_w]
      set c := u / 4; set r := u % 4
      have hc : c < 4 := Nat.div_lt_of_lt_mul hu16
      have hr : r < 4 := Nat.mod_lt u (by decide)
      have hu_eq : 4 * c + r = u := Nat.div_add_mod u 4
      have h4i : ∀ c' < 4, 4 * i + c' < 4 * M := fun c' hc' => by
        have : 4 * i + 4 ≤ 4 * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hi
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc' _) this
      rw [← hu_eq, word_testBit (fun c' hc' => hv (4 * i + c') (h4i c' hc')) hc hr]
      have hhi_false : ∀ j < 4 * M, ∀ b, 4 ≤ b → b < 32 → p.testBit (32 * j + b) = false := fun j hj b hb1 hb2 => by
        rw [word_testBit hv32 hj hb2, Nat.testBit_lt_two_pow ((hv j hj).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb1))]
      have hhit : ∀ c' < 4, p.testBit (32 * (4 * i + c') + r) = (v (4 * i + c')).testBit r := fun c' hc' =>
        word_testBit hv32 (h4i c' hc') (hr.trans (by decide : 4 < 32))
      have hb := h4r r hr
      interval_cases c
      · rw [show 128 * i + (4 * 0 + r) = 32 * (4 * i + 0) + r by ring, hhit 0 (by decide),
          show 28 + (32 * (4 * i + 0) + r) = 32 * (4 * i + 0) + (28 + r) by ring, hhi_false _ (h4i 0 (by decide)) _ hb.1.1 hb.1.2,
          show 56 + (32 * (4 * i + 0) + r) = 32 * (4 * i + 1) + (24 + r) by ring, hhi_false _ (h4i 1 (by decide)) _ hb.2.1.1 hb.2.1.2,
          show 28 + (32 * (4 * i + 1) + (24 + r)) = 32 * (4 * i + 2) + (20 + r) by ring, hhi_false _ (h4i 2 (by decide)) _ hb.2.2.1.1 hb.2.2.1.2]
        simp
      · rw [show 128 * i + (4 * 1 + r) = 32 * (4 * i + 0) + (4 + r) by ring, hhi_false _ (h4i 0 (by decide)) _ hb.2.2.2.1.1 hb.2.2.2.1.2,
          show 28 + (32 * (4 * i + 0) + (4 + r)) = 32 * (4 * i + 1) + r by ring, hhit 1 (by decide),
          show 56 + (32 * (4 * i + 0) + (4 + r)) = 32 * (4 * i + 1) + (28 + r) by ring, hhi_false _ (h4i 1 (by decide)) _ hb.1.1 hb.1.2,
          show 28 + (32 * (4 * i + 1) + (28 + r)) = 32 * (4 * i + 2) + (24 + r) by ring, hhi_false _ (h4i 2 (by decide)) _ hb.2.1.1 hb.2.1.2]
        simp
      · rw [show 128 * i + (4 * 2 + r) = 32 * (4 * i + 0) + (8 + r) by ring, hhi_false _ (h4i 0 (by decide)) _ hb.2.2.2.2.1.1 hb.2.2.2.2.1.2,
          show 28 + (32 * (4 * i + 0) + (8 + r)) = 32 * (4 * i + 1) + (4 + r) by ring, hhi_false _ (h4i 1 (by decide)) _ hb.2.2.2.1.1 hb.2.2.2.1.2,
          show 56 + (32 * (4 * i + 0) + (8 + r)) = 32 * (4 * i + 2) + r by ring, hhit 2 (by decide),
          show 28 + (32 * (4 * i + 2) + r) = 32 * (4 * i + 2) + (28 + r) by ring, hhi_false _ (h4i 2 (by decide)) _ hb.1.1 hb.1.2]
        simp
      · rw [show 128 * i + (4 * 3 + r) = 32 * (4 * i + 0) + (12 + r) by ring, hhi_false _ (h4i 0 (by decide)) _ hb.2.2.2.2.2.1 hb.2.2.2.2.2.2,
          show 28 + (32 * (4 * i + 0) + (12 + r)) = 32 * (4 * i + 1) + (8 + r) by ring, hhi_false _ (h4i 1 (by decide)) _ hb.2.2.2.2.1.1 hb.2.2.2.2.1.2,
          show 56 + (32 * (4 * i + 0) + (12 + r)) = 32 * (4 * i + 2) + (4 + r) by ring, hhi_false _ (h4i 2 (by decide)) _ hb.2.2.2.1.1 hb.2.2.2.1.2,
          show 28 + (32 * (4 * i + 2) + (4 + r)) = 32 * (4 * i + 3) + r by ring, hhit 3 (by decide)]
        simp
    · have hmf : (0xffff : ℕ).testBit u = false := by
        rw [show (0xffff : ℕ) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_false hu16]
      rw [hmf, Bool.and_false, Nat.testBit_lt_two_pow ((hrhs_lt i hi).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hu16)))]
  · rw [high_word _ (fun _ _ => hffff_lt 0) (Nat.le_of_not_lt ht), Bool.and_false, high_word _ hrhs_128 (Nat.le_of_not_lt ht)]

theorem pack4_32to16 {v : ℕ → ℕ} (hv : ∀ j < 4 * NROW, v j < 16) :
    pack4Core (ones128 * 0xffff) (word (2 ^ 32) (4 * NROW) v) =
      W128 (fun i => v (4 * i) + 16 * v (4 * i + 1) + 256 * v (4 * i + 2) + 4096 * v (4 * i + 3)) := by
  have hm : ones128 * 0xffff = word (2 ^ 128) NROW (fun _ => 0xffff) := ones128_mul_word 0xffff
  unfold W128; rw [hm]; exact pack4_32to16_gen NROW hv

theorem repW_one {L v : ℕ} (hL : 0 < L) : repW L 1 v = v := by
  rw [repW_eq L 1 v hL]; unfold word; simp
theorem word_one {B : ℕ} (f : ℕ → ℕ) : word B 1 f = f 0 := by
  unfold word; simp

theorem mulBlock_step {S w k m : ℕ} (hw : 0 < w) (hKS : 2 ^ k * w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (k + m), f i < 2 ^ w) :
    (((word (2 ^ S) (2 ^ (k + m)) f * mulPowStep (S - w) k 1) >>> ((2 ^ k - 1) * (S - w))) &&&
      repW (2 ^ k * S) (2 ^ m) ((1 <<< (2 ^ k * w)) - 1)) =
    word (2 ^ (2 ^ k * S)) (2 ^ m) (fun q => word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r))) := by
  have hdiv : 2 ^ k ∣ 2 ^ (k + m) := ⟨2 ^ m, by rw [pow_add]⟩
  have hq : 2 ^ (k + m) / 2 ^ k = 2 ^ m := by rw [pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  simpa only [hq] using mulBlock_word hw hKS hdiv f hf

theorem dblBlock_step {S w k m : ℕ} (hw : 0 < w) (hKS : 2 ^ k * w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (k + m), f i < 2 ^ w) :
    (dblOrShift (S - w) k (word (2 ^ S) (2 ^ (k + m)) f) &&&
      repW (2 ^ k * S) (2 ^ m) ((1 <<< (2 ^ k * w)) - 1)) =
    word (2 ^ (2 ^ k * S)) (2 ^ m) (fun q => word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r))) := by
  have hdiv : 2 ^ k ∣ 2 ^ (k + m) := ⟨2 ^ m, by rw [pow_add]⟩
  have hq : 2 ^ (k + m) / 2 ^ k = 2 ^ m := by rw [pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  simpa only [hq] using dblBlock_word hw hKS hdiv f hf

theorem dblBlock_last {S w k : ℕ} (hw : 0 < w) (hKS : 2 ^ k * w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ k, f i < 2 ^ w) :
    (dblOrShift (S - w) k (word (2 ^ S) (2 ^ k) f) &&& ((1 <<< (2 ^ k * w)) - 1)) =
    word (2 ^ w) (2 ^ k) f := by
  have hSpos : 0 < S := lt_of_lt_of_le hw (le_trans (Nat.le_mul_of_pos_left w (Nat.two_pow_pos k)) hKS)
  have h1 := dblBlock_step (m := 0) hw hKS f (by simpa using hf)
  simp only [Nat.add_zero, pow_zero, repW_one (Nat.mul_pos (Nat.two_pow_pos k) hSpos), word_one, zero_mul, zero_add] at h1
  exact h1
theorem word_block_lt {w k m : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 2 ^ (k + m), f i < 2 ^ w) :
    ∀ q < 2 ^ m, word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r)) < 2 ^ (2 ^ k * w) := fun q hq => by
  have h1 := word_bound (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r)) (Nat.two_pow_pos w)
    (fun r hr => hf _ (by rw [pow_add, mul_comm (2 ^ k)]; nlinarith))
  rwa [← pow_mul, mul_comm w (2 ^ k)] at h1

theorem compactBlocks_mkCB : ∀ (spec : List (ℕ × Bool)) (S w d : ℕ) (f : ℕ → ℕ),
    0 < w → w ≤ S →
    (∀ i < 2 ^ d, f i < 2 ^ w) →
    (∀ p ∈ spec, 2 ^ p.1 * w ≤ S) →
    (spec.map Prod.fst).sum = d →
    compactBlocks (mkCB S w d spec) (word (2 ^ S) (2 ^ d) f) = word (2 ^ w) (2 ^ d) f
  | [], S, w, d, f, _, _, _, _, hsum => by
    simp only [List.map_nil, List.sum_nil] at hsum
    subst hsum; simp [mkCB, compactBlocks, word]
  | (k, useMul) :: rest, S, w, d, f, hw, hS, hf, hrat, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hkd : k ≤ d := by omega
    set m := d - k
    have hd_eq : d = k + m := by omega
    have hKS : 2 ^ k * w ≤ S := hrat (k, useMul) (by simp)
    have hKpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hSpos : 0 < S := lt_of_lt_of_le hw hS
    unfold mkCB mkCBStep compactBlocks; dsimp only
    rw [Nat.one_shiftLeft d, Nat.one_shiftLeft k]
    have hstep : ((if (if useMul = true then mulPowStep (S - w) k 1 else 0) = 0
          then dblOrShift (S - w) k (word (2 ^ S) (2 ^ d) f)
          else (word (2 ^ S) (2 ^ d) f * (if useMul = true then mulPowStep (S - w) k 1 else 0)) >>>
            (if useMul = true then (2 ^ k - 1) * (S - w) else 0)) &&&
        (if 2 ^ d = 2 ^ k then (1 <<< (2 ^ k * w)) - 1 else repW (2 ^ k * S) (2 ^ d / 2 ^ k) ((1 <<< (2 ^ k * w)) - 1))) =
        word (2 ^ (2 ^ k * S)) (2 ^ m) (fun q => word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r))) := by
      have houtM : (if 2 ^ d = 2 ^ k then (1 <<< (2 ^ k * w)) - 1
          else repW (2 ^ k * S) (2 ^ d / 2 ^ k) ((1 <<< (2 ^ k * w)) - 1)) =
          repW (2 ^ k * S) (2 ^ m) ((1 <<< (2 ^ k * w)) - 1) := by
        have hdiv : 2 ^ d / 2 ^ k = 2 ^ m := by rw [hd_eq, pow_add, Nat.mul_div_cancel_left _ hKpos]
        split_ifs with heq
        · have hm0 : m = 0 := by
            have := Nat.pow_right_injective (by decide : 1 < 2) heq; omega
          rw [hm0, pow_zero, repW_one (Nat.mul_pos hKpos hSpos)]
        · rw [hdiv]
      rw [houtM]
      cases useMul
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hd_eq] at hf ⊢
        exact dblBlock_step hw hKS f hf
      · simp only [↓reduceIte]
        have hm0 : mulPowStep (S - w) k 1 ≠ 0 := by
          rw [mulPowStep_eq]; exact ne_of_gt (Finset.sum_pos (fun _ _ => Nat.two_pow_pos _) ⟨0, mem_range.mpr hKpos⟩)
        rw [ite_eq_right hm0]
        rw [hd_eq] at hf ⊢
        exact mulBlock_step hw hKS f hf
    rw [hstep]
    have hf' := word_block_lt (w := w) (k := k) (m := m) f (hd_eq ▸ hf)
    have hrec := compactBlocks_mkCB rest (2 ^ k * S) (2 ^ k * w) m
      (fun q => word (2 ^ w) (2 ^ k) (fun r => f (q * 2 ^ k + r)))
      (Nat.mul_pos hKpos hw) (Nat.mul_le_mul_left (2 ^ k) hS) hf'
      (fun p hp => by
        have hp' := hrat p (by simp [hp])
        calc 2 ^ p.1 * (2 ^ k * w) = 2 ^ k * (2 ^ p.1 * w) := by ring
          _ ≤ 2 ^ k * S := Nat.mul_le_mul_left (2 ^ k) hp')
      (by omega)
    rw [hrec, word_flatten, ← hd_eq]

theorem pack_nib1_fast {S M : ℕ} (hS : 16 ≤ S) {f : ℕ → ℕ} (hf : ∀ i < M, f i < 2 ^ 16)
    (hbad : (word (2 ^ S) M f &&& nibBad S M 1) = 0) :
    let y := word (2 ^ S) M f
    let y1 := y ||| (y >>> 3)
    (y1 ||| (y1 >>> 6)) &&& repW S M 15 =
      ((y &&& repW S M 1) ||| (((y >>> 4) &&& repW S M 1) <<< 1) |||
       (((y >>> 8) &&& repW S M 1) <<< 2) ||| (((y >>> 12) &&& repW S M 1) <<< 3)) := by
  intro y y1
  have hSpos : 0 < S := by omega
  have hfS : ∀ i < M, f i < 2 ^ S := fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hm15_lt : (15 : ℕ) < 2 ^ S := lt_of_lt_of_le (by decide : 15 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)
  have hm1_lt : (1 : ℕ) < 2 ^ S := lt_of_lt_of_le (by decide : 1 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)
  have hzero_bit : ∀ i < M, ∀ u < S, u ≠ 0 → u ≠ 4 → u ≠ 8 → u ≠ 12 → (f i).testBit u = false := by
    intro i hi u hu h0 h4 h8 h12
    by_cases hu16 : u < 16
    · have hb := congrArg (fun z : ℕ => z.testBit (S * i + u)) hbad
      rw [Nat.testBit_and, Nat.zero_testBit, word_testBit hfS hi hu] at hb
      unfold nibBad at hb; simp only [↓reduceIte] at hb
      rw [repW_bit S M 0xeeee i u hSpos (lt_of_lt_of_le (by decide : 0xeeee < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)) hi hu] at hb
      have hbadu : (0xeeee : ℕ).testBit u = true := by interval_cases u <;> first | contradiction | decide
      rw [hbadu, Bool.and_true] at hb; exact hb
    · exact Nat.testBit_lt_two_pow ((hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < S * M
  · set i := t / S; set u := t % S
    have hi : i < M := (Nat.div_lt_iff_lt_mul hSpos).2 (by simpa [mul_comm] using ht)
    have hu : u < S := Nat.mod_lt t hSpos
    have ht_eq : S * i + u = t := Nat.div_add_mod t S
    have hsh_zero : ∀ k ≤ 3, u < k →
        (decide (k ≤ S * i + u) && ((y >>> (4 * k)).testBit (S * i + u - k) && (repW S M 1).testBit (S * i + u - k))) = false := fun k hk huk => by
      by_cases hle : k ≤ S * i + u
      · have hi1 : 1 ≤ i := by nlinarith
        have hsub : S * i + u - k = S * (i - 1) + (S + u - k) := by
          have : S * (i - 1) + S = S * i := by calc S * (i - 1) + S = S * (i - 1 + 1) := by ring
            _ = S * i := by rw [Nat.sub_add_cancel hi1]
          omega
        rw [decide_eq_true hle, Bool.true_and, hsub, repW_bit S M 1 (i - 1) (S + u - k) hSpos hm1_lt (by omega) (by omega),
          Nat.testBit_lt_two_pow ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
      · rw [decide_eq_false hle, Bool.false_and]
    rw [← ht_eq]
    simp only [y1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      repW_bit S M 15 i u hSpos hm15_lt hi hu, repW_bit S M 1 i u hSpos hm1_lt hi hu]
    by_cases hu4 : u < 4
    · interval_cases u
      · -- u = 0
        have h1z := hsh_zero 1 (by decide) (by decide)
        have h2z := hsh_zero 2 (by decide) (by decide)
        have h3z := hsh_zero 3 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h1z h2z h3z
        rw [show (15 : ℕ).testBit 0 = true by decide, show (1 : ℕ).testBit 0 = true by decide,
          Bool.and_true, Bool.and_true, h1z, h2z, h3z, Bool.or_false, Bool.or_false, Bool.or_false]
        simp only [show 3 + (S * i + 0) = S * i + 3 by omega, show 6 + (S * i + 0) = S * i + 6 by omega,
          show 3 + (S * i + 6) = S * i + 9 by omega, y]
        rw [word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          hzero_bit i hi 3 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 6 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 9 (by omega) (by decide) (by decide) (by decide) (by decide)]
        simp
      · -- u = 1
        have h2z := hsh_zero 2 (by decide) (by decide)
        have h3z := hsh_zero 3 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h2z h3z
        rw [show (15 : ℕ).testBit 1 = true by decide, show (1 : ℕ).testBit 1 = false by decide,
          Bool.and_true, Bool.and_false, Bool.false_or, h2z, h3z, Bool.or_false, Bool.or_false,
          decide_eq_true (by omega : 1 ≤ S * i + 1), Bool.true_and,
          show S * i + 1 - 1 = S * i + 0 by omega, repW_bit S M 1 i 0 hSpos hm1_lt hi (by omega),
          show (1 : ℕ).testBit 0 = true by decide, Bool.and_true,
          show 4 + (S * i + 0) = S * i + 4 by omega, show 3 + (S * i + 1) = S * i + 4 by omega,
          show 6 + (S * i + 1) = S * i + 7 by omega, show 3 + (S * i + 7) = S * i + 10 by omega]
        dsimp only [y]
        rw [word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          hzero_bit i hi 1 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 7 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 10 (by omega) (by decide) (by decide) (by decide) (by decide)]
        simp
      · -- u = 2
        have h3z := hsh_zero 3 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h3z
        rw [show (15 : ℕ).testBit 2 = true by decide, show (1 : ℕ).testBit 2 = false by decide,
          Bool.and_true, Bool.and_false, Bool.false_or, h3z, Bool.or_false,
          decide_eq_true (by omega : 1 ≤ S * i + 2), decide_eq_true (by omega : 2 ≤ S * i + 2),
          Bool.true_and, Bool.true_and,
          show S * i + 2 - 1 = S * i + 1 by omega, show S * i + 2 - 2 = S * i + 0 by omega,
          repW_bit S M 1 i 1 hSpos hm1_lt hi (by omega), repW_bit S M 1 i 0 hSpos hm1_lt hi (by omega),
          show (1 : ℕ).testBit 1 = false by decide, show (1 : ℕ).testBit 0 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_true,
          show 8 + (S * i + 0) = S * i + 8 by omega, show 3 + (S * i + 2) = S * i + 5 by omega,
          show 6 + (S * i + 2) = S * i + 8 by omega, show 3 + (S * i + 8) = S * i + 11 by omega]
        dsimp only [y]
        rw [word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          hzero_bit i hi 2 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 5 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 11 (by omega) (by decide) (by decide) (by decide) (by decide)]
        simp
      · -- u = 3
        rw [show (15 : ℕ).testBit 3 = true by decide, show (1 : ℕ).testBit 3 = false by decide,
          Bool.and_true, Bool.and_false, Bool.false_or,
          decide_eq_true (by omega : 1 ≤ S * i + 3), decide_eq_true (by omega : 2 ≤ S * i + 3),
          decide_eq_true (by omega : 3 ≤ S * i + 3), Bool.true_and, Bool.true_and, Bool.true_and,
          show S * i + 3 - 1 = S * i + 2 by omega, show S * i + 3 - 2 = S * i + 1 by omega,
          show S * i + 3 - 3 = S * i + 0 by omega,
          repW_bit S M 1 i 2 hSpos hm1_lt hi (by omega), repW_bit S M 1 i 1 hSpos hm1_lt hi (by omega),
          repW_bit S M 1 i 0 hSpos hm1_lt hi (by omega),
          show (1 : ℕ).testBit 2 = false by decide, show (1 : ℕ).testBit 1 = false by decide,
          show (1 : ℕ).testBit 0 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_false, Bool.false_or, Bool.and_true,
          show 12 + (S * i + 0) = S * i + 12 by omega, show 3 + (S * i + 3) = S * i + 6 by omega,
          show 6 + (S * i + 3) = S * i + 9 by omega, show 3 + (S * i + 9) = S * i + 12 by omega]
        dsimp only [y]
        rw [word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          word_testBit hfS hi (by omega), word_testBit hfS hi (by omega),
          hzero_bit i hi 3 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 6 (by omega) (by decide) (by decide) (by decide) (by decide),
          hzero_bit i hi 9 (by omega) (by decide) (by decide) (by decide) (by decide)]
        simp
    · have hm15 : (15 : ℕ).testBit u = false := Nat.testBit_lt_two_pow ((by decide : 15 < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hm1u : ∀ k ≤ 3, (1 : ℕ).testBit (u - k) = false := fun k hk =>
        Nat.testBit_lt_two_pow ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hm1u0 : (1 : ℕ).testBit u = false := by simpa using hm1u 0 (by decide)
      have hsub : ∀ k ≤ 3, S * i + u - k = S * i + (u - k) := fun k hk => by omega
      rw [hm15, Bool.and_false, hm1u0, Bool.and_false, Bool.false_or,
        decide_eq_true (by omega : 1 ≤ S * i + u), decide_eq_true (by omega : 2 ≤ S * i + u),
        decide_eq_true (by omega : 3 ≤ S * i + u), Bool.true_and, Bool.true_and, Bool.true_and,
        hsub 1 (by decide), hsub 2 (by decide), hsub 3 (by decide),
        repW_bit S M 1 i (u - 1) hSpos hm1_lt hi (by omega),
        repW_bit S M 1 i (u - 2) hSpos hm1_lt hi (by omega),
        repW_bit S M 1 i (u - 3) hSpos hm1_lt hi (by omega),
        hm1u 1 (by decide), hm1u 2 (by decide), hm1u 3 (by decide)]
      simp
  · have hge : S * M ≤ t := by omega
    rw [Nat.testBit_and, repW_eq S M 15 hSpos, high_word _ (fun _ _ => hm15_lt) hge, Bool.and_false]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, repW_eq S M 1 hSpos]
    have hhi : ∀ k ≤ 3, (k ≤ t → (word (2 ^ S) M (fun _ => 1)).testBit (t - k) = false) := fun k hk hkt => by
      by_cases hlt : t - k < S * M
      · set i := (t - k) / S; set u := (t - k) % S
        have hi : i < M := (Nat.div_lt_iff_lt_mul hSpos).2 (by simpa [mul_comm] using hlt)
        have hu : u < S := Nat.mod_lt (t - k) hSpos
        have hu_ge : S - 3 ≤ u := by
          have h1 : S * i + u = t - k := Nat.div_add_mod (t - k) S
          have h2 : S * (i + 1) ≤ S * M := Nat.mul_le_mul_left S (by omega)
          have h3 : S * (i + 1) = S * i + S := by ring
          omega
        rw [← Nat.div_add_mod (t - k) S, word_testBit (fun _ _ => hm1_lt) hi hu,
          Nat.testBit_lt_two_pow ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      · exact high_word _ (fun _ _ => hm1_lt) (by omega)
    rw [high_word _ (fun _ _ => hm1_lt) hge, Bool.and_false, Bool.false_or]
    have c1 : (decide (1 ≤ t) && ((y >>> 4).testBit (t - 1) && (word (2 ^ S) M (fun _ => 1)).testBit (t - 1))) = false := by
      by_cases h : 1 ≤ t
      · simp only [h, decide_true, hhi 1 (by decide) h, Bool.and_false, Bool.true_and]
      · simp only [h, decide_false, Bool.false_and]
    have c2 : (decide (2 ≤ t) && ((y >>> 8).testBit (t - 2) && (word (2 ^ S) M (fun _ => 1)).testBit (t - 2))) = false := by
      by_cases h : 2 ≤ t
      · simp only [h, decide_true, hhi 2 (by decide) h, Bool.and_false, Bool.true_and]
      · simp only [h, decide_false, Bool.false_and]
    have c3 : (decide (3 ≤ t) && ((y >>> 12).testBit (t - 3) && (word (2 ^ S) M (fun _ => 1)).testBit (t - 3))) = false := by
      by_cases h : 3 ≤ t
      · simp only [h, decide_true, hhi 3 (by decide) h, Bool.and_false, Bool.true_and]
      · simp only [h, decide_false, Bool.false_and]
    rw [c1, c2, c3]; rfl


theorem pack_nib2_fast {S M : ℕ} (hS : 16 ≤ S) {f : ℕ → ℕ} (hf : ∀ i < M, f i < 2 ^ 16)
    (hbad : (word (2 ^ S) M f &&& nibBad S M 2) = 0) :
    let y := word (2 ^ S) M f
    let y1 := (y ||| (y >>> 2)) &&& repW S M 0x0f0f
    (y1 ||| (y1 >>> 4)) &&& repW S M 0xff =
      ((y &&& repW S M 3) ||| (((y >>> 4) &&& repW S M 3) <<< 2) |||
       (((y >>> 8) &&& repW S M 3) <<< 4) ||| (((y >>> 12) &&& repW S M 3) <<< 6)) := by
  intro y y1
  have hSpos : 0 < S := by omega
  have hfS : ∀ i < M, f i < 2 ^ S := fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hmff : (0xff : ℕ) < 2 ^ S := lt_of_lt_of_le (by decide : 0xff < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)
  have hm0f : (0x0f0f : ℕ) < 2 ^ S := lt_of_lt_of_le (by decide : 0x0f0f < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)
  have hm3 : (3 : ℕ) < 2 ^ S := lt_of_lt_of_le (by decide : 3 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)
  have hzero_bit : ∀ i < M, ∀ u < S, u ≠ 0 → u ≠ 1 → u ≠ 4 → u ≠ 5 → u ≠ 8 → u ≠ 9 → u ≠ 12 → u ≠ 13 → (f i).testBit u = false := by
    intro i hi u hu h0 h1 h4 h5 h8 h9 h12 h13
    by_cases hu16 : u < 16
    · have hb := congrArg (fun z : ℕ => z.testBit (S * i + u)) hbad
      rw [Nat.testBit_and, Nat.zero_testBit, word_testBit hfS hi hu] at hb
      unfold nibBad at hb; simp only [show ¬(2 = 1) by decide, ↓reduceIte] at hb
      rw [repW_bit S M 0xcccc i u hSpos (lt_of_lt_of_le (by decide : 0xcccc < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hS)) hi hu] at hb
      have hbadu : (0xcccc : ℕ).testBit u = true := by interval_cases u <;> first | contradiction | decide
      rw [hbadu, Bool.and_true] at hb; exact hb
    · exact Nat.testBit_lt_two_pow ((hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hy1_bit : ∀ i < M, ∀ u < S, u + 2 < S → y1.testBit (S * i + u) =
      (((f i).testBit u || (f i).testBit (u + 2)) && (0x0f0f : ℕ).testBit u) := by
    intro i hi u hu hu2
    simp only [y1, y, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
      repW_bit S M 0x0f0f i u hSpos hm0f hi hu, word_testBit hfS hi hu,
      show 2 + (S * i + u) = S * i + (u + 2) by omega, word_testBit hfS hi hu2]
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < S * M
  · set i := t / S; set u := t % S
    have hi : i < M := (Nat.div_lt_iff_lt_mul hSpos).2 (by simpa [mul_comm] using ht)
    have hu : u < S := Nat.mod_lt t hSpos
    have ht_eq : S * i + u = t := Nat.div_add_mod t S
    have hsh_zero : ∀ k ≤ 6, u < k →
        (decide (k ≤ S * i + u) && ((y >>> (2 * k)).testBit (S * i + u - k) && (repW S M 3).testBit (S * i + u - k))) = false := fun k hk huk => by
      by_cases hle : k ≤ S * i + u
      · have hi1 : 1 ≤ i := by nlinarith
        have hsub : S * i + u - k = S * (i - 1) + (S + u - k) := by
          have : S * (i - 1) + S = S * i := by calc S * (i - 1) + S = S * (i - 1 + 1) := by ring
            _ = S * i := by rw [Nat.sub_add_cancel hi1]
          omega
        rw [decide_eq_true hle, Bool.true_and, hsub, repW_bit S M 3 (i - 1) (S + u - k) hSpos hm3 (by omega) (by omega),
          Nat.testBit_lt_two_pow ((by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
      · rw [decide_eq_false hle, Bool.false_and]
    rw [← ht_eq]
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      repW_bit S M 0xff i u hSpos hmff hi hu, repW_bit S M 3 i u hSpos hm3 hi hu]
    by_cases hu8 : u < 8
    · have hmff_t : (0xff : ℕ).testBit u = true := by interval_cases u <;> decide
      rw [hmff_t, Bool.and_true]
      rw [hy1_bit i hi u hu (by omega), show 4 + (S * i + u) = S * i + (u + 4) by omega, hy1_bit i hi (u + 4) (by omega) (by omega)]
      interval_cases u
      · have h2z := hsh_zero 2 (by decide) (by decide); have h4z := hsh_zero 4 (by decide) (by decide); have h6z := hsh_zero 6 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h2z h4z h6z
        rw [h2z, h4z, h6z, Bool.or_false, Bool.or_false, Bool.or_false, show (0x0f0f : ℕ).testBit 0 = true by decide,
          show (0x0f0f : ℕ).testBit 4 = false by decide, show (3 : ℕ).testBit 0 = true by decide,
          Bool.and_true, Bool.and_false, Bool.or_false, Nat.add_zero]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · have h2z := hsh_zero 2 (by decide) (by decide); have h4z := hsh_zero 4 (by decide) (by decide); have h6z := hsh_zero 6 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h2z h4z h6z
        rw [h2z, h4z, h6z, Bool.or_false, Bool.or_false, Bool.or_false, show (0x0f0f : ℕ).testBit 1 = true by decide,
          show (0x0f0f : ℕ).testBit 5 = false by decide, show (3 : ℕ).testBit 1 = true by decide,
          Bool.and_true, Bool.and_false, Bool.or_false]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · have h4z := hsh_zero 4 (by decide) (by decide); have h6z := hsh_zero 6 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h4z h6z
        rw [h4z, h6z, show (0x0f0f : ℕ).testBit 2 = true by decide,
          show (0x0f0f : ℕ).testBit 6 = false by decide, show (3 : ℕ).testBit 2 = false by decide,
          decide_eq_true (by omega : 2 ≤ S * i + 2), show S * i + 2 - 2 = S * i + 0 by omega,
          repW_bit S M 3 i 0 hSpos hm3 hi (by omega), show (3 : ℕ).testBit 0 = true by decide,
          show 4 + (S * i + 0) = S * i + 4 by omega]
        simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · have h4z := hsh_zero 4 (by decide) (by decide); have h6z := hsh_zero 6 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h4z h6z
        rw [h4z, h6z, show (0x0f0f : ℕ).testBit 3 = true by decide,
          show (0x0f0f : ℕ).testBit 7 = false by decide, show (3 : ℕ).testBit 3 = false by decide,
          decide_eq_true (by omega : 2 ≤ S * i + 3), show S * i + 3 - 2 = S * i + 1 by omega,
          repW_bit S M 3 i 1 hSpos hm3 hi (by omega), show (3 : ℕ).testBit 1 = true by decide,
          show 4 + (S * i + 1) = S * i + 5 by omega]
        simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · have h6z := hsh_zero 6 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h6z
        rw [h6z, Bool.or_false, show (0x0f0f : ℕ).testBit 4 = false by decide,
          show (0x0f0f : ℕ).testBit 8 = true by decide, show (3 : ℕ).testBit 4 = false by decide,
          Bool.and_false, Bool.false_or, Bool.and_true,
          decide_eq_true (by omega : 2 ≤ S * i + 4), decide_eq_true (by omega : 4 ≤ S * i + 4), Bool.true_and, Bool.true_and,
          show S * i + 4 - 2 = S * i + 2 by omega, show S * i + 4 - 4 = S * i + 0 by omega,
          repW_bit S M 3 i 2 hSpos hm3 hi (by omega), repW_bit S M 3 i 0 hSpos hm3 hi (by omega),
          show (3 : ℕ).testBit 2 = false by decide, show (3 : ℕ).testBit 0 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_true, show 8 + (S * i + 0) = S * i + 8 by omega]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 10 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · have h6z := hsh_zero 6 (by decide) (by decide)
        simp only [Nat.testBit_shiftRight, Nat.reduceMul] at h6z
        rw [h6z, Bool.or_false, show (0x0f0f : ℕ).testBit 5 = false by decide,
          show (0x0f0f : ℕ).testBit 9 = true by decide, show (3 : ℕ).testBit 5 = false by decide,
          Bool.and_false, Bool.false_or, Bool.and_true,
          decide_eq_true (by omega : 2 ≤ S * i + 5), decide_eq_true (by omega : 4 ≤ S * i + 5), Bool.true_and, Bool.true_and,
          show S * i + 5 - 2 = S * i + 3 by omega, show S * i + 5 - 4 = S * i + 1 by omega,
          repW_bit S M 3 i 3 hSpos hm3 hi (by omega), repW_bit S M 3 i 1 hSpos hm3 hi (by omega),
          show (3 : ℕ).testBit 3 = false by decide, show (3 : ℕ).testBit 1 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_true, show 8 + (S * i + 1) = S * i + 9 by omega]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 11 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · rw [show (0x0f0f : ℕ).testBit 6 = false by decide,
          show (0x0f0f : ℕ).testBit 10 = true by decide, show (3 : ℕ).testBit 6 = false by decide,
          Bool.and_false, Bool.false_or, Bool.and_true,
          decide_eq_true (by omega : 2 ≤ S * i + 6), decide_eq_true (by omega : 4 ≤ S * i + 6),
          decide_eq_true (by omega : 6 ≤ S * i + 6), Bool.true_and, Bool.true_and, Bool.true_and,
          show S * i + 6 - 2 = S * i + 4 by omega, show S * i + 6 - 4 = S * i + 2 by omega, show S * i + 6 - 6 = S * i + 0 by omega,
          repW_bit S M 3 i 4 hSpos hm3 hi (by omega), repW_bit S M 3 i 2 hSpos hm3 hi (by omega), repW_bit S M 3 i 0 hSpos hm3 hi (by omega),
          show (3 : ℕ).testBit 4 = false by decide, show (3 : ℕ).testBit 2 = false by decide, show (3 : ℕ).testBit 0 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_false, Bool.false_or, Bool.and_true, show 12 + (S * i + 0) = S * i + 12 by omega]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 10 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
      · rw [show (0x0f0f : ℕ).testBit 7 = false by decide,
          show (0x0f0f : ℕ).testBit 11 = true by decide, show (3 : ℕ).testBit 7 = false by decide,
          Bool.and_false, Bool.false_or, Bool.and_true,
          decide_eq_true (by omega : 2 ≤ S * i + 7), decide_eq_true (by omega : 4 ≤ S * i + 7),
          decide_eq_true (by omega : 6 ≤ S * i + 7), Bool.true_and, Bool.true_and, Bool.true_and,
          show S * i + 7 - 2 = S * i + 5 by omega, show S * i + 7 - 4 = S * i + 3 by omega, show S * i + 7 - 6 = S * i + 1 by omega,
          repW_bit S M 3 i 5 hSpos hm3 hi (by omega), repW_bit S M 3 i 3 hSpos hm3 hi (by omega), repW_bit S M 3 i 1 hSpos hm3 hi (by omega),
          show (3 : ℕ).testBit 5 = false by decide, show (3 : ℕ).testBit 3 = false by decide, show (3 : ℕ).testBit 1 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_false, Bool.false_or, Bool.and_true, show 12 + (S * i + 1) = S * i + 13 by omega]
        dsimp only [y]; rw [word_testBit hfS hi (by omega), hzero_bit i hi 11 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
    · have hmff_f : (0xff : ℕ).testBit u = false := Nat.testBit_lt_two_pow ((by decide : 0xff < 2 ^ 8).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hm3u : ∀ k ≤ 6, (3 : ℕ).testBit (u - k) = false := fun k hk =>
        Nat.testBit_lt_two_pow ((by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hm3u0 : (3 : ℕ).testBit u = false := by simpa using hm3u 0 (by decide)
      have hsub : ∀ k ≤ 6, S * i + u - k = S * i + (u - k) := fun k hk => by omega
      rw [hmff_f, Bool.and_false, hm3u0, Bool.and_false, Bool.false_or,
        decide_eq_true (by omega : 2 ≤ S * i + u), decide_eq_true (by omega : 4 ≤ S * i + u),
        decide_eq_true (by omega : 6 ≤ S * i + u), Bool.true_and, Bool.true_and, Bool.true_and,
        hsub 2 (by decide), hsub 4 (by decide), hsub 6 (by decide),
        repW_bit S M 3 i (u - 2) hSpos hm3 hi (by omega),
        repW_bit S M 3 i (u - 4) hSpos hm3 hi (by omega),
        repW_bit S M 3 i (u - 6) hSpos hm3 hi (by omega),
        hm3u 2 (by decide), hm3u 4 (by decide), hm3u 6 (by decide)]
      simp
  · have hge : S * M ≤ t := by omega
    rw [Nat.testBit_and, repW_eq S M 0xff hSpos, high_word _ (fun _ _ => hmff) hge, Bool.and_false]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, repW_eq S M 3 hSpos]
    have hhi : ∀ k ≤ 6, (k ≤ t → (word (2 ^ S) M (fun _ => 3)).testBit (t - k) = false) := fun k hk hkt => by
      by_cases hlt : t - k < S * M
      · set i := (t - k) / S; set u := (t - k) % S
        have hi : i < M := (Nat.div_lt_iff_lt_mul hSpos).2 (by simpa [mul_comm] using hlt)
        have hu : u < S := Nat.mod_lt (t - k) hSpos
        have hu_ge : S - 6 ≤ u := by
          have h1 : S * i + u = t - k := Nat.div_add_mod (t - k) S
          have h2 : S * (i + 1) ≤ S * M := Nat.mul_le_mul_left S (by omega)
          have h3 : S * (i + 1) = S * i + S := by ring
          omega
        rw [← Nat.div_add_mod (t - k) S, word_testBit (fun _ _ => hm3) hi hu,
          Nat.testBit_lt_two_pow ((by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      · exact high_word _ (fun _ _ => hm3) (by omega)
    rw [high_word _ (fun _ _ => hm3) hge, Bool.and_false, Bool.false_or]
    have c1 : (decide (2 ≤ t) && ((y >>> 4).testBit (t - 2) && (word (2 ^ S) M (fun _ => 3)).testBit (t - 2))) = false := by
      by_cases h : 2 ≤ t
      · simp only [h, decide_true, hhi 2 (by decide) h, Bool.and_false, Bool.true_and]
      · simp only [h, decide_false, Bool.false_and]
    have c2 : (decide (4 ≤ t) && ((y >>> 8).testBit (t - 4) && (word (2 ^ S) M (fun _ => 3)).testBit (t - 4))) = false := by
      by_cases h : 4 ≤ t
      · simp only [h, decide_true, hhi 4 (by decide) h, Bool.and_false, Bool.true_and]
      · simp only [h, decide_false, Bool.false_and]
    have c3 : (decide (6 ≤ t) && ((y >>> 12).testBit (t - 6) && (word (2 ^ S) M (fun _ => 3)).testBit (t - 6))) = false := by
      by_cases h : 6 ≤ t
      · simp only [h, decide_true, hhi 6 (by decide) h, Bool.and_false, Bool.true_and]
      · simp only [h, decide_false, Bool.false_and]
    rw [c1, c2, c3]; rfl


theorem assemble4_32 {g0 g1 g2 g3 : ℕ → ℕ}
    (h0 : ∀ i < NROW, g0 i < 2 ^ 32) (h1 : ∀ i < NROW, g1 i < 2 ^ 32)
    (h2 : ∀ i < NROW, g2 i < 2 ^ 32) (h3 : ∀ i < NROW, g3 i < 2 ^ 32) :
    let g : ℕ → ℕ := fun j =>
      match j % 4 with
      | 0 => g0 (j / 4)
      | 1 => g1 (j / 4)
      | 2 => g2 (j / 4)
      | _ => g3 (j / 4)
    (W128 g0 ||| (W128 g1 <<< 32) ||| (W128 g2 <<< 64) ||| (W128 g3 <<< 96)) = word (2 ^ 32) (4 * NROW) g ∧
    (W128 g0 + (W128 g1 <<< 32) + (W128 g2 <<< 64) + (W128 g3 <<< 96)) = word (2 ^ 32) (4 * NROW) g := by
  intro g
  have hg : ∀ j < 4 * NROW, g j < 2 ^ 32 := fun j hj => by
    dsimp only [g]
    have hq : j / 4 < NROW := by omega
    have hr : j % 4 < 4 := Nat.mod_lt j (by decide)
    interval_cases (j % 4)
    · exact h0 _ hq
    · exact h1 _ hq
    · exact h2 _ hq
    · exact h3 _ hq
  have h128_eq : word (2 ^ 32) (4 * NROW) g =
      W128 (fun i => g0 i + g1 i * 2 ^ 32 + g2 i * 2 ^ 64 + g3 i * 2 ^ 96) := by
    rw [show (4 * NROW : ℕ) = 4 * NROW from rfl, ← word_rechunk (w := 32) (k := 4) (M := NROW) (by decide) (by decide) g hg]
    unfold W128; refine word_congr fun i hi => ?_
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
    dsimp only [g]
    have hm : (i * 4) % 4 = 0 ∧ (i * 4 + 1) % 4 = 1 ∧ (i * 4 + 2) % 4 = 2 ∧ (i * 4 + 3) % 4 = 3 ∧
        (i * 4) / 4 = i ∧ (i * 4 + 1) / 4 = i ∧ (i * 4 + 2) / 4 = i ∧ (i * 4 + 3) / 4 = i := by omega
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2]
    ring
  have hadd : (W128 g0 + (W128 g1 <<< 32) + (W128 g2 <<< 64) + (W128 g3 <<< 96)) = word (2 ^ 32) (4 * NROW) g := by
    rw [h128_eq]
    simp only [Nat.shiftLeft_eq]
    unfold W128
    rw [word_scale, word_scale, word_scale, word_add, word_add, word_add]
  refine ⟨?_, hadd⟩
  have h0128 : ∀ i < NROW, g0 i < 2 ^ 128 := fun i hi => (h0 i hi).trans (by decide)
  have h1128 : ∀ i < NROW, g1 i < 2 ^ 128 := fun i hi => (h1 i hi).trans (by decide)
  have h2128 : ∀ i < NROW, g2 i < 2 ^ 128 := fun i hi => (h2 i hi).trans (by decide)
  have h3128 : ∀ i < NROW, g3 i < 2 ^ 128 := fun i hi => (h3 i hi).trans (by decide)
  unfold W128 at h128_eq ⊢
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases ht : t < 128 * NROW
  · set i := t / 128; set u := t % 128
    have hi : i < NROW := by omega
    have hu : u < 128 := Nat.mod_lt t (by decide)
    have ht_eq : 128 * i + u = t := Nat.div_add_mod t 128
    have hq_eq : t = 32 * (4 * i + u / 32) + u % 32 := by omega
    rw [h128_eq, ← ht_eq]
    conv_rhs => rw [word_testBit (fun k hk => by have := h0 k hk; have := h1 k hk; have := h2 k hk; have := h3 k hk; omega) hi hu]
    have hw_lane : (g0 i + g1 i * 2 ^ 32 + g2 i * 2 ^ 64 + g3 i * 2 ^ 96).testBit u =
        if u < 32 then (g0 i).testBit u
        else if u < 64 then (g1 i).testBit (u - 32)
        else if u < 96 then (g2 i).testBit (u - 64)
        else (g3 i).testBit (u - 96) := by
      have hw4 : g0 i + g1 i * 2 ^ 32 + g2 i * 2 ^ 64 + g3 i * 2 ^ 96 =
          word (2 ^ 32) 4 (fun k => if k = 0 then g0 i else if k = 1 then g1 i else if k = 2 then g2 i else g3 i) := by
        unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, ↓reduceIte]; ring
      conv_lhs => rw [hw4, ← Nat.div_add_mod u 32, word_testBit (fun k _ => by split_ifs; exact h0 i hi; exact h1 i hi; exact h2 i hi; exact h3 i hi) (by omega : u / 32 < 4) (Nat.mod_lt u (by decide))]
      have hq4 : u / 32 < 4 := by omega
      interval_cases hqq : u / 32 <;> simp only [↓reduceIte, Nat.reduceEqDiff]
      · rw [ite_eq_left (by omega), show u % 32 = u by omega]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), show u % 32 = u - 32 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show u % 32 = u - 64 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show u % 32 = u - 96 by omega]
    rw [hw_lane]
    have hhi_lane : ∀ (gk : ℕ → ℕ), (∀ j < NROW, gk j < 2 ^ 32) → ∀ r, 32 ≤ r → r < 128 →
        (word (2 ^ 128) NROW gk).testBit (128 * i + r) = false := fun gk hgk r hr1 hr2 => by
      rw [word_testBit (fun j hj => (hgk j hj).trans (by decide)) hi hr2,
        Nat.testBit_lt_two_pow ((hgk i hi).trans_le (Nat.pow_le_pow_right (by decide) hr1))]
    have hshift_zero : ∀ (gk : ℕ → ℕ), (∀ j < NROW, gk j < 2 ^ 32) → ∀ s, s ≤ 96 → u < s →
        (decide (s ≤ 128 * i + u) && (word (2 ^ 128) NROW gk).testBit (128 * i + u - s)) = false := fun gk hgk s hs hus => by
      by_cases hle : s ≤ 128 * i + u
      · have hi_pos : 1 ≤ i := by omega
        have heq : 128 * i + u - s = 128 * (i - 1) + (128 + u - s) := by omega
        rw [decide_eq_true hle, Bool.true_and, heq,
          word_testBit (fun j hj => (hgk j hj).trans (by decide)) (by omega) (by omega),
          Nat.testBit_lt_two_pow ((hgk (i - 1) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      · rw [decide_eq_false hle, Bool.false_and]
    by_cases hu32 : u < 32
    · rw [ite_eq_left hu32, word_testBit h0128 hi hu,
        hshift_zero g1 h1 32 (by decide) (by omega), hshift_zero g2 h2 64 (by decide) (by omega),
        hshift_zero g3 h3 96 (by decide) (by omega)]; simp
    · by_cases hu64 : u < 64
      · rw [ite_eq_right hu32, ite_eq_left hu64, hhi_lane g0 h0 u (by omega) hu,
          decide_eq_true (by omega : 32 ≤ 128 * i + u), Bool.true_and,
          show 128 * i + u - 32 = 128 * i + (u - 32) by omega, word_testBit h1128 hi (by omega),
          hshift_zero g2 h2 64 (by decide) (by omega), hshift_zero g3 h3 96 (by decide) (by omega)]; simp
      · by_cases hu96 : u < 96
        · rw [ite_eq_right hu32, ite_eq_right hu64, ite_eq_left hu96, hhi_lane g0 h0 u (by omega) hu,
            decide_eq_true (by omega : 32 ≤ 128 * i + u), decide_eq_true (by omega : 64 ≤ 128 * i + u),
            Bool.true_and, Bool.true_and,
            show 128 * i + u - 32 = 128 * i + (u - 32) by omega, hhi_lane g1 h1 (u - 32) (by omega) (by omega),
            show 128 * i + u - 64 = 128 * i + (u - 64) by omega, word_testBit h2128 hi (by omega),
            hshift_zero g3 h3 96 (by decide) (by omega)]; simp
        · rw [ite_eq_right hu32, ite_eq_right hu64, ite_eq_right hu96, hhi_lane g0 h0 u (by omega) hu,
            decide_eq_true (by omega : 32 ≤ 128 * i + u), decide_eq_true (by omega : 64 ≤ 128 * i + u),
            decide_eq_true (by omega : 96 ≤ 128 * i + u), Bool.true_and, Bool.true_and, Bool.true_and,
            show 128 * i + u - 32 = 128 * i + (u - 32) by omega, hhi_lane g1 h1 (u - 32) (by omega) (by omega),
            show 128 * i + u - 64 = 128 * i + (u - 64) by omega, hhi_lane g2 h2 (u - 64) (by omega) (by omega),
            show 128 * i + u - 96 = 128 * i + (u - 96) by omega, word_testBit h3128 hi (by omega)]; simp
  · have hge : 128 * NROW ≤ t := by omega
    have hhi_s : ∀ (gk : ℕ → ℕ), (∀ j < NROW, gk j < 2 ^ 32) → ∀ s ≤ 96,
        (decide (s ≤ t) && (word (2 ^ 128) NROW gk).testBit (t - s)) = false := fun gk hgk s hs => by
      by_cases hle : s ≤ t
      · rw [decide_eq_true hle, Bool.true_and]
        by_cases hlt : t - s < 128 * NROW
        · set i := (t - s) / 128; set u := (t - s) % 128
          have hi : i < NROW := by omega
          have hu : u < 128 := Nat.mod_lt (t - s) (by decide)
          have hu_ge : 32 ≤ u := by
            have : 128 * i + u = t - s := Nat.div_add_mod (t - s) 128
            have : 128 * (i + 1) ≤ 128 * NROW := Nat.mul_le_mul_left 128 (by omega)
            omega
          rw [← Nat.div_add_mod (t - s) 128, word_testBit (fun j hj => (hgk j hj).trans (by decide)) hi hu,
            Nat.testBit_lt_two_pow ((hgk i hi).trans_le (Nat.pow_le_pow_right (by decide) hu_ge))]
        · exact high_word _ (fun j hj => (hgk j hj).trans (by decide)) (by omega)
      · rw [decide_eq_false hle, Bool.false_and]
    rw [high_word _ h0128 hge, hhi_s g1 h1 32 (by decide), hhi_s g2 h2 64 (by decide),
      hhi_s g3 h3 96 (by decide), high_word _ hg (by omega)]
    rfl

theorem W128_and_lt32 {l_f : ℕ → ℕ} (hl : ∀ i < NROW, l_f i < 2 ^ 32) (z : ℕ) :
    W128 l_f &&& z = W128 (fun i => l_f i &&& (z >>> (128 * i))) := by
  have hl128 : ∀ i < NROW, l_f i < 2 ^ 128 := fun i hi => (hl i hi).trans (by decide)
  have hrhs : ∀ i < NROW, l_f i &&& (z >>> (128 * i)) < 2 ^ 128 := fun i hi =>
    Nat.and_le_left.trans_lt (hl128 i hi)
  unfold W128
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and]
  by_cases ht : t < 128 * NROW
  · set i := t / 128; set u := t % 128
    have hi : i < NROW := by omega
    have hu : u < 128 := Nat.mod_lt t (by decide)
    rw [← Nat.div_add_mod t 128, word_testBit hl128 hi hu, word_testBit hrhs hi hu,
      Nat.testBit_and, Nat.testBit_shiftRight]
  · rw [high_word _ hl128 (by omega), Bool.false_and, high_word _ hrhs (by omega)]

theorem extract4F_eq {b : ℕ} {l_f : ℕ → ℕ} (hl : ∀ i < NROW, l_f i < 2 ^ 32) (maskQ a0 a1 a2 a3 : ℕ) :
    extract4F (mkRowMasks b) (W128 l_f) maskQ a0 a1 a2 a3 = extract4 (W128 l_f) maskQ a0 a1 a2 a3 := by
  let g0 := fun i => l_f i &&& ((maskQ >>> a0) >>> (128 * i))
  let g1 := fun i => l_f i &&& ((maskQ >>> a1) >>> (128 * i))
  let g2 := fun i => l_f i &&& ((maskQ >>> a2) >>> (128 * i))
  let g3 := fun i => l_f i &&& ((maskQ >>> a3) >>> (128 * i))
  have hg0 : ∀ i < NROW, g0 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  have hg1 : ∀ i < NROW, g1 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  have hg2 : ∀ i < NROW, g2 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  have hg3 : ∀ i < NROW, g3 i < 2 ^ 32 := fun i hi => Nat.and_le_left.trans_lt (hl i hi)
  obtain ⟨hor, hadd⟩ := assemble4_32 hg0 hg1 hg2 hg3
  set g : ℕ → ℕ := fun j => match j % 4 with | 0 => g0 (j / 4) | 1 => g1 (j / 4) | 2 => g2 (j / 4) | _ => g3 (j / 4)
  have hg : ∀ j < 4 * NROW, g j < 2 ^ 32 := fun j hj => by
    dsimp only [g]; have hq : j / 4 < NROW := by omega
    have hr : j % 4 < 4 := Nat.mod_lt j (by decide)
    interval_cases (j % 4); exact hg0 _ hq; exact hg1 _ hq; exact hg2 _ hq; exact hg3 _ hq
  unfold extract4F extract4; dsimp only; rw [show (mkRowMasks b).mffff_128 = ones128 * 0xffff from rfl]
  rw [W128_and_lt32 hl (maskQ >>> a0), W128_and_lt32 hl (maskQ >>> a1),
    W128_and_lt32 hl (maskQ >>> a2), W128_and_lt32 hl (maskQ >>> a3), hor, hadd,
    pop32F_eq hg, word_pop32_4x hg,
    pack4_32to16 (fun j _ => Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4))]
  have hpop_lt : ∀ j < 4 * NROW, pop32Scalar (g j) < 2 ^ 32 := fun j hj => by
    rw [pop32Scalar_eq_card (hg j hj)]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (by simp)
  have hp_re : word (2 ^ 32) (4 * NROW) (fun j => pop32Scalar (g j)) =
      W128 (fun i => pop32Scalar (g (4 * i)) + pop32Scalar (g (4 * i + 1)) * 2 ^ 32 +
        pop32Scalar (g (4 * i + 2)) * 2 ^ 64 + pop32Scalar (g (4 * i + 3)) * 2 ^ 96) := by
    rw [← word_rechunk (w := 32) (k := 4) (M := NROW) (by decide) (by decide) _ hpop_lt]
    unfold W128; refine word_congr fun i _ => by
      unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, mul_comm i 4]; ring
  rw [hp_re]
  have hm15 : ones128 * 15 = W128 (fun _ => 15) := ones128_mul_word 15
  have hpick : ∀ k < 4,
      ((W128 (fun i => pop32Scalar (g (4 * i)) + pop32Scalar (g (4 * i + 1)) * 2 ^ 32 +
        pop32Scalar (g (4 * i + 2)) * 2 ^ 64 + pop32Scalar (g (4 * i + 3)) * 2 ^ 96) >>> (32 * k)) &&&
        (ones128 * 15)) = W128 (fun i => pop32Scalar (g (4 * i + k)) &&& 15) := fun k hk => by
    rw [hm15]; unfold W128
    have hlt128 : ∀ i < NROW, pop32Scalar (g (4 * i)) + pop32Scalar (g (4 * i + 1)) * 2 ^ 32 +
        pop32Scalar (g (4 * i + 2)) * 2 ^ 64 + pop32Scalar (g (4 * i + 3)) * 2 ^ 96 < 2 ^ 128 := fun i hi => by
      have := hpop_lt (4 * i) (by omega); have := hpop_lt (4 * i + 1) (by omega)
      have := hpop_lt (4 * i + 2) (by omega); have := hpop_lt (4 * i + 3) (by omega); omega
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases ht : t < 128 * NROW
    · set i := t / 128; set u := t % 128
      have hi : i < NROW := by omega
      have hu : u < 128 := Nat.mod_lt t (by decide)
      rw [← Nat.div_add_mod t 128, word_testBit (fun _ _ => (by decide : 15 < 2 ^ 128)) hi hu,
        word_testBit (fun j _ => (Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)).trans (by decide)) hi hu,
        Nat.testBit_and]
      by_cases hu4 : u < 4
      · have h15 : (15 : ℕ).testBit u = true := by interval_cases u <;> decide
        rw [h15, Bool.and_true, show 32 * k + (128 * i + u) = 128 * i + (32 * k + u) by omega,
          word_testBit hlt128 hi (by omega)]
        have hw4 : pop32Scalar (g (4 * i)) + pop32Scalar (g (4 * i + 1)) * 2 ^ 32 +
            pop32Scalar (g (4 * i + 2)) * 2 ^ 64 + pop32Scalar (g (4 * i + 3)) * 2 ^ 96 =
            word (2 ^ 32) 4 (fun r => pop32Scalar (g (4 * i + r))) := by
          unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]; ring
        rw [hw4, word_testBit (fun r hr => hpop_lt (4 * i + r) (by omega)) hk (by omega), Bool.and_true]
      · have h15 : (15 : ℕ).testBit u = false := Nat.testBit_lt_two_pow ((by decide : 15 < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h15, Bool.and_false, Bool.and_false]
    · rw [high_word _ (fun _ _ => (by decide : 15 < 2 ^ 128)) (by omega), Bool.and_false,
        high_word _ (fun j _ => (Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)).trans (by decide)) (by omega)]
  have hp0 := hpick 0 (by decide); simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hp0
  have hp1 := hpick 1 (by decide)
  have hp2 := hpick 2 (by decide)
  have hp3 := hpick 3 (by decide)
  rw [hp0, hp1, hp2, hp3]
  simp only [Nat.shiftLeft_eq]
  unfold W128
  rw [word_scale, word_scale, word_scale, word_add, word_add, word_add]
  refine word_congr fun i _ => by ring


theorem ones128_mul_eq_repW (c : ℕ) : ones128 * c = repW 128 NROW c := by
  rw [ones128_eq, repW_eq 128 NROW c (by decide)]; unfold W128; rw [word_scale]
  exact word_congr fun _ _ => one_mul c


theorem W128_and_mffff_128 (X : ℕ) :
    X &&& (ones128 * 0xffff) = W128 (fun i => (X >>> (128 * i)) &&& 0xffff) := by
  have hm : ones128 * 0xffff = W128 (fun _ => 0xffff) := ones128_mul_word 0xffff
  have hrhs : ∀ i < NROW, (X >>> (128 * i)) &&& 0xffff < 2 ^ 128 := fun i _ =>
    (Nat.and_lt_two_pow _ (by decide : 0xffff < 2 ^ 16)).trans (by decide)
  rw [hm]; unfold W128; apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and]
  by_cases ht : t < 128 * NROW
  · set i := t / 128; set u := t % 128
    have hi : i < NROW := by omega
    have hu : u < 128 := Nat.mod_lt t (by decide)
    rw [← Nat.div_add_mod t 128, word_testBit (fun _ _ => (by decide : 0xffff < 2 ^ 128)) hi hu, word_testBit hrhs hi hu,
      Nat.testBit_and, Nat.testBit_shiftRight]
  · rw [high_word _ (fun _ _ => (by decide : 0xffff < 2 ^ 128)) (by omega), Bool.and_false, high_word _ hrhs (by omega)]

theorem pNibV2_eq {S M b : ℕ} (hS : 16 ≤ S) (hb : b = 1 ∨ b = 2 ∨ b = 4)
    {f : ℕ → ℕ} (hf : ∀ i < M, f i < 2 ^ 16) :
    pNibV2 b (nibBad S M b) (repW S M 15) (repW S M 0x0f0f) (repW S M 0xff) (word (2 ^ S) M f) =
      pack4Nib S M b (word (2 ^ S) M f) := by
  unfold pNibV2 pack4Nib
  by_cases hz : (word (2 ^ S) M f &&& nibBad S M b) == 0
  · simp only [hz, ↓reduceIte]
    have hbad : (word (2 ^ S) M f &&& nibBad S M b) = 0 := beq_iff_eq.mp hz
    rcases hb with rfl | rfl | rfl
    · simp only [show ¬(1 = 4) by decide, show ¬(1 = 2) by decide, ↓reduceIte]
      exact congrArg some (pack_nib1_fast hS hf hbad)
    · simp only [show ¬(2 = 4) by decide, ↓reduceIte]
      exact congrArg some (pack_nib2_fast hS hf hbad)
    · simp only [↓reduceIte]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem compactBlocks_eq_cwm {b sh S d : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hspec : ∀ p ∈ cbSpec b sh, 2 ^ p.1 * (4 * b) ≤ S)
    (hsum : ((cbSpec b sh).map Prod.fst).sum = d)
    (hd : 0 < d) (hS : 4 * b ≤ S) {g : ℕ → ℕ} (hg : ∀ i < 2 ^ d, g i < 2 ^ (4 * b)) :
    compactBlocks (mkCB S (4 * b) d (cbSpec b sh)) (word (2 ^ S) (2 ^ d) g) =
      compactWithMasks S (4 * b) 0 (mkCompactMasks S (4 * b) (2 ^ d) 0 d) (word (2 ^ S) (2 ^ d) g) := by
  have hw : 0 < 4 * b := by rcases hb with rfl | rfl | rfl <;> omega
  rw [compactBlocks_mkCB (cbSpec b sh) S (4 * b) d g hw hS hg hspec hsum,
    compactWithMasks_zero, compactN_word hw hS hd g hg]

theorem pack4Fn_decomp (gf : ℕ → ℕ) (hg : ∀ i < NROW, gf i < 2 ^ 16) :
    let f0 := fun i => gf i % 16
    let f1 := fun i => (gf i / 16) % 16
    let f2 := fun i => (gf i / 256) % 16
    let f3 := fun i => gf i / 4096
    W128 gf = W128 (pack4Fn 4 f0 f1 f2 f3) ∧
    (∀ i < NROW, f0 i < 16 ∧ f1 i < 16 ∧ f2 i < 16 ∧ f3 i < 16) := by
  refine ⟨word_congr fun i hi => by have := hg i hi; unfold pack4Fn; dsimp only; omega,
    fun i hi => by have := hg i hi; dsimp only; omega⟩


set_option maxRecDepth 200000 in
theorem fp4FastV2_eq {b sh : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4) (hsh : sh ≤ 2)
    {gf : ℕ → ℕ} (hgf : ∀ i < NROW, gf i < 2 ^ 16) :
    fp4FastV2 (mkRowMasks b) sh (W128 gf) =
    foldAndPack4 sh b (getCM (mkGroupMasks b) sh) (W128 gf) := by
  obtain ⟨hdec, hfl⟩ := pack4Fn_decomp gf hgf
  set f0 := fun i => gf i % 16; set f1 := fun i => (gf i / 16) % 16
  set f2 := fun i => (gf i / 256) % 16; set f3 := fun i => gf i / 4096
  have hp4_lt : ∀ {a0 a1 a2 a3 : ℕ}, a0 < 2 ^ b → a1 < 2 ^ b → a2 < 2 ^ b → a3 < 2 ^ b →
      a0 + 2 ^ b * a1 + 2 ^ (2 * b) * a2 + 2 ^ (3 * b) * a3 < 2 ^ (4 * b) := by
    intro a0 a1 a2 a3 h0 h1 h2 h3; rcases hb with rfl | rfl | rfl <;> omega
  have hsp0 : (∀ p ∈ cbSpec b 0, 2 ^ p.1 * (4 * b) ≤ 128) ∧ ((cbSpec b 0).map Prod.fst).sum = 15 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have hsp1 : (∀ p ∈ cbSpec b 1, 2 ^ p.1 * (4 * b) ≤ 256) ∧ ((cbSpec b 1).map Prod.fst).sum = 14 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have hsp2 : (∀ p ∈ cbSpec b 2, 2 ^ p.1 * (4 * b) ≤ 512) ∧ ((cbSpec b 2).map Prod.fst).sum = 13 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have hbw : 4 * b ≤ 128 := by rcases hb with rfl | rfl | rfl <;> omega
  rw [hdec]
  interval_cases sh
  · change (pNibV2 b (nibBad 128 NROW b) (ones128 * 15) (ones128 * 0x0f0f) (ones128 * 0xff)
        (W128 (pack4Fn 4 f0 f1 f2 f3))).map (compactBlocks (mkCB 128 (4 * b) 15 (cbSpec b 0))) =
      (pack4Nib 128 NROW b (W128 (pack4Fn 4 f0 f1 f2 f3))).map (compactWithMasks 128 (4 * b) 0 (mkCompactMasks 128 (4 * b) NROW 0 15))
    rw [ones128_mul_eq_repW 15, ones128_mul_eq_repW 0x0f0f, ones128_mul_eq_repW 0xff,
      show W128 (pack4Fn 4 f0 f1 f2 f3) = word (2 ^ 128) NROW (pack4Fn 4 f0 f1 f2 f3) from rfl,
      pNibV2_eq (by decide) hb (fun i hi => by have := hfl i hi; unfold pack4Fn; omega)]
    cases hz : pack4Nib 128 NROW b (word (2 ^ 128) NROW (pack4Fn 4 f0 f1 f2 f3)) with
    | none => rfl
    | some z =>
      obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide) hb hfl hz
      simp only [Option.map_some, Option.some.injEq]
      rw [hzeq, show NROW = 2 ^ 15 by decide]
      exact compactBlocks_eq_cwm hb hsp0.1 hsp0.2 (by decide) hbw (fun i hi => by have := hzlt i (by unfold NROW; omega); unfold pack4Fn; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)
  · change (fStep 128 (nibHi3 128 NROW) (repW 256 (NROW / 2) 0xffff) (W128 (pack4Fn 4 f0 f1 f2 f3))).bind (fun y1 =>
        (pNibV2 b (nibBad 256 (NROW / 2) b) (repW 256 (NROW / 2) 15) (repW 256 (NROW / 2) 0x0f0f) (repW 256 (NROW / 2) 0xff) y1).map
          (compactBlocks (mkCB 256 (4 * b) 14 (cbSpec b 1)))) =
      (foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 f0 f1 f2 f3))).bind (fun y1 =>
        (pack4Nib 256 (NROW / 2) b y1).map (compactWithMasks 256 (4 * b) 0 (mkCompactMasks 256 (4 * b) (NROW / 2) 0 14)))
    have hf0 : fStep 128 (nibHi3 128 NROW) (repW 256 (NROW / 2) 0xffff) (W128 (pack4Fn 4 f0 f1 f2 f3)) =
        foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 f0 f1 f2 f3)) := fStep_eq' (by decide) rfl
    rw [hf0]
    cases hy1 : foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 f0 f1 f2 f3)) with
    | none => rfl
    | some y1 =>
      simp only [Option.bind_some]
      have hy1' : foldSafeStep 128 (NROW / 2) (word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 f0 f1 f2 f3)) = some y1 := by
        rw [show 2 * (NROW / 2) = NROW by decide]; exact hy1
      obtain ⟨hy1eq, hy1lt⟩ := foldSafeStep_spec (by decide) (fun i hi => hfl i (by unfold NROW at *; omega)) hy1'
      rw [hy1eq, pNibV2_eq (by decide) hb (fun i hi => by have := hy1lt i hi; unfold pack4Fn; dsimp only; omega)]
      cases hz : pack4Nib 256 (NROW / 2) b (word (2 ^ 256) (NROW / 2) _) with
      | none => rfl
      | some z =>
        obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide) hb hy1lt hz
        simp only [Option.map_some, Option.some.injEq]
        rw [hzeq, show NROW / 2 = 2 ^ 14 by decide]
        exact compactBlocks_eq_cwm hb hsp1.1 hsp1.2 (by decide) (by omega) (fun i hi => by have := hzlt i (by unfold NROW; omega); unfold pack4Fn; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)
  · change (fStep 128 (nibHi3 128 NROW) (repW 256 (NROW / 2) 0xffff) (W128 (pack4Fn 4 f0 f1 f2 f3))).bind (fun y1 =>
        (fStep 256 (nibHi3 256 (NROW / 2)) (repW 512 (NROW / 4) 0xffff) y1).bind (fun y2 =>
          (pNibV2 b (nibBad 512 (NROW / 4) b) (repW 512 (NROW / 4) 15) (repW 512 (NROW / 4) 0x0f0f) (repW 512 (NROW / 4) 0xff) y2).map
            (compactBlocks (mkCB 512 (4 * b) 13 (cbSpec b 2))))) =
      (foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 f0 f1 f2 f3))).bind (fun y1 =>
        (foldSafeStep 256 (NROW / 4) y1).bind (fun y2 =>
          (pack4Nib 512 (NROW / 4) b y2).map (compactWithMasks 512 (4 * b) 0 (mkCompactMasks 512 (4 * b) (NROW / 4) 0 13))))
    have hf0 : fStep 128 (nibHi3 128 NROW) (repW 256 (NROW / 2) 0xffff) (W128 (pack4Fn 4 f0 f1 f2 f3)) =
        foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 f0 f1 f2 f3)) := fStep_eq' (by decide) rfl
    rw [hf0]
    cases hy1 : foldSafeStep 128 (NROW / 2) (W128 (pack4Fn 4 f0 f1 f2 f3)) with
    | none => rfl
    | some y1 =>
      simp only [Option.bind_some]
      have hy1' : foldSafeStep 128 (NROW / 2) (word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 f0 f1 f2 f3)) = some y1 := by
        rw [show 2 * (NROW / 2) = NROW by decide]; exact hy1
      obtain ⟨hy1eq, hy1lt⟩ := foldSafeStep_spec (by decide) (fun i hi => hfl i (by unfold NROW at *; omega)) hy1'
      have hf1 : fStep 256 (nibHi3 256 (NROW / 2)) (repW 512 (NROW / 4) 0xffff) y1 =
          foldSafeStep 256 (NROW / 4) y1 := fStep_eq' (by decide) rfl
      rw [hf1]
      cases hy2 : foldSafeStep 256 (NROW / 4) y1 with
      | none => rfl
      | some y2 =>
        simp only [Option.bind_some]
        have hy2' := hy1eq ▸ hy2
        rw [show NROW / 2 = 2 * (NROW / 4) by decide] at hy2'
        obtain ⟨hy2eq, hy2lt⟩ := foldSafeStep_spec (by decide) (fun i hi => hy1lt i (by unfold NROW at *; omega)) hy2'
        rw [hy2eq, pNibV2_eq (by decide) hb (fun i hi => by have := hy2lt i hi; unfold pack4Fn; dsimp only; omega)]
        cases hz : pack4Nib 512 (NROW / 4) b (word (2 ^ 512) (NROW / 4) _) with
        | none => rfl
        | some z =>
          obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide) hb hy2lt hz
          simp only [Option.map_some, Option.some.injEq]
          rw [hzeq, show NROW / 4 = 2 ^ 13 by decide]
          exact compactBlocks_eq_cwm hb hsp2.1 hsp2.2 (by decide) (by omega) (fun i hi => by have := hzlt i (by unfold NROW; omega); unfold pack4Fn; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)


theorem sumGroupV2_eq {b : ℕ} (a0 a1 a2 a3 : ℕ) :
    ∀ (lm : List (ℕ × ℕ)) (init : ℕ),
      (∀ p ∈ lm, ∃ l_f : ℕ → ℕ, p.1 = W128 l_f ∧ ∀ i < NROW, l_f i < 2 ^ 32) →
      lm.foldl (fun acc p => acc + extract4F (mkRowMasks b) p.1 p.2 a0 a1 a2 a3) init =
        lm.foldl (fun acc p => acc + extract4 p.1 p.2 a0 a1 a2 a3) init
  | [], init, _ => rfl
  | p :: rest, init, hlm => by
    simp only [List.foldl_cons]
    obtain ⟨l_f, hpeq, hlt⟩ := hlm p (by simp)
    rw [hpeq, extract4F_eq hlt p.2 a0 a1 a2 a3]
    exact sumGroupV2_eq a0 a1 a2 a3 rest _ (fun q hq => hlm q (by simp [hq]))

theorem sumGroup_singleton (l maskQ a0 a1 a2 a3 : ℕ) :
    sumGroup [(l, maskQ)] a0 a1 a2 a3 = extract4 l maskQ a0 a1 a2 a3 := by
  unfold sumGroup; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]

theorem pack4Core_W128 (p : ℕ) :
    ∃ gf : ℕ → ℕ, pack4Core (ones128 * 0xffff) p = W128 gf ∧ ∀ i < NROW, gf i < 2 ^ 16 := by
  unfold pack4Core; dsimp only
  exact ⟨_, W128_and_mffff_128 _, fun i _ => Nat.and_lt_two_pow _ (by decide : 0xffff < 2 ^ 16)⟩
theorem extract4F_W128 (b l maskQ a0 a1 a2 a3 : ℕ) :
    ∃ gf : ℕ → ℕ, extract4F (mkRowMasks b) l maskQ a0 a1 a2 a3 = W128 gf ∧ ∀ i < NROW, gf i < 2 ^ 16 := by
  unfold extract4F; dsimp only; rw [show (mkRowMasks b).mffff_128 = ones128 * 0xffff from rfl]
  exact pack4Core_W128 _

theorem fine_res_eq {b : ℕ} (hb : b = 2 ∨ b = 4) {lm : List (ℕ × ℕ)} (a0 a1 a2 a3 : ℕ) :
    (∀ p ∈ lm, ∃ l_f : ℕ → ℕ, p.1 = W128 l_f ∧ ∀ i < NROW, l_f i < 2 ^ 32) →
    (match lm with
     | [(l, maskQ)] =>
       fp4FastV2 (mkRowMasks b) 0 (extract4F (mkRowMasks b) l maskQ a0 a1 a2 a3)
     | _ =>
       fp4Fast (mkRowMasks b) (mkRowMasks b).gm 0
         (sumGroupF (mkRowMasks b) lm a0 a1 a2 a3)) =
    foldAndPack4 0 b (getCM (mkGroupMasks b) 0) (sumGroup lm a0 a1 a2 a3) := by
  intro hlm
  cases lm with
  | nil =>
    change fp4Fast (mkRowMasks b) (mkRowMasks b).gm 0 (sumGroupF (mkRowMasks b) [] a0 a1 a2 a3) = _
    unfold sumGroupF; simp only [List.foldl_nil, sumGroup]; rw [show (mkRowMasks b).gm = mkGroupMasks b from rfl]
    exact fp4Fast_eq (Or.inr hb) 0 0
  | cons p rest =>
    cases rest with
    | nil =>
      rcases p with ⟨l, maskQ⟩
      change fp4FastV2 (mkRowMasks b) 0 (extract4F (mkRowMasks b) l maskQ a0 a1 a2 a3) =
        foldAndPack4 0 b (getCM (mkGroupMasks b) 0) (sumGroup [(l, maskQ)] a0 a1 a2 a3)
      obtain ⟨l_f, hl_eq, hl⟩ := hlm (l, maskQ) (by simp)
      dsimp only at hl_eq
      rw [hl_eq]
      obtain ⟨gf, hgf_eq, hgf_lt⟩ := extract4F_W128 b (W128 l_f) maskQ a0 a1 a2 a3
      have h1 := congrArg (fp4FastV2 (mkRowMasks b) 0) hgf_eq
      have h2 := fp4FastV2_eq (sh := 0) (Or.inr hb) (Nat.zero_le 2) hgf_lt
      have h3 := congrArg (foldAndPack4 0 b (getCM (mkGroupMasks b) 0))
        (hgf_eq.symm.trans ((extract4F_eq (b := b) hl maskQ a0 a1 a2 a3).trans (sumGroup_singleton _ _ _ _ _ _).symm))
      exact h1.trans (h2.trans h3)
    | cons p2 rest2 =>
      change fp4Fast (mkRowMasks b) (mkRowMasks b).gm 0 (sumGroupF (mkRowMasks b) (p :: p2 :: rest2) a0 a1 a2 a3) = _
      unfold sumGroupF; rw [sumGroupV2_eq a0 a1 a2 a3 _ 0 hlm, show (mkRowMasks b).gm = mkGroupMasks b from rfl]
      exact fp4Fast_eq (Or.inr hb) 0 _

end
end RowSieve
end F260

namespace F260
namespace Fine35
open Finset PackedWord HistSieve RowSieve UBound FastUnpack PowerEngine Stream MicroGrid WheelCert
noncomputable section

set_option maxRecDepth 8192 in
theorem extractFineRowF_sound {d r aNext vLastRaw vLast w : ℕ} {rm2 rm4 : RowMasks}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hr : r < nRowsF d)
    (hrm2 : rm2 = mkRowMasks 2) (hrm4 : rm4 = mkRowMasks 4)
    (hrun : extractFineRowF d rm2 rm4
      (anchor (baseBlock + (if d = 1 then 64 else 32) * r))
      (rawEdgeF d (origF d + r * NROW - 1))
      (endpointF d (origF d + r * NROW - 1)) r = some (aNext, vLastRaw, vLast, w)) :
    aNext = anchor (baseBlock + (if d = 1 then 64 else 32) * (r + 1)) ∧
    vLastRaw = rawEdgeF d (origF d + (r + 1) * NROW - 1) ∧
    vLast = endpointF d (origF d + (r + 1) * NROW - 1) ∧
    (∀ i < NROW, endpointF d (origF d + r * NROW + i - 1) ≤ endpointF d (origF d + r * NROW + i)) ∧
    FineRowValid d r w := by
  unfold extractFineRowF at hrun
  have hanc_all : ∀ t < (if d = 1 then 64 else 32),
      anchor (baseBlock + (if d = 1 then 64 else 32) * r + t) < 2 ^ 107 := fun t ht => by
    apply lt_of_le_of_lt (anchor_mono ?_) (rowAnc_spec 234 le_rfl).2.2.2
    unfold nRowsF at hr; interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hr ht ⊢; omega)
  have hblk : (if d = 1 then block128_20 6 (anchor (baseBlock + (if d = 1 then 64 else 32) * r))
      else block128_21 5 (anchor (baseBlock + (if d = 1 then 64 else 32) * r))) =
      (anchor (baseBlock + (if d = 1 then 64 else 32) * (r + 1)),
       W128 (fun i => rawEdgeF d (origF d + r * NROW + i))) := by
    interval_cases d
    · simp only [↓reduceIte]
      have h := block128_20_eq 6 (baseBlock + 64 * r) (fun t ht => hanc_all t (by simpa using ht))
      refine Prod.ext (h.1.trans (congrArg anchor (by ring))) (h.2.trans ?_)
      have hN : 512 * 2 ^ 6 = NROW := by decide
      rw [hN]; unfold W128; dsimp only
      exact word_congr fun i _ => congrArg (rawEdgeF 1) (by unfold origF baseBlock baseOrigin NROW; omega)
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have h := block128_21_eq 5 (baseBlock + 32 * r) (fun t ht => hanc_all t (by simpa using ht))
      refine Prod.ext (h.1.trans (congrArg anchor (by ring))) (h.2.trans ?_)
      have hN : 1024 * 2 ^ 5 = NROW := by decide
      rw [hN]; unfold W128; dsimp only
      exact word_congr fun i _ => congrArg (rawEdgeF 2) (by unfold origF baseBlock baseOrigin NROW; omega)
  generalize (if d = 1 then block128_20 6 (anchor (baseBlock + (if d = 1 then 64 else 32) * r))
      else block128_21 5 (anchor (baseBlock + (if d = 1 then 64 else 32) * r))) = blk at hrun hblk
  rcases blk with ⟨aN0, vR0⟩
  simp only [Prod.mk.injEq] at hblk
  obtain ⟨haN0, hvR0⟩ := hblk
  dsimp only at hrun
  have hite : ∀ {α : Type} {c : Bool} {x : Option α} {y : α},
      (if c = true then x else none) = some y → c = true ∧ x = some y := by
    intro _ c _ _ h; cases c <;> simp at h ⊢; exact h
  obtain ⟨hm1, hrun⟩ := hite hrun
  obtain ⟨hm234, hrun⟩ := hite hrun
  simp only [Bool.and_eq_true] at hm234
  obtain ⟨⟨hm2, hm3⟩, hm4⟩ := hm234
  rw [hvR0] at hm1 hm2 hm3 hm4 hrun
  rw [haN0] at hrun
  have hraw_lt : ∀ i < NROW, rawEdgeF d (origF d + r * NROW + i) < 2 ^ 28 := fun i hi => by
    refine rawEdgeF_lt_28 hd1 hd2 (lt_of_le_of_lt (anchor_mono ?_) (rowAnc_spec 234 le_rfl).2.2.2)
    unfold nRowsF at hr; unfold NROW at hi; unfold origF Bf baseBlock baseOrigin NROW
    interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hr ⊢; omega)
  have hpr_lt : rawEdgeF d (origF d + r * NROW - 1) < 2 ^ 28 := by
    refine rawEdgeF_lt_28 hd1 hd2 (lt_of_le_of_lt (anchor_mono ?_) (rowAnc_spec 234 le_rfl).2.2.2)
    unfold nRowsF at hr; unfold origF Bf baseBlock baseOrigin NROW
    interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hr ⊢; omega)
  rw [prevWord_eq_f (fun i hi => (hraw_lt i hi).trans (by decide)) _ (hpr_lt.trans (by decide))] at hm1
  have hmono_raw := allLe128_sound_f
    (fun i hi => by split_ifs; exact hpr_lt.trans (by decide); exact (hraw_lt (i - 1) (by omega)).trans (by decide))
    (fun i hi => (hraw_lt i hi).trans (by decide)) hm1
  have hcl_eq : (if r = nRowsF d - 1 then clampRow (W128 (fun i => rawEdgeF d (origF d + r * NROW + i))) (clampIdxF d)
      else W128 (fun i => rawEdgeF d (origF d + r * NROW + i))) =
      W128 (fun i => endpointF d (origF d + r * NROW + i)) := by
    by_cases hrl : r = nRowsF d - 1
    · rw [ite_eq_left hrl, clampRow_eq _ (fun i hi => (hraw_lt i hi).trans (by decide)) (clampIdxF d)
        (by unfold clampIdxF NROW; interval_cases d <;> decide)]
      refine word_congr fun i hi => ?_
      unfold endpointF
      by_cases hi_keep : i < clampIdxF d
      · rw [ite_eq_left hi_keep]
        have hle_b : rawEdgeF d (origF d + r * NROW + i) ≤ BCUT := by
          rw [ite_eq_left hrl, clampRow_eq _ (fun j hj => (hraw_lt j hj).trans (by decide)) (clampIdxF d)
            (by unfold clampIdxF NROW; interval_cases d <;> decide), ones128_mul_eq_f] at hm2
          have := allLe128_sound_f (fun j hj => by split_ifs; exact (hraw_lt j hj).trans (by decide); decide)
            (fun _ _ => by decide) hm2 i hi
          simpa [hi_keep] using this
        exact (min_eq_right hle_b).symm
      · rw [ite_eq_right hi_keep]
        have hge_b : BCUT ≤ rawEdgeF d (origF d + (nRowsF d - 1) * NROW + i) := by
          have hlast : origF d + (nRowsF d - 1) * NROW + clampIdxF d = lastF d := by
            unfold origF nRowsF clampIdxF lastF baseOrigin last0 NROW; interval_cases d <;> decide
          have hmono_k : ∀ k, clampIdxF d ≤ k → k < NROW →
              rawEdgeF d (origF d + (nRowsF d - 1) * NROW + clampIdxF d) ≤
              rawEdgeF d (origF d + (nRowsF d - 1) * NROW + k) := by
            intro k hk1 hk2
            induction k, hk1 using Nat.le_induction with
            | base => exact le_rfl
            | succ m hm ih =>
              have hstep := hmono_raw (m + 1) hk2
              simp only [hrl, show m + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at hstep
              exact (ih (by omega)).trans hstep
          have hkL : BCUT ≤ rawEdgeF d (lastF d) := by
            unfold lastF; rw [rawEdgeF_coarse]; exact kEdgeLast.down
          exact hkL.trans (hlast ▸ hmono_k i (by omega) hi)
        rw [hrl]; exact (min_eq_left hge_b).symm
    · rw [ite_eq_right hrl]; refine word_congr fun i hi => ?_
      rw [ite_eq_right hrl, ones128_mul_eq_f] at hm2
      have hle_b := allLe128_sound_f (fun j hj => (hraw_lt j hj).trans (by decide))
        (fun _ _ => by decide) hm2 i hi
      exact (min_eq_right hle_b).symm
  have heB : ∀ i < NROW, endpointF d (origF d + r * NROW + i) ≤ BCUT := fun _ _ => min_le_left ..
  have hpvB : endpointF d (origF d + r * NROW - 1) ≤ BCUT := min_le_left ..
  have hpv_fn : ∀ i < NROW, (if i = 0 then endpointF d (origF d + r * NROW - 1)
      else endpointF d (origF d + r * NROW + (i - 1))) = leftF d (origF d + r * NROW + i) := fun i _ => by
    unfold leftF
    have hne : origF d + r * NROW + i ≠ 0 := by unfold origF baseOrigin; interval_cases d <;> omega
    rw [ite_eq_right hne]
    split_ifs with hi0
    · subst hi0; simp
    · exact congrArg (endpointF d) (by omega)
  rw [hcl_eq, prevWord_eq_f (fun i hi => (heB i hi).trans_lt (by decide)) _ (hpvB.trans_lt (by decide))] at hm3 hm4
  have hmono_e := allLe128_sound_f
    (fun i hi => by split_ifs; exact hpvB.trans_lt (by decide); exact (heB (i - 1) (by omega)).trans_lt (by decide))
    (fun i hi => (heB i hi).trans_lt (by decide)) hm3
  have hmono_r : ∀ i < NROW, endpointF d (origF d + r * NROW + i - 1) ≤
      endpointF d (origF d + r * NROW + i) := fun i hi => by
    have hm := hmono_e i hi
    rw [hpv_fn i hi] at hm; unfold leftF at hm
    rwa [ite_eq_right (by unfold origF baseOrigin; interval_cases d <;> omega)] at hm
  rw [W128_sub _ _ hmono_e, ones128_mul_eq_f] at hm4
  have hw_e := allLe128_sound_f
    (fun i hi => (Nat.sub_le _ _).trans_lt ((heB i hi).trans_lt (by decide)))
    (fun _ _ => by unfold wmaxF; interval_cases d <;> split_ifs <;> decide) hm4
  have hwm_le : ∀ i < NROW, endpointF d (origF d + r * NROW + i) -
      (if i = 0 then endpointF d (origF d + r * NROW - 1) else endpointF d (origF d + r * NROW + (i - 1))) ≤
      rowWmax (passRowF d r) := fun i hi => by
    have h1 := hw_e i hi
    have h2 : wmaxF d r ≤ rowWmax (passRowF d r) := by
      unfold passRowF rowWmax wmaxF; interval_cases d <;> split_ifs <;> omega
    omega
  have hwm_q : ∀ i < NROW, endpointF d (origF d + r * NROW + i) -
      leftF d (origF d + r * NROW + i) ≤ 14 * (fineSpec d).q := fun i hi => by
    have h1 := hw_e i hi; rw [hpv_fn i hi] at h1
    have h2 : wmaxF d r ≤ 14 * (fineSpec d).q := by
      interval_cases d
      · have : (fineSpec 1).q = 5 := rfl; rw [this]; unfold wmaxF; split_ifs <;> omega
      · have : (fineSpec 2).q = 3 := rfl; rw [this]; unfold wmaxF; split_ifs <;> omega
    omega
  rw [hcl_eq] at hrun
  have hpart_pre := rowPasses_part (q := (fineSpec d).q) (r := passRowF d r)
    (prev := endpointF d (origF d + r * NROW - 1))
    (e := fun i => endpointF d (origF d + r * NROW + i)) heB hpvB hmono_e hwm_le
  have hlm_mem : ∀ p ∈ (((rowPasses (passRowF d r) (W128 (fun i => endpointF d (origF d + r * NROW + i)))
      (endpointF d (origF d + r * NROW - 1))).map fun x => (x.1, liveW9 x.1 x.2)).map
      fun p => (p.2, badP128 p.1 (fineSpec d).q (fineSpec d).invQ (fineSpec d).patQ (fineSpec d).bitsQ)),
      ∃ l_f : ℕ → ℕ, p.1 = W128 l_f ∧ ∀ i < NROW, l_f i < 2 ^ 32 := by
    obtain ⟨fs0, hflen0, hfs_spec0, _⟩ := hpart_pre
    intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have htp : t < (rowPasses (passRowF d r) (W128 (fun i => endpointF d (origF d + r * NROW + i)))
      (endpointF d (origF d + r * NROW - 1))).length := by simpa using ht
    have htf : t < fs0.length := by omega
    obtain ⟨hu, hd, hbd⟩ := hfs_spec0 t htp
    refine ⟨fun i => liveScalarW9 ((fs0[t]'htf).2 i) ((fs0[t]'htf).1 i), ?_, fun i hi => liveScalarW9_lt (hbd i hi).2.1⟩
    simp only [List.getElem_map]; rw [hu, hd, liveW9_eq (fun i hi => (hbd i hi).1) (fun i hi => (hbd i hi).2.1)]
  have hrun' : (match foldAndPack4 0 (if bF d r = 2 then mkGroupMasks 2 else mkGroupMasks 4).b
      (getCM (if bF d r = 2 then mkGroupMasks 2 else mkGroupMasks 4) 0)
      (sumGroup ((rowPasses (passRowF d r) (W128 (fun i => endpointF d (origF d + r * NROW + i)))
        (endpointF d (origF d + r * NROW - 1))).map (fun x => (x.1, liveW9 x.1 x.2)) |>.map
        (fun p => (p.2, badP128 p.1 (fineSpec d).q (fineSpec d).invQ (fineSpec d).patQ (fineSpec d).bitsQ)))
        (fineClasses d).1 (fineClasses d).2.1 (fineClasses d).2.2.1 (fineClasses d).2.2.2) with
      | some w_ => some (anchor (baseBlock + (if d = 1 then 64 else 32) * (r + 1)),
          W128 (fun i => rawEdgeF d (origF d + r * NROW + i)) >>> (128 * (NROW - 1)),
          W128 (fun i => endpointF d (origF d + r * NROW + i)) >>> (128 * (NROW - 1)), w_)
      | none => none) = some (aNext, vLastRaw, vLast, w) := by
    generalize (((rowPasses (passRowF d r) (W128 (fun i => endpointF d (origF d + r * NROW + i)))
      (endpointF d (origF d + r * NROW - 1))).map fun x => (x.1, liveW9 x.1 x.2)).map
      fun p => (p.2, badP128 p.1 (fineSpec d).q (fineSpec d).invQ (fineSpec d).patQ (fineSpec d).bitsQ)) = lm at hrun hlm_mem ⊢
    rw [hrm2, hrm4] at hrun
    by_cases hb : bF d r = 2
    · simp only [hb, ↓reduceIte] at hrun ⊢
      have hfe := fine_res_eq (Or.inl rfl) (fineClasses d).1 (fineClasses d).2.1 (fineClasses d).2.2.1 (fineClasses d).2.2.2 hlm_mem
      rw [show (mkGroupMasks 2).b = 2 from rfl]
      cases lm with
      | nil => dsimp only at hfe hrun; rwa [hfe] at hrun
      | cons p rest => cases rest with
        | nil => rcases p with ⟨l, maskQ⟩; dsimp only at hfe hrun; rwa [hfe] at hrun
        | cons p2 rest2 => dsimp only at hfe hrun; rwa [hfe] at hrun
    · simp only [hb, ↓reduceIte] at hrun ⊢
      have hfe := fine_res_eq (Or.inr rfl) (fineClasses d).1 (fineClasses d).2.1 (fineClasses d).2.2.1 (fineClasses d).2.2.2 hlm_mem
      rw [show (mkGroupMasks 4).b = 4 from rfl]
      cases lm with
      | nil => dsimp only at hfe hrun; rwa [hfe] at hrun
      | cons p rest => cases rest with
        | nil => rcases p with ⟨l, maskQ⟩; dsimp only at hfe hrun; rwa [hfe] at hrun
        | cons p2 rest2 => dsimp only at hfe hrun; rwa [hfe] at hrun
  have hrun := hrun'
  cases hfp : foldAndPack4 0 (if bF d r = 2 then mkGroupMasks 2 else mkGroupMasks 4).b
      (getCM (if bF d r = 2 then mkGroupMasks 2 else mkGroupMasks 4) 0)
      (sumGroup ((rowPasses (passRowF d r) (W128 (fun i => endpointF d (origF d + r * NROW + i)))
        (endpointF d (origF d + r * NROW - 1))).map
          (fun x => (x.1, liveW9 x.1 x.2)) |>.map
          (fun p => (p.2, badP128 p.1 (fineSpec d).q (fineSpec d).invQ (fineSpec d).patQ (fineSpec d).bitsQ)))
        (fineClasses d).1 (fineClasses d).2.1 (fineClasses d).2.2.1 (fineClasses d).2.2.2) with
  | none => rw [hfp] at hrun; cases hrun
  | some w0 =>
    rw [hfp] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨haN, hvLR, hvL, hw0⟩ := hrun
    subst haN; subst hvLR; subst hvL; subst hw0
    have hlast_W128 : ∀ (f : ℕ → ℕ), (∀ i < NROW, f i < 2 ^ 128) →
        W128 f >>> (128 * (NROW - 1)) = f (NROW - 1) := fun f hf => by
      unfold W128
      rw [Nat.shiftRight_eq_div_pow, word_split (2 ^ 128) NROW (NROW - 1) (by decide),
          ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (by rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos 128) (fun i hi => hf i (by omega))),
          zero_add, show NROW - (NROW - 1) = 1 by decide]
      simp [word]
    have h28_128 : 2 ^ 28 < 2 ^ 128 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 28 < 128)
    have hlast_raw : W128 (fun i => rawEdgeF d (origF d + r * NROW + i)) >>> (128 * (NROW - 1)) =
        rawEdgeF d (origF d + (r + 1) * NROW - 1) :=
      (hlast_W128 (fun i => rawEdgeF d (origF d + r * NROW + i))
        (fun i hi => (hraw_lt i hi).trans h28_128)).trans
        (congrArg (rawEdgeF d) (by unfold NROW; omega))
    have hlast_cl : W128 (fun i => endpointF d (origF d + r * NROW + i)) >>> (128 * (NROW - 1)) =
        endpointF d (origF d + (r + 1) * NROW - 1) :=
      (hlast_W128 (fun i => endpointF d (origF d + r * NROW + i))
        (fun i hi => (heB i hi).trans_lt ((by decide : BCUT < 2 ^ 28).trans h28_128))).trans
        (congrArg (endpointF d) (by unfold NROW; omega))
    refine ⟨rfl, hlast_raw, hlast_cl, hmono_r, ?_⟩
    set sp := fineSpec d
    set cls := fineClasses d
    have hsp_props : 3 ≤ sp.q ∧ sp.q ≤ 52 ∧ Odd sp.q ∧ 2 ^ 32 ≤ sp.q * sp.invQ ∧
        sp.q * sp.invQ < 2 ^ 32 + sp.q ∧ sp.invQ ≤ 2 ^ 32 ∧ sp.bitsQ ≤ 6 ∧ sp.q ≤ 2 ^ sp.bitsQ ∧
        sp.patQ <<< (2 ^ sp.bitsQ - 1) < 2 ^ 128 ∧ sp.patQ = mkModPat sp.q ∧
        (∀ r < sp.q, sp.patQ <<< r < 2 ^ 128) ∧
        (1 ≤ cls.1 ∧ cls.1 < sp.q) ∧ (1 ≤ cls.2.1 ∧ cls.2.1 < sp.q) ∧
        (1 ≤ cls.2.2.1 ∧ cls.2.2.1 < sp.q) ∧ (1 ≤ cls.2.2.2 ∧ cls.2.2.2 < sp.q) := by
      dsimp only [sp, cls, fineSpec, fineClasses]
      interval_cases d
      · refine ⟨by decide, by decide, ⟨2, by decide⟩, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, fun r hr => ?_, by decide, by decide, by decide, by decide⟩
        change r < 5 at hr; interval_cases r <;> decide
      · refine ⟨by decide, by decide, ⟨1, by decide⟩, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, fun r hr => ?_, by decide, by decide, by decide, by decide⟩
        change r < 3 at hr; interval_cases r <;> decide
    obtain ⟨hq3, hq52, hodd, hinv1, hinv2, hinv3, hbits, hqb, hpatsh, hmkpat, hpatlt,
      ha1, ha2, ha3, ha4⟩ := hsp_props
    have hpatOk : modPatOk sp.q sp.patQ := modPatOk_of_eq (by omega) hmkpat.symm
    have hpart := rowPasses_part (q := sp.q) (r := passRowF d r)
      (prev := endpointF d (origF d + r * NROW - 1))
      (e := fun i => endpointF d (origF d + r * NROW + i)) heB hpvB hmono_e hwm_le
    obtain ⟨fs, hflen, hfs_spec, hfs_sum⟩ := hpart
    set ps := rowPasses (passRowF d r) (W128 (fun i => endpointF d (origF d + r * NROW + i)))
      (endpointF d (origF d + r * NROW - 1))
    have hlm_eq : (ps.map fun x => (x.1, liveW9 x.1 x.2)).map
        (fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)) =
        ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ) := by
      rw [List.map_map]; rfl
    rw [hlm_eq] at hfp
    have hsg : sumGroup (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ))
        cls.1 cls.2.1 cls.2.2.1 cls.2.2.2 =
        W128 (pack4Fn 4
          (fun i => cntW9 sp.q (leftF d (origF d + r * NROW + i)) (endpointF d (origF d + r * NROW + i)) cls.1)
          (fun i => cntW9 sp.q (leftF d (origF d + r * NROW + i)) (endpointF d (origF d + r * NROW + i)) cls.2.1)
          (fun i => cntW9 sp.q (leftF d (origF d + r * NROW + i)) (endpointF d (origF d + r * NROW + i)) cls.2.2.1)
          (fun i => cntW9 sp.q (leftF d (origF d + r * NROW + i)) (endpointF d (origF d + r * NROW + i)) cls.2.2.2)) := by
      unfold sumGroup
      let el := (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)).map
        fun p => extract4 p.1 p.2 cls.1 cls.2.1 cls.2.2.1 cls.2.2.2
      let fp : ℕ → (ℕ → ℕ) × (ℕ → ℕ) := fun t => if h : t < fs.length then fs[t] else (fun _ => 0, fun _ => 0)
      have hel : ∀ t (ht : t < el.length), el[t] = W128 (fun i =>
          cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) cls.1 +
          16 * cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) cls.2.1 +
          256 * cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) cls.2.2.1 +
          4096 * cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) cls.2.2.2) := by
        intro t ht
        have htp : t < ps.length := by simp [el] at ht; exact ht
        have htf : t < fs.length := by omega
        obtain ⟨hu, hd, hbd⟩ := hfs_spec t htp
        simp only [el, List.getElem_map]
        rw [hu, hd,
            liveW9_eq (fun i hi => (hbd i hi).1) (fun i hi => (hbd i hi).2.1),
            badP128_eq (fun i hi => (hbd i hi).1) (by omega) hq52 hinv1 hinv2 hinv3
              hbits hqb hpatsh]
        have hsub : ∀ i < NROW, (fs[t]'htf).1 i - ((fs[t]'htf).1 i - (fs[t]'htf).2 i) = (fs[t]'htf).2 i :=
          fun i hi => Nat.sub_sub_self (hbd i hi).2.2
        rw [show W128 (fun i => liveScalarW9 ((fs[t]'htf).2 i) ((fs[t]'htf).1 i)) =
            W128 (fun i => liveScalarW9 ((fs[t]'htf).1 i - ((fs[t]'htf).1 i - (fs[t]'htf).2 i)) ((fs[t]'htf).1 i)) from
            word_congr fun i hi => by rw [hsub i hi]]
        refine (extract4_eq hq3 hq52 hodd hpatOk hpatlt ha1 ha2 ha3 ha4
          (fun i _ => Nat.sub_le _ _) (fun i hi => by rw [hsub i hi]; exact (hbd i hi).2.1)).trans ?_
        exact word_congr fun i _ => by simp only [fp, dite_eq_left htf]
      rw [show List.foldl (fun acc p => acc + extract4 p.1 p.2 cls.1 cls.2.1 cls.2.2.1 cls.2.2.2) 0
          (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)) = el.foldl (· + ·) 0 from
          (List.foldl_map ..).symm]
      rw [foldl_add_W128 el _ hel]
      refine word_congr fun i hi => ?_
      unfold pack4Fn; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hre : ∀ a, (∑ t : Fin el.length, cntW9 sp.q ((fp t.val).1 i - (fp t.val).2 i) ((fp t.val).1 i) a) =
          cntW9 sp.q (leftF d (origF d + r * NROW + i)) (endpointF d (origF d + r * NROW + i)) a := fun a => by
        rw [← hpv_fn i hi, ← hfs_sum a i hi]
        have helf : el.length = fs.length := by simp [el, hflen]
        refine Finset.sum_bij (fun t _ => ⟨t.val, by omega⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun s _ => ⟨⟨s.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
          (fun t _ => by dsimp only [fp]; rw [dif_pos (by omega : t.val < fs.length)])
      rw [hre, hre, hre, hre]; try norm_num
    rw [hsg] at hfp
    have hcnt16 : ∀ a, ∀ i < NROW, cntW9 sp.q (leftF d (origF d + r * NROW + i))
        (endpointF d (origF d + r * NROW + i)) a < 16 := fun a i hi =>
      cntW9_cell_lt16_fine hq3 hodd (hwm_q i hi)
    have hgm_eq : (if bF d r = 2 then mkGroupMasks 2 else mkGroupMasks 4) = mkGroupMasks (bF d r) := by
      unfold bF; interval_cases d <;> split_ifs <;> first | rfl | omega
    rw [hgm_eq] at hfp
    have hb_mem : bF d r = 1 ∨ bF d r = 2 ∨ bF d r = 4 := by
      unfold bF; interval_cases d <;> split_ifs <;> omega
    have hres := foldAndPack4_spec (sh := 0) (b := bF d r) (by decide) hb_mem
      (fun i hi => ⟨hcnt16 _ i hi, hcnt16 _ i hi, hcnt16 _ i hi, hcnt16 _ i hi⟩) hfp
    simpa only [FineRowValid, sp, cls, rowLenQ, NROW, Nat.shiftRight_zero, pow_zero, Finset.sum_range_one, mul_one, add_zero] using hres



noncomputable def FineChunkOk (d r0 cnt aEnd prEnd pvEnd : ℕ) (rows : List ℕ) : Prop :=
  FineStateOk d (r0 + cnt) aEnd prEnd pvEnd ∧
  rows.length = cnt ∧
  (∀ t < cnt, ∀ i < NROW,
    endpointF d (origF d + (r0 + t) * NROW + i - 1) ≤ endpointF d (origF d + (r0 + t) * NROW + i)) ∧
  (∀ t < cnt, FineRowValid d (r0 + t) (rows.getD t 0))


theorem fineStateOk_zero {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    FineStateOk d 0 (rowAnc 0).1 (rowAnc 0).2.1 (rowAnc 0).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (rowAnc_spec 0 (by decide)).1
    rw [mul_zero, add_zero]
    exact (by simpa only [mul_zero, add_zero] using h0)
  · have h0 := (rowAnc_spec 0 (by decide)).2.1
    have hidx : origF d + 0 * NROW - 1 = 2 ^ d * (baseOrigin - 1) + (2 ^ d - 1) := by
      unfold origF baseOrigin; interval_cases d <;> decide
    rw [hidx, rawEdgeF_coarse]
    have h0' : baseOrigin + 0 * NROW - 1 = baseOrigin - 1 := by omega
    rwa [h0'] at h0
  · have h0 := (rowAnc_spec 0 (by decide)).2.2.1
    have hidx : origF d + 0 * NROW - 1 = 2 ^ d * (baseOrigin - 1) + (2 ^ d - 1) := by
      unfold origF baseOrigin; interval_cases d <;> decide
    rw [hidx, endpointF_coarse]
    unfold left0 at h0
    rw [ite_eq_right (by unfold baseOrigin; decide)] at h0
    simpa only [zero_mul, add_zero] using h0


theorem extractFineChunkF_sound {d cnt r0 a0 pr0 pv0 aEnd prEnd pvEnd : ℕ} {rows : List ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hbound : r0 + cnt ≤ nRowsF d)
    (hinit : FineStateOk d r0 a0 pr0 pv0)
    (hrun : extractFineChunkF d cnt r0 a0 pr0 pv0 = some (aEnd, prEnd, pvEnd, rows)) :
    FineChunkOk d r0 cnt aEnd prEnd pvEnd rows := by
  have haux : ∀ (rem r a pr pv : ℕ) (acc : List ℕ),
      r + rem = r0 + cnt → acc.length = r - r0 → r0 ≤ r →
      FineStateOk d r a pr pv →
      (∀ t < r - r0, ∀ i < NROW,
        endpointF d (origF d + (r0 + t) * NROW + i - 1) ≤ endpointF d (origF d + (r0 + t) * NROW + i)) →
      (∀ t < r - r0, FineRowValid d (r0 + t) (acc.reverse.getD t 0)) →
      extractFineChunkLoop d rem r a pr pv acc = some (aEnd, prEnd, pvEnd, rows) →
      FineChunkOk d r0 cnt aEnd prEnd pvEnd rows := by
    intro rem; induction rem with
    | zero =>
      intro r a pr pv acc hsum halen hge hst hmono hacc hloop
      simp only [extractFineChunkLoop, Option.some.injEq, Prod.mk.injEq] at hloop
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hloop
      have hr : r = r0 + cnt := by omega
      subst hr
      refine ⟨hst, by simp [halen], fun t ht => hmono t (by omega), fun t ht => hacc t (by omega)⟩
    | succ rem ih =>
      intro r a pr pv acc hsum halen hge hst hmono hacc hloop
      rw [extractFineChunkLoop] at hloop
      split at hloop
      · rename_i a1 pr1 pv1 w hrw
        obtain ⟨ha0, hpr0, hpv0⟩ := hst
        rw [ha0, hpr0, hpv0] at hrw
        obtain ⟨ha1, hpr1, hpv1, hmr, hfv⟩ := extractFineRowF_sound hd1 hd2 (by omega) rfl rfl hrw
        refine ih (r + 1) a1 pr1 pv1 (w :: acc) (by omega) (by simp [halen]; omega) (by omega)
          ⟨ha1, hpr1, hpv1⟩ ?_ ?_ hloop
        · intro t ht
          by_cases hlt : t < r - r0
          · exact hmono t hlt
          · have hteq : r0 + t = r := by omega
            rw [hteq]; exact hmr
        · intro t ht
          simp only [List.reverse_cons]
          by_cases hlt : t < r - r0
          · rw [List.getD_eq_getElem _ _ (by simp [halen]; omega),
                List.getElem_append_left (by simp [halen]; omega)]
            have := hacc t hlt
            rwa [List.getD_eq_getElem _ _ (by simp [halen]; omega)] at this
          · have hteq : t = acc.length := by omega
            have hr0t : r0 + t = r := by omega
            rw [hr0t, List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            simpa [hteq] using hfv
      · cases hloop
  exact haux cnt r0 a0 pr0 pv0 [] rfl (by simp) le_rfl hinit (fun _ h => by omega) (fun _ h => by omega) hrun


theorem fineChunkOk_append {d r0 c1 c2 a1 pr1 pv1 a2 pr2 pv2 : ℕ} {rs1 rs2 : List ℕ}
    (h1 : FineChunkOk d r0 c1 a1 pr1 pv1 rs1)
    (h2 : FineChunkOk d (r0 + c1) c2 a2 pr2 pv2 rs2) :
    FineChunkOk d r0 (c1 + c2) a2 pr2 pv2 (rs1 ++ rs2) := by
  obtain ⟨_, hl1, hm1, hf1⟩ := h1
  obtain ⟨hst2, hl2, hm2, hf2⟩ := h2
  refine ⟨by rwa [← Nat.add_assoc], by simp [hl1, hl2], ?_, ?_⟩
  · intro t ht i hi
    by_cases hlt : t < c1
    · exact hm1 t hlt i hi
    · have h := hm2 (t - c1) (by omega) i hi
      rwa [show r0 + c1 + (t - c1) = r0 + t by omega] at h
  · intro t ht
    by_cases hlt : t < c1
    · rw [List.getD_eq_getElem _ _ (by simp [hl1, hl2]; omega),
          List.getElem_append_left (by omega)]
      have := hf1 t hlt
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    · rw [List.getD_eq_getElem _ _ (by simp [hl1, hl2]; omega),
          List.getElem_append_right (by omega)]
      have := hf2 (t - c1) (by omega)
      rw [show r0 + c1 + (t - c1) = r0 + t by omega,
          List.getD_eq_getElem _ _ (by omega)] at this
      simpa [hl1] using this


theorem fineChunkOk_full {d aEnd prEnd pvEnd : ℕ} {rows : List ℕ}
    (h : FineChunkOk d 0 (nRowsF d) aEnd prEnd pvEnd rows) :
    rows.length = nRowsF d ∧
    (∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1)) ∧
    ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0) := by
  obtain ⟨_, hlen, hm_all, hf_all⟩ := h
  refine ⟨hlen, ?_, fun r hr => by simpa using hf_all r hr⟩
  intro k hk1 hk2
  let idx := k + 1 - origF d
  have hidx : idx < nRowsF d * NROW := by omega
  have hstep := hm_all (idx / NROW) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (idx % NROW) (Nat.mod_lt idx (by decide))
  have heq : origF d + (0 + idx / NROW) * NROW + idx % NROW = k + 1 := by
    simp only [zero_add]
    have hdm := Nat.div_add_mod idx NROW; rw [mul_comm] at hdm; omega
  rwa [heq, Nat.add_sub_cancel] at hstep


theorem fine_fold_map {β : Type} (xs : List (List ℕ)) (fn : List ℕ → β) :
    (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) 0 = xs.flatten.length := by
  have hgen : ∀ v, (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) v = v + xs.flatten.length := by
    induction xs with
    | nil => intro v; simp
    | cons a tl ih => intro v; simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]; rw [ih]; omega
  simpa using hgen 0


theorem fine_slab_expand {slabPow b w r0 cnt : ℕ} {sub : List ℕ}
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hsp : slabPow ≤ 4) (hb : b = 2 ∨ b = 4) (hw : 16 ≤ w) (hcnt : cnt ≤ 1024)
    (hsubl : sub.length = cnt)
    (hrows : ∀ r (hr : r < cnt),
      sub[r]'(hsubl.symm ▸ hr) = word (2 ^ (4 * b)) NROW (fun j =>
        pack4Fn b f0 f1 f2 f3 ((r0 + r) * NROW + j)))
    (hlt : ∀ i < cnt * NROW,
      f0 (r0 * NROW + i) < 2 ^ b ∧ f1 (r0 * NROW + i) < 2 ^ b ∧
      f2 (r0 * NROW + i) < 2 ^ b ∧ f3 (r0 * NROW + i) < 2 ^ b) :
    (catVarTree (w * NROW) 10 ((catFineSlabs slabPow b sub).map fun p =>
      (p.1, expandFast w (4 * b) (15 + slabPow) (mkExpandMasks w (4 * b) (15 + slabPow) 1) p.2))).2 =
    word (2 ^ w) (cnt * NROW) (fun i => pack4Fn b f0 f1 f2 f3 (r0 * NROW + i)) := by
  have hk_pos : 0 < 1 <<< slabPow := by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos slabPow
  have hk_eq : 1 <<< slabPow = 2 ^ slabPow := Nat.one_shiftLeft slabPow
  have hcf := chunksOf_flatten (1 <<< slabPow) hk_pos 1024 sub (by
    have h1 : 1 ≤ 1 <<< slabPow := hk_pos; nlinarith)
  set cls := chunksOf (1 <<< slabPow) 1024 sub
  set dOut := 15 + slabPow
  set ps := (catFineSlabs slabPow b sub).map fun p =>
    (p.1, expandFast w (4 * b) dOut (mkExpandMasks w (4 * b) dOut 1) p.2)
  have hps_eq : ps = cls.map fun sl =>
      (sl.length, expandFast w (4 * b) dOut (mkExpandMasks w (4 * b) dOut 1) (catTree (4 * b * NROW) sl).2) := by
    dsimp only [ps, catFineSlabs]; rw [List.map_map]; rfl
  have hslab_get : ∀ s (hs : s < cls.length) i (hi : i < (cls[s]'hs).length),
      let off := (cls.take s).flatten.length
      ∃ (hlt' : off + i < cnt), (cls[s]'hs)[i]'hi = sub[off + i]'(hsubl.symm ▸ hlt') := by
    intro s hs i hi off
    have hspl : cls = cls.take s ++ cls[s]'hs :: cls.drop (s + 1) := by
      have := List.take_append_drop s cls; rw [List.drop_eq_getElem_cons hs] at this; exact this.symm
    have hfl2 : sub = ((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten := by
      rw [← hcf.1]; conv_lhs => rw [hspl]
      rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
    have hlen_ge : off + (cls[s]'hs).length ≤ cnt := by
      have := congrArg List.length hfl2; simp only [hsubl, List.length_append] at this; omega
    refine ⟨by omega, ?_⟩
    have heq : sub[off + i]'(by rw [hsubl]; omega) =
        (((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten)[off + i]'(by simp only [List.length_append]; omega) := by
      congr 1
    rw [heq, List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega : off ≤ off + i)]
    congr 1; omega
  have hcv := catVar_spec w NROW ps (fun i => pack4Fn b f0 f1 f2 f3 (r0 * NROW + i)) (fun idx hidx => by
    have hidx' : idx < cls.length := by rw [hps_eq, List.length_map] at hidx; exact hidx
    have htake : (ps.take idx).foldl (fun acc p => acc + p.1) 0 = (cls.take idx).flatten.length := by
      rw [hps_eq, ← List.map_take]; exact fine_fold_map (cls.take idx) _
    dsimp only; rw [htake]
    set sl := cls[idx]'hidx'
    set off := (cls.take idx).flatten.length
    have hsl_le : sl.length ≤ 2 ^ slabPow := by
      rw [← hk_eq]; exact hcf.2 sl (List.getElem_mem hidx')
    have hps_idx : ps[idx]'hidx = (sl.length, expandFast w (4 * b) dOut (mkExpandMasks w (4 * b) dOut 1) (catTree (4 * b * NROW) sl).2) := by
      simp only [hps_eq, List.getElem_map]; rfl
    rw [hps_idx]
    have hcat := catTree_spec (4 * b) NROW sl (fun i => pack4Fn b f0 f1 f2 f3 ((r0 + off) * NROW + i)) (fun i hi => by
      obtain ⟨hlt', hgi⟩ := hslab_get idx hidx' i hi
      rw [hgi, hrows (off + i) hlt']
      exact word_congr fun j _ => congrArg (pack4Fn b f0 f1 f2 f3) (by ring))
    have hle_pow : sl.length * NROW ≤ 2 ^ dOut := by
      have hN : NROW = 2 ^ 15 := by decide
      rw [hN, show dOut = 15 + slabPow by rfl, pow_add, mul_comm (2 ^ 15)]
      exact Nat.mul_le_mul_right _ hsl_le
    have hpack_lt : ∀ i < sl.length * NROW, pack4Fn b f0 f1 f2 f3 ((r0 + off) * NROW + i) < 2 ^ (4 * b) := fun i hi => by
      have hidx_lt : off * NROW + i < cnt * NROW := by
        have hfl2 : off + sl.length ≤ cnt := by
          have hspl : cls = cls.take idx ++ sl :: cls.drop (idx + 1) := by
            have := List.take_append_drop idx cls; rw [List.drop_eq_getElem_cons hidx'] at this; exact this.symm
          have hfl : sub = ((cls.take idx).flatten ++ sl) ++ (cls.drop (idx + 1)).flatten := by
            rw [← hcf.1]; conv_lhs => rw [hspl]
            rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
          have := congrArg List.length hfl; simp only [hsubl, List.length_append] at this; omega
        have := Nat.mul_le_mul_right NROW hfl2; rw [add_mul] at this; omega
      have h4 := hlt (off * NROW + i) hidx_lt
      rw [show (r0 + off) * NROW + i = r0 * NROW + (off * NROW + i) by ring]
      unfold pack4Fn
      rcases hb with rfl | rfl <;> omega
    rw [hcat.2, word_pad_zeros_fu (2 ^ (4 * b)) (sl.length * NROW) (2 ^ dOut) hle_pow]
    rw [expandFast_word (S := w) (w := 4 * b) (d := dOut) (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> omega) _ (fun i _ => by
        split_ifs with hi
        · exact hpack_lt i hi
        · exact Nat.two_pow_pos _)]
    rw [← word_pad_zeros_fu (2 ^ w) (sl.length * NROW) (2 ^ dOut) hle_pow]
    exact word_congr fun i _ => congrArg (pack4Fn b f0 f1 f2 f3) (by ring))
  rw [catVarTree_eq, hcv.2]
  have htot : ps.foldl (fun acc p => acc + p.1) 0 = cnt := by
    rw [hps_eq, fine_fold_map, hcf.1, hsubl]
  rw [htot]


theorem fine_slab_fold_sh1 {d b r0 cnt : ℕ} {sub : List ℕ}
    {f0 f1 f2 f3 : ℕ → ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hb : b = 2 ∨ b = 4) (hcnt : cnt ≤ 1024)
    (hsubl : sub.length = cnt)
    (hrows : ∀ r (hr : r < cnt),
      sub[r]'(hsubl.symm ▸ hr) = word (2 ^ (4 * b)) NROW (fun j =>
        pack4Fn b f0 f1 f2 f3 ((r0 + r) * NROW + j)))
    (hlt : ∀ i < cnt * NROW,
      f0 (r0 * NROW + i) < 2 ^ b ∧ f1 (r0 * NROW + i) < 2 ^ b ∧
      f2 (r0 * NROW + i) < 2 ^ b ∧ f3 (r0 * NROW + i) < 2 ^ b)
    (c : ℕ) (hc : c < 4) :
    let dsh := 2
    let laneCnt := NROW / 4
    let nOut := 16 * laneCnt
    let dOut := 17
    let S := (4 * b) * 2 ^ dsh
    let cm := mkCompactMasks S 16 nOut 0 dOut
    let sm := repW (4 * b) (16 * NROW) (2 ^ b - 1)
    let fc (i : ℕ) := if c = 0 then f0 i else if c = 1 then f1 i else if c = 2 then f2 i else f3 i
    (catVarTree (16 * laneCnt) 10 ((catFineSlabs 4 b sub).map fun p =>
      (p.1, compactWithMasks S 16 0 cm (foldInPlace (4 * b) (16 * NROW) dsh ((p.2 >>> (c * b)) &&& sm))))).2 =
    word (2 ^ 16) (cnt * laneCnt) (fun s =>
      ∑ u ∈ range (2 ^ dsh), fc (r0 * NROW + (s * 2 ^ dsh + u))) := by
  intro dsh laneCnt nOut dOut S cm sm fc
  have hcf := chunksOf_flatten 16 (by decide) 1024 sub (by omega)
  set cls := chunksOf 16 1024 sub
  set ps := (catFineSlabs 4 b sub).map fun p =>
    (p.1, compactWithMasks S 16 0 cm (foldInPlace (4 * b) (16 * NROW) dsh ((p.2 >>> (c * b)) &&& sm)))
  have hps_eq : ps = cls.map fun sl =>
      (sl.length, compactWithMasks S 16 0 cm (foldInPlace (4 * b) (16 * NROW) dsh
        (((catTree (4 * b * NROW) sl).2 >>> (c * b)) &&& sm))) := by
    dsimp only [ps, catFineSlabs]; rw [List.map_map]; rfl
  have hslab_get : ∀ s (hs : s < cls.length) i (hi : i < (cls[s]'hs).length),
      let off := (cls.take s).flatten.length
      ∃ (hlt' : off + i < cnt), (cls[s]'hs)[i]'hi = sub[off + i]'(hsubl.symm ▸ hlt') := by
    intro s hs i hi off
    have hspl : cls = cls.take s ++ cls[s]'hs :: cls.drop (s + 1) := by
      have := List.take_append_drop s cls; rw [List.drop_eq_getElem_cons hs] at this; exact this.symm
    have hfl2 : sub = ((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten := by
      rw [← hcf.1]; conv_lhs => rw [hspl]
      rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
    have hlen_ge : off + (cls[s]'hs).length ≤ cnt := by
      have := congrArg List.length hfl2; simp only [hsubl, List.length_append] at this; omega
    refine ⟨by omega, ?_⟩
    have heq : sub[off + i]'(by rw [hsubl]; omega) =
        (((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten)[off + i]'(by simp only [List.length_append]; omega) := by
      congr 1
    rw [heq, List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega : off ≤ off + i)]
    congr 1; omega
  have hN_eq : 16 * NROW = nOut * 2 ^ dsh := by
    dsimp only [nOut, laneCnt, dsh]; unfold NROW; interval_cases d <;> decide
  have hnOut_pow : nOut = 2 ^ dOut := by
    dsimp only [nOut, laneCnt, dOut, dsh]; unfold NROW; interval_cases d <;> decide
  have hlane_mul : laneCnt * 2 ^ dsh = NROW := by
    dsimp only [laneCnt, dsh]; unfold NROW; interval_cases d <;> decide
  have hcv := catVar_spec 16 laneCnt ps
    (fun s => ∑ u ∈ range (2 ^ dsh), fc (r0 * NROW + (s * 2 ^ dsh + u))) (fun idx hidx => by
    have hidx' : idx < cls.length := by rw [hps_eq, List.length_map] at hidx; exact hidx
    have htake : (ps.take idx).foldl (fun acc p => acc + p.1) 0 = (cls.take idx).flatten.length := by
      rw [hps_eq, ← List.map_take]; exact fine_fold_map (cls.take idx) _
    dsimp only; rw [htake]
    set sl := cls[idx]'hidx'
    set off := (cls.take idx).flatten.length
    have hsl_le : sl.length ≤ 16 := hcf.2 sl (List.getElem_mem hidx')
    have hps_idx : ps[idx]'hidx = (sl.length, compactWithMasks S 16 0 cm
        (foldInPlace (4 * b) (16 * NROW) dsh (((catTree (4 * b * NROW) sl).2 >>> (c * b)) &&& sm))) := by
      simp only [hps_eq, List.getElem_map]; rfl
    rw [hps_idx]
    have hfl_le : off + sl.length ≤ cnt := by
      have hspl : cls = cls.take idx ++ sl :: cls.drop (idx + 1) := by
        have := List.take_append_drop idx cls; rw [List.drop_eq_getElem_cons hidx'] at this; exact this.symm
      have hfl : sub = ((cls.take idx).flatten ++ sl) ++ (cls.drop (idx + 1)).flatten := by
        rw [← hcf.1]; conv_lhs => rw [hspl]
        rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
      have := congrArg List.length hfl; simp only [hsubl, List.length_append] at this; omega
    have hcat := catTree_spec (4 * b) NROW sl (fun i => pack4Fn b f0 f1 f2 f3 ((r0 + off) * NROW + i)) (fun i hi => by
      obtain ⟨hlt', hgi⟩ := hslab_get idx hidx' i hi
      rw [hgi, hrows (off + i) hlt']
      exact word_congr fun j _ => congrArg (pack4Fn b f0 f1 f2 f3) (by ring))
    have hle_sl : sl.length * NROW ≤ 16 * NROW := Nat.mul_le_mul_right _ hsl_le
    let g0 (i : ℕ) := if i < sl.length * NROW then f0 ((r0 + off) * NROW + i) else 0
    let g1 (i : ℕ) := if i < sl.length * NROW then f1 ((r0 + off) * NROW + i) else 0
    let g2 (i : ℕ) := if i < sl.length * NROW then f2 ((r0 + off) * NROW + i) else 0
    let g3 (i : ℕ) := if i < sl.length * NROW then f3 ((r0 + off) * NROW + i) else 0
    have hpad_pack : word (2 ^ (4 * b)) (sl.length * NROW) (fun i => pack4Fn b f0 f1 f2 f3 ((r0 + off) * NROW + i)) =
        word (2 ^ (4 * b)) (16 * NROW) (pack4Fn b g0 g1 g2 g3) := by
      rw [word_pad_zeros_fu (2 ^ (4 * b)) (sl.length * NROW) (16 * NROW) hle_sl]
      exact word_congr fun i _ => by
        dsimp only [g0, g1, g2, g3, pack4Fn]; split_ifs <;> simp
    have hglt : ∀ i < 16 * NROW, g0 i < 2 ^ b ∧ g1 i < 2 ^ b ∧ g2 i < 2 ^ b ∧ g3 i < 2 ^ b := fun i _ => by
      dsimp only [g0, g1, g2, g3]
      split_ifs with hi
      · have hidx_lt : off * NROW + i < cnt * NROW := by
          have := Nat.mul_le_mul_right NROW hfl_le; rw [add_mul] at this; omega
        have h4 := hlt (off * NROW + i) hidx_lt
        rwa [show (r0 + off) * NROW + i = r0 * NROW + (off * NROW + i) by ring]
      · exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b⟩
    have hslot := extract_pack4_slot (b := b) (t := c) (n := 16 * NROW)
      (by rcases hb with rfl | rfl <;> decide) hc hglt
    rw [hcat.2, hpad_pack, show sm = repW (4 * b) (16 * NROW) (2 ^ b - 1) from rfl, hslot]
    let gc (i : ℕ) := if c = 0 then g0 i else if c = 1 then g1 i else if c = 2 then g2 i else g3 i
    have hgc_lt : ∀ i < nOut * 2 ^ dsh, gc i < 2 ^ (4 * b) := fun i hi => by
      have h4 := hglt i (hN_eq.symm ▸ hi)
      have hb_le : 2 ^ b ≤ 2 ^ (4 * b) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [gc]; split_ifs <;> omega
    have hfold := foldInPlace_word dsh (4 * b) nOut gc (by rcases hb with rfl | rfl <;> decide) hgc_lt
    rw [← hN_eq] at hfold
    change compactWithMasks S 16 0 cm (foldInPlace (4 * b) (16 * NROW) dsh (word (2 ^ (4 * b)) (16 * NROW) gc)) = _
    rw [hfold]
    dsimp only [cm]; rw [hnOut_pow, compactWithMasks_zero]
    rw [compactN_word (S := S) (w := 16) (d := dOut) (by decide)
      (by dsimp only [S, dsh]; rcases hb with rfl | rfl <;> interval_cases d <;> decide)
      (by dsimp only [dOut, dsh]; interval_cases d <;> decide) _ (fun j _ => by
        have hsum : (∑ u ∈ range (2 ^ dsh), gc (j * 2 ^ dsh + u)) ≤ ∑ _u ∈ range (2 ^ dsh), 15 :=
          Finset.sum_le_sum fun u _ => by
            have h4 : gc (j * 2 ^ dsh + u) < 16 := by
              by_cases hi : j * 2 ^ dsh + u < 16 * NROW
              · have := hglt _ hi; have hble : 2 ^ b ≤ 16 := by rcases hb with rfl | rfl <;> decide
                dsimp only [gc]; split_ifs <;> omega
              · have hnot : ¬ (j * 2 ^ dsh + u < sl.length * NROW) := by omega
                dsimp only [gc, g0, g1, g2, g3]
                rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot]
                split_ifs <;> decide
            omega
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
        have h2d : 2 ^ dsh ≤ 8 := by dsimp only [dsh]; interval_cases d <;> decide
        omega)]
    rw [← hnOut_pow]
    have hle_out : sl.length * laneCnt ≤ nOut := Nat.mul_le_mul_right laneCnt hsl_le
    symm; rw [word_pad_zeros_fu (2 ^ 16) (sl.length * laneCnt) nOut hle_out]
    refine word_congr fun j _ => ?_
    by_cases hj : j < sl.length * laneCnt
    · rw [ite_eq_left hj]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_range.mp hu
      have hin : j * 2 ^ dsh + u < sl.length * NROW := by
        have h1 : (j + 1) * 2 ^ dsh ≤ sl.length * laneCnt * 2 ^ dsh := Nat.mul_le_mul_right _ hj
        rw [mul_assoc, hlane_mul, add_mul, one_mul] at h1; omega
      have hidx_eq : (r0 + off) * NROW + (j * 2 ^ dsh + u) = r0 * NROW + ((off * laneCnt + j) * 2 ^ dsh + u) := by
        rw [add_mul, add_mul, mul_assoc off, hlane_mul]; ring
      dsimp only [gc, g0, g1, g2, g3, fc]
      rw [ite_eq_left hin, ite_eq_left hin, ite_eq_left hin, ite_eq_left hin, hidx_eq]
    · rw [ite_eq_right hj]; symm; apply Finset.sum_eq_zero; intro u _
      have hout : ¬ (j * 2 ^ dsh + u < sl.length * NROW) := by
        have h1 : sl.length * NROW = sl.length * laneCnt * 2 ^ dsh := by rw [mul_assoc, hlane_mul]
        have h2 : sl.length * laneCnt * 2 ^ dsh ≤ j * 2 ^ dsh := Nat.mul_le_mul_right _ (by omega)
        omega
      dsimp only [gc, g0, g1, g2, g3]; split_ifs <;> rfl)
  rw [catVarTree_eq, hcv.2]
  have htot : ps.foldl (fun acc p => acc + p.1) 0 = cnt := by
    rw [hps_eq, fine_fold_map, hcf.1, hsubl]
  rw [htot]

end
end Fine35
end F260
