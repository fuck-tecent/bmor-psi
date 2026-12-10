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
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP08

open scoped BigOperators
noncomputable section

namespace F260
namespace Stream
noncomputable section
open Finset PackedWord WheelCert HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
theorem unpackW_quad {w : ℕ} (hw : 16 ≤ w) (hw20 : w ≤ 20) {f0 f1 f2 f3 : ℕ → ℕ}
    (h0 : ∀ u < KW, f0 u < 2 ^ w) (h1 : ∀ u < KW, f1 u < 2 ^ w)
    (h2 : ∀ u < KW, f2 u < 2 ^ w) (h3 : ∀ u < KW, f3 u < 2 ^ w) :
    let mW := repW 128 KW (((1 : ℕ) <<< w) - 1)
    let z := word (2 ^ 128) KW (fun u => f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u + 2 ^ (3 * w) * f3 u)
    z &&& mW = word (2 ^ 128) KW f0 ∧
    (z >>> w) &&& mW = word (2 ^ 128) KW f1 ∧
    (z >>> (2 * w)) &&& mW = word (2 ^ 128) KW f2 ∧
    (z >>> (3 * w)) &&& mW = word (2 ^ 128) KW f3 := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hp2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
  have hp3 : 2 ^ (3 * w) = 2 ^ w * (2 ^ w * 2 ^ w) := by rw [show 3 * w = w + (w + w) by omega, pow_add, pow_add]
  have h2w : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
  have hlt : ∀ u < KW, f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u + 2 ^ (3 * w) * f3 u < 2 ^ 128 := fun u hu => by
    have a0 := h0 u hu; have a1 := h1 u hu; have a2 := h2 u hu; have a3 := h3 u hu
    have h4w : 2 ^ (4 * w) ≤ 2 ^ 80 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpack : f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u + 2 ^ (3 * w) * f3 u < 2 ^ (4 * w) := by
      have hbc : f2 u + 2 ^ w * f3 u < 2 ^ (2 * w) := by rw [hp2]; nlinarith
      have habc : f1 u + 2 ^ w * (f2 u + 2 ^ w * f3 u) < 2 ^ (3 * w) := by
        rw [show 3 * w = w + 2 * w by omega, pow_add]; nlinarith
      have hall : f0 u + 2 ^ w * (f1 u + 2 ^ w * (f2 u + 2 ^ w * f3 u)) < 2 ^ (4 * w) := by
        rw [show 4 * w = w + 3 * w by omega, pow_add]; nlinarith
      have hre : f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u + 2 ^ (3 * w) * f3 u =
          f0 u + 2 ^ w * (f1 u + 2 ^ w * (f2 u + 2 ^ w * f3 u)) := by rw [hp2, hp3]; ring
      rwa [hre]
    exact lt_of_lt_of_le hpack (h4w.trans (by decide))
  have hm : repW 128 KW (((1 : ℕ) <<< w) - 1) = word (2 ^ 128) KW (fun _ => 2 ^ w - 1) := by
    rw [Nat.one_shiftLeft]; exact repW_eq 128 KW (2 ^ w - 1) (by decide)
  have hre_u : ∀ u, f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u + 2 ^ (3 * w) * f3 u =
      f0 u + 2 ^ w * (f1 u + 2 ^ w * (f2 u + 2 ^ w * f3 u)) := fun u => by rw [hp2, hp3]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm, word_and _ _ hlt (fun _ _ => by omega)]
    exact word_congr fun u hu => by
      rw [hre_u u, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h0 u hu)]
  · rw [hm, word_shift_mask (w := 128) (s := w) (k := w) _ hlt (by omega)]
    exact word_congr fun u hu => by
      rw [hre_u u, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (h0 u hu),
          zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h1 u hu)]
  · rw [hm, word_shift_mask (w := 128) (s := 2 * w) (k := w) _ hlt (by omega)]
    exact word_congr fun u hu => by
      have hre2 : f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u + 2 ^ (3 * w) * f3 u =
          (f0 u + 2 ^ w * f1 u) + 2 ^ (2 * w) * (f2 u + 2 ^ w * f3 u) := by
        rw [hp2, hp3]; ring
      have h01 : f0 u + 2 ^ w * f1 u < 2 ^ (2 * w) := by
        rw [hp2]; have := h0 u hu; have := h1 u hu; nlinarith
      rw [hre2, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (2 * w)),
          Nat.div_eq_of_lt h01, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h2 u hu)]
  · rw [hm, word_shift_mask (w := 128) (s := 3 * w) (k := w) _ hlt (by omega)]
    exact word_congr fun u hu => by
      have h012 : f0 u + 2 ^ w * f1 u + 2 ^ (2 * w) * f2 u < 2 ^ (3 * w) := by
        have := h0 u hu; have := h1 u hu; have := h2 u hu
        have h01 : f0 u + 2 ^ w * f1 u < 2 ^ (2 * w) := by rw [hp2]; nlinarith
        rw [show 3 * w = 2 * w + w by omega, pow_add]; nlinarith [Nat.two_pow_pos (2 * w)]
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (3 * w)),
          Nat.div_eq_of_lt h012, zero_add, Nat.mod_eq_of_lt (h3 u hu)]


theorem unpack26_quad {f0 f1 f2 f3 : ℕ → ℕ}
    (h0 : ∀ u < KW, f0 u < 2 ^ 26) (h1 : ∀ u < KW, f1 u < 2 ^ 26)
    (h2 : ∀ u < KW, f2 u < 2 ^ 26) (h3 : ∀ u < KW, f3 u < 2 ^ 26) :
    let z := word (2 ^ 128) KW (fun u => f0 u + 2 ^ 26 * f1 u + 2 ^ 52 * f2 u + 2 ^ 78 * f3 u)
    z &&& mask26W = word (2 ^ 128) KW f0 ∧
    (z >>> 26) &&& mask26W = word (2 ^ 128) KW f1 ∧
    (z >>> 52) &&& mask26W = word (2 ^ 128) KW f2 ∧
    (z >>> 78) &&& mask26W = word (2 ^ 128) KW f3 := by
  have hlt : ∀ u < KW, f0 u + 2 ^ 26 * f1 u + 2 ^ 52 * f2 u + 2 ^ 78 * f3 u < 2 ^ 128 := fun u hu => by
    have := h0 u hu; have := h1 u hu; have := h2 u hu; have := h3 u hu; omega
  have hm : mask26W = word (2 ^ 128) KW (fun _ => 2 ^ 26 - 1) := by
    unfold mask26W; rw [show ((1 : ℕ) <<< 26) - 1 = 2 ^ 26 - 1 by decide]
    exact repW_eq 128 KW (2 ^ 26 - 1) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm, word_and _ _ hlt (fun _ _ => by decide)]
    exact word_congr fun u hu => by
      rw [Nat.and_two_pow_sub_one_eq_mod]; have := h0 u hu; omega
  · rw [hm, word_shift_mask (w := 128) (s := 26) (k := 26) _ hlt (by decide)]
    exact word_congr fun u hu => by
      rw [Nat.shiftRight_eq_div_pow]; have := h0 u hu; have := h1 u hu; omega
  · rw [hm, word_shift_mask (w := 128) (s := 52) (k := 26) _ hlt (by decide)]
    exact word_congr fun u hu => by
      rw [Nat.shiftRight_eq_div_pow]; have := h0 u hu; have := h1 u hu; have := h2 u hu; omega
  · rw [hm, word_shift_mask (w := 128) (s := 78) (k := 26) _ hlt (by decide)]
    exact word_congr fun u hu => by
      rw [Nat.shiftRight_eq_div_pow]; have := h0 u hu; have := h1 u hu; have := h2 u hu; have := h3 u hu; omega


theorem shLane4_eq {w k v : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hv : v < 4)
    (hw20 : w ≤ 20) (prevF curF : ℕ → ℕ)
    (hp : ∀ t < k, prevF t < 2 ^ w) (hc : ∀ t < 4 * KW, curF t < 2 ^ w) :
    shLane4 w k v (word (2 ^ w) k prevF)
      (word (2 ^ 128) KW (fun u => curF (4 * u)))
      (word (2 ^ 128) KW (fun u => curF (4 * u + 1)))
      (word (2 ^ 128) KW (fun u => curF (4 * u + 2)))
      (word (2 ^ 128) KW (fun u => curF (4 * u + 3))) =
    word (2 ^ 128) KW (fun u => if 4 * u + v < k then prevF (4 * u + v) else curF (4 * u + v - k)) := by
  have h2w : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
  unfold shLane4
  set c := (k + 3 - v) / 4
  set s := (4 * c + v - k) % 4
  have hs_lt : s < 4 := Nat.mod_lt _ (by decide)
  have hs_eq : s = 4 * c + v - k := Nat.mod_eq_of_lt (by omega)
  have hsel : (if s = 0 then word (2 ^ 128) KW (fun u => curF (4 * u))
      else if s = 1 then word (2 ^ 128) KW (fun u => curF (4 * u + 1))
      else if s = 2 then word (2 ^ 128) KW (fun u => curF (4 * u + 2))
      else word (2 ^ 128) KW (fun u => curF (4 * u + 3))) =
      word (2 ^ 128) KW (fun u => curF (4 * u + s)) := by
    interval_cases s <;> simp
  dsimp only; rw [hsel]
  by_cases hc0 : c = 0
  · rw [ite_eq_left hc0]
    exact word_congr fun u _ => by
      rw [ite_eq_right (by omega)]; exact congrArg curF (by omega)
  · rw [ite_eq_right hc0]
    have hm_eq : (if c = 1 then low128_1 else low128_2) = ((1 : ℕ) <<< (128 * (KW - c))) - 1 := by
      rcases (by omega : c = 1 ∨ c = 2) with h | h <;> simp [h, low128_1, low128_2]
    rw [hm_eq, mul_comm v w, word_div_lanes (by omega : v ≤ k) prevF hp,
      expandSmallStep_eq w 4 c (k - v) (fun t => prevF (v + t))
        (fun u hu => by omega) (fun t ht => hp _ (by omega)),
      delay128_eq (m := c) (by unfold KW; omega) _ _
        (fun u hu => (hc _ (by omega)).trans_le (by omega))]
    exact word_congr fun u _ => by
      split_ifs with h1 h2 h3
      · exact congrArg prevF (by omega)
      · omega
      · omega
      · exact congrArg curF (by omega)


theorem shLane8_eq {w k v : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hv : v < 8)
    (hw : 16 ≤ w) (prevF curF : ℕ → ℕ)
    (hp : ∀ t < k, prevF t < 2 ^ w) (hc : ∀ t < 8 * KW, curF t < 2 ^ w) :
    shLane8 w k v (((1 : ℕ) <<< w) - 1) (((1 : ℕ) <<< (8 * w * (KW - 1))) - 1)
      (word (2 ^ w) k prevF)
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 1)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 2)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 3)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 4)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 5)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 6)))
      (word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 7))) =
    word (2 ^ (8 * w)) KW (fun u => if 8 * u + v < k then prevF (8 * u + v) else curF (8 * u + v - k)) := by
  have hsel : ∀ s < 8,
      (if s = 0 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u))
       else if s = 1 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 1))
       else if s = 2 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 2))
       else if s = 3 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 3))
       else if s = 4 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 4))
       else if s = 5 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 5))
       else if s = 6 then word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 6))
       else word (2 ^ (8 * w)) KW (fun u => curF (8 * u + 7))) =
      word (2 ^ (8 * w)) KW (fun u => curF (8 * u + s)) := fun s hs => by
    interval_cases s <;> simp
  unfold shLane8; dsimp only
  by_cases hvk : v < k
  · rw [ite_eq_left hvk, hsel (8 + v - k) (by omega),
      mul_comm v w, word_div_lanes (by omega : v ≤ k) prevF hp]
    have hpv : word (2 ^ w) (k - v) (fun t => prevF (v + t)) &&& (((1 : ℕ) <<< w) - 1) = prevF v := by
      have h := word_mod_lanes (w := w) (M := k - v) (k := 1) (by omega)
        (fun t => prevF (v + t)) (fun t ht => hp _ (by omega))
      simp only [mul_one, word, range_one, sum_singleton, pow_zero, mul_one, add_zero] at h; exact h
    have hlo : word (2 ^ (8 * w)) KW (fun u => curF (8 * u + (8 + v - k))) &&& (((1 : ℕ) <<< (8 * w * (KW - 1))) - 1) =
        word (2 ^ (8 * w)) (KW - 1) (fun u => curF (8 * u + (8 + v - k))) :=
      word_mod_lanes (w := 8 * w) (M := KW) (k := KW - 1) (by decide) _
        (fun u hu => (hc _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hpv, hlo, Nat.shiftLeft_eq]
    symm; rw [word_split (2 ^ (8 * w)) KW 1 (by decide)]
    have h0 : word (2 ^ (8 * w)) 1 (fun u => if 8 * u + v < k then prevF (8 * u + v) else curF (8 * u + v - k)) = prevF v := by
      unfold word; simp only [range_one, sum_singleton, mul_zero, zero_add, pow_zero, mul_one, hvk, ↓reduceIte]
    rw [h0, pow_one, mul_comm (2 ^ (8 * w))]
    refine congrArg (prevF v + ·) (congrArg (· * 2 ^ (8 * w)) (word_congr fun j _ => ?_))
    rw [ite_eq_right (by omega)]; exact congrArg curF (by omega)
  · rw [ite_eq_right hvk, hsel (v - k) (by omega)]
    exact word_congr fun u _ => by rw [ite_eq_right (by omega)]; exact congrArg curF (by omega)


set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem stepDelta_eq {st0 k sh w : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hw : 16 ≤ w) (hw20 : w ≤ 20)
    (hst : let st := st0 >>> sh; st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8)
    (prevF curF : ℕ → ℕ)
    (hp : ∀ t < k, prevF t < 2 ^ w)
    (hc : ∀ t < (st0 >>> sh) * KW, curF t < 2 ^ w) :
    let lm := mkLevelMasks st0 k sh w
    let rawU := word (2 ^ w) ((st0 >>> sh) * KW) curF
    let prevK := word (2 ^ w) k prevF
    let del := delayChunk lm prevK rawU
    stepDelta lm prevK rawU = (foldDelta lm rawU, foldDelta lm del.1, del.2) := by
  intro lm rawU prevK del
  set st := st0 >>> sh
  have hk_le : k ≤ st * KW := by
    have : 1 ≤ st := by rcases hst with h | h | h | h <;> omega
    unfold KW; nlinarith
  have h2w20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw20
  have hd := delayChunk_spec (st0 := st0) (k := k) (sh := sh) (w := w) hk_le prevF curF hp hc
  let aL := fun t => if t < k then prevF t else curF (t - k)
  have haL : ∀ t < st * KW, aL t < 2 ^ w := fun t ht => by
    dsimp [aL]; split_ifs with h; exact hp t h; exact hc (t - k) (by omega)
  have hfu := foldDelta_spec (st0 := st0) (k := k) (sh := sh) hw hw20 hst curF hc
  have hfl := foldDelta_spec (st0 := st0) (k := k) (sh := sh) hw hw20 hst aL haL
  have hdel1 : del.1 = word (2 ^ w) (st * KW) aL := hd.1
  have hdel2 : del.2 = rawU >>> lm.topShift := rfl
  have hlm_w : lm.w = w := rfl
  have hlm_k : lm.k = k := rfl
  have hfu1 : (foldDelta lm rawU).1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, curF (st * u + v)) := hfu.1
  have hfu2 : (foldDelta lm rawU).2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * curF (st * u + v)) := hfu.2.1
  have hfl1 : (foldDelta lm del.1).1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, aL (st * u + v)) := by
    rw [hdel1]; exact hfl.1
  have hfl2 : (foldDelta lm del.1).2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) := by
    rw [hdel1]; exact hfl.2.1
  have hwc128 : ∀ {f g : ℕ → ℕ}, (∀ u, f u = g u) → word (2 ^ 128) KW f = word (2 ^ 128) KW g := fun h => by
    unfold word; exact Finset.sum_congr rfl fun u _ => congrArg (· * _) (h u)
  rcases hst with hs | hs | hs | hs
  · have hss : st0 >>> sh = 1 := hs
    have hc1 : ∀ t < KW, curF t < 2 ^ w := fun t ht => hc t (by rw [hs, one_mul]; exact ht)
    have hraw1 : rawU = word (2 ^ w) KW curF := by dsimp [rawU]; rw [hss, one_mul]
    have ht1 : toW128 lm rawU = word (2 ^ 128) KW curF := by
      have h := toW128_spec (st0 := st0) (k := k) (sh := sh) hw hw20 (Or.inl hs) curF
        (fun u hu => by rw [hss, one_mul, min_eq_left (by omega)]; exact hc1 u hu)
      rwa [hss, one_mul, ← hraw1] at h
    have hexp : expandSmallStep w w k prevK = word (2 ^ 128) k prevF := by
      have h := expandSmallStep_eq w 1 k k prevF (fun u hu => by omega) hp
      simpa only [one_mul] using h
    have hdCL : expandSmallStep w w k prevK +
        ((toW128 lm rawU &&& (((1 : ℕ) <<< (128 * (KW - k))) - 1)) <<< (128 * k)) =
        word (2 ^ 128) KW aL := by
      rw [hexp, ht1]
      exact delay128_eq (by unfold KW; omega) prevF curF (fun u hu => (hc1 u hu).trans_le (by omega))
    unfold stepDelta
    have hst_lm : lm.st = 1 := hs
    simp only [hst_lm, ↓reduceIte]
    have hlow : lm.low128A = ((1 : ℕ) <<< (128 * (KW - k))) - 1 := by
      change ((1 : ℕ) <<< (128 * (KW - (if st = 1 then k else _)))) - 1 = _; simp only [hs, ↓reduceIte]
    rw [hlm_w, hlm_k, hlow, hdCL, ht1, ← hdel2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · rw [show (fun u => ∑ v ∈ range st, curF (st * u + v)) = curF from
        funext fun u => by rw [hs]; simp only [range_one, sum_singleton, one_mul, add_zero]] at hfu1
      exact hfu1.symm
    · rw [hfu2]; unfold word; symm; exact Finset.sum_eq_zero fun _ _ => by rw [hs]; simp only [range_one, sum_singleton, Nat.sub_self, zero_mul]
    · rw [show (fun u => ∑ v ∈ range st, aL (st * u + v)) = aL from
        funext fun u => by rw [hs]; simp only [range_one, sum_singleton, one_mul, add_zero]] at hfl1
      exact hfl1.symm
    · rw [hfl2]; unfold word; symm; exact Finset.sum_eq_zero fun _ _ => by rw [hs]; simp only [range_one, sum_singleton, Nat.sub_self, zero_mul]
  · have hss : st0 >>> sh = 2 := hs
    have hc2 : ∀ t < 2 * KW, curF t < 2 ^ w := fun t ht => hc t (by rw [hs]; exact ht)
    have hraw2 : rawU = word (2 ^ (2 * w)) KW (fun u => curF (2 * u) + 2 ^ w * curF (2 * u + 1)) := by
      change word (2 ^ w) (st * KW) curF = _
      rw [hs, word_group w 2 KW curF]
      apply congrArg (word (2 ^ (2 * w)) KW); funext u
      rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero, pow_zero, pow_one, mul_one, mul_comm (curF (2 * u + 1))]
    have ht2 : toW128 lm rawU = word (2 ^ 128) KW (fun u => curF (2 * u) + 2 ^ w * curF (2 * u + 1)) := by
      have h := toW128_spec (st0 := st0) (k := k) (sh := sh) hw hw20 (Or.inr (Or.inl hs))
        (fun u => curF (2 * u) + 2 ^ w * curF (2 * u + 1))
        (fun u hu => by
          rw [hss, min_eq_left (by omega), two_mul w, pow_add]
          have h0 := hc2 (2 * u) (by omega); have h1 := hc2 (2 * u + 1) (by omega); nlinarith)
      rwa [hss, ← hraw2] at h
    have hup := unpackW_pair hw hw20 (f := fun u => curF (2 * u)) (g := fun u => curF (2 * u + 1))
      (fun u hu => hc2 _ (by omega)) (fun u hu => hc2 _ (by omega))
    have hx0 : (toW128 lm rawU &&& lm.mW128) = word (2 ^ 128) KW (fun u => curF (2 * u)) := by
      rw [ht2]; exact hup.1
    have hx1 : ((toW128 lm rawU >>> w) &&& lm.mW128) = word (2 ^ 128) KW (fun u => curF (2 * u + 1)) := by
      rw [ht2]; exact hup.2
    have hsum2C : ∀ (f : ℕ → ℕ) (u : ℕ), f (2 * u) + f (2 * u + 1) = ∑ v ∈ range 2, f (2 * u + v) := fun f u => by
      rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero]
    have hsum2W : ∀ (f : ℕ → ℕ) (u : ℕ), f (2 * u) = ∑ v ∈ range 2, (2 - 1 - v) * f (2 * u + v) := fun f u => by
      rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero,
        show 2 - 1 - 0 = 1 by decide, show 2 - 1 - 1 = 0 by decide, one_mul, zero_mul, add_zero]
    have hfU_eq : ((toW128 lm rawU &&& lm.mW128) + ((toW128 lm rawU >>> w) &&& lm.mW128),
        (toW128 lm rawU &&& lm.mW128)) = foldDelta lm rawU := by
      rw [hx0, hx1, word_add]
      refine Prod.ext ?_ ?_
      · rw [show (fun u => ∑ v ∈ range st, curF (st * u + v)) = (fun u => curF (2 * u) + curF (2 * u + 1)) from
          funext fun u => by rw [hs]; exact (hsum2C curF u).symm] at hfu1
        exact hfu1.symm
      · rw [show (fun u => ∑ v ∈ range st, (st - 1 - v) * curF (st * u + v)) = (fun u => curF (2 * u)) from
          funext fun u => by rw [hs]; exact (hsum2W curF u).symm] at hfu2
        exact hfu2.symm
    have hpdiv : prevK >>> w = word (2 ^ w) (k - 1) (fun t => prevF (1 + t)) := by
      simpa only [mul_one] using word_div_lanes (w := w) (M := k) (k := 1) (by omega) prevF hp
    have hst_lm : lm.st = 2 := hs
    unfold stepDelta
    simp only [hst_lm, OfNat.ofNat_ne_one, ↓reduceIte]
    rw [hlm_w, hlm_k]
    by_cases hev : k % 2 = 0
    · rw [ite_eq_left hev]
      have hlow : lm.low128A = ((1 : ℕ) <<< (128 * (KW - k / 2))) - 1 := by
        change ((1 : ℕ) <<< (128 * (KW - (if st = 1 then k else if k % 2 = 0 then k / 2 else k / 2 + 1)))) - 1 = _
        simp only [hs, OfNat.ofNat_ne_one, hev, ↓reduceIte]
      have he0 := expandSmallStep_eq w 2 (k / 2) k prevF (fun u hu => by omega) hp
      have he1 := expandSmallStep_eq w 2 (k / 2) (k - 1) (fun t => prevF (1 + t))
        (fun u hu => by omega) (fun t ht => hp _ (by omega))
      have hd0 : expandSmallStep w (2 * w) (k / 2) prevK +
          ((word (2 ^ 128) KW (fun u => curF (2 * u)) &&& (((1 : ℕ) <<< (128 * (KW - k / 2))) - 1)) <<< (128 * (k / 2))) =
          word (2 ^ 128) KW (fun u => aL (2 * u)) := by
        rw [he0, delay128_eq (by unfold KW; omega) _ _ (fun u hu => (hc2 _ (by omega)).trans_le (by omega))]
        exact hwc128 fun u => by
          dsimp [aL]; split_ifs with h1 h2 h3
          · rfl
          · omega
          · omega
          · exact congrArg curF (by omega)
      have hd1 : expandSmallStep w (2 * w) (k / 2) (prevK >>> w) +
          ((word (2 ^ 128) KW (fun u => curF (2 * u + 1)) &&& (((1 : ℕ) <<< (128 * (KW - k / 2))) - 1)) <<< (128 * (k / 2))) =
          word (2 ^ 128) KW (fun u => aL (2 * u + 1)) := by
        rw [hpdiv, he1, delay128_eq (by unfold KW; omega) _ _ (fun u hu => (hc2 _ (by omega)).trans_le (by omega))]
        exact hwc128 fun u => by
          dsimp [aL]; split_ifs with h1 h2 h3
          · exact congrArg prevF (by omega)
          · omega
          · omega
          · exact congrArg curF (by omega)
      rw [hfU_eq, hlow, hx0, hx1, hd0, hd1, word_add, ← hdel2]
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl)
      · rw [show (fun u => ∑ v ∈ range st, aL (st * u + v)) = (fun u => aL (2 * u) + aL (2 * u + 1)) from
          funext fun u => by rw [hs]; exact (hsum2C aL u).symm] at hfl1
        exact hfl1.symm
      · rw [show (fun u => ∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) = (fun u => aL (2 * u)) from
          funext fun u => by rw [hs]; exact (hsum2W aL u).symm] at hfl2
        exact hfl2.symm
    · rw [ite_eq_right hev]
      have hlowA : lm.low128A = ((1 : ℕ) <<< (128 * (KW - (k / 2 + 1)))) - 1 := by
        change ((1 : ℕ) <<< (128 * (KW - (if st = 1 then k else if k % 2 = 0 then k / 2 else k / 2 + 1)))) - 1 = _
        simp only [hs, OfNat.ofNat_ne_one, hev, ↓reduceIte]
      have hlowB : lm.low128B = ((1 : ℕ) <<< (128 * (KW - k / 2))) - 1 := rfl
      have he0 := expandSmallStep_eq w 2 (k / 2 + 1) k prevF (fun u hu => by omega) hp
      have he1 := expandSmallStep_eq w 2 (k / 2) (k - 1) (fun t => prevF (1 + t))
        (fun u hu => by omega) (fun t ht => hp _ (by omega))
      have hd0 : expandSmallStep w (2 * w) (k / 2 + 1) prevK +
          ((word (2 ^ 128) KW (fun u => curF (2 * u + 1)) &&& (((1 : ℕ) <<< (128 * (KW - (k / 2 + 1)))) - 1)) <<< (128 * (k / 2 + 1))) =
          word (2 ^ 128) KW (fun u => aL (2 * u)) := by
        rw [he0, delay128_eq (by unfold KW; omega) _ _ (fun u hu => (hc2 _ (by omega)).trans_le (by omega))]
        exact hwc128 fun u => by
          dsimp [aL]; split_ifs with h1 h2 h3
          · rfl
          · omega
          · omega
          · exact congrArg curF (by omega)
      have hd1 : expandSmallStep w (2 * w) (k / 2) (prevK >>> w) +
          ((word (2 ^ 128) KW (fun u => curF (2 * u)) &&& (((1 : ℕ) <<< (128 * (KW - k / 2))) - 1)) <<< (128 * (k / 2))) =
          word (2 ^ 128) KW (fun u => aL (2 * u + 1)) := by
        rw [hpdiv, he1, delay128_eq (by unfold KW; omega) _ _ (fun u hu => (hc2 _ (by omega)).trans_le (by omega))]
        exact hwc128 fun u => by
          dsimp [aL]; split_ifs with h1 h2 h3
          · exact congrArg prevF (by omega)
          · omega
          · omega
          · exact congrArg curF (by omega)
      rw [hfU_eq, hlowA, hlowB, hx0, hx1, hd0, hd1, word_add, ← hdel2]
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl)
      · rw [show (fun u => ∑ v ∈ range st, aL (st * u + v)) = (fun u => aL (2 * u) + aL (2 * u + 1)) from
          funext fun u => by rw [hs]; exact (hsum2C aL u).symm] at hfl1
        exact hfl1.symm
      · rw [show (fun u => ∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) = (fun u => aL (2 * u)) from
          funext fun u => by rw [hs]; exact (hsum2W aL u).symm] at hfl2
        exact hfl2.symm
  · have hss : st0 >>> sh = 4 := hs
    have hc4 : ∀ t < 4 * KW, curF t < 2 ^ w := fun t ht => hc t (by rw [hs]; exact ht)
    have hraw4 : rawU = word (2 ^ (4 * w)) KW (fun u =>
        curF (4 * u) + 2 ^ w * curF (4 * u + 1) + 2 ^ (2 * w) * curF (4 * u + 2) + 2 ^ (3 * w) * curF (4 * u + 3)) := by
      change word (2 ^ w) (st * KW) curF = _
      rw [hs, word_group w 4 KW curF]
      apply congrArg (word (2 ^ (4 * w)) KW); funext u
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, pow_zero, mul_one, pow_one]
      rw [← pow_mul, ← pow_mul, mul_comm w 2, mul_comm w 3]; ring
    have ht4 : toW128 lm rawU = word (2 ^ 128) KW (fun u =>
        curF (4 * u) + 2 ^ w * curF (4 * u + 1) + 2 ^ (2 * w) * curF (4 * u + 2) + 2 ^ (3 * w) * curF (4 * u + 3)) := by
      have h := toW128_spec (st0 := st0) (k := k) (sh := sh) hw hw20 (Or.inr (Or.inr (Or.inl hs)))
        (fun u => curF (4 * u) + 2 ^ w * curF (4 * u + 1) + 2 ^ (2 * w) * curF (4 * u + 2) + 2 ^ (3 * w) * curF (4 * u + 3))
        (fun u hu => by
          rw [hss, min_eq_left (by omega)]
          have a0 := hc4 (4 * u) (by omega); have a1 := hc4 (4 * u + 1) (by omega)
          have a2 := hc4 (4 * u + 2) (by omega); have a3 := hc4 (4 * u + 3) (by omega)
          have hp2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
          have hp3 : 2 ^ (3 * w) = 2 ^ w * (2 ^ w * 2 ^ w) := by rw [show 3 * w = w + (w + w) by omega, pow_add, pow_add]
          have hbc : curF (4 * u + 2) + 2 ^ w * curF (4 * u + 3) < 2 ^ (2 * w) := by clear * - a2 a3 hp2; rw [hp2]; nlinarith
          have habc : curF (4 * u + 1) + 2 ^ w * (curF (4 * u + 2) + 2 ^ w * curF (4 * u + 3)) < 2 ^ (3 * w) := by
            clear * - a1 hbc; rw [show 3 * w = w + 2 * w by omega, pow_add]; nlinarith
          have hall : curF (4 * u) + 2 ^ w * (curF (4 * u + 1) + 2 ^ w * (curF (4 * u + 2) + 2 ^ w * curF (4 * u + 3))) < 2 ^ (4 * w) := by
            clear * - a0 habc; rw [show 4 * w = w + 3 * w by omega, pow_add]; nlinarith
          have hre : curF (4 * u) + 2 ^ w * curF (4 * u + 1) + 2 ^ (2 * w) * curF (4 * u + 2) + 2 ^ (3 * w) * curF (4 * u + 3) =
              curF (4 * u) + 2 ^ w * (curF (4 * u + 1) + 2 ^ w * (curF (4 * u + 2) + 2 ^ w * curF (4 * u + 3))) := by rw [hp2, hp3]; ring
          rwa [hre])
      rwa [hss, ← hraw4] at h
    have hup := unpackW_quad hw hw20
      (f0 := fun u => curF (4 * u)) (f1 := fun u => curF (4 * u + 1))
      (f2 := fun u => curF (4 * u + 2)) (f3 := fun u => curF (4 * u + 3))
      (fun u hu => hc4 _ (by omega)) (fun u hu => hc4 _ (by omega))
      (fun u hu => hc4 _ (by omega)) (fun u hu => hc4 _ (by omega))
    have hst_lm : lm.st = 4 := hs
    unfold stepDelta; simp only [hst_lm, Nat.reduceEqDiff, ↓reduceIte]
    have hlm_mw : lm.mW128 = repW 128 KW (((1 : ℕ) <<< w) - 1) := rfl
    rw [hlm_w, hlm_k, hlm_mw, ht4]
    rw [hup.1, hup.2.1, hup.2.2.1, hup.2.2.2,
      shLane4_eq hk2 hk7 (by decide) hw20 prevF curF hp hc4,
      shLane4_eq hk2 hk7 (by decide) hw20 prevF curF hp hc4,
      shLane4_eq hk2 hk7 (by decide) hw20 prevF curF hp hc4,
      shLane4_eq hk2 hk7 (by decide) hw20 prevF curF hp hc4]
    simp only [word_mul_left, word_add]
    rw [← hdel2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · rw [hfu1]; exact word_congr fun u _ => by rw [hs]; simp [Finset.sum_range_succ]
    · rw [hfu2]; exact word_congr fun u _ => by rw [hs]; simp [Finset.sum_range_succ]
    · rw [hfl1]; exact word_congr fun u _ => by rw [hs]; simp [aL, Finset.sum_range_succ]
    · rw [hfl2]; exact word_congr fun u _ => by rw [hs]; simp [aL, Finset.sum_range_succ]
  · have hss : st0 >>> sh = 8 := hs
    have hc8 : ∀ t < 8 * KW, curF t < 2 ^ w := fun t ht => hc t (by rw [hs]; exact ht)
    have haL8 : ∀ t < 8 * KW, aL t < 2 ^ w := fun t ht => haL t (by rw [hs]; exact ht)
    have e0 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 0) (by omega) (by decide) curF hc8
    have e1 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 1) (by omega) (by decide) curF hc8
    have e2 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 2) (by omega) (by decide) curF hc8
    have e3 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 3) (by omega) (by decide) curF hc8
    have e4 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 4) (by omega) (by decide) curF hc8
    have e5 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 5) (by omega) (by decide) curF hc8
    have e6 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 6) (by omega) (by decide) curF hc8
    have e7 := word_extract_sublane (w := w) (st := 8) (M := KW) (v := 7) (by omega) (by decide) curF hc8
    simp only [zero_mul, Nat.shiftRight_zero, one_mul, add_zero] at e0 e1
    have hst_lm : lm.st = 8 := hs
    have hraw8 : rawU = word (2 ^ w) (8 * KW) curF := by dsimp [rawU]; rw [hss]
    have hlm_m : lm.laneMask = repW (8 * w) KW (((1 : ℕ) <<< w) - 1) := by
      change repW (st * w) KW _ = _; rw [hs]
    have hsb : ∀ v < 8,
        shLane8 w k v (((1 : ℕ) <<< w) - 1) (((1 : ℕ) <<< (8 * w * (KW - 1))) - 1)
          prevK (word (2 ^ (8 * w)) KW fun u => curF (8 * u))
          (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 1)) (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 2))
          (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 3)) (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 4))
          (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 5)) (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 6))
          (word (2 ^ (8 * w)) KW fun u => curF (8 * u + 7)) =
        word (2 ^ (8 * w)) KW (fun u => aL (8 * u + v)) :=
      fun v hv => shLane8_eq hk2 hk7 hv hw prevF curF hp hc8
    set fCU := fun u => curF (8*u) + curF (8*u+1) + curF (8*u+2) + curF (8*u+3) + curF (8*u+4) + curF (8*u+5) + curF (8*u+6) + curF (8*u+7)
    set fWU := fun u => 7*curF (8*u) + 6*curF (8*u+1) + 5*curF (8*u+2) + 4*curF (8*u+3) + 3*curF (8*u+4) + 2*curF (8*u+5) + curF (8*u+6)
    set fCL := fun u => aL (8*u) + aL (8*u+1) + aL (8*u+2) + aL (8*u+3) + aL (8*u+4) + aL (8*u+5) + aL (8*u+6) + aL (8*u+7)
    set fWL := fun u => 7*aL (8*u) + 6*aL (8*u+1) + 5*aL (8*u+2) + 4*aL (8*u+3) + 3*aL (8*u+4) + 2*aL (8*u+5) + aL (8*u+6)
    have hfCU : ∀ u < KW, fCU u < 2 ^ 26 := fun u hu => by
      dsimp [fCU]; have := hc8 (8*u) (by omega); have := hc8 (8*u+1) (by omega); have := hc8 (8*u+2) (by omega)
      have := hc8 (8*u+3) (by omega); have := hc8 (8*u+4) (by omega); have := hc8 (8*u+5) (by omega)
      have := hc8 (8*u+6) (by omega); have := hc8 (8*u+7) (by omega); omega
    have hfWU : ∀ u < KW, fWU u < 2 ^ 26 := fun u hu => by
      dsimp [fWU]; have := hc8 (8*u) (by omega); have := hc8 (8*u+1) (by omega); have := hc8 (8*u+2) (by omega)
      have := hc8 (8*u+3) (by omega); have := hc8 (8*u+4) (by omega); have := hc8 (8*u+5) (by omega)
      have := hc8 (8*u+6) (by omega); omega
    have hfCL : ∀ u < KW, fCL u < 2 ^ 26 := fun u hu => by
      dsimp [fCL]; have := haL8 (8*u) (by omega); have := haL8 (8*u+1) (by omega); have := haL8 (8*u+2) (by omega)
      have := haL8 (8*u+3) (by omega); have := haL8 (8*u+4) (by omega); have := haL8 (8*u+5) (by omega)
      have := haL8 (8*u+6) (by omega); have := haL8 (8*u+7) (by omega); omega
    have hfWL : ∀ u < KW, fWL u < 2 ^ 26 := fun u hu => by
      dsimp [fWL]; have := haL8 (8*u) (by omega); have := haL8 (8*u+1) (by omega); have := haL8 (8*u+2) (by omega)
      have := haL8 (8*u+3) (by omega); have := haL8 (8*u+4) (by omega); have := haL8 (8*u+5) (by omega)
      have := haL8 (8*u+6) (by omega); omega
    have ht8 : toW128 lm (word (2 ^ (8 * w)) KW fun u => fCU u + 2 ^ 26 * fWU u + 2 ^ 52 * fCL u + 2 ^ 78 * fWL u) =
        word (2 ^ 128) KW (fun u => fCU u + 2 ^ 26 * fWU u + 2 ^ 52 * fCL u + 2 ^ 78 * fWL u) := by
      have h := toW128_spec (st0 := st0) (k := k) (sh := sh) hw hw20 (Or.inr (Or.inr (Or.inr hs)))
        (fun u => fCU u + 2 ^ 26 * fWU u + 2 ^ 52 * fCL u + 2 ^ 78 * fWL u)
        (fun u hu => by
          rw [hss, min_eq_right (by omega)]
          have := hfCU u hu; have := hfWU u hu; have := hfCL u hu; have := hfWL u hu; omega)
      rwa [hss] at h
    have hup := unpack26_quad hfCU hfWU hfCL hfWL
    unfold stepDelta; simp only [hst_lm, Nat.reduceEqDiff, ↓reduceIte]
    rw [hlm_w, hlm_k, hlm_m, hraw8, e0, e1, e2, e3, e4, e5, e6, e7, lowSW1Tab_eq hw hw20,
      hsb 0 (by decide), hsb 1 (by decide), hsb 2 (by decide), hsb 3 (by decide),
      hsb 4 (by decide), hsb 5 (by decide), hsb 6 (by decide), hsb 7 (by decide)]
    simp only [Nat.shiftLeft_eq, word_mul_left, word_add, mul_comm _ (2 ^ 26), mul_comm _ (2 ^ 52), mul_comm _ (2 ^ 78), add_zero]
    change ((toW128 lm (word (2 ^ (8 * w)) KW fun u => fCU u + 2 ^ 26 * fWU u + 2 ^ 52 * fCL u + 2 ^ 78 * fWL u) &&& mask26W, _), _) = _
    rw [ht8, hup.1, hup.2.1, hup.2.2.1, hup.2.2.2, ← hraw8, ← hdel2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · rw [hfu1]; exact word_congr fun u _ => by rw [hs]; dsimp [fCU]; simp [Finset.sum_range_succ]
    · rw [hfu2]; exact word_congr fun u _ => by rw [hs]; dsimp [fWU]; simp [Finset.sum_range_succ]
    · rw [hfl1]; exact word_congr fun u _ => by rw [hs]; dsimp [fCL]; simp [Finset.sum_range_succ]
    · rw [hfl2]; exact word_congr fun u _ => by rw [hs]; dsimp [fWL]; simp [Finset.sum_range_succ]


theorem onesTab_id : ∀ p ≤ 10, onesTab p = onesP p
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
  | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl
  | p + 11, h => by omega

theorem grdTab_id : ∀ p ≤ 10, grdTab p = grdP p
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
  | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl
  | p + 11, h => by omega

theorem halfMaskTab_id : ∀ p ≤ 10, halfMaskTab p = maskP p
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
  | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl
  | p + 11, h => by omega

theorem onesP_eq (p : ℕ) : onesP p = word (2 ^ 128) (2 ^ p) (fun _ => 1) := by
  unfold onesP capP rad128
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ones (2 ^ p) (2 ^ 128) (by decide)]


theorem onesTab_eq {p : ℕ} (hp : p ≤ 10) : onesTab p = word (2 ^ 128) (2 ^ p) (fun _ => 1) := by
  rw [onesTab_id p hp, onesP_eq p]

theorem onesTab_mul_eq {p : ℕ} (hp : p ≤ 10) (c : ℕ) :
    onesTab p * c = word (2 ^ 128) (2 ^ p) (fun _ => c) := by
  rw [onesTab_eq hp, word_scale]; exact word_congr fun _ _ => one_mul _

theorem grdTab_eq {p : ℕ} (hp : p ≤ 10) : grdTab p = word (2 ^ 128) (2 ^ p) (fun _ => 2 ^ 127) := by
  rw [grdTab_id p hp]; unfold grdP
  rw [onesP_eq p, Nat.one_shiftLeft, word_scale]; exact word_congr fun _ _ => one_mul _

theorem halfMaskTab_eq {p : ℕ} (hp : p ≤ 10) : halfMaskTab p = ((1 : ℕ) <<< (128 * 2 ^ p)) - 1 := by
  rw [halfMaskTab_id p hp]; unfold maskP capP; simp only [Nat.one_shiftLeft]


theorem allLeP_sound {p : ℕ} (hp : p ≤ 10) {f g : ℕ → ℕ}
    (hf : ∀ u < 2 ^ p, f u < 2 ^ 127) (hg : ∀ u < 2 ^ p, g u < 2 ^ 127)
    (h : allLeP p (word (2 ^ 128) (2 ^ p) f) (word (2 ^ 128) (2 ^ p) g) = true) :
    ∀ u < 2 ^ p, f u ≤ g u := by
  unfold allLeP at h; dsimp only at h
  rw [beq_iff_eq, grdTab_eq hp] at h
  exact all_le 127 (2 ^ p) f g hf hg h

theorem word128_shiftLeft (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    word (2 ^ 128) n f <<< k = word (2 ^ 128) n (fun u => f u <<< k) := by
  rw [Nat.shiftLeft_eq, mul_comm, word_mul_left]; congr 1; funext u; rw [Nat.shiftLeft_eq, mul_comm]

theorem iMTab_id : ∀ b < 10, iMTab b = mkIdxMask10 b
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | b + 10, h => by omega


theorem iMTab_eq {b : ℕ} (hb : b < 10) :
    iMTab b = word (2 ^ 128) KW (fun u => if u.testBit b then 2 ^ 128 - 1 else 0) := by
  rw [iMTab_id b hb]; unfold mkIdxMask10; dsimp only
  simp only [Nat.one_shiftLeft]
  have hlen : 2 * 2 ^ b * 2 ^ (9 - b) = KW := by
    change 2 * 2 ^ b * 2 ^ (9 - b) = 2 ^ 10
    rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
  have h1 : repW (128 * (2 * 2 ^ b)) (2 ^ (9 - b)) (((2 ^ (128 * 2 ^ b) - 1) <<< (128 * 2 ^ b))) =
      word (2 ^ (2 * 2 ^ b * 128)) (2 ^ (9 - b)) (fun _ => (2 ^ (128 * 2 ^ b) - 1) * 2 ^ (128 * 2 ^ b)) := by
    rw [repW_eq _ _ _ (by positivity), Nat.shiftLeft_eq, mul_comm 128]
  rw [h1, ← hlen, word_group 128 (2 * 2 ^ b) (2 ^ (9 - b))]
  refine word_congr fun q _ => ?_
  have hsum_hi : word (2 ^ 128) (2 ^ b) (fun _ => 2 ^ 128 - 1) = 2 ^ (128 * 2 ^ b) - 1 := by
    have ho := ones (2 ^ b) (2 ^ 128) (by decide)
    have hdvd : (2 ^ 128 - 1) ∣ ((2 ^ 128) ^ (2 ^ b) - 1) := by
      have := Nat.sub_dvd_pow_sub_pow (2 ^ 128) 1 (2 ^ b); simpa using this
    rw [← word_congr (f := fun _ => 1 * (2 ^ 128 - 1)) (fun _ _ => one_mul _),
      ← word_scale, ← ho, Nat.div_mul_cancel hdvd, ← pow_mul]
  change (2 ^ (128 * 2 ^ b) - 1) * 2 ^ (128 * 2 ^ b) =
    word (2 ^ 128) (2 * 2 ^ b) (fun v => if (2 * 2 ^ b * q + v).testBit b then 2 ^ 128 - 1 else 0)
  rw [word_split (2 ^ 128) (2 * 2 ^ b) (2 ^ b) (by omega)]
  have htb : ∀ v < 2 * 2 ^ b, (2 * 2 ^ b * q + v).testBit b = decide (2 ^ b ≤ v) := fun v hv => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 * 2 ^ b * q + v) / 2 ^ b = 2 * q + v / 2 ^ b := by
      rw [show 2 * 2 ^ b * q = 2 ^ b * (2 * q) by ring, Nat.mul_add_div (Nat.two_pow_pos b)]
    rw [hdiv, Nat.mul_add_mod]
    by_cases hlv : 2 ^ b ≤ v
    · have : v / 2 ^ b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      simp [hlv, this]
    · have : v / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [hlv, this]
  have hz : word (2 ^ 128) (2 ^ b) (fun v => if (2 * 2 ^ b * q + v).testBit b then 2 ^ 128 - 1 else 0) = 0 := by
    unfold word; apply Finset.sum_eq_zero; intro v hv
    have hv' := mem_range.mp hv
    dsimp only; rw [htb v (by omega)]; simp [show ¬(2 ^ b ≤ v) by omega]
  rw [hz, zero_add, show 2 * 2 ^ b - 2 ^ b = 2 ^ b by omega, ← pow_mul, mul_comm (2 ^ (128 * 2 ^ b))]
  congr 1; rw [← hsum_hi]
  refine word_congr fun j hj => ?_
  rw [htb (2 ^ b + j) (by omega)]; simp


theorem mulIdxP_eq : ∀ {p : ℕ} (hp : p ≤ 10) {f : ℕ → ℕ}
    (hf : ∀ u < 2 ^ p, f u < 2 ^ 118),
    mulIdxP p (word (2 ^ 128) (2 ^ p) f) = word (2 ^ 128) (2 ^ p) (fun u => u * f u) := by
  have haux : ∀ (k p : ℕ), k ≤ p → p ≤ 10 → ∀ (f : ℕ → ℕ), (∀ u < 2 ^ p, f u < 2 ^ 128) →
      mulIdxP k (word (2 ^ 128) (2 ^ p) f) =
        word (2 ^ 128) (2 ^ p) (fun u => (u % 2 ^ k) * f u) := fun k => by
    induction k with
    | zero =>
      intro p _ _ f _; simp only [mulIdxP, pow_zero, Nat.mod_one, zero_mul, word, sum_const_zero]
    | succ k ih =>
      intro p hkp hp10 f hf
      unfold mulIdxP
      rw [ih p (by omega) hp10 f hf, iMTab_eq (by omega)]
      have hpad : word (2 ^ 128) (2 ^ p) f =
          word (2 ^ 128) KW (fun u => if u < 2 ^ p then f u else 0) :=
        word_pad_zeros (2 ^ 128) (2 ^ p) KW (Nat.pow_le_pow_right (by decide) hp10) f
      have hand : word (2 ^ 128) (2 ^ p) f &&&
          word (2 ^ 128) KW (fun u => if u.testBit k then 2 ^ 128 - 1 else 0) =
          word (2 ^ 128) (2 ^ p) (fun u => if u.testBit k then f u else 0) := by
        rw [hpad, word_and _ _
          (fun u _ => by split_ifs with h; exact hf u h; decide)
          (fun u _ => by split_ifs <;> decide)]
        symm; rw [word_pad_zeros (2 ^ 128) (2 ^ p) KW (Nat.pow_le_pow_right (by decide) hp10)]
        refine word_congr fun u _ => ?_
        split_ifs with hu hb
        · exact (Nat.and_two_pow_sub_one_of_lt_two_pow (hf u hu)).symm
        · exact (Nat.and_zero _).symm
        · exact (Nat.zero_and _).symm
        · exact (Nat.zero_and _).symm
      rw [hand, word128_shiftLeft, word_add]
      refine word_congr fun u _ => ?_
      have hmod_step : u % 2 ^ (k + 1) = u % 2 ^ k + (u.testBit k).toNat * 2 ^ k := by
        rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
        have h1 : (u / 2 ^ k) % 2 = 0 ∨ (u / 2 ^ k) % 2 = 1 := by omega
        rcases h1 with h | h <;> simp [h]
      rw [hmod_step, add_mul]; congr 1
      cases u.testBit k <;> simp [Nat.shiftLeft_eq, mul_comm]
  intro p hp f hf
  rw [haux p p le_rfl hp f (fun u hu => (hf u hu).trans (by decide))]
  exact word_congr fun u hu => by rw [Nat.mod_eq_of_lt hu]


theorem laneW_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ u < n, f u < 2 ^ 128) {u : ℕ} (hu : u < n) :
    laneW (word (2 ^ 128) n f) u = f u := by
  unfold laneW rad128
  rw [word_div_lanes hu.le f hf]
  have h := word_mod_lanes (w := 128) (M := n - u) (k := 1) (by omega) (fun j => f (u + j))
    (fun j hj => hf _ (by omega))
  simp only [mul_one, word, range_one, sum_singleton, pow_zero, mul_one, add_zero] at h
  exact h


theorem shiftPrevW_eq {f : ℕ → ℕ} (hf : ∀ u < KW, f u < 2 ^ 128) (xPrev : ℕ) :
    shiftPrevW xPrev (word (2 ^ 128) KW f) = word (2 ^ 128) KW (fun u => if u = 0 then xPrev else f (u - 1)) := by
  unfold shiftPrevW
  rw [halfMaskTab_eq (p := KPOW) (by decide), Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  have hW : word (2 ^ 128) KW f = word (2 ^ 128) (KW - 1) f + (2 ^ 128) ^ (KW - 1) * f (KW - 1) := by
    rw [word_split (2 ^ 128) KW (KW - 1) (by decide) f]; congr 1
    simp only [show KW - (KW - 1) = 1 by decide, word, range_one, sum_singleton, pow_zero, mul_one, add_zero]
  have hsh : word (2 ^ 128) KW f <<< 128 = word (2 ^ 128) (KW - 1) f * 2 ^ 128 + (2 ^ 128) ^ KW * f (KW - 1) := by
    rw [hW, Nat.shiftLeft_eq, add_mul, mul_assoc, mul_comm (f _), ← mul_assoc, ← pow_succ, show KW - 1 + 1 = KW by decide]
  have hlow : word (2 ^ 128) (KW - 1) f * 2 ^ 128 < (2 ^ 128) ^ KW := by
    have h1 := word_bound (2 ^ 128) (KW - 1) f (Nat.two_pow_pos 128) (fun u hu => hf u (by omega))
    exact (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 128)).trans_eq (pow_succ ..).symm
  rw [show (2 : ℕ) ^ KPOW = KW by decide, hsh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  rw [word_split (2 ^ 128) KW 1 (by decide) (fun u => if u = 0 then xPrev else f (u - 1))]
  simp only [word, range_one, sum_singleton, pow_zero, mul_one, ↓reduceIte, pow_one]
  rw [Nat.add_comm, mul_comm (2 ^ 128)]
  exact congrArg (xPrev + ·) (congrArg (· * 2 ^ 128) (word_congr fun j _ => by simp))


theorem shiftNextW_eq {f : ℕ → ℕ} (hf : ∀ u < KW, f u < 2 ^ 128) (xNext : ℕ) :
    shiftNextW (word (2 ^ 128) KW f) xNext = word (2 ^ 128) KW (fun u => if u < KW - 1 then f (u + 1) else xNext) := by
  unfold shiftNextW
  have hdiv : word (2 ^ 128) KW f >>> 128 = word (2 ^ 128) (KW - 1) (fun j => f (1 + j)) := by
    simpa only [mul_one] using word_div_lanes (w := 128) (M := KW) (k := 1) (by decide) f hf
  rw [hdiv, Nat.shiftLeft_eq, pow_mul]
  rw [word_split (2 ^ 128) KW (KW - 1) (by decide) (fun u => if u < KW - 1 then f (u + 1) else xNext)]
  refine congrArg₂ (· + ·) (word_congr fun u hu => by simp only [hu, ↓reduceIte, Nat.add_comm]) ?_
  simp only [show KW - (KW - 1) = 1 by decide, word, range_one, sum_singleton, pow_zero, mul_one, add_zero,
    show ¬(KW - 1 < KW - 1) by omega, ↓reduceIte, mul_comm]


theorem mkGKnot_eq (step n : ℕ) :
    mkGKnot step n = word (2 ^ 128) n (fun u => g0Lane (step * u)) := by
  induction n with
  | zero => simp [mkGKnot, word]
  | succ n ih => simp only [mkGKnot, ih, word, Finset.sum_range_succ, Nat.shiftLeft_eq, pow_mul]

theorem node0BlockZero_eq (b : ℕ) :
    node0BlockZero (MicroGrid.anchor b) = MicroGrid.node0 (256 * b) := by
  unfold node0BlockZero MicroGrid.node0 MicroGrid.edge
  have hd : (256 * b) / 256 = b := by omega
  have hm : Nat.mod (256 * b) 256 = 0 := by change (256 * b) % 256 = 0; omega
  rw [hd, hm]
  simp only [mul_zero, add_zero, Nat.zero_pow (by decide : 0 < 2), Nat.shiftRight_eq_div_pow]
  have h1 : MicroGrid.anchor b / 2 ^ 49 * (2 * 524288 ^ 2) / 2 ^ 70 = MicroGrid.anchor b / 2 ^ 80 := by
    rw [show 2 * 524288 ^ 2 = 2 ^ 39 by decide, show (2 ^ 70 : ℕ) = 2 ^ 31 * 2 ^ 39 by decide,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 39), Nat.div_div_eq_div_mul, ← pow_add]
  rw [h1]


theorem microNodeW_sound {step0 b a' X : ℕ}
    (hstep : step0 = 2 ∨ step0 = 4 ∨ step0 = 8 ∨ step0 = 16 ∨ step0 = 32 ∨ step0 = 64)
    (hrun : microNodeW step0 (MicroGrid.anchor b) = some (a', X)) :
    a' = MicroGrid.anchor (b + 4 * step0) ∧
    MicroGrid.anchor (b + 4 * step0 - 1) < 2 ^ 118 ∧
    X = word (2 ^ 128) KW (fun u => MicroGrid.node0 (256 * b + step0 * u)) ∧
    ∀ u < KW, MicroGrid.node0 (256 * b + step0 * u) < 2 ^ 40 := by
  have hg_lt : ∀ s < 256, g0Lane s < 2 ^ 40 := fun s hs => by unfold g0Lane; nlinarith
  have hblk : ∀ (step m blk : ℕ), step * m = 256 → MicroGrid.anchor blk < 2 ^ 118 →
      ((mkGKnot step m * (MicroGrid.anchor blk >>> 49)) >>> 70) &&& mask40Of m =
        word (2 ^ 128) m (fun u => MicroGrid.edge blk (step * u)) ∧
      ∀ u < m, MicroGrid.edge blk (step * u) < 2 ^ 39 := fun step m blk hsn hab => by
    have ha69 : MicroGrid.anchor blk >>> 49 < 2 ^ 69 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).2 (hab.trans_le (by decide))
    have hprod : ∀ u < m, g0Lane (step * u) * (MicroGrid.anchor blk >>> 49) < 2 ^ 128 := fun u hu =>
      (Nat.mul_lt_mul'' (hg_lt _ (by nlinarith)) ha69).trans_le (by decide)
    have hedge : ∀ u < m, MicroGrid.edge blk (step * u) < 2 ^ 39 := fun u hu => by
      unfold MicroGrid.edge
      have h2 : (MicroGrid.anchor blk / 2 ^ 49) * g0Lane (step * u) < 2 ^ 69 * 2 ^ 40 := by
        rw [← Nat.shiftRight_eq_div_pow]; exact Nat.mul_lt_mul'' ha69 (hg_lt _ (by nlinarith))
      change (MicroGrid.anchor blk / 2 ^ 49) * g0Lane (step * u) / 2 ^ 70 < 2 ^ 39
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 70)).2 (h2.trans_le (by decide))
    have hmask : mask40Of m = word (2 ^ 128) m (fun _ => 2 ^ 40 - 1) := by
      unfold mask40Of rad128
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ones m (2 ^ 128) (by decide), word_scale]
      exact word_congr fun _ _ => one_mul _
    refine ⟨?_, hedge⟩
    rw [mkGKnot_eq, hmask, word_scale, word_shift_mask _ hprod (by decide : 40 + 70 ≤ 128)]
    refine word_congr fun u hu => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mul_comm (g0Lane _)]
    change MicroGrid.edge blk (step * u) % 2 ^ 40 = MicroGrid.edge blk (step * u)
    exact Nat.mod_eq_of_lt ((hedge u hu).trans (by decide))
  have htree : ∀ (step m : ℕ), 0 < m → step * m = 256 →
      ∀ (d blk a1 e1 : ℕ), microBlocksTree (mkGKnot step m) m (mask40Of m) d (MicroGrid.anchor blk) = some (a1, e1) →
        a1 = MicroGrid.anchor (blk + 2 ^ d) ∧
        MicroGrid.anchor (blk + 2 ^ d - 1) < 2 ^ 118 ∧
        e1 = word (2 ^ 128) (m * 2 ^ d) (fun u => MicroGrid.edge (blk + u / m) (step * (u % m))) ∧
        ∀ u < m * 2 ^ d, MicroGrid.edge (blk + u / m) (step * (u % m)) < 2 ^ 39 := fun step m hm hsm d => by
    induction d with
    | zero =>
      intro blk a1 e1 hr
      unfold microBlocksTree at hr
      split_ifs at hr with hlt
      simp only [decide_eq_true_eq, Nat.one_shiftLeft] at hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨he, hbd⟩ := hblk step m blk hsm hlt
      refine ⟨rfl, by simpa using hlt, ?_, fun u hu => ?_⟩
      · simp only [pow_zero, mul_one]; rw [he]
        exact word_congr fun u hu => by rw [Nat.div_eq_of_lt hu, add_zero, Nat.mod_eq_of_lt hu]
      · simp only [pow_zero, mul_one] at hu
        rw [Nat.div_eq_of_lt hu, add_zero, Nat.mod_eq_of_lt hu]; exact hbd u hu
    | succ d ih =>
      intro blk a1 e1 hr
      unfold microBlocksTree at hr
      cases hl : microBlocksTree (mkGKnot step m) m (mask40Of m) d (MicroGrid.anchor blk) with
      | none => simp [hl] at hr
      | some p1 =>
        rcases p1 with ⟨am, lo⟩; simp only [hl] at hr
        obtain ⟨ham, _, hlo, hlobd⟩ := ih blk am lo hl
        rw [ham] at hr
        cases hri : microBlocksTree (mkGKnot step m) m (mask40Of m) d (MicroGrid.anchor (blk + 2 ^ d)) with
        | none => simp [hri] at hr
        | some p2 =>
          rcases p2 with ⟨a2, hi⟩; simp only [hri, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨ha2, hlt2, hhi, hhibd⟩ := ih (blk + 2 ^ d) a2 hi hri
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          have hsub_idx : blk + 2 ^ (d + 1) - 1 = blk + 2 ^ d + 2 ^ d - 1 := by omega
          refine ⟨by rw [ha2, hpow, Nat.add_assoc], by rwa [hsub_idx], ?_, ?_⟩
          · rw [hlo, hhi, Nat.one_shiftLeft, Nat.shiftLeft_eq,
              show 128 * m * 2 ^ d = 128 * (m * 2 ^ d) by ring, pow_mul, mul_comm (word ..)]
            symm; rw [show m * 2 ^ (d + 1) = m * 2 ^ d + m * 2 ^ d by rw [hpow, mul_add],
              word_split (2 ^ 128) _ (m * 2 ^ d) (Nat.le_add_right ..), Nat.add_sub_cancel_left]
            refine congrArg₂ (· + ·) rfl (congrArg _ (word_congr fun j _ => ?_))
            have hd : (m * 2 ^ d + j) / m = 2 ^ d + j / m := Nat.mul_add_div hm _ _
            have hmd : (m * 2 ^ d + j) % m = j % m := Nat.mul_add_mod _ _ _
            rw [hd, hmd, Nat.add_assoc]
          · intro u hu
            by_cases hul : u < m * 2 ^ d
            · exact hlobd u hul
            · have hj : u - m * 2 ^ d < m * 2 ^ d := by rw [hpow, mul_add] at hu; omega
              have hu_eq : u = m * 2 ^ d + (u - m * 2 ^ d) := by omega
              rw [hu_eq, Nat.mul_add_div hm, Nat.mul_add_mod, ← Nat.add_assoc]
              exact hhibd _ hj
  have hmul : ∀ (ef : ℕ → ℕ), (∀ u < KW, ef u < 2 ^ 39) →
      ((word (2 ^ 128) KW ef * 1048577) >>> 20) &&& maskW40 =
        word (2 ^ 128) KW (fun u => ef u * 1048577 / 1048576) ∧
      ∀ u < KW, ef u * 1048577 / 1048576 < 2 ^ 40 := fun ef hef => by
    have hmW : maskW40 = word (2 ^ 128) KW (fun _ => 2 ^ 40 - 1) := by
      unfold maskW40
      have ho : onesP KPOW = word (2 ^ 128) KW (fun _ => 1) := onesTab_eq (p := 10) le_rfl
      rw [ho, Nat.one_shiftLeft, word_scale]; exact word_congr fun _ _ => one_mul _
    have hp : ∀ u < KW, ef u * 1048577 < 2 ^ 128 := fun u hu =>
      (Nat.mul_lt_mul_of_pos_right (hef u hu) (by decide : 0 < 1048577)).trans_le (by decide)
    have hq : ∀ u < KW, ef u * 1048577 / 1048576 < 2 ^ 40 := fun u hu =>
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 1048576)).2
        ((Nat.mul_lt_mul_of_pos_right (hef u hu) (by decide : 0 < 1048577)).trans_le (by decide))
    refine ⟨?_, hq⟩
    rw [hmW, word_scale, word_shift_mask _ hp (by decide : 40 + 20 ≤ 128)]
    refine word_congr fun u hu => ?_
    rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 20 = 1048576 by decide, Nat.mod_eq_of_lt (hq u hu)]
  have hnode_eq : ∀ (step m u : ℕ), step * m = 256 →
      MicroGrid.edge (b + u / m) (step * (u % m)) * 1048577 / 1048576 =
        MicroGrid.node0 (256 * b + step * u) := fun step m u hsm => by
    unfold MicroGrid.node0
    have hm_pos : 0 < m := by nlinarith
    have hstep_pos : 0 < step := by nlinarith
    have hdm := Nat.div_add_mod u m
    have hdecomp : 256 * b + step * u = 256 * (b + u / m) + step * (u % m) := by
      calc 256 * b + step * u = 256 * b + step * (m * (u / m) + u % m) := by rw [hdm]
        _ = 256 * b + (step * m) * (u / m) + step * (u % m) := by ring
        _ = 256 * (b + u / m) + step * (u % m) := by rw [hsm]; ring
    have hrem : step * (u % m) < 256 := by
      have := Nat.mod_lt u hm_pos; nlinarith
    rw [hdecomp, Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt hrem, add_zero]
    change MicroGrid.edge (b + u / m) (step * (u % m)) * 1048577 / 1048576 =
      MicroGrid.edge (b + u / m) ((256 * (b + u / m) + step * (u % m)) % 256) * 1048577 / 1048576
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have finish : ∀ (step m d : ℕ), 0 < m → step * m = 256 → m * 2 ^ d = KW → 2 ^ d = 4 * step →
      (match microBlocksTree (mkGKnot step m) m (mask40Of m) d (MicroGrid.anchor b) with
       | none => none
       | some (a1, eAll) => some (a1, ((eAll * 1048577) >>> 20) &&& maskW40)) = some (a', X) →
      a' = MicroGrid.anchor (b + 4 * step) ∧
      MicroGrid.anchor (b + 4 * step - 1) < 2 ^ 118 ∧
      X = word (2 ^ 128) KW (fun u => MicroGrid.node0 (256 * b + step * u)) ∧
      ∀ u < KW, MicroGrid.node0 (256 * b + step * u) < 2 ^ 40 := fun step m d hm hsm hmd hd4 hr => by
    cases ht : microBlocksTree (mkGKnot step m) m (mask40Of m) d (MicroGrid.anchor b) with
    | none => simp [ht] at hr
    | some p =>
      rcases p with ⟨a1, eAll⟩; simp only [ht, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨ha1, hlt, he, hbd⟩ := htree step m hm hsm d b a1 eAll ht
      rw [hmd] at he hbd; rw [hd4] at ha1 hlt
      obtain ⟨hx, hq⟩ := hmul _ hbd
      refine ⟨ha1, hlt, ?_, fun u hu => ?_⟩
      · rw [he, hx]; exact word_congr fun u _ => hnode_eq step m u hsm
      · rw [← hnode_eq step m u hsm]; exact hq u hu
  unfold microNodeW at hrun
  rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte] at hrun; exact finish 2 128 3 (by decide) rfl rfl rfl hrun
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hrun; exact finish 4 64 4 (by decide) rfl rfl rfl hrun
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hrun; exact finish 8 32 5 (by decide) rfl rfl rfl hrun
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hrun; exact finish 16 16 6 (by decide) rfl rfl rfl hrun
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hrun; exact finish 32 8 7 (by decide) rfl rfl rfl hrun
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hrun; exact finish 64 4 8 (by decide) rfl rfl rfl hrun


theorem checkKnotValid_sound : ∀ (p : ℕ) (hp : p ≤ 10) (validCnt : ℕ) (hv : validCnt ≤ 2 ^ p)
    (fX fXp : ℕ → ℕ)
    (hX40 : ∀ u < 2 ^ p, fX u < 2 ^ 40) (hXp40 : ∀ u < 2 ^ p, fXp u < 2 ^ 40)
    (hchain : ∀ u, u + 1 < 2 ^ p → fXp (u + 1) = fX u),
    checkKnotValid p validCnt (word (2 ^ 128) (2 ^ p) fX) (word (2 ^ 128) (2 ^ p) fXp) = true →
    ∀ u < validCnt, fXp u ≤ fX u ∧ 7000000000 ≤ fX u ∧ fX u ≤ XMAX := by
  intro p; induction p with
  | zero =>
    intro _ validCnt hv fX fXp hX40 hXp40 _ hchk u hu
    have hvc : validCnt = 1 := by omega
    have hu0 : u = 0 := by omega
    subst hvc hu0
    unfold checkKnotValid at hchk
    simp only [pow_zero, word, range_one, sum_singleton, mul_one, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
  | succ p ih =>
    intro hp validCnt hv fX fXp hX40 hXp40 hchain hchk
    by_cases hv0 : validCnt = 0
    · intro u hu; omega
    have hvc_eq : validCnt = (validCnt - 1) + 1 := by omega
    cases validCnt with
    | zero => exact (hv0 rfl).elim
    | succ vc' =>
      simp only [checkKnotValid, Nat.one_shiftLeft] at hchk
      by_cases hfull : (vc' + 1 == 2 ^ (p + 1)) = true
      · rw [ite_eq_left hfull] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hle := allLeP_sound hp (fun u hu => (hXp40 u hu).trans (by decide))
          (fun u hu => (hX40 u hu).trans (by decide)) hchk.1.1
        have hx0 : word (2 ^ 128) (2 ^ (p + 1)) fX &&& (rad128 - 1) = fX 0 := by
          have := laneW_eq (n := 2 ^ (p + 1)) (fun u hu => (hX40 u hu).trans (by decide)) (Nat.two_pow_pos (p + 1))
          simpa [laneW] using this
        have hxL : word (2 ^ 128) (2 ^ (p + 1)) fX >>> (128 * (2 ^ (p + 1) - 1)) = fX (2 ^ (p + 1) - 1) := by
          have h := word_div_lanes (w := 128) (M := 2 ^ (p + 1)) (k := 2 ^ (p + 1) - 1)
            (Nat.sub_le ..) fX (fun u hu => (hX40 u hu).trans (by decide))
          rw [show 2 ^ (p + 1) - (2 ^ (p + 1) - 1) = 1 by have := Nat.two_pow_pos (p + 1); omega] at h
          simpa [word] using h
        rw [hx0] at hchk; rw [hxL] at hchk
        have hmono : ∀ a b, a ≤ b → b < 2 ^ (p + 1) → fX a ≤ fX b := fun a b hab hb => by
          induction hab with
          | refl => exact le_rfl
          | @step m _ ihm =>
            exact (ihm (by omega)).trans (by rw [← hchain m hb]; exact hle (m + 1) hb)
        intro u hu
        exact ⟨hle u (by omega),
          hchk.1.2.trans (hmono 0 u (Nat.zero_le _) (by omega)),
          (hmono u (2 ^ (p + 1) - 1) (by omega) (by have := Nat.two_pow_pos (p + 1); omega)).trans hchk.2⟩
      · rw [ite_eq_right hfull] at hchk
        simp only [Bool.and_eq_true, Nat.one_shiftLeft, halfMaskTab_eq (by omega : p ≤ 10)] at hchk
        have hpow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
        have hXl := word_mod_lanes (w := 128) (M := 2 ^ (p + 1)) (k := 2 ^ p) (by omega) fX
          (fun u hu => (hX40 u hu).trans (by decide))
        have hXpl := word_mod_lanes (w := 128) (M := 2 ^ (p + 1)) (k := 2 ^ p) (by omega) fXp
          (fun u hu => (hXp40 u hu).trans (by decide))
        have hXr : word (2 ^ 128) (2 ^ (p + 1)) fX >>> (128 * 2 ^ p) =
            word (2 ^ 128) (2 ^ p) (fun u => fX (2 ^ p + u)) := by
          have h := word_div_lanes (w := 128) (M := 2 ^ (p + 1)) (k := 2 ^ p) (by omega) fX
            (fun u hu => (hX40 u hu).trans (by decide))
          rwa [show 2 ^ (p + 1) - 2 ^ p = 2 ^ p by omega] at h
        have hXpr : word (2 ^ 128) (2 ^ (p + 1)) fXp >>> (128 * 2 ^ p) =
            word (2 ^ 128) (2 ^ p) (fun u => fXp (2 ^ p + u)) := by
          have h := word_div_lanes (w := 128) (M := 2 ^ (p + 1)) (k := 2 ^ p) (by omega) fXp
            (fun u hu => (hXp40 u hu).trans (by decide))
          rwa [show 2 ^ (p + 1) - 2 ^ p = 2 ^ p by omega] at h
        rw [Nat.one_shiftLeft] at hXl hXpl
        rw [hXl, hXpl, hXr, hXpr] at hchk
        have hl := ih (by omega) (min (vc' + 1) (2 ^ p)) (min_le_right ..) fX fXp
          (fun u hu => hX40 u (by omega)) (fun u hu => hXp40 u (by omega))
          (fun u hu => hchain u (by omega)) hchk.1
        have hr := ih (by omega) (vc' + 1 - min (vc' + 1) (2 ^ p)) (by omega)
          (fun u => fX (2 ^ p + u)) (fun u => fXp (2 ^ p + u))
          (fun u hu => hX40 _ (by omega)) (fun u hu => hXp40 _ (by omega))
          (fun u hu => by rw [show 2 ^ p + (u + 1) = (2 ^ p + u) + 1 by omega]; exact hchain _ (by omega))
          hchk.2
        intro u hu
        by_cases hul : u < 2 ^ p
        · exact hl u (by omega)
        · simpa only [show 2 ^ p + (u - 2 ^ p) = u by omega] using hr (u - 2 ^ p) (by omega)


theorem nextAnchor_lt_2_119 {t : ℕ} (ht : t < 2 ^ 118) : MicroGrid.nextAnchor t < 2 ^ 119 := by
  unfold MicroGrid.nextAnchor
  have h1 : t * 25171969 / 51539607552 ≤ t := Nat.div_le_of_le_mul (by omega)
  omega

theorem node0BlockZero_lt_2_40 {a : ℕ} (ha : a < 2 ^ 119) : node0BlockZero a < 2 ^ 40 := by
  unfold node0BlockZero
  have ha39 : a >>> 80 < 2 ^ 39 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).2 (ha.trans_le (by decide))
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 20)).2
    ((Nat.mul_lt_mul_of_pos_right ha39 (by decide : 0 < 1048577)).trans_le (by decide))


noncomputable def KnotChunkValid (step0 ch : ℕ) (kc : KnotChunk) : Prop :=
  let xOf := fun r => MicroGrid.node0 (jlo0Const + step0 * r)
  let baseR := KW * ch
  let fX := fun u => xOf (baseR + u)
  let fXp := fun u => if baseR + u = 0 then xPrevInit else xOf (baseR + u - 1)
  let fXn := fun u => xOf (baseR + u + 1)
  kc.validCnt = min (nKnotsOf step0 - baseR) KW ∧
  kc.j0Base = jlo0Const + step0 * baseR ∧
  kc.X = word (2 ^ 128) KW fX ∧
  kc.mulX = word (2 ^ 128) KW (fun u => u * fX u) ∧
  kc.Xprev = word (2 ^ 128) KW fXp ∧
  kc.Xnext = word (2 ^ 128) KW fXn ∧
  (∀ u < KW, fX u < 2 ^ 40 ∧ fXp u < 2 ^ 40 ∧ fXn u < 2 ^ 40) ∧
  (∀ u < kc.validCnt, fXp u ≤ fX u ∧ 7000000000 ≤ fX u ∧ fX u ≤ XMAX)


theorem buildKnotChunks_sound {step0 : ℕ} {kcs : List KnotChunk}
    (hstep : step0 = 2 ∨ step0 = 4 ∨ step0 = 8 ∨ step0 = 16 ∨ step0 = 32 ∨ step0 = 64)
    (hrun : buildKnotChunks step0 = some kcs) :
    kcs.length = nChunkW step0 ∧
    (∀ ch < nChunkW step0, KnotChunkValid step0 ch (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩)) ∧
    XHI ≤ MicroGrid.node0 (jlo0Const + step0 * (nKnotsOf step0 - 1)) := by
  let xOf := fun r => MicroGrid.node0 (jlo0Const + step0 * r)
  have haux : ∀ (rem ch b xPrev : ℕ) (acc out : List KnotChunk),
      ch + rem = nChunkW step0 →
      b = knotBlock + 4 * step0 * ch →
      (ch = 0 → xPrev = xPrevInit) →
      (0 < ch → xPrev = xOf (KW * ch - 1)) →
      xPrev < 2 ^ 40 →
      ∀ (halen : acc.length = ch),
      (∀ i (hi : i < ch), KnotChunkValid step0 i (acc.reverse[i]'(by simp [hi, halen]))) →
      buildKnotChunksAux step0 rem (jlo0Const + step0 * (KW * ch)) (nKnotsOf step0 - KW * ch)
        (MicroGrid.anchor b) xPrev acc = some out →
      ∃ (hlen : out.length = nChunkW step0),
      (∀ i (hi : i < nChunkW step0), KnotChunkValid step0 i (out[i]'(hlen.symm ▸ hi))) ∧
      (0 < rem → XHI ≤ xOf (nKnotsOf step0 - 1)) := by
    intro rem; induction rem with
    | zero =>
      intro ch b xPrev acc out hsum _ _ _ _ halen hacc hr
      simp only [buildKnotChunksAux, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [halen, ← hsum], fun i hi => by simpa [← hsum] using hacc i (by omega), fun h => by omega⟩
    | succ rem ih =>
      intro ch b xPrev acc out hsum hb hx0 hxp hxlt halen hacc hr
      unfold buildKnotChunksAux at hr
      cases hm : microNodeW step0 (MicroGrid.anchor b) with
      | none => simp [hm] at hr
      | some p =>
        rcases p with ⟨aNext, X⟩; simp only [hm] at hr
        obtain ⟨haNext, halt, hXeq, hXlt⟩ := microNodeW_sound hstep hm
        have hb256 : 256 * b = jlo0Const + step0 * (KW * ch) := by
          rw [hb]; unfold knotBlock jlo0Const KW; ring
        have hfX_eq : ∀ u, MicroGrid.node0 (256 * b + step0 * u) = xOf (KW * ch + u) := fun u => by
          dsimp [xOf]; congr 1; rw [hb256]; ring
        rw [word_congr (fun u _ => hfX_eq u)] at hXeq
        have hXlt' : ∀ u < KW, xOf (KW * ch + u) < 2 ^ 40 := fun u hu => by
          rw [← hfX_eq u]; exact hXlt u hu
        have haN_lt : MicroGrid.anchor (b + 4 * step0) < 2 ^ 119 := by
          have : b + 4 * step0 = (b + 4 * step0 - 1) + 1 := by rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [this]; exact nextAnchor_lt_2_119 halt
        have hnbz_eq : node0BlockZero aNext = xOf (KW * ch + KW) := by
          rw [haNext, node0BlockZero_eq]; dsimp [xOf]; congr 1
          rw [mul_add, hb256]; unfold KW; ring
        have hnbz_lt : xOf (KW * ch + KW) < 2 ^ 40 := by
          rw [← hnbz_eq, haNext]; exact node0BlockZero_lt_2_40 haN_lt
        let fXp := fun u => if KW * ch + u = 0 then xPrevInit else xOf (KW * ch + u - 1)
        have hXp_eq : shiftPrevW xPrev X = word (2 ^ 128) KW fXp := by
          rw [hXeq, shiftPrevW_eq (fun u hu => (hXlt' u hu).trans (by decide))]
          refine word_congr fun u _ => ?_
          dsimp [fXp]; by_cases hu0 : u = 0
          · subst hu0; simp only [↓reduceIte, add_zero]
            by_cases hc0 : ch = 0
            · subst hc0; simp [hx0 rfl]
            · rw [ite_eq_right (by unfold KW; omega)]; exact hxp (by omega)
          · rw [ite_eq_right hu0, ite_eq_right (by omega)]; congr 1; omega
        have hXn_eq : shiftNextW X (node0BlockZero aNext) = word (2 ^ 128) KW (fun u => xOf (KW * ch + u + 1)) := by
          rw [hXeq, shiftNextW_eq (fun u hu => (hXlt' u hu).trans (by decide)), hnbz_eq]
          refine word_congr fun u hu => ?_
          split_ifs with h
          · congr 1
          · congr 1; omega
        have hXplt : ∀ u < KW, fXp u < 2 ^ 40 := fun u hu => by
          dsimp [fXp]; split_ifs with h0
          · decide
          · by_cases hu0 : u = 0
            · subst hu0; simp only [add_zero] at h0 ⊢
              rw [← hxp (by unfold KW at h0; omega)]; exact hxlt
            · simpa [show KW * ch + u - 1 = KW * ch + (u - 1) by omega] using hXlt' (u - 1) (by omega)
        have hXnlt : ∀ u < KW, xOf (KW * ch + u + 1) < 2 ^ 40 := fun u hu => by
          by_cases hlast : u + 1 < KW
          · simpa only [Nat.add_assoc] using hXlt' (u + 1) hlast
          · simpa only [show KW * ch + u + 1 = KW * ch + KW by omega] using hnbz_lt
        by_cases hck : checkKnotValid KPOW (min (nKnotsOf step0 - KW * ch) KW) X (shiftPrevW xPrev X) = true
        swap
        · rw [Bool.eq_false_iff.mpr hck] at hr; simp at hr
        rw [hck] at hr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
        by_cases hlast : (if rem = 0 then decide (XHI ≤ laneW X (min (nKnotsOf step0 - KW * ch) KW - 1)) else true) = true
        swap
        · rw [Bool.eq_false_iff.mpr hlast] at hr; simp at hr
        rw [hlast] at hr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
        have hvalid := checkKnotValid_sound KPOW le_rfl (min (nKnotsOf step0 - KW * ch) KW)
          (min_le_right ..) (fun u => xOf (KW * ch + u)) fXp hXlt' hXplt
          (fun u _ => by simp only [fXp, show KW * ch + (u + 1) ≠ 0 by omega, ↓reduceIte]; exact congrArg xOf (by omega))
          (by change checkKnotValid KPOW _ (word (2 ^ 128) KW _) (word (2 ^ 128) KW fXp) = true; rw [← hXeq, ← hXp_eq]; exact hck)
        have hmulX : mulIdxP KPOW X = word (2 ^ 128) KW (fun u => u * xOf (KW * ch + u)) := by
          rw [hXeq]; exact mulIdxP_eq le_rfl (fun u hu => (hXlt' u hu).trans (by decide))
        set kc : KnotChunk := ⟨min (nKnotsOf step0 - KW * ch) KW, jlo0Const + step0 * (KW * ch),
          X, mulIdxP KPOW X, shiftPrevW xPrev X, shiftNextW X (node0BlockZero aNext)⟩
        have hkcv : KnotChunkValid step0 ch kc :=
          ⟨rfl, rfl, hXeq, hmulX, hXp_eq, hXn_eq, fun u hu => ⟨hXlt' u hu, hXplt u hu, hXnlt u hu⟩, hvalid⟩
        have hxLast_eq : X >>> (128 * (KW - 1)) = xOf (KW * (ch + 1) - 1) := by
          rw [hXeq]
          have h := word_div_lanes (w := 128) (M := KW) (k := KW - 1) (by decide)
            (fun u => xOf (KW * ch + u)) (fun u hu => (hXlt' u hu).trans (by decide))
          rw [show KW - (KW - 1) = 1 by decide] at h
          rw [h]; simp only [word, range_one, sum_singleton, pow_zero, mul_one, add_zero]
          exact congrArg xOf (by unfold KW; omega)
        have hsub_eq : nKnotsOf step0 - KW * ch - min (nKnotsOf step0 - KW * ch) KW =
            nKnotsOf step0 - KW * (ch + 1) := by rw [mul_add, mul_one]; omega
        have hj0_eq : jlo0Const + step0 * (KW * ch) + step0 * KW =
            jlo0Const + step0 * (KW * (ch + 1)) := by ring
        rw [haNext, hxLast_eq, hsub_eq, hj0_eq] at hr
        have hacc' : ∀ i (hi : i < ch + 1),
            KnotChunkValid step0 i ((kc :: acc).reverse[i]'(by simp [halen, hi])) := fun i hi => by
          simp only [List.reverse_cons]
          by_cases hic : i < ch
          · rw [List.getElem_append_left (by simp [halen, hic])]; exact hacc i hic
          · have heq : i = ch := by omega
            subst heq
            rw [List.getElem_append_right (by simp [halen])]
            simpa [halen] using hkcv
        have halen' : (kc :: acc).length = ch + 1 := by rw [List.length_cons, halen]
        obtain ⟨hl, hg, hhi⟩ := ih (ch + 1) (b + 4 * step0) (xOf (KW * (ch + 1) - 1)) (kc :: acc) out
          (by omega) (by rw [hb]; ring) (fun h => by omega) (fun _ => rfl)
          (by simpa only [show KW * (ch + 1) - 1 = KW * ch + (KW - 1) by unfold KW; omega] using hXlt' (KW - 1) (by decide))
          halen' hacc' hr
        refine ⟨hl, hg, fun _ => ?_⟩
        by_cases hrem0 : rem = 0
        · subst hrem0
          simp only [↓reduceIte, decide_eq_true_eq] at hlast
          have hvc_pos : 0 < nKnotsOf step0 - KW * ch ∧ nKnotsOf step0 - KW * ch ≤ KW := by
            unfold nChunkW at hsum; unfold nKnotsOf jhi0Const jlo0Const KW at hsum ⊢
            rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hvc_eq : min (nKnotsOf step0 - KW * ch) KW = nKnotsOf step0 - KW * ch := min_eq_left hvc_pos.2
          rw [hvc_eq, hXeq, laneW_eq (fun u hu => (hXlt' u hu).trans (by decide)) (by omega)] at hlast
          rwa [show KW * ch + (nKnotsOf step0 - KW * ch - 1) = nKnotsOf step0 - 1 by omega] at hlast
        · exact hhi (by omega)
  unfold buildKnotChunks at hrun
  rw [← kKnotAnchor.down.1] at hrun
  have hnc_pos : 0 < nChunkW step0 := by
    unfold nChunkW nKnotsOf jhi0Const jlo0Const KW
    rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hl, hg, hhi⟩ := haux (nChunkW step0) 0 knotBlock xPrevInit [] kcs
    (Nat.zero_add _) (by simp) (fun _ => rfl) (fun h => by omega) (by decide) rfl
    (fun i hi => by omega) (by simpa only [mul_zero, add_zero, Nat.sub_zero] using hrun)
  exact ⟨hl, fun ch hch => by rw [List.getD_eq_getElem _ _ (hl.symm ▸ hch)]; exact hg ch hch, hhi hnc_pos⟩


theorem advanceLong_sound {sp : ModSpec} {c dCur dCap : ℕ} {cur : LongEntry}
    {rem : List (ℕ × LongEntry)} (hjtv : JumpTableValid sp c ((dCur, cur) :: rem))
    (hle : dCur ≤ dCap) (hDM : dCap ≤ DMAX) :
    let res := advanceLong dCap cur rem
    ∃ dCur', dCur' ≤ dCap ∧ JumpTableValid sp c ((dCur', res.1) :: res.2) ∧
      LongEntryValid sp c dCap res.1 := by
  induction rem generalizing dCur cur with
  | nil => exact ⟨dCur, hle, hjtv, hjtv dCap hle hDM⟩
  | cons nxt rest ih =>
    rcases nxt with ⟨dNext, eNext⟩
    unfold advanceLong
    by_cases hd : dNext ≤ dCap
    · have hb : Nat.ble dNext dCap = true := Nat.ble_eq.mpr hd
      simp only [hb, ↓reduceIte]; exact ih hjtv.2 hd
    · have hb : Nat.ble dNext dCap = false := by
        cases h : Nat.ble dNext dCap
        · rfl
        · exact (hd (Nat.le_of_ble_eq_true h)).elim
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨dCur, hle, hjtv, hjtv.1 dCap hle (by omega)⟩


noncomputable def ShortAt0 (sp : ModSpec) (c j0 alP alN blP blN ahP ahN bhP bhN scLP scLN scHP scHN : ℕ) : Prop :=
  alP < 2 ^ 66 ∧ alN < 2 ^ 66 ∧ blP < 2 ^ 88 ∧ blN < 2 ^ 88 ∧
  ahP < 2 ^ 66 ∧ ahN < 2 ^ 66 ∧ bhP < 2 ^ 88 ∧ bhN < 2 ^ 88 ∧
  scLP < 2 ^ 94 ∧ scLN < 2 ^ 94 ∧ scHP < 2 ^ 94 ∧ scHN < 2 ^ 94 ∧
  ∀ (V : AF), shortFactors (rough W9 ζ) BCUT * V = 1 →
    j0 ≤ 15000000 → 7000000000 ≤ MicroGrid.node0 j0 → MicroGrid.node0 j0 ≤ XMAX →
    let S := ∑ n ∈ residueRange (MicroGrid.node0 j0) sp.q (elemIdx sp c),
      (F260.D (shortFactors (rough W9 ζ) BCUT) * V) n
    ((scLP + j0 * alP + blP : ℕ) : ℝ) - ((scLN + j0 * alN + blN : ℕ) : ℝ) ≤ (S0_0 : ℝ) * S ∧
    (S0_0 : ℝ) * S ≤ ((scHP + j0 * ahP + bhP : ℕ) : ℝ) - ((scHN + j0 * ahN + bhN : ℕ) : ℝ)


theorem knot_alg_lo {next shN bNegHi errVal shP aLoInt bPosLo sqCur aLoReal errReal sShort sLong sNr sq4 : ℝ}
    (hok : next + shN + bNegHi + errVal ≤ shP + aLoInt + bPosLo + sqCur)
    (hsh : shP - shN ≤ sShort)
    (hlg : aLoReal + bPosLo - bNegHi - errReal ≤ sLong)
    (hnr : 0 ≤ sNr)
    (ha : aLoInt ≤ aLoReal) (he : errReal ≤ errVal) (hsq : sqCur ≤ sq4) :
    next - sq4 ≤ sNr + sShort + sLong := by linarith

theorem knot_alg_hi {prev shN bNegLo errVal shP aHiInt bPosHi sqPrev aHiReal errReal sShort sLong sNr nr250 sq4 : ℝ}
    (hok : shP + aHiInt + bPosHi + errVal + nr250 ≤ prev + shN + bNegLo + sqPrev)
    (hsh : sShort ≤ shP - shN)
    (hlg : sLong ≤ aHiReal + bPosHi - bNegLo + errReal)
    (hnr : sNr ≤ nr250)
    (ha : aHiReal ≤ aHiInt) (he : errReal ≤ errVal) (hsq : sqPrev ≤ sq4) :
    sNr + sShort + sLong ≤ prev + sq4 := by linarith


theorem knotOk0_sound {sp : ModSpec} (hsv : SpecValid sp)
    {c j0 xPrev xNext sqPrev sqCur alP alN blP blN ahP ahN bhP bhN scLP scLN scHP scHN errVal : ℕ}
    {ent : LongEntry}
    (hj15 : j0 ≤ 15000000) (hj_lo : jlo0Const ≤ j0)
    (hx7 : 7000000000 ≤ MicroGrid.node0 j0) (hxM : MicroGrid.node0 j0 ≤ XMAX)
    (hsqC : sqCur * sqCur ≤ MicroGrid.node0 j0) (hsqP : sqPrev * sqPrev ≤ xPrev)
    (hlong : LongEntryValid sp c (MicroGrid.node0 j0 / (BCUT + 1)) ent)
    (hshort : ShortAt0 sp c j0 alP alN blP blN ahP ahN bhP bhN scLP scLN scHP scHN)
    (herr : epHi sp * (2 * ent.nD * (512 * j0 + 257) - ent.sLogLo) ≤ errVal)
    (hok : knotOk0 sp ent j0 (MicroGrid.node0 j0) xPrev xNext sqPrev sqCur
      alP alN blP blN ahP ahN bhP bhN scLP scLN scHP scHN errVal) :
    (xNext : ℝ) / (sp.phi : ℝ) - 4 * √(MicroGrid.node0 j0 : ℝ) ≤ psiMod (MicroGrid.node0 j0) sp.q (elemIdx sp c) ∧
    psiMod (MicroGrid.node0 j0) sp.q (elemIdx sp c) ≤ (xPrev : ℝ) / (sp.phi : ℝ) + 4 * √(xPrev : ℝ) := by
  let x := MicroGrid.node0 j0
  have hxB : BCUT + 1 ≤ x := by unfold BCUT; omega
  have hx_lt_sq : x < (BCUT + 1) * (BCUT + 1) := by unfold BCUT XMAX at *; omega
  obtain ⟨V, hV, hsplit⟩ := rough_vonMangoldt_split W9 BCUT (by decide)
  have hpsi_split : psiMod x sp.q (elemIdx sp c) =
      (∑ k ∈ (residueRange x sp.q (elemIdx sp c)).filter (fun k => ¬k.Coprime W9), ArithmeticFunction.vonMangoldt k) +
      (∑ n ∈ residueRange x sp.q (elemIdx sp c), (F260.D (shortFactors (rough W9 ζ) BCUT) * V) n) +
      (∑ n ∈ residueRange x sp.q (elemIdx sp c), F260.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) := by
    unfold psiMod
    rw [← Finset.sum_filter_add_sum_filter_not (residueRange x sp.q (elemIdx sp c)) (fun k => k.Coprime W9)]
    have hrough_eq : (∑ k ∈ (residueRange x sp.q (elemIdx sp c)).filter (fun k => k.Coprime W9), ArithmeticFunction.vonMangoldt k) =
        ∑ n ∈ residueRange x sp.q (elemIdx sp c), rough W9 ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ => rfl
    rw [add_comm, hrough_eq, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun n hn => ?_)
    simp only [residueRange, mem_filter, mem_range] at hn
    exact hsplit n (by omega)
  have hnr := nonrough_vonMangoldt_bounds x sp.q (elemIdx sp c) hxM
  have hsh_b := hshort.2.2.2.2.2.2.2.2.2.2.2.2 V hV hj15 hx7 hxM
  have hlg_b := hlong.2.2.2 x hxB hxM rfl
  dsimp only at hlg_b
  have hlog0 := MicroGrid.node0_log_bounds j0 hj15 hx7
  have hLD : (LDEN : ℝ) = 512 * 524288 := by norm_num [LDEN]
  have hlog_lo : (512 * (j0 : ℝ) + 255) ≤ (LDEN : ℝ) * Real.log (x : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog0.1 (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
    rw [hLD] at hm ⊢
    have hs : (512 : ℝ) * 524288 * (((j0 : ℝ) + 1 / 2 - 1 / 512) / 524288) = 512 * (j0 : ℝ) + 255 := by ring
    linarith only [hm, hs]
  have hlog_hi : (LDEN : ℝ) * Real.log (x : ℝ) ≤ (512 * (j0 : ℝ) + 257) := by
    have hm := mul_le_mul_of_nonneg_left hlog0.2 (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
    rw [hLD] at hm ⊢
    have hs : (512 : ℝ) * 524288 * (((j0 : ℝ) + 1 / 2 + 1 / 512) / 524288) = 512 * (j0 : ℝ) + 257 := by ring
    linarith only [hm, hs]
  have hLD_le : LDEN ≤ 512 * j0 + 255 := by unfold LDEN jlo0Const at *; omega
  have hlLo_le : ((512 * j0 + 255 - LDEN : ℕ) : ℝ) ≤ (LDEN : ℝ) * (Real.log (x : ℝ) - 1) := by
    rw [Nat.cast_sub hLD_le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_sub, mul_one]
    linarith only [hlog_lo]
  have hlHi_ge : (LDEN : ℝ) * (Real.log (x : ℝ) - 1) ≤ ((512 * j0 + 257 - LDEN : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : LDEN ≤ 512 * j0 + 257), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_sub, mul_one]
    linarith only [hlog_hi]
  have haLo_mul : (ent.aLo : ℝ) * (((512 * j0 + 255 - LDEN : ℕ) : ℝ) * (x : ℝ)) ≤
      (ent.aLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlLo_le (Nat.cast_nonneg x)) (Nat.cast_nonneg ent.aLo)
    linarith only [hm]
  have haHi_mul : (ent.aHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) ≤
      (ent.aHi : ℝ) * (((512 * j0 + 257 - LDEN : ℕ) : ℝ) * (x : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlHi_ge (Nat.cast_nonneg x)) (Nat.cast_nonneg ent.aHi)
    linarith only [hm]
  have herr_R : (epHi sp : ℝ) * (2 * (ent.nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (ent.sLogLo : ℝ)) ≤ (errVal : ℝ) := by
    have h1 : 2 * (ent.nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (ent.sLogLo : ℝ) ≤
        ((2 * ent.nD * (512 * j0 + 257) - ent.sLogLo : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog_hi (by positivity : (0 : ℝ) ≤ 2 * (ent.nD : ℝ))
      by_cases hsub : ent.sLogLo ≤ 2 * ent.nD * (512 * j0 + 257)
      · rw [Nat.cast_sub hsub]
        have hcast : ((2 * ent.nD * (512 * j0 + 257) : ℕ) : ℝ) = 2 * (ent.nD : ℝ) * (512 * (j0 : ℝ) + 257) := by
          push_cast; ring
        rw [hcast]; linarith only [hm]
      · have h0 : 2 * ent.nD * (512 * j0 + 257) - ent.sLogLo = 0 := by omega
        rw [h0, Nat.cast_zero]
        have hlt : ((2 * ent.nD * (512 * j0 + 257) : ℕ) : ℝ) < (ent.sLogLo : ℝ) := by
          exact_mod_cast (by omega : 2 * ent.nD * (512 * j0 + 257) < ent.sLogLo)
        push_cast at hlt; linarith only [hm, hlt]
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (by exact_mod_cast herr)
  have hsqC_R : (sqCur : ℝ) ≤ √(x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast hsqC
  have hsqP_R : (sqPrev : ℝ) ≤ √(xPrev : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast hsqP
  have hphi_posR : (0 : ℝ) < (sp.phi : ℝ) := by exact_mod_cast sv_phi_pos hsv
  have hSL_pos : (0 : ℝ) < (S0_0 : ℝ) * (LDEN : ℝ) := by norm_num [S0_0, M0, LDEN]
  have hdiv_lo := S0Lo_cast_ge (sp := sp) (sv_phi_pos hsv)
  have hdiv_hi := S0Hi_cast_le (sp := sp) (sv_phi_pos hsv)
  unfold knotOk0 at hok; dsimp only at hok
  have hok1 : ((((S0Lo sp) * xNext) <<< 28 : ℕ) : ℝ) +
      (((scLN + j0 * alN + blN) <<< 28 : ℕ) : ℝ) + (ent.bNegHi : ℝ) + (errVal : ℝ) ≤
      (((scLP + j0 * alP + blP) <<< 28 : ℕ) : ℝ) + (ent.aLo : ℝ) * (((512 * j0 + 255 - LDEN : ℕ) : ℝ) * (x : ℝ)) +
      (ent.bPosLo : ℝ) + (((4 * S0_0 * sqCur) <<< 28 : ℕ) : ℝ) := by exact_mod_cast hok.1
  have hok2 : (((scHP + j0 * ahP + bhP) <<< 28 : ℕ) : ℝ) + (ent.aHi : ℝ) * (((512 * j0 + 257 - LDEN : ℕ) : ℝ) * (x : ℝ)) +
      (ent.bPosHi : ℝ) + (errVal : ℝ) + (((250 * S0_0) <<< 28 : ℕ) : ℝ) ≤
      ((((S0_0 / sp.phi) * xPrev) <<< 28 : ℕ) : ℝ) + (((scHN + j0 * ahN + bhN) <<< 28 : ℕ) : ℝ) +
      (ent.bNegLo : ℝ) + (((4 * S0_0 * sqPrev) <<< 28 : ℕ) : ℝ) := by exact_mod_cast hok.2
  have hsh28 : ∀ n : ℕ, ((n <<< 28 : ℕ) : ℝ) = (n : ℝ) * (LDEN : ℝ) := fun n => by
    rw [Nat.shiftLeft_eq, Nat.cast_mul]
  simp only [hsh28] at hok1 hok2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hok1 hok2
  have hok1' : ((S0_0 : ℝ) / (sp.phi : ℝ) * (xNext : ℝ)) * (LDEN : ℝ) +
      (((scLN + j0 * alN + blN) <<< 28 : ℕ) : ℝ) + (ent.bNegHi : ℝ) + (errVal : ℝ) ≤
      (((scLP + j0 * alP + blP) <<< 28 : ℕ) : ℝ) + (ent.aLo : ℝ) * (((512 * j0 + 255 - LDEN : ℕ) : ℝ) * (x : ℝ)) +
      (ent.bPosLo : ℝ) + (((4 * S0_0 * sqCur) <<< 28 : ℕ) : ℝ) := by
    have hle : ((S0_0 : ℝ) / (sp.phi : ℝ)) * (xNext : ℝ) * (LDEN : ℝ) ≤
        ((S0Lo sp : ℕ) : ℝ) * (xNext : ℝ) * (LDEN : ℝ) := by
      have h1 : ((S0_0 : ℝ) / (sp.phi : ℝ)) * (xNext : ℝ) ≤ ((S0Lo sp : ℕ) : ℝ) * (xNext : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_lo (Nat.cast_nonneg xNext)
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg LDEN)
    simp only [hsh28, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact le_trans (add_le_add (add_le_add (add_le_add hle le_rfl) le_rfl) le_rfl) hok1
  have hok2' : (((scHP + j0 * ahP + bhP) <<< 28 : ℕ) : ℝ) + (ent.aHi : ℝ) * (((512 * j0 + 257 - LDEN : ℕ) : ℝ) * (x : ℝ)) +
      (ent.bPosHi : ℝ) + (errVal : ℝ) + (((250 * S0_0) <<< 28 : ℕ) : ℝ) ≤
      ((S0_0 : ℝ) / (sp.phi : ℝ) * (xPrev : ℝ)) * (LDEN : ℝ) + (((scHN + j0 * ahN + bhN) <<< 28 : ℕ) : ℝ) +
      (ent.bNegLo : ℝ) + (((4 * S0_0 * sqPrev) <<< 28 : ℕ) : ℝ) := by
    have hle : (((S0_0 / sp.phi : ℕ) : ℝ) * (xPrev : ℝ)) * (LDEN : ℝ) ≤
        ((S0_0 : ℝ) / (sp.phi : ℝ)) * (xPrev : ℝ) * (LDEN : ℝ) := by
      have h1 : (((S0_0 / sp.phi : ℕ) : ℝ) * (xPrev : ℝ)) ≤ ((S0_0 : ℝ) / (sp.phi : ℝ)) * (xPrev : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_hi (Nat.cast_nonneg xPrev)
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg LDEN)
    simp only [hsh28, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact le_trans hok2 (add_le_add (add_le_add (add_le_add hle le_rfl) le_rfl) le_rfl)
  simp only [hsh28, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hok1' hok2'
  have hsh_lo := mul_le_mul_of_nonneg_right hsh_b.1 (by positivity : (0 : ℝ) ≤ (LDEN : ℝ))
  have hsh_hi := mul_le_mul_of_nonneg_right hsh_b.2 (by positivity : (0 : ℝ) ≤ (LDEN : ℝ))
  rw [sub_mul] at hsh_lo hsh_hi
  have hS_comm : ∀ s : ℝ, (S0_0 : ℝ) * s * (LDEN : ℝ) = (S0_0 : ℝ) * (LDEN : ℝ) * s := fun _ => by ring
  rw [hS_comm] at hsh_lo hsh_hi
  have hnr_lo := mul_le_mul_of_nonneg_left hnr.1 hSL_pos.le
  rw [mul_zero] at hnr_lo
  have hnr_hi := mul_le_mul_of_nonneg_left hnr.2 hSL_pos.le
  rw [show (S0_0 : ℝ) * (LDEN : ℝ) * 250 = 250 * (S0_0 : ℝ) * (LDEN : ℝ) by ring] at hnr_hi
  have hsqC_mul : 4 * (S0_0 : ℝ) * (sqCur : ℝ) * (LDEN : ℝ) ≤ (S0_0 : ℝ) * (LDEN : ℝ) * (4 * √(x : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsqC_R (by positivity : (0 : ℝ) ≤ 4 * (S0_0 : ℝ) * (LDEN : ℝ))
    linarith only [this]
  have hsqP_mul : 4 * (S0_0 : ℝ) * (sqPrev : ℝ) * (LDEN : ℝ) ≤ (S0_0 : ℝ) * (LDEN : ℝ) * (4 * √(xPrev : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsqP_R (by positivity : (0 : ℝ) ≤ 4 * (S0_0 : ℝ) * (LDEN : ℝ))
    linarith only [this]
  have hNext_re : (S0_0 : ℝ) / (sp.phi : ℝ) * (xNext : ℝ) * (LDEN : ℝ) =
      (S0_0 : ℝ) * (LDEN : ℝ) * ((xNext : ℝ) / (sp.phi : ℝ)) := by ring
  have hPrev_re : (S0_0 : ℝ) / (sp.phi : ℝ) * (xPrev : ℝ) * (LDEN : ℝ) =
      (S0_0 : ℝ) * (LDEN : ℝ) * ((xPrev : ℝ) / (sp.phi : ℝ)) := by ring
  change (xNext : ℝ) / (sp.phi : ℝ) - 4 * √(x : ℝ) ≤ psiMod x sp.q (elemIdx sp c) ∧
    psiMod x sp.q (elemIdx sp c) ≤ (xPrev : ℝ) / (sp.phi : ℝ) + 4 * √(xPrev : ℝ)
  constructor
  · apply le_of_mul_le_mul_left _ hSL_pos
    rw [hpsi_split, mul_add, mul_add, mul_sub, ← hNext_re]
    exact knot_alg_lo hok1' (by simp only [Nat.cast_add, Nat.cast_mul] at hsh_lo; exact hsh_lo) hlg_b.1 hnr_lo haLo_mul herr_R hsqC_mul
  · apply le_of_mul_le_mul_left _ hSL_pos
    rw [hpsi_split, mul_add, mul_add, mul_add, ← hPrev_re]
    exact knot_alg_hi hok2' (by simp only [Nat.cast_add, Nat.cast_mul] at hsh_hi; exact hsh_hi) hlg_b.2 hnr_hi haHi_mul herr_R hsqP_mul


theorem sqrt_lt_2_20 {x : ℕ} (hx : x < 2 ^ 40) : Nat.sqrt x < 2 ^ 20 := by
  rw [Nat.sqrt_lt']; exact hx

theorem pfx1W_spec {g : ℕ → ℕ} (htot : total g KW < 2 ^ 128 - 1) :
    let res := pfx1W (word (2 ^ 128) KW g)
    res.1 = total g KW ∧
    res.2 = word (2 ^ 128) KW (fun u => total g (u + 1)) := by
  unfold pfx1W rad128; dsimp only
  rw [Nat.one_shiftLeft]
  have ht : word (2 ^ 128) KW g % (2 ^ 128 - 1) = total g KW := by
    rw [word_mod g KW (2 ^ 128) (by decide), Nat.mod_eq_of_lt htot]
  refine ⟨ht, ?_⟩
  rw [ht, Nat.shiftLeft_eq, pow_mul]
  exact prefixes g KW (2 ^ 128) (by decide)


theorem pfx2W_spec {g : ℕ → ℕ} (htot1 : total g KW < 2 ^ 116) :
    let res := pfx2W (word (2 ^ 128) KW g)
    res.1 = total g KW ∧
    res.2.1 = ∑ u ∈ range (KW - 1), total g (u + 1) ∧
    res.2.2.1 = word (2 ^ 128) KW (fun u => total g (u + 1)) ∧
    res.2.2.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range u, total g (v + 1)) := by
  have ht1_lt : total g KW < 2 ^ 128 - 1 := by omega
  have ht2_le : total (fun u => total g (u + 1)) KW ≤ KW * total g KW := by
    calc total (fun u => total g (u + 1)) KW
        ≤ ∑ _u ∈ range KW, total g KW := Finset.sum_le_sum fun u hu =>
          Finset.sum_le_sum_of_subset (Finset.range_mono (by have := mem_range.mp hu; omega))
      _ = KW * total g KW := by simp
  have ht2_lt : total (fun u => total g (u + 1)) KW < 2 ^ 128 - 1 :=
    calc total (fun u => total g (u + 1)) KW
        ≤ KW * total g KW := ht2_le
      _ < KW * 2 ^ 116 := Nat.mul_lt_mul_of_pos_left htot1 (by decide)
      _ < 2 ^ 128 - 1 := by decide
  unfold pfx2W rad128; dsimp only
  rw [Nat.one_shiftLeft]
  have ht1 : word (2 ^ 128) KW g % (2 ^ 128 - 1) = total g KW := by
    rw [word_mod g KW (2 ^ 128) (by decide), Nat.mod_eq_of_lt ht1_lt]
  have hp1 : ((total g KW <<< (128 * KW)) - word (2 ^ 128) KW g) / (2 ^ 128 - 1) =
      word (2 ^ 128) KW (fun u => total g (u + 1)) := by
    rw [Nat.shiftLeft_eq, pow_mul]; exact prefixes g KW (2 ^ 128) (by decide)
  have ht2 : word (2 ^ 128) KW (fun u => total g (u + 1)) % (2 ^ 128 - 1) =
      total (fun u => total g (u + 1)) KW := by
    rw [word_mod _ KW (2 ^ 128) (by decide), Nat.mod_eq_of_lt ht2_lt]
  have hp2 : ((total (fun u => total g (u + 1)) KW <<< (128 * KW)) -
      word (2 ^ 128) KW (fun u => total g (u + 1))) / (2 ^ 128 - 1) =
      word (2 ^ 128) KW (fun u => ∑ v ∈ range (u + 1), total g (v + 1)) := by
    rw [Nat.shiftLeft_eq, pow_mul]; exact prefixes (fun u => total g (u + 1)) KW (2 ^ 128) (by decide)
  rw [ht1, hp1, ht2, hp2]
  have ht2_split : total (fun u => total g (u + 1)) KW =
      (∑ u ∈ range (KW - 1), total g (u + 1)) + total g KW := by
    unfold total; conv_lhs => rw [show KW = (KW - 1) + 1 by decide, Finset.sum_range_succ]
    rfl
  refine ⟨rfl, by rw [ht2_split, Nat.add_sub_cancel], rfl, ?_⟩
  have hsh := shiftPrevW_eq (f := fun u => ∑ v ∈ range (u + 1), total g (v + 1)) (fun u hu => by
    have : ∑ v ∈ range (u + 1), total g (v + 1) ≤ total (fun u => total g (u + 1)) KW :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega) 0
  simp only [shiftPrevW, add_zero] at hsh
  rw [hsh]; refine word_congr fun u _ => ?_
  cases u with
  | zero => simp
  | succ u => simp


theorem block_abel_id (m0 st : ℕ) (a : ℕ → ℕ) (u : ℕ) :
    let dC := fun i => ∑ v ∈ range st, a (st * i + v)
    let dW := fun i => ∑ v ∈ range st, (st - 1 - v) * a (st * i + v)
    let P1 := ∑ i ∈ range (u + 1), dC i
    let P2' := ∑ i ∈ range u, ∑ r ∈ range (i + 1), dC r
    let Q1 := ∑ i ∈ range (u + 1), dW i
    (st - 1 ≤ m0) →
    (∑ t ∈ range (st * (u + 1)), (m0 - (st - 1) + t) * a t) + st * P2' + Q1 =
      (m0 + st * u) * P1 := by
  intro dC dW P1 P2' Q1 hm0
  have hstep : ∀ i, (∑ v ∈ range st, (m0 - (st - 1) + (st * i + v)) * a (st * i + v)) + dW i =
      (m0 + st * i) * dC i := fun i => by
    dsimp [dC, dW]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := mem_range.mp hv
    rw [← add_mul]; congr 1; omega
  have hgrp : (∑ t ∈ range (st * (u + 1)), (m0 - (st - 1) + t) * a t) =
      ∑ i ∈ range (u + 1), ∑ v ∈ range st, (m0 - (st - 1) + (st * i + v)) * a (st * i + v) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show st * (u + 1 + 1) = st * (u + 1) + st by ring, Finset.sum_range_add,
        Finset.sum_range_succ, ih]
  have hsum_i : (∑ t ∈ range (st * (u + 1)), (m0 - (st - 1) + t) * a t) + Q1 =
      ∑ i ∈ range (u + 1), (m0 + st * i) * dC i := by
    rw [hgrp]; dsimp [Q1]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hstep i
  have habel : ∀ n, (∑ i ∈ range (n + 1), i * dC i) + (∑ i ∈ range n, ∑ r ∈ range (i + 1), dC r) =
      n * ∑ i ∈ range (n + 1), dC i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (fun i => i * dC i), Finset.sum_range_succ (fun i => ∑ r ∈ range (i + 1), dC r)]
      have htot : (∑ i ∈ range (n + 1 + 1), dC i) = (∑ i ∈ range (n + 1), dC i) + dC (n + 1) :=
        Finset.sum_range_succ dC (n + 1)
      rw [htot]; linarith only [ih]
  have hsplit : (∑ i ∈ range (u + 1), (m0 + st * i) * dC i) =
      m0 * P1 + st * (∑ i ∈ range (u + 1), i * dC i) := by
    dsimp [P1]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hab := congrArg (st * ·) (habel u)
  rw [mul_add] at hab
  dsimp only [P1, P2'] at hsplit ⊢
  linarith only [hsum_i, hsplit, hab]


theorem block_count_id (st : ℕ) (a : ℕ → ℕ) (u : ℕ) :
    (∑ t ∈ range (st * (u + 1)), a t) = ∑ i ∈ range (u + 1), ∑ v ∈ range st, a (st * i + v) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show st * (u + 1 + 1) = st * (u + 1) + st by ring, Finset.sum_range_add,
      Finset.sum_range_succ, ih]

theorem runBatchTailH1_eq (sp : ModSpec) (rows : List (List ℕ)) (sh w : ℕ) (ks : List ℕ)
    (inc1 : Bool) :
    runBatchTailH1 sp (FastUnpack.buildAllH1Fast sp rows sh w) sh w ks inc1 =
      runBatchTail sp rows sh w ks inc1 := rfl


theorem checkClassPairAuto_fst {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)}
    {l1 l2 l3 l4 l5 l6 l7 : List LevelSum} {lo0 cnt0 lo1 cnt1 : ℕ}
    (h : checkClassPairAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 lo1 cnt1 = true) :
    checkClassRangeAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 = true := by
  unfold checkClassPairAuto at h
  unfold checkClassRangeAuto checkClassRange
  cases hk : buildKnotChunks sp.st0 with
  | none => simp [hk] at h
  | some kcs =>
    simp only [hk, Bool.and_eq_true] at h
    exact h.1


theorem checkClassPairAuto_snd {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)}
    {l1 l2 l3 l4 l5 l6 l7 : List LevelSum} {lo0 cnt0 lo1 cnt1 : ℕ}
    (h : checkClassPairAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 lo1 cnt1 = true) :
    checkClassRangeAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo1 cnt1 = true := by
  unfold checkClassPairAuto at h
  unfold checkClassRangeAuto checkClassRange
  cases hk : buildKnotChunks sp.st0 with
  | none => simp [hk] at h
  | some kcs =>
    simp only [hk, Bool.and_eq_true] at h
    exact h.2


theorem level_real_bound {sp : ModSpec} (hsv : SpecValid sp) {c k j0 : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hj15 : j0 ≤ 15000000) (hjlo : jlo0Const ≤ j0)
    (hdvd_j : 2 ^ shOf sp k ∣ j0)
    (hx7 : 7000000000 ≤ MicroGrid.node0 j0) :
    let sh := shOf sp k
    let j := j0 / 2 ^ sh
    let x := MicroGrid.node0 j0
    let pk := (1 <<< sh : ℕ)
    let ck := (1260 / k) * 4096
    let cnt := fun i => countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) i
    let Cl := ∑ i ∈ range (j - k + 1), cnt i
    let Wl := ∑ i ∈ range (j - k + 1), i * cnt i
    let Cu := ∑ i ∈ range (j + 1), cnt i
    let Wu := ∑ i ∈ range (j + 1), i * cnt i
    let mass := ∑ n ∈ residueRange x sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ k) n
    (pk : ℝ) * ((ck : ℝ) * (Wl : ℝ) - 1260 * (Cl : ℝ)) ≤ (S0_0 : ℝ) * (1 / (k : ℝ) * mass) ∧
    (S0_0 : ℝ) * (1 / (k : ℝ) * mass) ≤ (pk : ℝ) * ((ck : ℝ) * (Wu : ℝ) + (1260 * 4096 : ℝ) * (Cu : ℝ)) := by
  intro sh j x pk ck cnt Cl Wl Cu Wu mass
  have hsh : sh ≤ 4 := (sv_sh_ok hsv hk1 hk7).2.1
  have hj_sh : j <<< sh = j0 := by
    rw [Nat.shiftLeft_eq]; exact Nat.div_mul_cancel hdvd_j
  have hxQ : MicroGrid.nodeQ sh j = x := by unfold MicroGrid.nodeQ; rw [hj_sh]
  have hxpos : 0 < x := by omega
  have hlog := MicroGrid.nodeQ_log_bounds hsh (hj_sh.symm ▸ hj15) (hxQ.symm ▸ hx7)
  rw [hxQ] at hlog
  have hwb := weighted_power_boundsQ (q := sp.q) (sh := sh) (k := k) (a := elemIdx sp c) (x := x) (j := j)
    hsh hxpos hk7 hlog.1 hlog.2
  have hj_ge7 : 7 ≤ j := by
    have : 7 * 2 ^ sh ≤ j0 := by
      have : 2 ^ sh ≤ 16 := (Nat.pow_le_pow_right (by decide) hsh).trans (by decide)
      unfold jlo0Const at hjlo; omega
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr this
  have hfilt : (range (j + 1)).filter (fun i => i + k ≤ j) = range (j - k + 1) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [hfilt] at hwb
  have hL_alg : (∑ i ∈ range (j - k + 1), lowWeightQ sh k i * (cnt i : ℝ)) =
      ((Wl : ℝ) - (k : ℝ) / 4096 * (Cl : ℝ)) / (MicroGrid.Mq sh : ℝ) := by
    dsimp only [lowWeightQ, Wl, Cl]
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hU_alg : (∑ i ∈ range (j + 1), highWeightQ sh k i * (cnt i : ℝ)) =
      ((Wu : ℝ) + (k : ℝ) * (Cu : ℝ)) / (MicroGrid.Mq sh : ℝ) := by
    dsimp only [highWeightQ, Wu, Cu]
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hMq_mul : MicroGrid.Mq sh * pk = M0 := by
    dsimp [pk]; unfold MicroGrid.Mq M0; interval_cases sh <;> decide
  have hMq_ne : (MicroGrid.Mq sh : ℝ) ≠ 0 := by
    have : 0 < MicroGrid.Mq sh := by unfold MicroGrid.Mq M0; interval_cases sh <;> decide
    exact_mod_cast this.ne'
  have hdk : k ∣ 1260 := by interval_cases k <;> decide
  have hkd : ((1260 / k : ℕ) : ℝ) * (k : ℝ) = 1260 := by exact_mod_cast Nat.div_mul_cancel hdk
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hfact : (S0_0 : ℝ) * (1 / (k : ℝ)) / (MicroGrid.Mq sh : ℝ) = (pk : ℝ) * (ck : ℝ) := by
    have hMqR : (MicroGrid.Mq sh : ℝ) * (pk : ℝ) = (M0 : ℝ) := by exact_mod_cast hMq_mul
    have hS0R : (S0_0 : ℝ) = 1260 * 4096 * (M0 : ℝ) := by unfold S0_0; simp only [Nat.cast_mul, Nat.cast_ofNat]
    dsimp [ck]; rw [hS0R]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_one_div, div_div, div_eq_iff (mul_ne_zero hk_ne hMq_ne)]
    calc (1260 : ℝ) * 4096 * (M0 : ℝ)
        = (((1260 / k : ℕ) : ℝ) * (k : ℝ)) * 4096 * ((MicroGrid.Mq sh : ℝ) * (pk : ℝ)) := by rw [hkd, hMqR]
      _ = (pk : ℝ) * (((1260 / k : ℕ) : ℝ) * 4096) * ((k : ℝ) * (MicroGrid.Mq sh : ℝ)) := by ring
  have hck_k : (ck : ℝ) * (k : ℝ) = 1260 * 4096 := by
    dsimp [ck]; push_cast; linarith only [hkd]
  have hpos_f : 0 ≤ (S0_0 : ℝ) * (1 / (k : ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hL_alg ▸ hwb.1) hpos_f
  have h2 := mul_le_mul_of_nonneg_left (hU_alg ▸ hwb.2) hpos_f
  have hre1 : (S0_0 : ℝ) * (1 / (k : ℝ)) * (((Wl : ℝ) - (k : ℝ) / 4096 * (Cl : ℝ)) / (MicroGrid.Mq sh : ℝ)) =
      (pk : ℝ) * ((ck : ℝ) * (Wl : ℝ) - 1260 * (Cl : ℝ)) := by
    rw [← mul_div_assoc, mul_div_right_comm, hfact]
    have h1260 : (ck : ℝ) * ((k : ℝ) / 4096) = 1260 := by linarith only [hck_k]
    calc (pk : ℝ) * (ck : ℝ) * ((Wl : ℝ) - (k : ℝ) / 4096 * (Cl : ℝ))
        = (pk : ℝ) * ((ck : ℝ) * (Wl : ℝ) - ((ck : ℝ) * ((k : ℝ) / 4096)) * (Cl : ℝ)) := by ring
      _ = (pk : ℝ) * ((ck : ℝ) * (Wl : ℝ) - 1260 * (Cl : ℝ)) := by rw [h1260]
  have hre2 : (S0_0 : ℝ) * (1 / (k : ℝ)) * (((Wu : ℝ) + (k : ℝ) * (Cu : ℝ)) / (MicroGrid.Mq sh : ℝ)) =
      (pk : ℝ) * ((ck : ℝ) * (Wu : ℝ) + 1260 * 4096 * (Cu : ℝ)) := by
    rw [← mul_div_assoc, mul_div_right_comm, hfact]
    calc (pk : ℝ) * (ck : ℝ) * ((Wu : ℝ) + (k : ℝ) * (Cu : ℝ))
        = (pk : ℝ) * ((ck : ℝ) * (Wu : ℝ) + ((ck : ℝ) * (k : ℝ)) * (Cu : ℝ)) := by ring
      _ = (pk : ℝ) * ((ck : ℝ) * (Wu : ℝ) + 1260 * 4096 * (Cu : ℝ)) := by rw [hck_k]
  rw [hre1, mul_assoc] at h1; rw [hre2, mul_assoc] at h2
  exact ⟨h1, h2⟩


theorem level_L_step_real {pk ck st0 st m0 : ℕ} (hst1 : 1 ≤ st) (hm0 : st - 1 ≤ m0)
    (hpk_st : pk * st = st0) : ∀ k : ℕ, ck * k = 1260 * 4096 →
      ∀ (cnt : ℕ → ℕ) (u : ℕ),
      let a := fun t => cnt (m0 - (st - 1) + t)
      let dC := fun i => ∑ v ∈ range st, a (st * i + v)
      let dW := fun i => ∑ v ∈ range st, (st - 1 - v) * a (st * i + v)
      let P1 := ∑ i ∈ range (u + 1), dC i
      let P2' := ∑ i ∈ range u, ∑ r ∈ range (i + 1), dC r
      let Q1 := ∑ i ∈ range (u + 1), dW i
      let C0 := ∑ i ∈ range (m0 - (st - 1)), cnt i
      let W0 := ∑ i ∈ range (m0 - (st - 1)), i * cnt i
      let C1 := ∑ i ∈ range (m0 + st * u + 1), cnt i
      let W1 := ∑ i ∈ range (m0 + st * u + 1), i * cnt i
      let j0u := pk * (m0 + k) + st0 * u
      (pk : ℝ) * ((ck : ℝ) * (W1 : ℝ) - 1260 * (C1 : ℝ)) =
        (pk : ℝ) * ((ck : ℝ) * (W0 : ℝ) - 1260 * (C0 : ℝ)) +
        (j0u : ℝ) * ((ck : ℝ) * (P1 : ℝ)) -
        (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) -
        (pk : ℝ) * ((1260 * 4097 : ℝ) * (P1 : ℝ) + (ck : ℝ) * (Q1 : ℝ)) := by
  intro k hck cnt u a dC dW P1 P2' Q1 C0 W0 C1 W1 j0u
  have hlen : m0 + st * u + 1 = (m0 - (st - 1)) + st * (u + 1) := by
    have hsu : st * (u + 1) = st * u + st := by ring
    omega
  have hC_nat : C1 = C0 + P1 := by
    dsimp [C1, C0, P1, dC, a]; rw [hlen, Finset.sum_range_add, block_count_id]
  have hW_nat : W1 + st * P2' + Q1 = W0 + (m0 + st * u) * P1 := by
    dsimp only [W1, W0, P1, P2', Q1, dC, dW]; rw [hlen, Finset.sum_range_add]
    have hab := block_abel_id m0 st a u hm0
    dsimp only [a] at hab ⊢
    omega
  have hCR : (C1 : ℝ) = (C0 : ℝ) + (P1 : ℝ) := by exact_mod_cast hC_nat
  have hWR : (W1 : ℝ) + (st : ℝ) * (P2' : ℝ) + (Q1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + (st : ℝ) * (u : ℝ)) * (P1 : ℝ) := by
    exact_mod_cast hW_nat
  have hpsR : (pk : ℝ) * (st : ℝ) = (st0 : ℝ) := by exact_mod_cast hpk_st
  have hckR : (ck : ℝ) * (k : ℝ) = 1260 * 4096 := by exact_mod_cast hck
  have hjR : (j0u : ℝ) = (pk : ℝ) * ((m0 : ℝ) + (k : ℝ)) + (st0 : ℝ) * (u : ℝ) := by
    dsimp [j0u]; push_cast; ring
  rw [hCR, show (W1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + (st : ℝ) * (u : ℝ)) * (P1 : ℝ) - (st : ℝ) * (P2' : ℝ) - (Q1 : ℝ) by linarith only [hWR], hjR]
  have hmul1 : (pk : ℝ) * ((ck : ℝ) * (((m0 : ℝ) + (st : ℝ) * (u : ℝ)) * (P1 : ℝ))) =
      ((pk : ℝ) * (m0 : ℝ) + (st0 : ℝ) * (u : ℝ)) * ((ck : ℝ) * (P1 : ℝ)) := by
    rw [← hpsR]; ring
  have hmul2 : (pk : ℝ) * ((ck : ℝ) * ((st : ℝ) * (P2' : ℝ))) = (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) := by
    rw [← hpsR]; ring
  have hmul3 : (pk : ℝ) * (k : ℝ) * ((ck : ℝ) * (P1 : ℝ)) = (pk : ℝ) * ((1260 * 4096 : ℝ) * (P1 : ℝ)) := by
    have : (k : ℝ) * (ck : ℝ) = 1260 * 4096 := by linarith only [hckR]
    calc (pk : ℝ) * (k : ℝ) * ((ck : ℝ) * (P1 : ℝ)) = (pk : ℝ) * (((k : ℝ) * (ck : ℝ)) * (P1 : ℝ)) := by ring
      _ = (pk : ℝ) * ((1260 * 4096 : ℝ) * (P1 : ℝ)) := by rw [this]
  linarith only [hmul1, hmul2, hmul3]


theorem level_U_step_real {pk ck st0 st m0 : ℕ} (hst1 : 1 ≤ st) (hm0 : st - 1 ≤ m0)
    (hpk_st : pk * st = st0) (cnt : ℕ → ℕ) (u : ℕ) :
    let a := fun t => cnt (m0 - (st - 1) + t)
    let dC := fun i => ∑ v ∈ range st, a (st * i + v)
    let dW := fun i => ∑ v ∈ range st, (st - 1 - v) * a (st * i + v)
    let P1 := ∑ i ∈ range (u + 1), dC i
    let P2' := ∑ i ∈ range u, ∑ r ∈ range (i + 1), dC r
    let Q1 := ∑ i ∈ range (u + 1), dW i
    let C0 := ∑ i ∈ range (m0 - (st - 1)), cnt i
    let W0 := ∑ i ∈ range (m0 - (st - 1)), i * cnt i
    let C1 := ∑ i ∈ range (m0 + st * u + 1), cnt i
    let W1 := ∑ i ∈ range (m0 + st * u + 1), i * cnt i
    let j0u := pk * m0 + st0 * u
    (pk : ℝ) * ((ck : ℝ) * (W1 : ℝ) + (1260 * 4096 : ℝ) * (C1 : ℝ)) =
      (pk : ℝ) * ((ck : ℝ) * (W0 : ℝ) + (1260 * 4096 : ℝ) * (C0 : ℝ)) +
      (j0u : ℝ) * ((ck : ℝ) * (P1 : ℝ)) -
      (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) +
      (pk : ℝ) * (1260 * 4096 : ℝ) * (P1 : ℝ) -
      (pk : ℝ) * (ck : ℝ) * (Q1 : ℝ) := by
  intro a dC dW P1 P2' Q1 C0 W0 C1 W1 j0u
  have hlen : m0 + st * u + 1 = (m0 - (st - 1)) + st * (u + 1) := by
    have hsu : st * (u + 1) = st * u + st := by ring
    omega
  have hC_nat : C1 = C0 + P1 := by
    dsimp [C1, C0, P1, dC, a]; rw [hlen, Finset.sum_range_add, block_count_id]
  have hW_nat : W1 + st * P2' + Q1 = W0 + (m0 + st * u) * P1 := by
    dsimp only [W1, W0, P1, P2', Q1, dC, dW]; rw [hlen, Finset.sum_range_add]
    have hab := block_abel_id m0 st a u hm0
    dsimp only [a] at hab ⊢
    omega
  have hCR : (C1 : ℝ) = (C0 : ℝ) + (P1 : ℝ) := by exact_mod_cast hC_nat
  have hWR : (W1 : ℝ) + (st : ℝ) * (P2' : ℝ) + (Q1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + (st : ℝ) * (u : ℝ)) * (P1 : ℝ) := by
    exact_mod_cast hW_nat
  have hpsR : (pk : ℝ) * (st : ℝ) = (st0 : ℝ) := by exact_mod_cast hpk_st
  have hjR : (j0u : ℝ) = (pk : ℝ) * (m0 : ℝ) + (st0 : ℝ) * (u : ℝ) := by dsimp [j0u]; push_cast; ring
  rw [hCR, show (W1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + (st : ℝ) * (u : ℝ)) * (P1 : ℝ) - (st : ℝ) * (P2' : ℝ) - (Q1 : ℝ) by linarith only [hWR], hjR]
  have hmul1 : (pk : ℝ) * ((ck : ℝ) * (((m0 : ℝ) + (st : ℝ) * (u : ℝ)) * (P1 : ℝ))) =
      ((pk : ℝ) * (m0 : ℝ) + (st0 : ℝ) * (u : ℝ)) * ((ck : ℝ) * (P1 : ℝ)) := by
    rw [← hpsR]; ring
  have hmul2 : (pk : ℝ) * ((ck : ℝ) * ((st : ℝ) * (P2' : ℝ))) = (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) := by
    rw [← hpsR]; ring
  linarith only [hmul1, hmul2]


noncomputable def cntK (sp : ModSpec) (c k i : ℕ) : ℕ :=
  countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) i

noncomputable def gTruncK (sp : ModSpec) (c k i : ℕ) : ℕ :=
  if i ≤ jhiQ (shOf sp k) then cntK sp c k i else 0

noncomputable def baseLoK (sp : ModSpec) (c k ch : ℕ) : ℝ :=
  let sh := shOf sp k
  let st := sp.st0 >>> sh
  let pk : ℝ := ((1 <<< sh : ℕ) : ℝ)
  let ck : ℝ := (((1260 / k) * 4096 : ℕ) : ℝ)
  let cut := jloQ sh - st + 1 - k + st * KW * ch
  let C0 : ℝ := ((∑ i ∈ range cut, gTruncK sp c k i : ℕ) : ℝ)
  let W0 : ℝ := ((∑ i ∈ range cut, i * gTruncK sp c k i : ℕ) : ℝ)
  pk * (ck * W0 - 1260 * C0)


noncomputable def baseHiK (sp : ModSpec) (c k ch : ℕ) : ℝ :=
  let sh := shOf sp k
  let st := sp.st0 >>> sh
  let pk : ℝ := ((1 <<< sh : ℕ) : ℝ)
  let ck : ℝ := (((1260 / k) * 4096 : ℕ) : ℝ)
  let cut := jloQ sh - st + 1 + st * KW * ch
  let C0 : ℝ := ((∑ i ∈ range cut, gTruncK sp c k i : ℕ) : ℝ)
  let W0 : ℝ := ((∑ i ∈ range cut, i * gTruncK sp c k i : ℕ) : ℝ)
  pk * (ck * W0 + (1260 * 4096 : ℝ) * C0)

theorem onesSlice_eq {n : ℕ} (hn : n ≤ KW) :
    (if Nat.beq n KW then onesTab KPOW else onesTab KPOW >>> (128 * (KW - n))) =
      word (2 ^ 128) n (fun _ => 1) := by
  have ho : onesTab KPOW = word (2 ^ 128) KW (fun _ => 1) := onesTab_eq (p := 10) le_rfl
  split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h, ho]
  · rw [ho, word_div_lanes (Nat.sub_le KW n) (fun _ => 1) (fun _ _ => by decide),
        show KW - (KW - n) = n by omega]


theorem grdSlice_eq {n : ℕ} :
    word (2 ^ 128) n (fun _ => 1) <<< 127 = word (2 ^ 128) n (fun _ => 2 ^ 127) := by
  rw [word128_shiftLeft]
  exact word_congr fun _ _ => by decide

theorem sqrtEst_sq_le (x : ℕ) : sqrtEst x * sqrtEst x ≤ x := by
  unfold sqrtEst
  generalize (if Nat.ble ((1 : ℕ) <<< 35) x then 262144 else 131072) = s0
  dsimp only
  split_ifs with h1 h2
  · exact Nat.le_of_ble_eq_true h1
  · exact Nat.le_of_ble_eq_true h2
  · simp

theorem sqrtEst_lt_2_20 {x : ℕ} (hx : x < 2 ^ 40) : sqrtEst x < 2 ^ 20 := by
  by_contra! hge
  have h1 : 2 ^ 40 ≤ sqrtEst x * sqrtEst x := by
    calc 2 ^ 40 = 2 ^ 20 * 2 ^ 20 := by decide
      _ ≤ sqrtEst x * sqrtEst x := Nat.mul_le_mul hge hge
  have h2 := sqrtEst_sq_le x
  omega


theorem checkOneSeg_sound {sp : ModSpec} (hsv : SpecValid sp) {c step0 n j0 scLP scLN scHP scHN : ℕ}
    (hn0 : 0 < n) (hnK : n ≤ KW) {cur : LongEntry}
    {fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN : ℕ → ℕ}
    (hX40 : ∀ u < n, fX u < 2 ^ 40 ∧ fXp u < 2 ^ 40 ∧ fXn u < 2 ^ 40)
    (hX_id : ∀ u < n, fX u = MicroGrid.node0 (j0 + step0 * u))
    (hchain : ∀ u, u + 1 < n → fXp (u + 1) = fX u)
    (hmono : ∀ u < n, fXp u ≤ fX u ∧ 7000000000 ≤ fX u ∧ fX u ≤ XMAX)
    (hj15 : ∀ u < n, j0 + step0 * u ≤ 15000000) (hjlo : jlo0Const ≤ j0)
    (hlong : ∀ u < n, LongEntryValid sp c (fX u / (BCUT + 1)) cur)
    (hshort : ∀ u < n, ShortAt0 sp c (j0 + step0 * u)
      (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN)
    (hrun : checkOneSeg sp step0 n j0 (fXp 0)
      (word (2 ^ 128) n fX)
      (word (2 ^ 128) n (fun u => (512 * (j0 + step0 * u) + 255 - LDEN) * fX u))
      (word (2 ^ 128) n (fun u => ((S0Lo sp * fXn u) <<< 28) + ((scLN + (j0 + step0 * u) * fAlN u + fBlN u) <<< 28)))
      (word (2 ^ 128) n (fun u => (scLP + (j0 + step0 * u) * fAlP u + fBlP u) <<< 28))
      (word (2 ^ 128) n (fun u => (scHP + (j0 + step0 * u) * fAhP u + fBhP u) <<< 28))
      (word (2 ^ 128) n (fun u => (((S0_0 / sp.phi) * fXp u) <<< 28) + ((scHN + (j0 + step0 * u) * fAhN u + fBhN u) <<< 28)))
      cur = true) :
    ∀ u < n,
      (fXn u : ℝ) / (sp.phi : ℝ) - 4 * √(fX u : ℝ) ≤ psiMod (fX u) sp.q (elemIdx sp c) ∧
      psiMod (fX u) sp.q (elemIdx sp c) ≤ (fXp u : ℝ) / (sp.phi : ℝ) + 4 * √(fXp u : ℝ) := by
  unfold checkOneSeg at hrun
  dsimp only at hrun
  obtain ⟨hgd, hchk⟩ := ite_true_false_eq hrun
  simp only [Bool.and_eq_true, Nat.one_shiftLeft] at hgd
  simp only [Bool.and_eq_true] at hchk
  have herr_lt : epHi sp * (2 * cur.nD * (512 * (j0 + (n - 1) * step0) + 257) - cur.sLogLo) < 2 ^ 100 :=
    Nat.le_of_ble_eq_true hgd.1.1.1
  have haLo_lt : cur.aLo < 2 ^ 45 := Nat.le_of_ble_eq_true hgd.1.1.2
  have hbPL_lt : cur.bPosLo < 2 ^ 115 := Nat.le_of_ble_eq_true hgd.1.2
  have hbNL_lt : cur.bNegLo < 2 ^ 115 := Nat.le_of_ble_eq_true hgd.2
  have hx0 : word (2 ^ 128) n fX &&& (rad128 - 1) = fX 0 := by
    have := laneW_eq (n := n) (fun u hu => (hX40 u hu).1.trans (by decide)) hn0
    simpa [laneW] using this
  rw [hx0, onesSlice_eq hnK, grdSlice_eq] at hchk
  have hmul_o : ∀ k : ℕ, word (2 ^ 128) n (fun _ => 1) * k = word (2 ^ 128) n (fun _ => k) := fun k => by
    rw [word_scale]; exact word_congr fun _ _ => one_mul _
  simp only [hmul_o, word_mul_left, word_add, word128_shiftLeft] at hchk
  have hlo_eq := Nat.eq_of_beq_eq_true hchk.1
  have hhi_eq := Nat.eq_of_beq_eq_true hchk.2
  rw [← word_add (f := fun _ => (2 : ℕ) ^ 127)] at hlo_eq hhi_eq
  have hs0_lt : S0_0 < 2 ^ 42 := by decide
  have hs0l_lt : S0Lo sp < 2 ^ 42 := S0Lo_lt sp
  have hs0p_lt : S0_0 / sp.phi < 2 ^ 42 := (Nat.div_le_self _ _).trans_lt hs0_lt
  have hlong0 := hlong 0 hn0
  have hsqC20 : sqrtEst (fX 0) < 2 ^ 20 := sqrtEst_lt_2_20 (hX40 0 hn0).1
  have hsqP20 : sqrtEst (fXp 0) < 2 ^ 20 := sqrtEst_lt_2_20 (hX40 0 hn0).2.1
  have hxlH_eq : ∀ u, (512 * (j0 + step0 * u) + 255 - LDEN) * fX u + (fX u <<< 1) =
      (512 * (j0 + step0 * u) + 257 - LDEN) * fX u := fun u => by
    have hld : LDEN ≤ 512 * (j0 + step0 * u) + 255 := by unfold LDEN jlo0Const at *; omega
    rw [Nat.shiftLeft_eq, pow_one, show 512 * (j0 + step0 * u) + 257 - LDEN =
      (512 * (j0 + step0 * u) + 255 - LDEN) + 2 by omega]; ring
  have hlo_all := all_le 127 n _ _
    (fun u hu => by
      have hsu := hshort u hu; have hju : j0 + step0 * u < 2 ^ 24 := by have := hj15 u hu; omega
      have h1 : (S0Lo sp * fXn u) <<< 28 < 2 ^ 110 := by
        rw [Nat.shiftLeft_eq]
        exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hs0l_lt (hX40 u hu).2.2) (Nat.two_pow_pos 28)).trans_le (by decide)
      have h2 : (scLN + (j0 + step0 * u) * fAlN u + fBlN u) <<< 28 < 2 ^ 124 := by
        rw [Nat.shiftLeft_eq]
        have hja : (j0 + step0 * u) * fAlN u < 2 ^ 24 * 2 ^ 66 := Nat.mul_lt_mul'' hju hsu.2.1
        have hsum : scLN + (j0 + step0 * u) * fAlN u + fBlN u < 2 ^ 96 := by
          have := hsu.2.2.2.2.2.2.2.2.2.1; have := hsu.2.2.2.1; omega
        exact (Nat.mul_lt_mul_of_pos_right hsum (Nat.two_pow_pos 28)).trans_le (by decide)
      have h3 := hlong0.2.2.1; omega)
    (fun u hu => by
      have hsu := hshort u hu; have hju : j0 + step0 * u < 2 ^ 24 := by have := hj15 u hu; omega
      have h1 : (scLP + (j0 + step0 * u) * fAlP u + fBlP u) <<< 28 < 2 ^ 124 := by
        rw [Nat.shiftLeft_eq]
        have hja : (j0 + step0 * u) * fAlP u < 2 ^ 24 * 2 ^ 66 := Nat.mul_lt_mul'' hju hsu.1
        have hsum : scLP + (j0 + step0 * u) * fAlP u + fBlP u < 2 ^ 96 := by
          have := hsu.2.2.2.2.2.2.2.2.1; have := hsu.2.2.1; omega
        exact (Nat.mul_lt_mul_of_pos_right hsum (Nat.two_pow_pos 28)).trans_le (by decide)
      have h2 : cur.aLo * ((512 * (j0 + step0 * u) + 255 - LDEN) * fX u) < 2 ^ 119 := by
        have hsub : 512 * (j0 + step0 * u) + 255 - LDEN < 2 ^ 34 := by have := hj15 u hu; omega
        exact (Nat.mul_lt_mul'' haLo_lt (Nat.mul_lt_mul'' hsub (hX40 u hu).1)).trans_le (by decide)
      have h3 : (4 * S0_0 * sqrtEst (fX 0)) <<< 28 < 2 ^ 92 := by
        rw [Nat.shiftLeft_eq]
        exact (Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hs0_lt (by decide)) hsqC20) (Nat.two_pow_pos 28)).trans_le (by decide)
      omega) hlo_eq
  have hhi_all := all_le 127 n _ _
    (fun u hu => by
      have hsu := hshort u hu; have hju : j0 + step0 * u < 2 ^ 24 := by have := hj15 u hu; omega
      have h1 : (scHP + (j0 + step0 * u) * fAhP u + fBhP u) <<< 28 < 2 ^ 124 := by
        rw [Nat.shiftLeft_eq]
        have hja : (j0 + step0 * u) * fAhP u < 2 ^ 24 * 2 ^ 66 := Nat.mul_lt_mul'' hju hsu.2.2.2.2.1
        have hsum : scHP + (j0 + step0 * u) * fAhP u + fBhP u < 2 ^ 96 := by
          have := hsu.2.2.2.2.2.2.2.2.2.2.1; have := hsu.2.2.2.2.2.2.1; omega
        exact (Nat.mul_lt_mul_of_pos_right hsum (Nat.two_pow_pos 28)).trans_le (by decide)
      have h2 : cur.aHi * ((512 * (j0 + step0 * u) + 255 - LDEN) * fX u + (fX u <<< 1)) < 2 ^ 119 := by
        rw [hxlH_eq u]
        have hsub : 512 * (j0 + step0 * u) + 257 - LDEN < 2 ^ 34 := by have := hj15 u hu; omega
        exact (Nat.mul_lt_mul'' hlong0.1 (Nat.mul_lt_mul'' hsub (hX40 u hu).1)).trans_le (by decide)
      have h3 : (250 * S0_0) <<< 28 < 2 ^ 80 := by decide
      have h4 := hlong0.2.1; omega)
    (fun u hu => by
      have hsu := hshort u hu; have hju : j0 + step0 * u < 2 ^ 24 := by have := hj15 u hu; omega
      have h1 : (S0_0 / sp.phi * fXp u) <<< 28 < 2 ^ 110 := by
        rw [Nat.shiftLeft_eq]
        exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hs0p_lt (hX40 u hu).2.1) (Nat.two_pow_pos 28)).trans_le (by decide)
      have h2 : (scHN + (j0 + step0 * u) * fAhN u + fBhN u) <<< 28 < 2 ^ 124 := by
        rw [Nat.shiftLeft_eq]
        have hja : (j0 + step0 * u) * fAhN u < 2 ^ 24 * 2 ^ 66 := Nat.mul_lt_mul'' hju hsu.2.2.2.2.2.1
        have hsum : scHN + (j0 + step0 * u) * fAhN u + fBhN u < 2 ^ 96 := by
          have := hsu.2.2.2.2.2.2.2.2.2.2.2.1; have := hsu.2.2.2.2.2.2.2.1; omega
        exact (Nat.mul_lt_mul_of_pos_right hsum (Nat.two_pow_pos 28)).trans_le (by decide)
      have h3 : (4 * S0_0 * sqrtEst (fXp 0)) <<< 28 < 2 ^ 92 := by
        rw [Nat.shiftLeft_eq]
        exact (Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hs0_lt (by decide)) hsqP20) (Nat.two_pow_pos 28)).trans_le (by decide)
      omega) hhi_eq
  have hX_mono : ∀ a b, a ≤ b → b < n → fX a ≤ fX b := fun a b hab hb => by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ihm => exact (ihm (by omega)).trans (by rw [← hchain m hb]; exact (hmono (m + 1) hb).1)
  have hXp_ge : ∀ u < n, fXp 0 ≤ fXp u := fun u hu => by
    cases u with
    | zero => exact le_rfl
    | succ u' => rw [hchain u' hu]; exact (hmono 0 hn0).1.trans (hX_mono 0 u' (Nat.zero_le _) (by omega))
  intro u hu
  have hlo_u := hlo_all u hu
  have hhi_u := hhi_all u hu
  rw [hxlH_eq u] at hhi_u
  have hpt := knotOk0_sound hsv (xNext := fXn u)
    (errVal := epHi sp * (2 * cur.nD * (512 * (j0 + (n - 1) * step0) + 257) - cur.sLogLo))
    (hj15 u hu) (by omega)
    (hX_id u hu ▸ (hmono u hu).2.1) (hX_id u hu ▸ (hmono u hu).2.2)
    (hX_id u hu ▸ (sqrtEst_sq_le (fX 0)).trans (hX_mono 0 u (Nat.zero_le _) hu))
    ((sqrtEst_sq_le (fXp 0)).trans (hXp_ge u hu))
    (hX_id u hu ▸ hlong u hu) (hshort u hu)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (by
        have hsu : step0 * u ≤ (n - 1) * step0 := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        omega)) _))
    (by
      rw [← hX_id u hu]; unfold knotOk0; dsimp only at hlo_u hhi_u ⊢
      exact ⟨by omega, by omega⟩)
  rwa [← hX_id u hu] at hpt


theorem seg_words_lt {sp : ModSpec} {c step0 n j0 scLP scLN scHP scHN : ℕ}
    {fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN : ℕ → ℕ}
    (hX40 : ∀ u < n, fX u < 2 ^ 40 ∧ fXp u < 2 ^ 40 ∧ fXn u < 2 ^ 40)
    (hj15 : ∀ u < n, j0 + step0 * u ≤ 15000000)
    (hshort : ∀ u < n, ShortAt0 sp c (j0 + step0 * u)
      (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN) :
    ∀ u < n,
      fX u < 2 ^ 128 ∧
      (512 * (j0 + step0 * u) + 255 - LDEN) * fX u < 2 ^ 128 ∧
      ((S0Lo sp * fXn u) <<< 28) + ((scLN + (j0 + step0 * u) * fAlN u + fBlN u) <<< 28) < 2 ^ 128 ∧
      (scLP + (j0 + step0 * u) * fAlP u + fBlP u) <<< 28 < 2 ^ 128 ∧
      (scHP + (j0 + step0 * u) * fAhP u + fBhP u) <<< 28 < 2 ^ 128 ∧
      (((S0_0 / sp.phi) * fXp u) <<< 28) + ((scHN + (j0 + step0 * u) * fAhN u + fBhN u) <<< 28) < 2 ^ 128 := by
  have hs0l_lt : S0Lo sp < 2 ^ 42 := S0Lo_lt sp
  have hs0p_lt : S0_0 / sp.phi < 2 ^ 42 := (Nat.div_le_self _ _).trans_lt (by decide : S0_0 < 2 ^ 42)
  intro u hu
  have hsu := hshort u hu; have hju : j0 + step0 * u < 2 ^ 24 := by have := hj15 u hu; omega
  have hshB : ∀ a b sc, a < 2 ^ 66 → b < 2 ^ 88 → sc < 2 ^ 94 →
      (sc + (j0 + step0 * u) * a + b) <<< 28 < 2 ^ 124 := fun a b sc ha hb hsc => by
    rw [Nat.shiftLeft_eq]
    have hja : (j0 + step0 * u) * a < 2 ^ 24 * 2 ^ 66 := Nat.mul_lt_mul'' hju ha
    exact (Nat.mul_lt_mul_of_pos_right (by omega : sc + (j0 + step0 * u) * a + b < 2 ^ 96) (Nat.two_pow_pos 28)).trans_le (by decide)
  have h1 := (hX40 u hu).1.trans (by decide : 2 ^ 40 < 2 ^ 128)
  have h2 : (512 * (j0 + step0 * u) + 255 - LDEN) * fX u < 2 ^ 128 :=
    (Nat.mul_lt_mul'' (by have := hj15 u hu; omega : _ < 2 ^ 34) (hX40 u hu).1).trans (by decide)
  have h3a : (S0Lo sp * fXn u) <<< 28 < 2 ^ 110 := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hs0l_lt (hX40 u hu).2.2) (Nat.two_pow_pos 28)).trans_le (by decide)
  have h6a : ((S0_0 / sp.phi) * fXp u) <<< 28 < 2 ^ 110 := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hs0p_lt (hX40 u hu).2.1) (Nat.two_pow_pos 28)).trans_le (by decide)
  have hbLP := hshB _ _ _ hsu.1 hsu.2.2.1 hsu.2.2.2.2.2.2.2.2.1
  have hbLN := hshB _ _ _ hsu.2.1 hsu.2.2.2.1 hsu.2.2.2.2.2.2.2.2.2.1
  have hbHP := hshB _ _ _ hsu.2.2.2.2.1 hsu.2.2.2.2.2.2.1 hsu.2.2.2.2.2.2.2.2.2.2.1
  have hbHN := hshB _ _ _ hsu.2.2.2.2.2.1 hsu.2.2.2.2.2.2.2.1 hsu.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨h1, h2, by omega, by omega, by omega, by omega⟩


theorem checkConstSeg_sound {sp : ModSpec} (hsv : SpecValid sp) {c step0 scLP scLN scHP scHN : ℕ} {cur : LongEntry} :
    ∀ (fuel n j0 : ℕ)
      (fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN : ℕ → ℕ),
      0 < n → n ≤ KW →
      (∀ u < n, fX u < 2 ^ 40 ∧ fXp u < 2 ^ 40 ∧ fXn u < 2 ^ 40) →
      (∀ u < n, fX u = MicroGrid.node0 (j0 + step0 * u)) →
      (∀ u, u + 1 < n → fXp (u + 1) = fX u) →
      (∀ u < n, fXp u ≤ fX u ∧ 7000000000 ≤ fX u ∧ fX u ≤ XMAX) →
      (∀ u < n, j0 + step0 * u ≤ 15000000) → jlo0Const ≤ j0 →
      (∀ u < n, LongEntryValid sp c (fX u / (BCUT + 1)) cur) →
      (∀ u < n, ShortAt0 sp c (j0 + step0 * u)
        (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN) →
      checkConstSeg sp step0 cur fuel n j0 (fXp 0)
        (word (2 ^ 128) n fX)
        (word (2 ^ 128) n (fun u => (512 * (j0 + step0 * u) + 255 - LDEN) * fX u))
        (word (2 ^ 128) n (fun u => ((S0Lo sp * fXn u) <<< 28) + ((scLN + (j0 + step0 * u) * fAlN u + fBlN u) <<< 28)))
        (word (2 ^ 128) n (fun u => (scLP + (j0 + step0 * u) * fAlP u + fBlP u) <<< 28))
        (word (2 ^ 128) n (fun u => (scHP + (j0 + step0 * u) * fAhP u + fBhP u) <<< 28))
        (word (2 ^ 128) n (fun u => (((S0_0 / sp.phi) * fXp u) <<< 28) + ((scHN + (j0 + step0 * u) * fAhN u + fBhN u) <<< 28))) = true →
      ∀ u < n,
        (fXn u : ℝ) / (sp.phi : ℝ) - 4 * √(fX u : ℝ) ≤ psiMod (fX u) sp.q (elemIdx sp c) ∧
        psiMod (fX u) sp.q (elemIdx sp c) ≤ (fXp u : ℝ) / (sp.phi : ℝ) + 4 * √(fXp u : ℝ) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [checkConstSeg] at h
  | succ fuel ih =>
    intro n j0 fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN
      hn0 hnK hX40 hX_id hchain hmono hj15 hjlo hlong hshort hrun
    unfold checkConstSeg at hrun
    rcases ite_branch_true hrun with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact checkOneSeg_sound hsv hn0 hnK hX40 hX_id hchain hmono hj15 hjlo hlong hshort h1
    · rcases ite_branch_true h2 with ⟨_, hf⟩ | ⟨hgt, hsp⟩
      · simp at hf
      · have hn2 : 2 ≤ n := by
          by_contra hc; have : Nat.ble n 1 = true := Nat.ble_eq.mpr (by omega); simp [this] at hgt
        set h := n >>> 1
        have hh_pos : 0 < h ∧ h < n := by
          dsimp [h]; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
        obtain ⟨hl_run, hr_run⟩ := ite_true_false_eq hsp
        have hlt := seg_words_lt hX40 hj15 hshort
        rw [word_mod_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).1),
            word_mod_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.1),
            word_mod_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.1),
            word_mod_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.2.1),
            word_mod_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.2.2.1),
            word_mod_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.2.2.2)] at hl_run
        have hl := ih h j0 fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN
          hh_pos.1 (by omega)
          (fun u hu => hX40 u (by omega)) (fun u hu => hX_id u (by omega))
          (fun u hu => hchain u (by omega)) (fun u hu => hmono u (by omega))
          (fun u hu => hj15 u (by omega)) hjlo (fun u hu => hlong u (by omega))
          (fun u hu => hshort u (by omega)) hl_run
        have hjr : ∀ u, j0 + step0 * h + step0 * u = j0 + step0 * (h + u) := fun u => by ring
        have hxp1 : laneW (word (2 ^ 128) n fX) (h - 1) = fXp (h + 0) := by
          rw [laneW_eq (fun u hu => (hlt u hu).1) (by omega), add_zero]
          have := hchain (h - 1) (by omega); rw [show h - 1 + 1 = h by omega] at this; exact this.symm
        rw [hxp1,
            word_div_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).1),
            word_div_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.1),
            word_div_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.1),
            word_div_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.2.1),
            word_div_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.2.2.1),
            word_div_lanes hh_pos.2.le _ (fun u hu => (hlt u hu).2.2.2.2.2)] at hr_run
        simp only [← hjr] at hr_run
        have hr := ih (n - h) (j0 + step0 * h)
          (fun u => fX (h + u)) (fun u => fXp (h + u)) (fun u => fXn (h + u))
          (fun u => fAlP (h + u)) (fun u => fAlN (h + u)) (fun u => fBlP (h + u)) (fun u => fBlN (h + u))
          (fun u => fAhP (h + u)) (fun u => fAhN (h + u)) (fun u => fBhP (h + u)) (fun u => fBhN (h + u))
          (by omega) (by omega)
          (fun u hu => hX40 _ (by omega)) (fun u hu => by rw [hjr]; exact hX_id _ (by omega))
          (fun u hu => by rw [show h + (u + 1) = (h + u) + 1 by omega]; exact hchain _ (by omega))
          (fun u hu => hmono _ (by omega)) (fun u hu => by rw [hjr]; exact hj15 _ (by omega))
          (by omega) (fun u hu => hlong _ (by omega))
          (fun u hu => by rw [hjr]; exact hshort _ (by omega)) hr_run
        intro u hu
        by_cases hul : u < h
        · exact hl u hul
        · simpa only [show h + (u - h) = u by omega] using hr (u - h) (by omega)


theorem checkJumpLoop_succ (sp : ModSpec) (step0 : ℕ) (segs : List (ℕ × ℕ))
    (fuel n' off j0 xp0 X xlLo lLoB shLoP shHiP rHiB : ℕ)
    (cur : LongEntry) (rem : List (ℕ × LongEntry)) :
    checkJumpLoop sp step0 segs (fuel + 1) (n' + 1) off j0 xp0 X xlLo lLoB shLoP shHiP rHiB cur rem =
      let d0 := (X &&& (rad128 - 1)) / (BCUT + 1)
      let (cur1, rem1) := advanceLong d0 cur rem
      match rem1 with
      | [] =>
        if checkConstSeg sp step0 cur1 11 (n' + 1) j0 xp0 X xlLo lLoB shLoP shHiP rHiB then
          some (cur1, [])
        else none
      | (dNext, _) :: _ =>
        let dHi := (X >>> (128 * (n' + 1 - 1))) / (BCUT + 1)
        if Nat.ble (dHi + 1) dNext then
          if checkConstSeg sp step0 cur1 11 (n' + 1) j0 xp0 X xlLo lLoB shLoP shHiP rHiB then
            some (cur1, rem1)
          else none
        else
          let seg := pickSeg X segs dNext off (n' + 1)
          if Nat.ble 1 seg && Nat.ble (seg + 1) (n' + 1) &&
             Nat.ble (laneW X (seg - 1) / (BCUT + 1) + 1) dNext then
            let sh := 128 * seg
            let m := ((1 : ℕ) <<< sh) - 1
            if checkConstSeg sp step0 cur1 11 seg j0 xp0
                (X &&& m) (xlLo &&& m) (lLoB &&& m) (shLoP &&& m) (shHiP &&& m) (rHiB &&& m) then
              checkJumpLoop sp step0 segs fuel (n' + 1 - seg) (off + seg) (j0 + step0 * seg) (laneW X (seg - 1))
                (X >>> sh) (xlLo >>> sh) (lLoB >>> sh) (shLoP >>> sh) (shHiP >>> sh) (rHiB >>> sh)
                cur1 rem1
            else none
          else none := by rw [checkJumpLoop.eq_def]; rfl


end
end Stream
end F260
