import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic

/-!
Step 4.2 Parameterized BMOR core for 68 <= q <= 105 (direct resolution s = 1).
Supports both Case A (W = wheel, wd = wheel * phi q) and Case B (W = wheel * q, wd = wheel * q).
-/

section
namespace Bmor10797aCore

theorem nat_land_eq_and (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nat_lor_eq_or (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem nat_xor_eq_xor (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem word_testBit (w N : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ w) (t : ℕ) :
    (Bmor10797aConv.word (2 ^ w) N f).testBit t =
      if t < w * N then (f (t / w)).testBit (t % w) else false := by
  by_cases hw0 : w = 0
  · subst hw0
    have hf0 : ∀ i < N, f i = 0 := fun i hi => by have := hf i hi; omega
    simp only [Bmor10797aConv.word, pow_zero, one_pow, mul_one]
    rw [Finset.sum_eq_zero fun i hi => hf0 i (Finset.mem_range.mp hi), Nat.zero_testBit]; simp
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
    by_cases ht : t < w * N
    · rw [ite_eq_left ht]
      have hq : t / w < N := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by rw [mul_comm]; exact ht)
      have hr : t % w < w := Nat.mod_lt t hw_pos
      have lw := congrArg (fun z : ℕ => z.testBit (t % w))
        (Bmor10797aConv.lane_word w N f hf hq)
      simpa [Bmor10797aConv.lane, Nat.testBit_mod_two_pow, hr, Nat.testBit_shiftRight,
        Nat.div_add_mod t w] using lw
    · rw [ite_eq_right ht]
      have hb : Bmor10797aConv.word (2 ^ w) N f < 2 ^ t :=
        (Bmor10797aConv.word_bound _ _ _ (Nat.two_pow_pos w) hf).trans_le
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt ht))
      exact Nat.testBit_lt_two_pow hb

theorem finiteFixedNonunitMangoldt :
    ∀ q n : ℕ, 1 ≤ q → 1 ≤ n →
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k) ≤ (q.primeFactors.card : ℝ) * Real.log n := by
  intro q n hq hn
  let K := (Finset.range (n + 1)).filter (fun k => ¬ k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := Finset.Icc 1 (Nat.log p n)
  have repr {k : ℕ} (hk : k ∈ T) :
      k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac ^ a = k := by
    obtain ⟨hkK, hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN, hbad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    rw [Nat.pow_minFac ha.ne', hp.minFac_eq]
    have hd : p ∣ q := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.2 h).pow_left a)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, a, Finset.mem_Icc.mpr ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by have := Finset.mem_range.mp hkN; omega)
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac = p) ⊆ (E p).image (fun a => p ^ a) := by
      intro k hk
      obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac = p)).card ≤ Nat.log p n := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E, Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    calc
      _ = ∑ _k ∈ T.filter (fun k => k.minFac = p), Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (Finset.mem_filter.mp hkT).2, hbase]
      _ ≤ (Nat.log p n : ℝ) * Real.log p := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p : ℝ) ^ (Nat.log p n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hpprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (fun h => hout (Finset.mem_filter.mpr ⟨hk, h⟩)))
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := Finset.sum_le_sum fiber
    _ = _ := by simp

end Bmor10797aCore
end
noncomputable section
namespace Bmor10797aCore.Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
def one : ℕ × ℕ := (scale, scale)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * r.1 / scale, (p.2 * r.2 + scale - 1) / scale)

def Covers (M j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 : ℝ) ≤ scale * Real.exp ((j : ℝ) / (M : ℝ)) ∧
  scale * Real.exp ((j : ℝ) / (M : ℝ)) ≤ p.2

theorem one_covers (M : ℕ) : Covers M 0 one := by
  norm_num [Covers, one]

theorem mul_covers {M a b : ℕ} {p r : ℕ × ℕ} (hp : Covers M a p) (hr : Covers M b r) :
    Covers M (a + b) (mul p r) := by
  have hs : (0 : ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1 : ℝ) * scale ≤ (p.1 : ℝ) * r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1 * r.1) scale
  have u : (p.2 : ℝ) * r.2 ≤ ((mul p r).2 : ℝ) * scale := by
    have h : p.2 * r.2 ≤ ((p.2 * r.2 + scale - 1) / scale) * scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add, add_div, Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def unit8192 : ℕ × ℕ := (5192930722522142141099903681374578, 5192930722522142141099903681374579)

theorem unit8192_covers : Covers 8192 1 unit8192 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 8192 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 8192 by norm_num)
    (show (1 : ℝ) / 8192 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit8192, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def unit10240 : ℕ × ℕ := (5192803943534525676222021586648012, 5192803943534525676222021586648013)

theorem unit10240_covers : Covers 10240 1 unit10240 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 10240 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 10240 by norm_num)
    (show (1 : ℝ) / 10240 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit10240, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def unit6656 : ℕ × ℕ := (5193077009815537914548506026991962, 5193077009815537914548506026991963)

theorem unit6656_covers : Covers 6656 1 unit6656 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 6656 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 6656 by norm_num)
    (show (1 : ℝ) / 6656 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit6656, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def unit24576 : ℕ × ℕ := (5192508137933326882363274902297492, 5192508137933326882363274902297493)

theorem unit24576_covers : Covers 24576 1 unit24576 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 24576 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 24576 by norm_num)
    (show (1 : ℝ) / 24576 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit24576, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def unit13312 : ℕ × ℕ := (5192686919523904219417035284278412, 5192686919523904219417035284278413)

theorem unit13312_covers : Covers 13312 1 unit13312 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 13312 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 13312 by norm_num)
    (show (1 : ℝ) / 13312 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit13312, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def unit14336 : ℕ × ℕ := (5192659057052942058720980692935381, 5192659057052942058720980692935382)

theorem unit14336_covers : Covers 14336 1 unit14336 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 14336 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 14336 by norm_num)
    (show (1 : ℝ) / 14336 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit14336, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def unit19456 : ℕ × ℕ := (5192563739203913066204033979601783, 5192563739203913066204033979601784)

theorem unit19456_covers : Covers 19456 1 unit19456 := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 19456 by norm_num) 8
  have hi := Real.exp_bound' (n := 8) (show (0 : ℝ) ≤ 1 / 19456 by norm_num)
    (show (1 : ℝ) / 19456 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  norm_num only [Covers, unit19456, Nat.cast_one, Nat.cast_ofNat, Prod.fst, Prod.snd]
  constructor <;> linarith only [lo, hi]

def atIndex (unit : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex unit (j / 2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit) (j : ℕ) :
    Covers M j (atIndex unit j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers M
    · have h := prev (j / 2) (by omega)
      have h2 := mul_covers h h
      rwa [show j / 2 + j / 2 = j by omega] at h2
    · have h := prev (j / 2) (by omega)
      have h2 := mul_covers (mul_covers h h) hu
      rwa [show j / 2 + j / 2 + 1 = j by omega] at h2

def up (v : ℕ) := (v + scale - 1) / scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n * scale := by
  dsimp only [up, scale]
  omega

theorem boundary {M j : ℕ} (hM : 0 < M) {p : ℕ × ℕ} (h : Covers M j p)
    (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j : ℝ) / (M : ℝ)) ≤ n := by
  have _ := hM
  have hs : (0 : ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n * scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2 : ℝ) ≤ (n : ℝ) * scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale : ℝ) (n : ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale : ℝ) (n : ℝ)] using hl : (p.1 : ℝ) ≤ (n : ℝ) * scale)

noncomputable def logBin (M n : ℕ) : ℕ := ⌊(M : ℝ) * Real.log (n : ℝ)⌋₊

theorem bin_le_log (M : ℕ) (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    (logBin M n : ℝ) / (M : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) < ((logBin M n : ℝ) + 1) / (M : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have nonneg : 0 ≤ (M : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg hMr.le (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one ((M : ℝ) * Real.log (n : ℝ))
  unfold logBin
  constructor
  · exact (div_le_iff₀ hMr).mpr (by linarith only [h])
  · exact (lt_div_iff₀ hMr).mpr (by linarith only [hi])

theorem logBin_mono (M : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : logBin M a ≤ logBin M b := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr ha) (by exact_mod_cast hab))
    (Nat.cast_nonneg M)

theorem index_le (M : ℕ) (hM : 0 < M) {j n : ℕ} {p : ℕ × ℕ} (hp : Covers M j p)
    (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin M n ↔ up p.1 ≤ n := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ (M : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg hMr.le (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hM hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ hMr, mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

abbrev tileSize : ℕ := 256
def rep : ℕ := (2 ^ (288 * tileSize) - 1) / (2 ^ 288 - 1)
def roundInput : ℕ := (2 ^ 224 - 1) * rep
def outputMask : ℕ := (2 ^ 48 - 1) * rep
def packedTile (w x : ℕ) : ℕ := (((w * x + roundInput) >>> 224) &&& outputMask)
def ceilProd (x y : ℕ) : ℕ := (x * y + (2 ^ 224 - 1)) / 2 ^ 224

private theorem rounded_tile_digit {x i : ℕ} (f : ℕ → ℕ) (hi : i < tileSize)
    (cap : ∀ r < tileSize, x * f r + (2 ^ 224 - 1) < 2 ^ 288)
    (small : (x * f i + (2 ^ 224 - 1)) / 2 ^ 224 < 2 ^ 48) :
    Bmor10797aConv.lane 288 i
      (((Bmor10797aConv.word (2 ^ 288) tileSize f * x +
          Bmor10797aConv.word (2 ^ 288) tileSize (fun _ => 2 ^ 224 - 1)) >>> 224) &&&
        Bmor10797aConv.word (2 ^ 288) tileSize (fun _ => 2 ^ 48 - 1)) =
      (x * f i + (2 ^ 224 - 1)) / 2 ^ 224 := by
  have _ := small
  have h1 : Bmor10797aConv.word (2 ^ 288) tileSize f * x +
      Bmor10797aConv.word (2 ^ 288) tileSize (fun _ => 2 ^ 224 - 1) =
      Bmor10797aConv.word (2 ^ 288) tileSize (fun r => x * f r + (2 ^ 224 - 1)) := by
    simp only [Bmor10797aConv.word, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [mul_assoc, mul_comm ((2 ^ 288) ^ r) x, ← mul_assoc, mul_comm (f r) x, ← Nat.add_mul]
  rw [h1]
  have hf : ∀ r < tileSize, x * f r + (2 ^ 224 - 1) < 2 ^ 288 := cap
  have hm : ∀ r < tileSize, 2 ^ 48 - 1 < 2 ^ 288 := fun _ _ =>
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288))
  have hband : (Bmor10797aConv.word (2 ^ 288) tileSize (fun r => x * f r + (2 ^ 224 - 1)) >>> 224) &&&
      Bmor10797aConv.word (2 ^ 288) tileSize (fun _ => 2 ^ 48 - 1) =
      Bmor10797aConv.word (2 ^ 288) tileSize (fun r => ((x * f r + (2 ^ 224 - 1)) >>> 224) &&& (2 ^ 48 - 1)) := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt_lane : ∀ r < tileSize, (((x * f r + (2 ^ 224 - 1)) >>> 224) &&& (2 ^ 48 - 1)) < 2 ^ 288 := fun r _ =>
      Nat.and_le_right.trans_lt ((Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288)))
    by_cases ht : t < 288 * tileSize
    · rw [Bmor10797aCore.word_testBit 288 tileSize (fun _ => 2 ^ 48 - 1) hm t, ite_eq_left ht,
        Bmor10797aCore.word_testBit 288 tileSize _ hlt_lane t, ite_eq_left ht]
      by_cases h48 : t % 288 < 48
      · have h224 : 224 + t % 288 < 288 := by omega
        have hlt2 : 224 + t < 288 * tileSize := by
          have hdm := Nat.div_add_mod t 288
          omega
        rw [Bmor10797aCore.word_testBit 288 tileSize _ hf (224 + t), ite_eq_left hlt2]
        have hq2 : (224 + t) / 288 = t / 288 := by
          have := Nat.div_add_mod t 288
          rw [show 224 + t = (224 + t % 288) + 288 * (t / 288) by omega,
            Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h224, zero_add]
        have hr2 : (224 + t) % 288 = 224 + t % 288 := by
          have := Nat.div_add_mod t 288
          rw [show 224 + t = 288 * (t / 288) + (224 + t % 288) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt h224]
        rw [hq2, hr2, Nat.testBit_and, Nat.testBit_shiftRight]
      · have hm_f : (2 ^ 48 - 1 : ℕ).testBit (t % 288) = false := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false h48
        rw [hm_f, Bool.and_false, Nat.testBit_and, hm_f, Bool.and_false]
    · have hb1 : Bmor10797aConv.word (2 ^ 288) tileSize (fun _ => 2 ^ 48 - 1) < 2 ^ t :=
        (Bmor10797aConv.word_bound _ _ _ (Nat.two_pow_pos 288) hm).trans_le
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt ht))
      have hb2 : Bmor10797aConv.word (2 ^ 288) tileSize (fun r => ((x * f r + (2 ^ 224 - 1)) >>> 224) &&& (2 ^ 48 - 1)) < 2 ^ t :=
        (Bmor10797aConv.word_bound _ _ _ (Nat.two_pow_pos 288) (fun _ _ =>
          Nat.and_le_right.trans_lt ((Nat.sub_lt (by positivity) (by decide)).trans_le
            (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288))))).trans_le
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt ht))
      rw [Nat.testBit_lt_two_pow hb1, Nat.testBit_lt_two_pow hb2]
      simp
  rw [hband]
  have hlt_lane : ∀ r < tileSize, (((x * f r + (2 ^ 224 - 1)) >>> 224) &&& (2 ^ 48 - 1)) < 2 ^ 288 := fun r _ =>
    Nat.and_le_right.trans_lt ((Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288)))
  rw [Bmor10797aConv.lane_word 288 tileSize _ hlt_lane hi]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt small]

private theorem tile_rep_eq (v : ℕ) (hv : v < 2 ^ 288) :
    v * rep = Bmor10797aConv.word (2 ^ 288) tileSize (fun _ => v) := by
  let B := 2 ^ 288
  have hB1 : 1 < B := Nat.one_lt_pow (by decide : 288 ≠ 0) (by decide : 1 < 2)
  have hB0 : 0 < B := Nat.two_pow_pos 288
  have hsum : rep * (B - 1) = B ^ tileSize - 1 := by
    have hmul : (2 ^ 288 - 1) ∣ (2 ^ (288 * tileSize) - 1) := by
      rw [pow_mul]
      exact Nat.sub_dvd_pow_sub_pow (2 ^ 288) 1 tileSize
    unfold rep
    dsimp only [B]
    rw [Nat.div_mul_cancel hmul, pow_mul]
  have hword : Bmor10797aConv.word B tileSize (fun _ => 1) = rep := by
    have h1 : Bmor10797aConv.word B tileSize (fun _ => 1) * (B - 1) = B ^ tileSize - 1 := by
      clear hsum
      induction tileSize with
      | zero => simp [Bmor10797aConv.word]
      | succ m ih =>
        rw [Bmor10797aConv.word, Finset.sum_range_succ, Nat.add_mul, one_mul]
        change Bmor10797aConv.word B m (fun _ => 1) * (B - 1) + _ = _
        rw [ih, pow_succ, Nat.mul_sub, Nat.mul_one]
        have hp : 0 < B ^ m := Nat.pow_pos hB0
        have hle := Nat.le_mul_of_pos_right (B ^ m) hB0
        omega
    have h2 : rep * (B - 1) = Bmor10797aConv.word B tileSize (fun _ => 1) * (B - 1) :=
      hsum.trans h1.symm
    exact (Nat.mul_right_cancel (Nat.sub_pos_of_lt hB1) h2).symm
  have _ := hv
  rw [← hword]
  simp only [Bmor10797aConv.word]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul]

theorem tile_packed_at {i x w : ℕ} (f : ℕ → ℕ) (hw : w = Bmor10797aConv.word (2 ^ 288) tileSize f)
    (hx : x ≤ 2 ^ 153) (hf : ∀ i < tileSize, f i ≤ 2 ^ 113) (hi : i < tileSize) :
    Bmor10797aConv.lane 288 i (packedTile w x) = ceilProd x (f i) := by
  have limit (k : ℕ) (hk : k < tileSize) : x * f k + (2 ^ 224 - 1) ≤ (2 ^ 153) * (2 ^ 113) + (2 ^ 224 - 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul hx (hf k hk)) _
  have hlt288_1 : 2 ^ 224 - 1 < 2 ^ 288 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 224 ≤ 288))
  have hlt288_2 : 2 ^ 48 - 1 < 2 ^ 288 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288))
  have hlt_cap : (2 ^ 153) * (2 ^ 113) + (2 ^ 224 - 1) < 2 ^ 288 := by
    rw [← pow_add]
    have hp266 : 2 ^ 266 + 2 ^ 224 < 2 ^ 267 := by
      rw [pow_succ]
      exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by decide : 224 < 266)) _
    have hlt_sub : 2 ^ 266 + (2 ^ 224 - 1) < 2 ^ 266 + 2 ^ 224 :=
      Nat.add_lt_add_left (Nat.sub_lt (Nat.two_pow_pos 224) (by decide)) _
    exact (hlt_sub.trans hp266).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 267 ≤ 288))
  have hlt_out : ((2 ^ 153) * (2 ^ 113) + (2 ^ 224 - 1)) / 2 ^ 224 < 2 ^ 48 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224), ← pow_add, ← pow_add]
    have hp266 : 2 ^ 266 + (2 ^ 224 - 1) < 2 ^ 267 := by
      have hp224 : 2 ^ 266 + 2 ^ 224 < 2 ^ 267 := by
        rw [pow_succ]
        exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by decide : 224 < 266)) _
      exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt (Nat.two_pow_pos 224) (by decide)) _) hp224.le
    exact hp266.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 267 ≤ 48 + 224))
  rw [packedTile, hw, roundInput, outputMask]
  rw [tile_rep_eq (2 ^ 224 - 1) hlt288_1, tile_rep_eq (2 ^ 48 - 1) hlt288_2]
  exact rounded_tile_digit f hi
    (fun k hk => (limit k hk).trans_lt hlt_cap)
    ((Nat.div_le_div_right (limit i hi)).trans_lt hlt_out)

def checkMicro (unit : ℕ × ℕ) (loWord hiWord : ℕ) : Bool :=
  decide (loWord = Bmor10797aConv.word (2 ^ 288) tileSize (fun i => (atIndex unit i).1)) &&
  decide (hiWord = Bmor10797aConv.word (2 ^ 288) tileSize (fun i => (atIndex unit i).2)) &&
  ((List.range tileSize).all (fun i => decide ((atIndex unit i).2 ≤ 2 ^ 113)))

def tilePasses (loWord hiWord : ℕ) (seed : ℕ → ℕ × ℕ) (b : ℕ) : Bool :=
  let p := seed b
  decide (p.2 ≤ 2 ^ 153) && (packedTile loWord p.1 == packedTile hiWord p.2)

def repFast : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (288 * tileSize)) 1) (Nat.sub (Nat.shiftLeft 1 288) 1)

theorem repFast_eq : repFast = rep := by
  unfold repFast rep
  change ((1 <<< (288 * tileSize)) - 1) / ((1 <<< 288) - 1) = _
  simp only [Nat.shiftLeft_eq, one_mul]

def packedTileFast (rIn oMask w x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.mul w x) rIn) 224) oMask

theorem packedTileFast_eq (w x : ℕ) :
    packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) w x = packedTile w x := by
  unfold packedTileFast packedTile roundInput outputMask
  change (((w * x + ((1 <<< 224) - 1) * repFast) >>> 224) &&& ((1 <<< 48) - 1) * repFast) = _
  rw [repFast_eq, Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]

def tilePassesFast (rIn oMask pow153 loWord hiWord : ℕ) (seed : ℕ → ℕ × ℕ) (b : ℕ) : Bool :=
  let p := seed b
  Nat.ble p.2 pow153 && Nat.beq (packedTileFast rIn oMask loWord p.1) (packedTileFast rIn oMask hiWord p.2)

theorem tilePasses_of_fast (loWord hiWord : ℕ) (seed : ℕ → ℕ × ℕ) (b : ℕ)
    (h : tilePassesFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) (Nat.shiftLeft 1 153) loWord hiWord seed b = true) :
    tilePasses loWord hiWord seed b = true := by
  unfold tilePassesFast at h
  unfold tilePasses
  change (Nat.ble (seed b).2 (1 <<< 153) &&
    Nat.beq (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seed b).1)
    (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) hiWord (seed b).2)) = true at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, packedTileFast_eq, Nat.shiftLeft_eq, one_mul] at h
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h

def pack288Aux (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => pack288Aux f k (Nat.add (f k) (Nat.shiftLeft acc 288))

theorem pack288Aux_eq (f : ℕ → ℕ) : ∀ n acc,
    pack288Aux f n acc = Bmor10797aConv.word (2 ^ 288) n f + acc * 2 ^ (288 * n)
  | 0, acc => by simp [pack288Aux, Bmor10797aConv.word]
  | n + 1, acc => by
    unfold pack288Aux
    rw [pack288Aux_eq f n]
    change Bmor10797aConv.word (2 ^ 288) n f + (f n + (acc <<< 288)) * 2 ^ (288 * n) = _
    rw [Nat.shiftLeft_eq]
    conv_rhs => rw [Bmor10797aConv.word, Finset.sum_range_succ]
    change Bmor10797aConv.word (2 ^ 288) n f + (f n + acc * 2 ^ 288) * 2 ^ (288 * n) =
      Bmor10797aConv.word (2 ^ 288) n f + f n * (2 ^ 288) ^ n + acc * 2 ^ (288 * (n + 1))
    have hmul : acc * 2 ^ 288 * 2 ^ (288 * n) = acc * 2 ^ (288 * (n + 1)) := by
      rw [mul_assoc, ← pow_add, show 288 + 288 * n = 288 * (n + 1) from by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
    rw [Nat.add_mul, hmul, ← pow_mul 2 288 n, add_assoc]

def allAtIndexLeAux (unit : ℕ × ℕ) (pow113 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.ble (atIndex unit k).2 pow113 && allAtIndexLeAux unit pow113 k

theorem allAtIndexLeAux_ok (unit : ℕ × ℕ) (pow113 : ℕ) :
    ∀ n, allAtIndexLeAux unit pow113 n = true → ∀ i < n, (atIndex unit i).2 ≤ pow113
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    unfold allAtIndexLeAux at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact allAtIndexLeAux_ok unit pow113 n h.2 i hlt
    · exact h.1

def checkMicroFast (pow113 : ℕ) (unit : ℕ × ℕ) (loWord hiWord : ℕ) : Bool :=
  Nat.beq loWord (pack288Aux (fun i => (atIndex unit i).1) tileSize 0) &&
  Nat.beq hiWord (pack288Aux (fun i => (atIndex unit i).2) tileSize 0) &&
  allAtIndexLeAux unit pow113 tileSize

theorem checkMicro_of_fast (unit : ℕ × ℕ) (loWord hiWord : ℕ)
    (h : checkMicroFast (Nat.shiftLeft 1 113) unit loWord hiWord = true) :
    checkMicro unit loWord hiWord = true := by
  unfold checkMicroFast at h
  unfold checkMicro
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rw [pack288Aux_eq, zero_mul, add_zero] at h
  rw [pack288Aux_eq, zero_mul, add_zero] at h
  have hale := allAtIndexLeAux_ok unit (Nat.shiftLeft 1 113) tileSize h.2
  change ∀ i < tileSize, (atIndex unit i).2 ≤ 1 <<< 113 at hale
  simp only [Nat.shiftLeft_eq, one_mul] at hale
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨h.1.1, h.1.2⟩, hale⟩

def fastEdge (unit : ℕ × ℕ) (seed : ℕ → ℕ × ℕ) (j : ℕ) : ℕ :=
  ceilProd (seed (j / tileSize)).1 (atIndex unit (j % tileSize)).1

theorem ceilProd_le (x y n : ℕ) : ceilProd x y ≤ n ↔ x * y ≤ n * 2 ^ 224 := by
  dsimp only [ceilProd]
  norm_num1
  omega

theorem ordered_covers {M j : ℕ} {p : ℕ × ℕ} (h : Covers M j p) : p.1 ≤ p.2 := by
  exact_mod_cast h.1.trans h.2

theorem fastEdge_le_index {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    {seed : ℕ → ℕ × ℕ} (hs : ∀ b, Covers M (tileSize * b) (seed b))
    {n j : ℕ} (hp : tilePasses loWord hiWord seed (j / tileSize) = true) (hn : 0 < n) :
    fastEdge unit seed j ≤ n ↔ j ≤ logBin M n := by
  unfold checkMicro at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm
  rcases hm with ⟨⟨hloW, hhiW⟩, hmicro_up⟩
  unfold tilePasses at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨hcap, hval⟩
  let b := j / tileSize
  let i := j % tileSize
  let p := seed b
  let r := atIndex unit i
  have hi : i < tileSize := Nat.mod_lt _ (by decide)
  have ord_p : p.1 ≤ p.2 := ordered_covers (hs b)
  have ord_r (k : ℕ) (_ : k < tileSize) : (atIndex unit k).1 ≤ (atIndex unit k).2 :=
    ordered_covers (atIndex_covers hu k)
  have hlow := tile_packed_at (fun k => (atIndex unit k).1) hloW (ord_p.trans hcap)
    (fun k hk => (ord_r k hk).trans (hmicro_up k hk)) hi
  have hhigh := tile_packed_at (fun k => (atIndex unit k).2) hhiW hcap hmicro_up hi
  have hclose : ceilProd p.1 r.1 = ceilProd p.2 r.2 :=
    hlow.symm.trans ((congrArg (Bmor10797aConv.lane 288 i) hval).trans hhigh)
  have left := hs b
  have right := atIndex_covers hu i
  have hsc_pos : (0 : ℝ) < scale := Nat.cast_pos.mpr (by decide : 0 < scale)
  have hsc_pow : scale = 2 ^ 112 := by decide +kernel
  have hd224_pos : (0 : ℝ) < ((2 ^ 224 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos 224)
  have hl : (p.1 : ℝ) * r.1 ≤ (scale * Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ))) *
      (scale * Real.exp ((i : ℝ) / (M : ℝ))) :=
    mul_le_mul left.1 right.1 (Nat.cast_nonneg _) (mul_nonneg hsc_pos.le (Real.exp_pos _).le)
  have hu_le : (scale * Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ))) *
      (scale * Real.exp ((i : ℝ) / (M : ℝ))) ≤ (p.2 : ℝ) * r.2 :=
    mul_le_mul left.2 right.2 (mul_nonneg hsc_pos.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have step : (scale * Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ))) *
      (scale * Real.exp ((i : ℝ) / (M : ℝ))) = ((2 ^ 224 : ℕ) : ℝ) * Real.exp ((j : ℝ) / (M : ℝ)) := by
    have eq : tileSize * b + i = j := Nat.div_add_mod j tileSize
    have es : (((tileSize * b : ℕ) : ℝ) / (M : ℝ)) + (i : ℝ) / (M : ℝ) = (j : ℝ) / (M : ℝ) := by
      rw [← add_div, ← Nat.cast_add, eq]
    rw [show (scale * Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ))) *
          (scale * Real.exp ((i : ℝ) / (M : ℝ))) =
        ((scale : ℝ) * scale) *
          (Real.exp (((tileSize * b : ℕ) : ℝ) / (M : ℝ)) * Real.exp ((i : ℝ) / (M : ℝ))) by ring,
      ← Real.exp_add, es, hsc_pow, ← Nat.cast_mul, ← pow_add]
  rw [step] at hl hu_le
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have nn : 0 ≤ (M : ℝ) * Real.log (n : ℝ) := mul_nonneg hMr.le (Real.log_nonneg (by exact_mod_cast hn))
  rw [logBin, Nat.le_floor_iff nn, mul_comm (M : ℝ), ← div_le_iff₀ hMr, Real.le_log_iff_exp_le hpos]
  change ceilProd p.1 r.1 ≤ n ↔ Real.exp ((j : ℝ) / (M : ℝ)) ≤ n
  constructor
  · intro a
    have v := (ceilProd_le _ _ _).mp (hclose ▸ a)
    have z : (p.2 : ℝ) * r.2 ≤ (n : ℝ) * ((2 ^ 224 : ℕ) : ℝ) := by exact_mod_cast v
    apply (le_of_mul_le_mul_left · hd224_pos)
    simpa only [mul_comm ((2 ^ 224 : ℕ) : ℝ) (n : ℝ)] using hu_le.trans z
  · intro a
    apply (ceilProd_le _ _ _).mpr
    have z := hl.trans (mul_le_mul_of_nonneg_left a hd224_pos.le)
    exact_mod_cast (by simpa only [mul_comm ((2 ^ 224 : ℕ) : ℝ) (n : ℝ)] using z :
      (p.1 : ℝ) * r.1 ≤ (n : ℝ) * ((2 ^ 224 : ℕ) : ℝ))

def bsearchAux (edgeFn : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if edgeFn mid ≤ d then bsearchAux edgeFn d fuel mid hi
      else bsearchAux edgeFn d fuel lo mid

def bsearchLogBin (edgeFn : ℕ → ℕ) (hi d : ℕ) : ℕ :=
  bsearchAux edgeFn d (hi + 1) 0 hi

private theorem bsearchAux_eq {M : ℕ} (edgeFn : ℕ → ℕ) (hiMax : ℕ)
    (hiff : ∀ j ≤ hiMax, ∀ d, 0 < d → (edgeFn j ≤ d ↔ j ≤ logBin M d))
    {d : ℕ} (hd : 0 < d) :
    ∀ fuel lo hi, hi ≤ hiMax → hi - lo ≤ fuel → lo ≤ logBin M d → logBin M d < hi →
      bsearchAux edgeFn d fuel lo hi = logBin M d := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi _ hsub hlo hhi
    omega
  | succ fuel ih =>
    intro lo hi hle hsub hlo hhi
    unfold bsearchAux
    by_cases h1 : hi ≤ lo + 1
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : edgeFn ((lo + hi) / 2) ≤ d
      · rw [ite_eq_left h2]
        exact ih ((lo + hi) / 2) hi hle (by omega) ((hiff _ (by omega) d hd).mp h2) hhi
      · rw [ite_eq_right h2]
        have hnot : ¬ (lo + hi) / 2 ≤ logBin M d := fun h => h2 ((hiff _ (by omega) d hd).mpr h)
        exact ih lo ((lo + hi) / 2) (by omega) (by omega) hlo (by omega)

theorem bsearchLogBin_eq {M : ℕ} (edgeFn : ℕ → ℕ) (hiMax : ℕ)
    (hiff : ∀ j ≤ hiMax, ∀ d, 0 < d → (edgeFn j ≤ d ↔ j ≤ logBin M d))
    {d : ℕ} (hd : 0 < d) (hlt : d < edgeFn hiMax) :
    bsearchLogBin edgeFn hiMax d = logBin M d := by
  have hhi : logBin M d < hiMax := by
    by_contra hge
    exact hlt.not_ge ((hiff hiMax le_rfl d hd).mpr (Nat.le_of_not_lt hge))
  exact bsearchAux_eq edgeFn hiMax hiff hd (hiMax + 1) 0 hiMax le_rfl (by omega) (Nat.zero_le _) hhi

end Bmor10797aCore.Edges
end
section
namespace Bmor10797aCore.Boxes
open Bmor10797aCore.Edges

structure Box where
  lo : ℤ
  hi : ℤ

def Contains (b : Box) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)
def point (z : ℤ) : Box := ⟨z, z⟩
def add (b c : Box) : Box := ⟨b.lo + c.lo, b.hi + c.hi⟩
def neg (b : Box) : Box := ⟨-b.hi, -b.lo⟩
def sub (b c : Box) := add b (neg c)
def times (z : ℤ) (b : Box) : Box := if 0 ≤ z then ⟨z * b.lo, z * b.hi⟩ else ⟨z * b.hi, z * b.lo⟩
def posProd (b c : Box) : Box := ⟨(times c.lo b).lo, (times c.hi b).hi⟩
def reciprocal (z : ℤ) (d : ℕ) : Box := ⟨z / (d : ℤ), -((-z) / (d : ℤ))⟩
noncomputable def logarithm (M n : ℕ) : Box := ⟨logBin M n, (logBin M n : ℤ) + 1⟩

theorem point_ok (z : ℤ) : Contains (point z) (z : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (add b c) (x + y) := by
  simpa only [Contains, add, Int.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem neg_ok {b : Box} {x : ℝ} (h : Contains b x) : Contains (neg b) (-x) := by
  simpa only [neg, Contains, Int.cast_neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem sub_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (sub b c) (x - y) := by
  simpa only [sub, sub_eq_add_neg] using add_ok h (neg_ok k)

theorem times_ok (z : ℤ) {b : Box} {x : ℝ} (h : Contains b x) : Contains (times z b) ((z : ℝ) * x) := by
  by_cases pos : 0 ≤ z
  · have hz : 0 ≤ (z : ℝ) := by exact_mod_cast pos
    simpa only [times, ite_eq_left pos, Contains, Int.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hz) (mul_le_mul_of_nonneg_left h.2 hz)
  · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge pos)
    simpa only [times, ite_eq_right pos, Contains, Int.cast_mul] using
      And.intro (mul_le_mul_of_nonpos_left h.2 hz) (mul_le_mul_of_nonpos_left h.1 hz)

theorem mul_ok {b c : Box} {x y : ℝ} (hx : 0 ≤ x) (h : Contains b x) (k : Contains c y) :
    Contains (posProd b c) (x * y) := by
  have low := (times_ok c.lo h).1.trans (mul_le_mul_of_nonneg_right k.1 hx)
  have high := (mul_le_mul_of_nonneg_right k.2 hx).trans (times_ok c.hi h).2
  exact ⟨by simpa only [posProd, mul_comm y x] using low, by simpa only [posProd, mul_comm y x] using high⟩

private theorem div_lower (z : ℤ) {d : ℕ} (hd : 0 < d) : ((z / (d : ℤ) : ℤ) : ℝ) ≤ (z : ℝ) / d := by
  have dr : (0 : ℝ) < d := by exact_mod_cast hd
  have dn : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (le_div_iff₀ dr).mpr
  exact_mod_cast (Int.ediv_mul_le z dn)

theorem reciprocal_ok (z : ℤ) {d : ℕ} (hd : 0 < d) : Contains (reciprocal z d) ((z : ℝ) / d) := by
  refine ⟨div_lower z hd, ?_⟩
  have h := neg_le_neg (div_lower (-z) hd)
  simpa only [reciprocal, Int.cast_neg, neg_div, neg_neg] using h

theorem log_ok (M : ℕ) (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    Contains (logarithm M n) ((M : ℝ) * Real.log (n : ℝ)) := by
  have h := bin_le_log M hM hn
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  simp only [Contains, logarithm, Int.cast_natCast, Int.cast_add, Int.cast_one]
  exact ⟨(div_le_iff₀ hMr).mp h.1 |>.trans_eq (mul_comm _ _),
    ((lt_div_iff₀ hMr).mp h.2).le.trans_eq' (mul_comm _ _)⟩

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum, Contains, Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1), Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end Bmor10797aCore.Boxes
end
noncomputable section
namespace Bmor10797aCore.LogSplit
open Finset

abbrev AF := ArithmeticFunction ℝ

def D (f : AF) : AF := f.pmul ArithmeticFunction.log

theorem deriv_sub (f g : AF) : D (f - g) = D f - D g := by
  ext n
  simp [D, ArithmeticFunction.pmul_apply, sub_mul]

theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [D, ArithmeticFunction.pmul_apply, hn]

theorem deriv_mul (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D, ArithmeticFunction.pmul_apply, add_apply,
    ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0

theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i, j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i < a
  · rw [hf i hi, zero_mul]
  · have hj : j < b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj, mul_zero]

theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have : n = 0 := by omega
  simp [this]

theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn
  simp [D, ArithmeticFunction.pmul_apply, h _ hn]

def shortFactors (f : AF) (B : ℕ) : AF :=
  ⟨fun n => if n ≤ B then f n else 0, by simp⟩

def largeFactors (f : AF) (B : ℕ) : AF := f - shortFactors f B

private theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B + 1) := by
  intro n hn
  have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0
  simp [h]

theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F * U = 1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B + 1) * (B + 1)) :
    (D F * U) n = (D (shortFactors F B) * V) n + D (U * largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U * T
  have hs : S = F - T := by dsimp [S, T, largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF, deriv_one] at diff
  have cancel : D U * F = -(D F * U) := by linear_combination -diff
  have dQ : D Q * F = D T - (D F * U) * T := by
    calc
      _ = (D U * F) * T + (F * U) * D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel, hF]; ring
  have fact : (D F * U - D Q) * S - D S = D Q * T := by
    rw [hs, deriv_sub]
    calc
      _ = (D F) * (F * U) - (D F * U) * T - D Q * F + D Q * T - D F + D T := by ring
      _ = _ := by rw [hF, dQ]; ring
  have identity : D F * U - D Q - D S * V = D Q * T * V := by
    calc
      _ = (D F * U - D Q) * (S * V) - D S * V := by change _ = _ * (shortFactors F B * V) - _; rw [hS]; ring
      _ = ((D F * U - D Q) * S - D S) * V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B + 1) := above_large F B
  have hQ : above Q (B + 1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q * T * V) ((B + 1) * (B + 1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F * U) n - D Q n - (D S * V) n = (D Q * T * V) n at e
  rw [hzero n hn] at e
  change (D F * U) n = (D S * V) n + D Q n
  linarith only [e]

def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

private theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [ite_eq_left hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a * b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
      simp [rough, hb]
    · simp [rough, ha]

private theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n = (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n = 0 <;> simp [h, hn]

theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B + 1) * (B + 1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B) * V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors, rough, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨_, inv, ?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative, ← rough_mul, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq

end Bmor10797aCore.LogSplit
end
noncomputable section
namespace Bmor10797aCore.LogShort
open Bmor10797aCore.LogSplit Finset
open scoped ArithmeticFunction.zeta

def wheel : ℕ := 200560490130
def phiWheel : ℕ := 30656102400
def atoms (W B : ℕ) : AF := shortFactors (rough W ζ) B - 1

theorem atoms_above (W B : ℕ) (hW : wheel ∣ W) (hB : 1 ≤ B) : above (atoms W B) 37 := by
  have small : ∀ k : Fin 37, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime W then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime W
  · have hcw : n.Coprime wheel := hc.coprime_dvd_right hW
    have eq : n = 1 := small ⟨n, hn⟩ hcw
    simp [eq, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h]

private theorem above_pow {A : AF} (ha : above A 37) (k : ℕ) :
    above (A ^ k) (37 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

private theorem power_rule (A : AF) (k : ℕ) :
    D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring

private theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A ^ k) n = 1 / ((k : ℝ) + 1) * Real.log n * (A ^ (k + 1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j : ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A ^ (k + 1)) n * Real.log n = ((k + 1 : ℕ) : ℝ) * (D A * A ^ k) n at h
  push_cast at h
  field_simp
  linarith only [h]

theorem short_expansion (W B : ℕ) (hW : wheel ∣ W) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough W ζ) B * V = 1) (n : ℕ) (hn : n < 37 ^ 8) :
    (D (shortFactors (rough W ζ) B) * V) n =
      ∑ k ∈ range 7, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms W B ^ (k + 1)) n := by
  let A := atoms W B
  let G : AF := 1 - A + A ^ 2 - A ^ 3 + A ^ 4 - A ^ 5 + A ^ 6
  have ha : above A 37 := atoms_above W B hW hB
  have hD : D A = D (shortFactors (rough W ζ) B) := by
    dsimp [A, atoms]; rw [deriv_sub, deriv_one, sub_zero]
  have hAV : (1 + A) * V = 1 := by simpa [A, atoms] using hV
  have hpoly : G * (1 + A) = 1 + A ^ 7 := by dsimp [G]; ring
  have diff : D A * V - D A * G = -(D A * A ^ 7 * V) := by
    calc
      _ = D A * V - D A * G * ((1 + A) * V) := by rw [hAV, mul_one]
      _ = D A * (1 - G * (1 + A)) * V := by ring
      _ = _ := by rw [hpoly]; ring
  have hz : above (D A * A ^ 7 * V) (37 ^ 8) := by
    simpa only [Nat.mul_one, show 37 * 37 ^ 7 = (37 : ℕ) ^ 8 by decide] using
      above_mul (above_mul (above_D ha) (above_pow ha 7)) (above_one V)
  have hz' := hz n (by omega)
  have point := congrArg (fun f : AF => f n) diff
  change (D A * V) n - (D A * G) n = -((D A * A ^ 7 * V) n) at point
  rw [hz', neg_zero, sub_eq_zero] at point
  rw [← hD, point]
  calc
    _ = ∑ k ∈ range 7, (-1 : ℝ) ^ k * (D A * A ^ k) n := by
      simp only [G, mul_add, mul_sub, mul_one, add_apply,
        sub_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, one_mul]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coefficient]
      dsimp [A]
      ring

end Bmor10797aCore.LogShort
end
noncomputable section
namespace Bmor10797aCore.WheelCert
open Bmor10797aCore.LogSplit Bmor10797aCore.LogShort Bmor10797aCore Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def short (W B n : ℕ) : ℝ :=
  ∑ k ∈ range 7, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms W B ^ (k + 1)) n

def long (W B : ℕ) : AF := D (rough W μ * largeFactors (rough W ζ) B)

def mass (W B q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (short W B n + long W B n)

theorem mass_eq (W B q a x : ℕ) (hW : wheel ∣ W) (hB : 1 ≤ B) (ht : x < (B + 1) * (B + 1))
    (hx : x < 37 ^ 8) :
    mass W B q a x = ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q),
      if n.Coprime W then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V, hV, hs⟩ := rough_vonMangoldt_split W B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion W B hW hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm

theorem wheel_prime_factors : wheel.primeFactors.card = 11 := by decide +kernel

private theorem coprime_of_modEq {n a q : ℕ} (ha : a.Coprime q) (hm : n % q = a % q) :
    n.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
  exact ha

theorem full_mass_bounds_of_coprime (W B q a x : ℕ) (hW : wheel ∣ W)
    (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (ha_cop : a.Coprime q) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx : x < 37 ^ 8) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => n % q = a % q), ArithmeticFunction.vonMangoldt n;
    mass W B q a x ≤ ψ ∧ ψ ≤ mass W B q a x + 11 * Real.log x := by
  intro ψ
  let F := (range (x + 1)).filter (fun n => n % q = a % q)
  let bad := F.filter (fun n => ¬ n.Coprime W)
  have split : ψ = mass W B q a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬ n.Coprime W then ArithmeticFunction.vonMangoldt n else 0 :=
      Finset.sum_filter _ _
    rw [mass_eq W B q a x hW hB ht hx, hbad]
    change _ = (∑ n ∈ F, if n.Coprime W then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Coprime W <;> simp [h])
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x + 1)).filter (fun n => ¬ n.Coprime wheel) := by
    intro n hn
    obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hf
    have hnq : n.Coprime q := coprime_of_modEq ha_cop hm
    exact Finset.mem_filter.mpr ⟨hr, fun hcw => hc ((hWeq n hnq).mpr hcw)⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f := ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := finiteFixedNonunitMangoldt wheel x (by decide) h1
  rw [wheel_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split, nonneg], by linarith only [split, sup, h]⟩

end Bmor10797aCore.WheelCert
end
noncomputable section
namespace Bmor10797aCore.AtomTuples
open Finset Bmor10797aCore.LogSplit Bmor10797aCore.LogShort
open scoped ArithmeticFunction.zeta

abbrev Atom (W B : ℕ) := {a : Fin (B + 1) // 1 < a.val ∧ a.val.Coprime W}
def value {W B : ℕ} (a : Atom W B) : ℕ := a.val.val
theorem value_pos {W B : ℕ} (a : Atom W B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
abbrev Tuple (W B k : ℕ) := Fin k → Atom W B
def product {W B k : ℕ} (t : Tuple W B k) : ℕ := ∏ i, value (t i)
def index {W B k : ℕ} (bin : ℕ → ℕ) (t : Tuple W B k) : ℕ := ∑ i, bin (value (t i))

def point (m : ℕ+) : AF :=
  ⟨fun n => if (m : ℕ) = n then 1 else 0, by simp⟩

private theorem point_mul (m n : ℕ+) : point (m * n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m : ℕ) * n = x then (1 : ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m : ℕ) = p.1 then 1 else 0) * (if (n : ℕ) = p.2 then 1 else 0)
  by_cases h : (m : ℕ) * n = x
  · subst x
    have hm : ((m : ℕ), (n : ℕ)) ∈ ((m : ℕ) * n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u, v⟩ _ hne
      by_cases hu : (m : ℕ) = u
      · have hv : (n : ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    have hprod : u * v = x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m : ℕ) = u
    · have hv : (n : ℕ) ≠ v := fun hv => h (by simpa [hu, hv] using hprod)
      simp [hv]
    · simp [hu]

private def pointHom : ℕ+ →* AF where
  toFun := point
  map_one' := by ext n; simp [point, ArithmeticFunction.one_apply, eq_comm]
  map_mul' := point_mul

private def atomPos {W B : ℕ} (a : Atom W B) : ℕ+ := ⟨value a, value_pos a⟩

private theorem sum_at {ι : Type*} (S : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, add_apply, ih]

private theorem atoms_eq (W B : ℕ) (hB : 1 ≤ B) :
    atoms W B = ∑ a : Atom W B, pointHom (atomPos a) := by
  classical
  ext n
  rw [sum_at]
  change (if n ≤ B then if n.Coprime W then (ζ : AF) n else 0 else 0) - (1 : AF) n =
    ∑ a : Atom W B, if value a = n then (1 : ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime W
  · let a : Atom W B := ⟨⟨n, by omega⟩, hn.1, hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a, value, hn.2.1, hn.2.2, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb
      apply ite_eq_right
      intro he
      exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n = 0
      · simp [h0]
      by_cases h1 : n = 1
      · simp [h1, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all ; omega
    · intro a _
      apply ite_eq_right
      rintro rfl
      exact hn ⟨a.prop.1, by have h := a.val.isLt; unfold value; omega, a.prop.2⟩

theorem power_as_tuples (W B k n : ℕ) (hB : 1 ≤ B) :
    (atoms W B ^ k) n = ∑ t : Tuple W B k, if product t = n then (1 : ℝ) else 0 := by
  rw [atoms_eq W B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_prod]
  change (if ((∏ i, atomPos (t i) : ℕ+) : ℕ) = n then (1 : ℝ) else 0) = _
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1 : ℝ) else 0) = _
  rw [map_prod]
  rfl

theorem weighted_power_as_tuples (q W B k x c : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % q = c % q),
      Real.log n * (atoms W B ^ k) n) =
    ∑ t : Tuple W B k, if product t ≤ x ∧ product t % q = c % q then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

end Bmor10797aCore.AtomTuples
end
noncomputable section
namespace Bmor10797aCore.BinTransfer
open Finset Bmor10797aCore.AtomTuples Bmor10797aCore.LogShort
open scoped Polynomial

abbrev Lanes (q : ℕ) := MonoidAlgebra ℕ (ZMod q)

def binPoly (q W B : ℕ) (bin : ℕ → ℕ) : (Lanes q)[X] :=
  ∑ a : Atom W B, Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) *
    Polynomial.X ^ bin (value a)

def count (q W B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  (((binPoly q W B bin ^ k).coeff i).coeff) c

theorem count_tuples (q W B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q W B bin k c i = ∑ t : Tuple W B k,
      if index bin t = i ∧ product t % q = c % q then 1 else 0 := by
  classical
  unfold count binPoly
  have expand := Fintype.sum_pow (fun a : Atom W B =>
    (Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) * Polynomial.X ^ bin (value a)
      : (Lanes q)[X])) k
  rw [expand, Polynomial.finsetSum_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow, ← map_prod]
  have heq : (∏ j, (value (t j) : ZMod q)) = (product t : ZMod q) := by simp [product]
  rw [heq]
  by_cases hi : i = index bin t
  · simp only [show i = ∑ j, bin (value (t j)) from hi, index, true_and]
    simp [MonoidAlgebra.of_apply, Finsupp.single_apply, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, eq_comm]
  · have hn : i ≠ ∑ j, bin (value (t j)) := hi
    simp [hn, Ne.symm hn, index]

private theorem coprime_dvd_of_modEq {d n c q : ℕ} (hd : d ∣ n) (hm : n % q = c % q) (hc : c.Coprime q) :
    d.Coprime q := by
  have hnq : n.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  exact hnq.coprime_dvd_left hd

theorem count_eq_wheel_of_coprime (q W B : ℕ)
    (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (bin : ℕ → ℕ) (k c i : ℕ) (hc : c.Coprime q) :
    count q W B bin k c i = count q wheel B bin k c i := by
  classical
  rw [count_tuples, count_tuples]
  let SW := Finset.univ.filter fun t : Tuple W B k => index bin t = i ∧ product t % q = c % q
  let Swh := Finset.univ.filter fun t : Tuple wheel B k => index bin t = i ∧ product t % q = c % q
  have hL : (∑ t : Tuple W B k, if index bin t = i ∧ product t % q = c % q then 1 else 0) = SW.card := by
    simp [SW]
  have hR : (∑ t : Tuple wheel B k, if index bin t = i ∧ product t % q = c % q then 1 else 0) = Swh.card := by
    simp [Swh]
  rw [hL, hR]
  apply Finset.card_bij
    (fun t ht j =>
      let hmem := (Finset.mem_filter.mp ht).2.2
      let hdv : value (t j) ∣ product t := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      let hcq : (value (t j)).Coprime q := coprime_dvd_of_modEq hdv hmem hc
      ⟨(t j).val, (t j).prop.1, (hWeq _ hcq).mp (t j).prop.2⟩)
  · intro t ht
    have hm := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact hm
  · intro t₁ _ t₂ _ heq
    funext j
    exact Subtype.ext (congrArg (fun f : Tuple wheel B k => (f j).val) heq)
  · intro u hu
    have hm := (Finset.mem_filter.mp hu).2
    refine ⟨fun j =>
      ⟨(u j).val, (u j).prop.1,
        (hWeq _ (coprime_dvd_of_modEq (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hm.2 hc)).mpr (u j).prop.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
    funext j; rfl

theorem count_le_mod_one (q W B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q W B bin k c i ≤ count 1 W B bin k 0 i := by
  classical
  rw [count_tuples, count_tuples]
  apply Finset.sum_le_sum
  intro t _
  by_cases h1 : index bin t = i ∧ product t % q = c % q <;> simp [h1, Nat.mod_one]

theorem count_zero_of_lt_off (q W B : ℕ) (bin : ℕ → ℕ) (off : ℕ)
    (hoff : ∀ a : Atom W B, off ≤ bin (value a)) (k c i : ℕ) (hi : i < k * off) :
    count q W B bin k c i = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero
  intro t _
  have hge : k * off ≤ index bin t := by
    calc k * off = ∑ _j : Fin k, off := by simp
      _ ≤ ∑ j : Fin k, bin (value (t j)) := Finset.sum_le_sum fun j _ => hoff (t j)
  rw [ite_eq_right (by intro h; omega)]

theorem count_conv_step (q W B : ℕ) (hq : 1 < q) (bin : ℕ → ℕ) (k1 k2 c i : ℕ)
    (hc_lt : c < q) (hc : c.Coprime q) :
    count q W B bin (k1 + k2) c i =
      ∑ a ∈ (Finset.range q).filter (·.Coprime q),
      ∑ b ∈ (Finset.range q).filter (·.Coprime q),
      if (a * b) % q = c then
        ∑ j ∈ Finset.range (i + 1), count q W B bin k1 a j * count q W B bin k2 b (i - j)
      else 0 := by
  classical
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  unfold count
  rw [pow_add, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (j : ℕ) :
      ((((binPoly q W B bin ^ k1).coeff j * (binPoly q W B bin ^ k2).coeff (i - j)).coeff) (c : ZMod q)) =
        ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
          if (a * b) % q = c then
            (((binPoly q W B bin ^ k1).coeff j).coeff a) *
              (((binPoly q W B bin ^ k2).coeff (i - j)).coeff b)
          else 0 := by
    let f1 := (binPoly q W B bin ^ k1).coeff j
    let f2 := (binPoly q W B bin ^ k2).coeff (i - j)
    change (f1 * f2).coeff (c : ZMod q) = _
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    have hbij1 : ∀ g : ZMod q → ℕ, (∑ x : ZMod q, g x) = ∑ a ∈ Finset.range q, g (a : ZMod q) := by
      intro g
      refine Finset.sum_bij (fun (x : ZMod q) _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
        (fun x₁ _ x₂ _ h => ZMod.val_injective q h)
        (fun a ha => ⟨(a : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩)
        (fun x _ => by simp)
    calc ∑ a1 ∈ f1.coeff.support, ∑ a2 ∈ f2.coeff.support,
          (if a1 * a2 = (c : ZMod q) then f1.coeff a1 * f2.coeff a2 else 0)
        = ∑ a1 : ZMod q, ∑ a2 : ZMod q,
            if a1 * a2 = (c : ZMod q) then f1.coeff a1 * f2.coeff a2 else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ f1.coeff.support) (fun x _ hx => by
            apply Finset.sum_eq_zero; intro y _
            have hx0 : f1.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
            simp [hx0])]
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.sum_subset (Finset.subset_univ f2.coeff.support) (fun y _ hy => by
            have hy0 : f2.coeff y = 0 := Finsupp.notMem_support_iff.mp hy
            simp [hy0])]
      _ = _ := by
          simp_rw [hbij1]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          have hmod : (((a : ZMod q) * (b : ZMod q) = (c : ZMod q)) ↔ (a * b) % q = c) := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
            exact ⟨fun h => by simpa [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] using h,
                   fun h => by simp [Nat.ModEq, h, Nat.mod_eq_of_lt hc_lt]⟩
          simp only [hmod]
          rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  trans ∑ a ∈ Finset.range q, ∑ j ∈ Finset.range (i + 1), ∑ b ∈ Finset.range q,
      if (a * b) % q = c then count q W B bin k1 a j * count q W B bin k2 b (i - j) else 0
  · apply Finset.sum_congr rfl; intro a _; rfl
  trans ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ j ∈ Finset.range (i + 1),
      if (a * b) % q = c then count q W B bin k1 a j * count q W B bin k2 b (i - j) else 0
  · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
  have hf1 : ∀ a ∈ Finset.range q, (¬ a.Coprime q) →
      (∑ b ∈ Finset.range q, ∑ j ∈ Finset.range (i + 1),
        if (a * b) % q = c then count q W B bin k1 a j * count q W B bin k2 b (i - j) else 0) = 0 := by
    intro a _ hna
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro j _
    by_cases hm : (a * b) % q = c
    · exfalso
      exact hna (coprime_dvd_of_modEq (dvd_mul_right a b) (by rw [hm, Nat.mod_eq_of_lt hc_lt]) hc)
    · simp [hm]
  have hf2 : ∀ a ∈ Finset.range q, ∀ b ∈ Finset.range q, (¬ b.Coprime q) →
      (∑ j ∈ Finset.range (i + 1),
        if (a * b) % q = c then count q W B bin k1 a j * count q W B bin k2 b (i - j) else 0) = 0 := by
    intro a _ b _ hnb
    apply Finset.sum_eq_zero; intro j _
    by_cases hm : (a * b) % q = c
    · exfalso
      exact hnb (coprime_dvd_of_modEq (dvd_mul_left b a) (by rw [hm, Nat.mod_eq_of_lt hc_lt]) hc)
    · simp [hm]
  rw [← Finset.sum_filter_of_ne (fun a ha hne => by_contra fun hna => hne (hf1 a ha hna))]
  apply Finset.sum_congr rfl; intro a ha
  have ha' := Finset.mem_filter.mp ha
  rw [← Finset.sum_filter_of_ne (fun b hb hne => by_contra fun hnb => hne (hf2 a ha'.1 b hb hnb))]
  apply Finset.sum_congr rfl; intro b _
  by_cases hm : (a * b) % q = c
  · rw [ite_eq_left hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left hm]; rfl
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right hm]

theorem shifted_antidiagonal_sum (f1 f2 : ℕ → ℕ) (o1 o2 i : ℕ)
    (h1 : ∀ u < o1, f1 u = 0) (h2 : ∀ v < o2, f2 v = 0) :
    (∑ j ∈ Finset.range (o1 + o2 + i + 1), f1 j * f2 (o1 + o2 + i - j)) =
      ∑ t ∈ Finset.range (i + 1), f1 (o1 + t) * f2 (o2 + (i - t)) := by
  have hsp : o1 + o2 + i + 1 = o1 + ((i + 1) + o2) := by omega
  rw [hsp, Finset.sum_range_add (fun j => f1 j * f2 (o1 + o2 + i - j)) o1 ((i + 1) + o2)]
  have z1 : (∑ j ∈ Finset.range o1, f1 j * f2 (o1 + o2 + i - j)) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [h1 j (Finset.mem_range.mp hj), zero_mul]
  rw [z1, zero_add, Finset.sum_range_add (fun t => f1 (o1 + t) * f2 (o1 + o2 + i - (o1 + t))) (i + 1) o2]
  have z2 : (∑ t ∈ Finset.range o2, f1 (o1 + ((i + 1) + t)) * f2 (o1 + o2 + i - (o1 + ((i + 1) + t)))) = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have ht' := Finset.mem_range.mp ht
      have hv : o1 + o2 + i - (o1 + ((i + 1) + t)) < o2 := by omega
      rw [h2 _ hv, mul_zero]
  rw [z2, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  congr 2
  omega

end Bmor10797aCore.BinTransfer
end
noncomputable section
namespace Bmor10797aCore.Density
open Finset

def points (q w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)

def count (q w a : ℕ) (t : ℝ) : ℕ := (points q w a t).card

def ErrorBound (q w : ℕ) (ρ E : ℝ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ t : ℝ, 1 ≤ t → |(count q w a t : ℝ) - ρ * t| ≤ E

theorem count_mul_dvd {q w k r a : ℕ} (hk : k ∣ w ^ r) (t : ℝ) :
    count q (k * w) a t = count q w a t := by
  unfold count points
  congr 1
  ext n
  simp only [mem_filter, Nat.coprime_mul_iff_right]
  exact ⟨fun ⟨h1, ⟨_, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨Nat.Coprime.of_dvd_right hk (h2.pow_right r), h2⟩, h3⟩⟩

theorem zero_of_lt_one (q w a : ℕ) {t : ℝ} (ht : t < 1) : count q w a t = 0 := by
  unfold count points
  have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  rw [hfl]
  simp

theorem diff_le (q w : ℕ) {ρ E : ℝ} (hE : ErrorBound q w ρ E) {a : ℕ} (ha : a < q)
    (hc : a.Coprime q) {b u : ℝ} (hb : 1 ≤ b) (hbu : b ≤ u) :
    |(count q w a u : ℝ) - (count q w a b : ℝ) - ρ * (u - b)| ≤ 2 * E := by
  have hu : 1 ≤ u := hb.trans hbu
  have e1 := abs_le.mp (hE a ha hc u hu)
  have e2 := abs_le.mp (hE a ha hc b hb)
  apply abs_le.mpr
  constructor <;> linarith

theorem errorBound_mul_self {q w : ℕ} {ρ E : ℝ} (hE : ErrorBound q w ρ E) :
    ErrorBound q (w * q) ρ E := by
  intro a ha hc t ht
  have hpts : points q (w * q) a t = points q w a t := by
    unfold points
    ext n
    simp only [mem_filter, Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨h1, ⟨h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, ?_⟩, h3⟩⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h3]
    exact hc
  simpa only [count, hpts] using hE a ha hc t ht

theorem errorBound_mul_dvd_q {q w k : ℕ} {ρ E : ℝ} (hk : k ∣ q) (hE : ErrorBound q w ρ E) :
    ErrorBound q (w * k) ρ E := by
  intro a ha hc t ht
  have hpts : points q (w * k) a t = points q w a t := by
    unfold points; ext n; simp only [mem_filter, Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨h1, ⟨h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, ?_⟩, h3⟩⟩
    have hnq : n.Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h3]; exact hc
    exact hnq.coprime_dvd_right hk
  simpa only [count, hpts] using hE a ha hc t ht

end Bmor10797aCore.Density
end
noncomputable section
namespace Bmor10797aCore.EndpointRank
open Finset Bmor10797aCore.Density

private theorem member {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  tauto

theorem splitCount {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p * b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w * p) a t + count q w b (t / p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬ p ∣ n) = points q (w * p) a t := by
    ext n
    simp only [mem_filter, member ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬ p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p * m ∈ points q w a t ↔ m ∈ points q w b (t / p) := by
    have e : (p * m) % q = a ↔ m % q = b := by
      have h : (p * m ≡ p * b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p * m) % q = (p * b) % q ↔ m % q = b % q at h
      simpa only [hab, Nat.mod_eq_of_lt hb] using h
    rw [member ht, member ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m : ℝ) (p : ℝ), e]
    simp only [Nat.mul_pos_iff_of_pos_left hp.pos]
    constructor
    · rintro ⟨hm, hle, ⟨_, hmw⟩, he⟩
      exact ⟨hm, hle, hmw, he⟩
    · rintro ⟨hm, hle, hmw, he⟩
      exact ⟨hm, hle, ⟨hw, hmw⟩, he⟩
  have removed : (points q w b (t / p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hh, rfl⟩
  unfold count
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

def rank0 (q a n : ℕ) := (n + q - a) / q

def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n

theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  unfold rank0
  symm
  calc
    _ = (range ((n + q - a) / q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q * j + a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (show j + 1 ≤ (n + q - a) / q by omega)
        have sum : q * j + a ≤ n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j q] at le; omega
        have rem : (q * j + a) % q = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        have cop : (q * j + a).Coprime q := by
          simpa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec (q * j + a) q, rem] using hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, sum⟩, cop, rem⟩
      · intro i _ j _ eq
        have h : q * i = q * j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_, h⟩, _, r⟩ :=
          (by simpa only [mem_filter, mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ m % q = a)
        have e := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m / q, mem_range.mpr ?_, e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul, Nat.mul_comm (m / q) q]
        omega

def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((a * z) % q) (n / p)

def UnitInv (q p z : ℕ) := ∀ a : Fin q, a.val.Coprime q →
    ((a.val * z) % q).Coprime q ∧ (p * ((a.val * z) % q)) % q = a.val

instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance

theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w * p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c, r⟩ := hz ⟨a, ha⟩ hc
  change ((a * z) % q).Coprime q at c
  change (p * ((a * z) % q)) % q = a at r
  have b := Nat.mod_lt (a * z) hq
  have eq := splitCount hp cw cq b r (t := (n : ℝ)) (by positivity)
  have floors : count q w ((a * z) % q) ((n : ℝ) / p) = count q w ((a * z) % q) ((n / p : ℕ) : ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]
  rw [floors, hf a ha hc n, hf _ b c] at eq
  unfold step
  omega

theorem rankCorrect_mul_dvd {q w k r : ℕ} {f : ℕ → ℕ → ℕ} (hk : k ∣ w ^ r)
    (h : RankCorrect q (k * w) f) : RankCorrect q w f := by
  intro a ha hc n
  simpa only [count_mul_dvd hk] using h a ha hc n

theorem rankCorrect_eq_rad {q w1 w2 : ℕ} {f : ℕ → ℕ → ℕ}
    (hrad : ∀ n : ℕ, n.Coprime w1 ↔ n.Coprime w2) (h : RankCorrect q w1 f) :
    RankCorrect q w2 f := by
  intro a ha hc n
  have hpts : points q w2 a (n : ℝ) = points q w1 a (n : ℝ) := by
    unfold points; ext m; simp only [mem_filter, hrad]
  simpa only [count, hpts] using h a ha hc n

def endpointOK (phiW wd q n D : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (wd * f a n ≤ phiW * n + wd * D ∧ phiW * n ≤ wd * f a n + wd * D)

theorem cutoff {W phiW wd q n D : ℕ} {f : ℕ → ℕ → ℕ} (hwd : 0 < wd)
    (hf : RankCorrect q W f) (ok : endpointOK phiW wd q n D f = true) {a : ℕ} (ha : a < q)
    (hc : a.Coprime q) :
    |(count q W a n : ℝ) - ((phiW : ℝ) / (wd : ℝ)) * n| ≤ D := by
  have prop := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at prop
  have decided := Bool.or_eq_true_iff.mp prop
  have rest := decided.resolve_left (by simp [hc])
  have prop2 := of_decide_eq_true rest
  have hp : (0 : ℝ) < (wd : ℝ) := by exact_mod_cast hwd
  have l : (wd : ℝ) * (f a n) ≤ (phiW : ℝ) * n + (wd : ℝ) * D := by exact_mod_cast prop2.1
  have u : (phiW : ℝ) * n ≤ (wd : ℝ) * (f a n) + (wd : ℝ) * D := by exact_mod_cast prop2.2
  rw [hf a ha hc n, abs_le]
  constructor <;> (field_simp [hp.ne']; first | linarith only [l] | linarith only [u])

end Bmor10797aCore.EndpointRank
end
noncomputable section
namespace Bmor10797aCore.SparsePeriod
open Finset Bmor10797aCore.Density

def checkPrefixAux (q base phiBase errNum a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => decide (acc = phiBase)
  | rem + 1, j, acc =>
      let acc' := if (a + q * j).Coprime base then acc + 1 else acc
      decide (phiBase * (a + q * (j + 1)) ≤ acc' * (q * base) + errNum ∧
              acc' * (q * base) ≤ phiBase * (a + q * j) + errNum) &&
        checkPrefixAux q base phiBase errNum a rem (j + 1) acc'

def periodOK (q base phiBase errNum : ℕ) : Bool :=
  decide (0 < q ∧ 0 < base ∧ phiBase * q ≤ errNum) &&
    (List.range q).all fun a => !decide (a.Coprime q) ||
      checkPrefixAux q base phiBase errNum a base 0 0

private def partSum (q base a m : ℕ) : ℕ :=
  ∑ i ∈ range m, if (a + q * i).Coprime base then 1 else 0

private theorem checkPrefixAux_ok (q base phiBase errNum a : ℕ) :
    ∀ rem j acc, acc = partSum q base a j →
      checkPrefixAux q base phiBase errNum a rem j acc = true →
      partSum q base a (j + rem) = phiBase ∧
        ∀ t, j ≤ t → t < j + rem →
          phiBase * (a + q * (t + 1)) ≤ partSum q base a (t + 1) * (q * base) + errNum ∧
          partSum q base a (t + 1) * (q * base) ≤ phiBase * (a + q * t) + errNum := by
  intro rem
  induction rem with
  | zero =>
    intro j acc hacc hchk
    simp only [checkPrefixAux, decide_eq_true_eq] at hchk
    exact ⟨hacc.symm.trans hchk, fun t ht1 ht2 => by omega⟩
  | succ rem ih =>
    intro j acc hacc hchk
    simp only [checkPrefixAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hps : (if (a + q * j).Coprime base then acc + 1 else acc) = partSum q base a (j + 1) := by
      rw [hacc, partSum, partSum, sum_range_succ]
      split_ifs <;> omega
    obtain ⟨hsum, hstep⟩ := ih (j + 1) _ hps hchk.2
    refine ⟨by simpa [show j + (rem + 1) = j + 1 + rem by omega] using hsum, fun t ht1 ht2 => ?_⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · rw [← hps]; exact hchk.1
    · exact hstep t hgt (by omega)

private theorem partSum_periodic (q base a k j : ℕ) :
    ((a + q * (k * base + j)).Coprime base ↔ (a + q * j).Coprime base) := by
  rw [show a + q * (k * base + j) = a + q * j + (q * k) * base by ring,
    Nat.Coprime, Nat.Coprime, Nat.gcd_add_mul_right_left]

private theorem partSum_add_mul (q base phiBase a : ℕ) (htot : partSum q base a base = phiBase)
    (Q rem : ℕ) :
    ∑ m ∈ range (Q * base + rem), (if (a + q * m).Coprime base then 1 else 0) =
      Q * phiBase + partSum q base a rem := by
  rw [sum_range_add]
  have hfull : (∑ m ∈ range (Q * base), if (a + q * m).Coprime base then 1 else 0) = Q * phiBase := by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
      congr 1
      have : (∑ j ∈ range base, if (a + q * (Q * base + j)).Coprime base then 1 else 0) =
          partSum q base a base := by
        unfold partSum
        refine sum_congr rfl fun j _ => ?_
        simp only [partSum_periodic]
      rw [this, htot]
  have htail : (∑ j ∈ range rem, if (a + q * (Q * base + j)).Coprime base then 1 else 0) =
      partSum q base a rem := by
    unfold partSum
    refine sum_congr rfl fun j _ => ?_
    simp only [partSum_periodic]
  rw [hfull, htail]

private theorem count_eq_blocks (q base phiBase a : ℕ) (ha_pos : 0 < a) (ha : a < q) (hq : 0 < q)
    (htot : partSum q base a base = phiBase) (Q r : ℕ) (_hr : r < q * base) :
    count q base a ((Q * (q * base) + r : ℕ) : ℝ) =
      Q * phiBase + (if r < a then 0 else partSum q base a ((r - a) / q + 1)) := by
  classical
  unfold count points
  rw [Nat.floor_natCast]
  let N := Q * (q * base) + r
  have hbij1 : ((Icc 1 N).filter (fun n => n.Coprime base ∧ n % q = a)).card =
      ((range (N + 1)).filter (fun n => 0 < n ∧ n.Coprime base ∧ n % q = a)).card := by
    congr 1; ext n; simp only [mem_filter, mem_Icc, mem_range]; omega
  rw [hbij1]
  have hq0 : 0 < q := hq
  let M : ℕ := if r < a then Q * base else Q * base + ((r - a) / q + 1)
  have hcard : ((range (N + 1)).filter (fun n => 0 < n ∧ n.Coprime base ∧ n % q = a)).card =
      ((range M).filter (fun m => 0 < a + q * m ∧ (a + q * m).Coprime base)).card := by
    apply card_bij (fun n _ => n / q)
    · intro n hn
      obtain ⟨hnr, hpos, hcop, hmod⟩ := mem_filter.mp hn
      have hnle : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hnr)
      have heq : a + q * (n / q) = n := by rw [← hmod, add_comm, Nat.div_add_mod]
      refine mem_filter.mpr ⟨mem_range.mpr ?_, by rw [heq]; exact hpos, by rw [heq]; exact hcop⟩
      have hQ : Q * (q * base) = q * (Q * base) := by ring
      have hn_lt : q * (n / q) + a ≤ q * (Q * base) + r := by
        calc q * (n / q) + a = n := by rw [add_comm]; exact heq
          _ ≤ Q * (q * base) + r := hnle
          _ = q * (Q * base) + r := by rw [hQ]
      dsimp [M]
      split_ifs with hra
      · have hqb : q * (n / q) < q * (Q * base) := by omega
        exact (Nat.mul_lt_mul_left hq0).mp hqb
      · by_cases h1 : Q * base ≤ n / q
        · have hle : q * (n / q - Q * base) ≤ r - a := by
            have hqm : q * (Q * base) ≤ q * (n / q) := Nat.mul_le_mul_left q h1
            rw [Nat.mul_sub_left_distrib]
            omega
          have hdiv : n / q - Q * base ≤ (r - a) / q :=
            (Nat.le_div_iff_mul_le hq0).mpr (by rw [Nat.mul_comm]; exact hle)
          omega
        · exact lt_of_lt_of_le (Nat.not_le.mp h1) (Nat.le_add_right _ _)
    · intro n1 hn1 n2 hn2 hdiv
      have h1 := (mem_filter.mp hn1).2.2.2
      have h2 := (mem_filter.mp hn2).2.2.2
      calc n1 = q * (n1 / q) + n1 % q := (Nat.div_add_mod n1 q).symm
        _ = q * (n2 / q) + n2 % q := by rw [hdiv, h1, h2]
        _ = n2 := Nat.div_add_mod n2 q
    · intro m hm
      obtain ⟨hmr, hpos, hcop⟩ := mem_filter.mp hm
      have hm_lt : m < M := mem_range.mp hmr
      have hle : a + q * m ≤ N := by
        dsimp [M] at hm_lt
        have hQ : Q * (q * base) = q * (Q * base) := by ring
        split_ifs at hm_lt with hra
        · have : q * (m + 1) ≤ q * (Q * base) := Nat.mul_le_mul_left q hm_lt
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        · have hle2 : q * ((r - a) / q) ≤ r - a := Nat.mul_div_le (r - a) q
          by_cases hmq : m < Q * base
          · have : q * (m + 1) ≤ q * (Q * base) := Nat.mul_le_mul_left q hmq
            rw [Nat.mul_add, Nat.mul_one] at this
            omega
          · have hle1 : q * (m - Q * base) ≤ q * ((r - a) / q) :=
              Nat.mul_le_mul_left q (by omega)
            have hmq' : Q * base ≤ m := le_of_not_gt hmq
            have hm_eq : q * m = Q * (q * base) + q * (m - Q * base) := by
              rw [hQ, ← Nat.mul_add, Nat.add_sub_of_le hmq']
            omega
      refine ⟨a + q * m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpos, hcop, ?_⟩, ?_⟩
      · rw [Nat.add_comm a (q * m), Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      · rw [Nat.add_comm a (q * m), Nat.mul_add_div hq0, Nat.div_eq_of_lt ha, add_zero]
  rw [hcard]
  have hdrop : ((range M).filter (fun m => 0 < a + q * m ∧ (a + q * m).Coprime base)).card =
      ∑ m ∈ range M, if (a + q * m).Coprime base then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext m; simp only [mem_filter, mem_range]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by omega, h.2⟩⟩
  rw [hdrop]
  dsimp [M]
  split_ifs with hra
  · simpa [partSum] using partSum_add_mul q base phiBase a htot Q 0
  · exact partSum_add_mul q base phiBase a htot Q ((r - a) / q + 1)

theorem periodOK_sound {q base phiBase errNum : ℕ} (hq : 1 < q)
    (ok : periodOK q base phiBase errNum = true) :
    ErrorBound q base ((phiBase : ℝ) / ((q : ℝ) * base)) ((errNum : ℝ) / ((q : ℝ) * base)) := by
  unfold periodOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨hq0, hb0, hqerr⟩, hall⟩ := ok
  intro a ha hc t ht
  have ha_pos : 0 < a := by
    by_contra! hz
    have h0 : a = 0 := by omega
    subst h0
    have : q = 1 := by simpa using hc
    omega
  have hchk := hall a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || checkPrefixAux q base phiBase errNum a base 0 0) = true at hchk
  have hchk' := (Bool.or_eq_true_iff.mp hchk).resolve_left (by simp [hc])
  obtain ⟨htot, hbounds⟩ := checkPrefixAux_ok q base phiBase errNum a base 0 0 rfl hchk'
  rw [zero_add] at htot hbounds
  have hper_pos : 0 < q * base := Nat.mul_pos hq0 hb0
  have hper_r : (0 : ℝ) < (q : ℝ) * base := by positivity
  let N := ⌊t⌋₊
  have ht0 : 0 ≤ t := by linarith
  have hN_le : (N : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
  let Q := N / (q * base)
  let R := N % (q * base)
  have hR : R < q * base := Nat.mod_lt N hper_pos
  have hN_eq : N = Q * (q * base) + R := by rw [Nat.mul_comm Q (q * base), Nat.div_add_mod]
  have hcnt : count q base a t = count q base a (N : ℝ) := by
    unfold count points
    rw [Nat.floor_natCast]
  rw [hcnt]
  have hcnt2 : count q base a (N : ℝ) = count q base a ((Q * (q * base) + R : ℕ) : ℝ) := by
    rw [← hN_eq]
  rw [hcnt2, count_eq_blocks q base phiBase a ha_pos ha hq0 htot Q R hR]
  have hf_eq : t = (Q : ℝ) * ((q : ℝ) * base) + (t - (Q : ℝ) * ((q : ℝ) * base)) := by ring
  let rReal := t - (Q : ℝ) * ((q : ℝ) * base)
  have hr_lo : (R : ℝ) ≤ rReal := by
    have : (N : ℝ) = (Q : ℝ) * ((q : ℝ) * base) + (R : ℝ) := by exact_mod_cast hN_eq
    linarith
  have hr_hi : rReal < (R : ℝ) + 1 := by
    have : (N : ℝ) = (Q : ℝ) * ((q : ℝ) * base) + (R : ℝ) := by exact_mod_cast hN_eq
    linarith
  have hdiff : ((Q * phiBase + (if R < a then 0 else partSum q base a ((R - a) / q + 1)) : ℕ) : ℝ) -
      ((phiBase : ℝ) / ((q : ℝ) * base)) * t =
      (((if R < a then 0 else partSum q base a ((R - a) / q + 1) : ℕ) : ℝ) * ((q : ℝ) * base) -
        (phiBase : ℝ) * rReal) / ((q : ℝ) * base) := by
    push_cast
    rw [hf_eq]
    field_simp [hper_r.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hper_r]
  refine div_le_div_of_nonneg_right ?_ hper_r.le
  apply abs_le.mpr
  split_ifs with hra
  · have hr0 : 0 ≤ rReal := by linarith [show (0 : ℝ) ≤ R by exact_mod_cast Nat.zero_le R]
    have hra' : rReal < (q : ℝ) := by
      have : (R + 1 : ℕ) ≤ a := by omega
      have : (R : ℝ) + 1 ≤ a := by exact_mod_cast this
      have : (a : ℝ) < q := by exact_mod_cast ha
      linarith
    have hpb : (phiBase : ℝ) * q ≤ errNum := by exact_mod_cast hqerr
    have hphi0 : (0 : ℝ) ≤ phiBase := by positivity
    constructor
    · simp only [Nat.cast_zero, zero_mul, zero_sub]
      have hle : (phiBase : ℝ) * rReal ≤ (phiBase : ℝ) * q := mul_le_mul_of_nonneg_left hra'.le hphi0
      linarith
    · simp only [Nat.cast_zero, zero_mul, zero_sub]
      linarith [mul_nonneg hphi0 hr0]
  · let j0 := (R - a) / q
    have hj0_lt : j0 < base := by
      dsimp [j0]
      exact (Nat.div_lt_iff_lt_mul hq0).mpr (by rw [Nat.mul_comm]; omega)
    obtain ⟨hb_lo, hb_hi⟩ := hbounds j0 (Nat.zero_le j0) hj0_lt
    have hb_lo_r : (phiBase : ℝ) * (a + q * (j0 + 1)) ≤
        (partSum q base a (j0 + 1) : ℝ) * ((q : ℝ) * base) + errNum := by exact_mod_cast hb_lo
    have hb_hi_r : (partSum q base a (j0 + 1) : ℝ) * ((q : ℝ) * base) ≤
        (phiBase : ℝ) * (a + q * j0) + errNum := by exact_mod_cast hb_hi
    have hRa1 : a + q * j0 ≤ R := by
      have := Nat.mul_div_le (R - a) q
      dsimp [j0]; omega
    have hRa2 : R + 1 ≤ a + q * (j0 + 1) := by
      have := Nat.lt_div_mul_add hq0 (a := R - a)
      dsimp [j0]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q ((R - a) / q)]
      omega
    have hr_lo' : (a : ℝ) + (q : ℝ) * j0 ≤ rReal := by
      have : ((a + q * j0 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRa1
      push_cast at this; linarith
    have hr_hi' : rReal ≤ (a : ℝ) + (q : ℝ) * (j0 + 1) := by
      have : ((R + 1 : ℕ) : ℝ) ≤ ((a + q * (j0 + 1) : ℕ) : ℝ) := by exact_mod_cast hRa2
      push_cast at this; linarith
    have hphi0 : (0 : ℝ) ≤ phiBase := by positivity
    constructor
    · nlinarith only [hb_lo_r, hr_hi', hphi0]
    · nlinarith only [hb_hi_r, hr_lo', hphi0]

def pBase (base m : ℕ) : ℕ :=
  ∑ i ∈ range m, if i.Coprime base then 1 else 0

theorem pBase_mul_add (base phiBase Q r : ℕ) (hb : pBase base base = phiBase) :
    pBase base (Q * base + r) = Q * phiBase + pBase base r := by
  unfold pBase
  rw [sum_range_add]
  have hper : ∀ k i, (k * base + i).Coprime base ↔ i.Coprime base := fun k i => by
    rw [show k * base + i = i + k * base by ring, Nat.Coprime, Nat.Coprime, Nat.gcd_add_mul_right_left]
  have hfull : (∑ i ∈ range (Q * base), if i.Coprime base then 1 else 0) = Q * phiBase := by
    induction Q with
    | zero => simp
    | succ Q ih =>
      have hchunk : (∑ i ∈ range base, if (Q * base + i).Coprime base then 1 else 0) = pBase base base := by
        unfold pBase; exact sum_congr rfl fun i _ => by simp only [hper]
      rw [show (Q + 1) * base = Q * base + base by ring, sum_range_add, ih, hchunk, hb,
        show (Q + 1) * phiBase = Q * phiBase + phiBase by ring]
  have htail : (∑ i ∈ range r, if (Q * base + i).Coprime base then 1 else 0) =
      ∑ i ∈ range r, if i.Coprime base then 1 else 0 :=
    sum_congr rfl fun i _ => by simp only [hper]
  rw [hfull, htail]

def checkBaseAux (base phiBase dLo dHi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => Nat.beq acc phiBase
  | rem + 1, j, acc =>
    let acc' := if Nat.beq (Nat.gcd j base) 1 then acc + 1 else acc
    Nat.ble (phiBase * (j + 1)) (base * acc' + dLo) &&
    Nat.ble (base * acc') (phiBase * (j + 1) + dHi) &&
    checkBaseAux base phiBase dLo dHi rem (j + 1) acc'

theorem checkBaseAux_ok (base phiBase dLo dHi : ℕ) :
    ∀ rem j acc, acc = pBase base j →
      checkBaseAux base phiBase dLo dHi rem j acc = true →
      pBase base (j + rem) = phiBase ∧
      ∀ t, j ≤ t → t < j + rem →
        phiBase * (t + 1) ≤ base * pBase base (t + 1) + dLo ∧
        base * pBase base (t + 1) ≤ phiBase * (t + 1) + dHi := by
  intro rem
  induction rem with
  | zero =>
    intro j acc hacc hchk
    simp only [checkBaseAux, Nat.beq_eq] at hchk
    exact ⟨hacc.symm.trans hchk, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    intro j acc hacc hchk
    simp only [checkBaseAux, Bool.and_eq_true, Nat.ble_eq] at hchk
    have hps : (if Nat.beq (Nat.gcd j base) 1 then acc + 1 else acc) = pBase base (j + 1) := by
      rw [hacc, pBase, pBase, sum_range_succ]
      by_cases hc : j.Coprime base
      · have hb : Nat.beq (Nat.gcd j base) 1 = true := Nat.beq_eq.mpr hc
        rw [hb]; simp [hc]
      · have hb : Nat.beq (Nat.gcd j base) 1 = false := by
          rw [Bool.eq_false_iff]; intro h; exact hc (Nat.beq_eq.mp h)
        rw [hb]; simp [hc]
    obtain ⟨hsum, hstep⟩ := ih (j + 1) _ hps hchk.2
    refine ⟨by simpa [show j + (rem + 1) = j + 1 + rem by omega] using hsum, fun t ht1 ht2 => ?_⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · rw [← hps]; exact hchk.1
    · exact hstep t hgt (by omega)

theorem pBase_all_of_checkBaseAux (base phiBase dLo dHi : ℕ) (hb : 0 < base)
    (hchk : checkBaseAux base phiBase dLo dHi base 0 0 = true) :
    pBase base base = phiBase ∧
    ∀ m : ℕ, phiBase * m ≤ base * pBase base m + dLo ∧ base * pBase base m ≤ phiBase * m + dHi := by
  have hc := checkBaseAux_ok base phiBase dLo dHi base 0 0 (by simp [pBase]) hchk
  rw [zero_add] at hc
  refine ⟨hc.1, fun m => ?_⟩
  have hdm : (m / base) * base + m % base = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m base
  have hm_eq : pBase base m = (m / base) * phiBase + pBase base (m % base) := by
    conv_lhs => rw [← hdm]
    exact pBase_mul_add base phiBase (m / base) (m % base) hc.1
  have hr_lt : m % base < base := Nat.mod_lt m hb
  have hr_bnd : phiBase * (m % base) ≤ base * pBase base (m % base) + dLo ∧
      base * pBase base (m % base) ≤ phiBase * (m % base) + dHi := by
    cases hr : m % base with
    | zero => simp [pBase]
    | succ t => exact hc.2 t (Nat.zero_le t) (by omega)
  rw [hm_eq]
  have h1 : base * (m / base) + m % base = m := Nat.div_add_mod m base
  have hdm1 : phiBase * m = base * ((m / base) * phiBase) + phiBase * (m % base) := by
    conv_lhs => rw [← h1]
    ring
  have hdm2 : base * ((m / base) * phiBase + pBase base (m % base)) =
      base * ((m / base) * phiBase) + base * pBase base (m % base) := by ring
  rw [hdm1, hdm2]
  omega

private theorem coprime_of_mul_inv {q base inv : ℕ} (hinv : q * inv % base = 1) : q.Coprime base := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd q base ∣ q * inv := dvd_mul_of_dvd_left (Nat.gcd_dvd_left q base) inv
  have hd2 : Nat.gcd q base ∣ base := Nat.gcd_dvd_right q base
  have hd3 : Nat.gcd q base ∣ q * inv % base := (Nat.dvd_mod_iff hd2).mpr hd1
  rw [hinv] at hd3
  exact Nat.dvd_one.mp hd3

private theorem coprime_shift_inv {q base inv a k : ℕ} (hq_cop : q.Coprime base)
    (hinv : q * inv % base = 1) (hk : k = a * inv) (i : ℕ) :
    (a + q * i).Coprime base ↔ (k + i).Coprime base := by
  have hmod : (a + q * i) % base = (q * (k + i)) % base := by
    have hqk : q * k % base = a % base := by
      rw [hk, show q * (a * inv) = a * (q * inv) by ring, Nat.mul_mod, hinv, mul_one, Nat.mod_mod]
    rw [Nat.mul_add, Nat.add_mod a, ← hqk, ← Nat.add_mod]
  have hg : Nat.gcd (a + q * i) base = Nat.gcd (q * (k + i)) base := by
    rw [Nat.gcd_comm (a + q * i), Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  rw [Nat.Coprime, hg, ← Nat.Coprime]
  exact ⟨fun h => Nat.Coprime.coprime_mul_left h, fun h => hq_cop.mul_left h⟩

theorem periodOK_of_inv_univ (q base phiBase dLo dHi inv : ℕ)
    (hq : 0 < q) (hb : 0 < base) (hinv : q * inv % base = 1)
    (hchk : checkBaseAux base phiBase dLo dHi base 0 0 = true) :
    periodOK q base phiBase (q * (dLo + dHi + phiBase)) = true := by
  obtain ⟨hbase, hall⟩ := pBase_all_of_checkBaseAux base phiBase dLo dHi hb hchk
  have hq_cop := coprime_of_mul_inv hinv
  have hp_step : ∀ k : ℕ, pBase base (k + base) = pBase base k + phiBase := fun k => by
    have hdm : (k / base) * base + k % base = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k base
    have h1 : pBase base k = (k / base) * phiBase + pBase base (k % base) := by
      conv_lhs => rw [← hdm]
      exact pBase_mul_add _ _ _ _ hbase
    have h2 : pBase base (k + base) = (k / base + 1) * phiBase + pBase base (k % base) := by
      have hk1 : k + base = (k / base + 1) * base + k % base := by
        conv_lhs => rw [← hdm]
        ring
      rw [hk1]
      exact pBase_mul_add _ _ _ _ hbase
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  unfold periodOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨hq, hb, by nlinarith⟩, fun a ha => ?_⟩
  by_cases hcop : a.Coprime q
  · right
    let k := a * inv
    have haux : ∀ rem j acc, j + rem = base →
        pBase base k + acc = pBase base (k + j) →
        checkPrefixAux q base phiBase (q * (dLo + dHi + phiBase)) a rem j acc = true := by
      intro rem
      induction rem with
      | zero =>
        intro j acc hj hacc
        have hj' : j = base := by omega
        subst hj'
        have hst := hp_step k
        simp only [checkPrefixAux, decide_eq_true_eq]
        omega
      | succ rem ih =>
        intro j acc hj hacc
        simp only [checkPrefixAux, Bool.and_eq_true, decide_eq_true_eq]
        set acc' := if (a + q * j).Coprime base then acc + 1 else acc
        have hacc' : pBase base k + acc' = pBase base (k + (j + 1)) := by
          rw [show k + (j + 1) = (k + j) + 1 by omega]
          conv_rhs => rw [pBase, sum_range_succ, ← pBase]
          dsimp [acc']
          by_cases hc : (a + q * j).Coprime base
          · have hc2 := (coprime_shift_inv hq_cop hinv rfl j).mp hc
            rw [ite_eq_left hc, ite_eq_left hc2, ← hacc, Nat.add_assoc]
          · have hc2 : ¬ (k + j).Coprime base := fun h => hc ((coprime_shift_inv hq_cop hinv rfl j).mpr h)
            rw [ite_eq_right hc, ite_eq_right hc2, hacc, Nat.add_zero]
        have hpk := hall k
        have hpkj := hall (k + (j + 1))
        rw [← hacc'] at hpkj
        simp only [Nat.mul_add, mul_one] at hpkj
        have hlo1 : phiBase * (j + 1) ≤ base * acc' + (dLo + dHi) := by
          rw [Nat.mul_add, mul_one]; omega
        have hhi1 : base * acc' ≤ phiBase * (j + 1) + (dLo + dHi) := by
          rw [Nat.mul_add, mul_one]; omega
        have hq_lo : q * (phiBase * (j + 1)) ≤ q * (base * acc' + (dLo + dHi)) :=
          Nat.mul_le_mul_left q hlo1
        have hq_hi : q * (base * acc') ≤ q * (phiBase * (j + 1) + (dLo + dHi)) :=
          Nat.mul_le_mul_left q hhi1
        have hqa : phiBase * a ≤ phiBase * q := Nat.mul_le_mul_left phiBase ha.le
        refine ⟨⟨?_, ?_⟩, ih (j + 1) acc' (by omega) hacc'⟩
        · nlinarith only [hpk.1, hpk.2, hq_lo, hq_hi, hqa]
        · nlinarith only [hpk.1, hpk.2, hq_lo, hq_hi, hqa]
    exact haux base 0 0 (Nat.zero_add base) (by simp)
  · left; exact hcop

def checkPairK (phiBase base dLo dHi q errNum j acc k0 a : ℕ) : Bool :=
  Nat.beq k0 j &&
  Nat.ble (phiBase * a + q * (base * acc + dLo)) (q * (phiBase * k0) + errNum) &&
  Nat.ble (q * (phiBase * k0 + dHi + phiBase)) (q * (base * acc) + phiBase * a + errNum)

def popCheckK (phiBase base dLo dHi q errNum j acc : ℕ) : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [] => some []
  | (k0, a) :: rest =>
    if Nat.beq k0 j then
      if checkPairK phiBase base dLo dHi q errNum j acc k0 a then
        popCheckK phiBase base dLo dHi q errNum j acc rest
      else none
    else some ((k0, a) :: rest)

def checkSortedKAux (base phiBase dLo dHi q errNum : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, ks => ks.isEmpty
  | rem + 1, j, acc, ks =>
    match popCheckK phiBase base dLo dHi q errNum j acc ks with
    | none => false
    | some ks' =>
      let acc' := if Nat.beq (Nat.gcd j base) 1 then acc + 1 else acc
      checkSortedKAux base phiBase dLo dHi q errNum rem (j + 1) acc' ks'

def checkAllCovered (q base inv : ℕ) (ks : List (ℕ × ℕ)) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) || ks.any (fun p => Nat.beq p.1 ((a * inv) % base) && Nat.beq p.2 a)

private theorem popCheckK_ok (phiBase base dLo dHi q errNum j acc : ℕ) :
    ∀ ks ks', popCheckK phiBase base dLo dHi q errNum j acc ks = some ks' →
      ∀ p ∈ ks, p ∈ ks' ∨
        (p.1 = j ∧
         phiBase * p.2 + q * (base * acc + dLo) ≤ q * (phiBase * p.1) + errNum ∧
         q * (phiBase * p.1 + dHi + phiBase) ≤ q * (base * acc) + phiBase * p.2 + errNum) := by
  intro ks
  induction ks with
  | nil => intro ks' _ _ hp; simp at hp
  | cons hd tl ih =>
    intro ks' hpop p hp
    unfold popCheckK at hpop
    by_cases hkj : Nat.beq hd.1 j = true
    · rw [ite_eq_left hkj] at hpop
      by_cases hcp : checkPairK phiBase base dLo dHi q errNum j acc hd.1 hd.2 = true
      · rw [ite_eq_left hcp] at hpop
        rcases List.mem_cons.mp hp with rfl | htl
        · right
          simp only [checkPairK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcp
          exact ⟨hcp.1.1, hcp.1.2, hcp.2⟩
        · exact ih ks' hpop p htl
      · rw [ite_eq_right hcp] at hpop; cases hpop
    · rw [ite_eq_right hkj] at hpop
      injection hpop with hks'
      subst hks'
      left; exact hp

private theorem checkSortedKAux_ok (base phiBase dLo dHi q errNum : ℕ) :
    ∀ rem j acc ks, acc = pBase base j →
      checkSortedKAux base phiBase dLo dHi q errNum rem j acc ks = true →
      ∀ p ∈ ks, p.1 < j + rem ∧
        phiBase * p.2 + q * (base * pBase base p.1 + dLo) ≤ q * (phiBase * p.1) + errNum ∧
        q * (phiBase * p.1 + dHi + phiBase) ≤ q * (base * pBase base p.1) + phiBase * p.2 + errNum := by
  intro rem
  induction rem with
  | zero =>
    intro j acc ks _ hchk p hp
    cases ks with
    | nil => simp at hp
    | cons _ _ =>
      unfold checkSortedKAux at hchk
      simp at hchk
  | succ rem ih =>
    intro j acc ks hacc hchk p hp
    unfold checkSortedKAux at hchk
    cases hpop : popCheckK phiBase base dLo dHi q errNum j acc ks with
    | none => simp [hpop] at hchk
    | some ks' =>
      rw [hpop] at hchk
      have hps : (if Nat.beq (Nat.gcd j base) 1 then acc + 1 else acc) = pBase base (j + 1) := by
        rw [hacc, pBase, pBase, sum_range_succ]
        by_cases hc : j.Coprime base
        · have hb : Nat.beq (Nat.gcd j base) 1 = true := Nat.beq_eq.mpr hc
          rw [hb]; simp [hc]
        · have hb : Nat.beq (Nat.gcd j base) 1 = false := by
            rw [Bool.eq_false_iff]; intro h; exact hc (Nat.beq_eq.mp h)
          rw [hb]; simp [hc]
      have hrec := ih (j + 1) _ ks' hps hchk
      rcases popCheckK_ok phiBase base dLo dHi q errNum j acc ks ks' hpop p hp with hin | ⟨hj, hb1, hb2⟩
      · have hr := hrec p hin
        exact ⟨by omega, hr.2.1, hr.2.2⟩
      · subst hj; rw [← hacc]
        exact ⟨by omega, hb1, hb2⟩

theorem periodOK_of_inv_sortedK (q base phiBase dLo dHi inv errNum : ℕ) (ks : List (ℕ × ℕ))
    (hq : 0 < q) (hb : 0 < base) (hinv : q * inv % base = 1)
    (herr : phiBase * q ≤ errNum)
    (hbaseChk : checkBaseAux base phiBase dLo dHi base 0 0 = true)
    (hks : checkSortedKAux base phiBase dLo dHi q errNum base 0 0 ks = true)
    (hcov : checkAllCovered q base inv ks = true) :
    periodOK q base phiBase errNum = true := by
  obtain ⟨hbase, hall⟩ := pBase_all_of_checkBaseAux base phiBase dLo dHi hb hbaseChk
  have hks_ok := checkSortedKAux_ok base phiBase dLo dHi q errNum base 0 0 ks (by simp [pBase]) hks
  have hq_cop := coprime_of_mul_inv hinv
  have hp_step : ∀ k : ℕ, pBase base (k + base) = pBase base k + phiBase := fun k => by
    have hdm : (k / base) * base + k % base = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k base
    have h1 : pBase base k = (k / base) * phiBase + pBase base (k % base) := by
      conv_lhs => rw [← hdm]
      exact pBase_mul_add _ _ _ _ hbase
    have h2 : pBase base (k + base) = (k / base + 1) * phiBase + pBase base (k % base) := by
      have hk1 : k + base = (k / base + 1) * base + k % base := by
        conv_lhs => rw [← hdm]
        ring
      rw [hk1]
      exact pBase_mul_add _ _ _ _ hbase
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  unfold periodOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨hq, hb, herr⟩, fun a ha => ?_⟩
  by_cases hcop : a.Coprime q
  · right
    unfold checkAllCovered at hcov
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
    obtain ⟨p, hp_mem, hp1, hp2⟩ := (hcov a ha).resolve_left (by simp [hcop])
    obtain ⟨_, hlo_k, hhi_k⟩ := hks_ok p hp_mem
    rw [hp1, hp2] at hlo_k hhi_k
    let k := a * inv
    have hk_dm : k / base * base + k % base = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k base
    have hPk_eq : pBase base k = (k / base) * phiBase + pBase base (k % base) := by
      conv_lhs => rw [← hk_dm]; exact pBase_mul_add _ _ _ _ hbase
    have haux : ∀ rem j acc, j + rem = base →
        pBase base k + acc = pBase base (k + j) →
        checkPrefixAux q base phiBase errNum a rem j acc = true := by
      intro rem
      induction rem with
      | zero =>
        intro j acc hj hacc
        have hj' : j = base := by omega
        subst hj'
        have hst := hp_step k
        simp only [checkPrefixAux, decide_eq_true_eq]
        omega
      | succ rem ih =>
        intro j acc hj hacc
        simp only [checkPrefixAux, Bool.and_eq_true, decide_eq_true_eq]
        set acc' := if (a + q * j).Coprime base then acc + 1 else acc
        have hacc' : pBase base k + acc' = pBase base (k + (j + 1)) := by
          rw [show k + (j + 1) = (k + j) + 1 by omega]
          conv_rhs => rw [pBase, sum_range_succ, ← pBase]
          dsimp [acc']
          by_cases hc : (a + q * j).Coprime base
          · have hc2 := (coprime_shift_inv hq_cop hinv rfl j).mp hc
            rw [ite_eq_left hc, ite_eq_left hc2, ← hacc, Nat.add_assoc]
          · have hc2 : ¬ (k + j).Coprime base := fun h => hc ((coprime_shift_inv hq_cop hinv rfl j).mpr h)
            rw [ite_eq_right hc, ite_eq_right hc2, hacc, Nat.add_zero]
        have hb1 := hall (k + (j + 1))
        have hkj_lo := hb1.1
        have hkj_hi := hb1.2
        rw [← hacc', hPk_eq] at hkj_lo hkj_hi
        have hdm1 : phiBase * (k + (j + 1)) = base * ((k / base) * phiBase) + phiBase * (k % base + (j + 1)) := by
          conv_lhs => rw [← hk_dm]
          ring
        have hdm2 : base * ((k / base) * phiBase + pBase base (k % base) + acc') =
            base * ((k / base) * phiBase) + base * pBase base (k % base) + base * acc' := by ring
        rw [hdm1, hdm2] at hkj_lo hkj_hi
        have hk_mod : k % base = a * inv % base := rfl
        rw [hk_mod] at hkj_lo hkj_hi
        simp only [Nat.mul_add] at hkj_lo hkj_hi
        have hrel1 : phiBase * (j + 1) + phiBase * (a * inv % base) ≤
            base * acc' + base * pBase base (a * inv % base) + dLo := by
          rw [Nat.mul_add]; omega
        have hrel2 : base * acc' + base * pBase base (a * inv % base) ≤
            phiBase * (j + 1) + dHi + phiBase * (a * inv % base) := by
          rw [Nat.mul_add]; omega
        have hm1 : q * (phiBase * (j + 1) + phiBase * (a * inv % base)) ≤
            q * (base * acc' + base * pBase base (a * inv % base) + dLo) :=
          Nat.mul_le_mul_left q hrel1
        have hm2 : q * (base * acc' + base * pBase base (a * inv % base)) ≤
            q * (phiBase * (j + 1) + dHi + phiBase * (a * inv % base)) :=
          Nat.mul_le_mul_left q hrel2
        refine ⟨⟨?_, ?_⟩, ih (j + 1) acc' (by omega) hacc'⟩
        · have hs : phiBase * (a + q * (j + 1)) +
              (q * (phiBase * (a * inv % base)) + q * (base * pBase base (a * inv % base) + dLo)) ≤
              acc' * (q * base) + errNum +
              (q * (phiBase * (a * inv % base)) + q * (base * pBase base (a * inv % base) + dLo)) := by
            have h1 := Nat.add_le_add hlo_k hm1
            have e1 : phiBase * (a + q * (j + 1)) +
                (q * (phiBase * (a * inv % base)) + q * (base * pBase base (a * inv % base) + dLo)) =
                (phiBase * a + q * (base * pBase base (a * inv % base) + dLo)) +
                q * (phiBase * (j + 1) + phiBase * (a * inv % base)) := by ring
            have e2 : acc' * (q * base) + errNum +
                (q * (phiBase * (a * inv % base)) + q * (base * pBase base (a * inv % base) + dLo)) =
                (q * (phiBase * (a * inv % base)) + errNum) +
                q * (base * acc' + base * pBase base (a * inv % base) + dLo) := by ring
            rw [e1, e2]; exact h1
          exact Nat.le_of_add_le_add_right hs
        · have hs : acc' * (q * base) +
              (q * (phiBase * (a * inv % base) + dHi + phiBase) + q * (base * pBase base (a * inv % base))) ≤
              phiBase * (a + q * j) + errNum +
              (q * (phiBase * (a * inv % base) + dHi + phiBase) + q * (base * pBase base (a * inv % base))) := by
            have h2 := Nat.add_le_add hhi_k hm2
            have e1 : acc' * (q * base) +
                (q * (phiBase * (a * inv % base) + dHi + phiBase) + q * (base * pBase base (a * inv % base))) =
                q * (phiBase * (a * inv % base) + dHi + phiBase) +
                q * (base * acc' + base * pBase base (a * inv % base)) := by ring
            have e2 : phiBase * (a + q * j) + errNum +
                (q * (phiBase * (a * inv % base) + dHi + phiBase) + q * (base * pBase base (a * inv % base))) =
                (q * (base * pBase base (a * inv % base)) + phiBase * a + errNum) +
                q * (phiBase * (j + 1) + dHi + phiBase * (a * inv % base)) := by ring
            rw [e1, e2]; exact h2
          exact Nat.le_of_add_le_add_right hs
    exact haux base 0 0 (Nat.zero_add base) (by simp)
  · left; exact hcop

end Bmor10797aCore.SparsePeriod
end
noncomputable section
namespace Bmor10797aCore.SparseScan
open Finset Bmor10797aCore.Density Bmor10797aCore.EndpointRank

theorem errorBound_step {q w p : ℕ} {ρ E : ℝ} (hq : 1 < q) (hp : p.Prime)
    (cw : p.Coprime w) (cq : p.Coprime q) (hρ0 : 0 ≤ ρ) (hρE : ρ ≤ E)
    (hE : ErrorBound q w ρ E) :
    ErrorBound q (w * p) (ρ * ((p - 1 : ℝ) / p)) (2 * E) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : 0 < q := by omega
  intro a ha hc t ht
  have : NeZero q := ⟨hq0.ne'⟩
  let u := (ZMod.unitOfCoprime p cq)⁻¹ * ZMod.unitOfCoprime a hc
  let b := (u : ZMod q).val
  have hb_lt : b < q := ZMod.val_lt _
  have hb_cop : b.Coprime q := ZMod.val_coe_unit_coprime u
  have hab : (p * b) % q = a := by
    change (p * (u : ZMod q).val) % q = a
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    have eu : (p : ZMod q) * (u : ZMod q) = (a : ZMod q) := by
      rw [← ZMod.coe_unitOfCoprime p cq, ← ZMod.coe_unitOfCoprime a hc, ← Units.val_mul]
      simp [u]
    rw [eu, ZMod.val_natCast_of_lt ha]
  have hsplit := splitCount hp cw cq hb_lt hab (by linarith : 0 ≤ t)
  have hsplit_r : (count q (w * p) a t : ℝ) = (count q w a t : ℝ) - (count q w b (t / p) : ℝ) := by
    have : (count q w a t : ℝ) = (count q (w * p) a t : ℝ) + (count q w b (t / p) : ℝ) := by
      exact_mod_cast hsplit
    linarith
  rw [hsplit_r]
  have hrw : ρ * ((p - 1 : ℝ) / p) * t = ρ * t - ρ * (t / p) := by field_simp [hp_pos.ne']
  rw [hrw]
  have e1 : |(count q w a t : ℝ) - ρ * t| ≤ E := hE a ha hc t ht
  have e2 : |(count q w b (t / p) : ℝ) - ρ * (t / p)| ≤ E := by
    by_cases htp : 1 ≤ t / p
    · exact hE b hb_lt hb_cop (t / p) htp
    · push Not at htp
      rw [zero_of_lt_one q w b htp, Nat.cast_zero, zero_sub, abs_neg]
      have htp0 : 0 ≤ t / p := div_nonneg (by linarith) hp_pos.le
      rw [abs_of_nonneg (mul_nonneg hρ0 htp0)]
      nlinarith only [hρ0, hρE, htp]
  calc |((count q w a t : ℝ) - (count q w b (t / p) : ℝ)) - (ρ * t - ρ * (t / p))|
      = |((count q w a t : ℝ) - ρ * t) - ((count q w b (t / p) : ℝ) - ρ * (t / p))| := by ring_nf
    _ ≤ |(count q w a t : ℝ) - ρ * t| + |(count q w b (t / p) : ℝ) - ρ * (t / p)| := abs_sub _ _
    _ ≤ E + E := add_le_add e1 e2
    _ = 2 * E := by ring

theorem errorBound_list {q : ℕ} (hq : 1 < q) :
    ∀ (ps : List ℕ) (w : ℕ) {ρ E : ℝ},
      (∀ p ∈ ps, p.Prime ∧ p.Coprime q) →
      (∀ p ∈ ps, p.Coprime w) →
      ps.Pairwise Nat.Coprime →
      0 ≤ ρ → ρ ≤ E → ErrorBound q w ρ E →
      ErrorBound q (w * ps.prod) (ρ * (ps.map (fun p : ℕ => ((p - 1 : ℝ) / p))).prod)
        (((2 ^ ps.length : ℕ) : ℝ) * E)
  | [], w, ρ, E, _, _, _, _, _, hE => by simpa using hE
  | p :: ps, w, ρ, E, hps, hw, hpair, hρ0, hρE, hE => by
    obtain ⟨hp_prime, hp_q⟩ := hps p (List.mem_cons_self)
    have hp_w : p.Coprime w := hw p (List.mem_cons_self)
    have hp_pair := List.pairwise_cons.mp hpair
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    have hfac0 : 0 ≤ ((p : ℝ) - 1) / p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
      exact div_nonneg (by linarith) hp_pos.le
    have hfac1 : ((p : ℝ) - 1) / p ≤ 1 := by
      rw [div_le_one hp_pos]; linarith
    have hρ0' : 0 ≤ ρ * (((p : ℝ) - 1) / p) := mul_nonneg hρ0 hfac0
    have hρE' : ρ * (((p : ℝ) - 1) / p) ≤ 2 * E := by
      calc ρ * (((p : ℝ) - 1) / p) ≤ ρ * 1 := mul_le_mul_of_nonneg_left hfac1 hρ0
        _ = ρ := mul_one ρ
        _ ≤ E := hρE
        _ ≤ 2 * E := by linarith [hρ0.trans hρE]
    have hE' := errorBound_step hq hp_prime hp_w hp_q hρ0 hρE hE
    have hrec := errorBound_list hq ps (w * p)
      (fun r hr => hps r (List.mem_cons_of_mem p hr))
      (fun r hr => Nat.coprime_mul_iff_right.mpr ⟨hw r (List.mem_cons_of_mem p hr), (hp_pair.1 r hr).symm⟩)
      hp_pair.2 hρ0' hρE' hE'
    have h1 : w * (p :: ps).prod = w * p * ps.prod := by simp [List.prod_cons, mul_assoc]
    have h2 : ρ * ((p :: ps).map (fun p : ℕ => ((p - 1 : ℝ) / p))).prod =
        ρ * (((p : ℝ) - 1) / p) * (ps.map (fun p : ℕ => ((p - 1 : ℝ) / p))).prod := by
      simp [List.map_cons, List.prod_cons, mul_assoc]
    have h3 : (((2 ^ (p :: ps).length : ℕ) : ℝ) * E) = (((2 ^ ps.length : ℕ) : ℝ) * (2 * E)) := by
      simp only [List.length_cons, pow_succ]; push_cast; ring
    rw [h1, h2, h3]
    exact hrec

end Bmor10797aCore.SparseScan
end
noncomputable section
namespace Bmor10797aCore.LogAbel
open Finset

def count (f : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊t⌋₊, f k

private theorem piece_bound {c ρ E w v : ℝ} (hw : 0 < w) (hwv : w ≤ v)
    (hE : ∀ t ∈ Set.Icc w v, |c - ρ * t| ≤ E) :
    |c * Real.log (v / w) - ρ * (v - w)| ≤ E * Real.log (v / w) := by
  rcases eq_or_lt_of_le hwv with rfl | hlt
  · simp [div_self hw.ne']
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE w ⟨le_rfl, hwv⟩)
  have huIcc0 : ∀ t ∈ Set.uIcc w v, t ≠ 0 := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2, hw]
  have hint1 : IntervalIntegrable (fun t : ℝ => c * t⁻¹ - ρ) MeasureTheory.volume w v := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((continuousAt_const.mul (continuousAt_inv₀ (huIcc0 t ht))).sub continuousAt_const).continuousWithinAt
  have hint2 : IntervalIntegrable (fun t : ℝ => E * t⁻¹) MeasureTheory.volume w v := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (continuousAt_const.mul (continuousAt_inv₀ (huIcc0 t ht))).continuousWithinAt
  have hint_inv : IntervalIntegrable (fun t : ℝ => c * t⁻¹) MeasureTheory.volume w v := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (continuousAt_const.mul (continuousAt_inv₀ (huIcc0 t ht))).continuousWithinAt
  have heq1 : (∫ t in w..v, (c * t⁻¹ - ρ)) = c * Real.log (v / w) - ρ * (v - w) := by
    rw [intervalIntegral.integral_sub hint_inv intervalIntegrable_const]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_inv_of_pos hw (hw.trans hlt)]
    simp [smul_eq_mul]; ring
  have heq2 : (∫ t in w..v, E * t⁻¹) = E * Real.log (v / w) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hw (hw.trans hlt)]
  rw [← heq1, ← heq2]
  refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans
    (intervalIntegral.integral_mono_on hlt.le hint1.abs hint2 fun t ht => ?_)
  have ht_pos : 0 < t := hw.trans_le ht.1
  have ht_bd := hE t ht
  rw [show c * t⁻¹ - ρ = (c - ρ * t) / t by field_simp [ht_pos.ne'],
    show E * t⁻¹ = E / t by ring, abs_div, abs_of_pos ht_pos]
  exact div_le_div_of_nonneg_right ht_bd ht_pos.le

private theorem ico_close_le {c ρ E w v : ℝ} (hlt : w < v)
    (hE : ∀ t ∈ Set.Ico w v, |c - ρ * t| ≤ E) :
    ∀ t ∈ Set.Icc w v, |c - ρ * t| ≤ E := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with ht_eq | htlt
  · rw [ht_eq]
    apply le_of_forall_pos_lt_add
    intro ε hε
    let δ := min ((v - w) / 2) (ε / (|ρ| + 1))
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
    have hmem : v - δ ∈ Set.Ico w v := ⟨by linarith [min_le_left ((v - w) / 2) (ε / (|ρ| + 1))], by linarith⟩
    have h1 := hE (v - δ) hmem
    have h2 : |c - ρ * v| ≤ |c - ρ * (v - δ)| + |ρ| * δ := by
      have : c - ρ * v = (c - ρ * (v - δ)) + (-ρ * δ) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, mul_comm |ρ| δ, mul_comm δ |ρ|]
      have : |δ| = δ := abs_of_pos hδ0
      rw [this]
    have h3 : |ρ| * δ < ε := by
      have hd : δ ≤ ε / (|ρ| + 1) := min_le_right _ _
      have hp1 : (0 : ℝ) < |ρ| + 1 := by positivity
      calc |ρ| * δ ≤ |ρ| * (ε / (|ρ| + 1)) := mul_le_mul_of_nonneg_left hd (abs_nonneg ρ)
        _ < (|ρ| + 1) * (ε / (|ρ| + 1)) := by nlinarith [div_pos hε hp1]
        _ = ε := mul_div_cancel₀ ε hp1.ne'
    linarith
  · exact hE t ⟨ht.1, htlt⟩

private theorem weighted_aux (f : ℕ → ℝ) (L ρ E : ℝ) :
    ∀ (k : ℕ) (b u : ℝ), 0 < b → b ≤ u → ⌊u⌋₊ = ⌊b⌋₊ + k →
      (∀ t ∈ Set.Icc b u, |count f t - ρ * t| ≤ E) →
      |(∑ j ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log j) * f j) + (L + Real.log b) * (count f b - ρ * b) -
          ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1)) -
          (L + Real.log u) * (count f u - ρ * u)| ≤ E * Real.log (u / b) := by
  intro k
  induction k with
  | zero =>
    intro b u hb hbu heq hE
    rw [add_zero] at heq
    rw [heq, Ioc_self, sum_empty, zero_add]
    have hSb : count f u = count f b := by
      unfold count
      rw [heq]
    rw [hSb]
    have halg : (L + Real.log b) * (count f b - ρ * b) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1)) -
        (L + Real.log u) * (count f b - ρ * u) =
        -(count f b * Real.log (u / b) - ρ * (u - b)) := by
      rw [Real.log_div (hb.trans_le hbu).ne' hb.ne']; ring
    rw [halg, abs_neg]
    refine piece_bound hb hbu fun t ht => ?_
    have hfl : ⌊t⌋₊ = ⌊b⌋₊ := by
      apply le_antisymm
      · rw [← heq]; exact Nat.floor_mono ht.2
      · exact Nat.floor_mono ht.1
    have hc : count f t = count f b := by unfold count; rw [hfl]
    rw [← hc]
    exact hE t ht
  | succ k ih =>
    intro b u hb hbu heq hE
    let m : ℝ := ((⌊b⌋₊ + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have hbm : b < m := by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one b
    have hmu : m ≤ u := by
      dsimp [m]
      have h1 : ⌊b⌋₊ + 1 ≤ ⌊u⌋₊ := by omega
      exact (Nat.le_floor_iff (hb.le.trans hbu)).mp h1
    have hflm : ⌊m⌋₊ = ⌊b⌋₊ + 1 := by dsimp [m]; rw [Nat.floor_natCast]
    have hpieces : Ioc ⌊b⌋₊ ⌊u⌋₊ = insert (⌊b⌋₊ + 1) (Ioc (⌊b⌋₊ + 1) ⌊u⌋₊) := by
      ext j; simp only [mem_Ioc, mem_insert]; omega
    have hnotin : ⌊b⌋₊ + 1 ∉ Ioc (⌊b⌋₊ + 1) ⌊u⌋₊ := by simp
    have hstep_b : |count f b * Real.log (m / b) - ρ * (m - b)| ≤ E * Real.log (m / b) := by
      refine piece_bound hb hbm.le (ico_close_le hbm fun t ht => ?_)
      have hfl : ⌊t⌋₊ = ⌊b⌋₊ := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.floor_lt (hb.le.trans ht.1)).mpr (by simpa [m] using ht.2))
        · exact Nat.floor_mono ht.1
      have hc : count f t = count f b := by unfold count; rw [hfl]
      rw [← hc]
      exact hE t ⟨ht.1, ht.2.le.trans hmu⟩
    have hf_next : f (⌊b⌋₊ + 1) = count f m - count f b := by
      unfold count
      rw [hflm, show ⌊b⌋₊ + 1 = ⌊b⌋₊ + 1 by rfl, sum_Icc_succ_top (Nat.zero_le _)]
      ring
    have halg1 : (L + Real.log (⌊b⌋₊ + 1 : ℕ)) * f (⌊b⌋₊ + 1) + (L + Real.log b) * (count f b - ρ * b) -
        ρ * (m * (L + Real.log m - 1) - b * (L + Real.log b - 1)) -
        (L + Real.log m) * (count f m - ρ * m) =
        -(count f b * Real.log (m / b) - ρ * (m - b)) := by
      have hm_eq : ((⌊b⌋₊ + 1 : ℕ) : ℝ) = m := rfl
      rw [hf_next, hm_eq, Real.log_div hm_pos.ne' hb.ne']; ring
    have hih := ih m u hm_pos hmu (by rw [hflm]; omega) fun t ht => hE t ⟨hbm.le.trans ht.1, ht.2⟩
    rw [hflm] at hih
    have hsum : (∑ j ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log j) * f j) =
        (L + Real.log (⌊b⌋₊ + 1 : ℕ)) * f (⌊b⌋₊ + 1) + ∑ j ∈ Ioc (⌊b⌋₊ + 1) ⌊u⌋₊, (L + Real.log j) * f j := by
      rw [hpieces, sum_insert hnotin]
    have hcomb : (∑ j ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log j) * f j) + (L + Real.log b) * (count f b - ρ * b) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1)) -
        (L + Real.log u) * (count f u - ρ * u) =
        ((L + Real.log (⌊b⌋₊ + 1 : ℕ)) * f (⌊b⌋₊ + 1) + (L + Real.log b) * (count f b - ρ * b) -
          ρ * (m * (L + Real.log m - 1) - b * (L + Real.log b - 1)) -
          (L + Real.log m) * (count f m - ρ * m)) +
        ((∑ j ∈ Ioc (⌊b⌋₊ + 1) ⌊u⌋₊, (L + Real.log j) * f j) + (L + Real.log m) * (count f m - ρ * m) -
          ρ * (u * (L + Real.log u - 1) - m * (L + Real.log m - 1)) -
          (L + Real.log u) * (count f u - ρ * u)) := by
      rw [hsum]; ring
    rw [hcomb, halg1]
    have hlog_add : Real.log (m / b) + Real.log (u / m) = Real.log (u / b) := by
      rw [Real.log_div hm_pos.ne' hb.ne', Real.log_div (hb.trans hbm |>.trans_le hmu).ne' hm_pos.ne',
        Real.log_div (hb.trans hbm |>.trans_le hmu).ne' hb.ne']; ring
    calc |-(count f b * Real.log (m / b) - ρ * (m - b)) + _|
        ≤ |-(count f b * Real.log (m / b) - ρ * (m - b))| + |_| := abs_add_le _ _
      _ ≤ E * Real.log (m / b) + E * Real.log (u / m) := add_le_add (by rwa [abs_neg]) hih
      _ = E * Real.log (u / b) := by rw [← mul_add, hlog_add]

theorem weighted (f : ℕ → ℝ) {b u : ℝ} (hb : 0 < b) (hu : b ≤ u) {L : ℝ} (hL : 0 ≤ L + Real.log u)
    {ρ E : ℝ} (hE : ∀ t ∈ Set.Icc b u, |count f t - ρ * t| ≤ E) :
    |(∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * f k) + (L + Real.log b) * (count f b - ρ * b) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤
      E * (L + Real.log u + Real.log (u / b)) := by
  have hk : ∃ k : ℕ, ⌊u⌋₊ = ⌊b⌋₊ + k := ⟨⌊u⌋₊ - ⌊b⌋₊, by have := Nat.floor_mono hu; omega⟩
  obtain ⟨k, hk⟩ := hk
  have h1 := weighted_aux f L ρ E k b u hb hu hk hE
  have huE : |(L + Real.log u) * (count f u - ρ * u)| ≤ (L + Real.log u) * E := by
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (hE u ⟨hu, le_rfl⟩) hL
  have hsum : (∑ j ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log j) * f j) + (L + Real.log b) * (count f b - ρ * b) -
      ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1)) =
      ((∑ j ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log j) * f j) + (L + Real.log b) * (count f b - ρ * b) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1)) -
        (L + Real.log u) * (count f u - ρ * u)) +
      (L + Real.log u) * (count f u - ρ * u) := by ring
  rw [hsum]
  calc |_ + (L + Real.log u) * (count f u - ρ * u)|
      ≤ |_| + |(L + Real.log u) * (count f u - ρ * u)| := abs_add_le _ _
    _ ≤ E * Real.log (u / b) + (L + Real.log u) * E := add_le_add h1 huE
    _ = E * (L + Real.log u + Real.log (u / b)) := by ring

end Bmor10797aCore.LogAbel
end
