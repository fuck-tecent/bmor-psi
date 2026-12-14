import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.BridgeAndCheckA

-- ============================================================================
-- 1. SwarG3: Generalized SWAR-G for all 14 projection moduli (b<=300 for q=29)
-- ============================================================================
namespace PrimeAP.SwarG3
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.SwarG

abbrev ProjMod3 (p : ℕ) : Prop :=
  p = 9 ∨ p = 10 ∨ p = 14 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
  p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47

def foldMod : ℕ → ℕ
  | 3 => 9
  | 5 => 10
  | 7 => 14
  | q => q

def foldMult : ℕ → ℕ
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | _ => 1

theorem foldMod_good {q : ℕ} (hm : PrimeAP.Good q) : ProjMod3 (foldMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem foldMod_eq {q : ℕ} (hm : PrimeAP.Good q) : foldMod q = foldMult q * q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def maxCycles3 (p : ℕ) : ℕ := if p = 29 then 300 else 256

def km4 : ℕ → ℕ
  | 9 => 0xff
  | 10 => 0xff
  | 14 => 0xff
  | 11 => 0xff
  | 13 => 0xff
  | 17 => 0xffff
  | 19 => 0xffff
  | 23 => 0xffff
  | 29 => 0xffffff
  | 31 => 0xffffff
  | 37 => 0xffffffff
  | 41 => 0xffffffff
  | 43 => 0xffffffff
  | 47 => 0xffffffff
  | _ => 0
def mm4 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0x0
  | 19 => 0x0
  | 23 => 0x0
  | 29 => 0x0
  | 31 => 0x0
  | 37 => 0x0
  | 41 => 0xff00000000
  | 43 => 0xff00000000
  | 47 => 0xff00000000
  | _ => 0
def km2 : ℕ → ℕ
  | 9 => 0xff
  | 10 => 0xff
  | 14 => 0xff
  | 11 => 0xff
  | 13 => 0xff
  | 17 => 0xffff
  | 19 => 0xffff
  | 23 => 0xffff
  | 29 => 0xffff
  | 31 => 0xffff
  | 37 => 0xffff
  | 41 => 0xff000000000000000000000000000000000000000000000000000000000000ffff
  | 43 => 0xff000000000000000000000000000000000000000000000000000000000000ffff
  | 47 => 0xff000000000000000000000000000000000000000000000000000000000000ffff
  | _ => 0
def mm2 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0x0
  | 19 => 0x0
  | 23 => 0x0
  | 29 => 0xff0000
  | 31 => 0xff0000
  | 37 => 0xffff0000
  | 41 => 0xffff0000
  | 43 => 0xffff0000
  | 47 => 0xffff0000
  | _ => 0
def km1 : ℕ → ℕ
  | 9 => 0xff
  | 10 => 0xff
  | 14 => 0xff
  | 11 => 0xff
  | 13 => 0xff
  | 17 => 0xff
  | 19 => 0xff
  | 23 => 0xff
  | 29 => 0xff000000000000000000000000000000ff
  | 31 => 0xff000000000000000000000000000000ff
  | 37 => 0xff000000000000000000000000000000ff
  | 41 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 43 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 47 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | _ => 0
def mm1 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0xff00
  | 19 => 0xff00
  | 23 => 0xff00
  | 29 => 0xff00
  | 31 => 0xff00
  | 37 => 0xff000000000000000000000000000000ff00
  | 41 => 0xff000000000000000000000000000000ff00
  | 43 => 0xff000000000000000000000000000000ff00
  | 47 => 0xff000000000000000000000000000000ff00
  | _ => 0

def step3 (s km mm x : ℕ) :=
  IntegerMachine.force x fun x => (x &&& km) ||| ((x &&& mm) <<< s)

def scatter3 (p ak am bk bm ck cm x : ℕ) :=
  let z := if 4 < p / 8 then step3 224 ak am x else x
  let y := if 2 < p / 8 then step3 112 bk bm z else z
  if 1 < p / 8 then step3 56 ck cm y else y

private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) := IntegerMachine.force x f
private def groupWord3 (p w b hits out x r : ℕ) :=
  (repeatBits p b ((x >>> r) &&& hits) >>> (w - p)) &&& out

def emit3 (p ak am bk bm ck cm : ℕ) (load : ℕ → ℕ) (r : ℕ) :=
  scatter3 p ak am bk bm ck cm (load r) <<< (8 * (r + 1))

def raw3 (p w b n op pat x : ℕ) :=
  forceNat (op * km4 p) fun ak => forceNat (op * mm4 p) fun am =>
  forceNat (op * km2 p) fun bk => forceNat (op * mm2 p) fun bm =>
  forceNat (op * km1 p) fun ck => forceNat (op * mm1 p) fun cm =>
  gather (emit3 p ak am bk bm ck cm (fun r => GroupCounts.collect p b n r (p / 8) pat x)) 8 +
    residueTail p w b op pat x (p - 8 * (p / 8))

def ready3 (p w b _n op pat x : ℕ) :=
  forceNat x fun x => forceNat op fun op => forceNat pat fun pat =>
  forceNat (op * km4 p) fun ak => forceNat (op * mm4 p) fun am =>
  forceNat (op * km2 p) fun bk => forceNat (op * mm2 p) fun bm =>
  forceNat (op * km1 p) fun ck => forceNat (op * mm1 p) fun cm =>
  forceNat (pat * ones 8 (p / 8)) fun hits => forceNat (op * ((1 <<< (8 * (p / 8))) - 1)) fun finish =>
  gather (emit3 p ak am bk bm ck cm (groupWord3 p w b hits finish x)) 8 +
    residueTail p w b op pat x (p - 8 * (p / 8))

private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x :=
  IntegerMachine.force_eq x f

private theorem conv3 (q l n : ℕ) (f : ℕ → Bool) (hp : 0 < q) :
    packed q l (fun i => indicator (f i)) * ones q n =
      packed q (l + n) (fun k => (support f l n k).card) := by
  rw [ones_eq _ _ hp, word_mul_eq_conv]
  apply pack_congr; intro k _
  rw [support, Finset.card_filter]
  apply sum_congr rfl; intro z _
  by_cases a : z.1 < l <;> by_cases b : z.2 < n <;> cases h : f z.1 <;> simp [a, b, h, indicator]

private theorem support_le3 (f : ℕ → Bool) (l n k : ℕ) : (support f l n k).card ≤ n := by
  have h : (support f l n k).card ≤ (range n).card := by
    apply card_le_card_of_injOn (fun z => z.2)
    · intro z hz; exact mem_range.mpr (mem_filter.mp hz).2.2.1
    · intro x hx y hy eqn
      have l := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hx).1
      have r := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hy).1
      change x.2 = y.2 at eqn
      exact Prod.ext (by omega) eqn
  simpa using h

private theorem middle3 (f : ℕ → Bool) {b n i : ℕ} (bp : 0 < b) (hi : i < n) :
    (support f (n * b) b (b * i + (b - 1))).card = ((range b).filter (fun j => f (b * i + j) = true)).card := by
  have size : b * i + b ≤ n * b := by
    have up := Nat.mul_le_mul_left b (show i + 1 ≤ n by omega)
    simpa only [Nat.mul_succ, Nat.mul_comm b n] using up
  apply card_bij (fun p _ => p.1 - b * i)
  · intro p hp
    obtain ⟨mem, _, right, hf⟩ := mem_filter.mp hp
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
    have eqn : b * i + (p.1 - b * i) = p.1 := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [eqn]; exact hf⟩
  · intro p hp t ht eqn
    have pe := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp).1
    have te := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp ht).1
    have rp := (mem_filter.mp hp).2.2.1
    have rt := (mem_filter.mp ht).2.2.1
    exact Prod.ext (by omega) (by omega)
  · intro j hj
    obtain ⟨hj, hf⟩ := mem_filter.mp hj
    have lt := mem_range.mp hj
    refine ⟨(b * i + j, b - 1 - j), mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_, ?_, hf⟩, ?_⟩ <;> omega

private theorem project_eq3 {p b n r : ℕ} (qbig : 9 ≤ p) (bp : 0 < b) (bc : b < 2 ^ p) (hr : r < p)
    (f : ℕ → ℕ) (fit : Fits (p * b) n f) (ok : ∀ i < n, window p b r (f i) < 256) :
    BinWindows.project p (p * b) b (ones (p * b) n) (ones p (n * b)) r (packed (p * b) n f) =
      packed (p * b) n (fun i => window p b r (f i)) := by
  have qp : 0 < p := by omega
  have wp : 0 < p * b := Nat.mul_pos qp bp
  have wide : 8 ≤ p * b := by have := Nat.le_mul_of_pos_right p bp; omega
  let F := bitAt p b r f
  let C := fun k => (support F (n * b) b k).card
  have cf : Fits p (n * b + b) C := fun i _ => (support_le3 F _ _ i).trans_lt bc
  have vf : Fits (p * b) n (fun i => window p b r (f i)) := fun i hi =>
    (ok i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) wide)
  have m (i : ℕ) (hi : i < n) : C (b * i + (b - 1)) = window p b r (f i) := by
    rw [show C (b * i + (b - 1)) = _ from middle3 F bp hi]
    unfold window
    apply congrArg Finset.card
    apply filter_congr
    intro j hj
    have lj := mem_range.mp hj
    have d : (b * i + j) / b = i := by rw [Nat.add_comm, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt lj, Nat.zero_add]
    have z : Nat.mod (b * i + j) b = j := (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt lj)
    simp only [F, bitAt, d, z]
  have marker : wideMask (ones (p * b) n) 8 = packed (p * b) n (fun _ => 255) := by
    rw [wideMask_eq, constant_eq _ _ _ wp]; rfl
  rw [BinWindows.project, BinWindows.select_eq qp bp hr f fit, repeat_eq p b _ qp, conv3 p (n * b) b _ qp, marker]
  change ((packed p (n * b + b) C >>> (p * b - p)) &&& _) = _
  have mf : Fits (p * b) n (fun _ => 255) := fun _ _ => (by decide : 255 < 2 ^ 8).trans_le
    (Nat.pow_le_pow_right (by decide) wide)
  apply word_eq_of_testBit wp _ vf
  · intro i hi k hk
    rw [Nat.testBit_and, word_testBit _ mf hi hk]
    by_cases small : k < 8
    · have bit255 : (255 : ℕ).testBit k = true := by interval_cases k <;> decide
      have addr : p * b * i + k + (p * b - p) = p * (b * i + (b - 1)) + k := by
        have h2 : p * b - p = p * (b - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [h2]; ring
      have hkp : k < p := by omega
      have hib : b * i + (b - 1) < n * b + b := by
        have hbi : b * i ≤ (n - 1) * b := by rw [Nat.mul_comm b i]; exact Nat.mul_le_mul_right b (by omega)
        have hnb : (n - 1) * b + b = n * b := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left b (by omega))]
        omega
      rw [bit255, Bool.and_true, Nat.testBit_shiftRight, Nat.add_comm (p * b - p), addr,
        word_testBit C cf hib hkp, m i hi]
    · have bit255 : (255 : ℕ).testBit k = false :=
        Nat.testBit_lt_two_pow ((by decide : 255 < 2 ^ 8).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)))
      have z : (window p b r (f i)).testBit k = false :=
        Nat.testBit_lt_two_pow ((ok i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)))
      rw [bit255, Bool.and_false, z]
  · intro t ht
    rw [Nat.testBit_and, high_bit _ mf ht, Bool.and_false]

private theorem dist_shl (x y s : ℕ) : (x ||| y) <<< s = (x <<< s) ||| (y <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem step3_or (s km mm x y : ℕ) : step3 s km mm (x ||| y) = step3 s km mm x ||| step3 s km mm y := by
  simp only [step3, IntegerMachine.force_eq]
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, dist_shl]
  ac_rfl

private theorem scatter3_or (p ak am bk bm ck cm x y : ℕ) :
    scatter3 p ak am bk bm ck cm (x ||| y) = scatter3 p ak am bk bm ck cm x ||| scatter3 p ak am bk bm ck cm y := by
  unfold scatter3; split_ifs <;> simp only [step3_or]

private theorem append_bits3 {s : ℕ} (lo hi : ℕ) (fit : lo < 2 ^ s) : lo + (hi <<< s) = lo ||| (hi <<< s) := by
  rw [show lo + (hi <<< s) = 2 ^ s * hi + lo by rw [Nat.shiftLeft_eq]; ring]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_two_pow_mul_add _ fit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases small : j < s
  · simp [small, show ¬s ≤ j by omega]
  · have z : lo.testBit j = false :=
      Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s ≤ j)))
    simp [small, z, show s ≤ j by omega]

private theorem append_byte3 (w k : ℕ) (v : ℕ → ℕ) (fit : Fits w k v) :
    packed w (k + 1) v = packed w k v ||| (v k <<< (w * k)) := by
  apply Eq.trans _ (append_bits3 (packed w k v) (v k) (packed_lt _ _ _ fit))
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem unit_byte3 {p : ℕ} (hm : ProjMod3 p) : ∀ j : Fin (p / 8), ∀ a : Fin 256,
    scatter3 p (km4 p) (mm4 p) (km2 p) (mm2 p) (km1 p) (mm1 p) (a.val <<< (8 * j.val)) = a.val <<< (64 * j.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scatter3_zero (p ak am bk bm ck cm : ℕ) : scatter3 p ak am bk bm ck cm 0 = 0 := by
  unfold scatter3 step3; simp only [IntegerMachine.force_eq]; split_ifs <;> simp

theorem scatter3_bytes {p : ℕ} (hm : ProjMod3 p) (k : ℕ) (hk : k ≤ p / 8)
    (f : ℕ → ℕ) (hf : Fits 8 k f) :
    scatter3 p (km4 p) (mm4 p) (km2 p) (mm2 p) (km1 p) (mm1 p) (packed 8 k f) = packed 64 k f := by
  induction k with
  | zero => simp [packed, word, scatter3_zero]
  | succ k ih =>
    have smaller : Fits 8 k f := fun i hi => hf i (by omega)
    rw [append_byte3 8 k f smaller, scatter3_or, ih (by omega) smaller,
      append_byte3 64 k f (fun i hi => (smaller i hi).trans_le (by decide : 2 ^ 8 ≤ 2 ^ 64))]
    exact congrArg (fun z => packed 64 k f ||| z) (unit_byte3 hm ⟨k, by omega⟩ ⟨f k, hf k (by omega)⟩)

private theorem step3_lt {w s km mm x : ℕ} (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w) :
    step3 s km mm x < 2 ^ w := by
  rw [step3, IntegerMachine.force_eq]
  exact Nat.or_lt_two_pow (Nat.and_le_right.trans_lt hkm)
    (by rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm)

private theorem step3_fields {w n s km mm : ℕ} (wp : 0 < w)
    (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w) (f : ℕ → ℕ) (fit : Fits w n f) :
    step3 s (ones w n * km) (ones w n * mm) (packed w n f) =
      packed w n (fun i => step3 s km mm (f i)) := by
  have hmml : mm < 2 ^ w := (Nat.le_mul_of_pos_right mm (Nat.two_pow_pos s)).trans_lt hmm
  have fk : Fits w n (fun i => f i &&& km) := fun _ _ => Nat.and_le_right.trans_lt hkm
  have fs : Fits w n (fun i => (f i &&& mm) <<< s) := fun _ _ => by
    dsimp only; rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm
  have ek : packed w n f &&& (ones w n * km) = packed w n (fun i => f i &&& km) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hkm)]
  have em : (packed w n f &&& (ones w n * mm)) <<< s = packed w n (fun i => (f i &&& mm) <<< s) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hmml), Nat.shiftLeft_eq, pack_scale]
    exact pack_congr _ _ (fun _ _ => (Nat.shiftLeft_eq ..).symm)
  rw [step3, IntegerMachine.force_eq, ek, em, packed_or wp fk fs]; simp only [step3, IntegerMachine.force_eq]

theorem scatter3_fields {p w n : ℕ} (hm : ProjMod3 p) (shape : 8 * p ≤ w)
    (f : ℕ → ℕ) (fit : Fits (8 * (p / 8)) n f) :
    scatter3 p (ones w n * km4 p) (ones w n * mm4 p) (ones w n * km2 p) (ones w n * mm2 p)
      (ones w n * km1 p) (ones w n * mm1 p) (packed w n f) =
      packed w n (fun i => scatter3 p (km4 p) (mm4 p) (km2 p) (mm2 p) (km1 p) (mm1 p) (f i)) := by
  have bounds : km4 p < 2 ^ (8 * p) ∧ mm4 p * 2 ^ 224 < 2 ^ (8 * p) ∧
      km2 p < 2 ^ (8 * p) ∧ mm2 p * 2 ^ 112 < 2 ^ (8 * p) ∧
      km1 p < 2 ^ (8 * p) ∧ mm1 p * 2 ^ 56 < 2 ^ (8 * p) ∧
      8 * (p / 8) ≤ 8 * p ∧ 0 < p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hk4, hm4, hk2, hm2, hk1, hm1, hle, qp⟩ := bounds
  have wp : 0 < w := by omega
  have hw : 2 ^ (8 * p) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) shape
  have hk4w := hk4.trans_le hw; have hm4w := hm4.trans_le hw
  have hk2w := hk2.trans_le hw; have hm2w := hm2.trans_le hw
  have hk1w := hk1.trans_le hw; have hm1w := hm1.trans_le hw
  have fit0 : Fits w n f := fun i hi => (fit i hi).trans_le (Nat.pow_le_pow_right (by decide) (hle.trans shape))
  let f1 := fun i => if 4 < p / 8 then step3 224 (km4 p) (mm4 p) (f i) else f i
  have fit1 : Fits w n f1 := fun i hi => by
    dsimp only [f1]; split_ifs
    · exact step3_lt hk4w hm4w
    · exact fit0 i hi
  have e1 : (if 4 < p / 8 then step3 224 (ones w n * km4 p) (ones w n * mm4 p) (packed w n f) else packed w n f) =
      packed w n f1 := by
    by_cases a : 4 < p / 8
    · simp only [a, ite_true, f1]; exact step3_fields wp hk4w hm4w _ fit0
    · simp only [a, ite_false, f1]
  let f2 := fun i => if 2 < p / 8 then step3 112 (km2 p) (mm2 p) (f1 i) else f1 i
  have fit2 : Fits w n f2 := fun i hi => by
    dsimp only [f2]; split_ifs
    · exact step3_lt hk2w hm2w
    · exact fit1 i hi
  have e2 : (if 2 < p / 8 then step3 112 (ones w n * km2 p) (ones w n * mm2 p) (packed w n f1) else packed w n f1) =
      packed w n f2 := by
    by_cases a : 2 < p / 8
    · simp only [a, ite_true, f2]; exact step3_fields wp hk2w hm2w _ fit1
    · simp only [a, ite_false, f2]
  have e3 : (if 1 < p / 8 then step3 56 (ones w n * km1 p) (ones w n * mm1 p) (packed w n f2) else packed w n f2) =
      packed w n (fun i => if 1 < p / 8 then step3 56 (km1 p) (mm1 p) (f2 i) else f2 i) := by
    by_cases a : 1 < p / 8
    · simp only [a, ite_true]; exact step3_fields wp hk1w hm1w _ fit2
    · simp only [a, ite_false]
  unfold scatter3; dsimp only; rw [e1, e2, e3]

private theorem gather_sum3 (f : ℕ → ℕ) (k : ℕ) : gather f k = ∑ r ∈ range k, f r := by
  induction k with
  | zero => simp [gather]
  | succ k ih => rw [gather, ih, sum_range_succ, Nat.add_comm (f k)]

private theorem sum_rows3 (w n k : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ range k, packed w n (f r)) = packed w n (fun i => ∑ r ∈ range k, f r i) := by
  unfold packed word; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_mul]

private theorem blocks3 (K : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, ∑ j ∈ range K, f (r + 8 * j)) = ∑ r ∈ range (8 * K), f r := by
  rw [sum_comm]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    exact congrArg (fun t => (∑ r ∈ range (8 * k), f r) + t) (sum_congr rfl (fun r _ => by rw [Nat.add_comm r]))

private theorem inverses3 {p : ℕ} (hm : ProjMod3 p) :
    (∀ r : Fin p, residue p (Nat.mod (r.val + 1) p) = r.val) ∧
    (∀ c : Fin p, Nat.mod (residue p c.val + 1) p = c.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem arranged3 {p : ℕ} (hm : ProjMod3 p) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, (packed 64 (p / 8) (fun j => f (r + 8 * j))) <<< (8 * (r + 1))) +
    (∑ j ∈ range (p - 8 * (p / 8)), f (8 * (p / 8) + j) <<< (8 * Nat.mod (8 * (p / 8) + j + 1) p)) =
      packed 8 p (fun c => f (residue p c)) := by
  let K := p / 8
  let F := fun r => f r * 2 ^ (8 * Nat.mod (r + 1) p)
  have rest : 8 * K < p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < p := by omega
  have loop (r : ℕ) (hr : r < 8) :
      packed 64 K (fun j => f (r + 8 * j)) <<< (8 * (r + 1)) = ∑ j ∈ range K, F (r + 8 * j) := by
    rw [Nat.shiftLeft_eq, packed, word, sum_mul]
    apply sum_congr rfl; intro j hj
    have lt := mem_range.mp hj
    have reduced : Nat.mod (r + 8 * j + 1) p = r + 8 * j + 1 := Nat.mod_eq_of_lt (by omega)
    change f (r + 8 * j) * (2 ^ 64) ^ j * 2 ^ (8 * (r + 1)) = f (r + 8 * j) * 2 ^ (8 * Nat.mod (r + 8 * j + 1) p)
    rw [reduced, Nat.mul_assoc, ← pow_mul, ← pow_add]; congr 2; ring
  have first : (∑ r ∈ range 8, packed 64 K (fun j => f (r + 8 * j)) <<< (8 * (r + 1))) = ∑ v ∈ range (8 * K), F v :=
    (sum_congr rfl (fun r hr => loop r (mem_range.mp hr))).trans (blocks3 K F)
  rw [first]; simp only [Nat.shiftLeft_eq]
  change (∑ r ∈ range (8 * K), F r) + (∑ j ∈ range (p - 8 * K), F (8 * K + j)) = _
  rw [← sum_range_add, Nat.add_sub_of_le rest.le]
  unfold packed word
  apply sum_bij (fun r _ => Nat.mod (r + 1) p)
  · intro _ _; exact mem_range.mpr (Nat.mod_lt _ qp)
  · intro i hi j hj equ
    have h := congrArg (residue p) equ
    exact ((inverses3 hm).1 ⟨i, mem_range.mp hi⟩).symm.trans (h.trans ((inverses3 hm).1 ⟨j, mem_range.mp hj⟩))
  · intro c hc; exact ⟨residue p c, mem_range.mpr (Nat.mod_lt _ qp), (inverses3 hm).2 ⟨c, mem_range.mp hc⟩⟩
  · intro r hr
    rw [← pow_mul]
    exact congrArg (fun a => f a * 2 ^ (8 * Nat.mod (r + 1) p)) ((inverses3 hm).1 ⟨r, mem_range.mp hr⟩).symm

theorem ready3_eq {p b n : ℕ} (hm : ProjMod3 p) (bp : 0 < b) (bc : b ≤ maxCycles3 p)
    (shape : 8 * p ≤ p * b) (f : ℕ → ℕ) (fit : Fits (p * b) n f)
    (ok : ∀ c < p, ∀ i < n, window p b (residue p c) (f i) < 256) :
    ready3 p (p * b) b n (ones (p * b) n) (ones p (n * b)) (packed (p * b) n f) =
      packed (p * b) n (fun i => packed 8 p (fun c => window p b (residue p c) (f i))) := by
  have he : ready3 p (p * b) b n (ones (p * b) n) (ones p (n * b)) (packed (p * b) n f) =
      raw3 p (p * b) b n (ones (p * b) n) (ones p (n * b)) (packed (p * b) n f) := by
    simp only [ready3, raw3, force_eq]; rfl
  rw [he]
  let K := p / 8; let w := p * b; let x := packed w n f
  let op := ones w n; let pat := ones p (n * b)
  let win := fun i r => window p b r (f i)
  let col := fun r => GroupCounts.collect p b n r K pat x
  have qbig : 9 ≤ p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < p := by omega
  have sz : 8 * K ≤ p := Nat.mul_div_le p 8
  have num : maxCycles3 p * ones 8 K < 2 ^ p ∧ maxCycles3 p < 2 ^ p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have carry := (Nat.mul_le_mul_right (ones 8 K) bc).trans_lt num.1
  have hbp : b < 2 ^ p := bc.trans_lt num.2
  have cap (r : ℕ) (hr : r < p) (i : ℕ) (hi : i < n) : win i r < 256 := by
    have h := ok (Nat.mod (r + 1) p) (Nat.mod_lt _ qp) i hi
    have same : residue p (Nat.mod (r + 1) p) = r := (inverses3 hm).1 ⟨r, hr⟩
    rwa [same] at h
  have plane (r : ℕ) (hr : r < 8) :
      emit3 p (op * km4 p) (op * mm4 p) (op * km2 p) (op * mm2 p) (op * km1 p) (op * mm1 p) col r =
        packed w n (fun i => (packed 64 K (fun j => win i (r + 8 * j))) <<< (8 * (r + 1))) := by
    have key (j : ℕ) (hj : j < K) : r + 8 * j < p := by omega
    have bounded (j : ℕ) (hj : j < K) (i : ℕ) (hi : i < n) : win i (r + 8 * j) < 256 := cap _ (key j hj) i hi
    have eqn : col r = packed w n (fun i => packed 8 K (fun j => win i (r + 8 * j))) :=
      GroupCounts.collect_eq qp bp sz key carry f fit bounded
    have sc : scatter3 p (op * km4 p) (op * mm4 p) (op * km2 p) (op * mm2 p) (op * km1 p) (op * mm1 p) (col r) =
        packed w n (fun i => packed 64 K (fun j => win i (r + 8 * j))) := by
      rw [eqn, scatter3_fields hm shape _ (fun i hi => packed_lt _ _ _ (fun j hj => bounded j hj i hi))]
      exact pack_congr _ _ (fun i hi => scatter3_bytes hm _ le_rfl _ (fun j hj => bounded j hj i hi))
    rw [emit3, sc]; simp only [Nat.shiftLeft_eq]; exact pack_scale w n _ _
  have first : gather (emit3 p (op * km4 p) (op * mm4 p) (op * km2 p) (op * mm2 p) (op * km1 p) (op * mm1 p) col) 8 =
      packed w n (fun i => ∑ r ∈ range 8, packed 64 K (fun j => win i (r + 8 * j)) <<< (8 * (r + 1))) := by
    rw [gather_sum3]
    exact (sum_congr rfl (fun r hr => plane r (mem_range.mp hr))).trans (sum_rows3 w n 8 _)
  have tail (k : ℕ) (hk : k ≤ p - 8 * K) :
      residueTail p w b op pat x k = packed w n (fun i => ∑ j ∈ range k,
        win i (8 * K + j) <<< (8 * Nat.mod (8 * K + j + 1) p)) := by
    induction k with
    | zero => simp [residueTail, packed, word]
    | succ j ih =>
      have hr : 8 * K + j < p := by omega
      have proj : BinWindows.project p w b op pat (8 * K + j) x = packed w n (fun i => win i (8 * K + j)) :=
        project_eq3 qbig bp hbp hr f fit (cap _ hr)
      rw [residueTail, proj, ih (by omega), Nat.shiftLeft_eq, pack_scale, pack_add]
      apply pack_congr; intro i _; rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
  simp only [raw3, force_eq]
  change gather (emit3 p (op * km4 p) (op * mm4 p) (op * km2 p) (op * mm2 p) (op * km1 p) (op * mm1 p) col) 8 +
    residueTail p w b op pat x (p - 8 * K) = _
  rw [first, tail _ le_rfl, pack_add]
  exact pack_congr _ _ (fun i _ => arranged3 hm (win i))

end PrimeAP.SwarG3

-- ============================================================================
-- 2. PrimeBand3: RotateRows3, SingleGap3, SmallWindow3, Swaps3, RefineAuto3
-- ============================================================================
namespace PrimeAP.PrimeBand3
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.HistSieve PrimePowerAP.SharedBand
open PrimePowerAP.RotateRows PrimePowerAP.SwapCore PrimePowerAP.Transpose PrimePowerAP.FastRows
open PrimePowerAP.SingleGap PrimePowerAP.SmallWindow
open PrimeAP.FineGeometry3 PrimeAP.RefineBand PrimeAP.Group3 PrimeAP.HistBank3 PrimeAP.PackedPower3
open PrimeAP.ScalarLayers3 PrimeAP.ClassProduct3 PrimeAP.SwarG3

def projected3 {g : ℕ} {f : ℕ → ℕ} (p : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let b := tightCycles p a.width
  let w := p * b
  let pw := 8 * p
  let r := remainder p (SieveBank.mu p) (ones 96 n) a.edges
  let addr := RotateRows.resize g 96 pw r
  let v := RotateRows.resize g a.width w a.data
  let counts := ready3 p w b n (ones w n) (ones p (n * b)) v
  let rows := RotateRows.resize g w pw counts
  load addr fun o => load (ones pw n) fun op => orbitReady pw op o (Nat.log2 p + 1) rows

theorem projected3_eq {p g : ℕ} {f : ℕ → ℕ} (hm : ProjMod3 p) (a : SharedBand.Block g f)
    (cap : ncycles p a.width ≤ maxCycles3 p)
    (hcell : ∀ i < 2 ^ g, ∀ c < p, countCell p (f i) (f (i + 1) - f i) c < 256) :
    projected3 p a = packed (8 * p) (2 ^ g) (fun i => packed 8 p (countCell p (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let b := tightCycles p a.width; let w := p * b; let pw := 8 * p
  let delta := fun i => f (i + 1) - f i
  let rem := fun i => Nat.mod (f i) p
  let pay := fun i => payload a.width (f i) 0 (delta i)
  let rel := fun i c => window p b (residue p c) (pay i)
  let row := fun i => packed 8 p (rel i)
  have limits : 9 ≤ p ∧ p ≤ 47 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < p := by omega
  obtain ⟨ww, pwle, bound⟩ := tight_shape qp a.width
  change a.width ≤ w at ww; change pw ≤ w at pwle
  have bc : b ≤ maxCycles3 p := bound.trans cap
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < 8) (le_max_left ..)
  have pp : 0 < pw := by dsimp [pw]; omega
  have wp : 0 < w := by omega
  have iw := a.minWidth
  have rl (i : ℕ) : rem i < p := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (limits.2.trans (by decide))
  have rp : Fits pw n rem := fun i _ => (rl i).trans_le ((Nat.lt_two_pow_self (n := p)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [pw]; omega : p ≤ pw)))
  have ff : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [delta]; omega)
  have wf : Fits w n pay := fun i hi => (ff i hi).trans_le (Nat.pow_le_pow_right (by decide) ww)
  have absolute (i c : ℕ) (hi : i < n) : rel i c = countCell p (f i) (delta i) (Nat.mod (f i + c) p) :=
    window_at qp (by have := a.span i hi; change _ ≤ w; dsimp [delta]; omega) (a.span i hi)
  have ok (i : ℕ) (hi : i < n) : Fits 8 p (rel i) := by
    intro c _; rw [absolute i c hi]; exact hcell i hi (Nat.mod (f i + c) p) (Nat.mod_lt _ qp)
  have rp0 : Fits pw n row := fun i hi => packed_lt 8 p _ (ok i hi)
  have rw0 : Fits w n row := fun i hi => (rp0 i hi).trans_le (Nat.pow_le_pow_right (by decide) pwle)
  have params : 2 ^ 40 ≤ p * SieveBank.mu p ∧ p * SieveBank.mu p ≤ 2 ^ 40 + p ∧
      1000000000 * p < 2 ^ 40 ∧ SieveBank.mu p ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n := n) (fun i hi => a.bound i hi.le)
  change remainder p (SieveBank.mu p) (ones 96 n) (packed 96 n f) = packed 96 n rem at rword
  have collected := ready3_eq hm bp bc pwle pay wf (fun c hc i hi => ok i hi c hc)
  have turned := orbit_eq qp rem (fun i _ => rl i) (Nat.log2 p + 1) (by have := Nat.log2_le_self p; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 p)).trans (Nat.log2_self_le qp.ne')) rel ok
  have cfinal (i c : ℕ) (hi : i < n) (hc : c < p) :
      cycle p (Nat.mod (rem i) (2 ^ (Nat.log2 p + 1))) (rel i) c = countCell p (f i) (delta i) c := by
    rw [small_mod ((rl i).trans Nat.lt_log2_self), cycle, absolute i _ hi, absolute_class qp hc]
  simp only [projected3, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [a.edges_eq, rword, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay ff wf, collected, RotateRows.resize_eq wp g row rw0 rp0, turned]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => cfinal i c hi hc))

private theorem sg_cell3 {p s n c : ℕ} (hn : n ≤ 1) :
    countCell p s n c = if (n = 1 ∧ (s + 1).Coprime LogShort.wheel) ∧ Nat.mod (s + 1) p = c then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [countCell, active]
  · simp only [countCell, active, Finset.filter_filter, Finset.range_one, Finset.card_filter,
      Finset.sum_singleton, Nat.add_zero]; simp

private theorem sg_row3 {p w s n : ℕ} (qp : 0 < p) (hn : n ≤ 1) (cap : n + 49 ≤ w) :
    payload w s 0 n * 2 ^ (Nat.mod (s + 1) p * 8) = packed 8 p (countCell p s n) := by
  let z := Nat.mod (s + 1) p
  have hz : z < p := Nat.mod_lt _ qp
  rw [SingleGap.flag hn cap]
  by_cases keep : n = 1 ∧ (s + 1).Coprime LogShort.wheel
  · rw [ite_eq_left keep, one_mul]; unfold packed word
    rw [sum_eq_single z]
    · rw [sg_cell3 hn, ite_eq_left ⟨keep, rfl⟩, one_mul, ← pow_mul, Nat.mul_comm 8]
    · intro b _ ne; rw [sg_cell3 hn, ite_eq_right (fun v => ne v.2.symm), zero_mul]
    · intro bad; exact (bad (mem_range.mpr hz)).elim
  · rw [ite_eq_right keep, zero_mul]; symm; apply sum_eq_zero; intro b _
    rw [sg_cell3 hn, ite_eq_right (fun h => keep h.1), zero_mul]

theorem singleGap3_eq {p g : ℕ} {f : ℕ → ℕ} (hm : ProjMod3 p) (a : SharedBand.Block g f)
    (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 1) :
    SingleGap.project p a = packed (8 * p) (2 ^ g) (fun i => packed 8 p (countCell p (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let w := 8 * p; let pw := max 96 w
  let rem := fun i => Nat.mod (f i + 1) p
  let addr := fun i => rem i * 8
  let pay := fun i => payload a.width (f i) 0 (f (i + 1) - f i)
  let out := fun i => pay i * 2 ^ (addr i)
  have qp : 0 < p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have wp : 0 < w := Nat.mul_pos (by decide) qp
  have wp' : w ≤ pw := le_max_right ..
  have p96 : 96 ≤ pw := le_max_left ..
  have pp : 0 < pw := wp.trans_le wp'
  have qmax : p ≤ 47 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have params : 2 ^ 40 ≤ p * SieveBank.mu p ∧ p * SieveBank.mu p ≤ 2 ^ 40 + p ∧
      1000000001 * p < 2 ^ 40 ∧ SieveBank.mu p ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have input : a.edges + pattern 96 1 g = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, pattern_eq, pack_add]
  have residue : remainder p (SieveBank.mu p) (pattern 96 1 g) (a.edges + pattern 96 1 g) = packed 96 n rem := by
    rw [input, pat_eq 96 g (by decide)]
    apply next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i (by omega); omega
  have rl (i : ℕ) : rem i < p := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (qmax.trans (by decide))
  have rf' : Fits pw n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide) p96)
  have al (i : ℕ) : addr i < w := by
    change rem i * 8 < 8 * p; rw [Nat.mul_comm 8 p]; exact Nat.mul_lt_mul_of_pos_right (rl i) (by decide)
  have af : Fits pw n addr := fun i _ => (al i).trans_le (wp'.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have sized (i : ℕ) (hi : i < n) : pay i ≤ 1 := by
    have e := SingleGap.flag (s := f i) (gap i hi) (a.span i hi)
    change payload a.width (f i) 0 (f (i + 1) - f i) ≤ 1; rw [e]; split <;> decide
  have fit (u : ℕ) (pos : 0 < u) : Fits u n pay := fun i hi =>
    (sized i hi).trans_lt (Nat.one_lt_two_pow_iff.mpr pos.ne')
  have ofit : Fits w n out := fun i hi =>
    ((Nat.mul_le_mul_right (2 ^ (addr i)) (sized i hi)).trans_eq (Nat.one_mul _)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (al i))
  have cnt (i : ℕ) : Nat.mod (addr i) (2 ^ (Nat.log2 w + 1)) = addr i :=
    Nat.mod_eq_of_lt ((al i).trans Nat.lt_log2_self)
  have steps : Nat.log2 w + 1 ≤ pw := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have first : SingleGap.resize g 96 pw (packed 96 n rem) <<< 3 = packed pw n addr := by
    rw [SingleGap.resize_eq (by decide) g rem rf rf', Nat.shiftLeft_eq, pack_scale]
  have validMove : ∀ i < n, pay i * 2 ^ (Nat.mod (addr i) (2 ^ (Nat.log2 w + 1))) < 2 ^ pw := by
    intro i hi; rw [cnt]; exact (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')
  have moved := (reach_eq pp addr af (Nat.log2 w + 1) steps pay validMove).trans
    (pack_congr pw n (fun i _ => by rw [cnt i]))
  rw [SingleGap.project]
  change SingleGap.resize g pw w (reach pw (pattern pw 1 g)
    (SingleGap.resize g 96 pw (remainder p (SieveBank.mu p) (pattern 96 1 g) (a.edges + pattern 96 1 g)) <<< 3)
    (Nat.log2 w + 1) (SingleGap.resize g a.width pw a.data)) = _
  rw [residue, first, a.data_eq, SingleGap.resize_eq (by have := a.minWidth; omega) g pay
    (fit _ (by have := a.minWidth; omega)) (fit _ pp), pat_eq pw g pp, moved]
  change SingleGap.resize g pw w (packed pw n out) = _
  rw [SingleGap.resize_eq pp g out (fun i hi => (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide) wp')) ofit]
  exact pack_congr w n (fun i hi => sg_row3 qp (gap i hi) (a.span i hi))

def swKm32 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0x0
  | 19 => 0x0
  | 23 => 0x0
  | 29 => 0x0
  | 31 => 0x0
  | 37 => 0xffffffff
  | 41 => 0xffffffff
  | 43 => 0xffffffff
  | 47 => 0xffffffff
  | _ => 0
def swMm32 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0x0
  | 19 => 0x0
  | 23 => 0x0
  | 29 => 0x0
  | 31 => 0x0
  | 37 => 0x1f00000000
  | 41 => 0x1ff00000000
  | 43 => 0x7ff00000000
  | 47 => 0x7fff00000000
  | _ => 0
def swKm16 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0xffff
  | 19 => 0xffff
  | 23 => 0xffff
  | 29 => 0xffff
  | 31 => 0xffff
  | 37 => 0x1f000000000000000000000000000000000000000000000000000000000000ffff
  | 41 => 0x1ff000000000000000000000000000000000000000000000000000000000000ffff
  | 43 => 0x7ff000000000000000000000000000000000000000000000000000000000000ffff
  | 47 => 0x7fff000000000000000000000000000000000000000000000000000000000000ffff
  | _ => 0
def swMm16 : ℕ → ℕ
  | 9 => 0x0
  | 10 => 0x0
  | 14 => 0x0
  | 11 => 0x0
  | 13 => 0x0
  | 17 => 0x10000
  | 19 => 0x70000
  | 23 => 0x7f0000
  | 29 => 0x1fff0000
  | 31 => 0x7fff0000
  | 37 => 0xffff0000
  | 41 => 0xffff0000
  | 43 => 0xffff0000
  | 47 => 0xffff0000
  | _ => 0
def swKm8 : ℕ → ℕ
  | 9 => 0xff
  | 10 => 0xff
  | 14 => 0xff
  | 11 => 0xff
  | 13 => 0xff
  | 17 => 0x1000000000000000000000000000000ff
  | 19 => 0x7000000000000000000000000000000ff
  | 23 => 0x7f000000000000000000000000000000ff
  | 29 => 0xff000000000000000000000000000000ff
  | 31 => 0xff000000000000000000000000000000ff
  | 37 => 0x1f000000000000000000000000000000ff000000000000000000000000000000ff
  | 41 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 43 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 47 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | _ => 0
def swMm8 : ℕ → ℕ
  | 9 => 0x100
  | 10 => 0x300
  | 14 => 0x3f00
  | 11 => 0x700
  | 13 => 0x1f00
  | 17 => 0xff00
  | 19 => 0xff00
  | 23 => 0xff00
  | 29 => 0x1f000000000000000000000000000000ff00
  | 31 => 0x7f000000000000000000000000000000ff00
  | 37 => 0xff000000000000000000000000000000ff00
  | 41 => 0x1000000000000000000000000000000ff000000000000000000000000000000ff00
  | 43 => 0x7000000000000000000000000000000ff000000000000000000000000000000ff00
  | 47 => 0x7f000000000000000000000000000000ff000000000000000000000000000000ff00
  | _ => 0
def swKm4 : ℕ → ℕ
  | 9 => 0x1000000000000000f
  | 10 => 0x3000000000000000f
  | 14 => 0xf000000000000000f
  | 11 => 0x7000000000000000f
  | 13 => 0xf000000000000000f
  | 17 => 0x1000000000000000f000000000000000f
  | 19 => 0x7000000000000000f000000000000000f
  | 23 => 0xf000000000000000f000000000000000f
  | 29 => 0xf000000000000000f000000000000000f000000000000000f
  | 31 => 0xf000000000000000f000000000000000f000000000000000f
  | 37 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f
  | 41 => 0x1000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 43 => 0x7000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 47 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | _ => 0
def swMm4 : ℕ → ℕ
  | 9 => 0xf0
  | 10 => 0xf0
  | 14 => 0x3000000000000000f0
  | 11 => 0xf0
  | 13 => 0x1000000000000000f0
  | 17 => 0xf000000000000000f0
  | 19 => 0xf000000000000000f0
  | 23 => 0x7000000000000000f000000000000000f0
  | 29 => 0x1000000000000000f000000000000000f000000000000000f0
  | 31 => 0x7000000000000000f000000000000000f000000000000000f0
  | 37 => 0x1000000000000000f000000000000000f000000000000000f000000000000000f0
  | 41 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f0
  | 43 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f0
  | 47 => 0x7000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | _ => 0
def swKm2 : ℕ → ℕ
  | 9 => 0x10000000300000003
  | 10 => 0x30000000300000003
  | 14 => 0x3000000030000000300000003
  | 11 => 0x30000000300000003
  | 13 => 0x1000000030000000300000003
  | 17 => 0x100000003000000030000000300000003
  | 19 => 0x300000003000000030000000300000003
  | 23 => 0x30000000300000003000000030000000300000003
  | 29 => 0x100000003000000030000000300000003000000030000000300000003
  | 31 => 0x300000003000000030000000300000003000000030000000300000003
  | 37 => 0x1000000030000000300000003000000030000000300000003000000030000000300000003
  | 41 => 0x100000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 43 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 47 => 0x30000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | _ => 0
def swMm2 : ℕ → ℕ
  | 9 => 0xc0000000c
  | 10 => 0xc0000000c
  | 14 => 0xc0000000c0000000c
  | 11 => 0x40000000c0000000c
  | 13 => 0xc0000000c0000000c
  | 17 => 0xc0000000c0000000c0000000c
  | 19 => 0x40000000c0000000c0000000c0000000c
  | 23 => 0x40000000c0000000c0000000c0000000c0000000c
  | 29 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c
  | 31 => 0x40000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 37 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 41 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 43 => 0x40000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 47 => 0x40000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | _ => 0
def swKm1 : ℕ → ℕ
  | 9 => 0x10001000100010001
  | 10 => 0x10001000100010001
  | 14 => 0x1000100010001000100010001
  | 11 => 0x100010001000100010001
  | 13 => 0x1000100010001000100010001
  | 17 => 0x100010001000100010001000100010001
  | 19 => 0x1000100010001000100010001000100010001
  | 23 => 0x100010001000100010001000100010001000100010001
  | 29 => 0x100010001000100010001000100010001000100010001000100010001
  | 31 => 0x1000100010001000100010001000100010001000100010001000100010001
  | 37 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001
  | 41 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 43 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 47 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | _ => 0
def swMm1 : ℕ → ℕ
  | 9 => 0x2000200020002
  | 10 => 0x20002000200020002
  | 14 => 0x2000200020002000200020002
  | 11 => 0x20002000200020002
  | 13 => 0x200020002000200020002
  | 17 => 0x20002000200020002000200020002
  | 19 => 0x200020002000200020002000200020002
  | 23 => 0x20002000200020002000200020002000200020002
  | 29 => 0x20002000200020002000200020002000200020002000200020002
  | 31 => 0x200020002000200020002000200020002000200020002000200020002
  | 37 => 0x200020002000200020002000200020002000200020002000200020002000200020002
  | 41 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002
  | 43 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 47 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | _ => 0

def applyStep3 (p op j value km mm : ℕ) :=
  if j < p then
    IntegerMachine.force value fun value => (value &&& (op * km)) ||| (((value &&& (op * mm)) <<< (7 * j)))
  else value

def swBits3 (p op value : ℕ) :=
  let u := applyStep3 p op 32 value (swKm32 p) (swMm32 p)
  let v := applyStep3 p op 16 u (swKm16 p) (swMm16 p)
  let w := applyStep3 p op 8 v (swKm8 p) (swMm8 p)
  let x := applyStep3 p op 4 w (swKm4 p) (swMm4 p)
  let y := applyStep3 p op 2 x (swKm2 p) (swMm2 p)
  applyStep3 p op 1 y (swKm1 p) (swMm1 p)

def swProject3 {g : ℕ} {f : ℕ → ℕ} (p : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let pw := 8 * p
  let op0 := ones 96 n
  let r := remainder p (SieveBank.mu p) op0 (a.edges + op0)
  let o := RotateRows.resize g 96 pw r
  let flags := RotateRows.resize g a.width pw a.data
  load o fun org => load (ones pw n) fun op =>
    let row := swBits3 p op flags
    orbitReady pw op org (Nat.log2 p + 1) row

abbrev Route3 (p k km mm j : ℕ) : Prop :=
  let pw := 8 * p
  let a := position (2 * k) j
  let b := position k j
  a < pw ∧ b < pw ∧ km < 2 ^ pw ∧ mm < 2 ^ pw ∧
    (k < p →
      ((b = a ∧ km.testBit a = true ∧ mm.testBit a = false) ∨
       (b = a + 7 * k ∧ km.testBit a = false ∧ mm.testBit a = true))) ∧
    (¬k < p → b = a)

def route3Bool (p k km mm j : ℕ) : Bool :=
  let pw := 8 * p
  let a := position (2 * k) j
  let b := position k j
  decide (a < pw) && decide (b < pw) && decide (km < 2 ^ pw) && decide (mm < 2 ^ pw) &&
    (if k < p then
      ((decide (b = a) && km.testBit a && !(mm.testBit a)) ||
       (decide (b = a + 7 * k) && !(km.testBit a) && mm.testBit a))
     else decide (b = a))

private theorem route3_of_bool {p k km mm j : ℕ} (h : route3Bool p k km mm j = true) :
    Route3 p k km mm j := by
  unfold route3Bool at h; unfold Route3; dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ?_, ?_⟩
  · intro hk; have h2 := h.2; rw [ite_eq_left hk] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hba, hk1⟩, hm0⟩ | ⟨⟨hba, hk0⟩, hm1⟩
    · exact Or.inl ⟨hba, hk1, hm0⟩
    · exact Or.inr ⟨hba, hk0, hm1⟩
  · intro hk; have h2 := h.2; rw [ite_eq_right hk, decide_eq_true_eq] at h2; exact h2

set_option maxHeartbeats 0 in
private theorem routes3_bool {p : ℕ} (hm : ProjMod3 p) :
    (List.range p).all (fun j =>
      route3Bool p 32 (swKm32 p) (swMm32 p) j && route3Bool p 16 (swKm16 p) (swMm16 p) j &&
      route3Bool p 8 (swKm8 p) (swMm8 p) j && route3Bool p 4 (swKm4 p) (swMm4 p) j &&
      route3Bool p 2 (swKm2 p) (swMm2 p) j && route3Bool p 1 (swKm1 p) (swMm1 p) j) = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem routes3 {p : ℕ} (hm : ProjMod3 p) : ∀ j : Fin p,
    Route3 p 32 (swKm32 p) (swMm32 p) j.val ∧ Route3 p 16 (swKm16 p) (swMm16 p) j.val ∧
    Route3 p 8 (swKm8 p) (swMm8 p) j.val ∧ Route3 p 4 (swKm4 p) (swMm4 p) j.val ∧
    Route3 p 2 (swKm2 p) (swMm2 p) j.val ∧ Route3 p 1 (swKm1 p) (swMm1 p) j.val := by
  intro j
  have h := List.all_eq_true.mp (routes3_bool hm) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at h
  exact ⟨route3_of_bool h.1.1.1.1.1, route3_of_bool h.1.1.1.1.2, route3_of_bool h.1.1.1.2,
    route3_of_bool h.1.1.2, route3_of_bool h.1.2, route3_of_bool h.2⟩

private theorem pick_pow3 (m j : ℕ) : 2 ^ j &&& m = if m.testBit j then 2 ^ j else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases eqn : j = t
  · subst t; cases m.testBit j <;> simp
  · cases m.testBit j <;> simp [eqn]

private theorem fullbit3 {pw n m i j : ℕ} (pp : 0 < pw) (mm : m < 2 ^ pw) (hi : i < n) (hj : j < pw) :
    (ones pw n * m).testBit (pw * i + j) = m.testBit j := by
  rw [constant_eq _ _ _ pp, word_testBit _ (fun _ _ => mm) hi hj]

private theorem stage_power3 {p k km mm j n i : ℕ} (qp : 0 < p) (hi : i < n) (h : Route3 p k km mm j) :
    applyStep3 p (ones (8 * p) n) k (2 ^ (8 * p * i + position (2 * k) j)) km mm =
      2 ^ (8 * p * i + position k j) := by
  let pw := 8 * p; let a := position (2 * k) j; let b := position k j
  have pp : 0 < pw := by dsimp [pw]; omega
  obtain ⟨ha, hb, hkm, hmm, hact, hno⟩ := h
  change applyStep3 p (ones pw n) k (2 ^ (pw * i + a)) km mm = 2 ^ (pw * i + b)
  by_cases act : k < p
  · rw [applyStep3, ite_eq_left act, IntegerMachine.force_eq, pick_pow3, pick_pow3, fullbit3 pp hkm hi ha, fullbit3 pp hmm hi ha]
    rcases hact act with ⟨same, hk1, hm0⟩ | ⟨same, hk0, hm1⟩
    · simp only [hk1, hm0, Bool.false_eq_true, ite_true, ite_false, Nat.zero_shiftLeft, Nat.or_zero]
      exact congrArg (fun t => 2 ^ (pw * i + t)) same.symm
    · simp only [hk0, hm1, Bool.false_eq_true, ite_false, ite_true, Nat.zero_or, Nat.shiftLeft_eq, ← pow_add, Nat.add_assoc]
      exact congrArg (fun t => 2 ^ (pw * i + t)) same.symm
  · rw [applyStep3, ite_eq_right act]
    exact congrArg (fun t => 2 ^ (pw * i + t)) (hno act).symm

private theorem sw_basis3 {p n i j : ℕ} (hm : ProjMod3 p) (hi : i < n) (hj : j < p) :
    swBits3 p (ones (8 * p) n) (2 ^ (8 * p * i + j)) = 2 ^ (8 * p * i + 8 * j) := by
  have qp : 0 < p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have small : j < 64 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a, b, c, d, e, f⟩ := routes3 hm ⟨j, hj⟩
  have first : position 64 j = j := by rw [position, Nat.div_eq_of_lt small, small_mod small]; omega
  have last : position 1 j = 8 * j := by have z : Nat.mod j 1 = 0 := Nat.mod_one _; simp [position, z]
  rw [swBits3, ← first, stage_power3 qp hi a, stage_power3 qp hi b, stage_power3 qp hi c,
    stage_power3 qp hi d, stage_power3 qp hi e, stage_power3 qp hi f, last, first]

private theorem sw_shl_or3 (u v s : ℕ) : (u ||| v) <<< s = (u <<< s) ||| (v <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem applyStep3_or (p op k km mm u v : ℕ) :
    applyStep3 p op k (u ||| v) km mm = applyStep3 p op k u km mm ||| applyStep3 p op k v km mm := by
  unfold applyStep3
  split_ifs
  · simp only [IntegerMachine.force_eq]
    rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, sw_shl_or3]; ac_rfl
  · rfl

private theorem swBits3_or (p op u v : ℕ) :
    swBits3 p op (u ||| v) = swBits3 p op u ||| swBits3 p op v := by
  simp only [swBits3, applyStep3_or]

private theorem swBits3_zero (p op : ℕ) : swBits3 p op 0 = 0 := by
  simp [swBits3, applyStep3, IntegerMachine.force_eq]

private theorem append_or3 {w k : ℕ} (v : ℕ → ℕ) (fit : Fits w k v) :
    packed w (k + 1) v = packed w k v ||| (v k <<< (w * k)) := by
  have bound : packed w k v < 2 ^ (w * k) := packed_lt w k v fit
  have plus : packed w k v + (v k <<< (w * k)) = packed w k v ||| (v k <<< (w * k)) := by
    rw [show packed w k v + (v k <<< (w * k)) = 2 ^ (w * k) * v k + packed w k v by rw [Nat.shiftLeft_eq]; ring]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_mul_add _ bound, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < w * k
    · simp [h, show ¬w * k ≤ j by omega]
    · have z : (packed w k v).testBit j = false :=
        Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h, z, show w * k ≤ j by omega]
  apply Eq.trans _ plus
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

private theorem sw_matrix3 {p n : ℕ} (hm : ProjMod3 p) (f : ℕ → ℕ → ℕ) (fit : ∀ i < n, Fits 1 p (f i)) :
    swBits3 p (ones (8 * p) n) (packed (8 * p) n (fun i => packed 1 p (f i))) =
      packed (8 * p) n (fun i => packed 8 p (f i)) := by
  let pw := 8 * p; let op := ones pw n
  have wide (i : ℕ) (hi : i < n) : Fits 8 p (f i) := fun c hc => (fit i hi c hc).trans_le (by decide)
  have row (i t : ℕ) (hi : i < n) (ht : t ≤ p) :
      swBits3 p op ((packed 1 t (f i)) <<< (pw * i)) = (packed 8 t (f i)) <<< (pw * i) := by
    induction t with
    | zero => simp [packed, word, swBits3_zero]
    | succ t ih =>
      rw [append_or3 _ (fun c hc => fit i hi c (by omega)), append_or3 _ (fun c hc => wide i hi c (by omega)),
        sw_shl_or3, sw_shl_or3, swBits3_or, ih (by omega)]
      apply congrArg (fun x => (packed 8 t (f i) <<< (pw * i)) ||| x)
      have bound : f i t < 2 := fit i hi t (by omega)
      rcases (show f i t = 0 ∨ f i t = 1 by omega) with hu | hu
      · simp [hu, swBits3_zero]
      · simpa only [hu, Nat.one_mul, Nat.one_shiftLeft, Nat.shiftLeft_eq, ← pow_add, Nat.add_comm t (pw * i),
          Nat.add_comm (8 * t) (pw * i)] using sw_basis3 (n := n) (i := i) (j := t) hm hi (by omega)
  have low (i : ℕ) (hi : i < n) : packed 1 p (f i) < 2 ^ pw :=
    (packed_lt 1 p _ (fit i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [pw]; omega))
  have out (i : ℕ) (hi : i < n) : packed 8 p (f i) < 2 ^ pw := packed_lt 8 p _ (wide i hi)
  have all (t : ℕ) (cap : t ≤ n) :
      swBits3 p op (packed pw t (fun i => packed 1 p (f i))) = packed pw t (fun i => packed 8 p (f i)) := by
    induction t with
    | zero => simp [packed, word, swBits3_zero]
    | succ t ih =>
      rw [append_or3 _ (fun i hi => low i (by omega)), append_or3 _ (fun i hi => out i (by omega)),
        swBits3_or, ih (by omega), row t p (by omega) le_rfl]
  exact all n le_rfl

private theorem sw_cap_le3 {p g : ℕ} {f : ℕ → ℕ} (hm : ProjMod3 p) (a : SharedBand.Block g f)
    (ok : SmallWindow.cap p a = true) : ∀ i < 2 ^ g, f (i + 1) - f i ≤ p := by
  let n := 2 ^ g; let gap := fun i => f (i + 1) - f i
  have delta := SingleGap.gap_word a
  have ql : p ≤ 47 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change SieveBank.fitsBand g (p + 49) (SieveBank.nextCuts g a.edges a.last - a.edges) = true at ok
  rw [delta] at ok
  simp only [SieveBank.fitsBand, Nat.one_shiftLeft, beq_iff_eq, Nat.add_sub_cancel] at ok
  change (ones 96 n * 2 ^ 95 + ones 96 n * p - packed 96 n gap) &&& _ = _ at ok
  rw [constant_eq 96 n p (by decide)] at ok
  intro i hi
  exact tagged_le (by decide : 0 < 96) gap (fun _ => p)
    (fun j hj => (Nat.sub_le ..).trans_lt ((a.bound (j + 1) (by omega)).trans_lt (by decide)))
    (fun _ _ => ql.trans_lt (by decide)) ok hi

private theorem sw_binary3 {p v : ℕ} (fit : v < 2 ^ p) : packed 1 p (SmallWindow.digit v) = v := by
  have df : Fits 1 p (SmallWindow.digit v) := fun j _ => by unfold SmallWindow.digit indicator; split <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < p
  · have eqn := word_testBit (SmallWindow.digit v) df hj (by decide : 0 < 1)
    simp only [Nat.one_mul, Nat.add_zero] at eqn; rw [eqn]
    cases e : v.testBit j <;> simp [SmallWindow.digit, indicator, e]
  · have bound := packed_lt 1 p _ df; rw [Nat.one_mul] at bound
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p ≤ j)
    rw [Nat.testBit_lt_two_pow (bound.trans_le pow), Nat.testBit_lt_two_pow (fit.trans_le pow)]

private theorem sw_assign3 {p w s d j : ℕ} (hm : ProjMod3 p) (qp : 0 < p) (hj : j < p)
    (len : d ≤ p) (wide : d + 49 ≤ w) :
    SmallWindow.digit (payload w s 0 d) j = countCell p s d (Nat.mod ((s + 1) + j) p) := by
  have res_idx : residue p (Nat.mod (j + 1) p) = j := by
    have h : ∀ t : Fin p, residue p (Nat.mod (t.val + 1) p) = t.val := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact h ⟨j, hj⟩
  have actual := RotateRows.window_at (s := s) (b := 1) (a := Nat.mod (j + 1) p) qp (by omega) wide
  have ow : window p 1 j (payload w s 0 d) = SmallWindow.digit (payload w s 0 d) j := by
    rw [window, card_filter, sum_range_one]
    cases h : (payload w s 0 d).testBit j <;> simp [window, SmallWindow.digit, indicator, h]
  rw [res_idx, ow] at actual
  have e : Nat.mod (s + Nat.mod (j + 1) p) p = Nat.mod (s + (j + 1)) p := Nat.add_mod_mod ..
  simpa only [e, show s + (j + 1) = s + 1 + j by omega] using actual

theorem swProject3_eq {p g : ℕ} {f : ℕ → ℕ} (hm : ProjMod3 p) (a : SharedBand.Block g f)
    (checked : SmallWindow.cap p a = true) :
    swProject3 p a = packed (8 * p) (2 ^ g) (fun i => packed 8 p (countCell p (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g; let pw := 8 * p
  let gap := fun i => f (i + 1) - f i
  let pay := fun i => payload a.width (f i) 0 (gap i)
  let rem := fun i => Nat.mod (f i + 1) p
  let flags := fun i => SmallWindow.digit (pay i)
  have ql : 0 < p ∧ p ≤ 47 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp := ql.1; have pp : 0 < pw := by dsimp [pw]; omega
  have l := sw_cap_le3 hm a checked
  have width := a.minWidth
  have small (i : ℕ) (hi : i < n) : pay i < 2 ^ p :=
    (payload_lt (Nat.zero_le _) (a.span i hi)).trans_le (Nat.pow_le_pow_right (by decide) (l i hi))
  have input_fit : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _) (by have := a.span i hi; dsimp [gap]; omega)
  have out_fit : Fits pw n pay := fun i hi => (small i hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [pw]; omega))
  have ro (i : ℕ) : rem i < p := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (ro i).trans_le (ql.2.trans (by decide))
  have rp : Fits pw n rem := fun i _ => (ro i).trans_le ((Nat.lt_two_pow_self (n := p)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [pw]; omega : p ≤ pw)))
  have params : 2 ^ 40 ≤ p * SieveBank.mu p ∧ p * SieveBank.mu p ≤ 2 ^ 40 + p ∧
      1000000001 * p < 2 ^ 40 ∧ SieveBank.mu p ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have inc : a.edges + ones 96 n = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, ones_eq _ _ (by decide), pack_add]
  have addr : remainder p (SieveBank.mu p) (ones 96 n) (a.edges + ones 96 n) = packed 96 n rem := by
    rw [inc]; apply SingleGap.next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i hi.le; omega
  have lift : packed pw n pay = packed pw n (fun i => packed 1 p (flags i)) :=
    pack_congr _ _ (fun i hi => (sw_binary3 (small i hi)).symm)
  have vf : ∀ i < n, Fits 1 p (flags i) := fun i _ j _ => by unfold flags SmallWindow.digit indicator; split <;> decide
  have wide : ∀ i < n, Fits 8 p (flags i) := fun i hi c hc => (vf i hi c hc).trans_le (by decide)
  have rot := orbit_eq qp rem (fun i _ => ro i) (Nat.log2 p + 1) (by have := Nat.log2_le_self p; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 p)).trans
      (Nat.log2_self_le qp.ne')) flags wide
  have answer (i c : ℕ) (hi : i < n) (hc : c < p) :
      cycle p (Nat.mod (rem i) (2 ^ (Nat.log2 p + 1))) (flags i) c = countCell p (f i) (gap i) c := by
    rw [small_mod ((ro i).trans Nat.lt_log2_self), cycle]
    exact (sw_assign3 hm qp (Nat.mod_lt _ qp) (l i hi) (a.span i hi)).trans
      (congrArg (countCell p (f i) (gap i)) (absolute_class qp hc (f i + 1)))
  simp only [swProject3, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [addr, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay input_fit out_fit, lift, sw_matrix3 hm flags vf, rot]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => answer i c hi hc))

def projectAuto3 {g : ℕ} {f : ℕ → ℕ} (p : ℕ) (a : SharedBand.Block g f) : ℕ :=
  if SingleGap.atMostOne a then SingleGap.project p a
  else if SmallWindow.cap p a then swProject3 p a
  else projected3 p a

theorem projectAuto3_eq {p g : ℕ} {f : ℕ → ℕ} (hm : ProjMod3 p) (a : SharedBand.Block g f)
    (cap : ncycles p a.width ≤ maxCycles3 p)
    (hcell : ∀ i < 2 ^ g, ∀ c < p, countCell p (f i) (f (i + 1) - f i) c < 256) :
    projectAuto3 p a = packed (8 * p) (2 ^ g) (fun i => packed 8 p (countCell p (f i) (f (i + 1) - f i))) := by
  unfold projectAuto3
  by_cases h1 : SingleGap.atMostOne a = true
  · rw [ite_eq_left h1]; exact singleGap3_eq hm a (SingleGap.gaps_le_one a h1)
  · rw [ite_eq_right h1]
    by_cases h2 : SmallWindow.cap p a = true
    · rw [ite_eq_left h2]; exact swProject3_eq hm a h2
    · rw [ite_eq_right h2]; exact projected3_eq hm a cap hcell

def degree3 (p : ℕ) : ℕ := if p ≤ 16 then 4 else if p ≤ 32 then 5 else 6

def swaps3 (e d : ℕ) : List (ℕ × ℕ) :=
  if e = 4 ∧ d = 16 then [(19, 3), (20, 4), (21, 5), (22, 6), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10), (15, 11), (16, 12), (17, 13), (18, 14)]
  else if e = 4 ∧ d = 17 then [(20, 3), (21, 4), (22, 5), (23, 6), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10), (15, 11), (16, 12), (17, 13), (18, 14), (19, 15), (19, 16), (19, 17), (19, 18)]
  else FastRows.swaps e d

set_option maxHeartbeats 0 in
private theorem swaps3_ok {p d : ℕ} (hm : ProjMod3 p) (hd_lo : 8 ≤ d)
    (hd_hi : d ≤ if p ≤ 16 then 17 else 15) :
    ValidL (3 + degree3 p + d) (swaps3 (degree3 p) d) ∧
    ∀ i < 3 + degree3 p + d, SwapCore.rho (swaps3 (degree3 p) d) i = target d (degree3 p) i := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (9 : ℕ) ≤ 16 by decide, show (10 : ℕ) ≤ 16 by decide, show (14 : ℕ) ≤ 16 by decide,
       show (11 : ℕ) ≤ 16 by decide, show (13 : ℕ) ≤ 16 by decide,
       show ¬(17 : ℕ) ≤ 16 by decide, show ¬(19 : ℕ) ≤ 16 by decide, show ¬(23 : ℕ) ≤ 16 by decide,
       show ¬(29 : ℕ) ≤ 16 by decide, show ¬(31 : ℕ) ≤ 16 by decide, show ¬(37 : ℕ) ≤ 16 by decide,
       show ¬(41 : ℕ) ≤ 16 by decide, show ¬(43 : ℕ) ≤ 16 by decide, show ¬(47 : ℕ) ≤ 16 by decide,
       ite_true, ite_false] at hd_hi;
     interval_cases d <;> unfold ValidL <;> decide +kernel)

def permute3 (p g x : ℕ) := Transpose.matrix g (degree3 p) p (swaps3 (degree3 p) g) x

def foldRow3 (q g a mat : ℕ) : ℕ :=
  if q = 3 then
    Transpose.row g a mat + Transpose.row g (a + 3) mat + Transpose.row g (a + 6) mat
  else if q = 5 then
    Transpose.row g a mat + Transpose.row g (a + 5) mat
  else if q = 7 then
    Transpose.row g a mat + Transpose.row g (a + 7) mat
  else
    Transpose.row g a mat

def classBlock3 (q g a mat : ℕ) : ℕ :=
  spread g 8 (PrimeAP.width q) (foldRow3 q g a mat) g

private theorem countCell_fold {q k s n a : ℕ} (hq : 0 < q) (hk : 0 < k) (ha : a < q) :
    (∑ j ∈ range k, countCell (k * q) s n (a + j * q)) = countCell q s n a := by
  classical
  unfold countCell
  rw [← card_biUnion]
  · congr 1
    ext i
    simp only [mem_biUnion, mem_range, mem_filter]
    constructor
    · rintro ⟨j, hj, hi, hmod⟩
      refine ⟨hi, ?_⟩
      have h1 : (s + i + 1) % (k * q) = a + j * q := hmod
      have h2 : (s + i + 1) % q = ((s + i + 1) % (k * q)) % q := (Nat.mod_mul_left_mod _ k q).symm
      change (s + i + 1) % q = a
      rw [h2, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · rintro ⟨hi, hmod⟩
      have h1 : (s + i + 1) % q = a := hmod
      have h2 : (s + i + 1) % (k * q) % q = a := by rw [Nat.mod_mul_left_mod, h1]
      let r := (s + i + 1) % (k * q)
      have hr : r < k * q := Nat.mod_lt _ (Nat.mul_pos hk hq)
      refine ⟨r / q, (Nat.div_lt_iff_lt_mul hq).mpr hr, hi, ?_⟩
      have hdiv := Nat.div_add_mod r q
      have hcomm : q * (r / q) = (r / q) * q := Nat.mul_comm _ _
      change r = a + r / q * q
      rw [show r % q = a from h2] at hdiv
      omega
  · intro j1 _ j2 _ hne
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    have e1 : Nat.mod (s + i + 1) (k * q) = a + j1 * q := (mem_filter.mp h1).2
    have e2 : Nat.mod (s + i + 1) (k * q) = a + j2 * q := (mem_filter.mp h2).2
    have hmul : j1 * q = j2 * q := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hq hmul)

private theorem count_cap_general {p n : ℕ} (hp : 0 < p) (hn : n ≤ 250 * p) (s c : ℕ) :
    countCell p s n c ≤ 251 := by
  have hle : countCell p s n c ≤ (Finset.range 251).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / p)
    · intro i hi
      dsimp only
      have ilt : i < n := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
      have hdiv : i / p < 250 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; omega)
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj hdiv
      dsimp only at hdiv
      have ei : (s + i + 1) % p = c := (Finset.mem_filter.mp hi).2
      have ej : (s + j + 1) % p = c := (Finset.mem_filter.mp hj).2
      have hmod : i % p = j % p :=
        Nat.ModEq.add_left_cancel' (s + 1)
          (by simpa only [Nat.ModEq, show s + 1 + i = s + i + 1 by omega, show s + 1 + j = s + j + 1 by omega] using ei.trans ej.symm)
      have di := Nat.div_add_mod i p
      have dj := Nat.div_add_mod j p
      rw [hdiv, hmod] at di; omega
  simpa using hle

theorem classBlock3_eq {q g : ℕ} {f : ℕ → ℕ} (hm : PrimeAP.Good q)
    (hg_lo : 8 ≤ g) (hg_hi : g ≤ if foldMod q ≤ 16 then 17 else 15)
    (a : SharedBand.Block g f)
    (hcap : ncycles (foldMod q) a.width ≤ maxCycles3 (foldMod q))
    (hgap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 500 * q)
    (c : ℕ) (hc : c < q) :
    classBlock3 q g c (permute3 (foldMod q) g (projectAuto3 (foldMod q) a)) =
      packed (PrimeAP.width q) (2 ^ g) (fun i => countCell q (f i) (f (i + 1) - f i) c) := by
  let p := foldMod q
  have hpm : ProjMod3 p := foldMod_good hm
  have hqpos : 0 < q := Group3.q_pos hm
  have hppos : 0 < p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpcap : p ≤ 2 ^ (degree3 p) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcell_p : ∀ i < 2 ^ g, ∀ r < p, countCell p (f i) (f (i + 1) - f i) r < 256 := by
    intro i hi r _
    have hgi := hgap i hi
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (count_cap_general (p := 9) (by decide) (by omega) (f i) r).trans_lt (by decide)
    · exact (count_cap_general (p := 10) (by decide) (by omega) (f i) r).trans_lt (by decide)
    · exact (count_cap_general (p := 14) (by decide) (by omega) (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
    · exact (count_cap_odd (by decide) (by decide) hgi (f i) r).trans_lt (by decide)
  have hwidth : 8 ≤ PrimeAP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hval, hperm⟩ := swaps3_ok hpm hg_lo hg_hi
  let entries := fun i => countCell p (f i) (f (i + 1) - f i)
  have hproj : projectAuto3 p a = packed (8 * p) (2 ^ g) (fun i => packed 8 p (entries i)) :=
    projectAuto3_eq hpm a hcap hcell_p
  have hfit_p (i : ℕ) (hi : i < 2 ^ g) : Fits 8 p (entries i) := fun r hr => hcell_p i hi r hr
  have hcol (r : ℕ) (hr : r < p) :
      Transpose.row g r (permute3 p g (projectAuto3 p a)) = packed 8 (2 ^ g) (fun i => entries i r) := by
    rw [hproj, permute3, Transpose.column hppos hpcap hr _ hval hperm entries hfit_p]
  have hfold : foldRow3 q g c (permute3 p g (projectAuto3 p a)) =
      packed 8 (2 ^ g) (fun i => countCell q (f i) (f (i + 1) - f i) c) := by
    unfold foldRow3
    by_cases h3 : q = 3
    · subst h3
      have hp9 : p = 9 := rfl
      rw [ite_eq_left rfl, hcol c (by omega), hcol (c + 3) (by omega), hcol (c + 6) (by omega),
        pack_add, pack_add]
      apply pack_congr; intro i _
      have cf := countCell_fold (q := 3) (k := 3) (s := f i) (n := f (i + 1) - f i) (by decide) (by decide) hc
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add,
        Nat.zero_mul, Nat.one_mul, Nat.add_zero] at cf
      exact cf
    · rw [ite_eq_right h3]
      by_cases h5 : q = 5
      · subst h5
        have hp10 : p = 10 := rfl
        rw [ite_eq_left rfl, hcol c (by omega), hcol (c + 5) (by omega), pack_add]
        apply pack_congr; intro i _
        have cf := countCell_fold (q := 5) (k := 2) (s := f i) (n := f (i + 1) - f i) (by decide) (by decide) hc
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add,
          Nat.zero_mul, Nat.one_mul, Nat.add_zero] at cf
        exact cf
      · rw [ite_eq_right h5]
        by_cases h7 : q = 7
        · subst h7
          have hp14 : p = 14 := rfl
          rw [ite_eq_left rfl, hcol c (by omega), hcol (c + 7) (by omega), pack_add]
          apply pack_congr; intro i _
          have cf := countCell_fold (q := 7) (k := 2) (s := f i) (n := f (i + 1) - f i) (by decide) (by decide) hc
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add,
            Nat.zero_mul, Nat.one_mul, Nat.add_zero] at cf
          exact cf
        · rw [ite_eq_right h7]
          have hpeq : p = q := by
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | omega | rfl
          have hcr := hcol c (hpeq ▸ hc)
          simpa only [entries, hpeq] using hcr
  have hfit_q : Fits 8 (2 ^ g) (fun i => countCell q (f i) (f (i + 1) - f i) c) := fun i hi =>
    (count_cap_odd hqpos (good_odd hm) (hgap i hi) (f i) c).trans_lt (by decide)
  rw [classBlock3, hfold, spread_eq (by decide : 0 < 8) hwidth g _ hfit_q]

def blockRowsAux (q g mat : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | c + 1, acc =>
    IntegerMachine.force (classBlock3 q g (res q c) mat) fun v =>
    blockRowsAux q g mat c (v :: acc)

private theorem blockRowsAux_eq (q g mat : ℕ) :
    ∀ (n : ℕ) (acc : List ℕ),
      blockRowsAux q g mat n acc = (List.range n).map (fun c => classBlock3 q g (res q c) mat) ++ acc
  | 0, acc => by simp [blockRowsAux]
  | n + 1, acc => by
    rw [blockRowsAux, IntegerMachine.force_eq, blockRowsAux_eq q g mat n, List.range_succ, List.map_append]
    simp

def zipShiftAdd (shift : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | l :: ls, r :: rs =>
    PrimeAP.FactorCyclo3.force3 (l + (r <<< shift)) fun v =>
    v :: zipShiftAdd shift ls rs

theorem zipShiftAdd_spec (shift : ℕ) :
    ∀ (ls rs : List ℕ), ls.length = rs.length →
      (zipShiftAdd shift ls rs).length = ls.length ∧
      ∀ i < ls.length, Streaming3.readAt (zipShiftAdd shift ls rs) i =
        Streaming3.readAt ls i + (Streaming3.readAt rs i <<< shift)
  | [], [], _ => by simp [zipShiftAdd]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, r :: rs, h => by
    simp only [List.length_cons] at h
    have ih := zipShiftAdd_spec shift ls rs (by omega)
    rw [zipShiftAdd, PrimeAP.FactorCyclo3.force3_eq]
    refine ⟨by simp [ih.1], ?_⟩
    intro i hi
    cases i with
    | zero => simp [Streaming3.readAt]
    | succ i =>
      simp only [List.length_cons] at hi
      simpa only [Streaming3.readAt, List.getD_cons_succ] using ih.2 i (by omega)

private def forceWith (x : ℕ) {α : Type} (f : (v : ℕ) → v = x → α) : α :=
  match x with
  | 0 => f 0 rfl
  | j + 1 => f (j + 1) rfl

private theorem forceWith_eq (x : ℕ) {α : Type} (f : (v : ℕ) → v = x → α) :
    forceWith x f = f x rfl := by
  cases x <;> rfl

private theorem e3_bound_hist (q j : ℕ) : e3 q j ≤ HistTile.bound := Nat.min_le_left ..

def singleBlock {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) : Bool × List ℕ :=
  if Nat.ble (ncycles (foldMod q) a.width) (maxCycles3 (foldMod q)) then
    IntegerMachine.force (permute3 (foldMod q) g (projectAuto3 (foldMod q) a)) fun mat =>
    Streaming3.forceList (blockRowsAux q g mat (size q) []) fun rows =>
    (true, rows)
  else (false, [])

theorem singleBlock_sound {q pos g : ℕ} {f : ℕ → ℕ} (hm : PrimeAP.Good q)
    (hg_lo : 8 ≤ g) (hg_hi : g ≤ if foldMod q ≤ 16 then 17 else 15)
    (a : SharedBand.Block g f) (hf : ∀ i, f i = e3 q (PrimeAP.baseBin q + pos + i))
    (hok : (singleBlock q a).1 = true) :
    (singleBlock q a).2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (singleBlock q a).2 c =
      packed (PrimeAP.width q) (2 ^ g) (fun i => hist3 q (res q c) (PrimeAP.baseBin q + pos + i)) := by
  unfold singleBlock at hok ⊢
  by_cases hcyc : Nat.ble (ncycles (foldMod q) a.width) (maxCycles3 (foldMod q)) = true
  · simp only [hcyc, ite_true, IntegerMachine.force_eq, Streaming3.forceList_eq] at hok ⊢
    have hcap : ncycles (foldMod q) a.width ≤ maxCycles3 (foldMod q) := Nat.ble_eq.mp hcyc
    have hgap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 500 * q := by
      intro i _; rw [hf, hf]; simpa only [Nat.add_assoc] using gap3 hm (PrimeAP.baseBin q + pos + i)
    rw [blockRowsAux_eq, List.append_nil]
    refine ⟨by simp, ?_⟩
    intro c hc
    have hread : Streaming3.readAt ((List.range (size q)).map (fun c => classBlock3 q g (res q c)
        (permute3 (foldMod q) g (projectAuto3 (foldMod q) a)))) c =
        classBlock3 q g (res q c) (permute3 (foldMod q) g (projectAuto3 (foldMod q) a)) := by
      simp [Streaming3.readAt, List.getD_eq_getElem?_getD, hc]
    rw [hread, classBlock3_eq hm hg_lo hg_hi a hcap hgap (res q c) (res_lt hm)]
    apply pack_congr; intro i _
    rw [hf, hf, hist3_eq (res_lt hm) (edge_gt_one3 hm (by omega))]
    simp only [Nat.add_assoc]
  · simp only [hcyc, Bool.false_eq_true, ite_false] at hok

noncomputable def singleR20 {k : ℕ} {f : ℕ → ℕ} (t : ℕ)
    (a : SharedBand.Block (8 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + i)) : Bool × List ℕ :=
  match hcol : collect3 source20 (k + 1) (2 * t) with
  | (false, _) => (false, [])
  | (true, w20) =>
    if hcond : Nat.ble a.width (2 ^ 14) = true ∧ fitsFine (8 + k) a.width w20 a.last = true then
      have hm : PrimeAP.Good 5 := by decide
      have halign : ∀ i ≤ 2 ^ (8 + k), e3 5 (startBinAt3 5 (2 * t) + 2 * i) = f i := by
        intro i _
        rw [hf i]
        exact e3_group_to_fine (r := 2) (by decide) (by decide) (by decide) t i
      have he : w20 = packed 96 (2 ^ (8 + k + 1)) (fun i => e3 5 (startBinAt3 5 (2 * t) + i)) := by
        have hc := collect3_eq hm source20 (k + 1) (2 * t) (by rw [hcol])
        rw [hcol] at hc
        have hdim : 256 * 2 ^ (k + 1) = 2 ^ (8 + k + 1) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]; ring_nf
        rwa [hdim] at hc
      let fast := (a.width == 96) && SingleGap.atMostOne a
      have hfast : fast = true → a.width = 96 ∧ a.width = 96 ∧ SingleGap.atMostOne a = true := fun h => by
        have h' := Bool.and_eq_true_iff.mp h
        exact ⟨beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.1, h'.2⟩
      forceWith (refineData (8 + k) a.width a.width w20 a.data fast) fun d20 hd20 =>
        let refined := refine1 a halign (fun i _ => e3_mono 5 (by omega))
          (fun i _ => e3_bound_hist 5 _) w20 he a.width le_rfl (Nat.ble_eq.mp hcond.1) hcond.2 fast hfast d20 hd20
        singleBlock 5 refined
    else (false, [])

theorem singleR20_sound {k : ℕ} {f : ℕ → ℕ} (hk : k ≤ 7) (t : ℕ)
    (a : SharedBand.Block (8 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + i))
    (hok : (singleR20 t a hf).1 = true) :
    (singleR20 t a hf).2.length = size 5 ∧
    ∀ c < size 5, Streaming3.readAt (singleR20 t a hf).2 c =
      packed (PrimeAP.width 5) (512 * 2 ^ k) (fun i => hist3 5 (res 5 c) (PrimeAP.baseBin 5 + 512 * t + i)) := by
  have hm : PrimeAP.Good 5 := by decide
  unfold singleR20 at hok ⊢
  dsimp only at hok ⊢
  revert hok; split
  · intro hok; exact Bool.noConfusion hok
  · rename_i w20 hcol; intro hok
    by_cases hcond : Nat.ble a.width (2 ^ 14) = true ∧ fitsFine (8 + k) a.width w20 a.last = true
    · simp only [dite_eq_left hcond, forceWith_eq] at hok ⊢
      have hg_hi : 8 + k + 1 ≤ if foldMod 5 ≤ 16 then 17 else 15 := by simp [foldMod]; omega
      have hidx : ∀ i, e3 5 (startBinAt3 5 (2 * t) + i) = e3 5 (PrimeAP.baseBin 5 + 512 * t + i) := by
        intro i; unfold startBinAt3; ring_nf
      have hstep := singleBlock_sound (pos := 512 * t) hm (by omega : 8 ≤ 8 + k + 1) hg_hi _ hidx hok
      have hlen : 2 ^ (8 + k + 1) = 512 * 2 ^ k := by
        rw [show 8 + k + 1 = 9 + k by omega, pow_add]; norm_num
      simpa only [hlen] using hstep
    · simp only [dite_eq_right hcond] at hok; exact Bool.noConfusion hok

noncomputable def singleR21 {k : ℕ} {f : ℕ → ℕ} (t : ℕ)
    (a : SharedBand.Block (8 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + i)) : Bool × List ℕ :=
  match hcol20 : collect3 source20 (k + 1) (2 * t) with
  | (false, _) => (false, [])
  | (true, w20) =>
    if h20 : Nat.ble a.width (2 ^ 14) = true ∧ fitsFine (8 + k) a.width w20 a.last = true then
      have halign20 : ∀ i ≤ 2 ^ (8 + k), e3 5 (startBinAt3 5 (2 * t) + 2 * i) = f i := by
        intro i _; rw [hf i]; exact e3_group_to_fine (r := 2) (by decide) (by decide) (by decide) t i
      have he20 : w20 = packed 96 (2 ^ (8 + k + 1)) (fun i => e3 5 (startBinAt3 5 (2 * t) + i)) := by
        have hc := collect3_eq (by decide : PrimeAP.Good 5) source20 (k + 1) (2 * t) (by rw [hcol20])
        rw [hcol20] at hc
        have hdim : 256 * 2 ^ (k + 1) = 2 ^ (8 + k + 1) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]; ring_nf
        rwa [hdim] at hc
      let fast20 := (a.width == 96) && SingleGap.atMostOne a
      have hf20 : fast20 = true → a.width = 96 ∧ a.width = 96 ∧ SingleGap.atMostOne a = true := fun h => by
        have h' := Bool.and_eq_true_iff.mp h
        exact ⟨beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.1, h'.2⟩
      forceWith (refineData (8 + k) a.width a.width w20 a.data fast20) fun d20 hd20 =>
        let r20 := refine1 a halign20 (fun i _ => e3_mono 5 (by omega))
          (fun i _ => e3_bound_hist 5 _) w20 he20 a.width le_rfl (Nat.ble_eq.mp h20.1) h20.2 fast20 hf20 d20 hd20
        match hcol21 : collect3 source21 (k + 2) (4 * t) with
        | (false, _) => (false, [])
        | (true, w21) =>
          if h21 : Nat.ble r20.width (2 ^ 14) = true ∧ fitsFine (8 + k + 1) r20.width w21 r20.last = true then
            have halign21 : ∀ i ≤ 2 ^ (8 + k + 1), e3 3 (startBinAt3 3 (4 * t) + 2 * i) = e3 5 (startBinAt3 5 (2 * t) + i) := by
              intro i _
              have idx : startBinAt3 3 (4 * t) + 2 * i = 2 * (startBinAt3 5 (2 * t) + i) := by
                unfold startBinAt3; change 7887808 + 256 * (4 * t) + 2 * i = 2 * (3943904 + 256 * (2 * t) + i); omega
              rw [idx]; exact e3_rate (r := 2) (by decide) (by decide) _
            have he21 : w21 = packed 96 (2 ^ (8 + k + 1 + 1)) (fun i => e3 3 (startBinAt3 3 (4 * t) + i)) := by
              have hc := collect3_eq (by decide : PrimeAP.Good 3) source21 (k + 2) (4 * t) (by rw [hcol21])
              rw [hcol21] at hc
              have hdim : 256 * 2 ^ (k + 2) = 2 ^ (8 + k + 1 + 1) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]; ring_nf
              rwa [hdim] at hc
            let fast21 := (r20.width == 96) && SingleGap.atMostOne r20
            have hf21 : fast21 = true → r20.width = 96 ∧ r20.width = 96 ∧ SingleGap.atMostOne r20 = true := fun h => by
              have h' := Bool.and_eq_true_iff.mp h
              exact ⟨beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.1, h'.2⟩
            forceWith (refineData (8 + k + 1) r20.width r20.width w21 r20.data fast21) fun d21 hd21 =>
              let r21 := refine1 r20 halign21 (fun i _ => e3_mono 3 (by omega))
                (fun i _ => e3_bound_hist 3 _) w21 he21 r20.width le_rfl (Nat.ble_eq.mp h21.1) h21.2 fast21 hf21 d21 hd21
              singleBlock 3 r21
          else (false, [])
    else (false, [])

theorem singleR21_sound {k : ℕ} {f : ℕ → ℕ} (hk : k ≤ 7) (t : ℕ)
    (a : SharedBand.Block (8 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + i))
    (hok : (singleR21 t a hf).1 = true) :
    (singleR21 t a hf).2.length = size 3 ∧
    ∀ c < size 3, Streaming3.readAt (singleR21 t a hf).2 c =
      packed (PrimeAP.width 3) (1024 * 2 ^ k) (fun i => hist3 3 (res 3 c) (PrimeAP.baseBin 3 + 1024 * t + i)) := by
  have hm : PrimeAP.Good 3 := by decide
  unfold singleR21 at hok ⊢
  dsimp only at hok ⊢
  revert hok; split
  · intro hok; exact Bool.noConfusion hok
  · rename_i w20 hcol20; intro hok
    by_cases h20 : Nat.ble a.width (2 ^ 14) = true ∧ fitsFine (8 + k) a.width w20 a.last = true
    · simp only [dite_eq_left h20, forceWith_eq] at hok ⊢
      revert hok; split
      · intro hok; exact Bool.noConfusion hok
      · rename_i w21 hcol21; intro hok
        split_ifs at hok ⊢ with h21
        have hg_hi : 8 + k + 1 + 1 ≤ if foldMod 3 ≤ 16 then 17 else 15 := by simp [foldMod]; omega
        have hidx : ∀ i, e3 3 (startBinAt3 3 (4 * t) + i) = e3 3 (PrimeAP.baseBin 3 + 1024 * t + i) := by
          intro i; unfold startBinAt3; ring_nf
        have hstep := singleBlock_sound (pos := 1024 * t) hm (by omega : 8 ≤ 8 + k + 1 + 1) hg_hi _ hidx hok
        have hlen : 2 ^ (8 + k + 1 + 1) = 1024 * 2 ^ k := by
          rw [show 8 + k + 1 + 1 = 10 + k by omega, pow_add]; norm_num
        simpa only [hlen] using hstep
    · simp only [dite_eq_right h20] at hok; exact Bool.noConfusion hok

theorem singleR19_sound {q k : ℕ} {f : ℕ → ℕ} (hq : q = 7 ∨ q = 11 ∨ q = 13) (hk : k ≤ 7) (t : ℕ)
    (a : SharedBand.Block (8 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + i))
    (hok : (singleBlock q a).1 = true) :
    (singleBlock q a).2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (singleBlock q a).2 c =
      packed (PrimeAP.width q) (256 * 2 ^ k) (fun i => hist3 q (res q c) (PrimeAP.baseBin q + 256 * t + i)) := by
  have hm : PrimeAP.Good q := by rcases hq with rfl | rfl | rfl <;> decide
  have hg_hi : 8 + k ≤ if foldMod q ≤ 16 then 17 else 15 := by rcases hq with rfl | rfl | rfl <;> simp [foldMod] <;> omega
  have hidx : ∀ i, f i = e3 q (PrimeAP.baseBin q + 256 * t + i) := by
    intro i; rw [hf i]; rcases hq with rfl | rfl | rfl <;> rfl
  have hstep := singleBlock_sound (pos := 256 * t) hm (by omega : 8 ≤ 8 + k) hg_hi a hidx hok
  have hlen : 2 ^ (8 + k) = 256 * 2 ^ k := by rw [pow_add]; norm_num
  simpa only [hlen] using hstep

theorem singleR18_sound {q k : ℕ} {f : ℕ → ℕ} (hq : q = 17 ∨ q = 19 ∨ q = 23) (hk_lo : 1 ≤ k) (hk : k ≤ 7) (t : ℕ)
    (a : SharedBand.Block (7 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + 2 * i))
    (hok : (singleBlock q a).1 = true) :
    (singleBlock q a).2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (singleBlock q a).2 c =
      packed (PrimeAP.width q) (128 * 2 ^ k) (fun i => hist3 q (res q c) (PrimeAP.baseBin q + 128 * t + i)) := by
  have hm : PrimeAP.Good q := by rcases hq with rfl | rfl | rfl <;> decide
  have hg_hi : 7 + k ≤ if foldMod q ≤ 16 then 17 else 15 := by rcases hq with rfl | rfl | rfl <;> simp [foldMod] <;> omega
  have hidx : ∀ i, f i = e3 q (PrimeAP.baseBin q + 128 * t + i) := by
    intro i; rw [hf i]
    have h1 : HistBank.startBinAt 9 t + 2 * i = 2 * (PrimeAP.baseBin q + 128 * t + i) := by
      unfold HistBank.startBinAt; rcases hq with rfl | rfl | rfl <;>
        (change 1971952 + 256 * t + 2 * i = 2 * (985976 + 128 * t + i); omega)
    rw [h1]
    exact e3_rate (r := 2) (by decide) (by rcases hq with rfl | rfl | rfl <;> decide) _
  have hstep := singleBlock_sound (pos := 128 * t) hm (by omega : 8 ≤ 7 + k) hg_hi a hidx hok
  have hlen : 2 ^ (7 + k) = 128 * 2 ^ k := by rw [pow_add]; norm_num
  simpa only [hlen] using hstep

theorem singleR17_sound {q k : ℕ} {f : ℕ → ℕ}
    (hq : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47) (hk_lo : 2 ≤ k) (hk : k ≤ 7) (t : ℕ)
    (a : SharedBand.Block (6 + k) f) (hf : ∀ i, f i = HistTile.e 9 (HistBank.startBinAt 9 t + 2 * (2 * i)))
    (hok : (singleBlock q a).1 = true) :
    (singleBlock q a).2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (singleBlock q a).2 c =
      packed (PrimeAP.width q) (64 * 2 ^ k) (fun i => hist3 q (res q c) (PrimeAP.baseBin q + 64 * t + i)) := by
  have hm : PrimeAP.Good q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hg_hi : 6 + k ≤ if foldMod q ≤ 16 then 17 else 15 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [foldMod] <;> omega
  have hidx : ∀ i, f i = e3 q (PrimeAP.baseBin q + 64 * t + i) := by
    intro i; rw [hf i]
    have h1 : HistBank.startBinAt 9 t + 2 * (2 * i) = 4 * (PrimeAP.baseBin q + 64 * t + i) := by
      unfold HistBank.startBinAt; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (change 1971952 + 256 * t + 2 * (2 * i) = 4 * (492988 + 64 * t + i); omega)
    rw [h1]
    exact e3_rate (r := 4) (by decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) _
  have hstep := singleBlock_sound (pos := 64 * t) hm (by omega : 8 ≤ 6 + k) hg_hi a hidx hok
  have hlen : 2 ^ (6 + k) = 64 * 2 ^ k := by rw [pow_add]; norm_num
  simpa only [hlen] using hstep

theorem assembled_exact {q N : ℕ} (hm : PrimeAP.Good q) (hN : PrimeAP.baseLength q ≤ N)
    (xs : List ℕ)
    (hacc : ∀ c < size q, Streaming3.readAt xs c =
      packed (PrimeAP.width q) N (fun i => hist3 q (res q c) (PrimeAP.baseBin q + i))) :
    ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c) (Streaming3.readAt xs c) := by
  intro c hc
  rw [hacc c hc]
  have hval : packed (PrimeAP.width q) N (fun i => hist3 q (res q c) (PrimeAP.baseBin q + i)) =
      (CP3 q 1 c).eval (2 ^ PrimeAP.width q) := by
    have hvan : ∀ i ≥ N, (CP3 q 1 c).coeff i = 0 := fun i hi => base_vanish3 hm hc (hN.trans hi)
    rw [PackedPower.eval_of_vanish _ _ N hvan]
    unfold packed word
    apply sum_congr rfl; intro i _
    have hcoeff := fine_coeff3 (k := 1) hm hc i
    simp only [one_mul] at hcoeff
    dsimp only; unfold hist3; rw [hcoeff]
  have hcap : PrimeAP.baseLength q ≤ PrimeAP.span q 1 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hwidth8 : 8 ≤ PrimeAP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt : (CP3 q 1 c).eval (2 ^ PrimeAP.width q) < (2 ^ PrimeAP.width q) ^ (PrimeAP.span q 1) := by
    rw [PackedPower.eval_of_vanish _ _ (PrimeAP.span q 1) (fun i hi => base_vanish3 hm hc (hcap.trans hi))]
    exact word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ =>
      (byte_fit3 hm hc i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth8))
  rw [hval]
  exact (Nat.mod_eq_of_lt hlt).symm

def sumList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumList xs

private theorem sumList_eq (xs : List ℕ) :
    sumList xs = ∑ c ∈ range xs.length, Streaming3.readAt xs c := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    rw [sumList, List.length_cons, Finset.sum_range_succ', ih, Nat.add_comm]
    simp [Streaming3.readAt]

def scalarFromList3 (q : ℕ) (xs : List ℕ) : ℕ :=
  spread (PrimeAP.depth q) (PrimeAP.width q) 64 (sumList xs) (PrimeAP.depth q)

theorem scalarFromList3_eq {q : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41)
    (xs : List ℕ) (hlen : xs.length = size q)
    (hex : ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c) (Streaming3.readAt xs c)) :
    scalarFromList3 q xs = (SP3 q 1).eval (2 ^ 64) := by
  have hdvd : q ∣ LogShort.wheel := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | omega
  let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
  have hsum_poly : SP3 q 1 = ∑ c ∈ range (size q), CP3 q 1 c := by
    classical
    unfold SP3 PackedPower.scalar CP3 tuplePoly3
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro t _
    have hcop : (AtomTuples.product t).Coprime q := by
      have hw : (AtomTuples.product t).Coprime LogShort.wheel := by
        unfold AtomTuples.product
        have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; simp [Fin.eq_zero x]
        rw [h1, Finset.prod_singleton]
        exact (t 0).prop.2
      exact Nat.Coprime.coprime_dvd_right hdvd hw
    have hc := (cls_spec hm hcop).1
    rw [Finset.sum_eq_single (cls q (AtomTuples.product t))]
    · rw [ite_eq_left ⟨hcop, rfl⟩]
    · intro c _ hne; rw [ite_eq_right (fun p => hne p.2.symm)]
    · intro hnot; exact (hnot (mem_range.mpr hc)).elim
  have hsum_eval : sumList xs = (SP3 q 1).eval (2 ^ PrimeAP.width q) := by
    rw [sumList_eq, hlen, hsum_poly, Polynomial.eval_finsetSum]
    apply sum_congr rfl; intro c hc
    exact first_exact3 hm r1 (mem_range.mp hc)
  have hlen_le : PrimeAP.baseLength q ≤ 2 ^ PrimeAP.depth q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hvan : ∀ i ≥ 2 ^ PrimeAP.depth q, (SP3 q 1).coeff i = 0 := by
    intro i hi
    rw [hsum_poly, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun c hc => base_vanish3 hm (mem_range.mp hc) (hlen_le.trans hi)
  have hfit : Fits (PrimeAP.width q) (2 ^ PrimeAP.depth q) (SP3 q 1).coeff := by
    intro i _
    rw [hsum_poly, Polynomial.finsetSum_coeff]
    have hle_sum : (∑ c ∈ range (size q), (CP3 q 1 c).coeff i) ≤ size q * 256 := by
      calc
        _ ≤ ∑ _c ∈ range (size q), 256 := Finset.sum_le_sum fun c hc => (byte_fit3 hm (mem_range.mp hc) i).le
        _ = size q * 256 := by simp
    have hbig : size q * 256 < 2 ^ PrimeAP.width q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hle_sum.trans_lt hbig
  have hwpos : 0 < PrimeAP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw64 : PrimeAP.width q ≤ 64 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [scalarFromList3, hsum_eval, PackedPower.eval_of_vanish _ _ (2 ^ PrimeAP.depth q) hvan]
  change spread (PrimeAP.depth q) (PrimeAP.width q) 64 (packed (PrimeAP.width q) (2 ^ PrimeAP.depth q) (SP3 q 1).coeff) (PrimeAP.depth q) = _
  rw [spread_eq hwpos hw64 (PrimeAP.depth q) _ hfit, PackedPower.eval_of_vanish _ _ (2 ^ PrimeAP.depth q) hvan]

def spreadChunksAuxOf (d cs w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x =>
    let lo := ScalarLayers.trim w cs x
    let hi := x >>> (w * cs)
    IntegerMachine.force (spread d w 64 lo d) fun c =>
    IntegerMachine.force hi fun hi =>
    c :: spreadChunksAuxOf d cs w k hi

private theorem spreadChunksAuxOf_spec {d cs w : ℕ} (hcs : cs = 2 ^ d) (hwpos : 0 < w) (hw64 : w ≤ 64) :
    ∀ (k : ℕ) (f : ℕ → ℕ), Fits w (k * cs) f →
      ChunkBoundedOf cs (spreadChunksAuxOf d cs w k (packed w (k * cs) f)) ∧
      chunkEvalOf cs (spreadChunksAuxOf d cs w k (packed w (k * cs) f)) = packed 64 (k * cs) f := by
  intro k
  induction k with
  | zero =>
    intro f _
    exact ⟨by simp [spreadChunksAuxOf, ChunkBoundedOf], by simp [spreadChunksAuxOf, chunkEvalOf, packed, word]⟩
  | succ k ih =>
    intro f hfit
    have hmul : (k + 1) * cs = cs + k * cs := by ring
    have hfit1 : Fits w cs f := fun i hi => hfit i (by omega)
    have hfit2 : Fits w (k * cs) (fun i => f (cs + i)) := fun i hi => hfit (cs + i) (by omega)
    have hsp := split_word w cs (k * cs) f hfit1
    have hlo : ScalarLayers.trim w cs (packed w ((k + 1) * cs) f) = packed w cs f := by
      rw [hmul, ScalarLayers.trim_eq, ← pow_mul, ← Nat.one_shiftLeft]
      exact hsp.1
    have hhi : packed w ((k + 1) * cs) f >>> (w * cs) =
        packed w (k * cs) (fun i => f (cs + i)) := by
      rw [hmul]; exact hsp.2
    have hspread : spread d w 64 (packed w cs f) d = packed 64 cs f := by
      rw [hcs]; exact spread_eq hwpos hw64 d f (hcs ▸ hfit1)
    have hfit64 : Fits 64 cs f := fun i hi =>
      (hfit1 i hi).trans_le (Nat.pow_le_pow_right (by decide) hw64)
    have hc_lt : packed 64 cs f < 2 ^ (64 * cs) := by
      rw [pow_mul]; exact word_bound (2 ^ 64) cs f (by decide) hfit64
    have hih := ih (fun i => f (cs + i)) hfit2
    unfold spreadChunksAuxOf
    dsimp only
    simp only [IntegerMachine.force_eq, hlo, hhi, hspread]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hc_lt
      · exact hih.1 z hm
    · simp only [chunkEvalOf, hih.2, Nat.shiftLeft_eq]
      rw [pow_mul, Nat.mul_comm _ ((2 ^ 64) ^ cs), hmul]
      exact (Packing.split (2 ^ 64) cs (k * cs) f).symm

def scalarChunks3 (q : ℕ) (xs : List ℕ) : List ℕ :=
  spreadChunksAuxOf 22 chunkSlots (PrimeAP.width q) ((PrimeAP.baseLength q + chunkSlots - 1) / chunkSlots) (sumList xs)

theorem scalarChunks3_eq {q : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41)
    (xs : List ℕ) (hlen : xs.length = size q)
    (hex : ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c) (Streaming3.readAt xs c)) :
    ChunkBounded (scalarChunks3 q xs) ∧ chunkEval (scalarChunks3 q xs) = (SP3 q 1).eval (2 ^ 64) := by
  let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
  have hsum_poly : SP3 q 1 = ∑ c ∈ range (size q), CP3 q 1 c := scalar_eq_classes_le41 hm hle 1
  have hsum_eval : sumList xs = (SP3 q 1).eval (2 ^ PrimeAP.width q) := by
    rw [sumList_eq, hlen, hsum_poly, Polynomial.eval_finsetSum]
    apply sum_congr rfl; intro c hc
    exact first_exact3 hm r1 (mem_range.mp hc)
  have haux : ∀ (cs : ℕ), cs = 2 ^ 22 →
      let k := (PrimeAP.baseLength q + cs - 1) / cs
      ChunkBoundedOf cs (spreadChunksAuxOf 22 cs (PrimeAP.width q) k (sumList xs)) ∧
      chunkEvalOf cs (spreadChunksAuxOf 22 cs (PrimeAP.width q) k (sumList xs)) = (SP3 q 1).eval (2 ^ 64) := by
    intro cs hcs k
    have hcs_pos : 0 < cs := by rw [hcs]; decide
    have hbl_le : PrimeAP.baseLength q ≤ k * cs := by
      dsimp [k]
      have := Nat.lt_div_mul_add (a := PrimeAP.baseLength q + cs - 1) hcs_pos
      omega
    have hvan : ∀ i ≥ k * cs, (SP3 q 1).coeff i = 0 := by
      intro i hi
      rw [hsum_poly, Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun c hc => base_vanish3 hm (mem_range.mp hc) (hbl_le.trans hi)
    have hfit : Fits (PrimeAP.width q) (k * cs) (SP3 q 1).coeff := by
      intro i _
      rw [hsum_poly, Polynomial.finsetSum_coeff]
      have hle_sum : (∑ c ∈ range (size q), (CP3 q 1 c).coeff i) ≤ size q * 256 := by
        calc
          _ ≤ ∑ _c ∈ range (size q), 256 := Finset.sum_le_sum fun c hc => (byte_fit3 hm (mem_range.mp hc) i).le
          _ = size q * 256 := by simp
      have hbig : size q * 256 < 2 ^ PrimeAP.width q := by
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hle_sum.trans_lt hbig
    have hwpos : 0 < PrimeAP.width q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hw64 : PrimeAP.width q ≤ 64 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hpack : sumList xs = packed (PrimeAP.width q) (k * cs) (SP3 q 1).coeff := by
      rw [hsum_eval, PackedPower.eval_of_vanish _ _ (k * cs) hvan]
    have hsp := spreadChunksAuxOf_spec hcs hwpos hw64 k (SP3 q 1).coeff hfit
    rw [hpack, PackedPower.eval_of_vanish _ _ (k * cs) hvan]
    exact hsp
  exact haux chunkSlots (by decide)

end PrimeAP.PrimeBand3

