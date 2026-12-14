import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.GroupRings

-- ============================================================================
-- 4. SwarGEven & EvenBand (SmallWindow 7-step + Transpose swaps7 + e_groupEven)
-- ============================================================================
namespace Even4AP.SwarGEven
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.SwarG

def km8 : ℕ → ℕ
  | 20 => 0xffff
  | 24 => 0xffff
  | 28 => 0xffffff
  | 36 => 0xffffffff
  | 40 => 0xffffffff
  | 44 => 0xffffffffff
  | 48 => 0xffffffffff
  | 52 => 0xffffffffffff
  | 56 => 0xffffffffffff
  | 60 => 0xffffffffffffff
  | 68 => 0xffffffffffffffff
  | 72 => 0xffffffffffffffff
  | 76 => 0xffffffffffffffff
  | 80 => 0xffffffffffffffff
  | 84 => 0xffffffffffffffff
  | 88 => 0xffffffffffffffff
  | 92 => 0xffffffffffffffff
  | 96 => 0xffffffffffffffff
  | 100 => 0xffffffffffffffff
  | 104 => 0xffffffffffffffff
  | _ => 0
def mm8 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0x0
  | 36 => 0x0
  | 40 => 0x0
  | 44 => 0x0
  | 48 => 0x0
  | 52 => 0x0
  | 56 => 0x0
  | 60 => 0x0
  | 68 => 0x0
  | 72 => 0x0
  | 76 => 0xff0000000000000000
  | 80 => 0xff0000000000000000
  | 84 => 0xffff0000000000000000
  | 88 => 0xffff0000000000000000
  | 92 => 0xffffff0000000000000000
  | 96 => 0xffffff0000000000000000
  | 100 => 0xffffffff0000000000000000
  | 104 => 0xffffffff0000000000000000
  | _ => 0
def km4 : ℕ → ℕ
  | 20 => 0xffff
  | 24 => 0xffff
  | 28 => 0xffffff
  | 36 => 0xffffffff
  | 40 => 0xffffffff
  | 44 => 0xffffffff
  | 48 => 0xffffffff
  | 52 => 0xffffffff
  | 56 => 0xffffffff
  | 60 => 0xffffffff
  | 68 => 0xffffffff
  | 72 => 0xffffffff
  | 76 => 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 80 => 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 84 => 0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 88 => 0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 92 => 0xffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 96 => 0xffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 100 => 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 104 => 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | _ => 0
def mm4 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0x0
  | 36 => 0x0
  | 40 => 0x0
  | 44 => 0xff00000000
  | 48 => 0xff00000000
  | 52 => 0xffff00000000
  | 56 => 0xffff00000000
  | 60 => 0xffffff00000000
  | 68 => 0xffffffff00000000
  | 72 => 0xffffffff00000000
  | 76 => 0xffffffff00000000
  | 80 => 0xffffffff00000000
  | 84 => 0xffffffff00000000
  | 88 => 0xffffffff00000000
  | 92 => 0xffffffff00000000
  | 96 => 0xffffffff00000000
  | 100 => 0xffffffff00000000
  | 104 => 0xffffffff00000000
  | _ => 0
def km2 : ℕ → ℕ
  | 20 => 0xffff
  | 24 => 0xffff
  | 28 => 0xffff
  | 36 => 0xffff
  | 40 => 0xffff
  | 44 => 0xff000000000000000000000000000000000000000000000000000000000000ffff
  | 48 => 0xff000000000000000000000000000000000000000000000000000000000000ffff
  | 52 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 56 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 60 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 68 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 72 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 76 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 80 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 84 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 88 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 92 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 96 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 100 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 104 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | _ => 0
def mm2 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0xff0000
  | 36 => 0xffff0000
  | 40 => 0xffff0000
  | 44 => 0xffff0000
  | 48 => 0xffff0000
  | 52 => 0xffff0000
  | 56 => 0xffff0000
  | 60 => 0xff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 68 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 72 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 76 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 80 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 84 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 88 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 92 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 96 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 100 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 104 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | _ => 0
def km1 : ℕ → ℕ
  | 20 => 0xff
  | 24 => 0xff
  | 28 => 0xff000000000000000000000000000000ff
  | 36 => 0xff000000000000000000000000000000ff
  | 40 => 0xff000000000000000000000000000000ff
  | 44 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 48 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 52 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 56 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 60 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 68 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 72 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 76 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 80 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 84 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 88 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 92 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 96 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 100 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 104 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | _ => 0
def mm1 : ℕ → ℕ
  | 20 => 0xff00
  | 24 => 0xff00
  | 28 => 0xff00
  | 36 => 0xff000000000000000000000000000000ff00
  | 40 => 0xff000000000000000000000000000000ff00
  | 44 => 0xff000000000000000000000000000000ff00
  | 48 => 0xff000000000000000000000000000000ff00
  | 52 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 56 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 60 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 68 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 72 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 76 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 80 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 84 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 88 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 92 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 96 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 100 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 104 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | _ => 0

def stepEven (s km mm x : ℕ) := (x &&& km) ||| ((x &&& mm) <<< s)

def scatterEven (q ak am bk bm ck cm dk dm x : ℕ) :=
  let u := if 8 < (q - 1) / 8 then stepEven 448 ak am x else x
  let z := if 4 < (q - 1) / 8 then stepEven 224 bk bm u else u
  let y := if 2 < (q - 1) / 8 then stepEven 112 ck cm z else z
  if 1 < (q - 1) / 8 then stepEven 56 dk dm y else y

private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) := if Nat.beq x 0 then f 0 else f x

private def groupWordEven (q w b hits out x r : ℕ) :=
  (repeatBits q b ((x >>> r) &&& hits) >>> (w - q)) &&& out

def residueTailEven (q w b op pat x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let r := 8 * ((q - 1) / 8) + j
    ((project q w b op pat r x) <<< (8 * Nat.mod (r + 1) q)) + residueTailEven q w b op pat x j

def emitEven (q ak am bk bm ck cm dk dm : ℕ) (load : ℕ → ℕ) (r : ℕ) :=
  scatterEven q ak am bk bm ck cm dk dm (load r) <<< (8 * (r + 1))

def rawEven (q w b n op pat x : ℕ) :=
  forceNat (op * km8 q) fun ak => forceNat (op * mm8 q) fun am =>
  forceNat (op * km4 q) fun bk => forceNat (op * mm4 q) fun bm =>
  forceNat (op * km2 q) fun ck => forceNat (op * mm2 q) fun cm =>
  forceNat (op * km1 q) fun dk => forceNat (op * mm1 q) fun dm =>
  gather (emitEven q ak am bk bm ck cm dk dm (fun r => GroupCounts.collect q b n r ((q - 1) / 8) pat x)) 8 +
    residueTailEven q w b op pat x (q - 8 * ((q - 1) / 8))

def readyEven (q w b _n op pat x : ℕ) :=
  forceNat x fun x => forceNat op fun op => forceNat pat fun pat =>
  forceNat (op * km8 q) fun ak => forceNat (op * mm8 q) fun am =>
  forceNat (op * km4 q) fun bk => forceNat (op * mm4 q) fun bm =>
  forceNat (op * km2 q) fun ck => forceNat (op * mm2 q) fun cm =>
  forceNat (op * km1 q) fun dk => forceNat (op * mm1 q) fun dm =>
  forceNat (pat * ones 8 ((q - 1) / 8)) fun hits => forceNat (op * ((1 <<< (8 * ((q - 1) / 8))) - 1)) fun finish =>
  gather (emitEven q ak am bk bm ck cm dk dm (groupWordEven q w b hits finish x)) 8 +
    residueTailEven q w b op pat x (q - 8 * ((q - 1) / 8))

private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  unfold forceNat; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

private theorem dist_shl (u v s : ℕ) : (u ||| v) <<< s = (u <<< s) ||| (v <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_or, Bool.and_or_distrib_left]

private theorem stepEven_or (s km mm x y : ℕ) : stepEven s km mm (x ||| y) = stepEven s km mm x ||| stepEven s km mm y := by
  unfold stepEven
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, dist_shl]
  ac_rfl

private theorem scatterEven_or (q ak am bk bm ck cm dk dm x y : ℕ) :
    scatterEven q ak am bk bm ck cm dk dm (x ||| y) =
      scatterEven q ak am bk bm ck cm dk dm x ||| scatterEven q ak am bk bm ck cm dk dm y := by
  unfold scatterEven
  split_ifs <;> simp only [stepEven_or]

private theorem append_bitsEven {s : ℕ} (lo hi : ℕ) (fit : lo < 2 ^ s) : lo + (hi <<< s) = lo ||| (hi <<< s) := by
  rw [show lo + (hi <<< s) = 2 ^ s * hi + lo by rw [Nat.shiftLeft_eq]; ring]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_two_pow_mul_add _ fit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j < s
  · simp [hj, show ¬ s ≤ j by omega]
  · have lo0 : lo.testBit j = false := Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj, lo0, show s ≤ j by omega]

private theorem append_byteEven (w k : ℕ) (v : ℕ → ℕ) (fit : Fits w k v) :
    packed w (k + 1) v = packed w k v ||| (v k <<< (w * k)) := by
  apply Eq.trans _ (append_bitsEven (packed w k v) (v k) (packed_lt _ _ _ fit))
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

set_option maxHeartbeats 0 in
private theorem unit_bitEven {q : ℕ} (hm : Even4AP.Good20 q) : ∀ j : Fin ((q - 1) / 8), ∀ t : Fin 8,
    scatterEven q (km8 q) (mm8 q) (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (1 <<< (8 * j.val + t.val)) =
      1 <<< (64 * j.val + t.val) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scatterEven_zero (q ak am bk bm ck cm dk dm : ℕ) : scatterEven q ak am bk bm ck cm dk dm 0 = 0 := by
  unfold scatterEven stepEven; split_ifs <;> simp

private theorem dis_or_shl (a k s : ℕ) (hk : a < 2 ^ k) :
    (a + (1 <<< k)) <<< s = (a <<< s) ||| (1 <<< (s + k)) := by
  rw [Nat.add_comm a _, show (1 <<< k) + a = a + (1 <<< k) by omega, append_bitsEven a 1 (by simpa using hk)]
  rw [dist_shl, show (1 <<< k) <<< s = 1 <<< (s + k) by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, ← pow_add, Nat.add_comm k s]]

private theorem unit_byteEven {q : ℕ} (hm : Even4AP.Good20 q) (j : ℕ) (hj : j < (q - 1) / 8)
    (a : ℕ) (ha : a < 256) :
    scatterEven q (km8 q) (mm8 q) (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (a <<< (8 * j)) =
      a <<< (64 * j) := by
  let pref := fun k => ∑ t ∈ range k, if a.testBit t then 1 <<< t else 0
  have pref_lt (k : ℕ) : pref k < 2 ^ k := by
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      dsimp [pref] at ih ⊢; rw [sum_range_succ]; split_ifs
      · rw [Nat.one_shiftLeft, pow_succ]; omega
      · rw [Nat.add_zero, pow_succ]; omega
  have pref_ok (k : ℕ) : scatterEven q (km8 q) (mm8 q) (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (pref k <<< (8 * j)) =
      pref k <<< (64 * j) := by
    induction k with
    | zero => simp [pref, scatterEven_zero]
    | succ k ih =>
      dsimp [pref] at ih ⊢; rw [sum_range_succ]; split_ifs with hb
      · by_cases hk8 : k < 8
        · rw [dis_or_shl _ _ _ (pref_lt k), scatterEven_or, ih, dis_or_shl _ _ _ (pref_lt k),
            unit_bitEven hm ⟨j, hj⟩ ⟨k, hk8⟩]
        · have hz : a.testBit k = false :=
            Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)))
          simp [hz] at hb
      · simp [ih]
  have h8 : pref 8 = a := by
    apply Nat.eq_of_testBit_eq; intro t
    have hbit (k : ℕ) : (pref k).testBit t = (decide (t < k) && a.testBit t) := by
      induction k with
      | zero => simp [pref]
      | succ k ih =>
        dsimp [pref] at ih ⊢; rw [sum_range_succ]
        by_cases htk : t = k
        · subst t; split_ifs with hb
          · have hpe : pref k + 1 <<< k = pref k ||| 1 <<< k := by
              simpa [Nat.one_shiftLeft] using append_bitsEven (pref k) 1 (pref_lt k)
            rw [hpe, Nat.testBit_or, Nat.testBit_shiftLeft]
            simp [hb, Nat.testBit_lt_two_pow (pref_lt k)]
          · have hz : (pref k).testBit k = false := Nat.testBit_lt_two_pow (pref_lt k)
            dsimp [pref] at hz
            simp [hb, hz]
        · split_ifs with hb
          · have hpe : pref k + 1 <<< k = pref k ||| 1 <<< k := by
              simpa [Nat.one_shiftLeft] using append_bitsEven (pref k) 1 (pref_lt k)
            have hih : (pref k).testBit t = (decide (t < k) && a.testBit t) := ih
            rw [hpe, Nat.testBit_or, Nat.testBit_shiftLeft, hih]
            have hne : ¬ (k ≤ t ∧ t - k = 0) := by omega
            by_cases htk' : t < k
            · have htk1 : t < k + 1 := by omega
              have hnle : ¬ k ≤ t := by omega
              simp [htk', htk1, hnle]
            · have htk1 : ¬ t < k + 1 := by omega
              have h1t : (1 : ℕ).testBit (t - k) = false :=
                Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : t - k ≠ 0))
              simp [htk', htk1, h1t]
          · by_cases htk' : t < k
            · have htk1 : t < k + 1 := by omega
              simp [ih, htk', htk1]
            · have htk1 : ¬ t < k + 1 := by omega
              simp [ih, htk', htk1]
    rw [hbit 8]
    by_cases ht8 : t < 8
    · simp [ht8]
    · have ha0 : a.testBit t = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ t)))
      simp [ht8, ha0]
  rw [← h8]; exact pref_ok 8

theorem scatterEven_bytes {q : ℕ} (hm : Even4AP.Good20 q) (k : ℕ) (hk : k ≤ (q - 1) / 8)
    (f : ℕ → ℕ) (hf : Fits 8 k f) :
    scatterEven q (km8 q) (mm8 q) (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (packed 8 k f) = packed 64 k f := by
  induction k with
  | zero => simp [packed, word, scatterEven_zero]
  | succ k ih =>
    have smaller : Fits 8 k f := fun i hi => hf i (by omega)
    rw [append_byteEven 8 k f smaller, scatterEven_or, ih (by omega) smaller,
      append_byteEven 64 k f (fun i hi => (smaller i hi).trans_le (by decide : 2 ^ 8 ≤ 2 ^ 64))]
    exact congrArg (fun z => packed 64 k f ||| z) (unit_byteEven hm k (by omega) (f k) (hf k (by omega)))

private theorem stepEven_fields {w s n km mm : ℕ} (wp : 0 < w)
    (hkm : km < 2 ^ w) (hmm : mm * 2 ^ s < 2 ^ w)
    (f : ℕ → ℕ) (fit : Fits w n f) :
    stepEven s (ones w n * km) (ones w n * mm) (packed w n f) = packed w n (fun i => stepEven s km mm (f i)) := by
  have hmml : mm < 2 ^ w := (Nat.le_mul_of_pos_right mm (Nat.two_pow_pos s)).trans_lt hmm
  have fk : Fits w n (fun i => f i &&& km) := fun _ _ => Nat.and_lt_two_pow _ hkm
  have fs : Fits w n (fun i => (f i &&& mm) <<< s) := fun _ _ => by
    dsimp only; rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hmm
  have ek : packed w n f &&& (ones w n * km) = packed w n (fun i => f i &&& km) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hkm)]
  have em : (packed w n f &&& (ones w n * mm)) <<< s = packed w n (fun i => (f i &&& mm) <<< s) := by
    rw [constant_eq _ _ _ wp, word_and wp _ _ fit (fun _ _ => hmml), Nat.shiftLeft_eq, pack_scale]
    exact pack_congr _ _ (fun _ _ => (Nat.shiftLeft_eq ..).symm)
  rw [stepEven, ek, em, packed_or wp fk fs]
  rfl

theorem scatterEven_fields {q w n : ℕ} (hm : Even4AP.Good20 q) (shape : 8 * q ≤ w)
    (f : ℕ → ℕ) (fit : Fits (8 * ((q - 1) / 8)) n f) :
    scatterEven q (ones w n * km8 q) (ones w n * mm8 q) (ones w n * km4 q) (ones w n * mm4 q)
      (ones w n * km2 q) (ones w n * mm2 q) (ones w n * km1 q) (ones w n * mm1 q) (packed w n f) =
      packed w n (fun i => scatterEven q (km8 q) (mm8 q) (km4 q) (mm4 q) (km2 q) (mm2 q) (km1 q) (mm1 q) (f i)) := by
  have bounds : km8 q < 2 ^ (8 * q) ∧ mm8 q * 2 ^ 448 < 2 ^ (8 * q) ∧
      km4 q < 2 ^ (8 * q) ∧ mm4 q * 2 ^ 224 < 2 ^ (8 * q) ∧
      km2 q < 2 ^ (8 * q) ∧ mm2 q * 2 ^ 112 < 2 ^ (8 * q) ∧
      km1 q < 2 ^ (8 * q) ∧ mm1 q * 2 ^ 56 < 2 ^ (8 * q) ∧
      8 * ((q - 1) / 8) ≤ 8 * q ∧ 0 < q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hk8, hm8, hk4, hm4, hk2, hm2, hk1, hm1, hle, qp⟩ := bounds
  have wp : 0 < w := by omega
  have pow_w := Nat.pow_le_pow_right (by decide : 0 < 2) shape
  have hk8w : km8 q < 2 ^ w := hk8.trans_le pow_w
  have hm8w : mm8 q * 2 ^ 448 < 2 ^ w := hm8.trans_le pow_w
  have hk4w : km4 q < 2 ^ w := hk4.trans_le pow_w
  have hm4w : mm4 q * 2 ^ 224 < 2 ^ w := hm4.trans_le pow_w
  have hk2w : km2 q < 2 ^ w := hk2.trans_le pow_w
  have hm2w : mm2 q * 2 ^ 112 < 2 ^ w := hm2.trans_le pow_w
  have hk1w : km1 q < 2 ^ w := hk1.trans_le pow_w
  have hm1w : mm1 q * 2 ^ 56 < 2 ^ w := hm1.trans_le pow_w
  have fit0 : Fits w n f := fun i hi => (fit i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (hle.trans shape))
  let f1 := fun i => if 8 < (q - 1) / 8 then stepEven 448 (km8 q) (mm8 q) (f i) else f i
  have fit1 : Fits w n f1 := fun i hi => by
    dsimp [f1]; split_ifs
    · rw [stepEven]
      exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hk8w) (by rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hm8w)
    · exact fit0 i hi
  let f2 := fun i => if 4 < (q - 1) / 8 then stepEven 224 (km4 q) (mm4 q) (f1 i) else f1 i
  have fit2 : Fits w n f2 := fun i hi => by
    dsimp [f2]; split_ifs
    · rw [stepEven]
      exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hk4w) (by rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hm4w)
    · exact fit1 i hi
  let f3 := fun i => if 2 < (q - 1) / 8 then stepEven 112 (km2 q) (mm2 q) (f2 i) else f2 i
  have fit3 : Fits w n f3 := fun i hi => by
    dsimp [f3]; split_ifs
    · rw [stepEven]
      exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hk2w) (by rw [Nat.shiftLeft_eq]; exact (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt hm2w)
    · exact fit2 i hi
  have e0 : (if 8 < (q - 1) / 8 then stepEven 448 (ones w n * km8 q) (ones w n * mm8 q) (packed w n f) else packed w n f) = packed w n f1 := by
    by_cases a : 8 < (q - 1) / 8
    · dsimp only [f1]; simp only [a, ite_true]; exact stepEven_fields wp hk8w hm8w f fit0
    · simp only [a, ite_false, f1]
  have e1 : (if 4 < (q - 1) / 8 then stepEven 224 (ones w n * km4 q) (ones w n * mm4 q) (packed w n f1) else packed w n f1) = packed w n f2 := by
    by_cases a : 4 < (q - 1) / 8
    · dsimp only [f2]; simp only [a, ite_true]; exact stepEven_fields wp hk4w hm4w f1 fit1
    · simp only [a, ite_false, f2]
  have e2 : (if 2 < (q - 1) / 8 then stepEven 112 (ones w n * km2 q) (ones w n * mm2 q) (packed w n f2) else packed w n f2) = packed w n f3 := by
    by_cases a : 2 < (q - 1) / 8
    · dsimp only [f3]; simp only [a, ite_true]; exact stepEven_fields wp hk2w hm2w f2 fit2
    · simp only [a, ite_false, f3]
  have e3 : (if 1 < (q - 1) / 8 then stepEven 56 (ones w n * km1 q) (ones w n * mm1 q) (packed w n f3) else packed w n f3) =
      packed w n (fun i => if 1 < (q - 1) / 8 then stepEven 56 (km1 q) (mm1 q) (f3 i) else f3 i) := by
    by_cases a : 1 < (q - 1) / 8
    · simp only [a, ite_true]; exact stepEven_fields wp hk1w hm1w f3 fit3
    · simp only [a, ite_false]
  unfold scatterEven
  dsimp only
  rw [e0, e1, e2, e3]

private theorem gather_sumEven (f : ℕ → ℕ) (k : ℕ) : gather f k = ∑ r ∈ range k, f r := by
  induction k with
  | zero => simp [gather]
  | succ k ih => rw [gather, ih, sum_range_succ, Nat.add_comm (f k)]

private theorem sum_rowsEven (w n k : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ range k, packed w n (f r)) = packed w n (fun i => ∑ r ∈ range k, f r i) := by
  unfold packed word; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_mul]

private theorem blocksEven (K : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, ∑ j ∈ range K, f (r + 8 * j)) = ∑ r ∈ range (8 * K), f r := by
  rw [sum_comm]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    exact congrArg (fun t => (∑ r ∈ range (8 * k), f r) + t) (sum_congr rfl (fun r _ => by rw [Nat.add_comm r]))

theorem inversesEven {q : ℕ} (qp : 0 < q) :
    (∀ r < q, residue q (Nat.mod (r + 1) q) = r) ∧
    (∀ c < q, Nat.mod (residue q c + 1) q = c) := by
  have mod_add_r (a : ℕ) : Nat.mod (a + q) q = Nat.mod a q := by exact Nat.add_mod_right a q
  have mod_add_l (a : ℕ) : Nat.mod (q + a) q = Nat.mod a q := by exact Nat.add_mod_left q a
  have mod_lt {a : ℕ} (ha : a < q) : Nat.mod a q = a := by exact Nat.mod_eq_of_lt ha
  have mod_q : Nat.mod q q = 0 := by exact Nat.mod_self q
  constructor
  · intro r hr
    unfold residue
    by_cases h : r + 1 < q
    · have h1 : Nat.mod (r + 1) q = r + 1 := mod_lt h
      rw [h1, show r + 1 + q - 1 = r + q by omega, mod_add_r, mod_lt hr]
    · have hrq : r + 1 = q := by omega
      rw [hrq, mod_q, Nat.zero_add, mod_lt (by omega : q - 1 < q)]
      omega
  · intro c hc
    unfold residue
    by_cases h : c = 0
    · subst h
      rw [Nat.zero_add, mod_lt (by omega : q - 1 < q), show q - 1 + 1 = q by omega, mod_q]
    · have h1 : c + q - 1 = q + (c - 1) := by omega
      rw [h1, mod_add_l, mod_lt (by omega : c - 1 < q), show c - 1 + 1 = c by omega, mod_lt hc]

private theorem arrangedEven (q : ℕ) (qp : 0 < q) (f : ℕ → ℕ) :
    (∑ r ∈ range 8, (packed 64 ((q - 1) / 8) (fun j => f (r + 8 * j))) <<< (8 * (r + 1))) +
      (∑ j ∈ range (q - 8 * ((q - 1) / 8)), f (8 * ((q - 1) / 8) + j) <<< (8 * Nat.mod (8 * ((q - 1) / 8) + j + 1) q)) =
    ∑ r ∈ range q, f r <<< (8 * Nat.mod (r + 1) q) := by
  let K := (q - 1) / 8
  have h8k : 8 * K < q := by omega
  have outer (r : ℕ) (hr : r < 8) :
      (packed 64 K (fun j => f (r + 8 * j))) <<< (8 * (r + 1)) =
        ∑ j ∈ range K, f (r + 8 * j) <<< (8 * (r + 8 * j + 1)) := by
    unfold packed word
    simp only [Nat.shiftLeft_eq, sum_mul, mul_assoc]
    apply sum_congr rfl; intro j _
    rw [← pow_mul, ← pow_add, show 64 * j + 8 * (r + 1) = 8 * (r + 8 * j + 1) by omega]
  have mod1 (r : ℕ) (hr : r < 8 * K) : Nat.mod (r + 1) q = r + 1 := Nat.mod_eq_of_lt (by omega)
  have part1 : (∑ r ∈ range 8, (packed 64 K (fun j => f (r + 8 * j))) <<< (8 * (r + 1))) =
      ∑ r ∈ range (8 * K), f r <<< (8 * Nat.mod (r + 1) q) := by
    calc
      _ = ∑ r ∈ range 8, ∑ j ∈ range K, f (r + 8 * j) <<< (8 * (r + 8 * j + 1)) :=
          sum_congr rfl (fun r hr => outer r (mem_range.mp hr))
      _ = ∑ r ∈ range (8 * K), f r <<< (8 * (r + 1)) := blocksEven K (fun t => f t <<< (8 * (t + 1)))
      _ = ∑ r ∈ range (8 * K), f r <<< (8 * Nat.mod (r + 1) q) :=
          sum_congr rfl (fun r hr => by rw [mod1 r (mem_range.mp hr)])
  rw [part1, ← sum_range_add, Nat.add_sub_of_le h8k.le]

private theorem rotateEven (q : ℕ) (qp : 0 < q) (f : ℕ → ℕ) :
    (∑ r ∈ range q, f r <<< (8 * Nat.mod (r + 1) q)) = packed 8 q (fun c => f (residue q c)) := by
  unfold packed word
  simp only [Nat.shiftLeft_eq]
  apply sum_bij (fun r _ => Nat.mod (r + 1) q)
  · intro _ _; exact mem_range.mpr (Nat.mod_lt _ qp)
  · intro i hi j hj equ
    have h := congrArg (residue q) equ
    exact ((inversesEven qp).1 i (mem_range.mp hi)).symm.trans (h.trans ((inversesEven qp).1 j (mem_range.mp hj)))
  · intro c hc; exact ⟨residue q c, mem_range.mpr (by unfold residue; exact Nat.mod_lt _ qp), (inversesEven qp).2 c (mem_range.mp hc)⟩
  · intro r hr
    rw [← pow_mul]
    exact congrArg (fun a => f a * 2 ^ (8 * Nat.mod (r + 1) q)) ((inversesEven qp).1 r (mem_range.mp hr)).symm

theorem scatteredEven {q w n : ℕ} (hm : Even4AP.Good20 q) (shape : 8 * q ≤ w)
    (f : ℕ → ℕ → ℕ) (fit : ∀ i < n, Fits 8 ((q - 1) / 8) (f i)) :
    scatterEven q (ones w n * km8 q) (ones w n * mm8 q) (ones w n * km4 q) (ones w n * mm4 q)
      (ones w n * km2 q) (ones w n * mm2 q) (ones w n * km1 q) (ones w n * mm1 q)
      (packed w n (fun i => packed 8 ((q - 1) / 8) (f i))) = packed w n (fun i => packed 64 ((q - 1) / 8) (f i)) := by
  rw [scatterEven_fields hm shape _ (fun i hi => packed_lt _ _ _ (fit i hi))]
  exact pack_congr _ _ (fun i hi => scatterEven_bytes hm _ le_rfl (f i) (fit i hi))

theorem rawEven_eq {q b n : ℕ} (hm : Even4AP.Good20 q) (bp : 0 < b) (bc : b ≤ 256)
    (shape : 8 * q ≤ q * b) (f : ℕ → ℕ) (fit : Fits (q * b) n f)
    (ok : ∀ c < q, ∀ i < n, window q b (residue q c) (f i) < 256) :
    rawEven q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      packed (q * b) n (fun i => packed 8 q (fun c => window q b (residue q c) (f i))) := by
  let K := (q - 1) / 8
  let w := q * b
  let x := packed w n f
  let op := ones w n
  let pat := ones q (n * b)
  let win := fun i r => window q b r (f i)
  let col := fun r => GroupCounts.collect q b n r K pat x
  have qbig : 9 ≤ q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  have size : 8 * K ≤ q := by dsimp [K]; omega
  have num : 256 * ones 8 K < 2 ^ q := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have carry : b * ones 8 K < 2 ^ q := (Nat.mul_le_mul_right (ones 8 K) bc).trans_lt num
  have cap (r : ℕ) (hr : r < q) (i : ℕ) (hi : i < n) : win i r < 256 := by
    have h := ok (Nat.mod (r + 1) q) (Nat.mod_lt _ qp) i hi
    have same : residue q (Nat.mod (r + 1) q) = r := (inversesEven qp).1 r hr
    rwa [same] at h
  have plane (r : ℕ) (hr : r < 8) :
      emitEven q (op * km8 q) (op * mm8 q) (op * km4 q) (op * mm4 q)
        (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col r =
        packed w n (fun i => (packed 64 K (fun j => win i (r + 8 * j))) <<< (8 * (r + 1))) := by
    have key (j : ℕ) (hj : j < K) : r + 8 * j < q := by dsimp [K] at hj; omega
    have bounded (j : ℕ) (hj : j < K) (i : ℕ) (hi : i < n) : win i (r + 8 * j) < 256 :=
      cap _ (key j hj) i hi
    have eqn : col r = packed w n (fun i => packed 8 K (fun j => win i (r + 8 * j))) :=
      GroupCounts.collect_eq qp bp size key carry f fit bounded
    rw [emitEven, eqn, scatteredEven hm shape (fun i j => win i (r + 8 * j)) (fun i hi j hj => bounded j hj i hi)]
    simp only [Nat.shiftLeft_eq]
    exact pack_scale w n (fun i => packed 64 K (fun j => win i (r + 8 * j))) _
  have first :
      gather (emitEven q (op * km8 q) (op * mm8 q) (op * km4 q) (op * mm4 q)
        (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col) 8 =
      packed w n (fun i => ∑ r ∈ range 8, packed 64 K (fun j => win i (r + 8 * j)) <<< (8 * (r + 1))) := by
    rw [gather_sumEven]
    exact (sum_congr rfl (fun r hr => plane r (mem_range.mp hr))).trans (sum_rowsEven w n 8 _)
  have tail (k : ℕ) (hk : k ≤ q - 8 * K) :
      residueTailEven q w b op pat x k = packed w n (fun i => ∑ j ∈ range k,
        win i (8 * K + j) <<< (8 * Nat.mod (8 * K + j + 1) q)) := by
    induction k with
    | zero => simp [residueTailEven, packed, word]
    | succ j ih =>
      have hr : 8 * K + j < q := by omega
      have proj : project q w b op pat (8 * K + j) x = packed w n (fun i => win i (8 * K + j)) :=
        BinWindows.project_eq qbig bp bc hr f fit (cap _ hr)
      rw [residueTailEven, proj, ih (by omega), Nat.shiftLeft_eq, pack_scale, pack_add]
      apply pack_congr; intro i _
      rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
  simp only [rawEven, force_eq]
  change gather (emitEven q (op * km8 q) (op * mm8 q) (op * km4 q) (op * mm4 q)
      (op * km2 q) (op * mm2 q) (op * km1 q) (op * mm1 q) col) 8 +
    residueTailEven q w b op pat x (q - 8 * K) = _
  rw [first, tail _ le_rfl, pack_add]
  exact pack_congr _ _ (fun i _ => (arrangedEven q qp (win i)).trans (rotateEven q qp (win i)))

theorem readyEven_eq {q b n : ℕ} (hm : Even4AP.Good20 q) (bp : 0 < b) (bc : b ≤ 256)
    (shape : 8 * q ≤ q * b) (f : ℕ → ℕ) (fit : Fits (q * b) n f)
    (ok : ∀ c < q, ∀ i < n, window q b (residue q c) (f i) < 256) :
    readyEven q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      packed (q * b) n (fun i => packed 8 q (fun c => window q b (residue q c) (f i))) := by
  have e : readyEven q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) =
      rawEven q (q * b) b n (ones (q * b) n) (ones q (n * b)) (packed (q * b) n f) := by
    simp only [readyEven, rawEven, force_eq]; rfl
  exact e.trans (rawEven_eq hm bp bc shape f fit ok)

end Even4AP.SwarGEven

namespace Even4AP.EvenBand
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.RotateRows
open PrimePowerAP.SwapCore PrimePowerAP.Transpose PrimePowerAP.FastRows
open PrimePowerAP.SingleGap PrimePowerAP.SmallWindow PrimePowerAP.HistSieve PrimePowerAP.SharedBand
open Even4AP Even4AP.SwarGEven Even4AP.GroupEven Even4AP.HistBankEven

def projectedEven {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let b := tightCycles q a.width
  let w := q * b
  let p := 8 * q
  let r := remainder q (SieveBank.mu q) (ones 96 n) a.edges
  let addr := RotateRows.resize g 96 p r
  let v := RotateRows.resize g a.width w a.data
  let counts := readyEven q w b n (ones w n) (ones q (n * b)) v
  let rows := RotateRows.resize g w p counts
  load addr fun o => load (ones p n) fun op => orbitReady p op o (Nat.log2 q + 1) rows

theorem projectedEven_eq {q g : ℕ} {f : ℕ → ℕ} (hm : Good20 q) (a : SharedBand.Block g f)
    (cap : tightCycles q a.width ≤ 256)
    (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 250 * q) :
    projectedEven q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g
  let b := tightCycles q a.width
  let w := q * b
  let p := 8 * q
  let delta := fun i => f (i + 1) - f i
  let rem := fun i => Nat.mod (f i) q
  let pay := fun i => payload a.width (f i) 0 (delta i)
  let rel := fun i c => window q b (residue q c) (pay i)
  let row := fun i => packed 8 q (rel i)
  have limits : 9 ≤ q ∧ q ≤ 104 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  obtain ⟨ww, pw, _⟩ := tight_shape qp a.width
  change a.width ≤ w at ww
  change p ≤ w at pw
  have bc : b ≤ 256 := cap
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < 8) (le_max_left ..)
  have pp : 0 < p := by dsimp [p]; omega
  have wp : 0 < w := by omega
  have iw := a.minWidth
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (limits.2.trans (by decide))
  have rp : Fits p n rem := fun i _ => (rl i).trans_le ((Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [p]; omega : q ≤ p)))
  have ff : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _)
    (by have := a.span i hi; dsimp [delta]; omega)
  have wf : Fits w n pay := fun i hi => (ff i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ww)
  have absolute (i c : ℕ) (hi : i < n) : rel i c = countCell q (f i) (delta i) (Nat.mod (f i + c) q) :=
    window_at qp (by have := a.span i hi; change _ ≤ w; dsimp [delta]; omega) (a.span i hi)
  have ok (i : ℕ) (hi : i < n) : Fits 8 q (rel i) := by
    intro c hc; rw [absolute i c hi]
    exact (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have rp0 : Fits p n row := fun i hi => packed_lt 8 q _ (ok i hi)
  have rw0 : Fits w n row := fun i hi => (rp0 i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) pw)
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000000 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n := n) (fun i hi => a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 n) (packed 96 n f) = packed 96 n rem at rword
  have collected := readyEven_eq hm bp bc pw pay wf (fun c hc i hi => ok i hi c hc)
  have turned := orbit_eq qp rem (fun i _ => rl i) (Nat.log2 q + 1) (by have := Nat.log2_le_self q; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 q)).trans (Nat.log2_self_le qp.ne')) rel ok
  have cfinal (i c : ℕ) (hi : i < n) (hc : c < q) :
      cycle q (Nat.mod (rem i) (2 ^ (Nat.log2 q + 1))) (rel i) c = countCell q (f i) (delta i) c := by
    rw [small_mod ((rl i).trans Nat.lt_log2_self), cycle, absolute i _ hi, absolute_class qp hc]
  simp only [projectedEven, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [a.edges_eq, rword, a.data_eq, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay ff wf, collected,
    RotateRows.resize_eq wp g row rw0 rp0, turned]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => cfinal i c hi hc))

-- 4b. SingleGapEven
private theorem singleGap_cell {q s n c : ℕ} (hn : n ≤ 1) :
    countCell q s n c = if (n = 1 ∧ (s + 1).Coprime LogShort.wheel) ∧ Nat.mod (s + 1) q = c then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with zero | one
  · subst n; simp [countCell, active]
  · subst n
    simp only [countCell, active, Finset.filter_filter, Finset.range_one, Finset.card_filter,
      Finset.sum_singleton, Nat.add_zero]
    simp

private theorem singleGap_row {q w s n : ℕ} (qp : 0 < q) (hn : n ≤ 1) (cap : n + 49 ≤ w) :
    payload w s 0 n * 2 ^ (Nat.mod (s + 1) q * 8) = packed 8 q (countCell q s n) := by
  let z := Nat.mod (s + 1) q
  have hz : z < q := Nat.mod_lt _ qp
  rw [SingleGap.flag hn cap]
  by_cases keep : n = 1 ∧ (s + 1).Coprime LogShort.wheel
  · rw [ite_eq_left keep, one_mul]
    unfold packed word
    rw [sum_eq_single z]
    · rw [singleGap_cell hn, ite_eq_left (by exact ⟨keep, rfl⟩), one_mul, ← pow_mul]
      rw [Nat.mul_comm 8]
    · intro b hb ne
      have bad : ¬ ((n = 1 ∧ (s + 1).Coprime LogShort.wheel) ∧ Nat.mod (s + 1) q = b) := fun v => ne v.2.symm
      rw [singleGap_cell hn, ite_eq_right bad, zero_mul]
    · intro bad; exact (bad (mem_range.mpr hz)).elim
  · rw [ite_eq_right keep, zero_mul]
    symm; apply sum_eq_zero
    intro b _
    rw [singleGap_cell hn, ite_eq_right (fun h => keep h.1), zero_mul]

theorem singleGapEven_eq {q g : ℕ} {f : ℕ → ℕ} (hm : Good20 q) (a : SharedBand.Block g f)
    (gap : ∀ i < 2 ^ g, f (i + 1) - f i ≤ 1) :
    SingleGap.project q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g
  let w := 8 * q
  let p := max 96 w
  let rem := fun i => Nat.mod (f i + 1) q
  let addr := fun i => rem i * 8
  let pay := fun i => payload a.width (f i) 0 (f (i + 1) - f i)
  let out := fun i => pay i * 2 ^ (addr i)
  have limits : 9 ≤ q ∧ q ≤ 104 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp : 0 < q := by omega
  have wp : 0 < w := Nat.mul_pos (by decide) qp
  have wp' : w ≤ p := le_max_right ..
  have p96 : 96 ≤ p := le_max_left ..
  have pp : 0 < p := wp.trans_le wp'
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000001 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have input : a.edges + pattern 96 1 g = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, pattern_eq, pack_add]
  have residue : remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges + pattern 96 1 g) = packed 96 n rem := by
    rw [input, pat_eq 96 g (by decide)]
    apply next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i (by omega); omega
  have rl (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (limits.2.trans (by decide))
  have rf' : Fits p n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) p96)
  have al (i : ℕ) : addr i < w := by
    change rem i * 8 < 8 * q
    rw [Nat.mul_comm 8 q]
    exact Nat.mul_lt_mul_of_pos_right (rl i) (by decide)
  have af : Fits p n addr := fun i _ => (al i).trans_le (wp'.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have sized (i : ℕ) (hi : i < n) : pay i ≤ 1 := by
    have e := SingleGap.flag (s := f i) (gap i hi) (a.span i hi)
    change payload a.width (f i) 0 (f (i + 1) - f i) ≤ 1
    rw [e]; split <;> decide
  have fit (u : ℕ) (pos : 0 < u) : Fits u n pay := fun i hi =>
    (sized i hi).trans_lt (Nat.one_lt_two_pow_iff.mpr pos.ne')
  have ofit : Fits w n out := by
    intro i hi
    exact ((Nat.mul_le_mul_right (2 ^ (addr i)) (sized i hi)).trans_eq (Nat.one_mul _)).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (al i))
  have cnt (i : ℕ) : Nat.mod (addr i) (2 ^ (Nat.log2 w + 1)) = addr i :=
    Nat.mod_eq_of_lt ((al i).trans Nat.lt_log2_self)
  have steps : Nat.log2 w + 1 ≤ p := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have dataEq : a.data = packed a.width n pay := a.data_eq
  have first : SingleGap.resize g 96 p (packed 96 n rem) <<< 3 = packed p n addr := by
    rw [SingleGap.resize_eq (by decide) g rem rf rf', Nat.shiftLeft_eq, pack_scale]
  have validMove : ∀ i < n, pay i * 2 ^ (Nat.mod (addr i) (2 ^ (Nat.log2 w + 1))) < 2 ^ p := by
    intro i hi; rw [cnt]; exact (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) wp')
  have moved := (reach_eq pp addr af (Nat.log2 w + 1) steps pay validMove).trans
    (pack_congr p n (fun i _ => by rw [cnt i]))
  rw [SingleGap.project]
  change SingleGap.resize g p w (reach p (pattern p 1 g)
    (SingleGap.resize g 96 p (remainder q (SieveBank.mu q) (pattern 96 1 g) (a.edges + pattern 96 1 g)) <<< 3)
    (Nat.log2 w + 1) (SingleGap.resize g a.width p a.data)) = _
  rw [residue, first, dataEq, SingleGap.resize_eq (by have := a.minWidth; omega) g pay (fit _ (by have := a.minWidth; omega)) (fit _ pp),
    pat_eq p g pp, moved]
  change SingleGap.resize g p w (packed p n out) = _
  rw [SingleGap.resize_eq pp g out (fun i hi => (ofit i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) wp')) ofit]
  exact pack_congr w n (fun i hi => singleGap_row qp (gap i hi) (a.span i hi))

noncomputable def restoreSingleGapEven {q g : ℕ} {f : ℕ → ℕ} (F : ℕ → ℕ) (hm : Good20 q)
    (a : SharedBand.Block g f) (ok : atMostOne a = true)
    (cap : tightCycles q a.width ≤ 256)
    (v : SharedBand.Cache (F (SingleGap.project q a))) : SharedBand.Cache (F (projectedEven q a)) := by
  have h := gaps_le_one a ok
  have qp : 0 < q := q_pos hm
  have same : SingleGap.project q a = projectedEven q a :=
    (singleGapEven_eq hm a h).trans (projectedEven_eq hm a cap (fun i hi => by have := h i hi; omega)).symm
  exact ⟨v.val, v.property.trans (congrArg (fun z => Nat.mul (F z) 1) same)⟩

-- 4c. SmallWindowEven (7-step bit scatter for q ≤ 104 < 128)
def swKm64 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0x0
  | 36 => 0x0
  | 40 => 0x0
  | 44 => 0x0
  | 48 => 0x0
  | 52 => 0x0
  | 56 => 0x0
  | 60 => 0x0
  | 68 => 0xffffffffffffffff
  | 72 => 0xffffffffffffffff
  | 76 => 0xffffffffffffffff
  | 80 => 0xffffffffffffffff
  | 84 => 0xffffffffffffffff
  | 88 => 0xffffffffffffffff
  | 92 => 0xffffffffffffffff
  | 96 => 0xffffffffffffffff
  | 100 => 0xffffffffffffffff
  | 104 => 0xffffffffffffffff
  | _ => 0
def swMm64 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0x0
  | 36 => 0x0
  | 40 => 0x0
  | 44 => 0x0
  | 48 => 0x0
  | 52 => 0x0
  | 56 => 0x0
  | 60 => 0x0
  | 68 => 0xf0000000000000000
  | 72 => 0xff0000000000000000
  | 76 => 0xfff0000000000000000
  | 80 => 0xffff0000000000000000
  | 84 => 0xfffff0000000000000000
  | 88 => 0xffffff0000000000000000
  | 92 => 0xfffffff0000000000000000
  | 96 => 0xffffffff0000000000000000
  | 100 => 0xfffffffff0000000000000000
  | 104 => 0xffffffffff0000000000000000
  | _ => 0
def swKm32 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0x0
  | 36 => 0xffffffff
  | 40 => 0xffffffff
  | 44 => 0xffffffff
  | 48 => 0xffffffff
  | 52 => 0xffffffff
  | 56 => 0xffffffff
  | 60 => 0xffffffff
  | 68 => 0xf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 72 => 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 76 => 0xfff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 80 => 0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 84 => 0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 88 => 0xffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 92 => 0xfffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 96 => 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 100 => 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | 104 => 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  | _ => 0
def swMm32 : ℕ → ℕ
  | 20 => 0x0
  | 24 => 0x0
  | 28 => 0x0
  | 36 => 0xf00000000
  | 40 => 0xff00000000
  | 44 => 0xfff00000000
  | 48 => 0xffff00000000
  | 52 => 0xfffff00000000
  | 56 => 0xffffff00000000
  | 60 => 0xfffffff00000000
  | 68 => 0xffffffff00000000
  | 72 => 0xffffffff00000000
  | 76 => 0xffffffff00000000
  | 80 => 0xffffffff00000000
  | 84 => 0xffffffff00000000
  | 88 => 0xffffffff00000000
  | 92 => 0xffffffff00000000
  | 96 => 0xffffffff00000000
  | 100 => 0xf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000
  | 104 => 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000
  | _ => 0
def swKm16 : ℕ → ℕ
  | 20 => 0xffff
  | 24 => 0xffff
  | 28 => 0xffff
  | 36 => 0xf000000000000000000000000000000000000000000000000000000000000ffff
  | 40 => 0xff000000000000000000000000000000000000000000000000000000000000ffff
  | 44 => 0xfff000000000000000000000000000000000000000000000000000000000000ffff
  | 48 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 52 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 56 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 60 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff
  | 68 => 0xf000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 72 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 76 => 0xfff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 80 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 84 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 88 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 92 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 96 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 100 => 0xf000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | 104 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
  | _ => 0
def swMm16 : ℕ → ℕ
  | 20 => 0xf0000
  | 24 => 0xff0000
  | 28 => 0xfff0000
  | 36 => 0xffff0000
  | 40 => 0xffff0000
  | 44 => 0xffff0000
  | 48 => 0xffff0000
  | 52 => 0xf000000000000000000000000000000000000000000000000000000000000ffff0000
  | 56 => 0xff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 60 => 0xfff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 68 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 72 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 76 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 80 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 84 => 0xf000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 88 => 0xff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 92 => 0xfff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 96 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 100 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | 104 => 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000
  | _ => 0
def swKm8 : ℕ → ℕ
  | 20 => 0xf000000000000000000000000000000ff
  | 24 => 0xff000000000000000000000000000000ff
  | 28 => 0xff000000000000000000000000000000ff
  | 36 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff
  | 40 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 44 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 48 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff
  | 52 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 56 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 60 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 68 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 72 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 76 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 80 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 84 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 88 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 92 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 96 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 100 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | 104 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
  | _ => 0
def swMm8 : ℕ → ℕ
  | 20 => 0xff00
  | 24 => 0xff00
  | 28 => 0xf000000000000000000000000000000ff00
  | 36 => 0xff000000000000000000000000000000ff00
  | 40 => 0xff000000000000000000000000000000ff00
  | 44 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff00
  | 48 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 52 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 56 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 60 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 68 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 72 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 76 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 80 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 84 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 88 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 92 => 0xf000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 96 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 100 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | 104 => 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
  | _ => 0
def swKm4 : ℕ → ℕ
  | 20 => 0xf000000000000000f000000000000000f
  | 24 => 0xf000000000000000f000000000000000f
  | 28 => 0xf000000000000000f000000000000000f000000000000000f
  | 36 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f
  | 40 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f
  | 44 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 48 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 52 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 56 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 60 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 68 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 72 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 76 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 80 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 84 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 88 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 92 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 96 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 100 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | 104 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
  | _ => 0
def swMm4 : ℕ → ℕ
  | 20 => 0xf000000000000000f0
  | 24 => 0xf000000000000000f000000000000000f0
  | 28 => 0xf000000000000000f000000000000000f0
  | 36 => 0xf000000000000000f000000000000000f000000000000000f0
  | 40 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f0
  | 44 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f0
  | 48 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 52 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 56 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 60 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 68 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 72 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 76 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 80 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 84 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 88 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 92 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 96 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 100 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | 104 => 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
  | _ => 0
def swKm2 : ℕ → ℕ
  | 20 => 0x300000003000000030000000300000003
  | 24 => 0x30000000300000003000000030000000300000003
  | 28 => 0x3000000030000000300000003000000030000000300000003
  | 36 => 0x30000000300000003000000030000000300000003000000030000000300000003
  | 40 => 0x3000000030000000300000003000000030000000300000003000000030000000300000003
  | 44 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 48 => 0x30000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 52 => 0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 56 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 60 => 0x30000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 68 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 72 => 0x30000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 76 => 0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 80 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 84 => 0x30000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 88 => 0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 92 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 96 => 0x30000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 100 => 0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | 104 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
  | _ => 0
def swMm2 : ℕ → ℕ
  | 20 => 0xc0000000c0000000c0000000c0000000c
  | 24 => 0xc0000000c0000000c0000000c0000000c0000000c
  | 28 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c
  | 36 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 40 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 44 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 48 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 52 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 56 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 60 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 68 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 72 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 76 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 80 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 84 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 88 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 92 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 96 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 100 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | 104 => 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
  | _ => 0
def swKm1 : ℕ → ℕ
  | 20 => 0x1000100010001000100010001000100010001
  | 24 => 0x100010001000100010001000100010001000100010001
  | 28 => 0x10001000100010001000100010001000100010001000100010001
  | 36 => 0x100010001000100010001000100010001000100010001000100010001000100010001
  | 40 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010001
  | 44 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 48 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 52 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 56 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 60 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 68 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 72 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 76 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 80 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 84 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 88 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 92 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 96 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 100 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 104 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | _ => 0
def swMm1 : ℕ → ℕ
  | 20 => 0x2000200020002000200020002000200020002
  | 24 => 0x200020002000200020002000200020002000200020002
  | 28 => 0x20002000200020002000200020002000200020002000200020002
  | 36 => 0x200020002000200020002000200020002000200020002000200020002000200020002
  | 40 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002
  | 44 => 0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 48 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 52 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 56 => 0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 60 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 68 => 0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 72 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 76 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 80 => 0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 84 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 88 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 92 => 0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 96 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 100 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | 104 => 0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
  | _ => 0

def applyStepEven (q op j value km mm : ℕ) :=
  if j < q then (value &&& (op * km)) ||| ((value &&& (op * mm)) <<< (7 * j)) else value

def swBitsEven (q op value : ℕ) :=
  let s := applyStepEven q op 64 value (swKm64 q) (swMm64 q)
  let u := applyStepEven q op 32 s (swKm32 q) (swMm32 q)
  let v := applyStepEven q op 16 u (swKm16 q) (swMm16 q)
  let w := applyStepEven q op 8 v (swKm8 q) (swMm8 q)
  let x := applyStepEven q op 4 w (swKm4 q) (swMm4 q)
  let y := applyStepEven q op 2 x (swKm2 q) (swMm2 q)
  applyStepEven q op 1 y (swKm1 q) (swMm1 q)

def swProjectEven {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let p := 8 * q
  let op0 := ones 96 n
  let r := remainder q (SieveBank.mu q) op0 (a.edges + op0)
  let o := RotateRows.resize g 96 p r
  let flags := RotateRows.resize g a.width p a.data
  load o fun org => load (ones p n) fun op =>
    let row := swBitsEven q op flags
    orbitReady p op org (Nat.log2 q + 1) row

abbrev RouteEven (q k km mm j : ℕ) : Prop :=
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  a < p ∧ b < p ∧ km < 2 ^ p ∧ mm * 2 ^ (7 * k) < 2 ^ p ∧
    (if k < q then
      ((b = a ∧ km.testBit a = true ∧ mm.testBit a = false) ∨
       (b = a + 7 * k ∧ km.testBit a = false ∧ mm.testBit a = true))
     else b = a)

def routeStepBool (q k km mm j : ℕ) : Bool :=
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  Nat.blt a p && Nat.blt b p && Nat.blt km (2 ^ p) && Nat.blt (mm * 2 ^ (7 * k)) (2 ^ p) &&
    (if k < q then
      ((Nat.beq b a && km.testBit a && Bool.not (mm.testBit a)) ||
       (Nat.beq b (a + 7 * k) && Bool.not (km.testBit a) && mm.testBit a))
     else Nat.beq b a)

def routeAllBool (q : ℕ) : Bool :=
  (List.range q).all fun j =>
    routeStepBool q 64 (swKm64 q) (swMm64 q) j &&
    routeStepBool q 32 (swKm32 q) (swMm32 q) j &&
    routeStepBool q 16 (swKm16 q) (swMm16 q) j &&
    routeStepBool q 8 (swKm8 q) (swMm8 q) j &&
    routeStepBool q 4 (swKm4 q) (swMm4 q) j &&
    routeStepBool q 2 (swKm2 q) (swMm2 q) j &&
    routeStepBool q 1 (swKm1 q) (swMm1 q) j

private theorem routeStep_sound {q k km mm j : ℕ} (h : routeStepBool q k km mm j = true) :
    RouteEven q k km mm j := by
  unfold routeStepBool at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hkm⟩, hmm⟩, hk⟩ := h
  refine ⟨ha, hb, hkm, hmm, ?_⟩
  by_cases hkq : k < q <;> simp [hkq] at hk ⊢
  · rcases hk with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · left; exact ⟨h1, h2, h3⟩
    · right; exact ⟨h1, h2, h3⟩
  · exact hk

set_option maxHeartbeats 0 in
private theorem routesEven_ok {q : ℕ} (hm : Good20 q) : routeAllBool q = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem routesEven {q : ℕ} (hm : Good20 q) : ∀ j : Fin q,
    RouteEven q 64 (swKm64 q) (swMm64 q) j.val ∧ RouteEven q 32 (swKm32 q) (swMm32 q) j.val ∧
    RouteEven q 16 (swKm16 q) (swMm16 q) j.val ∧ RouteEven q 8 (swKm8 q) (swMm8 q) j.val ∧
    RouteEven q 4 (swKm4 q) (swMm4 q) j.val ∧ RouteEven q 2 (swKm2 q) (swMm2 q) j.val ∧
    RouteEven q 1 (swKm1 q) (swMm1 q) j.val := by
  intro j
  have ha := List.all_eq_true.mp (routesEven_ok hm) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at ha
  exact ⟨routeStep_sound ha.1.1.1.1.1.1, routeStep_sound ha.1.1.1.1.1.2,
    routeStep_sound ha.1.1.1.1.2, routeStep_sound ha.1.1.1.2,
    routeStep_sound ha.1.1.2, routeStep_sound ha.1.2, routeStep_sound ha.2⟩

private theorem sw_pick_power (m j : ℕ) : 2 ^ j &&& m = if m.testBit j then 2 ^ j else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases eqn : j = t
  · subst t; cases h : m.testBit j <;> simp [h, Nat.testBit_two_pow]
  · cases h : m.testBit j <;> simp [h, Nat.testBit_two_pow, eqn]

private theorem sw_masking {p n m : ℕ} (pp : 0 < p) (sm : m < 2 ^ p) (i j : ℕ) :
    (ones p n * m).testBit (p * i + j) = (decide (i + j / p < n) && m.testBit (Nat.mod j p)) := by
  let a := i + j / p
  let b := Nat.mod j p
  have z : p * i + j = p * a + b := by
    dsimp [a, b]; have e : p * (j / p) + Nat.mod j p = j := Nat.div_add_mod ..; rw [Nat.mul_add]; omega
  rw [constant_eq _ _ _ pp, z]
  by_cases inside : a < n
  · have hb : b < p := Nat.mod_lt _ pp
    rw [word_testBit _ (fun _ _ => sm) inside hb]
    change m.testBit b = (decide (a < n) && m.testBit b)
    simp only [decide_eq_true inside, Bool.true_and]
  · have ge := Nat.mul_le_mul_left p (Nat.le_of_not_gt inside)
    rw [high_bit _ (fun _ _ => sm) (by omega : p * n ≤ p * a + b)]
    simp [show ¬ i + j / p < n from inside]

private theorem sw_fullbit {p n m i j : ℕ} (pp : 0 < p) (mm : m < 2 ^ p) (hi : i < n) (hj : j < p) :
    (ones p n * m).testBit (p * i + j) = m.testBit j := by
  rw [sw_masking pp mm, Nat.div_eq_of_lt hj, Nat.add_zero, decide_eq_true hi, small_mod hj, Bool.true_and]

private theorem sw_stage_power {q k km mm j n i : ℕ} (qp : 0 < q) (hi : i < n) (h : RouteEven q k km mm j) :
    applyStepEven q (ones (8 * q) n) k (2 ^ (8 * q * i + position (2 * k) j)) km mm =
      2 ^ (8 * q * i + position k j) := by
  let p := 8 * q
  let a := position (2 * k) j
  let b := position k j
  have pp : 0 < p := by dsimp [p]; omega
  obtain ⟨ha, hb, hkm, hmm, route⟩ := h
  have hmm' : mm < 2 ^ p := (Nat.le_mul_of_pos_right mm (Nat.two_pow_pos _)).trans_lt hmm
  change applyStepEven q (ones p n) k (2 ^ (p * i + a)) km mm = 2 ^ (p * i + b)
  by_cases act : k < q
  · simp only [act, ite_true] at route
    rw [applyStepEven, if_pos act, sw_pick_power, sw_pick_power, sw_fullbit pp hkm hi ha, sw_fullbit pp hmm' hi ha]
    rcases route with ⟨same, keep, drop⟩ | ⟨same, drop, keep⟩
    · simp [keep, drop]; exact same.symm
    · have e : a + 7 * k = b := same.symm
      simp [keep, drop, Nat.shiftLeft_eq, ← pow_add, Nat.add_assoc, e]
  · simp only [act, ite_false] at route
    rw [applyStepEven, if_neg act]
    exact congrArg (fun t => 2 ^ (p * i + t)) route.symm

theorem sw_basisEven {q n i j : ℕ} (hm : Good20 q) (hi : i < n) (hj : j < q) :
    swBitsEven q (ones (8 * q) n) (2 ^ (8 * q * i + j)) = 2 ^ (8 * q * i + 8 * j) := by
  have qp : 0 < q := q_pos hm
  have qle : q ≤ 104 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have small : j < 128 := by omega
  obtain ⟨s, a, b, c, d, e, f⟩ := routesEven hm ⟨j, hj⟩
  have first : position 128 j = j := by rw [position, Nat.div_eq_of_lt small, small_mod small]; omega
  have last : position 1 j = 8 * j := by
    have z : Nat.mod j 1 = 0 := Nat.mod_one _
    simp [position, z]
  rw [swBitsEven, ← first, sw_stage_power qp hi s, sw_stage_power qp hi a, sw_stage_power qp hi b,
    sw_stage_power qp hi c, sw_stage_power qp hi d, sw_stage_power qp hi e, sw_stage_power qp hi f, last, first]

private theorem sw_apply_or (q op k u v km mm : ℕ) :
    applyStepEven q op k (u ||| v) km mm = applyStepEven q op k u km mm ||| applyStepEven q op k v km mm := by
  by_cases h : k < q
  · simp only [applyStepEven, if_pos h, Nat.and_or_distrib_right, dist_shl]; ac_rfl
  · simp [applyStepEven, h]

private theorem sw_bits_or (q op u v : ℕ) : swBitsEven q op (u ||| v) = swBitsEven q op u ||| swBitsEven q op v := by
  simp only [swBitsEven, sw_apply_or]

private theorem sw_apply_zero (q op k km mm : ℕ) : applyStepEven q op k 0 km mm = 0 := by
  by_cases h : k < q <;> simp [applyStepEven, h]

private theorem sw_bits_zero (q op : ℕ) : swBitsEven q op 0 = 0 := by
  simp only [swBitsEven, sw_apply_zero]

private theorem sw_append {w k : ℕ} (f : ℕ → ℕ) (fit : Fits w k f) :
    packed w (k + 1) f = packed w k f ||| (f k <<< (w * k)) := by
  have low := packed_lt _ _ _ fit
  have plus : packed w k f + (f k <<< (w * k)) = packed w k f ||| (f k <<< (w * k)) := by
    rw [show packed w k f + (f k <<< (w * k)) = 2 ^ (w * k) * f k + packed w k f by rw [Nat.shiftLeft_eq]; ring]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_mul_add _ low, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < w * k
    · simp [h, show ¬ w * k ≤ j by omega]
    · have z := Nat.testBit_lt_two_pow (low.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w * k ≤ j)))
      simp [h, z, show w * k ≤ j by omega]
  apply Eq.trans _ plus
  simp only [packed, word, sum_range_succ, Nat.shiftLeft_eq, pow_mul]

theorem sw_matrixEven {q n : ℕ} (hm : Good20 q) (f : ℕ → ℕ → ℕ) (fit : ∀ i < n, Fits 1 q (f i)) :
    swBitsEven q (ones (8 * q) n) (packed (8 * q) n (fun i => packed 1 q (f i))) =
      packed (8 * q) n (fun i => packed 8 q (f i)) := by
  let p := 8 * q
  let op := ones p n
  have wide (i : ℕ) (hi : i < n) : Fits 8 q (f i) := fun c hc => (fit i hi c hc).trans_le (by decide)
  have row (i t : ℕ) (hi : i < n) (ht : t ≤ q) :
      swBitsEven q op ((packed 1 t (f i)) <<< (p * i)) = (packed 8 t (f i)) <<< (p * i) := by
    induction t with
    | zero => simp [packed, word, sw_bits_zero]
    | succ t ih =>
      rw [sw_append _ (fun c hc => fit i hi c (by omega)), sw_append _ (fun c hc => wide i hi c (by omega)),
        dist_shl, dist_shl, sw_bits_or, ih (by omega)]
      apply congrArg (fun x => (packed 8 t (f i) <<< (p * i)) ||| x)
      have bound : f i t < 2 := fit i hi t (by omega)
      rcases (show f i t = 0 ∨ f i t = 1 by omega) with hu | hu
      · simp [hu, sw_bits_zero]
      · simpa only [hu, Nat.one_mul, Nat.one_shiftLeft, Nat.shiftLeft_eq, ← pow_add, Nat.add_comm t (p * i),
          Nat.add_comm (8 * t) (p * i)] using sw_basisEven (n := n) (i := i) (j := t) hm hi (by omega)
  have low (i : ℕ) (hi : i < n) : packed 1 q (f i) < 2 ^ p :=
    (packed_lt 1 q _ (fit i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have out (i : ℕ) (hi : i < n) : packed 8 q (f i) < 2 ^ p := packed_lt 8 q _ (wide i hi)
  have all (t : ℕ) (cap : t ≤ n) :
      swBitsEven q op (packed p t (fun i => packed 1 q (f i))) = packed p t (fun i => packed 8 q (f i)) := by
    induction t with
    | zero => simp [packed, word, sw_bits_zero]
    | succ t ih =>
      rw [sw_append _ (fun i hi => low i (by omega)), sw_append _ (fun i hi => out i (by omega)),
        sw_bits_or, ih (by omega), row t q (by omega) le_rfl]
  exact all n le_rfl

private theorem sw_cap_leEven {q g : ℕ} {f : ℕ → ℕ} (hm : Good20 q) (a : SharedBand.Block g f)
    (ok : SmallWindow.cap q a = true) : ∀ i < 2 ^ g, f (i + 1) - f i ≤ q := by
  let n := 2 ^ g
  let gap := fun i => f (i + 1) - f i
  have delta := SingleGap.gap_word a
  have ql : q ≤ 104 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change SieveBank.fitsBand g (q + 49) (SieveBank.nextCuts g a.edges a.last - a.edges) = true at ok
  rw [delta] at ok
  simp only [SieveBank.fitsBand, Nat.one_shiftLeft, beq_iff_eq, Nat.add_sub_cancel] at ok
  change (ones 96 n * 2 ^ 95 + ones 96 n * q - packed 96 n gap) &&& _ = _ at ok
  rw [constant_eq 96 n q (by decide)] at ok
  intro i hi
  exact tagged_le (by decide : 0 < 96) gap (fun _ => q)
    (fun j hj => (Nat.sub_le ..).trans_lt ((a.bound (j + 1) (by omega)).trans_lt (by decide)))
    (fun _ _ => ql.trans_lt (by decide)) ok hi

private theorem sw_binaryEven {q v : ℕ} (fit : v < 2 ^ q) : packed 1 q (SmallWindow.digit v) = v := by
  have df : Fits 1 q (SmallWindow.digit v) := fun j _ => by unfold SmallWindow.digit indicator; split <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < q
  · have eqn := word_testBit (SmallWindow.digit v) df hj (by decide : 0 < 1)
    simp only [Nat.one_mul, Nat.add_zero] at eqn
    rw [eqn]
    cases e : v.testBit j <;> simp [SmallWindow.digit, indicator, e]
  · have bound := packed_lt 1 q _ df
    rw [Nat.one_mul] at bound
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q ≤ j)
    rw [Nat.testBit_lt_two_pow (bound.trans_le pow), Nat.testBit_lt_two_pow (fit.trans_le pow)]

private theorem sw_one_windowEven {q : ℕ} (j v : ℕ) : window q 1 j v = SmallWindow.digit v j := by
  rw [window, card_filter, sum_range_one]
  cases h : v.testBit j <;> simp [window, SmallWindow.digit, indicator, h]

private theorem sw_assignEven {q w s d j : ℕ} (qp : 0 < q) (hj : j < q)
    (len : d ≤ q) (wide : d + 49 ≤ w) :
    SmallWindow.digit (payload w s 0 d) j = countCell q s d (Nat.mod ((s + 1) + j) q) := by
  have actual := window_at (s := s) (b := 1) (a := Nat.mod (j + 1) q) qp (by omega) wide
  rw [(inversesEven qp).1 j hj, sw_one_windowEven] at actual
  have e : Nat.mod (s + Nat.mod (j + 1) q) q = Nat.mod (s + (j + 1)) q := Nat.add_mod_mod ..
  simpa only [e, show s + (j + 1) = s + 1 + j by omega] using actual

theorem swProjectEven_eq {q g : ℕ} {f : ℕ → ℕ} (hm : Good20 q) (a : SharedBand.Block g f)
    (checked : SmallWindow.cap q a = true) :
    swProjectEven q a = packed (8 * q) (2 ^ g) (fun i => packed 8 q (countCell q (f i) (f (i + 1) - f i))) := by
  let n := 2 ^ g
  let p := 8 * q
  let gap := fun i => f (i + 1) - f i
  let pay := fun i => payload a.width (f i) 0 (gap i)
  let rem := fun i => Nat.mod (f i + 1) q
  let flags := fun i => SmallWindow.digit (pay i)
  have ql : 0 < q ∧ q ≤ 104 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have qp := ql.1
  have pp : 0 < p := by dsimp [p]; omega
  have l := sw_cap_leEven hm a checked
  have width := a.minWidth
  have small (i : ℕ) (hi : i < n) : pay i < 2 ^ q :=
    (payload_lt (Nat.zero_le _) (a.span i hi)).trans_le (Nat.pow_le_pow_right (by decide) (l i hi))
  have input_fit : Fits a.width n pay := fun i hi => payload_fit (Nat.zero_le _)
    (by have := a.span i hi; dsimp [gap]; omega)
  have out_fit : Fits p n pay := fun i hi => (small i hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega))
  have ro (i : ℕ) : rem i < q := Nat.mod_lt _ qp
  have rf : Fits 96 n rem := fun i _ => (ro i).trans_le (ql.2.trans (by decide))
  have rp : Fits p n rem := fun i _ => (ro i).trans_le ((Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega : q ≤ p)))
  have params : 2 ^ 40 ≤ q * SieveBank.mu q ∧ q * SieveBank.mu q ≤ 2 ^ 40 + q ∧
      1000000001 * q < 2 ^ 40 ∧ SieveBank.mu q ≤ 2 ^ 40 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have inc : a.edges + ones 96 n = packed 96 n (fun i => f i + 1) := by
    rw [a.edges_eq, ones_eq _ _ (by decide), pack_add]
  have addr : remainder q (SieveBank.mu q) (ones 96 n) (a.edges + ones 96 n) = packed 96 n rem := by
    rw [inc]
    apply next_remainder qp params.1 params.2.1 params.2.2.1 params.2.2.2
    intro i hi; have h : f i ≤ 1000000000 := a.bound i hi.le; omega
  have lift : packed p n pay = packed p n (fun i => packed 1 q (flags i)) :=
    pack_congr _ _ (fun i hi => (sw_binaryEven (small i hi)).symm)
  have rel (i : ℕ) (hi : i < n) : Fits 8 q (flags i) := fun c _ => by
    dsimp [flags, SmallWindow.digit, indicator]
    split <;> decide
  have turned := orbit_eq qp rem (fun i _ => ro i) (Nat.log2 q + 1) (by have := Nat.log2_le_self q; omega)
    (fun t ht => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ Nat.log2 q)).trans (Nat.log2_self_le qp.ne'))
    flags rel
  have cfinal (i c : ℕ) (hi : i < n) (hc : c < q) :
      cycle q (Nat.mod (rem i) (2 ^ (Nat.log2 q + 1))) (flags i) c = countCell q (f i) (gap i) c := by
    rw [small_mod ((ro i).trans Nat.lt_log2_self), cycle]
    have hmlt : Nat.mod (c + q - rem i) q < q := Nat.mod_lt _ qp
    have e : SmallWindow.digit (pay i) (Nat.mod (c + q - rem i) q) =
        countCell q (f i) (gap i) (Nat.mod (f i + 1 + Nat.mod (c + q - rem i) q) q) :=
      sw_assignEven (s := f i) qp hmlt (l i hi) (a.span i hi)
    dsimp [flags, gap]
    rw [e]
    congr 1
    have r2 : rem i = Nat.mod (f i + 1) q := rfl
    rw [r2]
    have a1 : Nat.mod (f i + 1 + Nat.mod (c + q - Nat.mod (f i + 1) q) q) q =
        Nat.mod (f i + 1 + (c + q - Nat.mod (f i + 1) q)) q := Nat.add_mod_mod ..
    rw [a1]
    have hmod_add : Nat.mod (Nat.mod (f i + 1) q + (c + q - Nat.mod (f i + 1) q)) q =
        Nat.mod (f i + 1 + (c + q - Nat.mod (f i + 1) q)) q := by
      exact Nat.mod_add_mod (f i + 1) q (c + q - Nat.mod (f i + 1) q)
    rw [← hmod_add]
    have ltq : Nat.mod (f i + 1) q < q := Nat.mod_lt _ qp
    have sum_eq : Nat.mod (f i + 1) q + (c + q - Nat.mod (f i + 1) q) = c + q := by omega
    have hadd_r : Nat.mod (c + q) q = Nat.mod c q := by exact Nat.add_mod_right c q
    rw [sum_eq, hadd_r, small_mod hc]
  simp only [swProjectEven, Nat.one_shiftLeft, load_eq, forced_eq]
  rw [addr, RotateRows.resize_eq (by decide : 0 < 96) g rem rf rp, a.data_eq,
    RotateRows.resize_eq (by omega : 0 < a.width) g pay input_fit out_fit, lift,
    sw_matrixEven hm flags (fun i hi c _ => by dsimp [flags, SmallWindow.digit, indicator]; split <;> decide),
    turned]
  exact pack_congr _ _ (fun i hi => pack_congr _ _ (fun c hc => cfinal i c hi hc))

noncomputable def restoreSmallWindowEven {q g : ℕ} {f : ℕ → ℕ} (F : ℕ → ℕ) (hm : Good20 q)
    (a : SharedBand.Block g f) (checked : SmallWindow.cap q a = true)
    (cap : tightCycles q a.width ≤ 256)
    (v : SharedBand.Cache (F (swProjectEven q a))) : SharedBand.Cache (F (projectedEven q a)) := by
  have h := sw_cap_leEven hm a checked
  have ql : q ≤ 250 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have same := (swProjectEven_eq hm a checked).trans
    (projectedEven_eq hm a cap (fun i hi => (h i hi).trans (Nat.le_mul_of_pos_left q (by decide)))).symm
  exact ⟨v.val, v.property.trans (congrArg (fun z => Nat.mul (F z) 1) same)⟩

-- 4d. FastRowsEven & e_groupEven
def degree20 (q : ℕ) := if q ≤ 32 then 5 else if q ≤ 64 then 6 else 7

def swaps7 : ℕ → List (ℕ × ℕ)
  | 8 => [(11, 3), (12, 4), (13, 5), (14, 6), (15, 7), (16, 8), (17, 9), (10, 3), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8), (10, 9)]
  | 9 => [(12, 3), (13, 4), (14, 5), (15, 6), (16, 7), (17, 8), (18, 9), (10, 3), (11, 4), (10, 5), (11, 6), (10, 7), (11, 8), (10, 9), (11, 10)]
  | 10 => [(13, 3), (14, 4), (15, 5), (16, 6), (17, 7), (18, 8), (19, 9), (10, 3), (11, 4), (12, 5), (10, 6), (11, 7), (12, 8), (10, 9), (11, 10), (12, 11)]
  | 11 => [(14, 3), (15, 4), (16, 5), (17, 6), (18, 7), (19, 8), (20, 9), (10, 3), (11, 4), (12, 5), (13, 6), (10, 7), (11, 8), (12, 9), (13, 10), (13, 11), (13, 12)]
  | 12 => [(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (21, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12), (14, 13)]
  | 13 => [(16, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (22, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14)]
  | 14 => [(17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (23, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9)]
  | 15 => [(18, 3), (19, 4), (20, 5), (21, 6), (22, 7), (23, 8), (24, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (17, 11), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16)]
  | _ => []

def swapsEven (q k : ℕ) := if degree20 q = 7 then swaps7 k else swaps (degree20 q) k

def swapsCheckBool (q k : ℕ) : Bool :=
  let n := 3 + degree20 q + (8 + k)
  let L := swapsEven q (8 + k)
  L.all (fun p => Nat.blt p.2 p.1 && Nat.blt p.1 n) &&
    (List.range n).all (fun i => Nat.beq (rho L i) (target (8 + k) (degree20 q) i)) &&
    Nat.ble q (2 ^ degree20 q) && Nat.ble (8 + k) 32

private theorem swapsCheck_sound {q k : ℕ} (h : swapsCheckBool q k = true) :
    ValidL (3 + degree20 q + (8 + k)) (swapsEven q (8 + k)) ∧
      (∀ i < 3 + degree20 q + (8 + k), rho (swapsEven q (8 + k)) i = target (8 + k) (degree20 q) i) ∧
      q ≤ 2 ^ degree20 q ∧ 8 + k ≤ 32 := by
  unfold swapsCheckBool at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨fun p hp => h.1.1.1 p hp, fun i hi => h.1.1.2 i hi, h.1.2, h.2⟩

private theorem swaps_tableEven_ok {q k : ℕ} (hm : Good20 q) (hk : k < 8) :
    swapsCheckBool q k = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private theorem swaps_tableEven {q k : ℕ} (hm : Good20 q) (hk : k < 8) :
    ValidL (3 + degree20 q + (8 + k)) (swapsEven q (8 + k)) ∧
      (∀ i < 3 + degree20 q + (8 + k), rho (swapsEven q (8 + k)) i = target (8 + k) (degree20 q) i) ∧
      q ≤ 2 ^ degree20 q ∧ 8 + k ≤ 32 :=
  swapsCheck_sound (swaps_tableEven_ok hm hk)

def permuteEven (q k x : ℕ) :=
  Transpose.matrix (8 + k) (degree20 q) q (swapsEven q (8 + k)) x

def classWordEven (q k w a x : ℕ) :=
  spread (8 + k) 8 w (Transpose.row (8 + k) a x) (8 + k)

theorem classEven_eq {q k c w : ℕ} (hm : Good20 q) (hk : k < 8) (hc : c < q) (lw : 8 ≤ w) (uw : w ≤ 8 * q)
    (f : ℕ → ℕ → ℕ) (fit : ∀ i < 2 ^ (8 + k), Fits 8 q (f i)) :
    classWordEven q k w c (permuteEven q k (packed (8 * q) (2 ^ (8 + k)) (fun i => packed 8 q (f i)))) =
      packed w (2 ^ (8 + k)) (fun i => f i c) := by
  obtain ⟨ok, matchSpec, hqe, hkd⟩ := swaps_tableEven hm hk
  rw [classWordEven, permuteEven, Transpose.column (q_pos hm) hqe hc (swapsEven q (8 + k)) ok matchSpec f fit]
  exact spread_eq (by decide) lw (8 + k) (fun i => f i c)
    (fun i hi => (fit i hi c hc).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

noncomputable def blockEven {q k t : ℕ} {f : ℕ → ℕ} (hm : Good20 q) (hk : k < 8)
    (a : SharedBand.Block (8 + k) f) (h : ∀ i, f i = e20 q (startBinAt20 q t + i))
    (raw : SharedBand.Cache (projectedEven q a)) (mat : SharedBand.Cache (permuteEven q k raw.val))
    (cap : tightCycles q a.width ≤ 256) : Block20 q k t where
  data w r := classWordEven q k w r mat.val
  correct w lo hi c hc := by
    let j := startBinAt20 q t
    have first : baseBin q ≤ j := by dsimp [j, startBinAt20]; omega
    have small (i : ℕ) : f (i + 1) - f i ≤ 250 * q := by
      rw [h, h]; simpa only [Nat.add_assoc] using gap20 hm (j + i)
    let entries := fun i => countCell q (f i) (f (i + 1) - f i)
    have rawEq : raw.val = packed (8 * q) (2 ^ (8 + k)) (fun i => packed 8 q (entries i)) :=
      (SharedBand.value raw).trans (projectedEven_eq hm a cap (fun i _ => small i))
    have fit (i : ℕ) (_ : i < 2 ^ (8 + k)) : Fits 8 q (entries i) := fun c _ =>
      (count_cap (q_pos hm) (small i) (f i) c).trans_lt (by decide)
    have size : 2 ^ (8 + k) = 256 * 2 ^ k := by rw [pow_add]; rfl
    rw [SharedBand.value mat, rawEq, classEven_eq hm hk hc lo hi entries fit, ← size]
    apply pack_congr
    intro i _
    dsimp only [entries]
    rw [h, h, hist20_eq hm hc (edge_gt_one20 hm (show baseBin q ≤ j + i by omega))]
    simp only [j, Nat.add_assoc]

noncomputable def fromBandEven {q k t : ℕ} {f : ℕ → ℕ} (hm : Good20 q) (hk : k < 8)
    (a : SharedBand.Block (8 + k) f) (h : ∀ i, f i = e20 q (startBinAt20 q t + i))
    (mat : SharedBand.Cache (permuteEven q k (projectedEven q a)))
    (cap : tightCycles q a.width ≤ 256) : Block20 q k t :=
  blockEven hm hk a h ⟨projectedEven q a, (Nat.mul_one _).symm⟩ mat cap

theorem e_groupEven {q r : ℕ} (hm : Good20 q) (rpos : 0 < r)
    (hr : (Mesh.rate 9 : ℕ) = r * (rate q : ℕ)) (hb : Mesh.baseBin 9 = r * baseBin q) (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (r * t) + r * i) = e20 q (startBinAt20 q t + i) := by
  rw [rate_eq hm] at hr
  rw [baseBin_eq hm] at hb
  simpa only [e20, startBinAt20, baseBin_eq hm, HistBank.startBinAt] using
    SharedBand.e_group (p := 9) (q := refMod q) rpos hr hb t i

noncomputable def empty20 {q d t : ℕ} (hm : Good20 q) (late : Even4AP.capBin q < startBinAt20 q t) :
    Block20 q d t where
  data _ _ := 0
  correct w _ _ a ha := by
    symm
    apply sum_eq_zero
    intro i _
    change hist20 q a (startBinAt20 q t + i) * (2 ^ w) ^ i = 0
    rw [past_cap20 hm ha (by omega), zero_mul]

end Even4AP.EvenBand
