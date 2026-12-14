import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseAnaDefs
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseLow2
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseToom2
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseBridge2
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseSpecs
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseSeeds

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
abbrev Cache (x : ℕ) := { v : ℕ // v = Nat.mul x 1 }
theorem Cache.eq {x : ℕ} (c : Cache x) : c.val = x := by
  have h : c.val = x * 1 := c.prop
  rw [h, Nat.mul_one]
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn x (f 0) (fun j => f (j + 1))
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl
abbrev R65k : ℕ+ := ⟨65536, by decide⟩
abbrev R131k : ℕ+ := ⟨131072, by decide⟩
abbrev R262k : ℕ+ := ⟨262144, by decide⟩
abbrev Bval : ℕ := 1000000000
def tierR : ℕ → ℕ+
  | 0 => R524k
  | 1 => R262k
  | 2 => R131k
  | _ => R65k
def tierO : ℕ → ℕ
  | 0 => 2018586
  | 1 => 1009293
  | 2 => 504646
  | _ => 252323
def tierN1 : ℕ → ℕ
  | 0 => 8846374
  | 1 => 4423187
  | 2 => 2211594
  | _ => 1105797
def tierW : ℕ → ℕ
  | 0 => 25
  | 1 => 26
  | 2 => 27
  | _ => 28
def tierJ0 : ℕ → ℕ
  | 0 => 14486612
  | 1 => 7243306
  | 2 => 3621653
  | _ => 1810826
def tierStride : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | _ => 1
def tierCellCount : ℕ → ℕ
  | 0 => 633320
  | 1 => 311895
  | 2 => 154724
  | _ => 154725
def tierTopBin : ℕ → ℕ
  | 0 => 15753252
  | 1 => 7867096
  | 2 => 3931101
  | _ => 1965551
def tierR1Count : ℕ → ℕ
  | 0 => 320
  | 1 => 298
  | 2 => 276
  | _ => 254
theorem tierR_mul_pow (tk : ℕ) (htk : tk < 4) : 2 ^ tk * (tierR tk : ℕ) = 524288 := by
  interval_cases tk <;> decide
def patFast (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => force (patFast w x k) fun z => z + (z <<< (w * (1 <<< k)))
theorem patFast_eq (w x : ℕ) : ∀ k, patFast w x k = packed w (2 ^ k) (fun _ => x)
  | 0 => by simp [patFast, packed, word]
  | k + 1 => by
    rw [patFast, force_eq, patFast_eq w x k, Nat.one_shiftLeft, Nat.shiftLeft_eq, pow_mul,
      show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega]
    unfold packed
    rw [Cyclo43.Words.split (2 ^ w) (2 ^ k) (2 ^ k) (fun _ => x), Nat.mul_comm ((2 ^ w) ^ (2 ^ k))]
def pat1 (w g : ℕ) : ℕ := patFast w 1 g
def patMask (w b g : ℕ) : ℕ := patFast w ((1 <<< b) - 1) g
theorem pat1_eq (w g : ℕ) (hw : 0 < w) : pat1 w g = ones w (2 ^ g) := by
  rw [pat1, patFast_eq, ones_eq w (2 ^ g) hw]
theorem patMask_eq (w b g : ℕ) (hw : 0 < w) : patMask w b g = mask w (2 ^ g) b := by
  rw [patMask, patFast_eq, mask_eq w (2 ^ g) b hw, Nat.one_shiftLeft]
def repeatBitsBin : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, p, n, x =>
    bif Nat.ble n 0 then 0
    else bif Nat.ble n 1 then x
    else
      force (x + (x <<< p)) fun x2 =>
      force (repeatBitsBin fuel (2 * p) (n >>> 1) x2) fun hi =>
        bif Nat.ble (n &&& 1) 0 then hi else x + (hi <<< p)
theorem repeatBitsBin_eq : ∀ (fuel p n x : ℕ), 0 < p → x < 2 ^ p → n < 2 ^ fuel →
    repeatBitsBin fuel p n x = packed p n (fun _ => x)
  | 0, _, n, _, _, _, hn => by
    have h0 : n = 0 := by simp at hn; exact hn
    subst h0; simp [repeatBitsBin, packed, word]
  | fuel + 1, p, n, x, hp, hx, hn => by
    unfold repeatBitsBin
    by_cases h0 : n = 0
    · subst h0; simp [packed, word]
    · have hb0 : Nat.ble n 0 = false := by
        cases h : Nat.ble n 0
        · rfl
        · exfalso; have := Nat.ble_eq.mp h; omega
      rw [hb0, Bool.cond_false]
      by_cases h1 : n = 1
      · subst h1; simp [packed, word]
      · have hb1 : Nat.ble n 1 = false := by
          cases h : Nat.ble n 1
          · rfl
          · exfalso; have := Nat.ble_eq.mp h; omega
        rw [hb1, Bool.cond_false, force_eq, force_eq]
        have hx2_lt : x + (x <<< p) < 2 ^ (2 * p) := by
          rw [Nat.shiftLeft_eq]
          exact pair_bound le_rfl hx hx
        have hn2 : n >>> 1 < 2 ^ fuel := by
          rw [Nat.shiftRight_eq_div_pow, pow_one]
          rw [pow_succ'] at hn
          omega
        have hih := repeatBitsBin_eq fuel (2 * p) (n >>> 1) (x + (x <<< p)) (by omega) hx2_lt hn2
        rw [hih]
        have hpairs : packed (2 * p) (n >>> 1) (fun _ => x + (x <<< p)) =
            packed p (2 * (n >>> 1)) (fun _ => x) := by
          rw [pairs p (n >>> 1) (fun _ => x)]
          refine pack_congr (2 * p) (n >>> 1) fun _ _ => by rw [Nat.shiftLeft_eq]
        rw [hpairs]
        have hand : n &&& 1 = n % 2 := by
          rw [show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, pow_one]
        rw [hand, Nat.shiftRight_eq_div_pow, pow_one]
        by_cases hpar : n % 2 = 0
        · rw [hpar, show Nat.ble 0 0 = true by decide, Bool.cond_true]
          congr 1; omega
        · have hm1 : n % 2 = 1 := by omega
          rw [hm1, show Nat.ble 1 0 = false by decide, Bool.cond_false, Nat.shiftLeft_eq]
          have hns : n = 1 + 2 * (n / 2) := by omega
          conv_rhs => rw [hns]
          unfold packed
          rw [Cyclo43.Words.split (2 ^ p) 1 (2 * (n / 2)) (fun _ => x)]
          simp [word, Nat.mul_comm]
theorem repeatBitsBin_testBit {fuel p n x : ℕ} (hp : 0 < p) (hx : x < 2 ^ p)
    (hn : n < 2 ^ fuel) (j : ℕ) :
    (repeatBitsBin fuel p n x).testBit j = (decide (j / p < n) && x.testBit (j % p)) := by
  rw [repeatBitsBin_eq fuel p n x hp hx hn]
  have hlane := lane_packed p n (fun _ => x) (fun _ _ => hx) (j / p)
  have hbit : (packed p n (fun _ => x)).testBit j =
      (lane p (j / p) (packed p n (fun _ => x))).testBit (j % p) := by
    have hjm : j % p < p := Nat.mod_lt j hp
    have hjd : p * (j / p) + j % p = j := Nat.div_add_mod j p
    rw [lane, Nat.testBit_mod_two_pow, decide_eq_true hjm, Bool.true_and, Nat.testBit_shiftRight, hjd]
  rw [hbit, hlane]
  by_cases h : j / p < n <;> simp [h]
theorem packed_and_mask {w n b : ℕ} (hw : 0 < w) (hbw : b ≤ w) (f : ℕ → ℕ) (hf : Fits w n f) :
    packed w n f &&& mask w n b = packed w n (fun i => f i % 2 ^ b) := by
  have hb : ∀ i < n, 2 ^ b - 1 < 2 ^ w := fun _ _ => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hbw
    have := Nat.two_pow_pos b
    omega
  have hmlt : mask w n b < (2 ^ w) ^ n := by
    rw [mask_eq w n b hw]
    exact word_bound (2 ^ w) n _ (Nat.two_pow_pos w) hb
  apply extWord hw (Nat.lt_of_le_of_lt Nat.and_le_right hmlt)
  · intro i _
    exact (Nat.mod_lt _ (Nat.two_pow_pos b)).trans_le (Nat.pow_le_pow_right (by decide) hbw)
  · intro i hi
    have h1 := lane_shift_mask (w := w) (i := i) (k := b) (s := 0) (x := packed w n f)
      (mask := mask w n b) (by omega) (by rw [mask_eq w n b hw]; exact lane_word w n _ hb hi)
    simp only [Nat.shiftRight_zero] at h1
    rw [h1, lane_word w n f hf hi]
theorem packed_shr_and_mask {w n s b : ℕ} (hw : 0 < w) (hsb : b + s ≤ w) (f : ℕ → ℕ)
    (hf : Fits w n f) :
    (packed w n f >>> s) &&& mask w n b = packed w n (fun i => (f i >>> s) % 2 ^ b) := by
  have hb : ∀ i < n, 2 ^ b - 1 < 2 ^ w := fun _ _ => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ w by omega)
    have := Nat.two_pow_pos b
    omega
  have hmlt : mask w n b < (2 ^ w) ^ n := by
    rw [mask_eq w n b hw]
    exact word_bound (2 ^ w) n _ (Nat.two_pow_pos w) hb
  apply extWord hw (Nat.lt_of_le_of_lt Nat.and_le_right hmlt)
  · intro i _
    exact (Nat.mod_lt _ (Nat.two_pow_pos b)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro i hi
    rw [lane_shift_mask hsb (by rw [mask_eq w n b hw]; exact lane_word w n _ hb hi),
      lane_word w n f hf hi]
theorem compactStep_eq {w h d : ℕ} (hh : 0 < h) (hhw : h ≤ w) (f : ℕ → ℕ)
    (hf : Fits h (2 ^ (d + 1)) f) :
    let x := packed w (2 ^ (d + 1)) f
    let b := patMask (2 * w) h d
    (x &&& b) + (((x >>> w) &&& b) <<< h) =
      packed (2 * w) (2 ^ d) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ h) := by
  dsimp only
  have h2w : 0 < 2 * w := by omega
  have hpow : 2 ^ h ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hhw
  let g : ℕ → ℕ := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have hsz : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
  have hlo : ∀ i < 2 ^ d, f (2 * i) < 2 ^ h := fun i hi => hf (2 * i) (by rw [hsz]; omega)
  have hhi : ∀ i < 2 ^ d, f (2 * i + 1) < 2 ^ h := fun i hi => hf (2 * i + 1) (by rw [hsz]; omega)
  have hfg : Fits (2 * w) (2 ^ d) g := fun i hi =>
    pair_bound le_rfl ((hlo i hi).trans_le hpow) ((hhi i hi).trans_le hpow)
  have hx : packed w (2 ^ (d + 1)) f = packed (2 * w) (2 ^ d) g := by
    rw [hsz, pairs w (2 ^ d) f]
  rw [hx, patMask_eq (2 * w) h d h2w, packed_and_mask h2w (by omega) g hfg,
    packed_shr_and_mask h2w (by omega) g hfg, Nat.shiftLeft_eq, pack_scale, pack_add]
  refine pack_congr (2 * w) (2 ^ d) fun i hi => ?_
  have h1 : g i % 2 ^ h = f (2 * i) := by
    dsimp only [g]
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hhw
    rw [hq, show f (2 * i + 1) * (2 ^ h * q) = (f (2 * i + 1) * q) * 2 ^ h by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlo i hi)]
  have h2 : (g i >>> w) % 2 ^ h = f (2 * i + 1) := by
    have hdiv : g i >>> w = f (2 * i + 1) := by
      dsimp only [g]
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt ((hlo i hi).trans_le hpow), Nat.zero_add]
    rw [hdiv, Nat.mod_eq_of_lt (hhi i hi)]
  rw [h1, h2]
def mkCompactMasks : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | d + 1, w, h =>
    force (patMask (2 * w) h d) fun b =>
      (w, h, b) :: mkCompactMasks d (2 * w) (2 * h)
def applyCompactMasks : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, b) :: rest, x =>
    force x fun x => applyCompactMasks rest ((x &&& b) + (((x >>> w) &&& b) <<< h))
theorem applyCompactMasks_eq : ∀ (d w h : ℕ), 0 < h → h ≤ w →
    ∀ (f : ℕ → ℕ), Fits h (2 ^ d) f →
      applyCompactMasks (mkCompactMasks d w h) (packed w (2 ^ d) f) = packed h (2 ^ d) f
  | 0, w, h, _, _, f, _ => by simp [mkCompactMasks, applyCompactMasks, packed, word]
  | d + 1, w, h, hh, hhw, f, hf => by
    rw [mkCompactMasks, force_eq, applyCompactMasks, force_eq, compactStep_eq hh hhw f hf]
    let g : ℕ → ℕ := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ h
    have hsz : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
    have hfg : Fits (2 * h) (2 ^ d) g := fun i hi =>
      pair_bound le_rfl (hf (2 * i) (by rw [hsz]; omega)) (hf (2 * i + 1) (by rw [hsz]; omega))
    rw [applyCompactMasks_eq d (2 * w) (2 * h) (by omega) (by omega) g hfg]
    rw [hsz, pairs h (2 ^ d) f]
def mkSpreadMasksGo (d w p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let m := 1 <<< k
    force (patMask (2 * p * m) (w * m) (d - (k + 1))) fun b =>
      ((p - w) * m, b) :: mkSpreadMasksGo d w p k
def mkSpreadMasks (d w p : ℕ) : List (ℕ × ℕ) := mkSpreadMasksGo d w p d
def applySpreadMasks : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (sh, b) :: rest, x =>
    force x fun x =>
    force (x &&& b) fun lo =>
      applySpreadMasks rest (lo + ((x - lo) <<< sh))
theorem raiseStage_eq {w p m r : ℕ} (hw : 0 < w) (hwp : w ≤ p) (hm : 0 < m)
    (f : ℕ → ℕ) (hf : Fits (w * m) (2 * 2 ^ r) f) :
    let x := packed (2 * p * m) (2 ^ r) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ (w * m))
    let b := patMask (2 * p * m) (w * m) r
    let lo := x &&& b
    lo + ((x - lo) <<< ((p - w) * m)) = packed (p * m) (2 * 2 ^ r) f := by
  dsimp only
  have h2pm : 0 < 2 * p * m := by nlinarith
  have hwm_le : w * m ≤ p * m := Nat.mul_le_mul_right m hwp
  let g : ℕ → ℕ := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ (w * m)
  have hlo : ∀ i < 2 ^ r, f (2 * i) < 2 ^ (w * m) := fun i hi => hf (2 * i) (by omega)
  have hhi : ∀ i < 2 ^ r, f (2 * i + 1) < 2 ^ (w * m) := fun i hi => hf (2 * i + 1) (by omega)
  have hfg : Fits (2 * p * m) (2 ^ r) g := fun i hi => by
    have h1 := pair_bound (w := w * m) (h := w * m) le_rfl (hlo i hi) (hhi i hi)
    have h3 : 2 ^ (2 * (w * m)) ≤ 2 ^ (2 * p * m) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact h1.trans_le h3
  have hlo_eq : packed (2 * p * m) (2 ^ r) g &&& patMask (2 * p * m) (w * m) r =
      packed (2 * p * m) (2 ^ r) (fun i => f (2 * i)) := by
    rw [patMask_eq (2 * p * m) (w * m) r h2pm, packed_and_mask h2pm (by nlinarith) g hfg]
    refine pack_congr (2 * p * m) (2 ^ r) fun i hi => ?_
    dsimp only [g]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlo i hi)]
  rw [hlo_eq, pack_sub _ _ g (fun i => f (2 * i)) (fun i _ => Nat.le_add_right _ _)]
  have hsub : packed (2 * p * m) (2 ^ r) (fun i => g i - f (2 * i)) =
      packed (2 * p * m) (2 ^ r) (fun i => f (2 * i + 1) * 2 ^ (w * m)) :=
    pack_congr _ _ fun i _ => Nat.add_sub_cancel_left _ _
  rw [hsub, Nat.shiftLeft_eq, pack_scale, pack_add]
  have h2eq : 2 * (p * m) = 2 * p * m := by ring
  rw [pairs (p * m) (2 ^ r) f, h2eq]
  refine pack_congr (2 * p * m) (2 ^ r) fun i _ => ?_
  rw [Nat.mul_assoc, ← pow_add, show w * m + (p - w) * m = p * m by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hwp]]
theorem applySpreadMasksGo_eq (d w p : ℕ) (hw : 0 < w) (hwp : w ≤ p) (f : ℕ → ℕ)
    (hf : Fits w (2 ^ d) f) :
    ∀ k, k ≤ d →
      applySpreadMasks (mkSpreadMasksGo d w p k)
        (packed (p * 2 ^ k) (2 ^ (d - k)) (fun i => packed w (2 ^ k) (fun j => f (i * 2 ^ k + j)))) =
      packed p (2 ^ d) f
  | 0, _ => by
    simp only [mkSpreadMasksGo, applySpreadMasks, Nat.sub_zero, pow_zero, Nat.mul_one]
    refine pack_congr p (2 ^ d) fun i _ => by simp [packed, word]
  | k + 1, hk => by
    rw [mkSpreadMasksGo, force_eq, applySpreadMasks, force_eq, force_eq, Nat.one_shiftLeft]
    set m := 2 ^ k
    set r := d - (k + 1)
    have hm_pos : 0 < m := Nat.two_pow_pos k
    have hdr : d - k = r + 1 := by omega
    let blk : ℕ → ℕ := fun i => packed w m (fun j => f (i * m + j))
    have hblk_fit : Fits (w * m) (2 * 2 ^ r) blk := fun i hi => by
      apply packed_lt w m
      intro j hj
      apply hf
      have hbd : 2 * 2 ^ r * m = 2 ^ d := by
        rw [show 2 * 2 ^ r * m = 2 ^ (r + 1) * 2 ^ k by rw [pow_succ'], ← pow_add, show r + 1 + k = d by omega]
      nlinarith
    have h2pm : p * 2 ^ (k + 1) = 2 * p * m := by rw [pow_succ']; ring
    have hblk_eq : packed (p * 2 ^ (k + 1)) (2 ^ r) (fun i => packed w (2 ^ (k + 1)) (fun j => f (i * 2 ^ (k + 1) + j))) =
        packed (2 * p * m) (2 ^ r) (fun i => blk (2 * i) + blk (2 * i + 1) * 2 ^ (w * m)) := by
      rw [h2pm]
      refine pack_congr (2 * p * m) (2 ^ r) fun i _ => ?_
      have h2k : 2 ^ (k + 1) = m + m := by dsimp only [m]; rw [pow_succ]; omega
      unfold blk packed
      rw [h2k, Cyclo43.Words.split (2 ^ w) m m, ← pow_mul, Nat.mul_comm (2 ^ (w * m))]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        congr 2; ring
      · congr 1
        refine sum_congr rfl fun j _ => ?_
        congr 2; ring
    rw [hblk_eq, raiseStage_eq hw hwp hm_pos blk hblk_fit]
    have hsz : 2 * 2 ^ r = 2 ^ (d - k) := by rw [hdr, pow_succ']
    rw [hsz]
    exact applySpreadMasksGo_eq d w p hw hwp f hf k (by omega)
theorem applySpreadMasks_eq (d w p : ℕ) (hw : 0 < w) (hwp : w ≤ p) (f : ℕ → ℕ)
    (hf : Fits w (2 ^ d) f) :
    applySpreadMasks (mkSpreadMasks d w p) (packed w (2 ^ d) f) = packed p (2 ^ d) f := by
  have h := applySpreadMasksGo_eq d w p hw hwp f hf d le_rfl
  rw [Nat.sub_self, pow_zero] at h
  have h1 : packed (p * 2 ^ d) 1 (fun i => packed w (2 ^ d) (fun j => f (i * 2 ^ d + j))) =
      packed w (2 ^ d) f := by
    simp [packed, word]
  rw [h1] at h
  exact h
def swarLe32Pre (o hi cap x : ℕ) : Bool :=
  (((hi + o * cap - x) &&& hi) == hi)
theorem swarLe32Pre_sound {g cap : ℕ} (hcap : cap < 2 ^ 31) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ g, f i < 2 ^ 31)
    (ok : swarLe32Pre (ones 32 (2 ^ g)) (ones 32 (2 ^ g) <<< 31) cap (packed 32 (2 ^ g) f) = true) :
    ∀ i < 2 ^ g, f i ≤ cap := by
  unfold swarLe32Pre at ok
  simp only [beq_iff_eq] at ok
  have h32 : (0 : ℕ) < 32 := by decide
  have hhi : ones 32 (2 ^ g) <<< 31 = packed 32 (2 ^ g) (fun _ => 2 ^ 31) := by
    rw [Nat.shiftLeft_eq, constant_eq 32 (2 ^ g) (2 ^ 31) h32]
  have hcapW : ones 32 (2 ^ g) * cap = packed 32 (2 ^ g) (fun _ => cap) := constant_eq 32 (2 ^ g) cap h32
  have hadd : (ones 32 (2 ^ g) <<< 31) + ones 32 (2 ^ g) * cap = packed 32 (2 ^ g) (fun _ => 2 ^ 31 + cap) := by
    rw [hhi, hcapW, pack_add]
  have hge : ∀ i < 2 ^ g, f i ≤ 2 ^ 31 + cap := fun i hi => by have := hf i hi; omega
  have hsub : (ones 32 (2 ^ g) <<< 31) + ones 32 (2 ^ g) * cap - packed 32 (2 ^ g) f =
      packed 32 (2 ^ g) (fun i => 2 ^ 31 + cap - f i) := by
    rw [hadd, pack_sub 32 (2 ^ g) _ f hge]
  have hfit : Fits 32 (2 ^ g) (fun i => 2 ^ 31 + cap - f i) := fun i hi => by
    dsimp only; have := hf i hi; omega
  rw [hsub, hhi] at ok
  intro i hi
  have hbit := congrArg (fun z : ℕ => z.testBit (32 * i + 31)) ok
  rw [Nat.testBit_and] at hbit
  have h1 : (packed 32 (2 ^ g) (fun j => 2 ^ 31 + cap - f j)).testBit (32 * i + 31) =
      (2 ^ 31 + cap - f i).testBit 31 := by
    have hl := lane_word 32 (2 ^ g) (fun j => 2 ^ 31 + cap - f j) hfit hi
    have htb := congrArg (fun z : ℕ => z.testBit 31) hl
    rw [lane, Nat.testBit_mod_two_pow, decide_eq_true (by decide : 31 < 32), Bool.true_and,
      Nat.testBit_shiftRight] at htb
    exact htb
  have h2 : (packed 32 (2 ^ g) (fun _ => 2 ^ 31)).testBit (32 * i + 31) = true := by
    have hl := lane_word 32 (2 ^ g) (fun _ => 2 ^ 31) (fun _ _ => by decide) hi
    have htb := congrArg (fun z : ℕ => z.testBit 31) hl
    rw [lane, Nat.testBit_mod_two_pow, decide_eq_true (by decide : 31 < 32), Bool.true_and,
      Nat.testBit_shiftRight] at htb
    exact htb
  rw [h1, h2, Bool.and_true] at hbit
  have hge31 : 2 ^ 31 ≤ 2 ^ 31 + cap - f i := Nat.ge_two_pow_of_testBit hbit
  have := hf i hi
  omega
def oddEdge (j : ℕ) : ℕ := Task4791Edges.edge j / 2
theorem edge_0_pos : 0 < Task4791Edges.edge 0 := by decide +kernel
theorem edge_pos {j : ℕ} (hj : j < 15826944) : 0 < Task4791Edges.edge j := by
  by_cases h0 : j = 0
  · subst h0; exact edge_0_pos
  · by_contra he
    have he0 : Task4791Edges.edge j = 0 := by omega
    have hle : j ≤ logBin R524k 1 := (le_index_all hj (by decide)).mp (by omega)
    have h1 : logBin R524k 1 = 0 := by simp [logBin]
    omega
theorem edge_mono {j1 j2 : ℕ} (h12 : j1 ≤ j2) (hj2 : j2 < 15826944) :
    Task4791Edges.edge j1 ≤ Task4791Edges.edge j2 := by
  have hpos := edge_pos hj2
  have h2 : j2 ≤ logBin R524k (Task4791Edges.edge j2) := (le_index_all hj2 hpos).mp le_rfl
  exact (le_index_all (by omega) hpos).mpr (h12.trans h2)
theorem oddEdge_mono {j1 j2 : ℕ} (h12 : j1 ≤ j2) (hj2 : j2 < 15826944) :
    oddEdge j1 ≤ oddEdge j2 :=
  Nat.div_le_div_right (edge_mono h12 hj2)
theorem edge_10930000_lt : Task4791Edges.edge 10930000 < 2000000000 := by decide +kernel
theorem oddEdge_lt_B {j : ℕ} (hj : j ≤ 10930000) : oddEdge j < 1000000000 := by
  have h2 := (edge_mono hj (by decide)).trans_lt edge_10930000_lt
  unfold oddEdge
  omega
theorem oddEdge_lt_2p30 {j : ℕ} (hj : j ≤ 10930000) : oddEdge j < 2 ^ 30 := by
  have := oddEdge_lt_B hj
  omega
theorem edge_2015232_ge : 46 ≤ Task4791Edges.edge 2015232 := by decide +kernel
theorem edge_tile0 (b : ℕ) :
    Task4791Edges.edge (512 * b) = ((seed b).1 + (2 ^ 104 - 1)) >>> 104 := by
  unfold Task4791Edges.edge ceilProd
  have hdiv : 512 * b / tileSize = b := by dsimp only [tileSize]; omega
  have hmod : Nat.mod (512 * b) tileSize = 0 := by
    dsimp only [tileSize]; exact Nat.mul_mod_right 512 b
  rw [hdiv, hmod]
  have h0 : (Low43.Edges.atIndex spec524k 0).1 = 2 ^ 104 := by
    rw [Low43.Edges.atIndex]; simp [Low43.Edges.one, spec524k, scale524k]
  rw [h0, Nat.shiftRight_eq_div_pow]
  have h208 : (2 : ℕ) ^ 208 = 2 ^ 104 * 2 ^ 104 := by norm_num
  rw [h208]
  have h1 : (seed b).1 * 2 ^ 104 + (2 ^ 104 * 2 ^ 104 - 1) =
      ((seed b).1 + (2 ^ 104 - 1)) * 2 ^ 104 + (2 ^ 104 - 1) := by
    have hp : 0 < (2 : ℕ) ^ 104 := Nat.two_pow_pos 104
    have hp2 : 0 < (2 : ℕ) ^ 104 * 2 ^ 104 := Nat.mul_pos hp hp
    zify [hp, hp2]
    ring
  rw [h1, ← Nat.div_div_eq_div_mul, Nat.mul_comm ((seed b).1 + (2 ^ 104 - 1)),
    Nat.mul_add_div (Nat.two_pow_pos 104)]
  have hlt : (2 ^ 104 - 1) / 2 ^ 104 = 0 := Nat.div_eq_of_lt (by have := Nat.two_pow_pos 104; omega)
  rw [hlt, Nat.add_zero]
def fastFirstOddEdge (b : ℕ) : ℕ := (((seed b).1 + ((1 <<< 104) - 1)) >>> 104) >>> 1
theorem fastFirstOddEdge_eq (b : ℕ) : fastFirstOddEdge b = oddEdge (512 * b) := by
  unfold fastFirstOddEdge oddEdge
  rw [edge_tile0, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, pow_one]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cRound : Cache roundInput := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cOutM : Cache outputMask := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTileMask48 : Cache (patMask 256 48 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM0 : Cache (patMask 512 32 8) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM1 : Cache (patMask 1024 64 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM2 : Cache (patMask 2048 128 6) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM3 : Cache (patMask 4096 256 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM4 : Cache (patMask 8192 512 4) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM5 : Cache (patMask 16384 1024 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM6 : Cache (patMask 32768 2048 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM7 : Cache (patMask 65536 4096 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cTM8 : Cache (patMask 131072 8192 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def compactTileFast (m0 m1 m2 m3 m4 m5 m6 m7 m8 x : ℕ) : ℕ :=
  force ((x &&& m0) + (((x >>> 256) &&& m0) <<< 32)) fun x =>
  force ((x &&& m1) + (((x >>> 512) &&& m1) <<< 64)) fun x =>
  force ((x &&& m2) + (((x >>> 1024) &&& m2) <<< 128)) fun x =>
  force ((x &&& m3) + (((x >>> 2048) &&& m3) <<< 256)) fun x =>
  force ((x &&& m4) + (((x >>> 4096) &&& m4) <<< 512)) fun x =>
  force ((x &&& m5) + (((x >>> 8192) &&& m5) <<< 1024)) fun x =>
  force ((x &&& m6) + (((x >>> 16384) &&& m6) <<< 2048)) fun x =>
  force ((x &&& m7) + (((x >>> 32768) &&& m7) <<< 4096)) fun x =>
    (x &&& m8) + (((x >>> 65536) &&& m8) <<< 8192)
theorem compactTileFast_eq_apply (x : ℕ) :
    compactTileFast cTM0.val cTM1.val cTM2.val cTM3.val cTM4.val cTM5.val cTM6.val cTM7.val cTM8.val x =
      applyCompactMasks (mkCompactMasks 9 256 32) x := by
  unfold compactTileFast
  rw [cTM0.eq, cTM1.eq, cTM2.eq, cTM3.eq, cTM4.eq, cTM5.eq, cTM6.eq, cTM7.eq, cTM8.eq]
  simp only [mkCompactMasks, applyCompactMasks, force_eq]
def tileOddEdgesFast (rIn outM m48 m0 m1 m2 m3 m4 m5 m6 m7 m8 b : ℕ) : ℕ :=
  let x := (seed b).1
  force (((((lower * x + rIn) >>> 208) &&& outM) >>> 1) &&& m48) fun raw =>
    compactTileFast m0 m1 m2 m3 m4 m5 m6 m7 m8 raw
theorem packedTile_eq_packed {b : ℕ} (hb : b < 30912) :
    packedTile lower (seed b).1 = packed 256 512 (fun i => Task4791Edges.edge (512 * b + i)) := by
  have hp : passes b = true := valid_all b (Nat.zero_le _) (by omega)
  unfold passes at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hx : (seed b).1 ≤ 2 ^ 148 := (ordered (seed_covers b)).trans hp.1
  have hf : ∀ r < tileSize, (Low43.Edges.atIndex spec524k r).1 ≤ 2 ^ 105 := fun r hr =>
    (ordered (atIndex_covers524k r)).trans (micro_upper hr)
  have hlt : packedTile lower (seed b).1 < (2 ^ 256) ^ 512 := by
    have h1 : packedTile lower (seed b).1 ≤ outputMask := Nat.and_le_right
    have hm : outputMask < (2 ^ 256) ^ 512 := by
      have : outputMask = packed 256 512 (fun _ => 2 ^ 48 - 1) := by
        unfold outputMask rep tileSize
        rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.one_shiftLeft]
        have hones : ((2 ^ (256 * 512) - 1) / (2 ^ 256 - 1)) = ones 256 512 := by
          unfold ones; rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
        rw [hones, Nat.mul_comm, constant_eq 256 512 (2 ^ 48 - 1) (by decide)]
      rw [this]
      exact word_bound (2 ^ 256) 512 _ (Nat.two_pow_pos 256) (fun _ _ =>
        (Nat.sub_lt (Nat.two_pow_pos 48) (by decide)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 48 ≤ 256)))
    exact Nat.lt_of_le_of_lt h1 hm
  have h3 (i : ℕ) (hi : i < 512) :
      Task4791Edges.edge (512 * b + i) = ceilProd (seed b).1 (Low43.Edges.atIndex spec524k i).1 := by
    unfold Task4791Edges.edge
    have hd : (512 * b + i) / tileSize = b := by dsimp only [tileSize]; omega
    have hmo : Nat.mod (512 * b + i) tileSize = i := by
      change (512 * b + i) % 512 = i
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rw [hd, hmo]
  apply extWord (by decide) hlt
  · intro i hi
    dsimp only
    have h1 := packed_at (fun k => (Low43.Edges.atIndex spec524k k).1) lower_spec hx hf hi
    have h2 : Low43.Words.lane 256 i (packedTile lower (seed b).1) < 2 ^ 256 :=
      Nat.mod_lt _ (Nat.two_pow_pos 256)
    rw [h3 i hi, ← h1]; exact h2
  · intro i hi
    have h1 := packed_at (fun k => (Low43.Edges.atIndex spec524k k).1) lower_spec hx hf hi
    rw [h3 i hi]; exact h1
theorem tileOddEdgesFast_eq {b : ℕ} (hb : b < 21346) :
    tileOddEdgesFast cRound.val cOutM.val cTileMask48.val cTM0.val cTM1.val cTM2.val cTM3.val cTM4.val cTM5.val cTM6.val cTM7.val cTM8.val b =
      packed 32 512 (fun i => oddEdge (512 * b + i)) := by
  unfold tileOddEdgesFast
  rw [cRound.eq, cOutM.eq, cTileMask48.eq, force_eq, compactTileFast_eq_apply]
  change applyCompactMasks (mkCompactMasks 9 256 32)
    ((packedTile lower (seed b).1 >>> 1) &&& patMask 256 48 9) = _
  rw [packedTile_eq_packed (by omega), patMask_eq 256 48 9 (by decide)]
  have hfit256 : Fits 256 512 (fun i => Task4791Edges.edge (512 * b + i)) := fun i hi => by
    have h := (edge_mono (j1 := 512 * b + i) (j2 := 10930000) (by omega) (by decide)).trans_lt edge_10930000_lt
    exact h.trans ((by decide : 2000000000 < 2 ^ 31).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 31 ≤ 256)))
  have h512 : (2 ^ 9 : ℕ) = 512 := by decide
  rw [h512, packed_shr_and_mask (by decide) (by decide) _ hfit256]
  have hcongr : packed 256 512 (fun i => (Task4791Edges.edge (512 * b + i) >>> 1) % 2 ^ 48) =
      packed 256 512 (fun i => oddEdge (512 * b + i)) := by
    refine pack_congr 256 512 fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hlt := oddEdge_lt_2p30 (j := 512 * b + i) (by omega)
    exact Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 30 ≤ 48)))
  rw [hcongr]
  have hfit32 : Fits 32 (2 ^ 9) (fun i => oddEdge (512 * b + i)) := fun i hi =>
    (oddEdge_lt_2p30 (j := 512 * b + i) (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 30 ≤ 32))
  simpa only [h512] using applyCompactMasks_eq 9 256 32 (by decide) (by decide) _ hfit32
def collectEdgesFast (rIn outM m48 m0 m1 m2 m3 m4 m5 m6 m7 m8 : ℕ) : ℕ → ℕ → ℕ
  | 0, b0 => tileOddEdgesFast rIn outM m48 m0 m1 m2 m3 m4 m5 m6 m7 m8 b0
  | k + 1, b0 =>
    force (collectEdgesFast rIn outM m48 m0 m1 m2 m3 m4 m5 m6 m7 m8 k b0) fun lo =>
    force (collectEdgesFast rIn outM m48 m0 m1 m2 m3 m4 m5 m6 m7 m8 k (b0 + (1 <<< k))) fun hi =>
      lo + (hi <<< (32 * (512 * (1 <<< k))))
theorem collectEdgesFast_eq : ∀ (k b0 : ℕ), b0 + 2 ^ k ≤ 21346 →
    collectEdgesFast cRound.val cOutM.val cTileMask48.val cTM0.val cTM1.val cTM2.val cTM3.val cTM4.val cTM5.val cTM6.val cTM7.val cTM8.val k b0 =
      packed 32 (512 * 2 ^ k) (fun i => oddEdge (512 * b0 + i))
  | 0, b0, hb => by
    dsimp only [collectEdgesFast]
    rw [pow_zero, Nat.mul_one]
    exact tileOddEdgesFast_eq (by omega)
  | k + 1, b0, hb => by
    dsimp only [collectEdgesFast]
    rw [force_eq, force_eq, Nat.one_shiftLeft]
    have h1 : b0 + 2 ^ k ≤ 21346 := by have := Nat.two_pow_pos k; omega
    have h2 : b0 + 2 ^ k + 2 ^ k ≤ 21346 := by rw [pow_succ] at hb; omega
    rw [collectEdgesFast_eq k b0 h1, collectEdgesFast_eq k (b0 + 2 ^ k) h2]
    rw [Nat.shiftLeft_eq, pow_mul, show 512 * 2 ^ (k + 1) = 512 * 2 ^ k + 512 * 2 ^ k by rw [pow_succ]; ring]
    unfold packed
    rw [Cyclo43.Words.split (2 ^ 32) (512 * 2 ^ k) (512 * 2 ^ k), Nat.mul_comm ((2 ^ 32) ^ (512 * 2 ^ k))]
    have hshift : (fun i => oddEdge (512 * (b0 + 2 ^ k) + i)) =
        (fun i => oddEdge (512 * b0 + (512 * 2 ^ k + i))) := by
      funext i; congr 1; ring
    rw [hshift]
def oddStrikeBin (start len p : ℕ) : ℕ :=
  let s := Nat.mod start p
  let target := (p - 1) / 2
  let phase := bif Nat.ble s target then target - s else p + target - s
  repeatBitsBin 30 p ((len + p - 1) / p) (1 <<< phase)
theorem oddStrikeBin_testBit {start len p k : ℕ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hlen : len < 2 ^ 29) (hk : k < len) :
    (oddStrikeBin start len p).testBit k = decide (p ∣ (2 * (start + k) + 1)) := by
  unfold oddStrikeBin
  dsimp only
  set s := Nat.mod start p
  set target := (p - 1) / 2
  set phase := bif Nat.ble s target then target - s else p + target - s
  have hphase_eq : phase = if s ≤ target then target - s else p + target - s := by
    dsimp only [phase]
    cases hb : Nat.ble s target
    · have hgt : ¬ s ≤ target := by intro h; exact absurd (Nat.ble_eq.mpr h) (by simp [hb])
      simp [hgt]
    · have hle : s ≤ target := Nat.ble_eq.mp hb
      simp [hle]
  have hphase_lt : phase < p := by
    have hs : s < p := Nat.mod_lt start hp
    rw [hphase_eq]; dsimp only [target]; split_ifs <;> omega
  have h1lt : (1 <<< phase) < 2 ^ p := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hphase_lt
  have hrep : (len + p - 1) / p < 2 ^ 30 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h29 : (2 : ℕ) ^ 30 = 2 ^ 29 + 2 ^ 29 := by decide
    have h1p : 1 ≤ p := hp
    have hsub : len + p - 1 ≤ len + p := Nat.sub_le _ _
    have hmul : len + p < p * 2 ^ 30 := by nlinarith
    rw [Nat.mul_comm] at hmul; omega
  rw [repeatBitsBin_testBit hp h1lt hrep k]
  have hdiv : k / p < (len + p - 1) / p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.div_add_mod (len + p - 1) p
    have hr := Nat.mod_lt (len + p - 1) hp
    rw [Nat.mul_comm p] at h
    omega
  rw [decide_eq_true hdiv, Bool.true_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hs : s < p := Nat.mod_lt start hp
  have hkr : k % p < p := Nat.mod_lt k hp
  have h2t : 2 * target + 1 = p := by dsimp only [target]; omega
  have hmod : 2 * (start + k) + 1 ≡ 2 * (s + k % p) + 1 [MOD p] := by
    have h1 : start + k ≡ s + k % p [MOD p] := (Nat.mod_modEq start p).symm.add (Nat.mod_modEq k p).symm
    exact (h1.mul_left 2).add_right 1
  rw [← Nat.modEq_zero_iff_dvd]
  have heq : (2 * (start + k) + 1 ≡ 0 [MOD p]) ↔ (2 * (s + k % p) + 1 ≡ 0 [MOD p]) :=
    ⟨fun h => hmod.symm.trans h, fun h => hmod.trans h⟩
  rw [heq, Nat.modEq_zero_iff_dvd, hphase_eq]
  constructor
  · intro hpk
    have hsum : 2 * (s + k % p) + 1 = p ∨ 2 * (s + k % p) + 1 = 3 * p := by
      split_ifs at hpk <;> omega
    rcases hsum with h | h
    · rw [h]
    · rw [h]; exact dvd_mul_left p 3
  · intro hdvd
    obtain ⟨m, hm⟩ := hdvd
    have hlt : 2 * (s + k % p) + 1 < 4 * p := by omega
    have hne0 : m ≠ 0 := by intro h0; subst h0; omega
    have hne2 : m ≠ 2 := by intro h2; subst h2; omega
    have hm_lt : m < 4 := by nlinarith
    have hm13 : m = 1 ∨ m = 3 := by omega
    split_ifs <;> rcases hm13 with rfl | rfl <;> omega
def mkWheelLive (L : ℕ) (ps : List ℕ) : ℕ :=
  let hit := (ps.foldl (fun acc p => acc ||| oddStrikeBin 0 L p) 0) &&& ((1 <<< L) - 1)
  ((1 <<< L) - 1) ^^^ hit
private theorem foldl_strike_testBit (L k : ℕ) (hL : L < 2 ^ 29) (hk : k < L) :
    ∀ (ps : List ℕ) (acc : ℕ), (∀ p ∈ ps, 0 < p ∧ p % 2 = 1) →
      (ps.foldl (fun a p => a ||| oddStrikeBin 0 L p) acc).testBit k =
        (acc.testBit k || ps.any (fun p => decide (p ∣ (2 * k + 1))))
  | [], acc, _ => by simp
  | p :: ps, acc, hps => by
    have hp := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 0 < q ∧ q % 2 = 1 := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, List.any_cons, foldl_strike_testBit L k hL hk ps _ hps',
      Nat.testBit_or, oddStrikeBin_testBit hp.1 hp.2 hL hk, Nat.zero_add, Bool.or_assoc]
theorem mkWheelLive_lt (L : ℕ) (ps : List ℕ) : mkWheelLive L ps < 2 ^ L := by
  unfold mkWheelLive
  dsimp only
  rw [Nat.one_shiftLeft]
  have h1 : 2 ^ L - 1 < 2 ^ L := Nat.sub_lt (Nat.two_pow_pos L) (by decide)
  exact Nat.xor_lt_two_pow h1 (Nat.lt_of_le_of_lt Nat.and_le_right h1)
theorem mkWheelLive_testBit {L k : ℕ} (ps : List ℕ) (hL : L < 2 ^ 29)
    (hps : ∀ p ∈ ps, 0 < p ∧ p % 2 = 1) (hk : k < L) :
    (mkWheelLive L ps).testBit k = !ps.any (fun p => decide (p ∣ (2 * k + 1))) := by
  unfold mkWheelLive
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true hk, Bool.and_true, foldl_strike_testBit L k hL hk ps 0 hps,
    Nat.zero_testBit, Bool.false_or, Bool.true_xor]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWheelA : Cache (mkWheelLive 15015 [3, 5, 7, 11, 13]) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWheelB : Cache (mkWheelLive 215441 [17, 19, 23, 29]) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWheelC : Cache (mkWheelLive 2022161 [31, 37, 41, 43]) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def repeatWheel (L wLive start len : ℕ) : ℕ :=
  let r := Nat.mod start L
  let reps := (len + r + L - 1) / L
  (repeatBitsBin 25 L reps wLive >>> r) &&& ((1 <<< len) - 1)
theorem repeatWheel_testBit {L : ℕ} (ps : List ℕ) (hLp : 0 < L) (hL : L < 2 ^ 29)
    (hps : ∀ p ∈ ps, 0 < p ∧ p % 2 = 1 ∧ p ∣ L) (start len k : ℕ)
    (hrep : (len + L + L) / L < 2 ^ 25) :
    (repeatWheel L (mkWheelLive L ps) start len).testBit k =
      (decide (k < len) && !ps.any (fun p => decide (p ∣ (2 * (start + k) + 1)))) := by
  unfold repeatWheel
  dsimp only
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < len
  · rw [decide_eq_true hk, Bool.and_true, Bool.true_and, Nat.testBit_shiftRight]
    have hr : Nat.mod start L < L := Nat.mod_lt start hLp
    have hrep' : (len + Nat.mod start L + L - 1) / L < 2 ^ 25 :=
      (Nat.div_le_div_right (by omega : len + Nat.mod start L + L - 1 ≤ len + L + L)).trans_lt hrep
    rw [repeatBitsBin_testBit hLp (mkWheelLive_lt L ps) hrep']
    have hdiv : (Nat.mod start L + k) / L < (len + Nat.mod start L + L - 1) / L := by
      apply (Nat.div_lt_iff_lt_mul hLp).mpr
      have h := Nat.div_add_mod (len + Nat.mod start L + L - 1) L
      have hm := Nat.mod_lt (len + Nat.mod start L + L - 1) hLp
      rw [Nat.mul_comm L] at h
      omega
    rw [decide_eq_true hdiv, Bool.true_and,
      mkWheelLive_testBit ps hL (fun p hp => ⟨(hps p hp).1, (hps p hp).2.1⟩) (Nat.mod_lt _ hLp)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    have hdvdL : p ∣ L := (hps p hp).2.2
    have hmodL : (Nat.mod start L + k) % L ≡ start + k [MOD L] :=
      (Nat.mod_modEq _ L).trans ((Nat.mod_modEq start L).add_right k)
    have hmodp : 2 * ((Nat.mod start L + k) % L) + 1 ≡ 2 * (start + k) + 1 [MOD p] :=
      ((hmodL.of_dvd hdvdL).mul_left 2).add_right 1
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => hmodp.symm.trans h, fun h => hmodp.trans h⟩
  · simp [hk]
def flatOddSieve3W (wA wB wC start len : ℕ) : ℕ :=
  force (repeatWheel 15015 wA start len) fun mA =>
  force (repeatWheel 215441 wB start len) fun mB =>
  force (repeatWheel 2022161 wC start len) fun mC =>
    (mA &&& mB) &&& mC
def flatOddSieveClamped (wA wB wC start len : ℕ) : ℕ :=
  let lim := 500000000 - start
  let liveLen := bif Nat.ble len lim then len else lim
  flatOddSieve3W wA wB wC start liveLen
theorem coprime_wheel43_odd (n : ℕ) :
    (2 * n + 1).Coprime wheel43 ↔
      (!([3, 5, 7, 11, 13].any (fun p => decide (p ∣ (2 * n + 1))))) = true ∧
      (!([17, 19, 23, 29].any (fun p => decide (p ∣ (2 * n + 1))))) = true ∧
      (!([31, 37, 41, 43].any (fun p => decide (p ∣ (2 * n + 1))))) = true := by
  have hrad : (2 * n + 1).Coprime wheel43 ↔
      (2 * n + 1).Coprime (2 * (3 * 5 * 7 * 11 * 13) * (17 * 19 * 23 * 29) * (31 * 37 * 41 * 43)) :=
    ⟨fun h => h.coprime_dvd_right (by decide),
     fun h => (h.pow_right 4).coprime_dvd_right (by decide)⟩
  rw [hrad]
  have h2 : (2 * n + 1).Coprime 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hp : ∀ p : ℕ, p.Prime → ((2 * n + 1).Coprime p ↔ ¬ p ∣ (2 * n + 1)) := fun p hp =>
    Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  simp only [Nat.coprime_mul_iff_right,
    hp 3 (by decide), hp 5 (by decide), hp 7 (by decide), hp 11 (by decide), hp 13 (by decide),
    hp 17 (by decide), hp 19 (by decide), hp 23 (by decide), hp 29 (by decide),
    hp 31 (by decide), hp 37 (by decide), hp 41 (by decide), hp 43 (by decide),
    List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  tauto
theorem flatOddSieve3W_testBit (start len k : ℕ) (hlen : len ≤ 500000000) :
    (flatOddSieve3W cWheelA.val cWheelB.val cWheelC.val start len).testBit k =
      decide (k < len ∧ (2 * (start + k) + 1).Coprime wheel43) := by
  unfold flatOddSieve3W
  rw [cWheelA.eq, cWheelB.eq, cWheelC.eq, force_eq, force_eq, force_eq,
    Nat.testBit_and, Nat.testBit_and]
  have hA := repeatWheel_testBit (L := 15015) [3, 5, 7, 11, 13] (by decide) (by decide) (by decide) start len k (by omega)
  have hB := repeatWheel_testBit (L := 215441) [17, 19, 23, 29] (by decide) (by decide) (by decide) start len k (by omega)
  have hC := repeatWheel_testBit (L := 2022161) [31, 37, 41, 43] (by decide) (by decide) (by decide) start len k (by omega)
  rw [hA, hB, hC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, coprime_wheel43_odd]
  tauto
theorem flatOddSieveClamped_testBit (start len k : ℕ) :
    (flatOddSieveClamped cWheelA.val cWheelB.val cWheelC.val start len).testBit k =
      decide (k < len ∧ start + k < 500000000 ∧ (2 * (start + k) + 1).Coprime wheel43) := by
  unfold flatOddSieveClamped
  dsimp only
  cases hb : Nat.ble len (500000000 - start)
  · have hgt : ¬ len ≤ 500000000 - start := by intro h; exact absurd (Nat.ble_eq.mpr h) (by simp [hb])
    rw [Bool.cond_false, flatOddSieve3W_testBit start (500000000 - start) k (by omega)]
    apply decide_eq_decide.mpr; omega
  · have hle : len ≤ 500000000 - start := Nat.ble_eq.mp hb
    rw [Bool.cond_true, flatOddSieve3W_testBit start len k (by omega)]
    apply decide_eq_decide.mpr; omega
theorem flatOddSieveClamped_lt (start len : ℕ) :
    flatOddSieveClamped cWheelA.val cWheelB.val cWheelC.val start len < 2 ^ len := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [flatOddSieveClamped_testBit]
  simp [show ¬ k < len by omega]
noncomputable abbrev chunkEdgesCalc (b0 : ℕ) : ℕ :=
  collectEdgesFast cRound.val cOutM.val cTileMask48.val cTM0.val cTM1.val cTM2.val cTM3.val cTM4.val cTM5.val cTM6.val cTM7.val cTM8.val 10 b0
noncomputable abbrev chunkSieveCalc (b0 b1 : ℕ) : ℕ :=
  flatOddSieveClamped cWheelA.val cWheelB.val cWheelC.val (fastFirstOddEdge b0) (fastFirstOddEdge b1 - fastFirstOddEdge b0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_0 : Cache (chunkEdgesCalc 3936) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_0 : Cache (chunkSieveCalc 3936 4960) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_1 : Cache (chunkEdgesCalc 4960) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_1 : Cache (chunkSieveCalc 4960 5984) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_2 : Cache (chunkEdgesCalc 5984) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_2 : Cache (chunkSieveCalc 5984 7008) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_3 : Cache (chunkEdgesCalc 7008) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_3 : Cache (chunkSieveCalc 7008 8032) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_4 : Cache (chunkEdgesCalc 8032) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_4 : Cache (chunkSieveCalc 8032 9056) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_5 : Cache (chunkEdgesCalc 9056) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_5 : Cache (chunkSieveCalc 9056 10080) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_6 : Cache (chunkEdgesCalc 10080) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_6 : Cache (chunkSieveCalc 10080 11104) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_7 : Cache (chunkEdgesCalc 11104) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_7 : Cache (chunkSieveCalc 11104 12128) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_8 : Cache (chunkEdgesCalc 12128) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_8 : Cache (chunkSieveCalc 12128 13152) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_9 : Cache (chunkEdgesCalc 13152) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_9 : Cache (chunkSieveCalc 13152 14176) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_10 : Cache (chunkEdgesCalc 14176) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_10 : Cache (chunkSieveCalc 14176 15200) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_11 : Cache (chunkEdgesCalc 15200) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_11 : Cache (chunkSieveCalc 15200 16224) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_12 : Cache (chunkEdgesCalc 16224) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_12 : Cache (chunkSieveCalc 16224 17248) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_13 : Cache (chunkEdgesCalc 17248) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_13 : Cache (chunkSieveCalc 17248 18272) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_14 : Cache (chunkEdgesCalc 18272) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_14 : Cache (chunkSieveCalc 18272 19296) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_15 : Cache (chunkEdgesCalc 19296) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_15 : Cache (chunkSieveCalc 19296 20320) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdgesChunk_16 : Cache (chunkEdgesCalc 20320) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSieveChunk_16 : Cache (chunkSieveCalc 20320 21344) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def chunkEdges : ℕ → ℕ
  | 0 => cEdgesChunk_0.val
  | 1 => cEdgesChunk_1.val
  | 2 => cEdgesChunk_2.val
  | 3 => cEdgesChunk_3.val
  | 4 => cEdgesChunk_4.val
  | 5 => cEdgesChunk_5.val
  | 6 => cEdgesChunk_6.val
  | 7 => cEdgesChunk_7.val
  | 8 => cEdgesChunk_8.val
  | 9 => cEdgesChunk_9.val
  | 10 => cEdgesChunk_10.val
  | 11 => cEdgesChunk_11.val
  | 12 => cEdgesChunk_12.val
  | 13 => cEdgesChunk_13.val
  | 14 => cEdgesChunk_14.val
  | 15 => cEdgesChunk_15.val
  | _ => cEdgesChunk_16.val
noncomputable def chunkSieve : ℕ → ℕ
  | 0 => cSieveChunk_0.val
  | 1 => cSieveChunk_1.val
  | 2 => cSieveChunk_2.val
  | 3 => cSieveChunk_3.val
  | 4 => cSieveChunk_4.val
  | 5 => cSieveChunk_5.val
  | 6 => cSieveChunk_6.val
  | 7 => cSieveChunk_7.val
  | 8 => cSieveChunk_8.val
  | 9 => cSieveChunk_9.val
  | 10 => cSieveChunk_10.val
  | 11 => cSieveChunk_11.val
  | 12 => cSieveChunk_12.val
  | 13 => cSieveChunk_13.val
  | 14 => cSieveChunk_14.val
  | 15 => cSieveChunk_15.val
  | _ => cSieveChunk_16.val
theorem chunkEdges_spec {cid : ℕ} (hcid : cid < 17) :
    let sb0 := 123 + 32 * cid
    chunkEdges cid = packed 32 (32 * 16384) (fun i => oddEdge (16384 * sb0 + i)) := by
  dsimp only
  have heq : chunkEdges cid = chunkEdgesCalc (32 * (123 + 32 * cid)) := by
    interval_cases cid
    · exact cEdgesChunk_0.eq
    · exact cEdgesChunk_1.eq
    · exact cEdgesChunk_2.eq
    · exact cEdgesChunk_3.eq
    · exact cEdgesChunk_4.eq
    · exact cEdgesChunk_5.eq
    · exact cEdgesChunk_6.eq
    · exact cEdgesChunk_7.eq
    · exact cEdgesChunk_8.eq
    · exact cEdgesChunk_9.eq
    · exact cEdgesChunk_10.eq
    · exact cEdgesChunk_11.eq
    · exact cEdgesChunk_12.eq
    · exact cEdgesChunk_13.eq
    · exact cEdgesChunk_14.eq
    · exact cEdgesChunk_15.eq
    · exact cEdgesChunk_16.eq
  rw [heq]
  have hb : 32 * (123 + 32 * cid) + 2 ^ 10 ≤ 21346 := by omega
  have h := collectEdgesFast_eq 10 (32 * (123 + 32 * cid)) hb
  have h1 : 512 * 2 ^ 10 = 32 * 16384 := by decide
  have h2 : 512 * (32 * (123 + 32 * cid)) = 16384 * (123 + 32 * cid) := by ring
  simpa only [h1, h2] using h
theorem chunkSieve_spec {cid : ℕ} (hcid : cid < 17) :
    let sb0 := 123 + 32 * cid
    let sb1 := sb0 + 32
    chunkSieve cid = flatOddSieveClamped cWheelA.val cWheelB.val cWheelC.val (oddEdge (16384 * sb0))
      (oddEdge (16384 * sb1) - oddEdge (16384 * sb0)) := by
  dsimp only
  have heq : chunkSieve cid = chunkSieveCalc (32 * (123 + 32 * cid)) (32 * (123 + 32 * cid + 32)) := by
    interval_cases cid
    · exact cSieveChunk_0.eq
    · exact cSieveChunk_1.eq
    · exact cSieveChunk_2.eq
    · exact cSieveChunk_3.eq
    · exact cSieveChunk_4.eq
    · exact cSieveChunk_5.eq
    · exact cSieveChunk_6.eq
    · exact cSieveChunk_7.eq
    · exact cSieveChunk_8.eq
    · exact cSieveChunk_9.eq
    · exact cSieveChunk_10.eq
    · exact cSieveChunk_11.eq
    · exact cSieveChunk_12.eq
    · exact cSieveChunk_13.eq
    · exact cSieveChunk_14.eq
    · exact cSieveChunk_15.eq
    · exact cSieveChunk_16.eq
  rw [heq, chunkSieveCalc, fastFirstOddEdge_eq, fastFirstOddEdge_eq]
  have h1 : 512 * (32 * (123 + 32 * cid)) = 16384 * (123 + 32 * cid) := by ring
  have h2 : 512 * (32 * (123 + 32 * cid + 32)) = 16384 * (123 + 32 * cid + 32) := by ring
  rw [h1, h2]
noncomputable def sbEdges32 (idx : ℕ) : ℕ :=
  let cid := idx / 32
  let off := idx % 32
  (chunkEdges cid >>> (32 * 16384 * off)) &&& ((1 <<< (32 * 16384)) - 1)
theorem sbEdges32_spec {idx : ℕ} (hidx : idx < 541) :
    sbEdges32 idx = packed 32 16384 (fun i => oddEdge (16384 * (123 + idx) + i)) := by
  unfold sbEdges32
  dsimp only
  have hcid : idx / 32 < 17 := by omega
  have hoff : idx % 32 < 32 := Nat.mod_lt idx (by decide)
  rw [chunkEdges_spec hcid]
  have hfit : Fits 32 (32 * 16384) (fun i => oddEdge (16384 * (123 + 32 * (idx / 32)) + i)) := fun i hi =>
    (oddEdge_lt_2p30 (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 30 ≤ 32))
  have hbd : 16384 * (idx % 32) + 16384 ≤ 32 * 16384 := by nlinarith
  have hs := packed_slice_range (w := 32) (N := 32 * 16384) (off := 16384 * (idx % 32)) (len := 16384)
    (by decide) hbd _ hfit
  rw [show 32 * (16384 * (idx % 32)) = 32 * 16384 * (idx % 32) by ring] at hs
  rw [hs]
  refine pack_congr 32 16384 fun i _ => ?_
  congr 1
  have hdm := Nat.div_add_mod idx 32
  omega
def sbMaxGapTail_0 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 24, 25, 25, 26, 27, 28, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 52, 53, 55, 57, 59, 60, 62, 64, 66, 68, 70, 72, 75, 77, 79, 82, 84, 87, 90, 93, 96, 98, 102, 105, 108, 111, 115, 118, 122, 126, 130, 134, 138, 143, 147, 152, 156, 161, 166, 172, 177, 183, 188, 194, 201, 207, 213, 220, 227, 234, 242, 249, 257, 265, 274, 282, 291, 300, 310, 320, 330, 340, 351, 362, 373, 385, 397, 410, 423, 436, 450, 464, 479, 494, 510, 526, 542, 560, 577, 596, 614, 634, 654, 675, 696, 718, 741, 764, 789, 814, 839, 866, 893, 922, 951, 981]
def sbMaxGapTail_1 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16, 17, 17, 18, 18, 19, 20, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 27, 28, 29, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 48, 49, 51, 52, 54, 55, 57, 59, 61, 63, 64, 66, 69, 71, 73, 75, 77, 80, 82, 85, 88, 90, 93, 96, 99, 102, 105, 109, 112, 116, 119, 123, 127, 131, 135, 139, 143, 148, 153, 157, 162, 167, 173, 178, 184, 190, 195, 202, 208, 215, 221, 228, 235, 243, 251, 258, 267, 275, 284, 293, 302, 311, 321, 331, 342, 353, 364, 375, 387, 399, 412, 425, 439, 452, 467, 482, 497, 513, 529, 546, 563, 581, 599, 618, 638, 658, 679, 700, 722, 745, 769, 793, 818, 844, 871, 898, 927, 956, 987, 1018, 1050, 1083, 1118, 1153, 1190, 1227, 1266, 1306, 1348, 1391, 1435, 1480, 1527, 1576, 1626, 1677, 1730, 1785, 1842, 1900, 1961]
def sbMaxGapTail_2 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 23, 23, 24, 25, 26, 26, 27, 28, 29, 30, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 59, 61, 63, 65, 67, 69, 71, 73, 76, 78, 80, 83, 85, 88, 91, 94, 97, 100, 103, 106, 109, 113, 116, 120, 124, 127, 131, 136, 140, 144, 149, 153, 158, 163, 168, 174, 179, 185, 191, 197, 203, 209, 216, 223, 230, 237, 244, 252, 260, 268, 277, 285, 294, 304, 313, 323, 333, 344, 355, 366, 378, 389, 402, 414, 428, 441, 455, 469, 484, 500, 515, 532, 549, 566, 584, 602, 621, 641, 661, 682, 704, 726, 749, 773, 797, 823, 849, 876, 903, 932, 962, 992, 1024, 1056, 1090, 1124, 1160, 1196, 1234, 1274, 1314, 1356, 1399, 1443, 1489, 1536, 1585, 1635, 1687, 1740, 1795, 1852, 1911, 1972, 2034, 2099, 2165, 2234, 2305, 2378, 2453, 2531, 2611, 2694, 2780, 2868, 2959, 3053, 3150, 3250, 3353, 3459, 3569, 3682, 3799, 3920]
def sbMaxGapTail_3 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 48, 50, 51, 53, 54, 56, 58, 59, 61, 63, 65, 67, 69, 71, 74, 76, 78, 81, 83, 86, 89, 91, 94, 97, 100, 103, 107, 110, 113, 117, 120, 124, 128, 132, 136, 141, 145, 150, 154, 159, 164, 169, 175, 180, 186, 192, 198, 204, 210, 217, 224, 231, 238, 246, 253, 261, 270, 278, 287, 296, 305, 315, 325, 335, 346, 357, 368, 380, 392, 404, 417, 430, 444, 458, 472, 487, 502, 518, 535, 552, 569, 587, 606, 625, 645, 665, 686, 708, 730, 754, 777, 802, 827, 854, 881, 909, 937, 967, 998, 1029, 1062, 1096, 1130, 1166, 1203, 1241, 1281, 1321, 1363, 1406, 1451, 1497, 1545, 1593, 1644, 1696, 1750, 1805, 1863, 1922, 1983, 2046, 2111, 2177, 2247, 2318, 2391, 2467, 2545, 2626, 2710, 2796, 2884, 2976, 3070, 3168, 3268, 3372, 3479, 3589, 3703, 3820, 3942, 4067, 4196, 4329, 4466, 4608, 4754, 4905, 5061, 5221, 5387, 5558, 5734, 5916, 6104, 6298, 6498, 6704, 6917, 7136, 7363, 7596, 7838]
def sbMaxGap (tk idx : ℕ) : ℕ :=
  let r1 := tierR1Count tk
  if idx < r1 then 1 else
  match tk with
  | 0 => sbMaxGapTail_0.getD (idx - r1) 1
  | 1 => sbMaxGapTail_1.getD (idx - r1) 1
  | 2 => sbMaxGapTail_2.getD (idx - r1) 1
  | _ => sbMaxGapTail_3.getD (idx - r1) 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cMaskSB : Cache ((1 <<< (32 * 16384)) - 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cOnes32_14 : Cache (pat1 32 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cHi32_14 : Cache (cOnes32_14.val <<< 31) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def checkChunkGapsGo (tk m onesM cid offLeft mSB o hi : ℕ) (cur : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let off := offLeft
    let idx := 32 * cid + off
    let cap := sbMaxGap tk idx
    force (cur &&& mSB) fun eSB =>
    force (cur >>> (32 * 16384)) fun curNext =>
    let eEnd := if off + 1 < 32 then curNext &&& ((1 <<< 32) - 1)
                else fastFirstOddEdge (32 * (123 + 32 * cid + 32))
    let nextE := (eSB >>> (32 * m)) + ((onesM * eEnd) <<< (32 * (16384 - m)))
    let ok := Nat.blt cap (1 <<< 31) && swarLe32Pre o hi cap (nextE - eSB)
    ok && checkChunkGapsGo tk m onesM cid (offLeft + 1) mSB o hi curNext rem
def checkAllGaps (tk mSB o hi : ℕ) (getChunk : ℕ → ℕ) : Bool :=
  let m := 1 <<< tk
  let onesM := pat1 32 tk
  (List.range 17).all fun cid =>
    let cnt := if cid < 16 then 32 else 29
    checkChunkGapsGo tk m onesM cid 0 mSB o hi (getChunk cid) cnt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gaps_ok_0 : checkAllGaps 0 cMaskSB.val cOnes32_14.val cHi32_14.val chunkEdges = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gaps_ok_1 : checkAllGaps 1 cMaskSB.val cOnes32_14.val cHi32_14.val chunkEdges = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gaps_ok_2 : checkAllGaps 2 cMaskSB.val cOnes32_14.val cHi32_14.val chunkEdges = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gaps_ok_3 : checkAllGaps 3 cMaskSB.val cOnes32_14.val cHi32_14.val chunkEdges = true := by decide +kernel
private theorem checkChunkGapsGo_sound (tk m onesM cid mSB o hi : ℕ) :
    ∀ rem offLeft cur k, k < rem →
      checkChunkGapsGo tk m onesM cid offLeft mSB o hi cur rem = true →
      let off := offLeft + k
      let idx := 32 * cid + off
      let cap := sbMaxGap tk idx
      let curK := cur >>> (32 * 16384 * k)
      let eSB := curK &&& mSB
      let eEnd := if off + 1 < 32 then (cur >>> (32 * 16384 * (k + 1))) &&& ((1 <<< 32) - 1)
                  else fastFirstOddEdge (32 * (123 + 32 * cid + 32))
      let nextE := (eSB >>> (32 * m)) + ((onesM * eEnd) <<< (32 * (16384 - m)))
      cap < 2 ^ 31 ∧ swarLe32Pre o hi cap (nextE - eSB) = true
  | 0, _, _, _, hk, _ => by omega
  | rem + 1, offLeft, cur, 0, _, hok => by
    unfold checkChunkGapsGo at hok
    rw [force_eq, force_eq] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.one_shiftLeft] at hok
    simpa [Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.shiftRight_zero] using hok.1
  | rem + 1, offLeft, cur, k + 1, hk, hok => by
    unfold checkChunkGapsGo at hok
    rw [force_eq, force_eq] at hok
    simp only [Bool.and_eq_true] at hok
    have ih := checkChunkGapsGo_sound tk m onesM cid mSB o hi
      rem (offLeft + 1) (cur >>> (32 * 16384)) k (by omega) hok.2
    have hshr1 : (cur >>> (32 * 16384)) >>> (32 * 16384 * k) = cur >>> (32 * 16384 * (k + 1)) := by
      rw [← Nat.shiftRight_add]; exact congrArg (cur >>> ·) (by ring)
    have hshr2 : (cur >>> (32 * 16384)) >>> (32 * 16384 * (k + 1)) = cur >>> (32 * 16384 * (k + 1 + 1)) := by
      rw [← Nat.shiftRight_add]; exact congrArg (cur >>> ·) (by ring)
    have hoff : offLeft + 1 + k = offLeft + (k + 1) := by omega
    simpa only [hoff, hshr1, hshr2] using ih
theorem baseGap_le {tk idx i : ℕ} (htk : tk < 4) (hidx : idx < 541) (hi : i < 2 ^ (14 - tk)) :
    oddEdge (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
      oddEdge (16384 * (123 + idx) + 2 ^ tk * i) ≤ sbMaxGap tk idx := by
  have hchk : checkAllGaps tk cMaskSB.val cOnes32_14.val cHi32_14.val chunkEdges = true := by
    interval_cases tk
    · exact gaps_ok_0
    · exact gaps_ok_1
    · exact gaps_ok_2
    · exact gaps_ok_3
  set cid := idx / 32
  set off := idx % 32
  set m := 2 ^ tk
  have hm_le : m ≤ 8 := by
    dsimp only [m]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tk ≤ 3)).trans (by decide)
  have hcid : cid < 17 := by omega
  have hoff_lt : off < if cid < 16 then 32 else 29 := by split_ifs with h <;> omega
  have hchk_c := List.all_eq_true.mp hchk cid (List.mem_range.mpr hcid)
  have hgo := checkChunkGapsGo_sound tk (1 <<< tk) (pat1 32 tk) cid cMaskSB.val cOnes32_14.val cHi32_14.val
    (if cid < 16 then 32 else 29) 0 (chunkEdges cid) off hoff_lt hchk_c
  simp only [Nat.zero_add, Nat.one_shiftLeft] at hgo
  have hidx_eq : 32 * cid + off = idx := Nat.div_add_mod idx 32
  rw [hidx_eq, cMaskSB.eq, cHi32_14.eq, cOnes32_14.eq, pat1_eq 32 14 (by decide)] at hgo
  let f : ℕ → ℕ := fun j => oddEdge (16384 * (123 + idx) + j)
  let g : ℕ → ℕ := fun j => if j + m < 16384 then f (j + m) else f 16384
  have hf_fit : Fits 32 16384 f := fun j hj =>
    (oddEdge_lt_2p30 (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 30 ≤ 32))
  have heSB : ((chunkEdges cid >>> (32 * 16384 * off)) &&& ((1 <<< (32 * 16384)) - 1)) =
      packed 32 16384 f := sbEdges32_spec hidx
  have heEnd : (if off + 1 < 32 then (chunkEdges cid >>> (32 * 16384 * (off + 1))) &&& (2 ^ 32 - 1)
      else fastFirstOddEdge (32 * (123 + 32 * cid + 32))) = f 16384 := by
    dsimp only [f]
    by_cases hlt : off + 1 < 32
    · rw [ite_eq_left hlt, chunkEdges_spec hcid, Nat.and_two_pow_sub_one_eq_mod]
      have hfitC : Fits 32 (32 * 16384) (fun j => oddEdge (16384 * (123 + 32 * cid) + j)) := fun j hj =>
        (oddEdge_lt_2p30 (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 30 ≤ 32))
      have hpos_idx : 16384 * (off + 1) < 32 * 16384 := by
        rw [Nat.mul_comm 32]; exact Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have hl := lane_word 32 (32 * 16384) (fun j => oddEdge (16384 * (123 + 32 * cid) + j)) hfitC hpos_idx
      rw [lane, show 32 * (16384 * (off + 1)) = 32 * 16384 * (off + 1) by ring] at hl
      rw [hl]
      apply congrArg oddEdge
      have hsub : 32 * cid + off = idx := hidx_eq
      linarith
    · rw [ite_eq_right hlt, fastFirstOddEdge_eq]
      apply congrArg oddEdge
      have hoff31 : off = 31 := by omega
      have hsub : 32 * cid + 31 = idx := hoff31 ▸ hidx_eq
      linarith
  have hnext : (packed 32 16384 f >>> (32 * m)) + ((pat1 32 tk * f 16384) <<< (32 * (16384 - m))) =
      packed 32 16384 g := by
    have hshr : packed 32 16384 f >>> (32 * m) = packed 32 (16384 - m) (fun j => f (m + j)) := by
      have hs := packed_slice_range (w := 32) (N := 16384) (off := m) (len := 16384 - m)
        (by decide) (by omega) f hf_fit
      have hlt : packed 32 16384 f >>> (32 * m) < 2 ^ (32 * (16384 - m)) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        rw [← pow_add, show 32 * (16384 - m) + 32 * m = 32 * 16384 by omega]
        exact packed_lt 32 16384 f hf_fit
      have hmask : (packed 32 16384 f >>> (32 * m)) &&& ((1 <<< (32 * (16384 - m))) - 1) =
          packed 32 16384 f >>> (32 * m) := by
        rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
      rw [← hmask, hs]
    rw [hshr, pat1_eq 32 tk (by decide), constant_eq 32 m (f 16384) (by decide),
      Nat.shiftLeft_eq, pow_mul]
    have hsplit : (16384 : ℕ) = (16384 - m) + m := by omega
    conv_rhs => rw [hsplit]
    unfold packed
    rw [Cyclo43.Words.split (2 ^ 32) (16384 - m) m g, Nat.mul_comm ((2 ^ 32) ^ (16384 - m))]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hjlt : j < 16384 - m := mem_range.mp hj
      dsimp only [g]; rw [ite_eq_left (by omega), show m + j = j + m by omega]
    · congr 1
      refine sum_congr rfl fun j hj => ?_
      dsimp only [g]; rw [ite_eq_right (by omega)]
  have hmono : ∀ j < 16384, f j ≤ g j := fun j hj => by
    dsimp only [g, f]
    split_ifs with hlt
    · exact oddEdge_mono (Nat.add_le_add_left (Nat.le_add_right j m) _) (by omega)
    · exact oddEdge_mono (Nat.add_le_add_left hj.le _) (by omega)
  have h14 : (16384 : ℕ) = 2 ^ 14 := by decide
  rw [heSB, heEnd, hnext, pack_sub 32 16384 g f hmono, h14] at hgo
  have hdiff_lt : ∀ j < 2 ^ 14, g j - f j < 2 ^ 31 := fun j hj => by
    have : g j < 2 ^ 30 := by
      dsimp only [g, f]; split_ifs <;> exact oddEdge_lt_2p30 (by omega)
    omega
  have hres := swarLe32Pre_sound hgo.1 (fun j => g j - f j) hdiff_lt hgo.2 (m * i) (by
    have hp : m * 2 ^ (14 - tk) = 2 ^ 14 := by
      dsimp only [m]; rw [← pow_add, show tk + (14 - tk) = 14 by omega]
    nlinarith)
  have hgi : g (m * i) = oddEdge (16384 * (123 + idx) + m * (i + 1)) := by
    dsimp only [g, f]
    have hp : m * 2 ^ (14 - tk) = 16384 := by
      dsimp only [m]; rw [← pow_add, show tk + (14 - tk) = 14 by omega]; decide
    have hmi : m * (i + 1) ≤ 16384 := by nlinarith
    have hm_eq : m * i + m = m * (i + 1) := by ring
    split_ifs with hlt
    · rw [hm_eq]
    · have : m * (i + 1) = 16384 := by omega
      rw [this]
  rw [hgi] at hres
  exact hres
theorem baseGap_r1_le_one {tk idx i : ℕ} (htk : tk < 4) (hidx : idx < tierR1Count tk)
    (hi : i < 2 ^ (14 - tk)) :
    oddEdge (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
      oddEdge (16384 * (123 + idx) + 2 ^ tk * i) ≤ 1 := by
  have h541 : idx < 541 := by interval_cases tk <;> simp only [tierR1Count] at hidx <;> omega
  have hle : sbMaxGap tk idx = 1 := by unfold sbMaxGap; simp [hidx]
  have h := baseGap_le htk h541 hi
  rw [hle] at h
  exact h
def swaps_4_14 : List (ℕ × ℕ) := [(17, 3), (18, 4), (19, 5), (20, 6), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10), (15, 11), (16, 12), (15, 13), (16, 14)]
def swaps_5_13 : List (ℕ × ℕ) := [(16, 3), (17, 4), (18, 5), (19, 6), (20, 7), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (15, 10), (13, 11), (14, 12), (15, 13), (15, 14)]
def swaps_6_13 : List (ℕ × ℕ) := [(16, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9), (15, 10), (15, 11), (15, 12), (15, 13), (15, 14)]
def swaps_7_13 : List (ℕ × ℕ) := [(16, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (22, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14)]
def swaps_6_12 : List (ℕ × ℕ) := [(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8)]
def swaps_7_12 : List (ℕ × ℕ) := [(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (21, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12), (14, 13)]
def swaps_7_11 : List (ℕ × ℕ) := [(14, 3), (15, 4), (16, 5), (17, 6), (18, 7), (19, 8), (20, 9), (10, 3), (11, 4), (12, 5), (13, 6), (10, 7), (11, 8), (12, 9), (13, 10), (13, 11), (13, 12)]
end Task4791Tiers
