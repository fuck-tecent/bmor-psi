import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x31
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x32
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K09
section
noncomputable section
namespace CutSound.PWordKind
open CutSound.Word CutSound.PWordSeg
theorem nS {α : Type} (x : ℕ) (f : ℕ → α) : Pilot.natStrict x f = f x := by
  unfold Pilot.natStrict
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]
def fl (w hs fs : ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (l : ℕ) : ℕ := packed w hs (fun b => packed fs 3 (fun r => φ r l b))
def fw (w hs fs S : ℕ) (φ : ℕ → ℕ → ℕ → ℕ) : ℕ := packed (2 * hs * w) S (fl w hs fs φ) * 2 ^ (hs * w)
def dw (w hs S : ℕ) (Y : ℕ → ℕ → ℕ) : ℕ := packed (2 * hs * w) S (fun l => packed w hs (Y l)) * 2 ^ (hs * w)
def pW (D : ℕ → ℕ → ℕ) (lo hi a0 r l b : ℕ) : ℕ := winD D lo hi (3 * a0 + (3 * l + r)) b
theorem fw_win (D : ℕ → ℕ → ℕ) (lo hi a0 w hs fs S : ℕ) :
    packed (2 * hs * w) S (winLane D lo hi a0 w hs fs) * 2 ^ (hs * w) = fw w hs fs S (pW D lo hi a0) := rfl
def pZ (D : ℕ → ℕ → ℕ) (lo hi a0 r l b : ℕ) : ℤ := (pW D lo hi a0 r l b : ℤ)
def slotF (hs : ℕ) (Y : ℕ → ℕ → ℕ) (σ : ℕ) : ℕ :=
  if hs ≤ Nat.mod σ (2 * hs) then Y (σ / (2 * hs)) (Nat.mod σ (2 * hs) - hs) else 0
theorem dw_slots (w hs S : ℕ) (hhs : 0 < hs) (Y : ℕ → ℕ → ℕ) :
    packed (2 * hs * w) S (fun l => packed w hs (Y l)) * 2 ^ (hs * w) = packed w (S * (2 * hs)) (slotF hs Y) := by
  have e1 : ∀ l, packed w hs (Y l) * 2 ^ (hs * w) =
      packed w (2 * hs) (fun c => if hs ≤ c then Y l (c - hs) else 0) := by
    intro l
    rw [Nat.mul_comm hs w, packed_shift, two_mul]
  rw [pack_scale, pack_congr _ S (fun l _ => e1 l), show 2 * hs * w = w * (2 * hs) by ring]
  exact SwarWord.packed_blocks w (2 * hs) (by omega) (fun l c => if hs ≤ c then Y l (c - hs) else 0) S
theorem mask_slots (w hs fs S : ℕ) (hhs : 0 < hs) (hw : 0 < w) :
    Pilot.ones (2 * hs * w) S * Pilot.WordsP.dmask hs w fs =
      packed w (S * (2 * hs)) (slotF hs (fun _ _ => 2 ^ fs - 1)) := by
  have hL : 0 < 2 * hs * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hhs) hw
  have e0 : Pilot.WordsP.dmask hs w fs = packed w hs (fun _ => 2 ^ fs - 1) * 2 ^ (hs * w) := by
    unfold Pilot.WordsP.dmask
    rw [Nat.shiftLeft_eq, show Pilot.ones w hs = ones w hs from rfl, show Pilot.lowMask fs = lowMask fs from rfl,
      constant_eq w hs _ hw, lowMask_eq]
  rw [e0, show Pilot.ones (2 * hs * w) S = ones (2 * hs * w) S from rfl, constant_eq _ S _ hL]
  exact (pack_scale (2 * hs * w) S (fun _ => packed w hs (fun _ => 2 ^ fs - 1)) (2 ^ (hs * w))).symm.trans
    (dw_slots w hs S hhs (fun _ _ => 2 ^ fs - 1))
theorem shr_and (X M k : ℕ) : (X >>> k) &&& M = (X &&& (M <<< k)) >>> k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have e : k + i - k = i := by omega
  have hk : k + i ≥ k := Nat.le_add_right k i
  simp [e, hk]
theorem field_and {fs r : ℕ} (G : ℕ → ℕ) (hr : r < 3) (hG : ∀ r' < 3, G r' < 2 ^ fs) :
    packed fs 3 G &&& ((2 ^ fs - 1) * 2 ^ (fs * r)) = G r * 2 ^ (fs * r) := by
  have e1 : (2 ^ fs - 1) * 2 ^ (fs * r) = lowMask fs <<< (fs * r) := by
    rw [lowMask_eq, Nat.shiftLeft_eq]
  rw [e1, SegPSem.and_field, and_lowMask, Nat.shiftLeft_eq]
  congr 1
  exact lane_word fs 3 G hG hr
theorem mslot_lt {w fs r : ℕ} (hr : r < 3) (hw3 : 3 * fs ≤ w) : (2 ^ fs - 1) * 2 ^ (fs * r) < 2 ^ w := by
  have h1 : 2 ^ fs - 1 < 2 ^ fs := Nat.sub_lt (Nat.two_pow_pos fs) Nat.one_pos
  have h2 : (2 ^ fs - 1) * 2 ^ (fs * r) < 2 ^ fs * 2 ^ (fs * r) :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
  have h4 : fs + fs * r ≤ w := by
    interval_cases r <;> omega
  have h3 : 2 ^ fs * 2 ^ (fs * r) ≤ 2 ^ w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) h4
  exact lt_of_lt_of_le h2 h3
theorem phase_eq {w hs fs S r : ℕ} (g : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hr : r < 3) (hg : ∀ r' l b, g r' l b < 2 ^ fs) :
    Pilot.WordsP.phaseP (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs r (fw w hs fs S g) = dw w hs S (g r) := by
  have hw : 0 < w := by omega
  have e1 : fw w hs fs S g = packed w (S * (2 * hs)) (slotF hs (fun l b => packed fs 3 (fun r' => g r' l b))) :=
    dw_slots w hs S hhs (fun l b => packed fs 3 (fun r' => g r' l b))
  have e2 : dw w hs S (g r) = packed w (S * (2 * hs)) (slotF hs (g r)) := dw_slots w hs S hhs (g r)
  have hYf : ∀ σ < S * (2 * hs), slotF hs (fun l b => packed fs 3 (fun r' => g r' l b)) σ < 2 ^ w := by
    intro σ _
    unfold slotF
    split_ifs
    · exact SegPSem.fit3 hw3 _ (fun r' _ => hg _ _ _)
    · exact Nat.two_pow_pos w
  have hM : ∀ σ < S * (2 * hs), slotF hs (fun _ _ => 2 ^ fs - 1) σ * 2 ^ (fs * r) < 2 ^ w := by
    intro σ _
    unfold slotF
    split_ifs
    · exact mslot_lt hr hw3
    · rw [Nat.zero_mul]
      exact Nat.two_pow_pos w
  have hpt : ∀ σ, slotF hs (fun l b => packed fs 3 (fun r' => g r' l b)) σ &&&
      (slotF hs (fun _ _ => 2 ^ fs - 1) σ * 2 ^ (fs * r)) = slotF hs (g r) σ * 2 ^ (fs * r) := by
    intro σ
    unfold slotF
    split_ifs
    · exact field_and _ hr (fun r' _ => hg _ _ _)
    · simp
  have hand : packed w (S * (2 * hs)) (slotF hs (fun l b => packed fs 3 (fun r' => g r' l b))) &&&
      packed w (S * (2 * hs)) (fun i => slotF hs (fun _ _ => 2 ^ fs - 1) i * 2 ^ (fs * r)) =
      packed w (S * (2 * hs)) (fun i => slotF hs (g r) i * 2 ^ (fs * r)) :=
    (word_and hw _ _ hYf hM).trans (pack_congr w _ (fun σ _ => hpt σ))
  unfold Pilot.WordsP.phaseP
  rw [e1, e2, mask_slots w hs fs S hhs hw, shr_and, Nat.shiftLeft_eq,
    pack_scale w (S * (2 * hs)) (slotF hs (fun _ _ => 2 ^ fs - 1)) (2 ^ (fs * r)), hand,
    ← pack_scale w (S * (2 * hs)) (slotF hs (g r)) (2 ^ (fs * r)), Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
theorem dw_enc (w hs S : ℕ) (Y : ℕ → ℕ → ℕ) : dw w hs S Y = Layout.enc (2 ^ w) hs S Y := by
  unfold dw Layout.enc
  have hQ : ((2:ℕ) ^ w) ^ (2 * hs) = 2 ^ (2 * hs * w) := by rw [← pow_mul, Nat.mul_comm w (2 * hs)]
  have hP : ((2:ℕ) ^ w) ^ hs = 2 ^ (hs * w) := by rw [← pow_mul, Nat.mul_comm w hs]
  rw [hQ, hP, ← Layout.gword_smul (2 ^ (2 * hs * w)) (2 ^ (hs * w)) S (fun l => Signed.gword (2 ^ w) hs (Y l))]
  exact Nat.mul_comm _ _
theorem dw_cast (w hs S : ℕ) (Y : ℕ → ℕ → ℕ) :
    ((dw w hs S Y : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) hs S (fun l b => (Y l b : ℤ)) := by
  rw [dw_enc]
  simp [Layout.enc, Signed.gword]
theorem eQz (w hs : ℕ) : (2:ℤ) ^ (2 * hs * w) = ((2:ℤ) ^ w) ^ (2 * hs) := by
  rw [← pow_mul, Nat.mul_comm w (2 * hs)]
theorem enc_widen (B : ℤ) (h : ℕ) {m n : ℕ} (hmn : m ≤ n) (a : ℕ → ℕ → ℤ) :
    Layout.enc B h m a = Layout.enc B h n (fun l s => if l < m then a l s else 0) := by
  have e1 : Layout.enc B h n (fun l s => if l < m then a l s else 0) =
      Layout.enc B h (m + (n - m)) (fun l s => if l < m then a l s else 0) := by
    rw [show m + (n - m) = n by omega]
  rw [e1]
  unfold Layout.enc
  rw [Layout.gword_extend]
  · apply Layout.gword_congr
    intro l hl
    show B ^ h * Signed.gword B h (a l) = B ^ h * Signed.gword B h (fun s => if l < m then a l s else 0)
    congr 1
    apply Layout.gword_congr
    intro s _
    rw [if_pos hl]
  · intro l hl _
    show B ^ h * Signed.gword B h (fun s => if l < m then a l s else 0) = 0
    have hn : ¬ l < m := by omega
    simp only [if_neg hn]
    rw [Layout.gword_zero, mul_zero]
theorem kS0 (L S msk fs lm F : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 0 [F] = Pilot.WordsP.phaseP L S msk fs 0 F := rfl
theorem kS1 (L S msk fs lm F : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 1 [F] = Pilot.WordsP.kindOf L lm 1 (Pilot.WordsP.phaseP L S msk fs 0 F)
      (Pilot.WordsP.phaseP L S msk fs 1 F) (Pilot.WordsP.phaseP L S msk fs 2 F) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F) fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F) fun p2 => Pilot.WordsP.kindOf L lm 1 p0 p1 p2) = _
  rw [nS, nS, nS]
theorem kS2 (L S msk fs lm F : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 2 [F] =
      Pilot.WordsP.phaseP L S msk fs 1 F + Pilot.WordsP.phaseP L S msk fs 2 F := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F) (fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F) fun p2 => p1 + p2) = _
  rw [nS, nS]
theorem kS3 (L S msk fs lm F : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 3 [F] = Pilot.WordsP.kindOf L lm 3 (Pilot.WordsP.phaseP L S msk fs 0 F)
      (Pilot.WordsP.phaseP L S msk fs 1 F) (Pilot.WordsP.phaseP L S msk fs 2 F) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F) fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F) fun p2 => Pilot.WordsP.kindOf L lm 3 p0 p1 p2) = _
  rw [nS, nS, nS]
theorem kS4 (L S msk fs lm F : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 4 [F] = Pilot.WordsP.kindOf L lm 4 (Pilot.WordsP.phaseP L S msk fs 0 F)
      (Pilot.WordsP.phaseP L S msk fs 1 F) (Pilot.WordsP.phaseP L S msk fs 2 F) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F) fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F) fun p2 => Pilot.WordsP.kindOf L lm 4 p0 p1 p2) = _
  rw [nS, nS, nS]
theorem kO1 (L lm p0 p1 p2 : ℕ) : Pilot.WordsP.kindOf L lm 1 p0 p1 p2 = p0 + 2 * p1 + 2 * (p2 <<< L) := rfl
theorem kO3 (L lm p0 p1 p2 : ℕ) : Pilot.WordsP.kindOf L lm 3 p0 p1 p2 = p0 + p1 + p2 := rfl
theorem kO4 (L lm p0 p1 p2 : ℕ) : Pilot.WordsP.kindOf L lm 4 p0 p1 p2 =
    p0 + p1 + (p2 &&& Pilot.lowMask (L * lm)) + ((p2 - (p2 &&& Pilot.lowMask (L * lm))) <<< L) := rfl
def kA0 (Φ : ℕ → ℕ → ℕ → ℤ) (l b : ℕ) : ℤ := Φ 0 l b
def kA1 (Φ : ℕ → ℕ → ℕ → ℤ) (l b : ℕ) : ℤ :=
  Φ 0 l b + 2 * Φ 1 l b + 2 * (if 1 ≤ l then Φ 2 (l - 1) b else 0)
def kA2 (Φ : ℕ → ℕ → ℕ → ℤ) (l b : ℕ) : ℤ := Φ 1 l b + Φ 2 l b
def kA3 (Φ : ℕ → ℕ → ℕ → ℤ) (l b : ℕ) : ℤ := Φ 0 l b + Φ 1 l b + Φ 2 l b
def kA4 (lm : ℕ) (Φ : ℕ → ℕ → ℕ → ℤ) (l b : ℕ) : ℤ :=
  Φ 0 l b + Φ 1 l b + (if l < lm then Φ 2 l b else 0) + (if lm + 1 ≤ l then Φ 2 (l - 1) b else 0)
theorem kind0_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 0 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA0 (fun r l b => (φ r l b : ℤ))) := by
  rw [kS0, phase_eq φ hhs hw3 hfs (show 0 < 3 by norm_num) hφ, dw_cast]
  try rfl
theorem kind2_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 2 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA2 (fun r l b => (φ r l b : ℤ))) := by
  rw [kS2, phase_eq φ hhs hw3 hfs (show 1 < 3 by norm_num) hφ, phase_eq φ hhs hw3 hfs (show 2 < 3 by norm_num) hφ,
    Nat.cast_add, dw_cast, dw_cast, ChainC.enc_add]
  try rfl
theorem kind3_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 3 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA3 (fun r l b => (φ r l b : ℤ))) := by
  rw [kS3, kO3, phase_eq φ hhs hw3 hfs (show 0 < 3 by norm_num) hφ,
    phase_eq φ hhs hw3 hfs (show 1 < 3 by norm_num) hφ, phase_eq φ hhs hw3 hfs (show 2 < 3 by norm_num) hφ,
    Nat.cast_add, Nat.cast_add, dw_cast, dw_cast, dw_cast, ChainC.enc_add, ChainC.enc_add]
  try rfl
theorem kind1_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) (hz : ∀ r l b, S ≤ l → φ r l b = 0) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 1 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs (S + 1) (kA1 (fun r l b => (φ r l b : ℤ))) := by
  rw [kS1, kO1, phase_eq φ hhs hw3 hfs (show 0 < 3 by norm_num) hφ,
    phase_eq φ hhs hw3 hfs (show 1 < 3 by norm_num) hφ, phase_eq φ hhs hw3 hfs (show 2 < 3 by norm_num) hφ,
    Nat.shiftLeft_eq]
  push_cast
  rw [dw_cast, dw_cast, dw_cast, eQz, Layout.enc_shift, enc_widen _ hs (show S ≤ 1 + S by omega),
    enc_widen _ hs (show S ≤ 1 + S by omega), ChainC.enc_smul, ChainC.enc_smul, ChainC.enc_add, ChainC.enc_add,
    Nat.add_comm 1 S]
  apply ChainC.enc_ext
  intro l b
  have hΦ : ∀ r, S ≤ l → ((φ r l b : ℕ) : ℤ) = 0 := fun r h => by rw [hz r l b h, Nat.cast_zero]
  simp only [kA1, Layout.lsh]
  by_cases hl : l < S
  · simp only [if_pos hl]
  · simp only [if_neg hl, hΦ 0 (by omega), hΦ 1 (by omega)]
theorem cut_lo {w hs S lm : ℕ} (Y : ℕ → ℕ → ℕ) (hY : ∀ l b, Y l b < 2 ^ w) (hlm : lm ≤ S) :
    dw w hs S Y &&& Pilot.lowMask (2 * hs * w * lm) = dw w hs lm Y := by
  have hfit : ∀ l, packed w hs (Y l) * 2 ^ (hs * w) < 2 ^ (2 * hs * w) := fun l => by
    have h1 := packed_lt w hs (Y l) (fun b _ => hY l b)
    rw [Nat.mul_comm w hs] at h1
    have e2 : (2:ℕ) ^ (2 * hs * w) = 2 ^ (hs * w) * 2 ^ (hs * w) := by ring
    rw [e2]
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
  unfold dw
  rw [pack_scale, pack_scale, show Pilot.lowMask (2 * hs * w * lm) = lowMask (2 * hs * w * lm) from rfl,
    and_lowMask]
  have e : S = lm + (S - lm) := by omega
  rw [e]
  exact (split_word (2 * hs * w) lm (S - lm) _ (fun l _ => hfit l)).1
theorem kind4_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) (hz : ∀ r l b, S ≤ l → φ r l b = 0) (hlm : lm ≤ S) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 4 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs (S + 1) (kA4 lm (fun r l b => (φ r l b : ℤ))) := by
  have hY : ∀ l b, φ 2 l b < 2 ^ w := fun l b =>
    lt_of_lt_of_le (hφ 2 l b) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [kS4, kO4, phase_eq φ hhs hw3 hfs (show 0 < 3 by norm_num) hφ,
    phase_eq φ hhs hw3 hfs (show 1 < 3 by norm_num) hφ, phase_eq φ hhs hw3 hfs (show 2 < 3 by norm_num) hφ,
    cut_lo (φ 2) hY hlm]
  have hle : dw w hs lm (φ 2) ≤ dw w hs S (φ 2) := by
    rw [← cut_lo (φ 2) hY hlm]
    exact Nat.and_le_left
  rw [Nat.shiftLeft_eq]
  push_cast [Nat.cast_sub hle]
  rw [dw_cast, dw_cast, dw_cast, dw_cast, sub_mul, eQz, Layout.enc_shift, Layout.enc_shift,
    enc_widen _ hs (show S ≤ 1 + S by omega), enc_widen _ hs (show S ≤ 1 + S by omega),
    enc_widen _ hs (show lm ≤ 1 + S by omega), enc_widen _ hs (show 1 + lm ≤ 1 + S by omega),
    ChainC.enc_add, ChainC.enc_add, ChainC.enc_sub, ChainC.enc_add, Nat.add_comm 1 S]
  apply ChainC.enc_ext
  intro l b
  have hΦ : ∀ r, S ≤ l → ((φ r l b : ℕ) : ℤ) = 0 := fun r h => by rw [hz r l b h, Nat.cast_zero]
  simp only [kA4, Layout.lsh]
  by_cases hl : l < S
  · rw [if_pos hl, if_pos hl]
    split_ifs <;> first | ring1 | omega
  · rw [if_neg hl, if_neg hl, hΦ 0 (by omega), hΦ 1 (by omega)]
    split_ifs <;> first | ring1 | omega
theorem cones (fs k c : ℕ) (hfs : 0 < fs) : c * Pilot.ones fs k = packed fs k (fun _ => c) := by
  rw [Nat.mul_comm, show Pilot.ones fs k = ones fs k from rfl, constant_eq fs k c hfs]
theorem ep0 (fs c p0 : ℕ) (hfs : 0 < fs) (hp : p0 ≤ 3) :
    c * Pilot.ones fs p0 = packed fs 3 (fun r => if r < p0 then c else 0) := by
  rw [cones fs p0 c hfs, packed_extend fs p0 (3 - p0), show p0 + (3 - p0) = 3 by omega]
theorem ert (fs c rt : ℕ) (hfs : 0 < fs) (hrt : rt ≤ 2) :
    (c * Pilot.ones fs (2 - rt)) <<< (fs * (rt + 1)) = packed fs 3 (fun r => if rt < r then c else 0) := by
  rw [cones fs (2 - rt) c hfs, Nat.shiftLeft_eq, packed_shift fs (2 - rt) (rt + 1),
    show rt + 1 + (2 - rt) = 3 by omega]
  apply pack_congr
  intro r _
  by_cases h : rt < r
  · rw [if_pos (show rt + 1 ≤ r by omega), if_pos h]
  · rw [if_neg (show ¬ (rt + 1 ≤ r) by omega), if_neg h]
theorem slw {w : ℕ} (hw : 0 < w) (hs x : ℕ) :
    (Pilot.ones w hs * x) <<< (hs * w) = packed w hs (fun _ => x) * 2 ^ (hs * w) := by
  rw [Nat.shiftLeft_eq, show Pilot.ones w hs = ones w hs from rfl, constant_eq w hs x hw]
theorem lane_single (W n c V : ℕ) (hc : c < n) :
    packed W n (fun l => if l = c then V else 0) = V * 2 ^ (W * c) := by
  simp only [packed, word]
  rw [Finset.sum_eq_single c]
  · rw [if_pos rfl, ← pow_mul]
  · intro b _ hb
    rw [if_neg hb, Nat.zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr hc) h
theorem ite_pk (P : Prop) [Decidable P] (w hs fs K : ℕ) (F : ℕ → ℕ) :
    (if P then packed w hs (fun _ => packed fs 3 F) * K else 0) =
      packed w hs (fun _ => packed fs 3 (fun r => if P then F r else 0)) * K := by
  by_cases h : P
  · simp [h]
  · simp [h, packed, word]
theorem bias_fw {hs w fs S p0 rt c : ℕ} (a0 : ℕ) (hhs : 0 < hs) (hw : 0 < w) (hfs : 0 < fs) (hS : 2 ≤ S)
    (hp0 : p0 ≤ 2) (hrt : rt ≤ 2) :
    Pilot.WordsP.biasF hs w fs S p0 rt c =
      fw w hs fs S (pW (fun _ _ => c) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0) := by
  have hL : 0 < 2 * hs * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hhs) hw
  show Pilot.ones (2 * hs * w) S * ((Pilot.ones w hs * (c * Pilot.ones fs 3)) <<< (hs * w)) -
      (Pilot.ones w hs * (c * Pilot.ones fs p0)) <<< (hs * w) -
      ((Pilot.ones w hs * ((c * Pilot.ones fs (2 - rt)) <<< (fs * (rt + 1)))) <<< (hs * w)) <<<
        (2 * hs * w * (S - 1)) = _
  rw [cones fs 3 c hfs, ep0 fs c p0 hfs (by omega), ert fs c rt hfs hrt, slw hw, slw hw, slw hw,
    show Pilot.ones (2 * hs * w) S = ones (2 * hs * w) S from rfl, constant_eq _ S _ hL, Nat.shiftLeft_eq]
  have h0 : packed (2 * hs * w) S (fun l => if l = 0 then
      packed w hs (fun _ => packed fs 3 (fun r => if r < p0 then c else 0)) * 2 ^ (hs * w) else 0) =
      packed w hs (fun _ => packed fs 3 (fun r => if r < p0 then c else 0)) * 2 ^ (hs * w) := by
    rw [lane_single _ S 0 _ (by omega), Nat.mul_zero, pow_zero, Nat.mul_one]
  have h1 : packed (2 * hs * w) S (fun l => if l = S - 1 then
      packed w hs (fun _ => packed fs 3 (fun r => if rt < r then c else 0)) * 2 ^ (hs * w) else 0) =
      packed w hs (fun _ => packed fs 3 (fun r => if rt < r then c else 0)) * 2 ^ (hs * w) *
        2 ^ (2 * hs * w * (S - 1)) :=
    lane_single _ S (S - 1) _ (by omega)
  have hsum : fw w hs fs S (pW (fun _ _ => c) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0) +
      packed (2 * hs * w) S (fun l => if l = 0 then
        packed w hs (fun _ => packed fs 3 (fun r => if r < p0 then c else 0)) * 2 ^ (hs * w) else 0) +
      packed (2 * hs * w) S (fun l => if l = S - 1 then
        packed w hs (fun _ => packed fs 3 (fun r => if rt < r then c else 0)) * 2 ^ (hs * w) else 0) =
      packed (2 * hs * w) S (fun _ => packed w hs (fun _ => packed fs 3 (fun _ => c)) * 2 ^ (hs * w)) := by
    unfold fw
    rw [pack_scale (2 * hs * w) S
      (fl w hs fs (pW (fun _ _ => c) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0)) (2 ^ (hs * w)),
      pack_add, pack_add]
    apply pack_congr
    intro l hl
    simp only [fl]
    rw [ite_pk, ite_pk, ← Nat.add_mul, ← Nat.add_mul, pack_add, pack_add]
    congr 1
    apply pack_congr
    intro b _
    rw [pack_add, pack_add]
    apply pack_congr
    intro r hr
    simp only [pW, winD]
    split_ifs <;> omega
  rw [h0, h1] at hsum
  omega
theorem wordB_m0 (hs w fs S lm p0 rt k : ℕ) (s : Bool) (F : ℕ) :
    Pilot.WordsP.wordB hs w fs S lm p0 rt k 0 s [F] =
      Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [F] := by
  unfold Pilot.WordsP.wordB
  rw [nS]
  try rfl
theorem sabs_rep {s : Bool} {P N : ℕ} {XP XN : ℤ} (hP : (P : ℤ) = XP) (hN : (N : ℤ) = XN)
    (hV : 1 ≤ Pilot.WordsP.sabs s P N) : ((Pilot.WordsP.sabs s P N : ℕ) : ℤ) = ChainC.sgv s (XP - XN) := by
  unfold Pilot.WordsP.sabs at hV ⊢
  cases s
  · simp only [cond_false] at hV ⊢
    have hle : P ≤ N := by omega
    rw [Nat.cast_sub hle, hP, hN, ChainC.sgv_false]
    ring
  · simp only [cond_true] at hV ⊢
    have hle : N ≤ P := by omega
    rw [Nat.cast_sub hle, hP, hN, ChainC.sgv_true]
theorem wrep_of {hs w fs S lm p0 rt k n : ℕ} {s : Bool} {F : ℕ} {XF XB : ℕ → ℕ → ℤ}
    (hF : ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [F] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs n XF)
    (hB : ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k
        [Pilot.WordsP.biasF hs w fs S p0 rt (1 <<< (fs - 1))] : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) hs n XB) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [F] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [F] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs n (fun l b => XF l b - XB l b)) := by
  have e : Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [F] = Pilot.WordsP.sabs s
      (Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [F])
      (Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k
        [Pilot.WordsP.biasF hs w fs S p0 rt (1 <<< (fs - 1))]) := by
    unfold Pilot.WordsP.wordB
    rw [nS, nS]
    try rfl
  intro hV
  rw [e] at hV ⊢
  rw [sabs_rep hF hB hV, ChainC.enc_sub]
theorem winD_lt {D : ℕ → ℕ → ℕ} {fs : ℕ} (hD : ∀ b j, D b j < 2 ^ fs) (lo hi j b : ℕ) :
    winD D lo hi j b < 2 ^ fs := by
  unfold winD
  split_ifs
  · exact hD b j
  · exact Nat.two_pow_pos fs
theorem winD_hi {D : ℕ → ℕ → ℕ} {lo hi j b : ℕ} (h : hi ≤ j) : winD D lo hi j b = 0 := by
  unfold winD
  rw [if_neg (by omega)]
theorem c_lt {fs : ℕ} (hfs : 0 < fs) : 1 <<< (fs - 1) < 2 ^ fs := by
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem wrepW {hs w fs S lm p0 rt k n a0 lo hi : ℕ} {s : Bool} {D : ℕ → ℕ → ℕ}
    (X : (ℕ → ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ) (hhs : 0 < hs) (hw : 0 < w) (hfs : 0 < fs) (hS : 2 ≤ S)
    (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hK : ∀ φ : ℕ → ℕ → ℕ → ℕ, (∀ r l b, φ r l b < 2 ^ fs) → (∀ r l b, S ≤ l → φ r l b = 0) →
      ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [fw w hs fs S φ] : ℕ) : ℤ) =
        Layout.enc ((2:ℤ) ^ w) hs n (X (fun r l b => (φ r l b : ℤ))))
    (hD : ∀ b j, D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs n (fun l b => X (pZ D lo hi a0) l b -
          X (pZ (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0) l b)) := by
  have hB := bias_fw (c := 1 <<< (fs - 1)) a0 hhs hw hfs hS hp0 hrt
  have hF := hK (pW D lo hi a0) (fun r l b => winD_lt hD _ _ _ _)
    (fun r l b hl => winD_hi (by omega))
  have hBk := hK (pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0)
    (fun r l b => winD_lt (fun _ _ => c_lt hfs) _ _ _ _) (fun r l b hl => winD_hi (by omega))
  exact wrep_of hF (by rw [hB]; exact hBk)
end CutSound.PWordKind
end
end
section
noncomputable section
namespace CutSound.PWordW5
open Finset CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PArr CutSound.PWordKind
theorem sumF_sumB (F : ℕ → ℕ → ℕ) (b J : ℕ) (ng : Bool) : ∀ es : List (ℕ × ℕ × Bool),
    sumF F b J ng es = sumB 1 (fun a _ => F a J) 0 b 0 ng es
  | [] => rfl
  | (a, c, g) :: r => by
    have e : gB 1 (fun a _ => F a J) 0 a 0 = F a J := by
      unfold gB
      rw [if_pos (show (0:ℕ) ≤ 0 ∧ 0 - 0 < 2 ^ 1 by norm_num)]
    simp only [sumF, sumB]
    rw [e, sumF_sumB F b J ng r]
theorem sgn_glob {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))}
    {cfg : S1DigQ.CfgT} {h : ℕ} (S : LinkG.Slot (ZMod q)ˣ h) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    (hR : ClassQ.resB t q = true) (hT : S1DigQ.tabB t q ck = true) (hC : S1DigQ.cfgB t pm ck cfg = true)
    {j i : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i]) (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1)
    {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {r L : ℕ} (hr : r < 3) (hJ : 1 ≤ 3 * L + r) (b : ℕ) :
    ((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) false (S1DigQ.ent cfg i) : ℕ) : ℤ) -
      ((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) true (S1DigQ.ent cfg i) : ℕ) : ℤ) =
      LinkG.prjc S (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B r) L b := by
  have h1 := S1DigQ.sgn_units hR hT hC hj 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0
  rw [hpm] at h1
  have e0 : S1DigQ.sgnP cfg 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 [i] =
      ((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 false (S1DigQ.ent cfg i) : ℕ) : ℤ) -
        ((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 true (S1DigQ.ent cfg i) : ℕ) : ℤ) := by
    simp only [S1DigQ.sgnP, add_zero]
  rw [sumF_sumB, sumF_sumB, ← e0, h1]
  unfold LinkG.prjc LaneG.prj
  have hf : univ.filter (fun u : (ZMod q)ˣ => S.sl u = b) = univ.filter (fun u => ClassQ.slq t u = b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS u]
  rw [hf]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have e1 : gB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 (S1CntQ.rowQ q u) 0 =
      fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q u) (3 * L + r) := by
    unfold gB
    rw [if_pos (show (0:ℕ) ≤ 0 ∧ 0 - 0 < 2 ^ 1 by norm_num)]
  rw [e1, S1CntQ.pa_fcnt hq hq2 hR0 hB hr u hJ]
theorem sumF_le (F : ℕ → ℕ → ℕ) {q b J : ℕ} (hF : ∀ a < q, F a J < 64) (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.1 < q) → sumF F b J ng es ≤ 63 * SegPSem.cntS b ng es
  | [], _ => Nat.zero_le _
  | (a, c, g) :: r, he => by
    have h1 := @sumF_le F q b J hF ng r (fun e he' => he e (List.mem_cons_of_mem _ he'))
    have h2 := hF a (he (a, c, g) List.mem_cons_self)
    show (if c = b ∧ g = ng then F a J else 0) + sumF F b J ng r ≤
      63 * ((if c = b ∧ g = ng then 1 else 0) + SegPSem.cntS b ng r)
    split_ifs <;> omega
theorem cntS_zero {hs b : ℕ} (ng : Bool) (hb : hs ≤ b) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.2.1 < hs) → SegPSem.cntS b ng es = 0
  | [], _ => rfl
  | (a, c, g) :: r, he => by
    have h1 := cntS_zero ng hb r (fun e he' => he e (List.mem_cons_of_mem _ he'))
    have h2 : c < hs := he (a, c, g) List.mem_cons_self
    show (if c = b ∧ g = ng then 1 else 0) + SegPSem.cntS b ng r = 0
    rw [if_neg (fun hh : c = b ∧ g = ng => absurd hh.1 (by omega)), h1, Nat.add_zero]
theorem digF_lt {q hs w fs mode : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : SegPSem.partOk q (hs, w, fs, mode, 1, es) = true) {F : ℕ → ℕ → ℕ} {J : ℕ}
    (hF : ∀ a < q, F a J < 64) (b : ℕ) :
    digF fs 1 F es b J < 2 ^ fs ∧ sumF F b J true es ≤ 2 ^ (fs - 1) := by
  obtain ⟨hfs8, _, _, _, hes, hslot⟩ := SegPSem.partOk_iff hX
  have hrows : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have hP := sumF_le F hF false es hrows (b := b)
  have hN := sumF_le F hF true es hrows (b := b)
  have hpow : 2 ^ fs = 2 ^ (fs - 1) + 2 ^ (fs - 1) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  unfold digF
  rw [if_neg (show ¬ ((1:ℕ) = 0) by norm_num)]
  by_cases hb : b < hs
  · have hsb := (SegPSem.slot_bounds (hslot b hb)).2 (by norm_num)
    constructor <;> omega
  · have z0 := cntS_zero false (Nat.le_of_not_lt hb) es (fun e he => (hes e he).2)
    have z1 := cntS_zero true (Nat.le_of_not_lt hb) es (fun e he => (hes e he).2)
    have hp1 : 0 < 2 ^ (fs - 1) := Nat.two_pow_pos (fs - 1)
    constructor <;> omega
theorem digF_int {fs : ℕ} {F : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {b J : ℕ}
    (hle : sumF F b J true es ≤ 2 ^ (fs - 1)) :
    ((digF fs 1 F es b J : ℕ) : ℤ) =
      ((sumF F b J false es : ℕ) : ℤ) - ((sumF F b J true es : ℕ) : ℤ) + 2 ^ (fs - 1) := by
  unfold digF
  rw [if_neg (show ¬ ((1:ℕ) = 0) by norm_num)]
  have h2 : sumF F b J true es ≤ sumF F b J false es + 2 ^ (fs - 1) := by omega
  rw [Nat.cast_sub h2, Nat.cast_add]
  push_cast
  ring
section Segs
variable {α : Type*}
theorem win64 (hh jj vv : α → ℕ) {q R cap a0 pre hs w fs bia : ℕ} {es : List (ℕ × ℕ × Bool)} :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, SegOK q R cap a0 pre hs w fs bia es (hh x) (jj x) (vv x)) →
      ∀ J, j ≤ J → J < endJ hh j sl → ∀ a < q, fcntQ q R cap a J < 64
  | [], j, _, _, J, h1, h2 => by
    have e : endJ hh j ([] : List α) = j := rfl
    omega
  | x :: r, j, hc, hP, J, h1, h2 => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at h2
    rw [e2] at hc'
    by_cases hj : J < j + (2 ^ hh x - 1)
    · intro a ha
      have hi : J - j < 2 ^ hh x - 1 := by omega
      have e : fcntQ q R cap a J = bcnt q R cap (hh x) j a (J - j) := by
        unfold bcnt
        rw [if_pos hi, show j + (J - j) = J by omega]
      rw [e]
      exact hPx.c64 a ha (J - j) (by omega)
    · exact win64 hh jj vv r (j + (2 ^ hh x - 1)) hc' (fun y hy => hP y (List.mem_cons_of_mem _ hy)) J
        (by omega) h2
end Segs
theorem phi_eq {fs lo hi a0 : ℕ} {F : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {Ψ : ℕ → ℕ → ℕ → ℤ} {r b : ℕ}
    (hN : ∀ J, lo ≤ J → J < hi → sumF F b J true es ≤ 2 ^ (fs - 1))
    (hP : ∀ L, lo ≤ 3 * L + r → 3 * L + r < hi →
      ((sumF F b (3 * L + r) false es : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es : ℕ) : ℤ) = Ψ r L b)
    (hZ : ∀ L, (3 * L + r < lo ∨ hi ≤ 3 * L + r) → Ψ r L b = 0) (l : ℕ) :
    pZ (digF fs 1 F es) lo hi a0 r l b - pZ (fun _ _ => 1 <<< (fs - 1)) lo hi a0 r l b = Ψ r (a0 + l) b := by
  unfold pZ pW winD
  have e : 3 * a0 + (3 * l + r) = 3 * (a0 + l) + r := by ring
  rw [e]
  by_cases hw : lo ≤ 3 * (a0 + l) + r ∧ 3 * (a0 + l) + r < hi
  · rw [if_pos hw, if_pos hw, digF_int (hN _ hw.1 hw.2), Nat.one_shiftLeft, ← hP (a0 + l) hw.1 hw.2]
    push_cast
    ring
  · rw [if_neg hw, if_neg hw, hZ (a0 + l) (by omega)]
    simp
theorem enc_congr (B : ℤ) (h n : ℕ) {a c : ℕ → ℕ → ℤ} (e : ∀ l s, s < h → a l s = c l s) :
    Layout.enc B h n a = Layout.enc B h n c := by
  unfold Layout.enc
  apply Layout.gword_congr
  intro l _
  rw [Layout.gword_congr B h (fun s hs => e l s hs)]
theorem winD_lt' {D : ℕ → ℕ → ℕ} {fs lo hi : ℕ} (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (j b : ℕ) :
    winD D lo hi j b < 2 ^ fs := by
  unfold winD
  split_ifs with h
  · exact hD b j h.1 h.2
  · exact Nat.two_pow_pos fs
theorem wrepW' {hs w fs S lm p0 rt k n a0 lo hi : ℕ} {s : Bool} {D : ℕ → ℕ → ℕ}
    (X : (ℕ → ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ) (hhs : 0 < hs) (hw : 0 < w) (hfs : 0 < fs) (hS : 2 ≤ S)
    (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hK : ∀ φ : ℕ → ℕ → ℕ → ℕ, (∀ r l b, φ r l b < 2 ^ fs) → (∀ r l b, S ≤ l → φ r l b = 0) →
      ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [fw w hs fs S φ] : ℕ) : ℤ) =
        Layout.enc ((2:ℤ) ^ w) hs n (X (fun r l b => (φ r l b : ℤ))))
    (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs n (fun l b => X (pZ D lo hi a0) l b -
          X (pZ (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0) l b)) := by
  have hB := bias_fw (c := 1 <<< (fs - 1)) a0 hhs hw hfs hS hp0 hrt
  have hF := hK (pW D lo hi a0) (fun r l b => winD_lt' hD _ _) (fun r l b hl => winD_hi (by omega))
  have hBk := hK (pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0)
    (fun r l b => winD_lt (fun _ _ => c_lt hfs) _ _ _ _) (fun r l b hl => winD_hi (by omega))
  exact wrep_of hF (by rw [hB]; exact hBk)
section Prj
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem sum_iteZ (s : Finset G) (c : Prop) [Decidable c] (f : G → ℤ) :
    ∑ x ∈ s, (if c then f x else 0) = if c then ∑ x ∈ s, f x else 0 := by
  by_cases hc : c
  · simp only [if_pos hc]
  · simp only [if_neg hc, Finset.sum_const_zero]
theorem prjc_wc (S : LinkG.Slot G h) (c : G → ℤ) (κ : ℕ → G) (R B L b : ℕ) :
    LinkG.prjc S c (ChainLinkG.Wc κ R B) L b = LinkG.prjc S c (PairTree.Pa κ R B 0) L b +
      2 * LinkG.prjc S c (PairTree.Pa κ R B 1) L b +
      2 * (if 1 ≤ L then LinkG.prjc S c (PairTree.Pa κ R B 2) (L - 1) b else 0) := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : G, c x * ((ChainLinkG.Wc κ R B x L : ℕ) : ℤ) = c x * ((PairTree.Pa κ R B 0 x L : ℕ) : ℤ) +
      2 * (c x * ((PairTree.Pa κ R B 1 x L : ℕ) : ℤ)) +
      2 * (if 1 ≤ L then c x * ((PairTree.Pa κ R B 2 x (L - 1) : ℕ) : ℤ) else 0) := fun x => by
    show c x * ((PairTree.Pa κ R B 0 x L + 2 * PairTree.Pa κ R B 1 x L +
      2 * (if 1 ≤ L then PairTree.Pa κ R B 2 x (L - 1) else 0) : ℕ) : ℤ) = _
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun x _ => e x)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_iteZ]
theorem prjc_r1 (S : LinkG.Slot G h) (c : G → ℤ) (κ : ℕ → G) (R B L b : ℕ) :
    LinkG.prjc S c (ChainLinkG.R1c κ R B) L b =
      LinkG.prjc S c (PairTree.Pa κ R B 1) L b + LinkG.prjc S c (PairTree.Pa κ R B 2) L b := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : G, c x * ((ChainLinkG.R1c κ R B x L : ℕ) : ℤ) =
      c x * ((PairTree.Pa κ R B 1 x L : ℕ) : ℤ) + c x * ((PairTree.Pa κ R B 2 x L : ℕ) : ℤ) := fun x => by
    show c x * ((PairTree.Pa κ R B 1 x L + PairTree.Pa κ R B 2 x L : ℕ) : ℤ) = _
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib]
theorem prjc_fk1 (S : LinkG.Slot G h) (c : G → ℤ) (κ : ℕ → G) (R M B L b : ℕ) :
    LinkG.prjc S c (ChainLinkG.Fk κ R M B 1) L b = LinkG.prjc S c (PairTree.Pa κ R B 0) L b +
      LinkG.prjc S c (PairTree.Pa κ R B 1) L b + LinkG.prjc S c (PairTree.Pa κ R B 2) L b := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : G, c x * ((ChainLinkG.Fk κ R M B 1 x L : ℕ) : ℤ) =
      c x * ((PairTree.Pa κ R B 0 x L : ℕ) : ℤ) + c x * ((PairTree.Pa κ R B 1 x L : ℕ) : ℤ) +
        c x * ((PairTree.Pa κ R B 2 x L : ℕ) : ℤ) := fun x => by
    rw [fk1_pa κ R M B x L]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib]
theorem prjc_amc (S : LinkG.Slot G h) (c : G → ℤ) (κ : ℕ → G) {R M B Lm : ℕ} (hR : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * Lm) ≤ M) (hhi : M ≤ Edge.ideal (3 * R) (3 * Lm + 2)) (L b : ℕ) :
    LinkG.prjc S c (ChainLinkG.Amc κ R M B) L b = LinkG.prjc S c (PairTree.Pa κ R B 0) L b +
      LinkG.prjc S c (PairTree.Pa κ R B 1) L b +
      (if L < Lm then LinkG.prjc S c (PairTree.Pa κ R B 2) L b else 0) +
      (if Lm + 1 ≤ L then LinkG.prjc S c (PairTree.Pa κ R B 2) (L - 1) b else 0) := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : G, c x * ((ChainLinkG.Amc κ R M B x L : ℕ) : ℤ) =
      c x * ((PairTree.Pa κ R B 0 x L : ℕ) : ℤ) + c x * ((PairTree.Pa κ R B 1 x L : ℕ) : ℤ) +
        (if L < Lm then c x * ((PairTree.Pa κ R B 2 x L : ℕ) : ℤ) else 0) +
        (if Lm + 1 ≤ L then c x * ((PairTree.Pa κ R B 2 x (L - 1) : ℕ) : ℤ) else 0) := fun x => by
    rw [amc_pa κ hR hlo hhi x L]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun x _ => e x)]
  simp only [Finset.sum_add_distrib, sum_iteZ]
end Prj
section Lanes
variable {Ψp Ψb Ψ : ℕ → ℕ → ℕ → ℤ} {a0 hs : ℕ}
theorem lane_kA0 (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ) (hb : b < hs) :
    kA0 Ψp l b - kA0 Ψb l b = Ψ 0 (a0 + l) b := by
  unfold kA0
  exact hΦ 0 (by norm_num) l b hb
theorem lane_kA1 (ha0 : 1 ≤ a0) (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b)
    (hZ : ∀ b, Ψ 2 (a0 - 1) b = 0) (l b : ℕ) (hb : b < hs) :
    kA1 Ψp l b - kA1 Ψb l b = Ψ 0 (a0 + l) b + 2 * Ψ 1 (a0 + l) b +
      2 * (if 1 ≤ a0 + l then Ψ 2 (a0 + l - 1) b else 0) := by
  have e0 := hΦ 0 (by norm_num) l b hb
  have e1 := hΦ 1 (by norm_num) l b hb
  unfold kA1
  rw [if_pos (show 1 ≤ a0 + l by omega)]
  by_cases h1 : 1 ≤ l
  · have e2 := hΦ 2 (by norm_num) (l - 1) b hb
    rw [if_pos h1, if_pos h1, show a0 + l - 1 = a0 + (l - 1) by omega]
    linarith
  · rw [if_neg h1, if_neg h1, show a0 + l - 1 = a0 - 1 by omega, hZ b]
    linarith
theorem lane_kA2 (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ) (hb : b < hs) :
    kA2 Ψp l b - kA2 Ψb l b = Ψ 1 (a0 + l) b + Ψ 2 (a0 + l) b := by
  have e1 := hΦ 1 (by norm_num) l b hb
  have e2 := hΦ 2 (by norm_num) l b hb
  unfold kA2
  linarith
theorem lane_kA3 (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ) (hb : b < hs) :
    kA3 Ψp l b - kA3 Ψb l b = Ψ 0 (a0 + l) b + Ψ 1 (a0 + l) b + Ψ 2 (a0 + l) b := by
  have e0 := hΦ 0 (by norm_num) l b hb
  have e1 := hΦ 1 (by norm_num) l b hb
  have e2 := hΦ 2 (by norm_num) l b hb
  unfold kA3
  linarith
theorem lane_kA4 {lm : ℕ} (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ)
    (hb : b < hs) :
    kA4 lm Ψp l b - kA4 lm Ψb l b = Ψ 0 (a0 + l) b + Ψ 1 (a0 + l) b +
      (if a0 + l < a0 + lm then Ψ 2 (a0 + l) b else 0) +
      (if a0 + lm + 1 ≤ a0 + l then Ψ 2 (a0 + l - 1) b else 0) := by
  have e0 := hΦ 0 (by norm_num) l b hb
  have e1 := hΦ 1 (by norm_num) l b hb
  unfold kA4
  by_cases h1 : l < lm
  · have e2 := hΦ 2 (by norm_num) l b hb
    rw [if_pos h1, if_pos h1, if_pos (show a0 + l < a0 + lm by omega), if_neg (show ¬ (lm + 1 ≤ l) by omega),
      if_neg (show ¬ (lm + 1 ≤ l) by omega), if_neg (show ¬ (a0 + lm + 1 ≤ a0 + l) by omega)]
    linarith
  · rw [if_neg h1, if_neg h1, if_neg (show ¬ (a0 + l < a0 + lm) by omega)]
    by_cases h2 : lm + 1 ≤ l
    · have e2 := hΦ 2 (by norm_num) (l - 1) b hb
      rw [if_pos h2, if_pos h2, if_pos (show a0 + lm + 1 ≤ a0 + l by omega),
        show a0 + l - 1 = a0 + (l - 1) by omega]
      linarith
    · rw [if_neg h2, if_neg h2, if_neg (show ¬ (a0 + lm + 1 ≤ a0 + l) by omega)]
      linarith
end Lanes
section Rep
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h' : ℕ} (S' : LinkG.Slot G h') (c : G → ℤ)
  (κ : ℕ → G) {R B : ℕ} {hs w fs S lm p0 rt a0 lo hi : ℕ} {s : Bool} {D : ℕ → ℕ → ℕ}
abbrev PhiOK (S' : LinkG.Slot G h') (c : G → ℤ) (κ : ℕ → G) (R B hs fs S p0 rt a0 lo hi : ℕ)
    (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ r < 3, ∀ l b, b < hs → pZ D lo hi a0 r l b -
    pZ (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0 r l b =
      LinkG.prjc S' c (PairTree.Pa κ R B r) (a0 + l) b
theorem rep0 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c κ R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 0 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 0 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (ChainLinkG.P0c κ R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA0 hhs (by omega) hfs hS hp0 hrt (fun φ hφ _ => kind0_enc φ hhs hw3 hfs hφ) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  exact lane_kA0 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
theorem rep1 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (ha0 : 1 ≤ a0) (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c κ R B hs fs S p0 rt a0 lo hi D)
    (hZ : ∀ b, LinkG.prjc S' c (PairTree.Pa κ R B 2) (a0 - 1) b = 0) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 1 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 1 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs (S + 1)
          (fun l b => LinkG.prjc S' c (ChainLinkG.Wc κ R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA1 hhs (by omega) hfs hS hp0 hrt (fun φ hφ hz => kind1_enc φ hhs hw3 hfs hφ hz) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_wc]
  exact lane_kA1 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) ha0 hΦ hZ l b hb
theorem rep2 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c κ R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 2 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 2 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (ChainLinkG.R1c κ R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA2 hhs (by omega) hfs hS hp0 hrt (fun φ hφ _ => kind2_enc φ hhs hw3 hfs hφ) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_r1]
  exact lane_kA2 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
theorem rep3 {M : ℕ} (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2)
    (hrt : rt ≤ 2) (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c κ R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 3 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 3 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (ChainLinkG.Fk κ R M B 1) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA3 hhs (by omega) hfs hS hp0 hrt (fun φ hφ _ => kind3_enc φ hhs hw3 hfs hφ) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_fk1]
  exact lane_kA3 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
theorem rep4 {M : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M)
    (hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2)) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hS : 2 ≤ S) (hlm : lm ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2) (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs)
    (hhi : hi ≤ 3 * a0 + 3 * S) (hΦ : PhiOK S' c κ R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 4 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 4 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs (S + 1)
          (fun l b => LinkG.prjc S' c (ChainLinkG.Amc κ R M B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' (kA4 lm) hhs (by omega) hfs hS hp0 hrt (fun φ hφ hz => kind4_enc φ hhs hw3 hfs hφ hz hlm) hD hhi
    hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_amc S' c κ hR hlo hhiM]
  exact lane_kA4 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
end Rep
end CutSound.PWordW5
end
end
section
namespace CutSound.HistWord
open Finset CutSound.Word CutSound.SwarWord
theorem lowMask_link (k : ℕ) : Pilot.lowMask k = lowMask k := rfl
theorem ones_link (w n : ℕ) : Pilot.ones w n = ones w n := rfl
theorem natStrict_link {α : Type} (x : ℕ) (next : ℕ → α) : Pilot.natStrict x next = next x := by
  unfold Pilot.natStrict
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]
def lens : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n, _) :: ss => n + lens ss
theorem catL_nil (w : ℕ) : Pilot.Words9.catL w [] = 0 := rfl
theorem catL_cons (w n x : ℕ) (ss : List (ℕ × ℕ)) :
    Pilot.Words9.catL w ((n, x) :: ss) = Nat.mod x (2^(w*n)) + Pilot.Words9.catL w ss * 2^(w*n) := by
  show (x &&& Pilot.lowMask (w * n)) + (Pilot.Words9.catL w ss <<< (w * n)) = _
  rw [lowMask_link, and_lowMask, Nat.shiftLeft_eq]
theorem lens_cons (n x : ℕ) (ss : List (ℕ × ℕ)) : lens ((n, x) :: ss) = n + lens ss := rfl
theorem catL_lt (w : ℕ) : ∀ ss : List (ℕ × ℕ), Pilot.Words9.catL w ss < 2^(w * lens ss)
  | [] => by
    show 0 < 2^(w * 0)
    exact Nat.two_pow_pos _
  | (n, x) :: ss => by
    rw [catL_cons, lens_cons]
    have h1 := nmod_lt x (Nat.two_pow_pos (w*n))
    have h2 := catL_lt w ss
    have h3 : (Pilot.Words9.catL w ss + 1) * 2^(w*n) ≤ 2^(w * lens ss) * 2^(w*n) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    have e : 2^(w * (n + lens ss)) = 2^(w * lens ss) * 2^(w*n) := by
      rw [← pow_add]
      congr 1
      ring
    rw [e]
    omega
theorem catL_append (w : ℕ) : ∀ xs ys : List (ℕ × ℕ),
    Pilot.Words9.catL w (xs ++ ys) = Pilot.Words9.catL w xs + Pilot.Words9.catL w ys * 2^(w * lens xs)
  | [], ys => by
    show Pilot.Words9.catL w ys = 0 + Pilot.Words9.catL w ys * 2^(w * 0)
    rw [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.zero_add]
  | (n, x) :: xs, ys => by
    show Pilot.Words9.catL w ((n, x) :: (xs ++ ys)) = _
    rw [catL_cons, catL_cons, catL_append w xs ys, lens_cons, Nat.mul_add, pow_add]
    ring
theorem catL_nest (w : ℕ) (xs ys : List (ℕ × ℕ)) :
    Pilot.Words9.catL w ((lens xs, Pilot.Words9.catL w xs) :: ys) = Pilot.Words9.catL w (xs ++ ys) := by
  rw [catL_cons, catL_append, nmod_of_lt (catL_lt w xs)]
theorem catL_flat (w : ℕ) : ∀ Gs : List (List (ℕ × ℕ)),
    Pilot.Words9.catL w (Gs.map (fun G => (lens G, Pilot.Words9.catL w G))) =
      Pilot.Words9.catL w Gs.flatten
  | [] => rfl
  | G :: Gs => by
    rw [List.map_cons, List.flatten_cons, catL_nest, catL_append, catL_append, catL_flat w Gs]
theorem catL_fam (w : ℕ) (G len st x : ℕ → ℕ) : ∀ (m a : ℕ),
    (∀ i, a ≤ i → i < a + m →
      Nat.mod (x i) (2^(w * len i)) = packed w (len i) (fun l => G (st i + l))) →
    (∀ i, a ≤ i → i + 1 < a + m → st (i + 1) = st i + len i) →
    Pilot.Words9.catL w ((List.range' a m).map (fun i => (len i, x i))) =
      packed w (((List.range' a m).map len).sum) (fun L => G (st a + L))
  | 0, a, _, _ => by
    show (0 : ℕ) = packed w 0 (fun L => G (st a + L))
    rw [packed_zero]
  | m+1, a, hx, hs => by
    have ih := catL_fam w G len st x m (a+1) (fun i h1 h2 => hx i (by omega) (by omega))
      (fun i h1 h2 => hs i (by omega) (by omega))
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, catL_cons,
      hx a (Nat.le_refl a) (by omega), ih, ← Nat.shiftLeft_eq, packed_append]
    apply pack_congr
    intro i hi
    by_cases h1 : i < len a
    · rw [if_pos h1]
    · rw [if_neg h1]
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          simp at hi
          omega
        · exact h0
      rw [hs a (Nat.le_refl a) (by omega)]
      congr 1
      omega
theorem phase_eq {f S r N : ℕ} (fp : 0 < f) (hr : r < 3) (hN : N ≤ 3 * S) (g : ℕ → ℕ) (fit : Fits f N g) :
    Pilot.Words9.phase f S r (packed f N g) =
      packed (3 * f) S (fun l => if 3 * l + r < N then g (3 * l + r) else 0) := by
  have fit' : ∀ i, (if i < N then g i else 0) < 2^f := fun i => by
    split_ifs with h
    · exact fit i h
    · exact Nat.two_pow_pos f
  have e1 : packed f N g = packed f (S * 3) (fun i => if i < N then g i else 0) := by
    rw [packed_extend f N (S * 3 - N) g, show N + (S * 3 - N) = S * 3 by omega]
  have e2 : packed f (S * 3) (fun i => if i < N then g i else 0) =
      packed (3 * f) S (fun t => packed f 3 (fun r' => if 3 * t + r' < N then g (3 * t + r') else 0)) := by
    have hb := packed_blocks f 3 (by norm_num)
      (fun t r' => if 3 * t + r' < N then g (3 * t + r') else 0) S
    rw [Nat.mul_comm f 3] at hb
    rw [hb]
    apply pack_congr
    intro u _
    show (if u < N then g u else 0) = (if 3 * (u / 3) + Nat.mod u 3 < N then g (3 * (u / 3) + Nat.mod u 3) else 0)
    rw [show 3 * (u / 3) + Nat.mod u 3 = u from Nat.div_add_mod u 3]
  have hblk : Fits (3 * f) S
      (fun t => packed f 3 (fun r' => if 3 * t + r' < N then g (3 * t + r') else 0)) := fun t _ => by
    have := packed_lt f 3 (fun r' => if 3 * t + r' < N then g (3 * t + r') else 0) (fun r' _ => fit' _)
    rwa [Nat.mul_comm f 3] at this
  have hfr : f * r + f ≤ 3 * f := by
    have := Nat.mul_le_mul_left f (show r ≤ 2 by omega)
    omega
  rw [e1, e2]
  show slice (3 * f) S (f * r) f (packed (3 * f) S
    (fun t => packed f 3 (fun r' => if 3 * t + r' < N then g (3 * t + r') else 0))) = _
  rw [slice_eq (by omega) (f * r) f _ hblk hfr]
  apply pack_congr
  intro t _
  show lane f r (word (2^f) 3 (fun r' => if 3 * t + r' < N then g (3 * t + r') else 0)) = _
  exact lane_word f 3 _ (fun r' _ => fit' _) hr
theorem kind_0 (f S lm F : ℕ) : Pilot.Words9.kind f S lm 0 F = Pilot.Words9.phase f S 0 F := by
  show Pilot.natStrict (Pilot.Words9.phase f S 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.Words9.phase f S 1 F) (fun _ =>
    Pilot.natStrict (Pilot.Words9.phase f S 2 F) (fun _ => p0))) = _
  rw [natStrict_link, natStrict_link, natStrict_link]
theorem kind_1 (f S lm F : ℕ) : Pilot.Words9.kind f S lm 1 F =
    Pilot.Words9.phase f S 0 F + 2 * Pilot.Words9.phase f S 1 F +
      2 * (Pilot.Words9.phase f S 2 F <<< (3 * f)) := by
  show Pilot.natStrict (Pilot.Words9.phase f S 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.Words9.phase f S 1 F) (fun p1 =>
    Pilot.natStrict (Pilot.Words9.phase f S 2 F) (fun p2 => p0 + 2 * p1 + 2 * (p2 <<< (3 * f))))) = _
  rw [natStrict_link, natStrict_link, natStrict_link]
theorem kind_2 (f S lm F : ℕ) : Pilot.Words9.kind f S lm 2 F =
    Pilot.Words9.phase f S 1 F + Pilot.Words9.phase f S 2 F := by
  show Pilot.natStrict (Pilot.Words9.phase f S 0 F) (fun _ =>
    Pilot.natStrict (Pilot.Words9.phase f S 1 F) (fun p1 =>
    Pilot.natStrict (Pilot.Words9.phase f S 2 F) (fun p2 => p1 + p2))) = _
  rw [natStrict_link, natStrict_link, natStrict_link]
theorem kind_3 (f S lm F : ℕ) : Pilot.Words9.kind f S lm 3 F =
    Pilot.Words9.phase f S 0 F + Pilot.Words9.phase f S 1 F + Pilot.Words9.phase f S 2 F := by
  show Pilot.natStrict (Pilot.Words9.phase f S 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.Words9.phase f S 1 F) (fun p1 =>
    Pilot.natStrict (Pilot.Words9.phase f S 2 F) (fun p2 => p0 + p1 + p2))) = _
  rw [natStrict_link, natStrict_link, natStrict_link]
theorem kind_4 (f S lm F : ℕ) : Pilot.Words9.kind f S lm 4 F =
    Pilot.Words9.phase f S 0 F + Pilot.Words9.phase f S 1 F +
      (Pilot.Words9.phase f S 2 F &&& lowMask (3 * f * lm)) +
      ((Pilot.Words9.phase f S 2 F - (Pilot.Words9.phase f S 2 F &&& lowMask (3 * f * lm))) <<< (3 * f)) := by
  show Pilot.natStrict (Pilot.Words9.phase f S 0 F) (fun p0 =>
    Pilot.natStrict (Pilot.Words9.phase f S 1 F) (fun p1 =>
    Pilot.natStrict (Pilot.Words9.phase f S 2 F) (fun p2 =>
      p0 + p1 + (p2 &&& Pilot.lowMask (3 * f * lm)) +
        ((p2 - (p2 &&& Pilot.lowMask (3 * f * lm))) <<< (3 * f))))) = _
  rw [natStrict_link, natStrict_link, natStrict_link, lowMask_link]
def kindL (k S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) : ℕ :=
  if k = 0 then Q 0 l
  else if k = 1 then (if l < S then Q 0 l + 2 * Q 1 l else 0) + 2 * (if 1 ≤ l then Q 2 (l - 1) else 0)
  else if k = 2 then Q 1 l + Q 2 l
  else if k = 3 then Q 0 l + Q 1 l + Q 2 l
  else (if l < S then Q 0 l + Q 1 l else 0) + (if l < lm then Q 2 l else 0) +
    (if lm + 1 ≤ l then Q 2 (l - 1) else 0)
def kindN (k S : ℕ) : ℕ := if k = 1 ∨ k = 4 then S + 1 else S
theorem extend1 (w S : ℕ) (P : ℕ → ℕ) :
    packed w S P = packed w (S + 1) (fun l => if l < S then P l else 0) := packed_extend w S 1 P
theorem shift1 (w S : ℕ) (P : ℕ → ℕ) :
    packed w S P <<< w = packed w (S + 1) (fun l => if 1 ≤ l then P (l - 1) else 0) := by
  rw [Nat.shiftLeft_eq, show (2:ℕ)^w = 2^(w * 1) by rw [Nat.mul_one], packed_shift, Nat.add_comm 1 S]
theorem kind_packed (f S lm k F : ℕ) (fp : 0 < f) (hk : k < 5) (hlm : lm ≤ S) (Q : ℕ → ℕ → ℕ)
    (hQ : ∀ r < 3, Pilot.Words9.phase f S r F = packed (3 * f) S (Q r)) (fit2 : Fits (3 * f) S (Q 2)) :
    Pilot.Words9.kind f S lm k F = packed (3 * f) (kindN k S) (kindL k S lm Q) := by
  have h0 := hQ 0 (by norm_num)
  have h1 := hQ 1 (by norm_num)
  have h2 := hQ 2 (by norm_num)
  interval_cases k
  · rw [kind_0, h0]
    rfl
  · rw [kind_1, h0, h1, h2, shift1, extend1 _ S (Q 0), extend1 _ S (Q 1), scale_pack, scale_pack,
      pack_add, pack_add]
    show _ = packed (3 * f) (S + 1) _
    apply pack_congr
    intro l _
    show (if l < S then Q 0 l else 0) + 2 * (if l < S then Q 1 l else 0) +
        2 * (if 1 ≤ l then Q 2 (l - 1) else 0) =
      (if l < S then Q 0 l + 2 * Q 1 l else 0) + 2 * (if 1 ≤ l then Q 2 (l - 1) else 0)
    split_ifs <;> omega
  · rw [kind_2, h1, h2, pack_add]
    rfl
  · rw [kind_3, h0, h1, h2, pack_add, pack_add]
    rfl
  · have hlow : packed (3 * f) S (Q 2) &&& lowMask (3 * f * lm) =
        packed (3 * f) S (fun l => if l < lm then Q 2 l else 0) := by
      have hs := (split_word (3 * f) lm (S - lm) (Q 2) (fun i hi => fit2 i (by omega))).1
      rw [show lm + (S - lm) = S by omega] at hs
      rw [and_lowMask, hs, packed_extend (3 * f) lm (S - lm), show lm + (S - lm) = S by omega]
    have hhigh : packed (3 * f) S (Q 2) - packed (3 * f) S (fun l => if l < lm then Q 2 l else 0) =
        packed (3 * f) S (fun l => if l < lm then 0 else Q 2 l) := by
      rw [pack_sub (3 * f) S (Q 2) (fun l => if l < lm then Q 2 l else 0) (fun i _ => by
        show (if i < lm then Q 2 i else 0) ≤ Q 2 i
        split_ifs
        · exact Nat.le_refl _
        · exact Nat.zero_le _)]
      apply pack_congr
      intro l _
      show Q 2 l - (if l < lm then Q 2 l else 0) = if l < lm then 0 else Q 2 l
      split_ifs <;> omega
    rw [kind_4, h0, h1, h2, hlow, hhigh, shift1, extend1 _ S (Q 0), extend1 _ S (Q 1),
      extend1 _ S (fun l => if l < lm then Q 2 l else 0), pack_add, pack_add, pack_add]
    show _ = packed (3 * f) (S + 1) _
    apply pack_congr
    intro l hl1
    show (if l < S then Q 0 l else 0) + (if l < S then Q 1 l else 0) +
        (if l < S then (if l < lm then Q 2 l else 0) else 0) +
        (if 1 ≤ l then (if l - 1 < lm then 0 else Q 2 (l - 1)) else 0) =
      (if l < S then Q 0 l + Q 1 l else 0) + (if l < lm then Q 2 l else 0) +
        (if lm + 1 ≤ l then Q 2 (l - 1) else 0)
    split_ifs <;> omega
theorem lsumW_nil : Pilot.Words9.lsumW [] = 0 := rfl
theorem lsumW_cons (x : ℕ) (xs : List ℕ) : Pilot.Words9.lsumW (x :: xs) = x + Pilot.Words9.lsumW xs := rfl
theorem lsumW_packed (w m : ℕ) (g : ℕ → ℕ) (A : ℕ → ℕ → ℕ) :
    ∀ cs : List ℕ, (∀ c ∈ cs, g c = packed w m (A c)) →
      Pilot.Words9.lsumW (cs.map g) = packed w m (fun l => (cs.map (fun c => A c l)).sum)
  | [], _ => by
    show (0 : ℕ) = packed w m (fun _ => 0)
    simp [packed, word]
  | c :: cs, h => by
    rw [List.map_cons, lsumW_cons, h c List.mem_cons_self,
      lsumW_packed w m g A cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')), pack_add]
    rfl
theorem cast_packed (w m : ℕ) (P : ℕ → ℕ) :
    ((packed w m P : ℕ) : ℤ) = Signed.gword ((2:ℤ)^w) m (fun l => (P l : ℤ)) := by
  simp only [packed, word, Signed.gword]
  push_cast
  rfl
theorem sub_mask_eq (P N M' : ℕ) (hN : N < 2^M') :
    ((P + 2^M') - N) &&& lowMask M' = Int.toNat (Int.emod ((P : ℤ) - (N : ℤ)) ((2:ℤ)^M')) := by
  rw [and_lowMask]
  have hle : N ≤ P + 2^M' := by omega
  have h1 : (((P + 2^M' - N) : ℕ) : ℤ) = ((P : ℤ) - N) + (2:ℤ)^M' := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have e : ((Nat.mod (P + 2^M' - N) (2^M') : ℕ) : ℤ) = Int.emod (((P + 2^M' - N) : ℕ) : ℤ) ((2:ℤ)^M') := by
    have := Int.natCast_mod (P + 2^M' - N) (2^M')
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have key : Int.emod ((P : ℤ) - N + (2:ℤ)^M') ((2:ℤ)^M') = Int.emod ((P : ℤ) - N) ((2:ℤ)^M') := by
    have := Int.add_mul_emod_self_left ((P : ℤ) - N) ((2:ℤ)^M') 1
    rw [mul_one] at this
    exact this
  have h2 : ((Nat.mod (P + 2^M' - N) (2^M') : ℕ) : ℤ) = Int.emod ((P : ℤ) - (N : ℤ)) ((2:ℤ)^M') := by
    rw [e, h1]
    exact key
  rw [← h2, Int.toNat_natCast]
theorem charWord_unfold (K S lm k : ℕ) (Fs pos neg : List ℕ) :
    Pilot.Words9.charWord K S lm k Fs pos neg =
      ((Pilot.Words9.lsumW (pos.map fun c => Pilot.Words9.kind 9 S lm k (Fs.getD c 0)) + 2^(27 * K)) -
        Pilot.Words9.lsumW (neg.map fun c => Pilot.Words9.kind 9 S lm k (Fs.getD c 0))) &&&
        lowMask (27 * K) := by
  unfold Pilot.Words9.charWord
  rw [natStrict_link, natStrict_link, Nat.one_shiftLeft, lowMask_link]
theorem charWord_eq (K S lm k m : ℕ) (Fs pos neg : List ℕ) (A : ℕ → ℕ → ℕ) (hm : m ≤ K)
    (hA : ∀ c ∈ pos ++ neg, Pilot.Words9.kind 9 S lm k (Fs.getD c 0) = packed 27 m (A c))
    (hfit : ∀ l < m, (neg.map (fun c => A c l)).sum < 2^27) :
    Pilot.Words9.charWord K S lm k Fs pos neg =
      ChainUW.uenc 27 K m (fun l => ((pos.map (fun c => A c l)).sum : ℤ) - ((neg.map (fun c => A c l)).sum : ℤ)) := by
  rw [charWord_unfold,
    lsumW_packed 27 m _ A pos (fun c hc => hA c (List.mem_append_left _ hc)),
    lsumW_packed 27 m _ A neg (fun c hc => hA c (List.mem_append_right _ hc))]
  have hN : packed 27 m (fun l => (neg.map (fun c => A c l)).sum) < 2^(27 * K) :=
    lt_of_lt_of_le (packed_lt 27 m _ hfit) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [sub_mask_eq _ _ _ hN, cast_packed, cast_packed]
  unfold ChainUW.uenc
  congr 2
  simp only [Signed.gword, ← Finset.sum_sub_distrib, sub_mul]
end CutSound.HistWord
end
section
noncomputable section
namespace CutSound.PWordT
open Finset CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PArr
theorem lsum_zero : ∀ l : List ℕ, (l.map (fun _ => (0:ℕ))).sum = 0
  | [] => rfl
  | _ :: r => by rw [List.map_cons, List.sum_cons, lsum_zero r, Nat.add_zero]
theorem lsum_le (f : ℕ → ℕ) (c : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => Nat.zero_le _
  | a :: r, h => by
    have h1 := lsum_le f c r (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
theorem tsl_lane (q R cap h j0 i : ℕ) (us : List ℕ) :
    (us.map (fun a => bcnt q R cap h j0 a i)).sum = if i < 2^h - 1 then dT q R cap us (j0 + i) else 0 := by
  by_cases hi : i < 2^h - 1
  · rw [if_pos hi]
    unfold dT
    have e : (fun a => bcnt q R cap h j0 a i) = fun a => fcntQ q R cap a (j0 + i) := by
      funext a
      unfold bcnt
      rw [if_pos hi]
    rw [e]
  · rw [if_neg hi]
    have e : (fun a => bcnt q R cap h j0 a i) = fun _ => 0 := by
      funext a
      unfold bcnt
      rw [if_neg hi]
    rw [e, lsum_zero]
theorem tsl_shift {q R cap h j0 a0 s N ft : ℕ} (us : List ℕ) (hs : j0 = 3 * a0 + s)
    (hN : j0 + (2^h - 1) ≤ 3 * a0 + N) :
    tslW h ft us (bcnt q R cap h j0) * 2 ^ (ft * s) =
      packed ft N (winF (dT q R cap us) j0 (j0 + (2^h - 1)) a0) := by
  unfold tslW
  have c1 : ∀ i, i < s + 2^h →
      (if s ≤ i then (us.map (fun a => bcnt q R cap h j0 a (i - s))).sum else 0) =
        winF (dT q R cap us) j0 (j0 + (2^h - 1)) a0 i := by
    intro i _
    unfold winF
    by_cases hi : s ≤ i
    · rw [if_pos hi, tsl_lane q R cap h j0 (i - s) us]
      by_cases h2 : i - s < 2^h - 1
      · rw [if_pos h2, if_pos (show j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1) by omega),
          show j0 + (i - s) = 3 * a0 + i by omega]
      · rw [if_neg h2, if_neg (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
    · rw [if_neg hi, if_neg (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
  have c2 : ∀ i, s + 2^h ≤ i → winF (dT q R cap us) j0 (j0 + (2^h - 1)) a0 i = 0 := by
    intro i hi
    unfold winF
    rw [if_neg (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
  have c3 : ∀ i, N ≤ i → winF (dT q R cap us) j0 (j0 + (2^h - 1)) a0 i = 0 := by
    intro i hi
    unfold winF
    rw [if_neg (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
  rw [packed_shift ft (2^h) s, pack_congr ft (s + 2^h) c1]
  rcases le_total (s + 2^h) N with hle | hle
  · exact (SegPSem.packed_trunc ft hle _ (fun k hk _ => c2 k hk)).symm
  · exact SegPSem.packed_trunc ft hle _ (fun k hk _ => c3 k hk)
theorem winF_add (D : ℕ → ℕ) {lo mid hi : ℕ} (a0 : ℕ) (hlm : lo ≤ mid) (hmh : mid ≤ hi) (p : ℕ) :
    winF D lo mid a0 p + winF D mid hi a0 p = winF D lo hi a0 p := by
  unfold winF
  split_ifs <;> omega
section Segs
variable {α : Type*}
theorem leavesT_cons (a0 lw ft j h v : ℕ) (hl vs : List ℕ) :
    Pilot.WordsP.leavesT a0 lw ft j (h :: hl) (v :: vs) =
      (j - 3 * a0, (v >>> (Pilot.SegP.nl h * lw)) &&& Pilot.lowMask ((1 <<< h) * ft)) ::
        Pilot.WordsP.leavesT a0 lw ft (j + (1 <<< h) - 1) hl vs := rfl
theorem leavesT_len (a0 lw ft : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ),
    (Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv)).length = sl.length
  | [], _ => rfl
  | x :: r, j => by
    rw [List.map_cons, List.map_cons, leavesT_cons, List.length_cons, List.length_cons,
      leavesT_len a0 lw ft hh vv r]
theorem leavesT_ge (a0 lw ft : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ) (y : ℕ × ℕ),
    y ∈ Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv) → j - 3 * a0 ≤ y.1
  | [], j, y, hy => by
    have e : Pilot.WordsP.leavesT a0 lw ft j (([] : List α).map hh) (([] : List α).map vv) = [] := rfl
    rw [e] at hy
    simp at hy
  | x :: r, j, y, hy => by
    rw [List.map_cons, List.map_cons, leavesT_cons, List.mem_cons] at hy
    rcases hy with hy | hy
    · subst hy
      exact le_refl _
    · have ih := leavesT_ge a0 lw ft hh vv r (j + (1 <<< hh x) - 1) y hy
      rw [Nat.one_shiftLeft] at ih
      have hp := Nat.two_pow_pos (hh x)
      omega
theorem leavesT_pw (a0 lw ft : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ),
    (Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv)).Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => List.Pairwise.nil
  | x :: r, j => by
    rw [List.map_cons, List.map_cons, leavesT_cons]
    refine List.Pairwise.cons ?_ (leavesT_pw a0 lw ft hh vv r _)
    intro y hy
    have ih := leavesT_ge a0 lw ft hh vv r (j + (1 <<< hh x) - 1) y hy
    rw [Nat.one_shiftLeft] at ih
    have hp := Nat.two_pow_pos (hh x)
    show j - 3 * a0 ≤ y.1
    omega
structure SegTOK (q R cap lw ft : ℕ) (us : List ℕ) (h j0 v : ℕ) : Prop where
  c64 : ∀ a < q, ∀ i < 2^h, bcnt q R cap h j0 a i < 64
  tsl : (v >>> (Pilot.SegP.nl h * lw)) &&& Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us (bcnt q R cap h j0)
theorem fineT_cval (hh jj vv : α → ℕ) {q R cap a0 lw ft N : ℕ} {us : List ℕ} :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, SegTOK q R cap lw ft us (hh x) (jj x) (vv x)) → 3 * a0 ≤ j →
      endJ hh j sl ≤ 3 * a0 + N →
      PWordCat.cval ft (Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv)) =
        packed ft N (winF (dT q R cap us) j (endJ hh j sl) a0)
  | [], j, _, _, _, _ => by
    have hz : ∀ p, p < N → winF (dT q R cap us) j j a0 p = 0 := fun p _ => by
      unfold winF
      rw [if_neg (show ¬ (j ≤ 3 * a0 + p ∧ 3 * a0 + p < j) by omega)]
    show 0 = packed ft N (winF (dT q R cap us) j j a0)
    rw [packed_zero_of ft N _ hz]
  | x :: r, j, hc, hP, ha, hS => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    have hPr : ∀ y ∈ r, SegTOK q R cap lw ft us (hh y) (jj y) (vv y) :=
      fun y hy => hP y (List.mem_cons_of_mem _ hy)
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at hS
    rw [e2] at hc'
    have hge := endJ_ge hh (j + (2 ^ hh x - 1)) r
    have ih := fineT_cval hh jj vv r (j + (2 ^ hh x - 1)) hc' hPr (by omega) hS
    rw [List.map_cons, List.map_cons, leavesT_cons, cval_cons, endJ_cons, e2, ih, hPx.tsl,
      tsl_shift (q := q) (R := R) (cap := cap) (ft := ft) us (show j = 3 * a0 + (j - 3 * a0) by omega)
        (show j + (2 ^ hh x - 1) ≤ 3 * a0 + N by omega), pack_add]
    apply pack_congr
    intro p _
    exact winF_add (dT q R cap us) a0 (by omega) hge p
theorem fineT_word (hh jj vv : α → ℕ) {q R cap a0 lw ft N K : ℕ} {us : List ℕ} (sl : List α) (j : ℕ)
    (hc : contig hh jj j sl = true) (hP : ∀ x ∈ sl, SegTOK q R cap lw ft us (hh x) (jj x) (vv x))
    (ha : 3 * a0 ≤ j) (hS : endJ hh j sl ≤ 3 * a0 + N) (hK : sl.length ≤ 2 ^ K) :
    Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft j (sl.map hh) (sl.map vv)) =
      packed ft N (winF (dT q R cap us) j (endJ hh j sl) a0) := by
  rw [PWordCat.catS_val ft K _ (leavesT_pw a0 lw ft hh vv sl j)
    (by rw [leavesT_len a0 lw ft hh vv sl j]; exact hK)]
  exact fineT_cval hh jj vv sl j hc hP ha hS
theorem winT_fit (hh jj vv : α → ℕ) {q R cap lw ft : ℕ} {us : List ℕ} (hus : ∀ a ∈ us, a < q)
    (hlen : us.length * 63 < 2 ^ ft) :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, SegTOK q R cap lw ft us (hh x) (jj x) (vv x)) →
      ∀ j', j ≤ j' → j' < endJ hh j sl → dT q R cap us j' < 2 ^ ft
  | [], j, _, _, j', h1, h2 => by
    have e : endJ hh j ([] : List α) = j := rfl
    omega
  | x :: r, j, hc, hP, j', h1, h2 => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at h2
    rw [e2] at hc'
    by_cases hj : j' < j + (2 ^ hh x - 1)
    · have hi : j' - j < 2 ^ hh x - 1 := by omega
      have e : dT q R cap us j' = (us.map (fun a => bcnt q R cap (hh x) j a (j' - j))).sum := by
        rw [tsl_lane q R cap (hh x) j (j' - j) us, if_pos hi, show j + (j' - j) = j' by omega]
      have hb := lsum_le (fun a => bcnt q R cap (hh x) j a (j' - j)) 63 us
        (fun a ha => by
          have := hPx.c64 a (hus a ha) (j' - j) (by omega)
          omega)
      rw [e]
      omega
    · exact winT_fit hh jj vv hus hlen r (j + (2 ^ hh x - 1)) hc'
        (fun y hy => hP y (List.mem_cons_of_mem _ hy)) j' (by omega) h2
end Segs
def qT (g : ℕ → ℕ) (n r l : ℕ) : ℕ := if 3 * l + r < 3 * n then g (3 * l + r) else 0
theorem qT_eq (g : ℕ → ℕ) {n r l : ℕ} (hr : r < 3) (hl : l < n) : qT g n r l = g (3 * l + r) := by
  unfold qT
  rw [if_pos (by omega)]
theorem kindT_packed {f n lm k : ℕ} (g : ℕ → ℕ) (fp : 0 < f) (hk : k < 5) (hlm : lm ≤ n)
    (fit : Fits f (3 * n) g) :
    Pilot.Words9.kind f n lm k (packed f (3 * n) g) =
      packed (3 * f) (HistWord.kindN k n) (HistWord.kindL k n lm (qT g n)) := by
  have hQ : ∀ r < 3, Pilot.Words9.phase f n r (packed f (3 * n) g) = packed (3 * f) n (qT g n r) :=
    fun r hr => HistWord.phase_eq fp hr (le_refl _) g fit
  have fit2 : Fits (3 * f) n (qT g n 2) := fun l _ => by
    unfold qT
    split_ifs with h
    · exact lt_of_lt_of_le (fit _ h) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact Nat.two_pow_pos _
  exact HistWord.kind_packed f n lm k (packed f (3 * n) g) fp hk hlm (qT g n) hQ fit2
theorem kindL_0 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) : HistWord.kindL 0 S lm Q l = Q 0 l := by
  unfold HistWord.kindL
  rw [if_pos rfl]
theorem kindL_1 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) :
    HistWord.kindL 1 S lm Q l =
      (if l < S then Q 0 l + 2 * Q 1 l else 0) + 2 * (if 1 ≤ l then Q 2 (l - 1) else 0) := by
  unfold HistWord.kindL
  rw [if_neg (show ¬ ((1:ℕ) = 0) by decide), if_pos rfl]
theorem kindL_2 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) : HistWord.kindL 2 S lm Q l = Q 1 l + Q 2 l := by
  unfold HistWord.kindL
  rw [if_neg (show ¬ ((2:ℕ) = 0) by decide), if_neg (show ¬ ((2:ℕ) = 1) by decide), if_pos rfl]
theorem kindL_3 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) :
    HistWord.kindL 3 S lm Q l = Q 0 l + Q 1 l + Q 2 l := by
  unfold HistWord.kindL
  rw [if_neg (show ¬ ((3:ℕ) = 0) by decide), if_neg (show ¬ ((3:ℕ) = 1) by decide),
    if_neg (show ¬ ((3:ℕ) = 2) by decide), if_pos rfl]
theorem kindL_4 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) :
    HistWord.kindL 4 S lm Q l = (if l < S then Q 0 l + Q 1 l else 0) + (if l < lm then Q 2 l else 0) +
      (if lm + 1 ≤ l then Q 2 (l - 1) else 0) := by
  unfold HistWord.kindL
  rw [if_neg (show ¬ ((4:ℕ) = 0) by decide), if_neg (show ¬ ((4:ℕ) = 1) by decide),
    if_neg (show ¬ ((4:ℕ) = 2) by decide), if_neg (show ¬ ((4:ℕ) = 3) by decide)]
theorem kindN_0 (S : ℕ) : HistWord.kindN 0 S = S := by
  unfold HistWord.kindN
  rw [if_neg (show ¬ ((0:ℕ) = 1 ∨ (0:ℕ) = 4) by decide)]
theorem kindN_1 (S : ℕ) : HistWord.kindN 1 S = S + 1 := by
  unfold HistWord.kindN
  rw [if_pos (Or.inl rfl : (1:ℕ) = 1 ∨ (1:ℕ) = 4)]
theorem kindN_2 (S : ℕ) : HistWord.kindN 2 S = S := by
  unfold HistWord.kindN
  rw [if_neg (show ¬ ((2:ℕ) = 1 ∨ (2:ℕ) = 4) by decide)]
theorem kindN_3 (S : ℕ) : HistWord.kindN 3 S = S := by
  unfold HistWord.kindN
  rw [if_neg (show ¬ ((3:ℕ) = 1 ∨ (3:ℕ) = 4) by decide)]
theorem kindN_4 (S : ℕ) : HistWord.kindN 4 S = S + 1 := by
  unfold HistWord.kindN
  rw [if_pos (Or.inr rfl : (4:ℕ) = 1 ∨ (4:ℕ) = 4)]
section Lanes
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem tot_fib (S : LinkG.Slot G h) (F : G → ℕ → ℕ) (a0 l : ℕ) :
    ChainLink.tot h (fun l s => ∑ x ∈ univ.filter (fun x : G => S.sl x = s), F x (a0 + l)) l =
      ∑ x : G, F x (a0 + l) := by
  unfold ChainLink.tot
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_range.mpr (S.lt x)) _
theorem gq_p0 (S : LinkG.Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (l : ℕ) :
    ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).p0 l = ∑ x : G, P0 x (a0 + l) := tot_fib S P0 a0 l
theorem gq_wv (S : LinkG.Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (l : ℕ) :
    ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).wv l = ∑ x : G, W x (a0 + l) := tot_fib S W a0 l
theorem gq_r1 (S : LinkG.Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (l : ℕ) :
    ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).r1 l = ∑ x : G, R1 x (a0 + l) := tot_fib S R1 a0 l
theorem gq_av (S : LinkG.Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (l : ℕ) :
    ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).av l = ∑ x : G, A x (a0 + l) := tot_fib S A a0 l
theorem gq_am (S : LinkG.Slot G h) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (l : ℕ) :
    ChainLink.tot h (DomQ.gQ S a0 n P0 W R1 A Am).am l = ∑ x : G, Am x (a0 + l) := tot_fib S Am a0 l
end Lanes
theorem laneW (Q T : ℕ → ℕ → ℕ) {n a0 l : ℕ} (ha0 : 1 ≤ a0) (hl : l < n + 1)
    (hq : ∀ r < 3, ∀ l < n, Q r l = T r (a0 + l)) (hout : ∀ r i, (i < a0 ∨ a0 + n ≤ i) → T r i = 0) :
    (if l < n then Q 0 l + 2 * Q 1 l else 0) + 2 * (if 1 ≤ l then Q 2 (l - 1) else 0) =
      T 0 (a0 + l) + 2 * T 1 (a0 + l) + 2 * (if 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
  have p01 : (if l < n then Q 0 l + 2 * Q 1 l else 0) = T 0 (a0 + l) + 2 * T 1 (a0 + l) := by
    by_cases h1 : l < n
    · rw [if_pos h1, hq 0 (by norm_num) l h1, hq 1 (by norm_num) l h1]
    · rw [if_neg h1, hout 0 (a0 + l) (Or.inr (by omega)), hout 1 (a0 + l) (Or.inr (by omega)), Nat.mul_zero,
        Nat.add_zero]
  have p2 : (if 1 ≤ l then Q 2 (l - 1) else 0) = (if 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
    by_cases h2 : 1 ≤ l
    · rw [if_pos h2, if_pos (show 1 ≤ a0 + l by omega), hq 2 (by norm_num) (l - 1) (by omega),
        show a0 + (l - 1) = a0 + l - 1 by omega]
    · rw [if_neg h2, if_pos (show 1 ≤ a0 + l by omega), hout 2 (a0 + l - 1) (Or.inl (by omega))]
  rw [p01, p2]
theorem laneAm (Q T : ℕ → ℕ → ℕ) {n a0 lm l : ℕ} (hlm : lm ≤ n) (hl : l < n + 1)
    (hq : ∀ r < 3, ∀ l < n, Q r l = T r (a0 + l)) (hout : ∀ r i, (i < a0 ∨ a0 + n ≤ i) → T r i = 0) :
    (if l < n then Q 0 l + Q 1 l else 0) + (if l < lm then Q 2 l else 0) + (if lm + 1 ≤ l then Q 2 (l - 1) else 0) =
      T 0 (a0 + l) + T 1 (a0 + l) + (if a0 + l < a0 + lm then T 2 (a0 + l) else 0) +
        (if a0 + lm + 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
  have p01 : (if l < n then Q 0 l + Q 1 l else 0) = T 0 (a0 + l) + T 1 (a0 + l) := by
    by_cases h1 : l < n
    · rw [if_pos h1, hq 0 (by norm_num) l h1, hq 1 (by norm_num) l h1]
    · rw [if_neg h1, hout 0 (a0 + l) (Or.inr (by omega)), hout 1 (a0 + l) (Or.inr (by omega)), Nat.add_zero]
  have p2 : (if l < lm then Q 2 l else 0) = (if a0 + l < a0 + lm then T 2 (a0 + l) else 0) := by
    by_cases h2 : l < lm
    · rw [if_pos h2, if_pos (show a0 + l < a0 + lm by omega), hq 2 (by norm_num) l (by omega)]
    · rw [if_neg h2, if_neg (show ¬ (a0 + l < a0 + lm) by omega)]
  have p3 : (if lm + 1 ≤ l then Q 2 (l - 1) else 0) =
      (if a0 + lm + 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
    by_cases h3 : lm + 1 ≤ l
    · rw [if_pos h3, if_pos (show a0 + lm + 1 ≤ a0 + l by omega), hq 2 (by norm_num) (l - 1) (by omega),
        show a0 + (l - 1) = a0 + l - 1 by omega]
    · rw [if_neg h3, if_neg (show ¬ (a0 + lm + 1 ≤ a0 + l) by omega)]
  rw [p01, p2, p3]
theorem tins_gQ {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h)
    {f TW n lm a0 FT : ℕ} {g : ℕ → ℕ} {P0 W R1 A Am : G → ℕ → ℕ} (T : ℕ → ℕ → ℕ)
    (hTW : 3 * f = TW) (fp : 0 < f) (hF : FT = packed f (3 * n) g) (fit : Fits f (3 * n) g)
    (hlm : lm ≤ n) (ha0 : 1 ≤ a0)
    (hg : ∀ r < 3, ∀ l < n, g (3 * l + r) = T r (a0 + l))
    (hout : ∀ r i, (i < a0 ∨ a0 + n ≤ i) → T r i = 0)
    (hP0 : ∀ i, ∑ x : G, P0 x i = T 0 i)
    (hW : ∀ i, ∑ x : G, W x i = T 0 i + 2 * T 1 i + 2 * (if 1 ≤ i then T 2 (i - 1) else 0))
    (hR1 : ∀ i, ∑ x : G, R1 x i = T 1 i + T 2 i)
    (hA : ∀ i, ∑ x : G, A x i = T 0 i + T 1 i + T 2 i)
    (hM : ∀ i, ∑ x : G, Am x i = T 0 i + T 1 i + (if i < a0 + lm then T 2 i else 0) +
      (if a0 + lm + 1 ≤ i then T 2 (i - 1) else 0)) :
    S1I.TIns h TW (DomQ.gQ S a0 n P0 W R1 A Am) (Pilot.Words9.kind f n lm 0 FT)
      (Pilot.Words9.kind f n lm 1 FT) (Pilot.Words9.kind f n lm 2 FT) (Pilot.Words9.kind f n lm 3 FT)
      (Pilot.Words9.kind f n lm 4 FT) := by
  subst hTW hF
  have hq : ∀ r < 3, ∀ l < n, qT g n r l = T r (a0 + l) := fun r hr l hl =>
    (qT_eq g hr hl).trans (hg r hr l hl)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [kindT_packed g fp (show 0 < 5 by norm_num) hlm fit, kindN_0]
    apply pack_congr
    intro l hl
    rw [kindL_0, hq 0 (by norm_num) l hl, gq_p0, hP0]
  · rw [kindT_packed g fp (show 1 < 5 by norm_num) hlm fit, kindN_1]
    apply pack_congr
    intro l hl
    rw [kindL_1, gq_wv, hW]
    exact laneW (qT g n) T ha0 hl hq hout
  · rw [kindT_packed g fp (show 2 < 5 by norm_num) hlm fit, kindN_2]
    apply pack_congr
    intro l hl
    rw [kindL_2, hq 1 (by norm_num) l hl, hq 2 (by norm_num) l hl, gq_r1, hR1]
  · rw [kindT_packed g fp (show 3 < 5 by norm_num) hlm fit, kindN_3]
    apply pack_congr
    intro l hl
    rw [kindL_3, hq 0 (by norm_num) l hl, hq 1 (by norm_num) l hl, hq 2 (by norm_num) l hl, gq_av, hA]
  · rw [kindT_packed g fp (show 4 < 5 by norm_num) hlm fit, kindN_4]
    apply pack_congr
    intro l hl
    rw [kindL_4, gq_am, hM]
    exact laneAm (qT g n) T hlm hl hq hout
end CutSound.PWordT
end
end
section
namespace CutSound.SegQB
open CutSound.Word CutSound.SwarWord CutSound.SegQ CutSound.SegPSem
def rsumB (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, b => F b + rsumB F m (b + 1)
theorem rsumB_succ (F : ℕ → ℕ) (m b : ℕ) : rsumB F (m + 1) b = F b + rsumB F m (b + 1) := rfl
theorem rsumB_congr {F G : ℕ → ℕ} : ∀ (m b : ℕ), (∀ i < m, F (b + i) = G (b + i)) → rsumB F m b = rsumB G m b
  | 0, _, _ => rfl
  | m + 1, b, hFG => by
    have e0 := hFG 0 (by omega)
    rw [Nat.add_zero] at e0
    have ih : rsumB F m (b + 1) = rsumB G m (b + 1) := rsumB_congr m (b + 1) (fun i hi => by
      have e := hFG (i + 1) (by omega)
      rw [show b + (i + 1) = b + 1 + i by omega] at e
      exact e)
    rw [rsumB_succ F m b, rsumB_succ G m b, e0, ih]
theorem rsumB_split (F : ℕ → ℕ) : ∀ (k m b : ℕ), rsumB F (k + m) b = rsumB F k b + rsumB F m (b + k)
  | 0, m, b => by simp only [Nat.zero_add, Nat.add_zero, rsumB]
  | k + 1, m, b => by
    rw [show k + 1 + m = (k + m) + 1 by omega, rsumB_succ F (k + m) b, rsumB_succ F k b,
      rsumB_split F k m (b + 1), show b + 1 + k = b + (k + 1) by omega]
    omega
theorem rsumB_front (F : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : rsumB F m 0 = F 0 + rsumB F (m - 1) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [rsumB_succ, Nat.add_sub_cancel, Nat.zero_add]
theorem rsumB_eq_sum (F : ℕ → ℕ) : ∀ m b, rsumB F m b = ∑ i ∈ Finset.range m, F (b + i)
  | 0, b => by simp [rsumB]
  | m + 1, b => by
    rw [rsumB_succ, rsumB_eq_sum F m (b + 1), Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range m, F (b + 1 + i) = F (b + (i + 1)) := fun i _ => by
      rw [show b + 1 + i = b + (i + 1) by omega]
    rw [Finset.sum_congr rfl e, Nat.add_zero]
    exact Nat.add_comm _ _
theorem sum_packedB (W N m : ℕ) (G : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range m, packed W N (fun k => G i k) = packed W N (fun k => ∑ i ∈ Finset.range m, G i k) := by
  simp only [packed, word, Finset.sum_mul]
  exact Finset.sum_comm
theorem sum_slotsB (w m : ℕ) (G : ℕ → ℕ) : ∑ i ∈ Finset.range m, G i * 2^(i * w) = packed w m G := by
  simp only [packed, word]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm w i]
def sfB : ℕ → List (ℕ × ℕ × Bool) → Bool
  | _, [] => true
  | b, (_, c, _) :: r => decide (b ≤ c) && sfB c r
def cfgSorted (cfg : Pilot.SegP.Cfg) : Bool := cfg.all (fun X => sfB 0 X.2.2.2.2.2)
theorem sfB_le : ∀ (b : ℕ) (r : List (ℕ × ℕ × Bool)), sfB b r = true → ∀ e ∈ r, b ≤ e.2.1
  | _, [], _, e, he => by simp at he
  | b, (a, c, g) :: r, hs, e, he => by
    simp only [sfB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp he with h1 | h1
    · rw [h1]
      exact hs.1
    · exact le_trans hs.1 (sfB_le c r hs.2 e h1)
theorem triS_cons (h fs rho Y b : ℕ) (ng : Bool) (a c : ℕ) (g : Bool) (r : List (ℕ × ℕ × Bool)) :
    Pilot.SegP.triS h fs rho Y b ng ((a, c, g) :: r) =
      (if c = b ∧ g = ng then Pilot.SegP.tri h fs rho Y a else 0) + Pilot.SegP.triS h fs rho Y b ng r := by
  by_cases hy : c = b ∧ g = ng
  · have e : (c == b && g == ng) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact hy
    rw [if_pos hy]
    simp only [Pilot.SegP.triS, e, cond_true]
  · have e : (c == b && g == ng) = false := by
      cases hx : (c == b && g == ng)
      · rfl
      · exfalso
        apply hy
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        exact hx
    rw [if_neg hy, Nat.zero_add]
    simp only [Pilot.SegP.triS, e, cond_false]
theorem triS_cons_ne {h fs rho Y b : ℕ} {ng : Bool} {a c : ℕ} {g : Bool} {r : List (ℕ × ℕ × Bool)} (hcb : c ≠ b) :
    Pilot.SegP.triS h fs rho Y b ng ((a, c, g) :: r) = Pilot.SegP.triS h fs rho Y b ng r := by
  rw [triS_cons, if_neg (fun hy => hcb hy.1), Nat.zero_add]
theorem triS_zero {h fs rho Y b : ℕ} {ng : Bool} : ∀ (r : List (ℕ × ℕ × Bool)), (∀ e ∈ r, e.2.1 ≠ b) →
    Pilot.SegP.triS h fs rho Y b ng r = 0
  | [], _ => rfl
  | (a, c, g) :: r, hr => by
    have hcb : c ≠ b := hr (a, c, g) List.mem_cons_self
    rw [triS_cons_ne hcb, triS_zero r (fun e he => hr e (List.mem_cons_of_mem _ he))]
def slotFB (h hs w fs bia rho Y : ℕ) (r : List (ℕ × ℕ × Bool)) (c : ℕ) : ℕ :=
  Pilot.SegQ.slotB h hs w fs bia rho c (Pilot.SegP.triS h fs rho Y c false r) (Pilot.SegP.triS h fs rho Y c true r)
theorem slotFB_def (h hs w fs bia rho Y : ℕ) (r : List (ℕ × ℕ × Bool)) (c : ℕ) :
    slotFB h hs w fs bia rho Y r c =
      Pilot.SegQ.slotB h hs w fs bia rho c (Pilot.SegP.triS h fs rho Y c false r) (Pilot.SegP.triS h fs rho Y c true r) :=
  rfl
theorem slotFB_cons_ne {h hs w fs bia rho Y a c c' : ℕ} {g : Bool} {r : List (ℕ × ℕ × Bool)} (hcc : c ≠ c') :
    slotFB h hs w fs bia rho Y ((a, c, g) :: r) c' = slotFB h hs w fs bia rho Y r c' := by
  unfold slotFB
  rw [triS_cons_ne hcc, triS_cons_ne hcc]
theorem slotFB_zero {h hs w fs bia rho Y c' : ℕ} {r : List (ℕ × ℕ × Bool)} (hr : ∀ e ∈ r, e.2.1 ≠ c') :
    slotFB h hs w fs bia rho Y r c' = Pilot.SegQ.slotB h hs w fs bia rho c' 0 0 := by
  unfold slotFB
  rw [triS_zero r hr, triS_zero r hr]
theorem gapB_eq (h hs w fs bia rho : ℕ) : ∀ m b, Pilot.SegQ.gapB h hs w fs bia rho m b =
    rsumB (fun c => Pilot.SegQ.slotB h hs w fs bia rho c 0 0) m b
  | 0, _ => rfl
  | m + 1, b => by
    rw [rsumB_succ]
    simp only [Pilot.SegQ.gapB]
    rw [gapB_eq h hs w fs bia rho m (b + 1)]
theorem passB_inv (h hs w fs bia rho Y : ℕ) :
    ∀ (r : List (ℕ × ℕ × Bool)) (b P N acc : ℕ), sfB b r = true → (∀ e ∈ r, e.2.1 < hs) → b < hs →
      Pilot.SegQ.passB h hs w fs bia rho Y r b P N acc =
        acc + Pilot.SegQ.slotB h hs w fs bia rho b (P + Pilot.SegP.triS h fs rho Y b false r)
            (N + Pilot.SegP.triS h fs rho Y b true r) +
          rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - b) (b + 1)
  | [], b, P, N, acc, _, _, _ => by
    have e : rsumB (slotFB h hs w fs bia rho Y []) (hs - 1 - b) (b + 1) =
        rsumB (fun c => Pilot.SegQ.slotB h hs w fs bia rho c 0 0) (hs - 1 - b) (b + 1) :=
      rsumB_congr _ _ (fun i _ => slotFB_zero (fun e he => by simp at he))
    rw [e, ← gapB_eq h hs w fs bia rho (hs - 1 - b) (b + 1)]
    simp only [Pilot.SegQ.passB, Pilot.SegP.triS, Nat.add_zero]
  | (a, c, g) :: r, b, P, N, acc, hsf, hlt, hb => by
    have hsf' : b ≤ c ∧ sfB c r = true := by
      simp only [sfB, Bool.and_eq_true, decide_eq_true_eq] at hsf
      exact hsf
    have hc : c < hs := hlt (a, c, g) List.mem_cons_self
    have hlt' : ∀ e ∈ r, e.2.1 < hs := fun e he => hlt e (List.mem_cons_of_mem _ he)
    have hge : ∀ e ∈ r, c ≤ e.2.1 := sfB_le c r hsf'.2
    simp only [Pilot.SegQ.passB, HistSegRec.natStrict_link, strict_eq]
    by_cases hcb : c = b
    · have e1 : (c == b) = true := by
        rw [hcb]
        exact beq_self_eq_true b
      have hsfb : sfB b r = true := by
        rw [← hcb]
        exact hsf'.2
      have hR : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (hs - 1 - b) (b + 1) =
          rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - b) (b + 1) :=
        rsumB_congr _ _ (fun i _ => slotFB_cons_ne (by omega))
      rw [e1, cond_true, hR, triS_cons h fs rho Y b false a c g r, triS_cons h fs rho Y b true a c g r]
      cases g
      · rw [cond_false, passB_inv h hs w fs bia rho Y r b (P + Pilot.SegP.tri h fs rho Y a) N acc hsfb hlt' hb,
          if_pos (show c = b ∧ false = false from ⟨hcb, rfl⟩),
          if_neg (show ¬ (c = b ∧ false = true) from fun hy => Bool.false_ne_true hy.2), Nat.zero_add,
          Nat.add_assoc P]
      · rw [cond_true, passB_inv h hs w fs bia rho Y r b P (N + Pilot.SegP.tri h fs rho Y a) acc hsfb hlt' hb,
          if_neg (show ¬ (c = b ∧ true = false) from fun hy => Bool.false_ne_true hy.2.symm),
          if_pos (show c = b ∧ true = true from ⟨hcb, rfl⟩), Nat.zero_add, Nat.add_assoc N]
    · have e1 : (c == b) = false := by
        cases hx : (c == b)
        · rfl
        · exact absurd (beq_iff_eq.mp hx) hcb
      have hbc : b < c := lt_of_le_of_ne hsf'.1 (Ne.symm hcb)
      have hz : ∀ ng, Pilot.SegP.triS h fs rho Y b ng ((a, c, g) :: r) = 0 := fun ng =>
        triS_zero _ (fun e he => by
          rcases List.mem_cons.mp he with h1 | h1
          · rw [h1]
            exact hcb
          · have := hge e h1
            omega)
      have hsplit : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (hs - 1 - b) (b + 1) =
          Pilot.SegQ.gapB h hs w fs bia rho (c - 1 - b) (b + 1) + slotFB h hs w fs bia rho Y ((a, c, g) :: r) c +
            rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - c) (c + 1) := by
        have e := rsumB_split (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (c - 1 - b) (hs - c) (b + 1)
        rw [show c - 1 - b + (hs - c) = hs - 1 - b by omega, show b + 1 + (c - 1 - b) = c by omega] at e
        have hg : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (c - 1 - b) (b + 1) =
            rsumB (fun c' => Pilot.SegQ.slotB h hs w fs bia rho c' 0 0) (c - 1 - b) (b + 1) :=
          rsumB_congr _ _ (fun i hi => slotFB_zero (fun e he => by
            rcases List.mem_cons.mp he with h1 | h1
            · rw [h1]
              show c ≠ b + 1 + i
              omega
            · have := hge e h1
              omega))
        have ht : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (hs - 1 - c) (c + 1) =
            rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - c) (c + 1) :=
          rsumB_congr _ _ (fun i _ => slotFB_cons_ne (by omega))
        rw [e, show hs - c = hs - 1 - c + 1 by omega, rsumB_succ (slotFB h hs w fs bia rho Y ((a, c, g) :: r))
          (hs - 1 - c) c, gapB_eq h hs w fs bia rho (c - 1 - b) (b + 1), hg, ht]
        omega
      rw [e1, cond_false, hz false, hz true, Nat.add_zero, Nat.add_zero, hsplit]
      cases g
      · rw [cond_false, passB_inv h hs w fs bia rho Y r c (Pilot.SegP.tri h fs rho Y a) 0
            (acc + Pilot.SegQ.slotB h hs w fs bia rho b P N + Pilot.SegQ.gapB h hs w fs bia rho (c - 1 - b) (b + 1))
            hsf'.2 hlt' hc,
          slotFB_def h hs w fs bia rho Y ((a, c, false) :: r) c, triS_cons h fs rho Y c false a c false r,
          triS_cons h fs rho Y c true a c false r, if_pos (show c = c ∧ false = false from ⟨rfl, rfl⟩),
          if_neg (show ¬ (c = c ∧ false = true) from fun hy => Bool.false_ne_true hy.2)]
        simp only [Nat.add_zero, Nat.zero_add] <;> omega
      · rw [cond_true, passB_inv h hs w fs bia rho Y r c 0 (Pilot.SegP.tri h fs rho Y a)
            (acc + Pilot.SegQ.slotB h hs w fs bia rho b P N + Pilot.SegQ.gapB h hs w fs bia rho (c - 1 - b) (b + 1))
            hsf'.2 hlt' hc,
          slotFB_def h hs w fs bia rho Y ((a, c, true) :: r) c, triS_cons h fs rho Y c false a c true r,
          triS_cons h fs rho Y c true a c true r,
          if_neg (show ¬ (c = c ∧ true = false) from fun hy => Bool.false_ne_true hy.2.symm),
          if_pos (show c = c ∧ true = true from ⟨rfl, rfl⟩)]
        simp only [Nat.add_zero, Nat.zero_add] <;> omega
theorem biasT_eq {h fs rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs) :
    Pilot.SegQ.biasT h fs rho = packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r =>
      if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0)) := by
  have hind : ∀ i, (fun i => if i < 2^h - 1 then 1 else 0) i < 256 := fun i => by
    dsimp only
    split_ifs <;> norm_num
  have hones : ones 8 (2^h - 1) = packed 8 (2^h) (fun i => if i < 2^h - 1 then 1 else 0) := by
    rw [ones_eq 8 (2^h - 1) (by norm_num), packed_extend 8 (2^h - 1) 1, Nat.sub_add_cancel Nat.one_le_two_pow]
  unfold Pilot.SegQ.biasT
  rw [HistSegRec.ones_link, Nat.one_shiftLeft, hones, triR_eq h3 hrho hfs _ hind, Nat.shiftLeft_eq, pack_scale]
  apply pack_congr
  intro k _
  rw [pack_scale]
  apply pack_congr
  intro r _
  simp only [gF]
  split_ifs <;> omega
theorem nest2AddB (N fs : ℕ) (A B : ℕ → ℕ → ℕ) :
    packed 32 N (fun k => packed fs 3 (A k)) + packed 32 N (fun k => packed fs 3 (B k)) =
      packed 32 N (fun k => packed fs 3 (fun r => A k r + B k r)) := by
  rw [pack_add]
  apply pack_congr
  intro k _
  exact pack_add fs 3 (A k) (B k)
theorem nest2SubB (N fs : ℕ) (A B : ℕ → ℕ → ℕ) (hle : ∀ k < N, ∀ r < 3, B k r ≤ A k r) :
    packed 32 N (fun k => packed fs 3 (A k)) - packed 32 N (fun k => packed fs 3 (B k)) =
      packed 32 N (fun k => packed fs 3 (fun r => A k r - B k r)) := by
  rw [pack_sub 32 N (fun k => packed fs 3 (A k)) (fun k => packed fs 3 (B k))
    (fun k hk => packed_mono fs 3 (fun r hr => hle k hk r hr))]
  apply pack_congr
  intro k hk
  exact pack_sub fs 3 (A k) (B k) (fun r hr => hle k hk r hr)
theorem slotB_eq {q h hs w fs mode bia rho c : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) (hcs : c < hs) :
    Pilot.SegQ.slotB h hs w fs bia rho c (Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c false es)
        (Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c true es) =
      packed (hs * w) (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es c (3 * k + r)) * 2^(c * w)) := by
  obtain ⟨hfs, hfs3, hfsw, hQ, hes, hslot⟩ := partOk_iff hX
  have hes1 : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have hd : ∀ p, digP h fs bia rho cnt es c p < 2^fs := fun p => digP_lt h64 hes1 (hslot c hcs) (by omega) p
  have hfit : Fits 32 (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es c (3 * k + r))) :=
    fun k _ => fit3 hfs3 _ (fun r _ => hd _)
  have hD : (bif bia == 0 then Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c false es
      else (Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c false es + Pilot.SegQ.biasT h fs rho) -
        Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c true es) =
      packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es c (3 * k + r))) := by
    rw [triS_eq h3 hrho hq hc hfs c false es hes1, triS_eq h3 hrho hq hc hfs c true es hes1]
    cases hb0 : (bia == 0)
    · have hbia : bia ≠ 0 := by
        intro e
        rw [e] at hb0
        simp at hb0
      have hle : ∀ k < 2^(h-1), ∀ r < 3, sumB h cnt rho c (3 * k + r) true es ≤
          sumB h cnt rho c (3 * k + r) false es +
            (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0) := by
        intro k _ r _
        by_cases hreal : rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1
        · rw [if_pos hreal]
          have h1 := sumB_le h64 (rho := rho) (b := c) (p := 3 * k + r) true es hes1
          have h2 := ((slot_bounds (hslot c hcs)).2 hbia).2
          omega
        · rw [if_neg hreal, sumB_zero true (fun a => gB_nonreal hlast hreal) es]
          omega
      simp only [cond_false]
      rw [biasT_eq h3 hrho hfs,
        nest2AddB (2^(h-1)) fs (fun k r => sumB h cnt rho c (3 * k + r) false es)
          (fun k r => if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0),
        nest2SubB (2^(h-1)) fs
          (fun k r => sumB h cnt rho c (3 * k + r) false es +
            (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0))
          (fun k r => sumB h cnt rho c (3 * k + r) true es) hle]
      apply pack_congr
      intro k _
      apply pack_congr
      intro r _
      show _ = digP h fs bia rho cnt es c (3 * k + r)
      unfold digP
      rw [if_neg hbia]
    · have hbia : bia = 0 := by simpa using hb0
      simp only [cond_true]
      apply pack_congr
      intro k _
      apply pack_congr
      intro r _
      show _ = digP h fs bia rho cnt es c (3 * k + r)
      unfold digP
      rw [if_pos hbia]
  unfold Pilot.SegQ.slotB
  rw [hD, HistSegRec.spreadRows_link, Swar.spreadRows_eq (n := 32) (Q := hs * w) (by norm_num) hQ (h - 1) _ hfit,
    Nat.shiftLeft_eq, pack_scale]
theorem passB_part {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) (hsf : sfB 0 es = true) :
    Pilot.SegQ.passB h hs w fs bia rho (YwQ q 128 h cnt) es 0 0 0 0 =
      Pilot.SegP.part h hs w fs mode bia rho (YwQ q 128 h cnt) es := by
  obtain ⟨hfs, hfs3, hfsw, hQ, hes, hslot⟩ := partOk_iff hX
  have hs1 : 1 ≤ hs := by
    rcases Nat.eq_zero_or_pos hs with h0 | h0
    · rw [h0, Nat.zero_mul] at hQ
      omega
    · exact h0
  rw [part_eq h3 hrho hq hc h64 hlast hX]
  have e1 : Pilot.SegQ.passB h hs w fs bia rho (YwQ q 128 h cnt) es 0 0 0 0 =
      rsumB (slotFB h hs w fs bia rho (YwQ q 128 h cnt) es) hs 0 := by
    rw [passB_inv h hs w fs bia rho (YwQ q 128 h cnt) es 0 0 0 0 hsf (fun e he => (hes e he).2) (by omega),
      rsumB_front _ hs1, slotFB_def h hs w fs bia rho (YwQ q 128 h cnt) es 0]
    simp only [Nat.zero_add, Nat.sub_zero]
  have e2 : ∀ i ∈ Finset.range hs, slotFB h hs w fs bia rho (YwQ q 128 h cnt) es (0 + i) =
      packed (hs * w) (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)) * 2^(i * w)) := by
    intro i hi
    rw [Nat.zero_add, slotFB_def]
    exact slotB_eq h3 hrho hq hc h64 hlast hX (Finset.mem_range.mp hi)
  have e3 : packed (hs * w) (2^(h-1)) (fun k => ∑ i ∈ Finset.range hs,
        packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)) * 2^(i * w)) =
      packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun i => packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)))) :=
    pack_congr _ _ (fun k _ => sum_slotsB w hs _)
  rw [e1, rsumB_eq_sum, Finset.sum_congr rfl e2]
  exact (sum_packedB (hs * w) (2^(h-1)) hs
    (fun i k => packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)) * 2^(i * w))).trans
    (e3.trans (toPartW h3 hrho cnt es (fun k b r => digP h fs bia rho cnt es b (3 * k + r)) (fun k b r => rfl)))
theorem recB_eq {q h rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0) :
    ∀ (cfg : Pilot.SegP.Cfg) (off : ℕ), cfgOkQ q cfg = true → cfgSorted cfg = true →
      Pilot.SegQ.recB h rho (YwQ q 128 h cnt) off cfg = Pilot.SegP.recP h rho (YwQ q 128 h cnt) off cfg
  | [], _, _, _ => rfl
  | (hs, w, fs, mode, bia, es) :: rest, off, hok, hsrt => by
    simp only [cfgOkQ, List.all_cons, Bool.and_eq_true] at hok
    simp only [cfgSorted, List.all_cons, Bool.and_eq_true] at hsrt
    simp only [Pilot.SegQ.recB, Pilot.SegP.recP]
    rw [passB_part h3 hrho hq hc h64 hlast hok.1 hsrt.1, recB_eq h3 hrho hq hc h64 hlast rest _ hok.2 hsrt.2]
theorem evens16 (N : ℕ) (g : ℕ → ℕ) (hg : ∀ i, g i < 256) :
    packed 8 (N * 2) g &&& (ones 16 N * 255) = packed 16 N (fun t => g (2 * t)) := by
  have e1 : packed 8 (N * 2) g = packed 16 N (fun t => packed 8 2 (fun r => g (2 * t + r))) := by
    have e := packed_blocks 8 2 (by norm_num) (fun t r => g (2 * t + r)) N
    refine Eq.trans ?_ e.symm
    apply pack_congr
    intro u _
    show g u = g (2 * (u / 2) + Nat.mod u 2)
    rw [show 2 * (u / 2) + Nat.mod u 2 = u from (Nat.add_comm _ _).trans (nmod_add_div u 2)]
  have hfit : Fits 16 N (fun t => packed 8 2 (fun r => g (2 * t + r))) := fun t _ =>
    lt_of_lt_of_le (packed_lt 8 2 _ (fun r _ => lt_of_lt_of_le (hg _) (by norm_num))) (by norm_num)
  rw [e1, packed_and_const (c := 255) (by norm_num) _ hfit (by norm_num)]
  apply pack_congr
  intro t _
  have e2 : packed 8 2 (fun r => g (2 * t + r)) = g (2 * t) + 2^8 * g (2 * t + 1) := by
    simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, pow_zero, pow_one,
      Nat.mul_one, Nat.zero_add]
    ring
  show packed 8 2 (fun r => g (2 * t + r)) &&& 255 = g (2 * t)
  rw [e2, ← lowMask8, and_lowMask, nmod_add_mul, nmod_of_lt (lt_of_lt_of_le (hg _) (by norm_num))]
theorem shr8B (M : ℕ) (g : ℕ → ℕ) (hg0 : g 0 < 256) :
    packed 8 (M + 1) g >>> 8 = packed 8 (M + 1) (fun i => if i < M then g (i + 1) else 0) := by
  rw [packed_cons 8 M g, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 8),
    Nat.div_eq_of_lt (lt_of_lt_of_le hg0 (by norm_num)), Nat.zero_add, packed_extend 8 M 1]
theorem odds16 (N : ℕ) (g : ℕ → ℕ) (hg : ∀ i, g i < 256) (hN : 1 ≤ N) :
    (packed 8 (N * 2) g >>> 8) &&& (ones 16 N * 255) = packed 16 N (fun t => g (2 * t + 1)) := by
  have hg' : ∀ i, (if i < N * 2 - 1 then g (i + 1) else 0) < 256 := fun i => by
    split_ifs
    · exact hg _
    · norm_num
  have e : N * 2 = N * 2 - 1 + 1 := by omega
  rw [e, shr8B (N * 2 - 1) g (hg 0), ← e, evens16 N (fun i => if i < N * 2 - 1 then g (i + 1) else 0) hg']
  apply pack_congr
  intro t ht
  show (if 2 * t < N * 2 - 1 then g (2 * t + 1) else 0) = g (2 * t + 1)
  rw [if_pos (by omega)]
theorem eo_row {h : ℕ} (h3 : 3 ≤ h) (f : ℕ → ℕ) (hf : ∀ i, f i < 256) :
    (packed 8 (2^h) f &&& (ones 16 (2^(h-1)) * 255)) +
        (((packed 8 (2^h) f >>> 8) &&& (ones 16 (2^(h-1)) * 255)) <<< (8 * 2^h)) =
      packed 16 (2^(h-1)) (fun t => f (2 * t)) + packed 16 (2^(h-1)) (fun t => f (2 * t + 1)) * 2^(8 * 2^h) := by
  obtain ⟨hN, h4⟩ := pow_half h3
  have e : packed 8 (2^h) f = packed 8 (2^(h-1) * 2) f := by
    rw [hN, Nat.mul_comm]
  rw [e, evens16 (2^(h-1)) f hf, odds16 (2^(h-1)) f hf (by omega), Nat.shiftLeft_eq]
theorem eoB_eq {q h : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256) :
    ∀ us : List ℕ, (∀ a ∈ us, a < q) →
      Pilot.SegQ.eoB h (YwQ q 128 h cnt) us =
        packed 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t))).sum) +
          packed 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t + 1))).sum) * 2^(8 * 2^h)
  | [], _ => by simp [Pilot.SegQ.eoB, packed, word]
  | a :: rest, hus => by
    have ih := eoB_eq h3 hq hc rest (fun b hb => hus b (List.mem_cons_of_mem _ hb))
    simp only [Pilot.SegQ.eoB, HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft]
    rw [rowP_eq h3 hq (hus a List.mem_cons_self) cnt hc, eo_row h3 (cnt a) (fun i => hc a i), ih]
    have e1 : packed 16 (2^(h-1)) (fun t => ((a :: rest).map (fun b => cnt b (2 * t))).sum) =
        packed 16 (2^(h-1)) (fun t => cnt a (2 * t)) +
          packed 16 (2^(h-1)) (fun t => (rest.map (fun b => cnt b (2 * t))).sum) := by
      rw [pack_add]
      apply pack_congr
      intro t _
      simp only [List.map_cons, List.sum_cons]
    have e2 : packed 16 (2^(h-1)) (fun t => ((a :: rest).map (fun b => cnt b (2 * t + 1))).sum) =
        packed 16 (2^(h-1)) (fun t => cnt a (2 * t + 1)) +
          packed 16 (2^(h-1)) (fun t => (rest.map (fun b => cnt b (2 * t + 1))).sum) := by
      rw [pack_add]
      apply pack_congr
      intro t _
      simp only [List.map_cons, List.sum_cons]
    rw [e1, e2]
    ring
theorem tslB_eq {q h ft : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (hft : 8 ≤ ft) (us : List ℕ) (hus : ∀ a ∈ us, a < q) (hb : ∀ a ∈ us, ∀ i < 2^h, cnt a i ≤ 127)
    (h16 : us.length * 127 < 2^16) :
    Pilot.SegQ.tslB h ft us (YwQ q 128 h cnt) = tslW h ft us cnt := by
  obtain ⟨hN, h4⟩ := pow_half h3
  have hfitE : Fits 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t))).sum) := fun t ht =>
    lt_of_le_of_lt (sum_le_len _ (fun a ha => hb a ha (2 * t) (by omega))) h16
  have hfitO : Fits 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t + 1))).sum) := fun t ht =>
    lt_of_le_of_lt (sum_le_len _ (fun a ha => hb a ha (2 * t + 1) (by omega))) h16
  have hA : packed 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t))).sum) < 2^(8 * 2^h) := by
    have h1 := packed_lt 16 (2^(h-1)) _ hfitE
    rwa [show 16 * 2^(h-1) = 8 * 2^h by omega] at h1
  have e3 : ∀ t, (us.map (fun a => cnt a (2 * t))).sum + (us.map (fun a => cnt a (2 * t + 1))).sum * 2^ft =
      packed ft 2 (fun r => (us.map (fun a => cnt a (2 * t + r))).sum) := fun t => by
    simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, pow_zero, pow_one,
      Nat.mul_one, Nat.zero_add]
  have e4 : 2^h = 2^(h-1) * 2 := by
    rw [hN, Nat.mul_comm]
  unfold Pilot.SegQ.tslB
  simp only [HistSegRec.natStrict_link, strict_eq, HistSegRec.lowMask_link, HistSegRec.spreadRows_link,
    Nat.one_shiftLeft]
  rw [eoB_eq h3 hq hc us hus, and_lowMask, nmod_add_mul_right, nmod_of_lt hA, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add,
    Swar.spreadRows_eq (n := 16) (Q := 2 * ft) (by norm_num) (by omega) (h - 1) _ hfitE,
    Swar.spreadRows_eq (n := 16) (Q := 2 * ft) (by norm_num) (by omega) (h - 1) _ hfitO,
    Nat.shiftLeft_eq, pack_scale, pack_add]
  unfold tslW
  calc packed (2 * ft) (2^(h-1)) (fun i => (us.map (fun a => cnt a (2 * i))).sum +
          (us.map (fun a => cnt a (2 * i + 1))).sum * 2^ft)
      = packed (ft * 2) (2^(h-1)) (fun t => packed ft 2 (fun r => (us.map (fun a => cnt a (2 * t + r))).sum)) := by
        rw [Nat.mul_comm 2 ft]
        exact pack_congr _ _ (fun t _ => e3 t)
    _ = packed ft (2^(h-1) * 2) (fun u => (us.map (fun a => cnt a (2 * (u / 2) + Nat.mod u 2))).sum) :=
        packed_blocks ft 2 (by norm_num) (fun t r => (us.map (fun a => cnt a (2 * t + r))).sum) (2^(h-1))
    _ = packed ft (2^h) (fun i => (us.map (fun a => cnt a i)).sum) := by
        rw [← e4]
        apply pack_congr
        intro u _
        rw [show 2 * (u / 2) + Nat.mod u 2 = u from (Nat.add_comm _ _).trans (nmod_add_div u 2)]
theorem segRecB_eq_of {q s cap a0 ft : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hb : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true) :
    Pilot.SegQ.segRecB q s cap a0 ft us cfg h hu cmin j0 =
      Pilot.SegQ.recB h (Nat.mod (j0 - 3 * a0) 3) (Hist.batchR q 128 s h hu cmin j0 cap).2 0 cfg +
        (Pilot.SegQ.tslB h ft us (Hist.batchR q 128 s h hu cmin j0 cap).2 <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg)) +
        2^(Pilot.SegP.nl h * Pilot.SegP.cfgW cfg + 2^h * ft) := by
  simp only [Pilot.SegQ.segRecB, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecUB_eq_of {q s cap a0 ft w fs : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hb : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0) = true) :
    Pilot.SegQ.segRecUB q s cap a0 ft w fs us h hu cmin j0 =
      Pilot.SegP.recU h w fs (Nat.mod (j0 - 3 * a0) 3) (Hist.batchR q 128 s h hu cmin j0 cap).2 0 us +
        (Pilot.SegQ.tslB h ft us (Hist.batchR q 128 s h hu cmin j0 cap).2 <<< (Pilot.SegP.nl h * w * us.length)) +
        2^(Pilot.SegP.nl h * w * us.length + 2^h * ft) := by
  simp only [Pilot.SegQ.segRecUB, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecB_eq {q R s cap a0 ft h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hcfg : cfgOkQ q cfg = true) (hsrt : cfgSorted cfg = true) (hT : tOkQ q ft us = true)
    (hT16 : us.length * 127 < 2^16) :
    Pilot.SegQ.segRecB q s cap a0 ft us cfg h hu cmin j0 = Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 := by
  cases hbo : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · simp only [Pilot.SegQ.segRecB, Pilot.SegP.segRecP, HistSegRec.batchR_link, HistSegRec.pre_link, hbo,
      cond_false]
  · cases hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0)
    · simp only [Pilot.SegQ.segRecB, Pilot.SegP.segRecP, HistSegRec.batchR_link, HistSegRec.pre_link, hbo,
        cond_true, HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, cond_false]
    · rw [segRecB_eq_of hbo hm, segRecP_eq_of hbo hm]
      have hb2 := hbo
      simp only [Bool.and_eq_true] at hb2
      have h1 : (Hist.batchR q 128 s h hu cmin j0 cap).1 = true := hb2.1.1
      have hpre : Hist.pre q 128 hu cmin cap = true := hb2.1.2
      have hq128 : q ≤ 128 := pre_q hpre
      have hcs : (Hist.compactStage q s h hu cmin j0 cap).1 = true := by
        rw [← HistData.batchR_fst q 128]
        exact h1
      obtain ⟨hY, hc⟩ := BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
      have hm' : YwQ q 128 h (bcnt q R cap h j0) &&& (ones 8 (128 * 2^h) * 192) = 0 := by
        rw [← hY]
        exact beq_iff_eq.mp hm
      have h64 := mask_small h3 hq128 _ hc hm'
      have hrho : Nat.mod (j0 - 3 * a0) 3 ≤ 2 := by
        have := nmod_lt (j0 - 3 * a0) (show 0 < 3 by norm_num)
        omega
      obtain ⟨hft, hus, _⟩ := tOk_dec hT
      rw [hY, recB_eq h3 hrho hq128 hc h64 (fun a => SegPBatch.bcnt_last q R cap h j0 a) cfg 0 hcfg hsrt,
        tslB_eq h3 hq128 hc hft us hus (fun a ha i hi => by
          have := h64 a (hus a ha) i hi
          omega) hT16,
        tsl_eq h3 hq128 hc hft us hus]
theorem segRecUB_eq {q R s cap a0 ft w fs h hu cmin j0 : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hU : uOkQ q w fs ft us = true) (hT16 : us.length * 127 < 2^16) :
    Pilot.SegQ.segRecUB q s cap a0 ft w fs us h hu cmin j0 = Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 := by
  cases hbo : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · simp only [Pilot.SegQ.segRecUB, Pilot.SegP.segRecU, HistSegRec.batchR_link, HistSegRec.pre_link, hbo,
      cond_false]
  · cases hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0)
    · simp only [Pilot.SegQ.segRecUB, Pilot.SegP.segRecU, HistSegRec.batchR_link, HistSegRec.pre_link, hbo,
        cond_true, HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, cond_false]
    · rw [segRecUB_eq_of hbo hm, segRecU_eq_of hbo hm]
      have hb2 := hbo
      simp only [Bool.and_eq_true] at hb2
      have h1 : (Hist.batchR q 128 s h hu cmin j0 cap).1 = true := hb2.1.1
      have hpre : Hist.pre q 128 hu cmin cap = true := hb2.1.2
      have hq128 : q ≤ 128 := pre_q hpre
      have hcs : (Hist.compactStage q s h hu cmin j0 cap).1 = true := by
        rw [← HistData.batchR_fst q 128]
        exact h1
      obtain ⟨hY, hc⟩ := BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
      have hm' : YwQ q 128 h (bcnt q R cap h j0) &&& (ones 8 (128 * 2^h) * 128) = 0 := by
        rw [← hY]
        exact beq_iff_eq.mp hm
      have h128 := mask_smallU h3 hq128 _ hc hm'
      obtain ⟨_, _, hft, hus, _⟩ := uOk_dec hU
      rw [hY, tslB_eq h3 hq128 hc hft us hus (fun a ha i hi => by
          have := h128 a (hus a ha) i hi
          omega) hT16,
        tsl_eq h3 hq128 hc hft us hus]
end CutSound.SegQB
end
section
noncomputable section
namespace CutSound.S1G95
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q95.sg) := Pilot.S95.s31 ++ Pilot.S95.s32
theorem ok : segs.all (fun x => Pilot.Q95.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ Pilot.S95.ok31 Pilot.S95.ok32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q95.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S95.l31 ++ Pilot.S95.l32 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S95.l31 Pilot.S95.l32 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q95.okS x.1 (@sgOf Pilot.Q95.sg x) = true :=
  segbox_flags (sg := Pilot.Q95.sg) (okS := Pilot.Q95.okS) segs ok
theorem cover : Edge.Covers 67200 1 (Edge.unit Pilot.Q95.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 67200 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 67200 by norm_num)
    (show (1 : ℝ) / 67200 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q95.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 67200) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 67200) ≤ ((Pilot.Q95.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q95.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 95 / 2 * 2 + 1 = 95 := by norm_num
theorem hq3 : 3 ≤ 95 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 95).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 10, 7, 6, 4], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 10, 7, 6, 4], (HEdge.mhi Pilot.Q95.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q95.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 10, 7, 6, 4])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q95.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q95.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q95.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def cfgOk : cfgOkQ 95 Pilot.Q95.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def tOk : tOkQ 95 27 Pilot.Q95.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def srt : CutSound.SegQB.cfgSorted Pilot.Q95.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q95.us.length * 127 < 2^16 := by decide +kernel
theorem okP {x : Pilot.SegBox Pilot.Q95.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 27 1971 x.1 (Pilot.SegP.segRecP 95 Pilot.Q95.seed 1000000001 84250 27 Pilot.Q95.us Pilot.Q95.cfg x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q95.okS sgOf Pilot.Q95.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at h
  exact h
theorem part {x : Pilot.SegBox Pilot.Q95.sg} (hx : x ∈ segs) {pfx sfx : Pilot.SegP.Cfg} {hs w fs mode bia : ℕ}
    {es : List (ℕ × ℕ × Bool)} (hsplit : Pilot.Q95.cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * (hs * w)) =
      partW x.1 hs w fs bia (Nat.mod (x.2.2.2.1 - 3 * 84250) 3) (bcnt 95 67200 1000000001 x.1 x.2.2.2.1) es := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q95.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_part cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx) hsplit
theorem tslice {x : Pilot.SegBox Pilot.Q95.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ Pilot.Q95.cfg)) &&& Pilot.lowMask ((1 <<< x.1) * 27) =
      tslW x.1 27 Pilot.Q95.us (bcnt 95 67200 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q95.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx)
end CutSound.S1G95
end
end
section
noncomputable section
namespace CutSound.PWordQ95
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig95 : contig (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1) 252752 S1G95.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end95 : endJ (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) 252752 S1G95.segs = 1392604 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len95 : S1G95.segs.length ≤ 2 ^ 20 := by
  decide +kernel
def nthD {β : Type*} : List β → ℕ → β → β
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: r, i + 1, d => nthD r i d
theorem split_at {β : Type*} (d : β) : ∀ (l : List β) (i : ℕ), i < l.length →
    l = l.take i ++ nthD l i d :: l.drop (i + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: r, i + 1, h => by
    have ih := split_at d r i (Nat.lt_of_succ_lt_succ h)
    show a :: r = a :: (r.take i ++ nthD r i d :: r.drop (i + 1))
    rw [← ih]
def dX : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool) := (0, 0, 0, 0, 0, [])
def Xq (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool) := nthD Pilot.Q95.cfg i dX
def esq (i : ℕ) : List (ℕ × ℕ × Bool) := (Xq i).2.2.2.2.2
theorem fine95 {i hs w fs mode bia pre : ℕ} (hi : i < 8) (hXi : Xq i = (hs, w, fs, mode, bia, esq i))
    (hpre : cfgWQ (Pilot.Q95.cfg.take i) = pre) :
    Pilot.WordsP.catS (2 * hs * w) 20 (Pilot.WordsP.leavesH 84250 pre hs w 252752
        (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32)) =
      packed (2 * hs * w) 379952
        (winLane (digF fs bia (fcntQ 95 67200 1000000001) (esq i)) 252752 1392604 84250 w hs fs) *
        2 ^ (hs * w) := by
  have hlen : Pilot.Q95.cfg.length = 8 := rfl
  have hsp : Pilot.Q95.cfg =
      Pilot.Q95.cfg.take i ++ (hs, w, fs, mode, bia, esq i) :: Pilot.Q95.cfg.drop (i + 1) := by
    rw [← hXi]
    exact split_at dX Pilot.Q95.cfg i (by rw [hlen]; exact hi)
  have hall : ∀ X ∈ Pilot.Q95.cfg, SegPSem.partOk 95 X = true := List.all_eq_true.mp S1G95.cfgOk
  have hX : SegPSem.partOk 95 (hs, w, fs, mode, bia, esq i) = true :=
    hall _ (by rw [hsp]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
  have hP : ∀ x ∈ S1G95.segs,
      SegOK 95 67200 1000000001 84250 pre hs w fs bia (esq i) x.1 x.2.2.2.1 x.2.2.2.2.val := by
    intro x hx
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G95.elem hx
    refine ⟨by omega, bcnt64 S1G95.cover hj ⟨hb1, hb2⟩ h3 h17 S1G95.hodd S1G95.hq3 S1G95.hqL S1G95.hcap
      (S1G95.okP hx), ?_⟩
    rw [← hpre]
    exact S1G95.part hx hsp
  have H := fine_word (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) (S := 379952) (K := 20) hX S1G95.segs 252752 contig95 hP (by norm_num)
    (by rw [end95]; norm_num) len95
  rw [end95] at H
  rw [S1G95.hl, S1G95.lval]
  exact H
theorem fine95L {i hs w fs mode bia pre L H : ℕ} (hi : i < 8) (hXi : Xq i = (hs, w, fs, mode, bia, esq i))
    (hpre : cfgWQ (Pilot.Q95.cfg.take i) = pre) (hL : 2 * hs * w = L) (hH : hs * w = H) :
    Pilot.WordsP.catS L 20 (Pilot.WordsP.leavesH 84250 pre hs w 252752
        (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32)) =
      packed L 379952
        (winLane (digF fs bia (fcntQ 95 67200 1000000001) (esq i)) 252752 1392604 84250 w hs fs) * 2 ^ H := by
  subst hL hH
  exact fine95 hi hXi hpre
end CutSound.PWordQ95
end
end
section
noncomputable section
namespace CutSound.PWordT95
open Finset CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PArr CutSound.PWordT
theorem lo95w : Edge.edgeOk Pilot.Q95.seed 252752 43 = true := by
  decide +kernel
theorem hi95w : Edge.edgeOk Pilot.Q95.seed 1392604 1000007973 = true := by
  decide +kernel
theorem mx95w : Edge.edgeOk Pilot.Q95.seed 951014 1400016 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 22400) 252752 ≤ 43 := by
  rw [show (3:ℕ) * 22400 = 67200 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G95.cover (by norm_num) lo95w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 22400) 1392604 := by
  rw [show (3:ℕ) * 22400 = 67200 by norm_num, ← Edge.edgeOk_sound S1G95.cover (by norm_num) hi95w]
  decide
theorem e_mx : 1400016 = Edge.ideal (3 * 22400) (3 * (84250 + 232754) + 2) := by
  rw [show (3:ℕ) * 22400 = 67200 by norm_num, show 3 * (84250 + 232754) + 2 = 951014 by norm_num]
  exact Edge.edgeOk_sound S1G95.cover (by norm_num) mx95w
theorem cov95t : OrdQD.Cov 22400 Node.cap 84250 379952 :=
  S1CntQ.cov_of_edges (by norm_num) (le_trans (ideal_mono (by norm_num)) e_lo)
    (le_trans e_hi (ideal_mono (by norm_num)))
theorem perm95 : ((List.range Pilot.LinT.t95.nc).map
    (fun x => S1DigQ.rowI 95 (Pilot.LinT.t95.res.getD x 0))).Perm Pilot.Q95.us := by
  decide +kernel
theorem segT95 : ∀ x ∈ S1G95.segs,
    SegTOK 95 67200 1000000001 1971 27 Pilot.Q95.us x.1 x.2.2.2.1 x.2.2.2.2.val := by
  intro x hx
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G95.elem hx
  have hw : cfgWQ Pilot.Q95.cfg = 1971 := by decide
  have ht := S1G95.tslice hx
  rw [hw] at ht
  exact ⟨bcnt64 S1G95.cover hj ⟨hb1, hb2⟩ h3 h17 S1G95.hodd S1G95.hq3 S1G95.hqL S1G95.hcap (S1G95.okP hx), ht⟩
theorem fT95 : Pilot.WordsP.catS 27 20 (Pilot.WordsP.leavesT 84250 1971 27 252752
    (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32)) =
    packed 27 (3 * 379952) (winF (dT 95 67200 1000000001 Pilot.Q95.us) 252752 1392604 84250) := by
  have H := fineT_word (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) (a0 := 84250) (lw := 1971) (ft := 27) (N := 3 * 379952) (K := 20) S1G95.segs 252752
    PWordQ95.contig95 segT95 (by norm_num) (by rw [PWordQ95.end95]; norm_num) PWordQ95.len95
  rw [PWordQ95.end95] at H
  rw [S1G95.hl, S1G95.lval]
  exact H
theorem fit95 : Fits 27 (3 * 379952) (winF (dT 95 67200 1000000001 Pilot.Q95.us) 252752 1392604 84250) := by
  have hT := SegPSem.tOk_dec S1G95.tOk
  intro p _
  unfold winF
  split_ifs with hw
  · have h2 : 3 * 84250 + p < endJ (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) 252752 S1G95.segs := by
      rw [PWordQ95.end95]
      exact hw.2
    exact winT_fit (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val)
      hT.2.1 hT.2.2 S1G95.segs 252752 PWordQ95.contig95 segT95 _ hw.1 h2
  · exact Nat.two_pow_pos _
theorem tins95 {FT : ℕ} (hFT : FT = Pilot.WordsP.catS 27 20 (Pilot.WordsP.leavesT 84250 1971 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (S : LinkG.Slot (ZMod 95)ˣ 9) :
    S1I.TIns 9 81 (DomQ.gQ S 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap))
      (Pilot.Words9.kind 27 379952 232754 0 FT) (Pilot.Words9.kind 27 379952 232754 1 FT)
      (Pilot.Words9.kind 27 379952 232754 2 FT) (Pilot.Words9.kind 27 379952 232754 3 FT)
      (Pilot.Words9.kind 27 379952 232754 4 FT) := by
  have hloM : Edge.ideal (3 * 22400) (3 * (84250 + 232754)) ≤ 1400016 :=
    le_trans (ideal_mono (by norm_num)) (le_of_eq e_mx.symm)
  have hhiM : 1400016 ≤ Edge.ideal (3 * 22400) (3 * (84250 + 232754) + 2) := le_of_eq e_mx
  refine tins_gQ S (TPa (ClassQ.kq 95) 22400 Node.cap) (by norm_num) (by norm_num) (hFT.trans fT95) fit95
    (by norm_num)
    (by norm_num) ?_ (fun r i hi => tpa_out cov95t r hi) (tot_p0 (ClassQ.kq 95) 22400 Node.cap)
    (tot_wc (ClassQ.kq 95) 22400 Node.cap) (tot_r1 (ClassQ.kq 95) 22400 Node.cap)
    (tot_fk1 (ClassQ.kq 95) 22400 1400016 Node.cap) (tot_amc (ClassQ.kq 95) (by norm_num) hloM hhiM)
  intro r hr l _
  exact (tpa_win (R := 22400) (B := Node.cap) (Rf := 67200) (capf := 1000000001) (lo := 252752)
    (hi := 1392604) (a0 := 84250) LinQG95.res perm95 LinQG95.dvd (by decide) (by norm_num) (by decide)
    (by norm_num) (by decide) (by norm_num) e_lo e_hi hr l).symm
end CutSound.PWordT95
end
end
section
noncomputable section
namespace CutSound.LanePlan
open CutSound.Layout LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT OrdQD
def aLev (h : ℕ) (p q : ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) : PLev :=
  let r2 : ℕ → ℕ → ℤ := fun l s => rmul h n0 nw 1 0 p T.P0re T.P0im T.Wre T.Wim l s +
    rmul h nr (1 + nr) 1 0 p T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  let i2 : ℕ → ℕ → ℤ := fun l s => rmul h n0 nw 0 1 q T.P0re T.P0im T.Wre T.Wim l s +
    rmul h nr (1 + nr) 0 1 q T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  let r4 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 m.m4 1 0 p r2 i2 r2 i2 l s
  let i4 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 m.m4 0 1 q r2 i2 r2 i2 l s
  let r5 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 (1 + na) 1 0 p r4 i4 (lsh T.Are) (lsh T.Aim) l s
  let i5 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 (1 + na) 0 1 q r4 i4 (lsh T.Are) (lsh T.Aim) l s
  { r2 := r2
    r3 := fun l s => rmul h m.m2 nm 1 0 p r2 i2 T.Amre T.Amim l s
    r4 := r4
    r5 := r5
    r6 := fun l s => rmul h m.m6 m.m6 1 0 p r4 i4 r2 i2 l s
    r7 := fun l s => rmul h m.m7 m.m7 1 0 p r5 i5 r2 i2 l s
    i2 := i2
    i3 := fun l s => rmul h m.m2 nm 0 1 q r2 i2 T.Amre T.Amim l s
    i4 := i4
    i5 := i5
    i6 := fun l s => rmul h m.m6 m.m6 0 1 q r4 i4 r2 i2 l s
    i7 := fun l s => rmul h m.m7 m.m7 0 1 q r5 i5 r2 i2 l s }
theorem aLev_achain (h : ℕ) (p q : ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) :
    AChain h p q n0 nw nr na nm m T (aLev h p q n0 nw nr na nm m T) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
def qOf (k : ℕ) : ℤ := if k = 3 then -1 else 0
theorem qOf_of_one {k : ℕ} (hk : k = 1) : qOf k = 0 := by
  subst hk
  rfl
theorem qOf_of_three {k : ℕ} (hk : k = 3) : qOf k = -1 := by
  subst hk
  rfl
def pPlan (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) (j : ℕ) : PIn :=
  ⟨T j, aLev h (-1) (qOf (kd.getD j 0)) n0 nw nr na nm m (T j)⟩
theorem pPlan_T (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) (j : ℕ) :
    (pPlan h kd n0 nw nr na nm m T j).T = T j := rfl
theorem pPlan_ag (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) {j : ℕ}
    (hk : kd.getD j 0 = 1) :
    AChain h (-1) 0 n0 nw nr na nm m (pPlan h kd n0 nw nr na nm m T j).T (pPlan h kd n0 nw nr na nm m T j).X := by
  have e : pPlan h kd n0 nw nr na nm m T j = ⟨T j, aLev h (-1) 0 n0 nw nr na nm m (T j)⟩ := by
    unfold pPlan
    rw [qOf_of_one hk]
  rw [e]
  exact aLev_achain h (-1) 0 n0 nw nr na nm m (T j)
theorem pPlan_ae (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) {j : ℕ}
    (hk : kd.getD j 0 = 3) :
    AChain h (-1) (-1) n0 nw nr na nm m (pPlan h kd n0 nw nr na nm m T j).T
      (pPlan h kd n0 nw nr na nm m T j).X := by
  have e : pPlan h kd n0 nw nr na nm m T j = ⟨T j, aLev h (-1) (-1) n0 nw nr na nm m (T j)⟩ := by
    unfold pPlan
    rw [qOf_of_three hk]
  rw [e]
  exact aLev_achain h (-1) (-1) n0 nw nr na nm m (T j)
def pPlanQ (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (hR : resB t q = true)
    (hM : mulB t q h kd = true) (R M B a0 n : ℕ) (m : ChainG.Len) : ℕ → PIn :=
  pPlan h kd n (n + 1) n n (n + 1) m (fun j => ctQ (slotQ t q h kd hR hM) (chq t j) (chq t (j + 1)) a0
    (P0c (kq q) R B) (Wc (kq q) R B) (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B))
section Tab
variable {q : ℕ} [NeZero q]
theorem laneTabC {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} (hq : q ∣ LogShort.wheel)
    (hR : resB t q = true) (hM : mulB t q h kd = true) (hK : kdB kd t.J = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk n m k)
      (fun j => compX h kd (fun j => irQ (slotQ t q h kd hR hM) (chq t j) a0 n (P0c (kq q) R B) (Wc (kq q) R B)
        (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B)) (pPlanQ t q h kd hR hM R M B a0 n m) m j k) :=
  LaneQD.laneTabD (IP := pPlanQ t q h kd hR hM R M B a0 n m) hq hR hM hK hF hR0 hlo hhi (fun _ _ _ => rfl)
    (fun _ _ hk => pPlan_ag h kd n (n + 1) n n (n + 1) m _ hk)
    (fun _ _ hk => pPlan_ae h kd n (n + 1) n n (n + 1) m _ hk) ha0 o3 o4 o5 o6 o75 x hk1 hk7
end Tab
end CutSound.LanePlan
end
end
