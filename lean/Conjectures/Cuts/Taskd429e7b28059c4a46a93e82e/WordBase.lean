import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.K11 (Apache-2.0).
-/

open CutSound
section
noncomputable section
namespace PrimeAP.PWordKind
open CutSound.Word CutSound.PWordSeg
theorem nS {α : Type} (x : ℕ) (f : ℕ → α) : Pilot.natStrict x f = f x := by
  unfold Pilot.natStrict
  by_cases h : x = 0
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]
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
    rw [ite_eq_left hl]
  · intro l hl _
    show B ^ h * Signed.gword B h (fun s => if l < m then a l s else 0) = 0
    have hn : ¬ l < m := by omega
    simp only [ite_eq_right hn]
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
  rfl
theorem kind2_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 2 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA2 (fun r l b => (φ r l b : ℤ))) := by
  rw [kS2, phase_eq φ hhs hw3 hfs (show 1 < 3 by norm_num) hφ, phase_eq φ hhs hw3 hfs (show 2 < 3 by norm_num) hφ,
    Nat.cast_add, dw_cast, dw_cast, ChainC.enc_add]
  rfl
theorem kind3_enc {w hs fs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ : ∀ r l b, φ r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 3 [fw w hs fs S φ] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA3 (fun r l b => (φ r l b : ℤ))) := by
  rw [kS3, kO3, phase_eq φ hhs hw3 hfs (show 0 < 3 by norm_num) hφ,
    phase_eq φ hhs hw3 hfs (show 1 < 3 by norm_num) hφ, phase_eq φ hhs hw3 hfs (show 2 < 3 by norm_num) hφ,
    Nat.cast_add, Nat.cast_add, dw_cast, dw_cast, dw_cast, ChainC.enc_add, ChainC.enc_add]
  rfl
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
  · simp only [ite_eq_left hl]
  · simp only [ite_eq_right hl, hΦ 0 (by omega), hΦ 1 (by omega)]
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
  · rw [ite_eq_left hl, ite_eq_left hl]
    split_ifs <;> first | ring1 | omega
  · rw [ite_eq_right hl, ite_eq_right hl, hΦ 0 (by omega), hΦ 1 (by omega)]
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
  · rw [ite_eq_left (show rt + 1 ≤ r by omega), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (rt + 1 ≤ r) by omega), ite_eq_right h]
theorem slw {w : ℕ} (hw : 0 < w) (hs x : ℕ) :
    (Pilot.ones w hs * x) <<< (hs * w) = packed w hs (fun _ => x) * 2 ^ (hs * w) := by
  rw [Nat.shiftLeft_eq, show Pilot.ones w hs = ones w hs from rfl, constant_eq w hs x hw]
theorem lane_single (W n c V : ℕ) (hc : c < n) :
    packed W n (fun l => if l = c then V else 0) = V * 2 ^ (W * c) := by
  simp only [packed, word]
  rw [Finset.sum_eq_single c]
  · rw [ite_eq_left rfl, ← pow_mul]
  · intro b _ hb
    rw [ite_eq_right hb, Nat.zero_mul]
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
  rfl
theorem sabs_rep {s : Bool} {P N : ℕ} {XP XN : ℤ} (hP : (P : ℤ) = XP) (hN : (N : ℤ) = XN)
    (hV : 1 ≤ Pilot.WordsP.sabs s P N) : ((Pilot.WordsP.sabs s P N : ℕ) : ℤ) = ChainC.sgv s (XP - XN) := by
  unfold Pilot.WordsP.sabs at hV ⊢
  cases s
  · simp only [Bool.cond_false] at hV ⊢
    have hle : P ≤ N := by omega
    rw [Nat.cast_sub hle, hP, hN, ChainC.sgv_false]
    ring
  · simp only [Bool.cond_true] at hV ⊢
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
    rfl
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
  rw [ite_eq_right (by omega)]
theorem c_lt {fs : ℕ} (hfs : 0 < fs) : 1 <<< (fs - 1) < 2 ^ fs := by
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)
end PrimeAP.PWordKind
end
end
end

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.K11 (Apache-2.0).
-/

open CutSound
section
namespace PrimeAP.HistWord
open Finset CutSound.Word CutSound.SwarWord
theorem lowMask_link (k : ℕ) : Pilot.lowMask k = lowMask k := rfl
theorem natStrict_link {α : Type} (x : ℕ) (next : ℕ → α) : Pilot.natStrict x next = next x := by
  unfold Pilot.natStrict
  by_cases h : x = 0
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]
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
theorem kind_packed (f S lm k F : ℕ) (_fp : 0 < f) (hk : k < 5) (hlm : lm ≤ S) (Q : ℕ → ℕ → ℕ)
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
end PrimeAP.HistWord
end
section
noncomputable section
namespace PrimeAP.PWordT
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
  · rw [ite_eq_left hi]
    unfold dT
    have e : (fun a => bcnt q R cap h j0 a i) = fun a => fcntQ q R cap a (j0 + i) := by
      funext a
      unfold bcnt
      rw [ite_eq_left hi]
    rw [e]
  · rw [ite_eq_right hi]
    have e : (fun a => bcnt q R cap h j0 a i) = fun _ => 0 := by
      funext a
      unfold bcnt
      rw [ite_eq_right hi]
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
    · rw [ite_eq_left hi, tsl_lane q R cap h j0 (i - s) us]
      by_cases h2 : i - s < 2^h - 1
      · rw [ite_eq_left h2, ite_eq_left (show j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1) by omega),
          show j0 + (i - s) = 3 * a0 + i by omega]
      · rw [ite_eq_right h2, ite_eq_right (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
    · rw [ite_eq_right hi, ite_eq_right (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
  have c2 : ∀ i, s + 2^h ≤ i → winF (dT q R cap us) j0 (j0 + (2^h - 1)) a0 i = 0 := by
    intro i hi
    unfold winF
    rw [ite_eq_right (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
  have c3 : ∀ i, N ≤ i → winF (dT q R cap us) j0 (j0 + (2^h - 1)) a0 i = 0 := by
    intro i hi
    unfold winF
    rw [ite_eq_right (show ¬ (j0 ≤ 3 * a0 + i ∧ 3 * a0 + i < j0 + (2^h - 1)) by omega)]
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
      rw [ite_eq_right (show ¬ (j ≤ 3 * a0 + p ∧ 3 * a0 + p < j) by omega)]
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
        rw [tsl_lane q R cap (hh x) j (j' - j) us, ite_eq_left hi, show j + (j' - j) = j' by omega]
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
  rw [ite_eq_left (by omega)]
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
  rw [ite_eq_left rfl]
theorem kindL_1 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) :
    HistWord.kindL 1 S lm Q l =
      (if l < S then Q 0 l + 2 * Q 1 l else 0) + 2 * (if 1 ≤ l then Q 2 (l - 1) else 0) := by
  unfold HistWord.kindL
  rw [ite_eq_right (show ¬ ((1:ℕ) = 0) by decide), ite_eq_left rfl]
theorem kindL_2 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) : HistWord.kindL 2 S lm Q l = Q 1 l + Q 2 l := by
  unfold HistWord.kindL
  rw [ite_eq_right (show ¬ ((2:ℕ) = 0) by decide), ite_eq_right (show ¬ ((2:ℕ) = 1) by decide), ite_eq_left rfl]
theorem kindL_3 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) :
    HistWord.kindL 3 S lm Q l = Q 0 l + Q 1 l + Q 2 l := by
  unfold HistWord.kindL
  rw [ite_eq_right (show ¬ ((3:ℕ) = 0) by decide), ite_eq_right (show ¬ ((3:ℕ) = 1) by decide),
    ite_eq_right (show ¬ ((3:ℕ) = 2) by decide), ite_eq_left rfl]
theorem kindL_4 (S lm : ℕ) (Q : ℕ → ℕ → ℕ) (l : ℕ) :
    HistWord.kindL 4 S lm Q l = (if l < S then Q 0 l + Q 1 l else 0) + (if l < lm then Q 2 l else 0) +
      (if lm + 1 ≤ l then Q 2 (l - 1) else 0) := by
  unfold HistWord.kindL
  rw [ite_eq_right (show ¬ ((4:ℕ) = 0) by decide), ite_eq_right (show ¬ ((4:ℕ) = 1) by decide),
    ite_eq_right (show ¬ ((4:ℕ) = 2) by decide), ite_eq_right (show ¬ ((4:ℕ) = 3) by decide)]
theorem kindN_0 (S : ℕ) : HistWord.kindN 0 S = S := by
  unfold HistWord.kindN
  rw [ite_eq_right (show ¬ ((0:ℕ) = 1 ∨ (0:ℕ) = 4) by decide)]
theorem kindN_1 (S : ℕ) : HistWord.kindN 1 S = S + 1 := by
  unfold HistWord.kindN
  rw [ite_eq_left (Or.inl rfl : (1:ℕ) = 1 ∨ (1:ℕ) = 4)]
theorem kindN_2 (S : ℕ) : HistWord.kindN 2 S = S := by
  unfold HistWord.kindN
  rw [ite_eq_right (show ¬ ((2:ℕ) = 1 ∨ (2:ℕ) = 4) by decide)]
theorem kindN_3 (S : ℕ) : HistWord.kindN 3 S = S := by
  unfold HistWord.kindN
  rw [ite_eq_right (show ¬ ((3:ℕ) = 1 ∨ (3:ℕ) = 4) by decide)]
theorem kindN_4 (S : ℕ) : HistWord.kindN 4 S = S + 1 := by
  unfold HistWord.kindN
  rw [ite_eq_left (Or.inr rfl : (4:ℕ) = 1 ∨ (4:ℕ) = 4)]
section Lanes
variable {G : Type*} [CommGroup G] [Fintype G] {h : ℕ}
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
    · rw [ite_eq_left h1, hq 0 (by norm_num) l h1, hq 1 (by norm_num) l h1]
    · rw [ite_eq_right h1, hout 0 (a0 + l) (Or.inr (by omega)), hout 1 (a0 + l) (Or.inr (by omega)), Nat.mul_zero,
        Nat.add_zero]
  have p2 : (if 1 ≤ l then Q 2 (l - 1) else 0) = (if 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
    by_cases h2 : 1 ≤ l
    · rw [ite_eq_left h2, ite_eq_left (show 1 ≤ a0 + l by omega), hq 2 (by norm_num) (l - 1) (by omega),
        show a0 + (l - 1) = a0 + l - 1 by omega]
    · rw [ite_eq_right h2, ite_eq_left (show 1 ≤ a0 + l by omega), hout 2 (a0 + l - 1) (Or.inl (by omega))]
  rw [p01, p2]
theorem laneAm (Q T : ℕ → ℕ → ℕ) {n a0 lm l : ℕ} (hlm : lm ≤ n) (hl : l < n + 1)
    (hq : ∀ r < 3, ∀ l < n, Q r l = T r (a0 + l)) (hout : ∀ r i, (i < a0 ∨ a0 + n ≤ i) → T r i = 0) :
    (if l < n then Q 0 l + Q 1 l else 0) + (if l < lm then Q 2 l else 0) + (if lm + 1 ≤ l then Q 2 (l - 1) else 0) =
      T 0 (a0 + l) + T 1 (a0 + l) + (if a0 + l < a0 + lm then T 2 (a0 + l) else 0) +
        (if a0 + lm + 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
  have p01 : (if l < n then Q 0 l + Q 1 l else 0) = T 0 (a0 + l) + T 1 (a0 + l) := by
    by_cases h1 : l < n
    · rw [ite_eq_left h1, hq 0 (by norm_num) l h1, hq 1 (by norm_num) l h1]
    · rw [ite_eq_right h1, hout 0 (a0 + l) (Or.inr (by omega)), hout 1 (a0 + l) (Or.inr (by omega)), Nat.add_zero]
  have p2 : (if l < lm then Q 2 l else 0) = (if a0 + l < a0 + lm then T 2 (a0 + l) else 0) := by
    by_cases h2 : l < lm
    · rw [ite_eq_left h2, ite_eq_left (show a0 + l < a0 + lm by omega), hq 2 (by norm_num) l (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (show ¬ (a0 + l < a0 + lm) by omega)]
  have p3 : (if lm + 1 ≤ l then Q 2 (l - 1) else 0) =
      (if a0 + lm + 1 ≤ a0 + l then T 2 (a0 + l - 1) else 0) := by
    by_cases h3 : lm + 1 ≤ l
    · rw [ite_eq_left h3, ite_eq_left (show a0 + lm + 1 ≤ a0 + l by omega), hq 2 (by norm_num) (l - 1) (by omega),
        show a0 + (l - 1) = a0 + l - 1 by omega]
    · rw [ite_eq_right h3, ite_eq_right (show ¬ (a0 + lm + 1 ≤ a0 + l) by omega)]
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
end PrimeAP.PWordT
end
end
end

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.K10 and K12 (Apache-2.0).
-/

open CutSound
section
noncomputable section
namespace PrimeAP.PWordG
open CutSound.Word CutSound.SegQ CutSound.PWordSeg PrimeAP.PWordKind

/- Decoding spreads the already packed rows. The old packing routine requires
   a full 32-bit row, but decoding also works when a row has just one slot. -/
def partOk (q : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool) → Bool
  | (hs, w, fs, _, bia, es) =>
    decide (8 ≤ fs) && decide (3 * fs ≤ 32) && decide (3 * fs ≤ w) && decide (0 < hs * w) &&
      es.all (fun e => decide (e.1 < q) && decide (e.2.1 < hs)) && (List.range hs).all (SegPSem.slotOk fs bia es)
theorem partOk_iff {q hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    8 ≤ fs ∧ 3 * fs ≤ 32 ∧ 3 * fs ≤ w ∧ 0 < hs * w ∧ (∀ e ∈ es, e.1 < q ∧ e.2.1 < hs) ∧
      ∀ b, b < hs → SegPSem.slotOk fs bia es b = true := by
  simp only [partOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hX
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hX
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem parts_of_cfgOk {q : ℕ} {cfg : Pilot.SegP.Cfg} (h : SegPSem.cfgOkQ q cfg = true) :
    ∀ X ∈ cfg, partOk q X = true := by
  rintro ⟨hs, w, fs, mode, bia, es⟩ hmem
  have hx := List.all_eq_true.mp h _ hmem
  simp only [partOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := SegPSem.partOk_iff hx
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, by omega⟩, h5⟩, h6⟩

theorem partOk_wide {q hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (h : partOk q (hs, w, fs, mode, bia, es) = true) :
    SegPSem.partOk q (hs, 32, fs, mode, bia, es) = true := by
  simp only [SegPSem.partOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := partOk_iff h
  have hh : 0 < hs := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at h4; omega)
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h2⟩, by omega⟩, h5⟩, h6⟩

theorem partW_lanes' {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    Fits (hs * w) (nlQ h) (segLane h fs bia rho cnt es w hs) := by
  obtain ⟨hfs, _, hfsw, _, hes, hslot⟩ := partOk_iff hX
  have hd : ∀ b < hs, ∀ p, digP h fs bia rho cnt es b p < 2^fs := fun b hb p =>
    SegPSem.digP_lt h64 (fun e he => (hes e he).1) (hslot b hb) (by omega) p
  have hslotw : ∀ k b, b < hs → packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)) < 2^w :=
    fun k b hb => SegPSem.fit3 hfsw _ (fun r _ => hd b hb _)
  intro k _
  have h2 := packed_lt w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)))
    (fun b hb => hslotw k b hb)
  unfold segLane
  rwa [Nat.mul_comm w hs] at h2
theorem leaf_part' {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} (h2 : 2 ≤ h)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    Pilot.Swar.spreadRows (hs * w) (2 * hs * w) (h - 1) (h - 1) (partW h hs w fs bia rho cnt es) <<< (hs * w) =
      packed (2 * hs * w) (nlQ h) (segLane h fs bia rho cnt es w hs) * 2 ^ (hs * w) := by
  obtain ⟨_, _, _, hQ, _, _⟩ := partOk_iff hX
  rw [partW_seg]
  exact PWordLeaf.leaf_eq h2 hQ (partW_lanes' h64 hX)
theorem seg_word' {q R cap h j0 a0 s rho hs w fs mode bia S v pre : ℕ} {es : List (ℕ × ℕ × Bool)}
    (h2 : 2 ≤ h) (hsr : j0 = 3 * a0 + 3 * s + rho) (hrho : rho < 3)
    (hX : partOk q (hs, w, fs, mode, bia, es) = true)
    (h64 : ∀ a < q, ∀ i < 2^h, bcnt q R cap h j0 a i < 64)
    (hpart : (v >>> (Pilot.SegP.nl h * pre)) &&& Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) =
      partW h hs w fs bia rho (bcnt q R cap h j0) es)
    (hS : j0 + (2^h - 1) ≤ 3 * a0 + 3 * S) :
    (Pilot.Swar.spreadRows (hs * w) (2 * hs * w) (h - 1) (h - 1)
        ((v >>> (Pilot.SegP.nl h * pre)) &&& Pilot.lowMask (Pilot.SegP.nl h * (hs * w))) <<< (hs * w)) *
        2 ^ (2 * hs * w * s) =
      packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j0 (j0 + (2^h - 1)) a0 w hs fs) *
        2 ^ (hs * w) := by
  have hcnt : ∀ a i, i < 2^h - 1 → bcnt q R cap h j0 a i = fcntQ q R cap a (j0 + i) := fun a i hi => by
    unfold bcnt
    rw [ite_eq_left hi]
  have hlast : ∀ a, bcnt q R cap h j0 a (2^h - 1) = 0 := fun a => SegPBatch.bcnt_last q R cap h j0 a
  rw [hpart, leaf_part' h2 h64 hX]
  calc packed (2 * hs * w) (nlQ h) (segLane h fs bia rho (bcnt q R cap h j0) es w hs) * 2 ^ (hs * w) *
        2 ^ (2 * hs * w * s)
      = packed (2 * hs * w) (nlQ h) (segLane h fs bia rho (bcnt q R cap h j0) es w hs) *
          2 ^ (2 * hs * w * s) * 2 ^ (hs * w) := Nat.mul_right_comm _ _ _
    _ = packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j0 (j0 + (2^h - 1)) a0 w hs fs) *
          2 ^ (hs * w) := by
      rw [seg_shift (fs := fs) (bia := bia) (w := w) (hs := hs) (2 * hs * w) es hcnt hlast hsr hrho hS]
section Segs
variable {α : Type*}
theorem fine_cval' (hh jj vv : α → ℕ) {q R cap a0 pre hs w fs mode bia S : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, SegOK q R cap a0 pre hs w fs bia es (hh x) (jj x) (vv x)) → 3 * a0 ≤ j →
      endJ hh j sl ≤ 3 * a0 + 3 * S →
      PWordCat.cval (2 * hs * w) (Pilot.WordsP.leavesH a0 pre hs w j (sl.map hh) (sl.map vv)) =
        packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j (endJ hh j sl) a0 w hs fs) *
          2 ^ (hs * w)
  | [], j, _, _, _, _ => by
    have hz : ∀ l, l < S → winLane (digF fs bia (fcntQ q R cap) es) j j a0 w hs fs l = 0 :=
      fun l _ => winLane_zero (fun r _ => by omega)
    show 0 = packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j j a0 w hs fs) * 2 ^ (hs * w)
    rw [packed_zero_of (2 * hs * w) S _ hz, Nat.zero_mul]
  | x :: r, j, hc, hP, ha, hS => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    have hPr : ∀ y ∈ r, SegOK q R cap a0 pre hs w fs bia es (hh y) (jj y) (vv y) :=
      fun y hy => hP y (List.mem_cons_of_mem _ hy)
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at hS
    rw [e2] at hc'
    have hge := endJ_ge hh (j + (2 ^ hh x - 1)) r
    have ih := fine_cval' hh jj vv hX r (j + (2 ^ hh x - 1)) hc' hPr (by omega) hS
    have hmod : Nat.mod (j - 3 * a0) 3 + 3 * ((j - 3 * a0) / 3) = j - 3 * a0 := Nat.mod_add_div _ 3
    have hmlt : Nat.mod (j - 3 * a0) 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [List.map_cons, List.map_cons, leavesH_cons, cval_cons, endJ_cons, e2, ih,
      seg_word' (a0 := a0) (s := (j - 3 * a0) / 3) (S := S) hPx.h2 (by omega) hmlt hX hPx.c64 hPx.part
        (by omega)]
    rw [← Nat.add_mul, pack_add]
    congr 1
    apply pack_congr
    intro l _
    exact winLane_add a0 w hs fs (by omega) hge l
theorem fine_word' (hh jj vv : α → ℕ) {q R cap a0 pre hs w fs mode bia S K : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) (sl : List α) (j : ℕ)
    (hc : contig hh jj j sl = true) (hP : ∀ x ∈ sl, SegOK q R cap a0 pre hs w fs bia es (hh x) (jj x) (vv x))
    (ha : 3 * a0 ≤ j) (hS : endJ hh j sl ≤ 3 * a0 + 3 * S) (hK : sl.length ≤ 2 ^ K) :
    Pilot.WordsP.catS (2 * hs * w) K (Pilot.WordsP.leavesH a0 pre hs w j (sl.map hh) (sl.map vv)) =
      packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j (endJ hh j sl) a0 w hs fs) *
        2 ^ (hs * w) := by
  rw [PWordCat.catS_val (2 * hs * w) K _ (leaves_pw a0 pre hs w hh vv sl j)
    (by rw [leavesH_len a0 pre hs w hh vv sl j]; exact hK)]
  exact fine_cval' hh jj vv hX sl j hc hP ha hS
end Segs

theorem split_getD {β : Type*} (d : β) : ∀ (l : List β) (i : ℕ), i < l.length →
    l = l.take i ++ l.getD i d :: l.drop (i + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: r, i + 1, h => by
    have ih := split_getD d r i (Nat.lt_of_succ_lt_succ h)
    show a :: r = a :: (r.take i ++ r.getD i d :: r.drop (i + 1))
    rw [← ih]
theorem part_of {cfg : S1DigQ.CfgT} {i hs w fs bia : ℕ} (hi : i < cfg.length)
    (h : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = hs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = bia) :
    cfg = cfg.take i ++ (hs, w, fs, (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.1, bia, S1DigQ.ent cfg i) ::
      cfg.drop (i + 1) := by
  obtain ⟨h1, h2, h3, h5⟩ := h
  subst h1 h2 h3 h5
  exact split_getD (β := ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool)) (0, 0, 0, 0, 0, []) cfg i hi
section Fine
variable {α : Type*}
structure FineCtx (hh jj vv : α → ℕ) (q R3 cap a0 lo hi n K : ℕ) (cfg : S1DigQ.CfgT) (segs : List α)
    (hl ls : List ℕ) : Prop where
  cfgOk : ∀ X ∈ cfg, partOk q X = true
  h2 : ∀ x ∈ segs, 2 ≤ hh x
  c64 : ∀ x ∈ segs, ∀ a < q, ∀ i < 2 ^ hh x, bcnt q R3 cap (hh x) (jj x) a i < 64
  part : ∀ x ∈ segs, ∀ (pfx sfx : S1DigQ.CfgT) (hs w fs mode bia : ℕ) (es : List (ℕ × ℕ × Bool)),
    cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx →
    (vv x >>> (Pilot.SegP.nl (hh x) * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl (hh x) * (hs * w)) =
      partW (hh x) hs w fs bia (Nat.mod (jj x - 3 * a0) 3) (bcnt q R3 cap (hh x) (jj x)) es
  hc : contig hh jj lo segs = true
  hend : endJ hh lo segs = hi
  len : segs.length ≤ 2 ^ K
  ha : 3 * a0 ≤ lo
  hS : hi ≤ 3 * a0 + 3 * n
  ehl : hl = segs.map hh
  els : ls = segs.map vv
structure FineT (hh jj vv : α → ℕ) (q R3 cap ft : ℕ) (cfg : S1DigQ.CfgT) (us : List ℕ) (segs : List α) :
    Prop where
  tsl : ∀ x ∈ segs, (vv x >>> (Pilot.SegP.nl (hh x) * cfgWQ cfg)) &&& Pilot.lowMask ((1 <<< hh x) * ft) =
    tslW (hh x) ft us (bcnt q R3 cap (hh x) (jj x))
  tOk : SegPSem.tOkQ q ft us = true
variable {hh jj vv : α → ℕ} {q R3 cap a0 lo hi n K : ℕ} {cfg : S1DigQ.CfgT} {segs : List α} {hl ls : List ℕ}
theorem partOk_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    partOk q (hs, w, fs, mode, bia, es) = true :=
  C.cfgOk _ (by rw [hsp]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
theorem segOK_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx)
    {pre : ℕ} (hpre : cfgWQ pfx = pre) :
    ∀ x ∈ segs, SegOK q R3 cap a0 pre hs w fs bia es (hh x) (jj x) (vv x) := by
  intro x hx
  refine ⟨C.h2 x hx, C.c64 x hx, ?_⟩
  rw [← hpre]
  exact C.part x hx pfx sfx hs w fs mode bia es hsp
theorem fine_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx)
    {pre L : ℕ} (hpre : cfgWQ pfx = pre) (hL : 2 * hs * w = L) :
    Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre hs w lo hl ls) =
      fw w hs fs n (pW (digF fs bia (fcntQ q R3 cap) es) lo hi a0) := by
  subst hL
  rw [C.ehl, C.els]
  have H := fine_word' hh jj vv (S := n) (K := K) (partOk_of C hsp) segs lo C.hc (segOK_of C hsp hpre) C.ha
    (by rw [C.hend]; exact C.hS) C.len
  rw [C.hend] at H
  exact H.trans (fw_win _ _ _ _ _ _ _ _)
theorem segT_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {ft : ℕ} {us : List ℕ}
    (T : FineT hh jj vv q R3 cap ft cfg us segs) :
    ∀ x ∈ segs, PWordT.SegTOK q R3 cap (cfgWQ cfg) ft us (hh x) (jj x) (vv x) :=
  fun x hx => ⟨C.c64 x hx, T.tsl x hx⟩
theorem fineT_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {ft : ℕ} {us : List ℕ}
    (T : FineT hh jj vv q R3 cap ft cfg us segs) {lw : ℕ} (hlw : cfgWQ cfg = lw) :
    Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft lo hl ls) =
      packed ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  subst hlw
  rw [C.ehl, C.els]
  have H := PWordT.fineT_word hh jj vv (a0 := a0) (N := 3 * n) (K := K) segs lo C.hc (segT_of C T) C.ha
    (by rw [C.hend]; exact C.hS) C.len
  rw [C.hend] at H
  exact H
theorem fitT_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {ft : ℕ} {us : List ℕ}
    (T : FineT hh jj vv q R3 cap ft cfg us segs) :
    Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  have hT := SegPSem.tOk_dec T.tOk
  intro p _
  unfold PArr.winF
  split_ifs with hw
  · exact PWordT.winT_fit hh jj vv hT.2.1 hT.2.2 segs lo C.hc (segT_of C T) _ hw.1 (by rw [C.hend]; exact hw.2)
  · exact Nat.two_pow_pos _
end Fine
structure TabCtx (q : ℕ) (t : Pilot.NodesL.Tab) (pm : List (List ℕ)) (ck : List (List (ℕ × ℕ × ℤ)))
    (cfg : S1DigQ.CfgT) : Prop where
  res : ClassQ.resB t q = true
  tabk : S1DigQ.tabB t q ck = true
  cfgk : S1DigQ.cfgB t pm ck cfg = true
  odd : Nat.mod q 2 = 1
structure WinCtx (R M B a0 n lm p0 rt lo hi : ℕ) : Prop where
  R0 : 0 < R
  B1 : 1 ≤ B
  n2 : 2 ≤ n
  lmn : lm ≤ n
  p02 : p0 ≤ 2
  rt2 : rt ≤ 2
  a01 : 1 ≤ a0
  hlo : 3 * a0 + p0 = lo
  hhi : 3 * a0 + 3 * (n - 1) + rt + 1 = hi
  elo : Edge.ideal (3 * R) lo ≤ 43
  ehi : B + 1 ≤ Edge.ideal (3 * R) hi
  emx : M = Edge.ideal (3 * R) (3 * (a0 + lm) + 2)
section Win
variable {R M B a0 n lm p0 rt lo hi : ℕ}
theorem WinCtx.clo (W : WinCtx R M B a0 n lm p0 rt lo hi) : Edge.ideal (3 * R) (3 * a0) ≤ 43 := by
  have e := W.hlo
  exact le_trans (PArr.ideal_mono (by omega)) W.elo
theorem WinCtx.chi (W : WinCtx R M B a0 n lm p0 rt lo hi) : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)) := by
  have e := W.hhi
  have e2 := W.rt2
  have e3 := W.n2
  exact le_trans W.ehi (PArr.ideal_mono (by omega))
theorem WinCtx.mlo (W : WinCtx R M B a0 n lm p0 rt lo hi) : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
  le_trans (PArr.ideal_mono (by omega)) (le_of_eq W.emx.symm)
theorem WinCtx.mhi (W : WinCtx R M B a0 n lm p0 rt lo hi) : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) :=
  le_of_eq W.emx
theorem WinCtx.cov (W : WinCtx R M B a0 n lm p0 rt lo hi) : OrdQD.Cov R B a0 n :=
  S1CntQ.cov_of_edges W.R0 W.clo W.chi
end Win
theorem edges_of {R R3 B M a0 lm lo hi vhi seed : ℕ} (cov : Edge.Covers R3 1 (Edge.unit seed)) (hR3 : 3 * R = R3)
    (lo40 : lo < 2 ^ 40) (hi40 : hi < 2 ^ 40) (mx40 : 3 * (a0 + lm) + 2 < 2 ^ 40)
    (elo : Edge.edgeOk seed lo 43 = true) (ehi : Edge.edgeOk seed hi vhi = true) (hv : B + 1 ≤ vhi)
    (emx : Edge.edgeOk seed (3 * (a0 + lm) + 2) M = true) :
    Edge.ideal (3 * R) lo ≤ 43 ∧ B + 1 ≤ Edge.ideal (3 * R) hi ∧ M = Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := by
  subst hR3
  exact ⟨le_of_eq (Edge.edgeOk_sound cov lo40 elo).symm,
    le_trans hv (le_of_eq (Edge.edgeOk_sound cov hi40 ehi)), Edge.edgeOk_sound cov mx40 emx⟩
end PrimeAP.PWordG
end
end
end

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d.K12 (Apache-2.0).
-/

open CutSound
section
noncomputable section
namespace PrimeAP.Bridge9
open CutSound.ChainU CutSound.ChainUW CutSound.BridgeQ9
theorem chainT_list (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) :
    Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun T _ => T) =
      tList TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am := by
  rw [EngineLink.chainT_eq, ChainT.chainT_eval]
  rfl
theorem tBool_of_cont {TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} (f : List ℕ → List ℕ → Bool)
    (h : Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am f = true)
    (hf : ∀ T D, f T D = true → D.all (fun d => d == 0) = true) :
    S1I.tBool TW B ⟨m2, m3, m4, m5, m6, m7⟩ P0 W R1 A Am = true := by
  rw [EngineLink.chainT_eq, ChainT.chainT_eval] at h
  have hD := hf _ _ h
  unfold S1I.tBool
  rw [ChainT.chainT_eval]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hD ⊢
  exact hD
end PrimeAP.Bridge9
end
end
section
noncomputable section
namespace PrimeAP.Bridge95
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
theorem chainG_cps {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α) :
    Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc k =
      k (Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc (fun F => F)) := by
  simp only [Pilot.ChainH.chainG, ChainUW.natStrict_eq]
theorem chainR_cps {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w : ℕ) (neg : Bool) (P0 Wc R1 R1cT AcT Amc : ℕ)
    (k : List ℕ → α) :
    Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc k =
      k (Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc (fun F => F)) := by
  simp only [Pilot.ChainH.chainR, ChainUW.natStrict_eq]
theorem chainT_cps {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → List ℕ → α) :
    Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am k =
      k (Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun T _ => T))
        (Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun _ D => D)) := by
  simp only [Pilot.ChainH.chainT, ChainUW.natStrict_eq]
theorem cstU_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CU → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => cu)) := by
  simp only [Pilot.ChainH.cstU, ChainUW.natStrict_eq]
theorem cstS_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  rw [cstS_spec, cstS_spec]
theorem lane0_eq (h w : ℕ) (f : ℕ → ℕ) :
    lane2 (2^w) h (fun _ => (0:ℕ)) f = (2^w)^h * word (2^w) h f := by
  unfold lane2
  rw [gword_zero, zero_add]
  rfl
theorem patChk_lane (h w b : ℕ) (hb : b ≤ w) (hw : 0 < w) :
    patChk h w b = (2^w)^h * word (2^w) h (fun _ => 2^w - 2^b) := by
  have h1 : 2^b ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 0 < 2^b := Nat.two_pow_pos b
  have hP : ((2:ℕ)^w)^h = 2^(h*w) := by rw [← pow_mul, Nat.mul_comm w h]
  unfold patChk
  rw [Nat.shiftLeft_eq, lowMask_eq, lowMask_eq, show 2^w - 1 - (2^b - 1) = 2^w - 2^b by omega,
    constant_eq w h _ hw, hP]
  ring
theorem patChk_lt (h w b : ℕ) (hb : b ≤ w) (hw : 0 < w) : patChk h w b < 2^(2*h*w) := by
  have h2 : 0 < 2^b := Nat.two_pow_pos b
  rw [patChk_lane h w b hb hw, ← lane0_eq]
  exact lane2_lt h w _ _ (fun _ _ => Nat.two_pow_pos w) (fun _ _ => by have := Nat.two_pow_pos w; show 2^w - 2^b < 2^w; omega)
theorem gchk_digits (w h n m b : ℕ) (hw : 0 < w) (hh : 0 < h) (hb : b ≤ w) (hnm : n ≤ m) (D : ℕ → ℕ → ℕ)
    (hD : ∀ l < n, ∀ s < h, D l s < 2^w)
    (hchk : enc (2^w) h n D &&& packed (2*h*w) m (fun _ => patChk h w b) = 0) :
    ∀ l < n, ∀ s < h, D l s < 2^b := by
  have hlb : 0 < 2*h*w := Nat.mul_pos (Nat.mul_pos (by norm_num) hh) hw
  have hQ : ((2:ℕ)^w)^(2*h) = 2^(2*h*w) := by rw [← pow_mul, Nat.mul_comm w (2*h)]
  have hP : ((2:ℕ)^w)^h = 2^(h*w) := by rw [← pow_mul, Nat.mul_comm w h]
  have hcl := patChk_lt h w b hb hw
  have hF : Fits (2*h*w) n (fun l => (2^w)^h * word (2^w) h (D l)) := by
    intro l hl
    show (2^w)^h * word (2^w) h (D l) < 2^(2*h*w)
    rw [← lane0_eq]
    exact lane2_lt h w _ _ (fun _ _ => Nat.two_pow_pos w) (fun s hs => hD l hl s hs)
  have he : enc (2^w) h n D = packed (2*h*w) n (fun l => (2^w)^h * word (2^w) h (D l)) := by
    unfold enc
    rw [hQ]
    rfl
  have hel : enc (2^w) h n D < 2^(2*h*w*n) := by
    rw [enc_eq_lword]
    exact lword_lt h w n _ D (fun _ _ _ _ => Nat.two_pow_pos w) hD
  have hm : Nat.mod (packed (2*h*w) m (fun _ => patChk h w b)) (2^(2*h*w*n)) =
      packed (2*h*w) n (fun _ => patChk h w b) := by
    have e := (split_word (2*h*w) n (m - n) (fun _ => patChk h w b) (fun _ _ => hcl)).1
    rw [show n + (m - n) = m by omega] at e
    exact e
  rw [Nat.land_comm, and_mod_of_lt hel, hm, he, word_and hlb _ _ (fun _ _ => hcl) hF] at hchk
  have hfit : Fits (2*h*w) n (fun i => patChk h w b &&& (2^w)^h * word (2^w) h (D i)) :=
    fun i _ => lt_of_le_of_lt Nat.and_le_left hcl
  have hz := (packed_eq_zero_iff (2*h*w) n _ hfit).mp hchk
  intro l hl
  have hl0 : patChk h w b &&& (2^w)^h * word (2^w) h (D l) = 0 := hz l hl
  rw [patChk_lane h w b hb hw, hP] at hl0
  have e1 : ∀ x : ℕ, 2^(h*w) * x = x <<< (h*w) := fun x => by rw [Nat.shiftLeft_eq, Nat.mul_comm x]
  rw [e1, e1, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq, Nat.mul_eq_zero] at hl0
  have hz2 : word (2^w) h (fun _ => 2^w - 2^b) &&& word (2^w) h (D l) = 0 := by
    rcases hl0 with h0 | h0
    · exact h0
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  rw [Nat.land_comm] at hz2
  exact (chk_const_zero_iff hw hb (D l) (fun s hs => hD l hl s hs)).mp hz2
end PrimeAP.Bridge95
end
end
end
