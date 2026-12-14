import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K29
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd77x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K28
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd99
section
noncomputable section
namespace CutSound.PWord2G
open Finset CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PWordKind
theorem dw_add (w hs S : ℕ) (Y1 Y2 : ℕ → ℕ → ℕ) :
    dw w hs S Y1 + dw w hs S Y2 = dw w hs S (fun l b => Y1 l b + Y2 l b) := by
  unfold dw
  rw [← Nat.add_mul, pack_add]
  exact congrArg (fun X => X * 2 ^ (hs * w))
    (pack_congr (2 * hs * w) S (fun l _ => pack_add w hs (Y1 l) (Y2 l)))
theorem ph2 {w hs fs S r : ℕ} (φ1 φ2 : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hr : r < 3) (hφ1 : ∀ r' l b, φ1 r' l b < 2 ^ fs) (hφ2 : ∀ r' l b, φ2 r' l b < 2 ^ fs) :
    Pilot.WordsP.phaseP (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs r (fw w hs fs S φ1) +
      Pilot.WordsP.phaseP (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs r (fw w hs fs S φ2) =
      dw w hs S (fun l b => φ1 r l b + φ2 r l b) := by
  rw [phase_eq φ1 hhs hw3 hfs hr hφ1, phase_eq φ2 hhs hw3 hfs hr hφ2]
  exact dw_add w hs S (φ1 r) (φ2 r)
theorem kP0 {w hs S : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) :
    ((dw w hs S (φ 0) : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) hs S (kA0 (fun r l b => (φ r l b : ℤ))) := by
  rw [dw_cast]
  try rfl
theorem kP2 {w hs S : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) :
    ((dw w hs S (φ 1) + dw w hs S (φ 2) : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA2 (fun r l b => (φ r l b : ℤ))) := by
  rw [Nat.cast_add, dw_cast, dw_cast, ChainC.enc_add]
  try rfl
theorem kP3 {w hs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) :
    ((Pilot.WordsP.kindOf (2 * hs * w) lm 3 (dw w hs S (φ 0)) (dw w hs S (φ 1)) (dw w hs S (φ 2)) : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA3 (fun r l b => (φ r l b : ℤ))) := by
  rw [kO3, Nat.cast_add, Nat.cast_add, dw_cast, dw_cast, dw_cast, ChainC.enc_add, ChainC.enc_add]
  try rfl
theorem kP1 {w hs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hz : ∀ r l b, S ≤ l → φ r l b = 0) :
    ((Pilot.WordsP.kindOf (2 * hs * w) lm 1 (dw w hs S (φ 0)) (dw w hs S (φ 1)) (dw w hs S (φ 2)) : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs (S + 1) (kA1 (fun r l b => (φ r l b : ℤ))) := by
  rw [kO1, Nat.shiftLeft_eq]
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
theorem kP4 {w hs S lm : ℕ} (φ : ℕ → ℕ → ℕ → ℕ) (hY : ∀ l b, φ 2 l b < 2 ^ w)
    (hz : ∀ r l b, S ≤ l → φ r l b = 0) (hlm : lm ≤ S) :
    ((Pilot.WordsP.kindOf (2 * hs * w) lm 4 (dw w hs S (φ 0)) (dw w hs S (φ 1)) (dw w hs S (φ 2)) : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs (S + 1) (kA4 lm (fun r l b => (φ r l b : ℤ))) := by
  rw [kO4, cut_lo (φ 2) hY hlm]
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
theorem kS0_2 (L S msk fs lm F1 F2 : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 0 [F1, F2] =
      Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2 := rfl
theorem kS2_2 (L S msk fs lm F1 F2 : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 2 [F1, F2] =
      (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2) +
        (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2) (fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) fun p2 =>
      p1 + p2) = _
  rw [nS, nS]
theorem kS1_2 (L S msk fs lm F1 F2 : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 1 [F1, F2] = Pilot.WordsP.kindOf L lm 1
      (Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2)
      (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2)
      (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2) (fun p0 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2) fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) fun p2 =>
      Pilot.WordsP.kindOf L lm 1 p0 p1 p2) = _
  rw [nS, nS, nS]
theorem kS3_2 (L S msk fs lm F1 F2 : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 3 [F1, F2] = Pilot.WordsP.kindOf L lm 3
      (Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2)
      (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2)
      (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2) (fun p0 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2) fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) fun p2 =>
      Pilot.WordsP.kindOf L lm 3 p0 p1 p2) = _
  rw [nS, nS, nS]
theorem kS4_2 (L S msk fs lm F1 F2 : ℕ) :
    Pilot.WordsP.kindS L S msk fs lm 4 [F1, F2] = Pilot.WordsP.kindOf L lm 4
      (Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2)
      (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2)
      (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) := by
  show Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 0 F1 + Pilot.WordsP.phaseP L S msk fs 0 F2) (fun p0 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 1 F1 + Pilot.WordsP.phaseP L S msk fs 1 F2) fun p1 =>
    Pilot.natStrict (Pilot.WordsP.phaseP L S msk fs 2 F1 + Pilot.WordsP.phaseP L S msk fs 2 F2) fun p2 =>
      Pilot.WordsP.kindOf L lm 4 p0 p1 p2) = _
  rw [nS, nS, nS]
theorem kind0_2 {w hs fs S lm : ℕ} (φ1 φ2 : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ1 : ∀ r l b, φ1 r l b < 2 ^ fs) (hφ2 : ∀ r l b, φ2 r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 0
      [fw w hs fs S φ1, fw w hs fs S φ2] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA0 (fun r l b => ((φ1 r l b + φ2 r l b : ℕ) : ℤ))) := by
  rw [kS0_2, ph2 φ1 φ2 hhs hw3 hfs (show 0 < 3 by norm_num) hφ1 hφ2]
  exact kP0 (fun r l b => φ1 r l b + φ2 r l b)
theorem kind2_2 {w hs fs S lm : ℕ} (φ1 φ2 : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ1 : ∀ r l b, φ1 r l b < 2 ^ fs) (hφ2 : ∀ r l b, φ2 r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 2
      [fw w hs fs S φ1, fw w hs fs S φ2] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA2 (fun r l b => ((φ1 r l b + φ2 r l b : ℕ) : ℤ))) := by
  rw [kS2_2, ph2 φ1 φ2 hhs hw3 hfs (show 1 < 3 by norm_num) hφ1 hφ2,
    ph2 φ1 φ2 hhs hw3 hfs (show 2 < 3 by norm_num) hφ1 hφ2]
  exact kP2 (fun r l b => φ1 r l b + φ2 r l b)
theorem kind3_2 {w hs fs S lm : ℕ} (φ1 φ2 : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ1 : ∀ r l b, φ1 r l b < 2 ^ fs) (hφ2 : ∀ r l b, φ2 r l b < 2 ^ fs) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 3
      [fw w hs fs S φ1, fw w hs fs S φ2] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs S (kA3 (fun r l b => ((φ1 r l b + φ2 r l b : ℕ) : ℤ))) := by
  rw [kS3_2, ph2 φ1 φ2 hhs hw3 hfs (show 0 < 3 by norm_num) hφ1 hφ2,
    ph2 φ1 φ2 hhs hw3 hfs (show 1 < 3 by norm_num) hφ1 hφ2, ph2 φ1 φ2 hhs hw3 hfs (show 2 < 3 by norm_num) hφ1 hφ2]
  exact kP3 (fun r l b => φ1 r l b + φ2 r l b)
theorem kind1_2 {w hs fs S lm : ℕ} (φ1 φ2 : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ1 : ∀ r l b, φ1 r l b < 2 ^ fs) (hφ2 : ∀ r l b, φ2 r l b < 2 ^ fs)
    (hz1 : ∀ r l b, S ≤ l → φ1 r l b = 0) (hz2 : ∀ r l b, S ≤ l → φ2 r l b = 0) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 1
      [fw w hs fs S φ1, fw w hs fs S φ2] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs (S + 1) (kA1 (fun r l b => ((φ1 r l b + φ2 r l b : ℕ) : ℤ))) := by
  rw [kS1_2, ph2 φ1 φ2 hhs hw3 hfs (show 0 < 3 by norm_num) hφ1 hφ2,
    ph2 φ1 φ2 hhs hw3 hfs (show 1 < 3 by norm_num) hφ1 hφ2, ph2 φ1 φ2 hhs hw3 hfs (show 2 < 3 by norm_num) hφ1 hφ2]
  exact kP1 (fun r l b => φ1 r l b + φ2 r l b) (fun r l b hl => by
    show φ1 r l b + φ2 r l b = 0
    have e1 := hz1 r l b hl
    have e2 := hz2 r l b hl
    omega)
theorem kind4_2 {w hs fs S lm : ℕ} (φ1 φ2 : ℕ → ℕ → ℕ → ℕ) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hφ1 : ∀ r l b, φ1 r l b < 2 ^ fs) (hφ2 : ∀ r l b, φ2 r l b < 2 ^ fs)
    (hz1 : ∀ r l b, S ≤ l → φ1 r l b = 0) (hz2 : ∀ r l b, S ≤ l → φ2 r l b = 0) (hlm : lm ≤ S) :
    ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm 4
      [fw w hs fs S φ1, fw w hs fs S φ2] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs (S + 1) (kA4 lm (fun r l b => ((φ1 r l b + φ2 r l b : ℕ) : ℤ))) := by
  have h3 : 2 ^ fs + 2 ^ fs ≤ 2 ^ w := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [kS4_2, ph2 φ1 φ2 hhs hw3 hfs (show 0 < 3 by norm_num) hφ1 hφ2,
    ph2 φ1 φ2 hhs hw3 hfs (show 1 < 3 by norm_num) hφ1 hφ2, ph2 φ1 φ2 hhs hw3 hfs (show 2 < 3 by norm_num) hφ1 hφ2]
  exact kP4 (fun r l b => φ1 r l b + φ2 r l b)
    (fun l b => lt_of_lt_of_le (Nat.add_lt_add (hφ1 2 l b) (hφ2 2 l b)) h3)
    (fun r l b hl => by
      show φ1 r l b + φ2 r l b = 0
      have e1 := hz1 r l b hl
      have e2 := hz2 r l b hl
      omega) hlm
theorem wordB_m0L (hs w fs S lm p0 rt k : ℕ) (s : Bool) (Ds : List ℕ) :
    Pilot.WordsP.wordB hs w fs S lm p0 rt k 0 s Ds =
      Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k Ds := by
  unfold Pilot.WordsP.wordB
  rw [nS]
  try rfl
theorem wrep_of2 {hs w fs S lm p0 rt k n : ℕ} {s : Bool} {F1 F2 : ℕ} {XF XB : ℕ → ℕ → ℤ}
    (hF : ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [F1, F2] : ℕ) : ℤ) =
      Layout.enc ((2:ℤ) ^ w) hs n XF)
    (hB : ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k
        [Pilot.WordsP.biasF hs w fs S p0 rt (1 <<< (fs - 1)), Pilot.WordsP.biasF hs w fs S p0 rt (1 <<< (fs - 1))] :
        ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) hs n XB) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt k 2 s [F1, F2] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt k 2 s [F1, F2] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs n (fun l b => XF l b - XB l b)) := by
  have e : Pilot.WordsP.wordB hs w fs S lm p0 rt k 2 s [F1, F2] = Pilot.WordsP.sabs s
      (Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [F1, F2])
      (Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k
        [Pilot.WordsP.biasF hs w fs S p0 rt (1 <<< (fs - 1)),
          Pilot.WordsP.biasF hs w fs S p0 rt (1 <<< (fs - 1))]) := by
    unfold Pilot.WordsP.wordB
    rw [nS, nS]
    try rfl
  intro hV
  rw [e] at hV ⊢
  rw [sabs_rep hF hB hV, ChainC.enc_sub]
theorem wrepW2 {hs w fs S lm p0 rt k n a0 lo hi : ℕ} {s : Bool} {D1 D2 : ℕ → ℕ → ℕ}
    (X : (ℕ → ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ) (hhs : 0 < hs) (hw : 0 < w) (hfs : 0 < fs) (hS : 2 ≤ S)
    (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hK : ∀ φ1 φ2 : ℕ → ℕ → ℕ → ℕ, (∀ r l b, φ1 r l b < 2 ^ fs) → (∀ r l b, φ2 r l b < 2 ^ fs) →
      (∀ r l b, S ≤ l → φ1 r l b = 0) → (∀ r l b, S ≤ l → φ2 r l b = 0) →
      ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k
        [fw w hs fs S φ1, fw w hs fs S φ2] : ℕ) : ℤ) =
        Layout.enc ((2:ℤ) ^ w) hs n (X (fun r l b => ((φ1 r l b + φ2 r l b : ℕ) : ℤ))))
    (hD1 : ∀ b j, lo ≤ j → j < hi → D1 b j < 2 ^ fs) (hD2 : ∀ b j, lo ≤ j → j < hi → D2 b j < 2 ^ fs)
    (hhi : hi ≤ 3 * a0 + 3 * S) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt k 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt k 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs n (fun l b =>
          X (fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ)) l b -
          X (fun r l b =>
            ((pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0 r l b +
              pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0 r l b : ℕ) : ℤ))
            l b)) := by
  have hB := bias_fw (c := 1 <<< (fs - 1)) a0 hhs hw hfs hS hp0 hrt
  have hF := hK (pW D1 lo hi a0) (pW D2 lo hi a0) (fun r l b => PWordW5.winD_lt' hD1 _ _)
    (fun r l b => PWordW5.winD_lt' hD2 _ _) (fun r l b hl => winD_hi (by omega))
    (fun r l b hl => winD_hi (by omega))
  have hBk := hK (pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0)
    (pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0)
    (fun r l b => winD_lt (fun _ _ => c_lt hfs) _ _ _ _) (fun r l b => winD_lt (fun _ _ => c_lt hfs) _ _ _ _)
    (fun r l b hl => winD_hi (by omega)) (fun r l b hl => winD_hi (by omega))
  exact wrep_of2 hF (by rw [hB]; exact hBk)
theorem sgn_glob2 {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))}
    {cfg : S1DigQ.CfgT} {h : ℕ} (S : LinkG.Slot (ZMod q)ˣ h) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    (hR : ClassQ.resB t q = true) (hT : S1DigQ.tabB t q ck = true) (hC : S1DigQ.cfgB t pm ck cfg = true)
    {j i1 i2 : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i1, i2]) (hq : q ∣ LogShort.wheel)
    (hq2 : Nat.mod q 2 = 1) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {r L : ℕ} (hr : r < 3) (hJ : 1 ≤ 3 * L + r)
    (b : ℕ) :
    (((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) false (S1DigQ.ent cfg i1) : ℕ) : ℤ) -
      ((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) true (S1DigQ.ent cfg i1) : ℕ) : ℤ)) +
    (((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) false (S1DigQ.ent cfg i2) : ℕ) : ℤ) -
      ((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) true (S1DigQ.ent cfg i2) : ℕ) : ℤ)) =
      LinkG.prjc S (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B r) L b := by
  have h1 := S1DigQ.sgn_units hR hT hC hj 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0
  rw [hpm] at h1
  have e0 : S1DigQ.sgnP cfg 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 [i1, i2] =
      (((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 false (S1DigQ.ent cfg i1) : ℕ) : ℤ) -
        ((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 true (S1DigQ.ent cfg i1) : ℕ) : ℤ)) +
      (((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 false (S1DigQ.ent cfg i2) : ℕ) : ℤ) -
        ((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 true (S1DigQ.ent cfg i2) : ℕ) : ℤ)) := by
    simp only [S1DigQ.sgnP, add_zero]
  rw [PWordW5.sumF_sumB, PWordW5.sumF_sumB, PWordW5.sumF_sumB, PWordW5.sumF_sumB, ← e0, h1]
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
theorem phi2_eq {fs lo hi a0 : ℕ} {F : ℕ → ℕ → ℕ} {es1 es2 : List (ℕ × ℕ × Bool)} {Ψ : ℕ → ℕ → ℕ → ℤ}
    {r b : ℕ} (hN1 : ∀ J, lo ≤ J → J < hi → sumF F b J true es1 ≤ 2 ^ (fs - 1))
    (hN2 : ∀ J, lo ≤ J → J < hi → sumF F b J true es2 ≤ 2 ^ (fs - 1))
    (hP : ∀ L, lo ≤ 3 * L + r → 3 * L + r < hi →
      (((sumF F b (3 * L + r) false es1 : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es1 : ℕ) : ℤ)) +
      (((sumF F b (3 * L + r) false es2 : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es2 : ℕ) : ℤ)) = Ψ r L b)
    (hZ : ∀ L, (3 * L + r < lo ∨ hi ≤ 3 * L + r) → Ψ r L b = 0) (l : ℕ) :
    ((pW (digF fs 1 F es1) lo hi a0 r l b + pW (digF fs 1 F es2) lo hi a0 r l b : ℕ) : ℤ) -
      ((pW (fun _ _ => 1 <<< (fs - 1)) lo hi a0 r l b + pW (fun _ _ => 1 <<< (fs - 1)) lo hi a0 r l b : ℕ) : ℤ) =
      Ψ r (a0 + l) b := by
  unfold pW winD
  have e : 3 * a0 + (3 * l + r) = 3 * (a0 + l) + r := by ring
  rw [e]
  by_cases hw : lo ≤ 3 * (a0 + l) + r ∧ 3 * (a0 + l) + r < hi
  · rw [if_pos hw, if_pos hw, if_pos hw, Nat.cast_add, Nat.cast_add, PWordW5.digF_int (hN1 _ hw.1 hw.2),
      PWordW5.digF_int (hN2 _ hw.1 hw.2), Nat.one_shiftLeft, ← hP (a0 + l) hw.1 hw.2]
    push_cast
    ring
  · rw [if_neg hw, if_neg hw, if_neg hw, hZ (a0 + l) (by omega)]
    simp
theorem phi20_eq {fs lo hi a0 : ℕ} {F : ℕ → ℕ → ℕ} {es1 es2 : List (ℕ × ℕ × Bool)} {Ψ : ℕ → ℕ → ℕ → ℤ}
    {r b : ℕ} (hneg1 : ∀ J, sumF F b J true es1 = 0) (hneg2 : ∀ J, sumF F b J true es2 = 0)
    (hP : ∀ L, lo ≤ 3 * L + r → 3 * L + r < hi →
      (((sumF F b (3 * L + r) false es1 : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es1 : ℕ) : ℤ)) +
      (((sumF F b (3 * L + r) false es2 : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es2 : ℕ) : ℤ)) = Ψ r L b)
    (hZ : ∀ L, (3 * L + r < lo ∨ hi ≤ 3 * L + r) → Ψ r L b = 0) (l : ℕ) :
    ((pW (digF fs 0 F es1) lo hi a0 r l b + pW (digF fs 0 F es2) lo hi a0 r l b : ℕ) : ℤ) = Ψ r (a0 + l) b := by
  unfold pW winD
  have e : 3 * a0 + (3 * l + r) = 3 * (a0 + l) + r := by ring
  rw [e]
  by_cases hw : lo ≤ 3 * (a0 + l) + r ∧ 3 * (a0 + l) + r < hi
  · have hd1 : digF fs 0 F es1 b (3 * (a0 + l) + r) = sumF F b (3 * (a0 + l) + r) false es1 := by
      unfold digF
      exact if_pos rfl
    have hd2 : digF fs 0 F es2 b (3 * (a0 + l) + r) = sumF F b (3 * (a0 + l) + r) false es2 := by
      unfold digF
      exact if_pos rfl
    rw [if_pos hw, if_pos hw, hd1, hd2, ← hP (a0 + l) hw.1 hw.2, hneg1, hneg2, Nat.cast_add, Nat.cast_zero,
      sub_zero, sub_zero]
  · rw [if_neg hw, if_neg hw, hZ (a0 + l) (by omega), Nat.add_zero, Nat.cast_zero]
section Rep
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h' : ℕ} (S' : LinkG.Slot G h') (c : G → ℤ)
  (κ : ℕ → G) {R B : ℕ} {hs w fs S lm p0 rt a0 lo hi : ℕ} {s : Bool} {D1 D2 : ℕ → ℕ → ℕ}
abbrev PhiOK2 (S' : LinkG.Slot G h') (c : G → ℤ) (κ : ℕ → G) (R B hs fs S p0 rt a0 lo hi : ℕ)
    (D1 D2 : ℕ → ℕ → ℕ) : Prop :=
  ∀ r < 3, ∀ l b, b < hs → ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ) -
    ((pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0 r l b +
      pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0 r l b : ℕ) : ℤ) =
      LinkG.prjc S' c (PairTree.Pa κ R B r) (a0 + l) b
theorem rep0_2 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hD1 : ∀ b j, lo ≤ j → j < hi → D1 b j < 2 ^ fs) (hD2 : ∀ b j, lo ≤ j → j < hi → D2 b j < 2 ^ fs)
    (hhi : hi ≤ 3 * a0 + 3 * S) (hΦ : PhiOK2 S' c κ R B hs fs S p0 rt a0 lo hi D1 D2) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 0 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 0 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (ChainLinkG.P0c κ R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW2 kA0 hhs (by omega) hfs hS hp0 hrt (fun φ1 φ2 h1 h2 _ _ => kind0_2 φ1 φ2 hhs hw3 hfs h1 h2) hD1 hD2
    hhi hV]
  congr 1
  apply PWordW5.enc_congr
  intro l b hb
  exact PWordW5.lane_kA0 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
theorem rep1_2 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (ha0 : 1 ≤ a0) (hD1 : ∀ b j, lo ≤ j → j < hi → D1 b j < 2 ^ fs)
    (hD2 : ∀ b j, lo ≤ j → j < hi → D2 b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK2 S' c κ R B hs fs S p0 rt a0 lo hi D1 D2)
    (hZ : ∀ b, LinkG.prjc S' c (PairTree.Pa κ R B 2) (a0 - 1) b = 0) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 1 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 1 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs (S + 1)
          (fun l b => LinkG.prjc S' c (ChainLinkG.Wc κ R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW2 kA1 hhs (by omega) hfs hS hp0 hrt
    (fun φ1 φ2 h1 h2 z1 z2 => kind1_2 φ1 φ2 hhs hw3 hfs h1 h2 z1 z2) hD1 hD2 hhi hV]
  congr 1
  apply PWordW5.enc_congr
  intro l b hb
  rw [PWordW5.prjc_wc]
  exact PWordW5.lane_kA1 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) ha0 hΦ hZ l b hb
theorem rep2_2 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hD1 : ∀ b j, lo ≤ j → j < hi → D1 b j < 2 ^ fs) (hD2 : ∀ b j, lo ≤ j → j < hi → D2 b j < 2 ^ fs)
    (hhi : hi ≤ 3 * a0 + 3 * S) (hΦ : PhiOK2 S' c κ R B hs fs S p0 rt a0 lo hi D1 D2) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 2 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 2 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (ChainLinkG.R1c κ R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW2 kA2 hhs (by omega) hfs hS hp0 hrt (fun φ1 φ2 h1 h2 _ _ => kind2_2 φ1 φ2 hhs hw3 hfs h1 h2) hD1 hD2
    hhi hV]
  congr 1
  apply PWordW5.enc_congr
  intro l b hb
  rw [PWordW5.prjc_r1]
  exact PWordW5.lane_kA2 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
theorem rep3_2 {M : ℕ} (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2)
    (hrt : rt ≤ 2) (hD1 : ∀ b j, lo ≤ j → j < hi → D1 b j < 2 ^ fs)
    (hD2 : ∀ b j, lo ≤ j → j < hi → D2 b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK2 S' c κ R B hs fs S p0 rt a0 lo hi D1 D2) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 3 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 3 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (ChainLinkG.Fk κ R M B 1) (a0 + l) b)) := by
  intro hV
  rw [wrepW2 kA3 hhs (by omega) hfs hS hp0 hrt (fun φ1 φ2 h1 h2 _ _ => kind3_2 φ1 φ2 hhs hw3 hfs h1 h2) hD1 hD2
    hhi hV]
  congr 1
  apply PWordW5.enc_congr
  intro l b hb
  rw [PWordW5.prjc_fk1]
  exact PWordW5.lane_kA3 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
theorem rep4_2 {M : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M)
    (hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2)) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hS : 2 ≤ S) (hlm : lm ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2) (hD1 : ∀ b j, lo ≤ j → j < hi → D1 b j < 2 ^ fs)
    (hD2 : ∀ b j, lo ≤ j → j < hi → D2 b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK2 S' c κ R B hs fs S p0 rt a0 lo hi D1 D2) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 4 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 4 2 s
        [fw w hs fs S (pW D1 lo hi a0), fw w hs fs S (pW D2 lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs (S + 1)
          (fun l b => LinkG.prjc S' c (ChainLinkG.Amc κ R M B) (a0 + l) b)) := by
  intro hV
  rw [wrepW2 (kA4 lm) hhs (by omega) hfs hS hp0 hrt
    (fun φ1 φ2 h1 h2 z1 z2 => kind4_2 φ1 φ2 hhs hw3 hfs h1 h2 z1 z2 hlm) hD1 hD2 hhi hV]
  congr 1
  apply PWordW5.enc_congr
  intro l b hb
  rw [PWordW5.prjc_amc S' c κ hR hlo hhiM]
  exact PWordW5.lane_kA4 (Ψ := fun r L b => LinkG.prjc S' c (PairTree.Pa κ R B r) L b) hΦ l b hb
end Rep
section GRep2
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem grep2 (S : LinkG.Slot G h) {c : G → ℤ} (hc1 : ∀ x, c x = 1) (κ : ℕ → G)
    {R M B w fs n lm p0 rt a0 lo hi : ℕ} {D1 D2 : ℕ → ℕ → ℕ} (hR : 0 < R)
    (hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M) (hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2))
    (hhs : 0 < h) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hlm : lm ≤ n) (ha0 : 1 ≤ a0)
    (hφ1 : ∀ r l b, pW D1 lo hi a0 r l b < 2 ^ fs) (hφ2 : ∀ r l b, pW D2 lo hi a0 r l b < 2 ^ fs)
    (hz1 : ∀ r l b, n ≤ l → pW D1 lo hi a0 r l b = 0) (hz2 : ∀ r l b, n ≤ l → pW D2 lo hi a0 r l b = 0)
    (hΦ : ∀ r < 3, ∀ l b, b < h → ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ) - 0 =
      LinkG.prjc S c (PairTree.Pa κ R B r) (a0 + l) b)
    (hZ1 : ∀ b, LinkG.prjc S c (PairTree.Pa κ R B 2) (a0 - 1) b = 0) (s : Bool) :
    PWord95.GRep S w a0 n (ChainLinkG.P0c κ R B) (ChainLinkG.Wc κ R B) (ChainLinkG.R1c κ R B)
      (ChainLinkG.Fk κ R M B 1) (ChainLinkG.Amc κ R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [fw w h fs n (pW D1 lo hi a0), fw w h fs n (pW D2 lo hi a0)])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [fw w h fs n (pW D1 lo hi a0), fw w h fs n (pW D2 lo hi a0)])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [fw w h fs n (pW D1 lo hi a0), fw w h fs n (pW D2 lo hi a0)])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [fw w h fs n (pW D1 lo hi a0), fw w h fs n (pW D2 lo hi a0)])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s
        [fw w h fs n (pW D1 lo hi a0), fw w h fs n (pW D2 lo hi a0)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := kind0_2 (w := w) (hs := h) (fs := fs) (S := n) (lm := lm) (pW D1 lo hi a0) (pW D2 lo hi a0) hhs hw3
      hfs hφ1 hφ2
    rw [← wordB_m0L h w fs n lm p0 rt 0 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA0 (Ψp := fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ)) (Ψ := fun r L b => LinkG.prjc S c (PairTree.Pa κ R B r) L b) (a0 := a0) (hs := h)
      hΦ l b hb
    have z : kA0 (fun _ _ _ => (0:ℤ)) l b = 0 := rfl
    rw [z, sub_zero] at e1
    have e2 : kA0 (fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S c (ChainLinkG.P0c κ R B) (a0 + l) b := e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind1_2 (w := w) (hs := h) (fs := fs) (S := n) (lm := lm) (pW D1 lo hi a0) (pW D2 lo hi a0) hhs hw3
      hfs hφ1 hφ2 hz1 hz2
    rw [← wordB_m0L h w fs n lm p0 rt 1 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA1 (Ψp := fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ)) (Ψ := fun r L b => LinkG.prjc S c (PairTree.Pa κ R B r) L b) (a0 := a0) (hs := h)
      ha0 hΦ hZ1 l b hb
    have z : kA1 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA1, mul_zero, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA1 (fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S c (ChainLinkG.Wc κ R B) (a0 + l) b := by
      rw [PWordW5.prjc_wc]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind2_2 (w := w) (hs := h) (fs := fs) (S := n) (lm := lm) (pW D1 lo hi a0) (pW D2 lo hi a0) hhs hw3
      hfs hφ1 hφ2
    rw [← wordB_m0L h w fs n lm p0 rt 2 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA2 (Ψp := fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ)) (Ψ := fun r L b => LinkG.prjc S c (PairTree.Pa κ R B r) L b) (a0 := a0) (hs := h)
      hΦ l b hb
    have z : kA2 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA2, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA2 (fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S c (ChainLinkG.R1c κ R B) (a0 + l) b := by
      rw [PWordW5.prjc_r1]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind3_2 (w := w) (hs := h) (fs := fs) (S := n) (lm := lm) (pW D1 lo hi a0) (pW D2 lo hi a0) hhs hw3
      hfs hφ1 hφ2
    rw [← wordB_m0L h w fs n lm p0 rt 3 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA3 (Ψp := fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ)) (Ψ := fun r L b => LinkG.prjc S c (PairTree.Pa κ R B r) L b) (a0 := a0) (hs := h)
      hΦ l b hb
    have z : kA3 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA3, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA3 (fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S c (ChainLinkG.Fk κ R M B 1) (a0 + l) b := by
      rw [PWordW5.prjc_fk1]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind4_2 (w := w) (hs := h) (fs := fs) (S := n) (lm := lm) (pW D1 lo hi a0) (pW D2 lo hi a0) hhs hw3
      hfs hφ1 hφ2 hz1 hz2 hlm
    rw [← wordB_m0L h w fs n lm p0 rt 4 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA4 (lm := lm)
      (Ψp := fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ)) (Ψ := fun r L b => LinkG.prjc S c (PairTree.Pa κ R B r) L b) (a0 := a0) (hs := h)
      hΦ l b hb
    have z : kA4 lm (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA4, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA4 lm (fun r l b => ((pW D1 lo hi a0 r l b + pW D2 lo hi a0 r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S c (ChainLinkG.Amc κ R M B) (a0 + l) b := by
      rw [PWordW5.prjc_amc S c κ hR hloM hhiM]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
end GRep2
section Parts
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem coordG2 (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : PWordG.TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : PWordG.WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i1 i2 j w fs mode1 mode2 : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i1, i2])
    (hX1 : SegPSem.partOk q (h, w, fs, mode1, 1, S1DigQ.ent cfg i1) = true)
    (hX2 : SegPSem.partOk q (h, w, fs, mode2, 1, S1DigQ.ent cfg i2) = true)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {F1 F2 : ℕ}
    (hF1 : fw w h fs n (pW (digF fs 1 (fcntQ q R3 cap) (S1DigQ.ent cfg i1)) lo hi a0) = F1)
    (hF2 : fw w h fs n (pW (digF fs 1 (fcntQ q R3 cap) (S1DigQ.ent cfg i2)) lo hi a0) = F2)
    (s0 s1 s2 s3 s4 : Bool) :
    PWord95.CoordRep S w (ClassQ.chq t j) a0 n (ChainLinkG.P0c (ClassQ.kq q) R B)
      (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
      (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B) s0 s1 s2 s3 s4
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 2 s0 [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 2 s1 [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 2 s2 [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 2 s3 [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 2 s4 [F1, F2]) := by
  subst hF1 hF2 hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  obtain ⟨hfs8, -, hw3, hhw, -, -⟩ := SegPSem.partOk_iff hX1
  have hhs : 0 < h := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hhw; omega)
  have hfs : 0 < fs := by omega
  have hD1 : ∀ b J, lo ≤ J → J < hi → digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1) b J < 2 ^ fs :=
    fun b J h1 h2 => (PWordW5.digF_lt hX1 (h64 J h1 h2) b).1
  have hD2 : ∀ b J, lo ≤ J → J < hi → digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2) b J < 2 ^ fs :=
    fun b J h1 h2 => (PWordW5.digF_lt hX2 (h64 J h1 h2) b).1
  have hN1 : ∀ b J, lo ≤ J → J < hi →
      sumF (fcntQ q (3 * R) (B + 1)) b J true (S1DigQ.ent cfg i1) ≤ 2 ^ (fs - 1) :=
    fun b J h1 h2 => (PWordW5.digF_lt hX1 (h64 J h1 h2) b).2
  have hN2 : ∀ b J, lo ≤ J → J < hi →
      sumF (fcntQ q (3 * R) (B + 1)) b J true (S1DigQ.ent cfg i2) ≤ 2 ^ (fs - 1) :=
    fun b J h1 h2 => (PWordW5.digF_lt hX2 (h64 J h1 h2) b).2
  have hΦ : PhiOK2 S (ClassQ.chq t j) (ClassQ.kq q) R B h fs n p0 rt a0 lo hi
      (digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1))
      (digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) := by
    intro r hr l b _
    rw [hlo, hhi]
    exact phi2_eq (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (hN1 b) (hN2 b)
      (fun L h1 _ => sgn_glob2 S hS TC.res TC.tabk TC.cfgk hj hpm TC.dvd TC.odd R0 B1 hr (by omega) b)
      (fun L hL => PWordG.zeroG S _ R0 elo ehi hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B 2) (a0 - 1) b = 0 :=
    fun b => PWordG.zeroG S _ R0 elo ehi (by norm_num) b _ (Or.inl (by omega))
  have hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
    le_trans (PArr.ideal_mono (by omega)) (le_of_eq emx.symm)
  have hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := le_of_eq emx
  have hhi3 : hi ≤ 3 * a0 + 3 * n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rep0_2 S (ClassQ.chq t j) (ClassQ.kq q) (lm := lm) (s := s0) hhs hw3 hfs n2 p02 rt2 hD1 hD2 hhi3 hΦ
  · exact rep1_2 S (ClassQ.chq t j) (ClassQ.kq q) (lm := lm) (s := s1) hhs hw3 hfs n2 p02 rt2 a01 hD1 hD2 hhi3
      hΦ hZ1
  · exact rep2_2 S (ClassQ.chq t j) (ClassQ.kq q) (lm := lm) (s := s2) hhs hw3 hfs n2 p02 rt2 hD1 hD2 hhi3 hΦ
  · exact rep3_2 S (ClassQ.chq t j) (ClassQ.kq q) (M := M) (lm := lm) (s := s3) hhs hw3 hfs n2 p02 rt2 hD1 hD2
      hhi3 hΦ
  · exact rep4_2 S (ClassQ.chq t j) (ClassQ.kq q) (s := s4) R0 hloM hhiM hhs hw3 hfs n2 lmn p02 rt2 hD1 hD2
      hhi3 hΦ
theorem gG2 (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : PWordG.TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : PWordG.WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i1 i2 w fs mode1 mode2 : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i1, i2])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hX1 : SegPSem.partOk q (h, w, fs, mode1, 0, S1DigQ.ent cfg i1) = true)
    (hX2 : SegPSem.partOk q (h, w, fs, mode2, 0, S1DigQ.ent cfg i2) = true)
    (hneg1 : ∀ e ∈ S1DigQ.ent cfg i1, e.2.2 = false) (hneg2 : ∀ e ∈ S1DigQ.ent cfg i2, e.2.2 = false)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {F1 F2 : ℕ}
    (hF1 : fw w h fs n (pW (digF fs 0 (fcntQ q R3 cap) (S1DigQ.ent cfg i1)) lo hi a0) = F1)
    (hF2 : fw w h fs n (pW (digF fs 0 (fcntQ q R3 cap) (S1DigQ.ent cfg i2)) lo hi a0) = F2) (s : Bool) :
    PWord95.GRep S w a0 n (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B)
      (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s [F1, F2]) := by
  subst hF1 hF2 hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  obtain ⟨hfs8, -, hw3, hhw, -, -⟩ := SegPSem.partOk_iff hX1
  have hhs : 0 < h := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hhw; omega)
  have hfs : 0 < fs := by omega
  have hφ1 : ∀ r l b, pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) lo hi a0 r l b < 2 ^ fs :=
    fun r l b => PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) (lo := lo)
      (hi := hi) (fun b J h1 h2 => PWord95.digF0_lt hX1 (h64 J h1 h2) b) _ _
  have hφ2 : ∀ r l b, pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) lo hi a0 r l b < 2 ^ fs :=
    fun r l b => PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) (lo := lo)
      (hi := hi) (fun b J h1 h2 => PWord95.digF0_lt hX2 (h64 J h1 h2) b) _ _
  have hz1 : ∀ r l b, n ≤ l → pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) lo hi a0 r l b = 0 :=
    fun r l b hl => winD_hi (by omega)
  have hz2 : ∀ r l b, n ≤ l → pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) lo hi a0 r l b = 0 :=
    fun r l b hl => winD_hi (by omega)
  have hΦ : ∀ r < 3, ∀ l b, b < h →
      ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) lo hi a0 r l b +
        pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) lo hi a0 r l b : ℕ) : ℤ) - 0 =
        LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) (a0 + l) b := by
    intro r hr l b _
    rw [sub_zero]
    exact phi20_eq (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (fun J => PWord95.sumF_neg0 _ b J _ hneg1) (fun J => PWord95.sumF_neg0 _ b J _ hneg2)
      (fun L h1 _ => sgn_glob2 S hS TC.res TC.tabk TC.cfgk hj hpm TC.dvd TC.odd R0 B1 hr (by omega) b)
      (fun L hL => PWordG.zeroG S _ R0 elo ehi hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B 2) (a0 - 1) b = 0 :=
    fun b => PWordG.zeroG S _ R0 elo ehi (by norm_num) b _ (Or.inl (by omega))
  have hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
    le_trans (PArr.ideal_mono (by omega)) (le_of_eq emx.symm)
  have hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := le_of_eq emx
  exact grep2 S hc1 (ClassQ.kq q) R0 hloM hhiM hhs hw3 hfs lmn a01 hφ1 hφ2 hz1 hz2 hΦ hZ1 s
theorem gslG2 (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : PWordG.TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : PWordG.WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i1 i2 hs w fs mode1 mode2 : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i1, i2])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hX1 : SegPSem.partOk q (hs, w, fs, mode1, 0, S1DigQ.ent cfg i1) = true)
    (hX2 : SegPSem.partOk q (hs, w, fs, mode2, 0, S1DigQ.ent cfg i2) = true)
    (hneg1 : ∀ e ∈ S1DigQ.ent cfg i1, e.2.2 = false) (hneg2 : ∀ e ∈ S1DigQ.ent cfg i2, e.2.2 = false)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {r : ℕ} (hr : r < 3) (l b : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => S.sl x = b),
      PairTree.Pa (ClassQ.kq q) R B r x (a0 + l) < 2 ^ (fs + 1) := by
  subst hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  have hφ1 : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) lo hi a0 r l b < 2 ^ fs :=
    PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) (lo := lo) (hi := hi)
      (fun b J h1 h2 => PWord95.digF0_lt hX1 (h64 J h1 h2) b) _ _
  have hφ2 : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) lo hi a0 r l b < 2 ^ fs :=
    PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) (lo := lo) (hi := hi)
      (fun b J h1 h2 => PWord95.digF0_lt hX2 (h64 J h1 h2) b) _ _
  have e := phi20_eq (fs := fs) (lo := lo) (hi := hi) (a0 := a0) (F := fcntQ q (3 * R) (B + 1))
    (es1 := S1DigQ.ent cfg i1) (es2 := S1DigQ.ent cfg i2)
    (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b) (r := r) (b := b)
    (fun J => PWord95.sumF_neg0 _ b J _ hneg1) (fun J => PWord95.sumF_neg0 _ b J _ hneg2)
    (fun L h1 _ => sgn_glob2 S hS TC.res TC.tabk TC.cfgk hj hpm TC.dvd TC.odd R0 B1 hr (by omega) b)
    (fun L hL => PWordG.zeroG S _ R0 elo ehi hr b L hL) l
  have e2 : ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) lo hi a0 r l b +
      pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) lo hi a0 r l b : ℕ) : ℤ) =
      LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) (a0 + l) b := e
  rw [PWord95.prjc_one S hc1] at e2
  have e3 : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i1)) lo hi a0 r l b +
      pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i2)) lo hi a0 r l b =
      ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => S.sl x = b), PairTree.Pa (ClassQ.kq q) R B r x (a0 + l) := by
    exact_mod_cast e2
  rw [← e3]
  have h3 : 2 ^ fs + 2 ^ fs = 2 ^ (fs + 1) := by
    rw [pow_succ]
    omega
  omega
end Parts
section Words
variable {α : Type*} {hh jj vv : α → ℕ} {cfg : S1DigQ.CfgT} {segs : List α} {hl ls : List ℕ}
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem coordW2 (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} (TC : PWordG.TabCtx q t pm ck cfg) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ} (WC : PWordG.WinCtx R M B a0 n lm p0 rt lo hi)
    (C : PWordG.FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i1 i2 j w fs pre1 pre2 L : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i1, i2])
    (hic1 : i1 < cfg.length) (hic2 : i2 < cfg.length)
    (hpt1 : (cfg.getD i1 (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpt2 : (cfg.getD i2 (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre1 : cfgWQ (cfg.take i1) = pre1) (hpre2 : cfgWQ (cfg.take i2) = pre2) (hL : 2 * h * w = L) {F1 F2 : ℕ}
    (hF1 : F1 = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre1 h w lo hl ls))
    (hF2 : F2 = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre2 h w lo hl ls)) (s0 s1 s2 s3 s4 : Bool) :
    PWord95.CoordRep S w (ClassQ.chq t j) a0 n (ChainLinkG.P0c (ClassQ.kq q) R B)
      (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
      (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B) s0 s1 s2 s3 s4
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 2 s0 [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 2 s1 [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 2 s2 [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 2 s3 [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 2 s4 [F1, F2]) :=
  coordG2 S TC hS WC hR3 hcap (M := M) (lm := lm) hj hpm (PWordG.partOk_of C (PWordG.part_of hic1 hpt1))
    (PWordG.partOk_of C (PWordG.part_of hic2 hpt2)) (PWordG.c64_of C (PWordG.part_of hic1 hpt1))
    ((hF1.trans (PWordG.fine_of C (PWordG.part_of hic1 hpt1) hpre1 hL)).symm)
    ((hF2.trans (PWordG.fine_of C (PWordG.part_of hic2 hpt2) hpre2 hL)).symm) s0 s1 s2 s3 s4
theorem gW2 (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} (TC : PWordG.TabCtx q t pm ck cfg) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ} (WC : PWordG.WinCtx R M B a0 n lm p0 rt lo hi)
    (C : PWordG.FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i1 i2 w fs pre1 pre2 L : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i1, i2])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hic1 : i1 < cfg.length) (hic2 : i2 < cfg.length)
    (hpt1 : (cfg.getD i1 (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hpt2 : (cfg.getD i2 (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg1 : ∀ e ∈ S1DigQ.ent cfg i1, e.2.2 = false) (hneg2 : ∀ e ∈ S1DigQ.ent cfg i2, e.2.2 = false)
    (hpre1 : cfgWQ (cfg.take i1) = pre1) (hpre2 : cfgWQ (cfg.take i2) = pre2) (hL : 2 * h * w = L) {F1 F2 : ℕ}
    (hF1 : F1 = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre1 h w lo hl ls))
    (hF2 : F2 = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre2 h w lo hl ls)) (s : Bool) :
    PWord95.GRep S w a0 n (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B)
      (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [F1, F2]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [F1, F2])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s [F1, F2]) :=
  gG2 S TC hS WC hR3 hcap (M := M) (lm := lm) hj hpm hc1 (PWordG.partOk_of C (PWordG.part_of hic1 hpt1))
    (PWordG.partOk_of C (PWordG.part_of hic2 hpt2)) hneg1 hneg2 (PWordG.c64_of C (PWordG.part_of hic1 hpt1))
    ((hF1.trans (PWordG.fine_of C (PWordG.part_of hic1 hpt1) hpre1 hL)).symm)
    ((hF2.trans (PWordG.fine_of C (PWordG.part_of hic2 hpt2) hpre2 hL)).symm) s
end Words
end CutSound.PWord2G
end
end
section
noncomputable section
namespace CutSound.Comp2G
open Finset CutSound.PDesc
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem crep_of2 (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) {j i1 i2 pre1 pre2 F1 F2 : ℕ}
    {s0 sw sr sa sm : Bool} {x : Pilot.Check95.WR}
    (hE : x = ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 2 s0 [F1, F2],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 2 sw [F1, F2],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 2 sr [F1, F2],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 2 sa [F1, F2],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 2 sm [F1, F2]⟩)
    (hj : j < t.J) (hpm : pm.getD j [] = [i1, i2]) (hic1 : i1 < cfg.length) (hic2 : i2 < cfg.length)
    (hpt1 : (cfg.getD i1 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpt2 : (cfg.getD i2 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i2 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre1 : SegQ.cfgWQ (cfg.take i1) = pre1) (hpre2 : SegQ.cfgWQ (cfg.take i2) = pre2)
    (hF1 : F1 = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre1 D.hs D.w D.lo hl ls))
    (hF2 : F2 = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre2 D.hs D.w D.lo hl ls)) :
    EisG.CRep q D t kd W.TF (ClassQ.chq t j) s0 sw sr sa sm x :=
  BoxG.coord_wr hE (PWord2G.coordW2 (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC (fun _ => rfl) W.WC W.C
    W.hR3 W.hcap hj hpm hic1 hic2 hpt1 hpt2 hpre1 hpre2 W.N.hlb hF1 hF2 s0 sw sr sa sm)
set_option maxHeartbeats 4000000 in
theorem g_ok2 (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) {us : List ℕ} (T : PWordG.FineT hh jj vv q R3 cap D.ft cfg us segs)
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    {fs0 i0 i1 pre0 pre1 F0 F1 FT : ℕ} (hfs0 : fs0 + 1 ≤ D.fsG)
    (hO : (p.outs o).getD 0 [] = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5
      D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)))
    (hE1 : o.getD 1 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.wG fs0 D.n D.lm D.p0 D.rt 0 0 true [F0, F1],
      Pilot.WordsP.wordB D.hs D.wG fs0 D.n D.lm D.p0 D.rt 1 0 true [F0, F1],
      Pilot.WordsP.wordB D.hs D.wG fs0 D.n D.lm D.p0 D.rt 2 0 true [F0, F1],
      Pilot.WordsP.wordB D.hs D.wG fs0 D.n D.lm D.p0 D.rt 3 0 true [F0, F1],
      Pilot.WordsP.wordB D.hs D.wG fs0 D.n D.lm D.p0 D.rt 4 0 true [F0, F1]⟩)
    (hE0 : o.getD 0 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.Words9.kind D.ft D.n D.lm 0 FT, Pilot.Words9.kind D.ft D.n D.lm 1 FT,
      Pilot.Words9.kind D.ft D.n D.lm 2 FT, Pilot.Words9.kind D.ft D.n D.lm 3 FT,
      Pilot.Words9.kind D.ft D.n D.lm 4 FT⟩)
    (hpm : pm.getD 0 [] = [i0, i1]) (hic0 : i0 < cfg.length) (hic1 : i1 < cfg.length)
    (hpt0 : (cfg.getD i0 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.1 = D.wG ∧
      (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.1 = fs0 ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hpt1 : (cfg.getD i1 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.1 = D.wG ∧
      (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.1 = fs0 ∧ (cfg.getD i1 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg0 : ∀ e ∈ S1DigQ.ent cfg i0, e.2.2 = false) (hneg1 : ∀ e ∈ S1DigQ.ent cfg i1, e.2.2 = false)
    (hpre0 : SegQ.cfgWQ (cfg.take i0) = pre0) (hpre1 : SegQ.cfgWQ (cfg.take i1) = pre1)
    (hF0 : F0 = Pilot.WordsP.catS D.lbG K (Pilot.WordsP.leavesH D.a0 pre0 D.hs D.wG D.lo hl ls))
    (hF1 : F1 = Pilot.WordsP.catS D.lbG K (Pilot.WordsP.leavesH D.a0 pre1 D.hs D.wG D.lo hl ls))
    (hlw : SegQ.cfgWQ cfg = D.lw)
    (hFT : FT = Pilot.WordsP.catS D.ft K (Pilot.WordsP.leavesT D.a0 D.lw D.ft D.lo hl ls))
    (lit : S1I.TLit D.TW D.wG ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hlk : ChainLink.LinkLen ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hG : Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG
      D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩)
        (fun ok _ => ok)) = true) :
    CompG.CompOK p o (CompG.dT q D t kd W.TF) 0 ∧ CompG.GInfo q D t kd W.TF := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one W.TF.res W.TF.chk
  have hS : ∀ u, (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul).sl u = ClassQ.slq t u := fun u => rfl
  have GR := BoxG.grep_wr hE1 (PWord2G.gW2 (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.C W.hR3
    W.hcap JF.J0 hpm hc1 hic0 hic1 hpt0 hpt1 hneg0 hneg1 hpre0 hpre1 hlbG hF0 hF1 true)
  have TI := BoxG.tins_wr hE0 (PWordG.tinsW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TF.res hp W.TC.dvd
    W.TC.odd W.WC W.C T W.hR3 W.hcap hTW ft0 hlw hFT)
  have fitT := PWordG.fitT_of W.C T
  have htpa : ∀ r < 3, ∀ i, PArr.TPa (ClassQ.kq q) D.R Node.cap r i < 2 ^ D.ft := fun r hr i =>
    PWordG.tpaG W.TF.res hp W.TC.dvd W.TC.odd W.WC W.hR3 W.hcap fitT hr i
  have hloM := W.WC.mlo
  have hhiM := W.WC.mhi
  have hX0 : 0 < 2 ^ D.ft := Nat.two_pow_pos _
  have b0 : ∀ i, ChainLink.tot D.hs (CompG.gQD q D t kd W.TF).p0 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).p0 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_p0, PArr.tot_p0]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    omega
  have bw : ∀ i, ChainLink.tot D.hs (CompG.gQD q D t kd W.TF).wv i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).wv i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_wv, PArr.tot_wc]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c : (if 1 ≤ D.a0 + i then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i - 1) else 0) < 2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  have br : ∀ i, ChainLink.tot D.hs (CompG.gQD q D t kd W.TF).r1 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).r1 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_r1, PArr.tot_r1]
    have a := htpa 1 (by norm_num) (D.a0 + i)
    have b := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have ba : ∀ i, ChainLink.tot D.hs (CompG.gQD q D t kd W.TF).av i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).av i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_av, PArr.tot_fk1]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have bm : ∀ i, ChainLink.tot D.hs (CompG.gQD q D t kd W.TF).am i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).am i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_am, PArr.tot_amc (ClassQ.kq q) R0 hloM hhiM]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c1 : (if D.a0 + i < D.a0 + D.lm then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    have c2 : (if D.a0 + D.lm + 1 ≤ D.a0 + i then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i - 1) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  obtain ⟨hout, ok, GB⟩ := BoxG.gbox (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (w := D.wG) (b := D.bG)
    (TW := D.TW) (a0 := D.a0) (n := D.n) (m2 := D.m2) (m3 := D.m3) (m4 := D.m4) (m5 := D.m5) (m6 := D.m6)
    (m7 := D.m7) (t2 := D.t2) (t3 := D.t3) (t4 := D.t4) (t5 := D.t5) (t6 := D.t6) (t7 := D.t7) (by omega) hs0
    (by omega) hlbG2 o3 o4 (by omega) (by omega) (by omega) GR TI lit hlk b0 bw br ba bm hG
  have fit := BoxG.gfit ok D.n
  have gsl : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG := fun r hr l b =>
    lt_of_lt_of_le (PWord2G.gslG2 (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC hS W.WC W.hR3 W.hcap JF.J0
      hpm hc1 (PWordG.partOk_of W.C (PWordG.part_of hic0 hpt0)) (PWordG.partOk_of W.C (PWordG.part_of hic1 hpt1))
      hneg0 hneg1 (PWordG.c64_of W.C (PWordG.part_of hic0 hpt0)) hr l b)
      (Nat.pow_le_pow_right (by norm_num) hfs0)
  have hA0 : ((p.outs o).getD 0 []).getD 0 0 = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨⟨?_, fun k h2 h7 l hl b hb => ?_, fun k h2 h7 => ?_, fun k h1 h7 l hl b hb => ?_⟩, ⟨GB, gsl⟩⟩
  ·
    have hV0 := congrArg (Nat.cast : ℕ → ℤ) GR.av
    rw [PWord95.enc_natCast] at hV0
    have hV := hV0.trans (ChainC.sgv_true _).symm
    rw [hA0, JF.pos0]
    exact One95.one_of X.pn1 X.phs JF.w0 JF.lb0 hV (fun l b _ => by
      rw [CompG.d_one W.TF (j := 0) (Or.inl JF.k0) l b,
        PWord95.prjc_one (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) hc1])
  · rw [lenP_eq X (by omega) h7] at hl
    obtain ⟨hdig, -⟩ := Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (CompG.gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)
    rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (CompG.gQD q D t kd W.TF) k h2 h7,
      hdig l hl b hb, CompG.d0_eq W.TF JF.k0 h2 h7 l b, JF.b0, Nat.cast_zero, zero_mul, add_zero]
  · rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (CompG.gQD q D t kd W.TF) k h2 h7,
      lenP_eq X (by omega) h7]
    exact (Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (CompG.gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)).2
  · rw [JF.w0]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      exact CompG.one_lt' W.TF gsl JF.J0 (Or.inl JF.k0) fsG0 l b
    · rw [lenP_eq X h1 h7] at hl
      rw [CompG.d0_eq W.TF JF.k0 hk h7 l b]
      have g := Out95G.gb_k GB k hk h7 l (by interval_cases k <;> exact hl) b (by rw [← X.phs]; exact hb)
      have g' : ((Out95G.gk D.hs (CompG.gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) <
          2 ^ D.bG := by
        exact_mod_cast g
      have g0 : (0:ℤ) ≤
          ((Out95G.gk D.hs (CompG.gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      rw [abs_of_nonneg g0]
      exact CompG.zlt g' (by omega)
end Comp
end CutSound.Comp2G
end
end
section
namespace Pilot.Nd77
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 0 [0, 8]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 0 [9, 17]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 0 [25, 26]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 0 [33, 34]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 0 [42, 50]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_51 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 0 [51, 59]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 1 [3, 11]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_14 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 1 [14, 20]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 1 [22, 28]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 1 [31, 37]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 1 [39, 45]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 1 [48, 56]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 2 [4, 5]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 2 [12, 13]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 2 [21, 29]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_30 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 2 [30, 38]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_46 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 2 [46, 47]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_54 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 2 [54, 55]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 3 [1, 7]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 3 [10, 16]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_18 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 3 [18, 24]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_35 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 3 [35, 41]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_43 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 3 [43, 49]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 3 [52, 58]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 4 [2, 6]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 4 [15, 19]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 4 [23, 27]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 4 [32, 36]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 4 [40, 44]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_53 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 0 16379 16384 4 [53, 57]
    (fldAt 0 1572384 (Pilot.Th77.tlWf 0)) (fldAt 0 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 0 [0, 8]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 0 [9, 17]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 0 [25, 26]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 0 [33, 34]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 0 [42, 50]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_51 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 0 [51, 59]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 1 [3, 11]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_14 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 1 [14, 20]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 1 [22, 28]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 1 [31, 37]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 1 [39, 45]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 1 [48, 56]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 2 [4, 5]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 2 [12, 13]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 2 [21, 29]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_30 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 2 [30, 38]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_46 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 2 [46, 47]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_54 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 2 [54, 55]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 3 [1, 7]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 3 [10, 16]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_18 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 3 [18, 24]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_35 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 3 [35, 41]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_43 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 3 [43, 49]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 3 [52, 58]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 4 [2, 6]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 4 [15, 19]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 4 [23, 27]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 4 [32, 36]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 4 [40, 44]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_53 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 16379 16379 16384 4 [53, 57]
    (fldAt 1572384 1572384 (Pilot.Th77.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 0 [0, 8]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 0 [9, 17]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 0 [25, 26]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 0 [33, 34]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 0 [42, 50]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_51 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 0 [51, 59]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 1 [3, 11]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_14 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 1 [14, 20]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 1 [22, 28]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 1 [31, 37]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 1 [39, 45]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 1 [48, 56]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 2 [4, 5]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 2 [12, 13]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 2 [21, 29]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_30 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 2 [30, 38]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_46 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 2 [46, 47]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_54 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 2 [54, 55]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 3 [1, 7]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 3 [10, 16]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_18 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 3 [18, 24]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_35 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 3 [35, 41]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_43 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 3 [43, 49]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 3 [52, 58]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 4 [2, 6]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 4 [15, 19]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 4 [23, 27]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 4 [32, 36]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 4 [40, 44]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_53 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 32758 16379 16384 4 [53, 57]
    (fldAt 3144768 1572384 (Pilot.Th77.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 0 [0, 8]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 0 [9, 17]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 0 [25, 26]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 0 [33, 34]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 0 [42, 50]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_51 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 0 [51, 59]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 1 [3, 11]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_14 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 1 [14, 20]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 1 [22, 28]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 1 [31, 37]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_39 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 1 [39, 45]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_48 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 1 [48, 56]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 2 [4, 5]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 2 [12, 13]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 2 [21, 29]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_30 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 2 [30, 38]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_46 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 2 [46, 47]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_54 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 2 [54, 55]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 3 [1, 7]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 3 [10, 16]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_18 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 3 [18, 24]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_35 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 3 [35, 41]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_43 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 3 [43, 49]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 3 [52, 58]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 4 [2, 6]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 4 [15, 19]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 4 [23, 27]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 4 [32, 36]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 4 [40, 44]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_53 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t77 XsP R1P 49137 12113 12118 4 [53, 57]
    (fldAt 4717152 1162848 (Pilot.Th77.tlWf 0)) (fldAt 4717152 1162848 (Pilot.Th77.thWf 0)) = true := by
  decide +kernel
end Pilot.Nd77
end
section
noncomputable section
namespace CutSound.Inst77N
def ws77 : List NdG.ChkW :=
  [⟨0, 0, 16379, 16384, 0, [0, 8]⟩, ⟨0, 0, 16379, 16384, 0, [9, 17]⟩, ⟨0, 0, 16379, 16384, 0, [25, 26]⟩,
   ⟨0, 0, 16379, 16384, 0, [33, 34]⟩, ⟨0, 0, 16379, 16384, 0, [42, 50]⟩, ⟨0, 0, 16379, 16384, 0, [51, 59]⟩,
   ⟨0, 0, 16379, 16384, 1, [3, 11]⟩, ⟨0, 0, 16379, 16384, 1, [14, 20]⟩, ⟨0, 0, 16379, 16384, 1, [22, 28]⟩,
   ⟨0, 0, 16379, 16384, 1, [31, 37]⟩, ⟨0, 0, 16379, 16384, 1, [39, 45]⟩, ⟨0, 0, 16379, 16384, 1, [48, 56]⟩,
   ⟨0, 0, 16379, 16384, 2, [4, 5]⟩, ⟨0, 0, 16379, 16384, 2, [12, 13]⟩, ⟨0, 0, 16379, 16384, 2, [21, 29]⟩,
   ⟨0, 0, 16379, 16384, 2, [30, 38]⟩, ⟨0, 0, 16379, 16384, 2, [46, 47]⟩, ⟨0, 0, 16379, 16384, 2, [54, 55]⟩,
   ⟨0, 0, 16379, 16384, 3, [1, 7]⟩, ⟨0, 0, 16379, 16384, 3, [10, 16]⟩, ⟨0, 0, 16379, 16384, 3, [18, 24]⟩,
   ⟨0, 0, 16379, 16384, 3, [35, 41]⟩, ⟨0, 0, 16379, 16384, 3, [43, 49]⟩, ⟨0, 0, 16379, 16384, 3, [52, 58]⟩,
   ⟨0, 0, 16379, 16384, 4, [2, 6]⟩, ⟨0, 0, 16379, 16384, 4, [15, 19]⟩, ⟨0, 0, 16379, 16384, 4, [23, 27]⟩,
   ⟨0, 0, 16379, 16384, 4, [32, 36]⟩, ⟨0, 0, 16379, 16384, 4, [40, 44]⟩, ⟨0, 0, 16379, 16384, 4, [53, 57]⟩,
   ⟨0, 16379, 16379, 16384, 0, [0, 8]⟩, ⟨0, 16379, 16379, 16384, 0, [9, 17]⟩, ⟨0, 16379, 16379, 16384, 0, [25, 26]⟩,
   ⟨0, 16379, 16379, 16384, 0, [33, 34]⟩, ⟨0, 16379, 16379, 16384, 0, [42, 50]⟩,
   ⟨0, 16379, 16379, 16384, 0, [51, 59]⟩, ⟨0, 16379, 16379, 16384, 1, [3, 11]⟩,
   ⟨0, 16379, 16379, 16384, 1, [14, 20]⟩, ⟨0, 16379, 16379, 16384, 1, [22, 28]⟩,
   ⟨0, 16379, 16379, 16384, 1, [31, 37]⟩, ⟨0, 16379, 16379, 16384, 1, [39, 45]⟩,
   ⟨0, 16379, 16379, 16384, 1, [48, 56]⟩, ⟨0, 16379, 16379, 16384, 2, [4, 5]⟩, ⟨0, 16379, 16379, 16384, 2, [12, 13]⟩,
   ⟨0, 16379, 16379, 16384, 2, [21, 29]⟩, ⟨0, 16379, 16379, 16384, 2, [30, 38]⟩,
   ⟨0, 16379, 16379, 16384, 2, [46, 47]⟩, ⟨0, 16379, 16379, 16384, 2, [54, 55]⟩, ⟨0, 16379, 16379, 16384, 3, [1, 7]⟩,
   ⟨0, 16379, 16379, 16384, 3, [10, 16]⟩, ⟨0, 16379, 16379, 16384, 3, [18, 24]⟩,
   ⟨0, 16379, 16379, 16384, 3, [35, 41]⟩, ⟨0, 16379, 16379, 16384, 3, [43, 49]⟩,
   ⟨0, 16379, 16379, 16384, 3, [52, 58]⟩, ⟨0, 16379, 16379, 16384, 4, [2, 6]⟩, ⟨0, 16379, 16379, 16384, 4, [15, 19]⟩,
   ⟨0, 16379, 16379, 16384, 4, [23, 27]⟩, ⟨0, 16379, 16379, 16384, 4, [32, 36]⟩,
   ⟨0, 16379, 16379, 16384, 4, [40, 44]⟩, ⟨0, 16379, 16379, 16384, 4, [53, 57]⟩, ⟨0, 32758, 16379, 16384, 0, [0, 8]⟩,
   ⟨0, 32758, 16379, 16384, 0, [9, 17]⟩, ⟨0, 32758, 16379, 16384, 0, [25, 26]⟩,
   ⟨0, 32758, 16379, 16384, 0, [33, 34]⟩, ⟨0, 32758, 16379, 16384, 0, [42, 50]⟩,
   ⟨0, 32758, 16379, 16384, 0, [51, 59]⟩, ⟨0, 32758, 16379, 16384, 1, [3, 11]⟩,
   ⟨0, 32758, 16379, 16384, 1, [14, 20]⟩, ⟨0, 32758, 16379, 16384, 1, [22, 28]⟩,
   ⟨0, 32758, 16379, 16384, 1, [31, 37]⟩, ⟨0, 32758, 16379, 16384, 1, [39, 45]⟩,
   ⟨0, 32758, 16379, 16384, 1, [48, 56]⟩, ⟨0, 32758, 16379, 16384, 2, [4, 5]⟩, ⟨0, 32758, 16379, 16384, 2, [12, 13]⟩,
   ⟨0, 32758, 16379, 16384, 2, [21, 29]⟩, ⟨0, 32758, 16379, 16384, 2, [30, 38]⟩,
   ⟨0, 32758, 16379, 16384, 2, [46, 47]⟩, ⟨0, 32758, 16379, 16384, 2, [54, 55]⟩, ⟨0, 32758, 16379, 16384, 3, [1, 7]⟩,
   ⟨0, 32758, 16379, 16384, 3, [10, 16]⟩, ⟨0, 32758, 16379, 16384, 3, [18, 24]⟩,
   ⟨0, 32758, 16379, 16384, 3, [35, 41]⟩, ⟨0, 32758, 16379, 16384, 3, [43, 49]⟩,
   ⟨0, 32758, 16379, 16384, 3, [52, 58]⟩, ⟨0, 32758, 16379, 16384, 4, [2, 6]⟩, ⟨0, 32758, 16379, 16384, 4, [15, 19]⟩,
   ⟨0, 32758, 16379, 16384, 4, [23, 27]⟩, ⟨0, 32758, 16379, 16384, 4, [32, 36]⟩,
   ⟨0, 32758, 16379, 16384, 4, [40, 44]⟩, ⟨0, 32758, 16379, 16384, 4, [53, 57]⟩, ⟨0, 49137, 12113, 12118, 0, [0, 8]⟩,
   ⟨0, 49137, 12113, 12118, 0, [9, 17]⟩, ⟨0, 49137, 12113, 12118, 0, [25, 26]⟩,
   ⟨0, 49137, 12113, 12118, 0, [33, 34]⟩, ⟨0, 49137, 12113, 12118, 0, [42, 50]⟩,
   ⟨0, 49137, 12113, 12118, 0, [51, 59]⟩, ⟨0, 49137, 12113, 12118, 1, [3, 11]⟩,
   ⟨0, 49137, 12113, 12118, 1, [14, 20]⟩, ⟨0, 49137, 12113, 12118, 1, [22, 28]⟩,
   ⟨0, 49137, 12113, 12118, 1, [31, 37]⟩, ⟨0, 49137, 12113, 12118, 1, [39, 45]⟩,
   ⟨0, 49137, 12113, 12118, 1, [48, 56]⟩, ⟨0, 49137, 12113, 12118, 2, [4, 5]⟩, ⟨0, 49137, 12113, 12118, 2, [12, 13]⟩,
   ⟨0, 49137, 12113, 12118, 2, [21, 29]⟩, ⟨0, 49137, 12113, 12118, 2, [30, 38]⟩,
   ⟨0, 49137, 12113, 12118, 2, [46, 47]⟩, ⟨0, 49137, 12113, 12118, 2, [54, 55]⟩, ⟨0, 49137, 12113, 12118, 3, [1, 7]⟩,
   ⟨0, 49137, 12113, 12118, 3, [10, 16]⟩, ⟨0, 49137, 12113, 12118, 3, [18, 24]⟩,
   ⟨0, 49137, 12113, 12118, 3, [35, 41]⟩, ⟨0, 49137, 12113, 12118, 3, [43, 49]⟩,
   ⟨0, 49137, 12113, 12118, 3, [52, 58]⟩, ⟨0, 49137, 12113, 12118, 4, [2, 6]⟩, ⟨0, 49137, 12113, 12118, 4, [15, 19]⟩,
   ⟨0, 49137, 12113, 12118, 4, [23, 27]⟩, ⟨0, 49137, 12113, 12118, 4, [32, 36]⟩,
   ⟨0, 49137, 12113, 12118, 4, [40, 44]⟩, ⟨0, 49137, 12113, 12118, 4, [53, 57]⟩]
theorem chks77 : ∀ w ∈ ws77, NdG.ChkTrue Pilot.Nd77.pP Pilot.LinT.t77 Pilot.Nd77.XsP Pilot.Nd77.R1P
    ThrQ77.P Pilot.Th77.tlWf Pilot.Th77.thWf w := by
  simp only [ws77, List.forall_mem_cons]
  exact ⟨NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_0_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_0_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_0_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_0_51,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_1_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_1_14,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_1_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_1_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_1_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_1_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_2_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_2_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_2_30,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_2_46,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_2_54,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_3_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_3_18,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_3_35,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_3_43,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_4_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_4_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_0_4_53,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_0_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_0_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_0_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_0_51,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_1_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_1_14,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_1_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_1_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_1_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_1_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_2_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_2_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_2_30,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_2_46,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_2_54,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_3_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_3_18,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_3_35,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_3_43,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_4_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_4_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_1_4_53,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_0_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_0_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_0_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_0_51,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_1_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_1_14,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_1_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_1_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_1_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_1_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_2_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_2_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_2_30,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_2_46,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_2_54,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_3_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_3_18,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_3_35,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_3_43,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_4_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_4_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_2_4_53,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_0_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_0_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_0_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_0_51,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_1_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_1_14,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_1_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_1_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_1_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_1_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_2_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_2_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_2_30,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_2_46,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_2_54,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_3_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_3_18,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_3_35,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_3_43,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_4_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_4_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd77.chk0_3_4_53,
    fun _ h => by simp at h⟩
theorem slots77 : ∀ w ∈ ws77, w.b < Pilot.Check95.p77.hs ∧ ∀ c < w.xs.length,
    w.xs.getD c 0 < Pilot.LinT.t77.nc ∧ Pilot.Check95.p77.slot.getD (w.xs.getD c 0) 0 = w.b := by
  decide +kernel
def S77 (g : ℕ) : ℕ := [4].getD g 0
def coverB : Bool :=
  (List.range Pilot.LinT.t77.nc).all fun x => (List.range ThrQ77.P.G).all fun g =>
    (List.range (S77 g)).all fun s => ws77.any fun w => w.xs.any (fun y => y == x) && w.g == g &&
      w.gb == ThrQ77.P.st * g + 16379 * s &&
      w.nn == min 16379 (min (ThrQ77.P.st * (g + 1)) (ThrQ77.P.N + 1) - (ThrQ77.P.st * g + 16379 * s))
theorem coverB_eq : coverB = true := by
  decide +kernel
theorem cover77 : ∀ x < Pilot.LinT.t77.nc, ∀ g < ThrQ77.P.G, ∀ s < S77 g, ∃ w ∈ ws77, x ∈ w.xs ∧
    w.g = g ∧ w.gb = ThrQ77.P.st * g + 16379 * s ∧
    w.nn = min 16379 (min (ThrQ77.P.st * (g + 1)) (ThrQ77.P.N + 1) - (ThrQ77.P.st * g + 16379 * s)) := by
  intro x hx g hg s hs
  have h0 := coverB_eq
  unfold coverB at h0
  have h1 := List.all_eq_true.mp h0 x (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 g (List.mem_range.mpr hg)
  have h3 := List.all_eq_true.mp h2 s (List.mem_range.mpr hs)
  obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := hc
  obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp h4
  have e : y = x := beq_iff_eq.mp hyx
  rw [e] at hy
  exact ⟨w, hw, hy, beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7⟩
theorem hS77 : ∀ g < ThrQ77.P.G, min (ThrQ77.P.st * (g + 1)) (ThrQ77.P.N + 1) ≤
    ThrQ77.P.st * g + 16379 * S77 g := by
  decide +kernel
theorem C77 : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP ThrQ77.P 2 2 where
  pq := rfl
  ht := rfl
  hN := by decide +kernel
  J0 := by decide +kernel
  hKc := by norm_num
  hhs := by decide +kernel
  pS := rfl
  pL := by decide +kernel
  ph3 := by decide +kernel
  ph16 := by decide +kernel
  pa0 := rfl
  pn1 := rfl
  pbs := rfl
  hbc := by decide +kernel
  hcs19 := by decide +kernel
  hlenK := by
    intro k h2 h7
    interval_cases k <;> rfl
  hW1 := by decide +kernel
  hWtop := by decide +kernel
  hn19 := by decide +kernel
  hoff := by decide +kernel
  hw := by decide +kernel
  hlbw := by decide +kernel
  hbi0 := by decide +kernel
  hbi1 := by decide +kernel
  hbw := by decide +kernel
  ress := by decide +kernel
  fib0 := by decide +kernel
  fibj := by decide +kernel
  kab := by decide +kernel
  hKN := by decide +kernel
  hst := by decide +kernel
  hG := by decide +kernel
  hNG := by decide +kernel
  hJ0 := by decide +kernel
  hPR := rfl
theorem nodeSound77_of {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP ThrQ77.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t77.J,
        NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k j)
    (hrec1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d →
      ∀ j < Pilot.LinT.t77.J,
        NdG.REC1 Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 Pilot.Nd77.pP Pilot.Nd77.R1P j) :
    BridgeP.NodeSoundP Pilot.Check95.p77 Pilot.Q77.o77 209 :=
  NdG.nodeSound_of C
    (⟨hrec, hrec1, chks77, slots77, cover77, hS77, by norm_num⟩ :
      NdG.NdFacts Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 Pilot.Nd77.pP Pilot.Nd77.XsP Pilot.Nd77.R1P
        ThrQ77.P Pilot.Th77.tlWf Pilot.Th77.thWf ws77 16379 S77)
    ThrQ77.o1 ThrQ77.o2
end CutSound.Inst77N
end
end
section
noncomputable section
namespace CutSound.Inst77R1
theorem oA0 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 0 []).getD 0 0 = (o.getD 1 Pilot.Q77.wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 1 []).getD 0 0 = (o.getD 11 Pilot.Q77.wz).A := rfl
theorem oA2 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 2 []).getD 0 0 = (o.getD 12 Pilot.Q77.wz).A := rfl
theorem oA3 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 3 []).getD 0 0 = (o.getD 5 Pilot.Q77.wz).A := rfl
theorem oA4 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 4 []).getD 0 0 = (o.getD 6 Pilot.Q77.wz).A := rfl
theorem oA5 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 5 []).getD 0 0 = (o.getD 3 Pilot.Q77.wz).A := rfl
theorem oA6 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 6 []).getD 0 0 = (o.getD 9 Pilot.Q77.wz).A := rfl
theorem oA7 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 7 []).getD 0 0 = (o.getD 10 Pilot.Q77.wz).A := rfl
theorem oA8 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 8 []).getD 0 0 = (o.getD 7 Pilot.Q77.wz).A := rfl
theorem oA9 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 9 []).getD 0 0 = (o.getD 8 Pilot.Q77.wz).A := rfl
theorem oA10 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 10 []).getD 0 0 = (o.getD 2 Pilot.Q77.wz).A := rfl
theorem oA11 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p77.outs o).getD 11 []).getD 0 0 = (o.getD 4 Pilot.Q77.wz).A := rfl
theorem wrA (e : ℕ) : (Pilot.Q77.o77.getD e Pilot.Q77.wz).A = (Pilot.Q77.wr e).A := rfl
theorem hJ : Pilot.LinT.t77.J = 12 := by
  decide +kernel
theorem jlt {j : ℕ} (h : j < 12) : j < Pilot.LinT.t77.J := lt_of_lt_of_eq h hJ.symm
theorem box0 : Pilot.Nd77.R1P.getD 0 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p77.hs)
    [NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 0,
     NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 1] :=
  NdRec1G.box_of (p := Pilot.Check95.p77) (o := Pilot.Q77.o77) (t := Pilot.LinT.t77) (R1s := Pilot.Nd77.R1P)
    (i := 0) (j1 := 0) (j2 := 1) Pilot.Nd77.x1a.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 Pilot.Q77.o77).trans (wrA 1))
    rfl rfl (by decide +kernel) rfl ((oA1 Pilot.Q77.o77).trans (wrA 11))
theorem box1 : Pilot.Nd77.R1P.getD 1 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p77.hs)
    [NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 2,
     NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 3] :=
  NdRec1G.box_of (p := Pilot.Check95.p77) (o := Pilot.Q77.o77) (t := Pilot.LinT.t77) (R1s := Pilot.Nd77.R1P)
    (i := 1) (j1 := 2) (j2 := 3) Pilot.Nd77.x1b.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA2 Pilot.Q77.o77).trans (wrA 12))
    rfl rfl (by decide +kernel) rfl ((oA3 Pilot.Q77.o77).trans (wrA 5))
theorem box2 : Pilot.Nd77.R1P.getD 2 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p77.hs)
    [NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 4,
     NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 5] :=
  NdRec1G.box_of (p := Pilot.Check95.p77) (o := Pilot.Q77.o77) (t := Pilot.LinT.t77) (R1s := Pilot.Nd77.R1P)
    (i := 2) (j1 := 4) (j2 := 5) Pilot.Nd77.x1c.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA4 Pilot.Q77.o77).trans (wrA 6))
    rfl rfl (by decide +kernel) rfl ((oA5 Pilot.Q77.o77).trans (wrA 3))
theorem box3 : Pilot.Nd77.R1P.getD 3 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p77.hs)
    [NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 6,
     NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 7] :=
  NdRec1G.box_of (p := Pilot.Check95.p77) (o := Pilot.Q77.o77) (t := Pilot.LinT.t77) (R1s := Pilot.Nd77.R1P)
    (i := 3) (j1 := 6) (j2 := 7) Pilot.Nd77.x1d.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA6 Pilot.Q77.o77).trans (wrA 9))
    rfl rfl (by decide +kernel) rfl ((oA7 Pilot.Q77.o77).trans (wrA 10))
theorem box4 : Pilot.Nd77.R1P.getD 4 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p77.hs)
    [NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 8,
     NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 9] :=
  NdRec1G.box_of (p := Pilot.Check95.p77) (o := Pilot.Q77.o77) (t := Pilot.LinT.t77) (R1s := Pilot.Nd77.R1P)
    (i := 4) (j1 := 8) (j2 := 9) Pilot.Nd77.x1e.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA8 Pilot.Q77.o77).trans (wrA 7))
    rfl rfl (by decide +kernel) rfl ((oA9 Pilot.Q77.o77).trans (wrA 8))
theorem box5 : Pilot.Nd77.R1P.getD 5 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p77.hs)
    [NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 10,
     NdRec1G.RB Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 11] :=
  NdRec1G.box_of (p := Pilot.Check95.p77) (o := Pilot.Q77.o77) (t := Pilot.LinT.t77) (R1s := Pilot.Nd77.R1P)
    (i := 5) (j1 := 10) (j2 := 11) Pilot.Nd77.x1f.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA10 Pilot.Q77.o77).trans (wrA 2))
    rfl rfl (by decide +kernel) rfl ((oA11 Pilot.Q77.o77).trans (wrA 4))
theorem hrec1_77 {Kc KA : ℕ} (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP ThrQ77.P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
    BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d →
    ∀ j < Pilot.LinT.t77.J,
      NdG.REC1 Pilot.Check95.p77 Pilot.Q77.o77 Pilot.LinT.t77 Pilot.Nd77.pP Pilot.Nd77.R1P j := by
  intro d hl j hj
  have b0 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd77.R1P) (i := 0) (j1 := 0) (j2 := 1)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box0
  have b1 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd77.R1P) (i := 1) (j1 := 2) (j2 := 3)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box1
  have b2 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd77.R1P) (i := 2) (j1 := 4) (j2 := 5)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box2
  have b3 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd77.R1P) (i := 3) (j1 := 6) (j2 := 7)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box3
  have b4 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd77.R1P) (i := 4) (j1 := 8) (j2 := 9)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box4
  have b5 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd77.R1P) (i := 5) (j1 := 10) (j2 := 11)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box5
  rw [hJ] at hj
  interval_cases j
  · exact b0.1
  · exact b0.2
  · exact b1.1
  · exact b1.2
  · exact b2.1
  · exact b2.2
  · exact b3.1
  · exact b3.2
  · exact b4.1
  · exact b4.2
  · exact b5.1
  · exact b5.2
theorem nodeSound77_r {Kc KA : ℕ} (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP ThrQ77.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t77.J,
        NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k j) :
    BridgeP.NodeSoundP Pilot.Check95.p77 Pilot.Q77.o77 209 :=
  Inst77N.nodeSound77_of C hrec (hrec1_77 C)
end CutSound.Inst77R1
end
end
section
noncomputable section
namespace CutSound.SplitB77
def g56 : Pilot.CheckP.CXSg := ⟨true, false, false, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true,
  true, true⟩
def g78 : Pilot.CheckP.CXSg := ⟨false, true, true, true, true, true, true, true, true, true, false, false, true,
  true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g910 : Pilot.CheckP.CXSg := ⟨true, true, false, true, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
  true, true⟩
def g1112 : Pilot.CheckP.CXSg := ⟨true, false, false, false, false, false, true, false, false, false, true, true,
  false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true,
  true, true⟩
theorem wr_eq (i : ℕ) : Pilot.Q77.wr i = Pilot.Q77.o77.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG77 : Pilot.ChainH.cstU 5 29 596143 496097 396051 296006 195959 95914 (fun cu =>
      Pilot.CheckP.bodyGT 5 29 26 81 29 596142 496095 396048 296002 195954 95908 cu
        (Pilot.Q77.o77.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitG.gSplit Pilot.Nd77.xGa.property Pilot.Nd77.xGb.property Pilot.Nd77.kGa Pilot.Nd77.kGb
    Pilot.Nd77.kTk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q77.o77.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have ha := SplitG.okRa Pilot.Nd77.xR1a.property Pilot.Nd77.kR1a (by norm_num)
  have hb := SplitG.okRb Pilot.Nd77.xR1b.property Pilot.Nd77.kR1b (by norm_num)
  have hk := SplitG.rPos ha hb
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos3 : (Pilot.Q77.o77.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have ha := SplitG.okRa Pilot.Nd77.xR2a.property Pilot.Nd77.kR2a (by norm_num)
  have hb := SplitG.okRb Pilot.Nd77.xR2b.property Pilot.Nd77.kR2b (by norm_num)
  have hk := SplitG.rPos ha hb
  rw [wr_eq 3] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos4 : (Pilot.Q77.o77.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have ha := SplitG.okRa Pilot.Nd77.xR3a.property Pilot.Nd77.kR3a (by norm_num)
  have hb := SplitG.okRb Pilot.Nd77.xR3b.property Pilot.Nd77.kR3b (by norm_num)
  have hk := SplitG.rPos ha hb
  rw [wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok56 : ChainCXS.okOf23 true 0 5 28 g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hC := SplitGX.okC2r SplitRecCB.te0 Pilot.Nd77.xC4C2r.property Pilot.Nd77.kC4C2r (by norm_num)
  have hM := SplitG.okC3 SplitRecCB.te0 Pilot.Nd77.xC4L3.property Pilot.Nd77.kC4L3 (by norm_num)
  have hk := SplitGX.okOf23_of3 hC hM
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA56 : ChainCXS.okOfA true 0 5 28 g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitG.okC5 SplitRecCB.te0 Pilot.Nd77.xC4L5.property Pilot.Nd77.kC4L5 (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok78 : ChainCXS.okOf23 true 0 5 28 g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hC := SplitGX.okC2r SplitRecCB.te0 Pilot.Nd77.xC5C2r.property Pilot.Nd77.kC5C2r (by norm_num)
  have hM := SplitG.okC3 SplitRecCB.te0 Pilot.Nd77.xC5L3.property Pilot.Nd77.kC5L3 (by norm_num)
  have hk := SplitGX.okOf23_of3 hC hM
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA78 : ChainCXS.okOfA true 0 5 28 g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitG.okC5 SplitRecCB.te0 Pilot.Nd77.xC5L5.property Pilot.Nd77.kC5L5 (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok910 : ChainCXS.okOf23 true 0 5 28 g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hC := SplitGX.okC2r SplitRecCB.te0 Pilot.Nd77.xC6C2r.property Pilot.Nd77.kC6C2r (by norm_num)
  have hM := SplitG.okC3 SplitRecCB.te0 Pilot.Nd77.xC6L3.property Pilot.Nd77.kC6L3 (by norm_num)
  have hk := SplitGX.okOf23_of3 hC hM
  rw [wr_eq 9, wr_eq 10] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA910 : ChainCXS.okOfA true 0 5 28 g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitG.okC5 SplitRecCB.te0 Pilot.Nd77.xC6L5.property Pilot.Nd77.kC6L5 (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 9, wr_eq 10] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok1112 : ChainCXS.okOf23 true 0 5 28 g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hC := SplitGX.okC2r SplitRecCB.te0 Pilot.Nd77.xC7C2r.property Pilot.Nd77.kC7C2r (by norm_num)
  have hM := SplitG.okC3 SplitRecCB.te0 Pilot.Nd77.xC7L3.property Pilot.Nd77.kC7L3 (by norm_num)
  have hk := SplitGX.okOf23_of3 hC hM
  rw [wr_eq 11, wr_eq 12] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA1112 : ChainCXS.okOfA true 0 5 28 g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitG.okC5 SplitRecCB.te0 Pilot.Nd77.xC7L5.property Pilot.Nd77.kC7L5 (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 11, wr_eq 12] at hk
  exact hk
end CutSound.SplitB77
end
end
section
noncomputable section
namespace CutSound.ThrQ99
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨27850, 769523, 64128, 65531, 1⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q99_r27850
theorem chks : ∀ k < 8, Pilot.Thr.groupOk Pilot.Th99.c P.N (Pilot.Th99.tlWf (Pilot.Th99.sg k)) (Pilot.Th99.thWf (Pilot.Th99.sg k))
    (gBase P (Pilot.Th99.sg k)) (Pilot.Th99.sA k) (Pilot.Th99.sB k) (Pilot.Th99.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th99.chk0
  · exact Pilot.Th99.chk1
  · exact Pilot.Th99.chk2
  · exact Pilot.Th99.chk3
  · exact Pilot.Th99.chk4
  · exact Pilot.Th99.chk5
  · exact Pilot.Th99.chk6
  · exact Pilot.Th99.chk7
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q99_r27850 837747 11584420213051 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th99.c.R (Pilot.Th99.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q99_r27850 (by norm_num) topOk
  show Edge.ideal 27850 837747 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th99.c.R) 1 (Edge.unit Pilot.Th99.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th99.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th99.c.R) (n := 12) (s := Pilot.Th99.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th99.c.f = Node.fac 99 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 99 = 60 by decide]
  rfl
theorem o2 : O2q 99 P 312 Pilot.Th99.tlWf Pilot.Th99.thWf :=
  ThrGen.o2_gen 99 P Pilot.Th99.c 312 Pilot.Th99.tlWf Pilot.Th99.thWf 8 Pilot.Th99.sg Pilot.Th99.sA Pilot.Th99.sB Pilot.Th99.sp Pilot.Th99.pagesAll Pilot.Th99.s3 Pilot.Th99.jb Pilot.Th99.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th99.jbOk Pilot.Th99.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 8) (F := Pilot.Th99.sp)) chks
end CutSound.ThrQ99
end
end
