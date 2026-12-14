import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
namespace CutSound.HistCntQ
open CutSound.Word CutSound.SwarWord CutSound.Hist CutSound.HistData
abbrev Xp (q : ℕ) (β : ℕ → ℕ) (u i : ℕ) : Prop :=
  (¬ ∃ r ∈ alignedPrimes q, r ∣ 2 * u + 1) ∧ ¬ ∃ p ∈ phasePrimes q, p ∣ 2 * q * β i + 2 * u + 1
def Lc (q : ℕ) (β c : ℕ → ℕ) (hu cmin a i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2^hu), (decide (Xp q β (q * k + a) i ∧ q * k + a < q * cmin + q * (c i - cmin))).toNat
def Dc (q : ℕ) (β lam : ℕ → ℕ) (a i : ℕ) : ℕ := (decide (Xp q β a i ∧ a < q ∧ a < lam i)).toNat
def cntF (q : ℕ) (β c lam : ℕ → ℕ) (h hu cmin a i : ℕ) : ℕ :=
  if i < 2^h - 1 then Lc q β c hu cmin a i + Dc q β lam a (i + 1) - Dc q β lam a i else 0
def cntG (q : ℕ) (β c lam : ℕ → ℕ) (n hu cmin a i : ℕ) : ℕ :=
  if i < n - 1 then Lc q β c hu cmin a i + Dc q β lam a (i + 1) - Dc q β lam a i else 0
def nlW (q n : ℕ) : ℕ := lowMask (q * n) - ((ones n q * 255) <<< (n - 8))
def zlW (q n hu Un Lw t : ℕ) : ℕ := Fold.rotr (q * n) t (Fold.foldTo (q * n) hu (Lw &&& (ones 8 (Un / 8) <<< t)))
def zdW (q n Dw t : ℕ) : ℕ := (Dw &&& (ones 8 (q * n / 8) <<< t)) >>> t
def cntW (q n hu Un Lw Dw t : ℕ) : ℕ :=
  if t = 7 then ((zlW q n hu Un Lw 7 &&& nlW q n) + ((zdW q n Dw 7 >>> 8) &&& nlW q n)) - (zdW q n Dw 7 &&& nlW q n)
  else (zlW q n hu Un Lw t + (((zdW q n Dw t >>> 8) &&& nlW q n) + ((zdW q n Dw (t + 1) &&& ones n q) <<< (n - 8)))) -
    zdW q n Dw t
def tailY (q rb n hu Un Lw Dw : ℕ) : ℕ :=
  cntW q n hu Un Lw Dw 0 + (cntW q n hu Un Lw Dw 1 <<< (rb * n)) + (cntW q n hu Un Lw Dw 2 <<< (2 * rb * n)) +
    (cntW q n hu Un Lw Dw 3 <<< (3 * rb * n)) + (cntW q n hu Un Lw Dw 4 <<< (4 * rb * n)) +
    (cntW q n hu Un Lw Dw 5 <<< (5 * rb * n)) + (cntW q n hu Un Lw Dw 6 <<< (6 * rb * n)) +
    (cntW q n hu Un Lw Dw 7 <<< (7 * rb * n))
theorem dataY_tail (q rb h hu cmin tr : ℕ) :
    HistData.dataY q rb h hu cmin tr =
      tailY q rb (1 <<< h) hu ((q <<< hu) * (1 <<< h))
        ((lowMask ((q <<< hu) * (1 <<< h)) - ((strikeAligned (1 <<< h) (q <<< hu) (alignedPrimes q) |||
            strikePhase (1 <<< h) (q <<< hu) tr (phasePrimes q) 0) &&& lowMask ((q <<< hu) * (1 <<< h)))) &&&
          ((lowMask (q * cmin * (1 <<< h)) ||| ((Swar.spreadRows (1 <<< h) (q * (1 <<< h))
              (Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) (Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1))
              ((tr >>> (704 * (1 <<< h))) &&&
                lowMask ((1 <<< Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) * (1 <<< h))) *
              ones (1 <<< h) q) <<< (q * cmin * (1 <<< h)))) &&& lowMask ((q <<< hu) * (1 <<< h))))
        ((lowMask ((q <<< hu) * (1 <<< h)) - ((strikeAligned (1 <<< h) (q <<< hu) (alignedPrimes q) |||
            strikePhase (1 <<< h) (q <<< hu) tr (phasePrimes q) 0) &&& lowMask ((q <<< hu) * (1 <<< h)))) &&&
          ((tr >>> (768 * (1 <<< h))) &&& lowMask (q * (1 <<< h)))) := by
  simp only [HistData.dataY, tailY, cntW, zlW, zdW, nlW, strict_eq]
theorem Lc_le (q : ℕ) (β c : ℕ → ℕ) (hu cmin a i : ℕ) : Lc q β c hu cmin a i ≤ 2^hu :=
  HistFold.sum_toNat_le (fun k => decide (Xp q β (q * k + a) i ∧ q * k + a < q * cmin + q * (c i - cmin))) (2^hu)
theorem Dc_le (q : ℕ) (β lam : ℕ → ℕ) (a i : ℕ) : Dc q β lam a i ≤ 1 := Bool.toNat_le _
theorem qm_split {q m : ℕ} (hq : 0 < q) : q * m = m * (q - 1) + m := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring
theorem NLF_fit (q m : ℕ) : Fits 8 (q * m) (HistCnt.NLF m) := fun f _ => by
  show (if Nat.mod f m = m - 1 then 0 else 255) < 2^8
  split_ifs <;> norm_num
theorem nl_eq {q n m : ℕ} (hn : n = 8 * m) (hm : 0 < m) : nlW q n = packed 8 (q * m) (HistCnt.NLF m) := by
  subst hn
  have hlow : lowMask (q * (8 * m)) = packed 8 (q * m) (fun _ => 255) := by
    have e1 := HistFold.ones255 (q * m)
    rw [lowMask_eq, show q * (8 * m) = 8 * (q * m) by ring, ← e1, scale_pack, Nat.mul_one]
  have e2 : (255:ℕ) * 2^(8 * m - 8) = packed 8 m (fun v => if v = m - 1 then 255 else 0) := by
    rw [show 8 * m - 8 = 8 * (m - 1) by omega]
    exact HistField.single_lane 8 m (m - 1) 255 (by omega)
  have hsh : (ones (8 * m) q * 255) <<< (8 * m - 8) =
      packed 8 (q * m) (fun f => if Nat.mod f m = m - 1 then 255 else 0) := by
    rw [constant_eq (8 * m) q 255 (by omega), Nat.shiftLeft_eq, pack_scale]
    simp only [e2]
    exact packed_blocks 8 m hm (fun _ v => if v = m - 1 then 255 else 0) q
  unfold nlW
  rw [hlow, hsh, pack_sub 8 (q * m) (fun _ => 255) (fun f => if Nat.mod f m = m - 1 then 255 else 0)
    (fun f _ => by
      show (if Nat.mod f m = m - 1 then 255 else 0) ≤ 255
      split_ifs <;> omega)]
  apply pack_congr
  intro f _
  show 255 - (if Nat.mod f m = m - 1 then 255 else 0) = if Nat.mod f m = m - 1 then 0 else 255
  split_ifs <;> rfl
theorem and_nl {q m : ℕ} (G : ℕ → ℕ) (hG : ∀ f, G f < 256) :
    packed 8 (q * m) G &&& packed 8 (q * m) (HistCnt.NLF m) = packed 8 (q * m) (HistCnt.MaskF G m) := by
  have hGf : Fits 8 (q * m) G := fun f _ => lt_of_lt_of_eq (hG f) (by norm_num)
  rw [word_and (by norm_num) G (HistCnt.NLF m) hGf (NLF_fit q m)]
  apply pack_congr
  intro f _
  show G f &&& HistCnt.NLF m f = HistCnt.MaskF G m f
  unfold HistCnt.NLF HistCnt.MaskF
  by_cases hv : Nat.mod f m = m - 1
  · rw [if_pos hv, if_pos hv, Nat.and_zero]
  · rw [if_neg hv, if_neg hv, HistCnt.and255 (hG f)]
theorem A1_eq {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (Dz : ℕ → ℕ) (hDz : ∀ f, Dz f ≤ 1) :
    (packed 8 (q * m) Dz >>> 8) &&& packed 8 (q * m) (HistCnt.NLF m) = packed 8 (q * m) (HistCnt.A1F Dz m) := by
  have hqm : 0 < q * m := Nat.mul_pos hq hm
  have hfit : Fits 8 (q * m) Dz := fun f _ => lt_of_le_of_lt (hDz f) (by norm_num)
  have hsh : Fits 8 (q * m) (fun f => if f + 1 < q * m then Dz (f + 1) else 0) := fun f _ => by
    show (if f + 1 < q * m then Dz (f + 1) else 0) < 2^8
    split_ifs
    · exact lt_of_le_of_lt (hDz _) (by norm_num)
    · norm_num
  rw [HistCnt.shr8 Dz hfit hqm, word_and (by norm_num) _ (HistCnt.NLF m) hsh (NLF_fit q m)]
  apply pack_congr
  intro f hf
  show (if f + 1 < q * m then Dz (f + 1) else 0) &&& HistCnt.NLF m f = HistCnt.A1F Dz m f
  unfold HistCnt.NLF HistCnt.A1F
  by_cases h1 : Nat.mod f m = m - 1
  · rw [if_pos h1, if_pos h1, Nat.and_zero]
  · have h2 : f + 1 < q * m := by
      by_contra hc
      have e := qm_split (m := m) hq
      have hf9 : f = (m - 1) + m * (q - 1) := by omega
      apply h1
      rw [hf9, nmod_add_mul, nmod_of_lt (show m - 1 < m by omega)]
    rw [if_neg h1, if_neg h1, if_pos h2, HistCnt.and255 (show Dz (f + 1) < 256 by have := hDz (f + 1); omega)]
theorem A2_eq {q m : ℕ} (hm : 0 < m) (Dz : ℕ → ℕ) (hDz : ∀ f, Dz f ≤ 1) :
    (packed 8 (q * m) Dz &&& ones (8 * m) q) <<< (8 * m - 8) = packed 8 (q * m) (HistCnt.A2F Dz m) := by
  have hrows : packed 8 (q * m) Dz = packed (8 * m) q (fun a => packed 8 m (fun v => Dz (m * a + v))) := by
    rw [packed_blocks 8 m hm (fun a v => Dz (m * a + v)) q]
    apply pack_congr
    intro f _
    show Dz f = Dz (m * (f / m) + Nat.mod f m)
    rw [HistCnt.ndm]
  have hone : ones (8 * m) q = packed (8 * m) q (fun _ => 1) := ones_eq (8 * m) q (by omega)
  have hrowfit : ∀ a < q, packed 8 m (fun v => Dz (m * a + v)) < 2^(8 * m) := fun a _ =>
    packed_lt 8 m _ (fun v _ => lt_of_le_of_lt (hDz _) (by norm_num))
  have hone_fit : ∀ a < q, (1:ℕ) < 2^(8 * m) := fun _ _ => Nat.one_lt_two_pow_iff.mpr (by omega)
  have hrow1 : ∀ a, packed 8 m (fun v => Dz (m * a + v)) &&& 1 = Dz (m * a) := fun a => by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have h1 := word_testBit (w := 8) (fun v => Dz (m * a + v))
        (fun v _ => lt_of_le_of_lt (hDz _) (by norm_num)) hm (show 0 < 8 by norm_num)
      rw [Nat.mul_zero, Nat.zero_add] at h1
      rw [h1]
      simp
    · have h2 : (1:ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (1:ℕ) < 2^1) (Nat.pow_le_pow_right (by decide) hj))
      have h3 : (Dz (m * a)).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_le_of_lt (hDz _)
          (lt_of_lt_of_le (by norm_num : (1:ℕ) < 2^1) (Nat.pow_le_pow_right (by decide) hj)))
      rw [h2, h3, Bool.and_false]
  have e3 : ∀ a, Dz (m * a) * 2^(8 * m - 8) = packed 8 m (fun v => if v = m - 1 then Dz (m * a) else 0) :=
    fun a => by
      rw [show 8 * m - 8 = 8 * (m - 1) by omega]
      exact HistField.single_lane 8 m (m - 1) (Dz (m * a)) (by omega)
  rw [hrows, hone, word_and (by omega) _ _ hrowfit hone_fit]
  simp only [hrow1]
  rw [Nat.shiftLeft_eq, pack_scale]
  simp only [e3]
  exact packed_blocks 8 m hm (fun a v => if v = m - 1 then Dz (m * a) else 0) q
theorem A12 {q m t f : ℕ} (β lam : ℕ → ℕ) (hm : 0 < m) :
    HistCnt.A1F (fun g => Dc q β lam (g / m) (t * m + Nat.mod g m)) m f +
        HistCnt.A2F (fun g => Dc q β lam (g / m) ((t + 1) * m + Nat.mod g m)) m f =
      Dc q β lam (f / m) (t * m + Nat.mod f m + 1) := by
  unfold HistCnt.A1F HistCnt.A2F
  by_cases hv : Nat.mod f m = m - 1
  · rw [if_pos hv, if_pos hv, Nat.zero_add]
    show Dc q β lam (m * (f / m) / m) ((t + 1) * m + Nat.mod (m * (f / m)) m) =
      Dc q β lam (f / m) (t * m + Nat.mod f m + 1)
    have hz : Nat.mod (m * (f / m)) m = 0 := by
      rw [show m * (f / m) = 0 + m * (f / m) by omega, nmod_add_mul, nmod_of_lt hm]
    rw [Nat.mul_div_cancel_left _ hm, hz, hv,
      show (t + 1) * m + 0 = t * m + (m - 1) + 1 by rw [Nat.add_mul, Nat.one_mul]; omega]
  · rw [if_neg hv, if_neg hv, Nat.add_zero]
    show Dc q β lam ((f + 1) / m) (t * m + Nat.mod (f + 1) m) = Dc q β lam (f / m) (t * m + Nat.mod f m + 1)
    obtain ⟨e1, e2⟩ := HistCnt.succ_div_mod hm hv
    rw [e1, e2, ← Nat.add_assoc]
theorem zl_eq {q n m hu t Lw : ℕ} (hq : 0 < q) (hn : n = 8 * m) (hm : 0 < m) (hu7 : hu ≤ 7) (ht : t < 8)
    (hL : Lw < 2^(q * 2^hu * n)) (P : ℕ → ℕ → Bool)
    (hLb : ∀ u < q * 2^hu, ∀ x < n, Lw.testBit (u * n + x) = P u x) :
    zlW q n hu (q * 2^hu * n) Lw t =
      packed 8 (q * m) (fun f => ∑ k ∈ Finset.range (2^hu), (P (q * k + f / m) (8 * Nat.mod f m + t)).toNat) := by
  subst hn
  have eK : q * 2^hu * (8 * m) / 8 = q * 2^hu * m := by
    rw [show q * 2^hu * (8 * m) = 8 * (q * 2^hu * m) by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]
  have eQ : q * (8 * m) = 8 * (q * m) := by ring
  unfold zlW
  rw [eK, eQ]
  set x := Lw &&& (ones 8 (q * 2^hu * m) <<< t) with hxdef
  have hx : x < 2^(8 * (q * m) * 2^hu) :=
    lt_of_le_of_lt Nat.and_le_left (by rw [show 8 * (q * m) * 2^hu = q * 2^hu * (8 * m) by ring]; exact hL)
  have hsel : ∀ i, x.testBit i = true → Nat.mod i 8 = t := fun i hi => by
    simp only [hxdef, Nat.testBit_and, Nat.testBit_shiftLeft, HistCnt.ones_bit', Bool.and_eq_true,
      decide_eq_true_eq] at hi
    obtain ⟨_, hge, _, hmod⟩ := hi
    have e := HistCnt.ndm (i - t) 8
    rw [hmod, Nat.add_zero] at e
    have hi2 : i = t + 8 * ((i - t) / 8) := by omega
    rw [hi2, nmod_add_mul, nmod_of_lt ht]
  rw [HistFold.fold_sel (M := q * m) (Nat.mul_pos hq hm) hu7 ht hx hsel]
  apply pack_congr
  intro f hf
  show HistFold.colCnt x (8 * (q * m)) hu (8 * f + t) = _
  unfold HistFold.colCnt
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  congr 1
  have ha : f / m < q := (Nat.div_lt_iff_lt_mul hm).mpr hf
  have hv := nmod_lt f hm
  have hpos : 8 * (q * m) * k + (8 * f + t) = (q * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) := by
    have e := HistCnt.ndm f m
    conv_lhs => rw [← e]
    ring
  have hk1 : q * (k + 1) ≤ q * 2^hu := Nat.mul_le_mul_left q (show k + 1 ≤ 2^hu by omega)
  have hk2 : q * (k + 1) = q * k + q := by ring
  have hu' : q * k + f / m < q * 2^hu := by omega
  have hx' : 8 * Nat.mod f m + t < 8 * m := by omega
  have hge' : (q * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) ≥ t := by omega
  have hlt : (q * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) - t < 8 * (q * 2^hu * m) := by
    have h1 : (q * k + f / m + 1) * (8 * m) ≤ (q * 2^hu) * (8 * m) := Nat.mul_le_mul_right _ hu'
    have h2 : (q * 2^hu) * (8 * m) = 8 * (q * 2^hu * m) := by ring
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hmod0 : Nat.mod ((q * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) - t) 8 = 0 := by
    rw [show (q * k + f / m) * (8 * m) + (8 * Nat.mod f m + t) - t =
        0 + 8 * ((q * k + f / m) * m + Nat.mod f m) by
      have : (q * k + f / m) * (8 * m) = 8 * ((q * k + f / m) * m) := by ring
      omega, nmod_add_mul, nmod_of_lt (show 0 < 8 by norm_num)]
  rw [hpos, hxdef, Nat.testBit_and, hLb _ hu' _ hx', Nat.testBit_shiftLeft, HistCnt.ones_bit']
  simp only [decide_eq_true hge', decide_eq_true (show _ ∧ _ from ⟨hlt, hmod0⟩), Bool.and_true]
theorem zd_eq' {q n m t Dw : ℕ} (hn : n = 8 * m) (hm : 0 < m) (ht : t < 8) (hD : Dw < 2^(q * n))
    (P : ℕ → ℕ → Bool) (hDb : ∀ u < q, ∀ x < n, Dw.testBit (u * n + x) = P u x) :
    zdW q n Dw t = packed 8 (q * m) (fun f => (P (f / m) (8 * Nat.mod f m + t)).toNat) := by
  subst hn
  have eK : q * (8 * m) / 8 = q * m := by
    rw [show q * (8 * m) = 8 * (q * m) by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]
  unfold zdW
  rw [eK, HistFold.zd_eq (M := q * m) (D := Dw) ht (by rw [show 8 * (q * m) = q * (8 * m) by ring]; exact hD)]
  apply pack_congr
  intro f hf
  show (Dw.testBit (8 * f + t)).toNat = (P (f / m) (8 * Nat.mod f m + t)).toNat
  have ha : f / m < q := (Nat.div_lt_iff_lt_mul hm).mpr hf
  have hv := nmod_lt f hm
  rw [HistCnt.pos_eq m f t, hDb (f / m) ha (8 * Nat.mod f m + t) (by omega)]
theorem cntW_eq {q n m hu cmin Lw Dw : ℕ} (β c lam : ℕ → ℕ) (hq : 0 < q) (hn : n = 8 * m) (hm : 0 < m)
    (hu7 : hu ≤ 7) (hL : Lw < 2^(q * 2^hu * n)) (hD : Dw < 2^(q * n))
    (hLb : ∀ u < q * 2^hu, ∀ x < n, Lw.testBit (u * n + x) =
      decide (Xp q β u (sig n x) ∧ u < q * cmin + q * (c (sig n x) - cmin)))
    (hDb : ∀ u < q, ∀ x < n, Dw.testBit (u * n + x) = decide (Xp q β u (sig n x) ∧ u < q ∧ u < lam (sig n x)))
    (hle : ∀ a < q, ∀ i < n - 1, Dc q β lam a i ≤ Lc q β c hu cmin a i + Dc q β lam a (i + 1))
    {t : ℕ} (ht : t < 8) :
    cntW q n hu (q * 2^hu * n) Lw Dw t =
      packed 8 (q * m) (fun f => cntG q β c lam n hu cmin (f / m) (t * m + Nat.mod f m)) := by
  subst hn
  have hZl : ∀ t' < 8, zlW q (8 * m) hu (q * 2^hu * (8 * m)) Lw t' =
      packed 8 (q * m) (fun f => Lc q β c hu cmin (f / m) (t' * m + Nat.mod f m)) := fun t' ht' => by
    rw [zl_eq hq rfl hm hu7 ht' hL _ hLb]
    apply pack_congr
    intro f _
    simp only [HistCnt.sig_eq ht']
    rfl
  have hZd : ∀ t' < 8, zdW q (8 * m) Dw t' =
      packed 8 (q * m) (fun f => Dc q β lam (f / m) (t' * m + Nat.mod f m)) := fun t' ht' => by
    rw [zd_eq' rfl hm ht' hD _ hDb]
    apply pack_congr
    intro f _
    simp only [HistCnt.sig_eq ht']
    rfl
  have hZlfit : ∀ t', ∀ f, Lc q β c hu cmin (f / m) (t' * m + Nat.mod f m) < 256 := fun t' f => by
    have h1 := Lc_le q β c hu cmin (f / m) (t' * m + Nat.mod f m)
    have h2 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
    have : (2:ℕ)^7 = 128 := by norm_num
    omega
  have hDz1 : ∀ t', ∀ f, Dc q β lam (f / m) (t' * m + Nat.mod f m) ≤ 1 := fun _ _ => Dc_le _ _ _ _ _
  have hNL := nl_eq (q := q) (n := 8 * m) rfl hm
  unfold cntW
  by_cases ht7 : t = 7
  · subst ht7
    rw [if_pos (rfl : (7:ℕ) = 7), hZl 7 (by norm_num), hZd 7 (by norm_num), hNL, and_nl _ (hZlfit 7),
      A1_eq hq hm _ (hDz1 7), and_nl _ (fun f => lt_of_le_of_lt (hDz1 7 f) (by norm_num))]
    apply Nat.sub_eq_of_eq_add
    simp only [pack_add]
    apply pack_congr
    intro f hf
    have ha : f / m < q := (Nat.div_lt_iff_lt_mul hm).mpr hf
    have hv := nmod_lt f hm
    unfold HistCnt.MaskF HistCnt.A1F cntG
    by_cases h1 : Nat.mod f m = m - 1
    · rw [if_pos h1, if_pos h1, if_pos h1,
        if_neg (show ¬ (7 * m + Nat.mod f m < 8 * m - 1) by omega)]
    · rw [if_neg h1, if_neg h1, if_neg h1]
      have hi : 7 * m + Nat.mod f m < 8 * m - 1 := by omega
      rw [if_pos hi]
      show Lc q β c hu cmin (f / m) (7 * m + Nat.mod f m) +
          Dc q β lam ((f + 1) / m) (7 * m + Nat.mod (f + 1) m) =
        Lc q β c hu cmin (f / m) (7 * m + Nat.mod f m) + Dc q β lam (f / m) (7 * m + Nat.mod f m + 1) -
          Dc q β lam (f / m) (7 * m + Nat.mod f m) + Dc q β lam (f / m) (7 * m + Nat.mod f m)
      obtain ⟨e1, e2⟩ := HistCnt.succ_div_mod hm h1
      rw [e1, e2, ← Nat.add_assoc]
      have := hle (f / m) ha (7 * m + Nat.mod f m) hi
      omega
  · have ht6 : t ≤ 6 := by omega
    rw [if_neg ht7, hZl t ht, hZd t ht, hZd (t + 1) (by omega), hNL, A1_eq hq hm _ (hDz1 t),
      A2_eq hm _ (hDz1 (t + 1))]
    apply Nat.sub_eq_of_eq_add
    simp only [pack_add]
    apply pack_congr
    intro f hf
    have ha : f / m < q := (Nat.div_lt_iff_lt_mul hm).mpr hf
    have hv := nmod_lt f hm
    rw [A12 β lam hm]
    have htm : t * m ≤ 6 * m := Nat.mul_le_mul_right m ht6
    have hi : t * m + Nat.mod f m < 8 * m - 1 := by omega
    unfold cntG
    rw [if_pos hi]
    have := hle (f / m) ha (t * m + Nat.mod f m) hi
    omega
theorem tail_eq {q rb h m hu cmin Lw Dw : ℕ} (β c lam : ℕ → ℕ) (hq : 0 < q) (hn : 2^h = 8 * m) (hm : 0 < m)
    (hu7 : hu ≤ 7) (hL : Lw < 2^(q * 2^hu * 2^h)) (hD : Dw < 2^(q * 2^h))
    (hLb : ∀ u < q * 2^hu, ∀ x < 2^h, Lw.testBit (u * 2^h + x) =
      decide (Xp q β u (sig (2^h) x) ∧ u < q * cmin + q * (c (sig (2^h) x) - cmin)))
    (hDb : ∀ u < q, ∀ x < 2^h, Dw.testBit (u * 2^h + x) =
      decide (Xp q β u (sig (2^h) x) ∧ u < q ∧ u < lam (sig (2^h) x)))
    (hle : ∀ a < q, ∀ i < 2^h - 1, Dc q β lam a i ≤ Lc q β c hu cmin a i + Dc q β lam a (i + 1)) :
    tailY q rb (2^h) hu (q * 2^hu * 2^h) Lw Dw = SegQ.YwQ q rb h (cntF q β c lam h hu cmin) := by
  have hm8 : 2^h / 8 = m := by omega
  have hcw : ∀ t < 8, cntW q (2^h) hu (q * 2^hu * 2^h) Lw Dw t =
      SegQ.cwQ q (2^h / 8) (cntF q β c lam h hu cmin) t := fun t ht => by
    rw [cntW_eq β c lam hq hn hm hu7 hL hD hLb hDb hle ht]
    unfold SegQ.cwQ
    rw [hm8]
    rfl
  unfold tailY SegQ.YwQ
  rw [hcw 0 (by norm_num), hcw 1 (by norm_num), hcw 2 (by norm_num), hcw 3 (by norm_num),
    hcw 4 (by norm_num), hcw 5 (by norm_num), hcw 6 (by norm_num), hcw 7 (by norm_num)]
theorem wheel_odd : ∀ p ∈ wheel, p ≠ 2 → p / 2 * 2 + 1 = p ∧ p ≤ 64 := by decide
theorem aligned_odd {q : ℕ} (hq : q / 2 * 2 + 1 = q) : ∀ r ∈ alignedPrimes q, r / 2 * 2 + 1 = r := fun r hr => by
  obtain ⟨hw, hd⟩ := List.mem_filter.mp hr
  by_cases hr2 : r = 2
  · subst hr2
    have h0 : Nat.mod q 2 = 0 := beq_iff_eq.mp hd
    have e := nmod_add_div q 2
    omega
  · exact (wheel_odd r hw hr2).1
theorem phase_odd (q : ℕ) : ∀ p ∈ phasePrimes q, p / 2 * 2 + 1 = p ∧ p ≤ 64 := fun p hp => by
  obtain ⟨hw, hd⟩ := List.mem_filter.mp hp
  have h2 : (p != 2) = true := (Bool.and_eq_true_iff.mp hd).1
  exact wheel_odd p hw (bne_iff_ne.mp h2)
theorem dataY_eqQ {q rb h hu cmin tr : ℕ} (β c lam : ℕ → ℕ) (hq : q / 2 * 2 + 1 = q) (hq128 : q ≤ 128)
    (h3 : 3 ≤ h) (h17 : h ≤ 17) (hu7 : hu ≤ 7) (hcmin : cmin ≤ 64)
    (hT1 : ∀ k < (phasePrimes q).length, ∀ t < 64, ∀ x < 2^h, tr.testBit ((64 * k + t) * 2^h + x) =
      decide (HistField.tauV (2 * q) (β (HistData.sig (2^h) x)) ((phasePrimes q).getD k 0) = t))
    (hT2 : ∀ r < 64, ∀ x < 2^h, tr.testBit ((704 + r) * 2^h + x) = decide (r < c (HistData.sig (2^h) x) - cmin))
    (hT3 : ∀ r < q, ∀ x < 2^h, tr.testBit ((768 + r) * 2^h + x) = decide (r < lam (HistData.sig (2^h) x)))
    (hc : ∀ i < 2^h, cmin ≤ c i ∧ c i < cmin + 64 ∧ c i ≤ 2^hu)
    (hle : ∀ a < q, ∀ i < 2^h - 1, Dc q β lam a i ≤ Lc q β c hu cmin a i + Dc q β lam a (i + 1)) :
    HistData.dataY q rb h hu cmin tr = SegQ.YwQ q rb h (cntF q β c lam h hu cmin) ∧
      ∀ a i, cntF q β c lam h hu cmin a i < 256 := by
  refine ⟨?_, fun a i => ?_⟩
  · have np : 0 < 2^h := Nat.two_pow_pos h
    have hq0 : 0 < q := by omega
    obtain ⟨m, hn⟩ : ∃ m, 2^h = 8 * m :=
      ⟨2^(h - 3), by rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add, Nat.add_sub_cancel' h3]⟩
    have hm : 0 < m := by omega
    have hU : q * 2^hu < 2^39 := by
      have h1 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
      have h2 : q * 2^hu ≤ 128 * 2^7 := Nat.mul_le_mul hq128 h1
      have : (2:ℕ)^7 = 128 := by norm_num
      have : (2:ℕ)^39 = 549755813888 := by norm_num
      omega
    have hap := aligned_odd hq
    have hpp := phase_odd q
    have hlv := HistCnt.lv_bounds hu cmin
    have hT2' : ∀ r < 64, ∀ x < 2^h, tr.testBit ((704 + r) * 2^h + x) =
        decide (r < (fun i => c i - cmin) (HistData.sig (2^h) x)) := hT2
    have hd : ∀ x < 2^h, (fun i => c i - cmin) (HistData.sig (2^h) x) ≤
        2^(Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) := fun x hx => by
      have hs : HistData.sig (2^h) x < 2^h := by
        rw [hn] at hx ⊢
        exact HistCnt.sig_lt hx
      obtain ⟨c1, c2, c3⟩ := hc _ hs
      have h2 := hlv.2
      show c (HistData.sig (2^h) x) - cmin ≤ _
      omega
    have e1 : (1:ℕ) <<< h = 2^h := by rw [Nat.one_shiftLeft]
    have e2 : q <<< hu = q * 2^hu := by rw [Nat.shiftLeft_eq]
    rw [dataY_tail, e1, e2]
    refine tail_eq β c lam hq0 hn hm hu7 ?_ ?_ ?_ ?_ hle
    · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt (Nat.sub_le _ _) (lowMask_lt _))
    · exact lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (lowMask_lt _))
    · intro u hu x hx
      rw [Nat.testBit_and, X_bit β np hU (alignedPrimes q) (phasePrimes q) hap hpp hT1 hu hx,
        valid_bit (q := q) (fun i => c i - cmin) np hq0 hlv.1 hT2' hd hu hx, ← Bool.decide_and]
      all_goals exact decide_eq_decide.mpr Iff.rfl
    · intro u huq x hx
      have hu' : u < q * 2^hu := by
        have h1 : q * 1 ≤ q * 2^hu := Nat.mul_le_mul_left q (show 1 ≤ 2^hu from Nat.two_pow_pos hu)
        omega
      rw [Nat.testBit_and, X_bit β np hU (alignedPrimes q) (phasePrimes q) hap hpp hT1 hu' hx,
        invLo_bit lam hT3 hx, ← Bool.decide_and]
      all_goals exact decide_eq_decide.mpr Iff.rfl
  · unfold cntF
    split_ifs
    · have h1 := Lc_le q β c hu cmin a i
      have h2 := Dc_le q β lam a (i + 1)
      have h3 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
      have : (2:ℕ)^7 = 128 := by norm_num
      omega
    · norm_num
end CutSound.HistCntQ
end
section
namespace CutSound.BatchQ
open CutSound.Word CutSound.SwarWord CutSound.HistCount
theorem xp_q {q : ℕ} (hq : q / 2 * 2 + 1 = q) (β : ℕ → ℕ) (u i : ℕ) :
    HistCntQ.Xp q β u i ↔ (2 * q * β i + 2 * u + 1).Coprime SwarSieve.wheelProd :=
  HistCountIdQ.xp_iffQ hq (β i) u
theorem row_lt_iff {q k a c cmin : ℕ} (ha : a < q) (hcm : cmin ≤ c) :
    q * k + a < q * cmin + q * (c - cmin) ↔ k < c := by
  have e : q * cmin + q * (c - cmin) = q * c := by rw [← Nat.mul_add, Nat.add_sub_cancel' hcm]
  rw [e]
  constructor
  · intro h
    by_contra hk
    have : q * c ≤ q * k := Nat.mul_le_mul_left q (by omega)
    omega
  · intro h
    have h1 : q * (k + 1) ≤ q * c := Nat.mul_le_mul_left q (show k + 1 ≤ c by omega)
    have e2 : q * (k + 1) = q * k + q := by ring
    omega
theorem cnt_laneQ {q R cap j0 h hu cmin a l : ℕ} (hq : q / 2 * 2 + 1 = q) (ha : a < q) (hl : l < 2^h - 1)
    (hcm : cmin ≤ HistCompact.cf R q h cmin j0 cap l)
    (hcu : HistCompact.cf R q h cmin j0 cap l ≤ 2^hu) :
    HistCntQ.Lc q (HistCompact.bf R q j0 cap) (HistCompact.cf R q h cmin j0 cap) hu cmin a l +
      HistCntQ.Dc q (HistCompact.bf R q j0 cap) (HistCompact.laf R q j0 cap) a (l + 1) =
    HistCntQ.Dc q (HistCompact.bf R q j0 cap) (HistCompact.laf R q j0 cap) a l +
      cntI (SegQ.rowAtom q a) (HistCompact.Ef R j0 cap l) (HistCompact.Ef R j0 cap (l + 1)) := by
  have hbf : ∀ m, HistCompact.bf R q j0 cap m = HistCompact.Ef R j0 cap m / (2 * q) := fun m => rfl
  have hlaf : ∀ m, HistCompact.laf R q j0 cap m = Nat.mod (HistCompact.Ef R j0 cap m) (2 * q) / 2 :=
    fun m => rfl
  have hcf : HistCompact.cf R q h cmin j0 cap l =
      HistCompact.Ef R j0 cap (l + 1) / (2 * q) - HistCompact.Ef R j0 cap l / (2 * q) := by
    unfold HistCompact.cf
    rw [if_pos hl, hbf, hbf]
  have hcu' : HistCompact.Ef R j0 cap (l + 1) / (2 * q) - HistCompact.Ef R j0 cap l / (2 * q) ≤ 2^hu := by
    rw [← hcf]
    exact hcu
  have hPk : ∀ k, (HistCntQ.Xp q (HistCompact.bf R q j0 cap) (q * k + a) l ∧
      q * k + a < q * cmin + q * (HistCompact.cf R q h cmin j0 cap l - cmin)) ↔
      ((2 * q * (HistCompact.Ef R j0 cap l / (2 * q)) + 2 * q * k + 2 * a + 1).Coprime SwarSieve.wheelProd ∧
        k < HistCompact.Ef R j0 cap (l + 1) / (2 * q) - HistCompact.Ef R j0 cap l / (2 * q)) := by
    intro k
    have em : 2 * q * (HistCompact.Ef R j0 cap l / (2 * q)) + 2 * (q * k + a) + 1 =
        2 * q * (HistCompact.Ef R j0 cap l / (2 * q)) + 2 * q * k + 2 * a + 1 := by ring
    rw [xp_q hq, hbf, ← hcf, em]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (row_lt_iff ha hcm).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (row_lt_iff ha hcm).mpr h2⟩
  have hQ0 : (HistCntQ.Xp q (HistCompact.bf R q j0 cap) a l ∧ a < q ∧ a < HistCompact.laf R q j0 cap l) ↔
      ((2 * q * (HistCompact.Ef R j0 cap l / (2 * q)) + 2 * a + 1).Coprime SwarSieve.wheelProd ∧
        a < Nat.mod (HistCompact.Ef R j0 cap l) (2 * q) / 2) := by
    rw [xp_q hq, hbf, hlaf]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha, h.2⟩⟩
  have hQ1 : (HistCntQ.Xp q (HistCompact.bf R q j0 cap) a (l + 1) ∧ a < q ∧
      a < HistCompact.laf R q j0 cap (l + 1)) ↔
      ((2 * q * (HistCompact.Ef R j0 cap (l + 1) / (2 * q)) + 2 * a + 1).Coprime SwarSieve.wheelProd ∧
        a < Nat.mod (HistCompact.Ef R j0 cap (l + 1)) (2 * q) / 2) := by
    rw [xp_q hq, hbf, hlaf]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha, h.2⟩⟩
  unfold HistCntQ.Lc HistCntQ.Dc
  exact HistCountIdQ.count_idQ (E := HistCompact.Ef R j0 cap) (i := l) ha
    (HistCompact.Ef_mono _ _ _ l) hcu' _ _ hPk _ _ _ _ hQ0 hQ1
theorem fcnt_laneQ (q R cap a j0 l : ℕ) : SegQ.fcntQ q R cap a (j0 + l) =
    cntI (SegQ.rowAtom q a) (HistCompact.Ef R j0 cap l) (HistCompact.Ef R j0 cap (l + 1)) := by
  show cntI (SegQ.rowAtom q a) (min (Edge.ideal R (j0 + l)) cap) (min (Edge.ideal R (j0 + l + 1)) cap) =
    cntI (SegQ.rowAtom q a) (min (Edge.ideal R (j0 + l)) cap) (min (Edge.ideal R (j0 + (l + 1))) cap)
  rw [Nat.add_assoc]
theorem fcnt_big {q R cap a j : ℕ} (hq : 0 < q) (ha : q ≤ a) : SegQ.fcntQ q R cap a j = 0 := by
  unfold SegQ.fcntQ cntI
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hA
  have h2 : Nat.mod m (2 * q) = 2 * a + 1 := hA.2
  have := nmod_lt m (show 0 < 2 * q by omega)
  omega
theorem cntF_valQ {q R cap j0 h hu cmin a l : ℕ} (hq : q / 2 * 2 + 1 = q) (ha : a < q)
    (hcc : ∀ i < 2^h, cmin ≤ HistCompact.cf R q h cmin j0 cap i ∧
      HistCompact.cf R q h cmin j0 cap i < cmin + 64 ∧ HistCompact.cf R q h cmin j0 cap i ≤ 2^hu) :
    HistCntQ.cntF q (HistCompact.bf R q j0 cap) (HistCompact.cf R q h cmin j0 cap) (HistCompact.laf R q j0 cap)
      h hu cmin a l = SegQ.bcnt q R cap h j0 a l := by
  unfold HistCntQ.cntF SegQ.bcnt
  by_cases hl : l < 2^h - 1
  · rw [if_pos hl, if_pos hl, fcnt_laneQ]
    have hcl := hcc l (by omega)
    have e := cnt_laneQ (hu := hu) hq ha hl hcl.1 hcl.2.2
    omega
  · rw [if_neg hl, if_neg hl]
theorem YwQ_congr {q rb h : ℕ} (h3 : 3 ≤ h) {f g : ℕ → ℕ → ℕ} (hfg : ∀ a < q, ∀ i < 2^h, f a i = g a i) :
    SegQ.YwQ q rb h f = SegQ.YwQ q rb h g := by
  obtain ⟨hm1, hm0⟩ := HistSegRec.two_pow_eight h3
  have hc : ∀ t < 8, SegQ.cwQ q (2^h / 8) f t = SegQ.cwQ q (2^h / 8) g t := fun t ht => by
    unfold SegQ.cwQ
    apply pack_congr
    intro x hx
    have ha : x / (2^h / 8) < q := (Nat.div_lt_iff_lt_mul hm0).mpr hx
    have hv := nmod_lt x hm0
    have htm : t * (2^h / 8) ≤ 7 * (2^h / 8) := Nat.mul_le_mul_right _ (show t ≤ 7 by omega)
    exact hfg _ ha _ (by omega)
  unfold SegQ.YwQ
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num), hc 4 (by norm_num),
    hc 5 (by norm_num), hc 6 (by norm_num), hc 7 (by norm_num)]
theorem batch_dataQ {q R s cap h hu cmin j0 rb : ℕ}
    (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hq128 : q ≤ 128) (hqL : (Hist.phasePrimes q).length ≤ 11)
    (hcap : cap < 2^32) (hpre : Hist.pre q rb hu cmin cap = true)
    (hok : (Hist.compactStage q s h hu cmin j0 cap).1 = true) :
    (Hist.batchR q rb s h hu cmin j0 cap).2 = SegQ.YwQ q rb h (SegQ.bcnt q R cap h j0) ∧
      ∀ a i, SegQ.bcnt q R cap h j0 a i < 256 := by
  obtain ⟨hu7, hc64, _, _⟩ := HistCompact.pre_facts hpre
  obtain ⟨hT1, hT2, hT3, hcc⟩ := HistCompact.compact_sem' hs hj hb h3 h17 hq3 hqL hq128 hcap hpre hok
  have hle : ∀ a < q, ∀ l < 2^h - 1,
      HistCntQ.Dc q (HistCompact.bf R q j0 cap) (HistCompact.laf R q j0 cap) a l ≤
        HistCntQ.Lc q (HistCompact.bf R q j0 cap) (HistCompact.cf R q h cmin j0 cap) hu cmin a l +
        HistCntQ.Dc q (HistCompact.bf R q j0 cap) (HistCompact.laf R q j0 cap) a (l + 1) :=
    fun a ha l hl => by
      have hcl := hcc l (by omega)
      have e := cnt_laneQ (hu := hu) hq ha hl hcl.1 hcl.2.2
      omega
  obtain ⟨hY, hlt⟩ := HistCntQ.dataY_eqQ (rb := rb) (HistCompact.bf R q j0 cap)
    (HistCompact.cf R q h cmin j0 cap) (HistCompact.laf R q j0 cap) hq hq128 h3 h17 hu7 hc64 hT1 hT2 hT3 hcc hle
  refine ⟨?_, fun a i => ?_⟩
  · rw [HistData.batchR_snd, hY]
    exact YwQ_congr h3 (fun a ha i _ => cntF_valQ hq ha hcc)
  · by_cases ha : a < q
    · rw [← cntF_valQ (l := i) hq ha hcc]
      exact hlt a i
    · unfold SegQ.bcnt
      split_ifs
      · rw [fcnt_big (show 0 < q by omega) (show q ≤ a by omega)]
        norm_num
      · norm_num
theorem batch_dataQP {q R s cap h hu cmin j0 rb : ℕ}
    (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hq128 : q ≤ 128) (hqL : (Hist.phasePrimes q).length ≤ 11)
    (hcap : cap < 2^32) (hpre : Pilot.Hist3.pre q rb hu cmin cap = true)
    (hok : (Pilot.Hist3.batchR q rb s h hu cmin j0 cap).1 = true) :
    (Pilot.Hist3.batchR q rb s h hu cmin j0 cap).2 = SegQ.YwQ q rb h (SegQ.bcnt q R cap h j0) ∧
      ∀ a i, SegQ.bcnt q R cap h j0 a i < 256 := by
  rw [HistSegRec.pre_link] at hpre
  rw [HistSegRec.batchR_link] at hok ⊢
  rw [HistData.batchR_fst] at hok
  exact batch_dataQ hs hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hok
end CutSound.BatchQ
end
section
namespace CutSound.SegPSem
open CutSound.Word CutSound.SwarWord CutSound.SegQ
theorem nl_link (h : ℕ) : Pilot.SegP.nl h = nlQ h := by
  unfold Pilot.SegP.nl nlQ
  rw [Nat.one_shiftLeft]
theorem cfgW_link (cfg : Pilot.SegP.Cfg) : Pilot.SegP.cfgW cfg = cfgWQ cfg := by
  induction cfg with
  | nil => rfl
  | cons X r ih =>
    obtain ⟨hs, w, fs, mode, bia, es⟩ := X
    simp only [Pilot.SegP.cfgW, cfgWQ, ih]
theorem nlQ_ge (h : ℕ) : 2^h + 2 ≤ 3 * nlQ h := by
  unfold nlQ
  omega
theorem pow_half {h : ℕ} (h3 : 3 ≤ h) : 2^h = 2 * 2^(h-1) ∧ 4 ≤ 2^(h-1) := by
  refine ⟨?_, ?_⟩
  · rw [← pow_succ']
    congr 1
    omega
  · have e : (2:ℕ)^2 ≤ 2^(h-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : (2:ℕ)^2 = 4 := by norm_num
    omega
theorem nlQ_le {h : ℕ} (h3 : 3 ≤ h) : nlQ h ≤ 2^(h-1) := by
  obtain ⟨e, e4⟩ := pow_half h3
  unfold nlQ
  omega
theorem packed_zeros (w n : ℕ) : packed w n (fun _ => 0) = 0 := by
  simp [packed, word]
theorem packed_three (fs : ℕ) (g : ℕ → ℕ) : packed fs 3 g = g 0 + g 1 * 2^fs + g 2 * 2^(2 * fs) := by
  simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero]
  ring
theorem packed_mono (w n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : packed w n g ≤ packed w n f := by
  simp only [packed, word]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (h i (Finset.mem_range.mp hi))
theorem packed_cons (W n : ℕ) (f : ℕ → ℕ) : packed W (n + 1) f = f 0 + 2^W * packed W n (fun i => f (i + 1)) := by
  simp only [packed, word]
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have e : ∑ i ∈ Finset.range n, f (i + 1) * (2^W)^(i + 1) =
      ∑ i ∈ Finset.range n, 2^W * (f (i + 1) * (2^W)^i) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, pow_zero, Nat.mul_one]
  omega
theorem packed_succ (W n : ℕ) (f : ℕ → ℕ) : packed W (n + 1) f = packed W n f + f n * 2^(n * W) := by
  simp only [packed, word, Finset.sum_range_succ]
  rw [← pow_mul, Nat.mul_comm W n]
theorem packed_single_and {w n c : ℕ} (hc : c < n) (P : Prop) [Decidable P] (Z : ℕ) :
    packed w n (fun b => if c = b ∧ P then Z else 0) = if P then Z * 2^(c * w) else 0 := by
  by_cases hP : P
  · rw [if_pos hP]
    simp only [packed, word]
    rw [Finset.sum_eq_single (f := fun x => (if c = x ∧ P then Z else 0) * (2^w)^x) c
      (fun b _ hb => by
        show (if c = b ∧ P then Z else 0) * (2^w)^b = 0
        rw [if_neg (show ¬ (c = b ∧ P) from fun h => hb h.1.symm), Nat.zero_mul])
      (fun h => absurd (Finset.mem_range.mpr hc) h)]
    show (if c = c ∧ P then Z else 0) * (2^w)^c = Z * 2^(c * w)
    rw [if_pos ⟨rfl, hP⟩, ← pow_mul, Nat.mul_comm w c]
  · rw [if_neg hP]
    simp only [packed, word]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (show ¬ (c = b ∧ P) from fun h => hP h.2), Nat.zero_mul]
theorem packed_trunc (w : ℕ) {n m : ℕ} (hmn : m ≤ n) (F : ℕ → ℕ) (hz : ∀ k, m ≤ k → k < n → F k = 0) :
    packed w n F = packed w m F := by
  rw [packed_extend w m (n - m) F, show m + (n - m) = n by omega]
  apply pack_congr
  intro k hk
  by_cases h : k < m
  · rw [if_pos h]
  · rw [if_neg h, hz k (by omega) hk]
theorem packed_and_const {w N c : ℕ} (hw : 0 < w) (F : ℕ → ℕ) (hF : Fits w N F) (hc : c < 2^w) :
    packed w N F &&& (ones w N * c) = packed w N (fun k => F k &&& c) := by
  rw [constant_eq w N c hw]
  exact word_and hw F (fun _ => c) hF (fun _ _ => hc)
theorem slice_mid {lo mid hi s k : ℕ} (hlo : lo < 2^s) (hmid : mid < 2^k) :
    ((lo + 2^s * (mid + 2^k * hi)) >>> s) &&& lowMask k = mid := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hlo, Nat.zero_add,
    and_lowMask, nmod_add_mul, nmod_of_lt hmid]
theorem and_field (x k s : ℕ) : x &&& (lowMask k <<< s) = ((x >>> s) &&& lowMask k) <<< s := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : s ≤ j
  · have e : s + (j - s) = j := by omega
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, SwarSieve.lowMask_bit, hj, e]
  · simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, SwarSieve.lowMask_bit, hj]
theorem low_window {x z K s k : ℕ} (hx : x < 2^K) (hsk : s + k ≤ K) :
    ((x + 2^K * z) >>> s) &&& lowMask k = (x >>> s) &&& lowMask k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, SwarSieve.lowMask_bit]
  by_cases hj : j < k
  · rw [HistSegRec.low_part hx (show s + j < K by omega)]
  · rw [decide_eq_false hj, Bool.and_false, Bool.and_false]
theorem and_zero_shift {X M : ℕ} (hXM : X &&& M = 0) (p k : ℕ) :
    ((X >>> p) &&& lowMask k) &&& ((M >>> p) &&& lowMask k) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e := congrArg (fun z => z.testBit (p + j)) hXM
  simp only [Nat.testBit_and, Nat.zero_testBit] at e
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  cases hx : X.testBit (p + j) <;> cases hm : M.testBit (p + j) <;> simp_all
theorem lt_concat {x y a b : ℕ} (hx : x < 2^a) (hy : y < 2^b) : x + 2^a * y < 2^(a + b) := by
  rw [pow_add]
  have h1 : 2^a * (y + 1) ≤ 2^a * 2^b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hy)
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega
theorem YwQ_packed (q rb h : ℕ) (cnt : ℕ → ℕ → ℕ) :
    YwQ q rb h cnt = packed (rb * 2^h) 8 (cwQ q (2^h / 8) cnt) := by
  unfold YwQ
  generalize cwQ q (2^h / 8) cnt = f
  generalize (2:ℕ)^h = n
  simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.shiftLeft_eq]
  ring
theorem lt256 {cnt : ℕ → ℕ → ℕ} (hc : ∀ a i, cnt a i < 256) (a i : ℕ) : cnt a i < 2^8 :=
  lt_of_lt_of_le (hc a i) (by norm_num)
theorem cwQ_lt {q m : ℕ} (hq : q ≤ 128) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) (t : ℕ) :
    cwQ q m cnt t < 2^(128 * (8 * m)) := by
  have h1 := packed_lt 8 (q * m) (fun f => cnt (f / m) (t * m + Nat.mod f m)) (fun f _ => lt256 hc _ _)
  have e : 8 * (q * m) ≤ 128 * (8 * m) := by
    have := Nat.mul_le_mul_right m hq
    calc 8 * (q * m) ≤ 8 * (128 * m) := Nat.mul_le_mul_left 8 this
      _ = 128 * (8 * m) := by ring
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) e)
theorem cwQ_rows (q m : ℕ) (hm : 0 < m) (cnt : ℕ → ℕ → ℕ) (t : ℕ) :
    cwQ q m cnt t = packed (8 * m) q (fun r => packed 8 m (fun v => cnt r (t * m + v))) :=
  (packed_blocks 8 m hm (fun r v => cnt r (t * m + v)) q).symm
theorem blk_eq {q h m t : ℕ} (hm8 : 2^h = 8 * m) (hq : q ≤ 128) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256)
    (ht : t < 8) : Pilot.SegP.blk h t (packed (128 * (8 * m)) 8 (cwQ q m cnt)) = cwQ q m cnt t := by
  have hf : Fits (128 * (8 * m)) 8 (cwQ q m cnt) := fun t _ => cwQ_lt hq cnt hc t
  unfold Pilot.SegP.blk
  rw [HistSegRec.lowMask_link, Nat.one_shiftLeft, hm8, show t * 128 * (8 * m) = 128 * (8 * m) * t + 0 by ring,
    HistSegRec.lane_extract (s := 0) (k := 128 * (8 * m)) (cwQ q m cnt) hf ht (by omega), Nat.shiftRight_zero,
    and_lowMask, nmod_of_lt (cwQ_lt hq cnt hc t)]
theorem rowP_def (h a Y : ℕ) : Pilot.SegP.rowP h a Y =
    packed (1 <<< h) 8 (fun t => (Pilot.SegP.blk h t Y >>> (a * (1 <<< h))) &&& Pilot.lowMask (1 <<< h)) := by
  rw [HistSegRec.packed_eight_shift]
  rfl
theorem rowP_eq {q h a : ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (ha : a < q) (cnt : ℕ → ℕ → ℕ)
    (hc : ∀ a i, cnt a i < 256) : Pilot.SegP.rowP h a (YwQ q 128 h cnt) = packed 8 (2^h) (cnt a) := by
  obtain ⟨hm8, hm⟩ := HistSegRec.two_pow_eight h3
  rw [rowP_def, Nat.one_shiftLeft, YwQ_packed]
  generalize hmd : 2^h / 8 = m at hm8 hm ⊢
  have hr : ∀ t, Fits (8 * m) q (fun r => packed 8 m (fun v => cnt r (t * m + v))) := fun t r _ =>
    packed_lt 8 m _ (fun v _ => lt256 hc _ _)
  have hseg : ∀ t < 8, (Pilot.SegP.blk h t (packed (128 * (8 * m)) 8 (cwQ q m cnt)) >>> (a * (8 * m))) &&&
      Pilot.lowMask (8 * m) = packed 8 m (fun v => cnt a (t * m + v)) := by
    intro t ht
    rw [blk_eq hm8 hq cnt hc ht, cwQ_rows q m hm cnt t, HistSegRec.lowMask_link,
      show a * (8 * m) = 8 * m * a + 0 by ring,
      HistSegRec.lane_extract (s := 0) (k := 8 * m) _ (hr t) ha (by omega), Nat.shiftRight_zero, and_lowMask,
      nmod_of_lt (packed_lt 8 m _ (fun v _ => lt256 hc _ _))]
  rw [hm8]
  refine (pack_congr (8 * m) 8 hseg).trans ?_
  exact (packed_blocks 8 m hm (fun t v => cnt a (t * m + v)) 8).trans (pack_congr _ _ (fun u _ => by
    show cnt a (u / m * m + Nat.mod u m) = cnt a u
    have e := nmod_add_div u m
    rw [show u / m * m + Nat.mod u m = u by rw [Nat.mul_comm]; omega]))
theorem byte_Y {q m t a v : ℕ} (hm : 0 < m) (hq : q ≤ 128) (ht : t < 8) (ha : a < q) (hv : v < m)
    (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) :
    (packed (128 * (8 * m)) 8 (cwQ q m cnt) >>> (128 * (8 * m) * t + 8 * (a * m + v))) &&& lowMask 8 =
      cnt a (t * m + v) := by
  have hf : Fits (128 * (8 * m)) 8 (cwQ q m cnt) := fun t _ => cwQ_lt hq cnt hc t
  have hav : a * m + v < q * m := by
    have h1 : (a + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hsk : 8 * (a * m + v) + 8 ≤ 128 * (8 * m) := by
    have : q * m ≤ 128 * m := Nat.mul_le_mul_right m hq
    omega
  rw [HistSegRec.lane_extract (s := 8 * (a * m + v)) (k := 8) (cwQ q m cnt) hf ht hsk]
  have hF : Fits 8 (q * m) (fun f => cnt (f / m) (t * m + Nat.mod f m)) := fun f _ => lt256 hc _ _
  unfold cwQ
  rw [show 8 * (a * m + v) = 8 * (a * m + v) + 0 from rfl,
    HistSegRec.lane_extract (s := 0) (k := 8) _ hF hav (by norm_num), Nat.shiftRight_zero, and_lowMask,
    nmod_of_lt (lt256 hc _ _)]
  have e1 : (a * m + v) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hv, Nat.zero_add]
  have e2 : Nat.mod (a * m + v) m = v := by
    rw [Nat.add_comm, nmod_add_mul_right, nmod_of_lt hv]
  rw [e1, e2]
theorem byte_M {N u c : ℕ} (hu : u < N) (hc : c < 2^8) :
    ((ones 8 N * c) >>> (8 * u)) &&& lowMask 8 = c := by
  rw [constant_eq 8 N c (by norm_num), show 8 * u = 8 * u + 0 from rfl,
    HistSegRec.lane_extract (s := 0) (k := 8) (fun _ => c) (fun _ _ => hc) hu (by norm_num), Nat.shiftRight_zero,
    and_lowMask, nmod_of_lt hc]
theorem mask_and {q h c : ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256)
    (hcl : c < 2^8) (hm : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * c) = 0) :
    ∀ a < q, ∀ i < 2^h, cnt a i &&& c = 0 := by
  intro a ha i hi
  obtain ⟨hm8, hm0⟩ := HistSegRec.two_pow_eight h3
  rw [YwQ_packed] at hm
  generalize hmd : 2^h / 8 = m at hm8 hm0 hm
  rw [hm8] at hm hi
  have ht : i / m < 8 := (Nat.div_lt_iff_lt_mul hm0).mpr hi
  have hv : Nat.mod i m < m := nmod_lt i hm0
  have hav : a * m + Nat.mod i m < q * m := by
    have h1 : (a + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have e := and_zero_shift hm (128 * (8 * m) * (i / m) + 8 * (a * m + Nat.mod i m)) 8
  rw [byte_Y hm0 hq ht ha hv cnt hc] at e
  have hu : 128 * m * (i / m) + a * m + Nat.mod i m < 128 * (8 * m) := by
    have h1 : 128 * m * (i / m) ≤ 128 * m * 7 := Nat.mul_le_mul_left _ (by omega)
    have h2 : q * m ≤ 128 * m := Nat.mul_le_mul_right m hq
    omega
  rw [show 128 * (8 * m) * (i / m) + 8 * (a * m + Nat.mod i m) =
      8 * (128 * m * (i / m) + a * m + Nat.mod i m) by ring, byte_M hu hcl] at e
  have ei : i / m * m + Nat.mod i m = i := by
    have := nmod_add_div i m
    rw [Nat.mul_comm] at this
    omega
  rw [ei] at e
  exact e
set_option maxRecDepth 100000 in
theorem lt64_of_and : ∀ x < 256, x &&& 192 = 0 → x < 64 := by decide +kernel
set_option maxRecDepth 100000 in
theorem lt128_of_and : ∀ x < 256, x &&& 128 = 0 → x < 128 := by decide +kernel
theorem mask_small {q h : ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256)
    (hm : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0) : ∀ a < q, ∀ i < 2^h, cnt a i < 64 :=
  fun a ha i hi => lt64_of_and _ (hc a i) (mask_and h3 hq cnt hc (by norm_num) hm a ha i hi)
theorem mask_smallU {q h : ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256)
    (hm : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 128) = 0) : ∀ a < q, ∀ i < 2^h, cnt a i < 128 :=
  fun a ha i hi => lt128_of_and _ (hc a i) (mask_and h3 hq cnt hc (by norm_num) hm a ha i hi)
def gF (h : ℕ) (f : ℕ → ℕ) (rho p : ℕ) : ℕ := if rho ≤ p ∧ p - rho < 2^h then f (p - rho) else 0
theorem gB_gF (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho a p : ℕ) : gB h cnt rho a p = gF h (cnt a) rho p := rfl
theorem gF_lt {h : ℕ} {f : ℕ → ℕ} {B : ℕ} (hf : ∀ i, f i < B) (hB : 0 < B) (rho p : ℕ) : gF h f rho p < B := by
  unfold gF
  split_ifs
  · exact hf _
  · exact hB
theorem gF_far {h : ℕ} (f : ℕ → ℕ) {rho p : ℕ} (hp : 2^h + rho ≤ p) : gF h f rho p = 0 := by
  unfold gF
  rw [if_neg (show ¬ (rho ≤ p ∧ p - rho < 2^h) by omega)]
theorem gB_lt_pow {h fs : ℕ} {cnt : ℕ → ℕ → ℕ} (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (rho a p : ℕ) :
    gB h cnt rho a p < 2^fs := by
  have h1 : gF h (cnt a) rho p < 256 := gF_lt (fun i => hc a i) (by norm_num) rho p
  have h2 : (256:ℕ) ≤ 2^fs := le_trans (by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hfs)
  exact lt_of_lt_of_le h1 h2
theorem fit3 {fs W : ℕ} (hW : 3 * fs ≤ W) (g : ℕ → ℕ) (hg : ∀ r < 3, g r < 2^fs) : packed fs 3 g < 2^W :=
  lt_of_lt_of_le (packed_lt fs 3 g hg) (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem shift_rows {h rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (f : ℕ → ℕ) :
    packed 8 (2^h) f <<< (8 * rho) = packed 24 (2^(h-1)) (fun k => packed 8 3 (fun r => gF h f rho (3 * k + r))) := by
  obtain ⟨hN, h4⟩ := pow_half h3
  rw [Nat.shiftLeft_eq, packed_shift, packed_extend 8 (rho + 2^h) (2^(h-1) * 3 - (rho + 2^h)),
    show rho + 2^h + (2^(h-1) * 3 - (rho + 2^h)) = 2^(h-1) * 3 by omega, show (24:ℕ) = 8 * 3 by norm_num,
    packed_blocks 8 3 (by norm_num) (fun k r => gF h f rho (3 * k + r)) (2^(h-1))]
  apply pack_congr
  intro u _
  show _ = gF h f rho (3 * (u / 3) + Nat.mod u 3)
  rw [show 3 * (u / 3) + Nat.mod u 3 = u by have := nmod_add_div u 3; omega]
  unfold gF
  by_cases h1 : rho ≤ u ∧ u - rho < 2^h
  · rw [if_pos h1, if_pos (show u < rho + 2^h by omega), if_pos h1.1]
  · rw [if_neg h1]
    by_cases h2 : u < rho + 2^h
    · rw [if_pos h2, if_neg (show ¬ rho ≤ u by omega)]
    · rw [if_neg h2]
def triB (fs N t : ℕ) : ℕ :=
  (t &&& (ones 32 N * 255)) + ((t &&& (ones 32 N * (255 <<< 8))) <<< (fs - 8)) +
    ((t &&& (ones 32 N * (255 <<< 16))) <<< (2 * fs - 16))
theorem triR_def (h fs rho R : ℕ) :
    Pilot.SegP.triR h fs rho R = triB fs (2^(h-1)) (Swar.spreadRows 24 32 (h-1) (h-1) (R <<< (8 * rho))) := by
  unfold Pilot.SegP.triR triB
  simp only [HistSegRec.natStrict_link, strict_eq, HistSegRec.spreadRows_link, HistSegRec.ones_link,
    Nat.one_shiftLeft]
theorem byte3 (g : ℕ → ℕ) (hg : ∀ r, g r < 256) (r : ℕ) (hr : r < 3) :
    packed 8 3 g &&& (lowMask 8 <<< (8 * r)) = g r <<< (8 * r) := by
  have hfit : Fits 8 3 g := fun r _ => lt_of_lt_of_le (hg r) (by norm_num)
  have e := HistSegRec.lane_extract (s := 0) (k := 8) g hfit hr (by norm_num)
  rw [Nat.add_zero, Nat.shiftRight_zero] at e
  rw [and_field, e, and_lowMask, nmod_of_lt (hfit r hr)]
theorem lowMask8 : lowMask 8 = 255 := by norm_num [lowMask_eq]
theorem lane0 (g : ℕ → ℕ) (hg : ∀ r, g r < 256) : packed 8 3 g &&& 255 = g 0 := by
  have e := byte3 g hg 0 (by norm_num)
  rw [show 8 * 0 = 0 from rfl, Nat.shiftLeft_zero, Nat.shiftLeft_zero, lowMask8] at e
  exact e
theorem lane1 (g : ℕ → ℕ) (hg : ∀ r, g r < 256) : packed 8 3 g &&& (255 <<< 8) = g 1 <<< 8 := by
  have e := byte3 g hg 1 (by norm_num)
  rw [show 8 * 1 = 8 from rfl, lowMask8] at e
  exact e
theorem lane2 (g : ℕ → ℕ) (hg : ∀ r, g r < 256) : packed 8 3 g &&& (255 <<< 16) = g 2 <<< 16 := by
  have e := byte3 g hg 2 (by norm_num)
  rw [show 8 * 2 = 16 from rfl, lowMask8] at e
  exact e
theorem shl_pow (x a b : ℕ) (hab : a ≤ b) : (x <<< a) * 2^(b - a) = x * 2^b := by
  rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hab]
theorem triB_eq {fs N : ℕ} (hfs : 8 ≤ fs) (G : ℕ → ℕ → ℕ) (hG : ∀ k r, G k r < 256) :
    triB fs N (packed 32 N (fun k => packed 8 3 (G k))) = packed 32 N (fun k => packed fs 3 (G k)) := by
  have hfit : Fits 32 N (fun k => packed 8 3 (G k)) := fun k _ =>
    lt_of_lt_of_le (packed_lt 8 3 (G k) (fun r _ => lt_of_lt_of_le (hG k r) (by norm_num))) (by norm_num)
  have t0 : packed 32 N (fun k => packed 8 3 (G k)) &&& (ones 32 N * 255) = packed 32 N (fun k => G k 0) := by
    rw [packed_and_const (c := 255) (by norm_num) _ hfit (by norm_num)]
    exact pack_congr _ _ (fun k _ => lane0 (G k) (hG k))
  have t1 : packed 32 N (fun k => packed 8 3 (G k)) &&& (ones 32 N * (255 <<< 8)) =
      packed 32 N (fun k => G k 1 <<< 8) := by
    rw [packed_and_const (c := 255 <<< 8) (by norm_num) _ hfit (by norm_num)]
    exact pack_congr _ _ (fun k _ => lane1 (G k) (hG k))
  have t2 : packed 32 N (fun k => packed 8 3 (G k)) &&& (ones 32 N * (255 <<< 16)) =
      packed 32 N (fun k => G k 2 <<< 16) := by
    rw [packed_and_const (c := 255 <<< 16) (by norm_num) _ hfit (by norm_num)]
    exact pack_congr _ _ (fun k _ => lane2 (G k) (hG k))
  unfold triB
  rw [t0, t1, t2, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pack_scale, pack_scale, pack_add, pack_add]
  apply pack_congr
  intro k _
  rw [packed_three, shl_pow _ 8 fs hfs, shl_pow _ 16 (2 * fs) (by omega)]
theorem triR_eq {h fs rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs) (f : ℕ → ℕ) (hf : ∀ i, f i < 256) :
    Pilot.SegP.triR h fs rho (packed 8 (2^h) f) =
      packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r => gF h f rho (3 * k + r))) := by
  have hG : ∀ p, gF h f rho p < 256 := gF_lt hf (by norm_num) rho
  rw [triR_def, shift_rows h3 hrho f,
    Swar.spreadRows_eq (n := 24) (Q := 32) (by norm_num) (by norm_num) (h - 1)
      (fun k => packed 8 3 (fun r => gF h f rho (3 * k + r)))
      (fun k _ => packed_lt 8 3 _ (fun r _ => lt_of_lt_of_le (hG _) (by norm_num)))]
  exact triB_eq hfs (fun k r => gF h f rho (3 * k + r)) (fun k r => hG _)
theorem tri_eq {q h fs rho a : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs) (hq : q ≤ 128) (ha : a < q)
    (cnt : ℕ → ℕ → ℕ) (hc : ∀ a i, cnt a i < 256) :
    Pilot.SegP.tri h fs rho (YwQ q 128 h cnt) a =
      packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r => gB h cnt rho a (3 * k + r))) := by
  show Pilot.SegP.triR h fs rho (Pilot.SegP.rowP h a (YwQ q 128 h cnt)) = _
  rw [rowP_eq h3 hq ha cnt hc]
  exact triR_eq h3 hrho hfs (cnt a) (fun i => hc a i)
end CutSound.SegPSem
end
section
namespace CutSound.SegPSem
open CutSound.Word CutSound.SwarWord CutSound.SegQ
def cntS (b : ℕ) (ng : Bool) : List (ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | (_, c, g) :: r => (if c = b ∧ g = ng then 1 else 0) + cntS b ng r
def slotOk (fs bia : ℕ) (es : List (ℕ × ℕ × Bool)) (b : ℕ) : Bool :=
  if bia = 0 then decide (63 * cntS b false es < 2^fs)
  else decide (63 * cntS b false es < 2^(fs - 1)) && decide (63 * cntS b true es ≤ 2^(fs - 1))
def partOk (q : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool) → Bool
  | (hs, w, fs, _, bia, es) =>
    decide (8 ≤ fs) && decide (3 * fs ≤ 32) && decide (3 * fs ≤ w) && decide (32 ≤ hs * w) &&
      es.all (fun e => decide (e.1 < q) && decide (e.2.1 < hs)) && (List.range hs).all (slotOk fs bia es)
def cfgOkQ (q : ℕ) (cfg : Pilot.SegP.Cfg) : Bool := cfg.all (partOk q)
theorem partOk_iff {q hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    8 ≤ fs ∧ 3 * fs ≤ 32 ∧ 3 * fs ≤ w ∧ 32 ≤ hs * w ∧ (∀ e ∈ es, e.1 < q ∧ e.2.1 < hs) ∧
      ∀ b, b < hs → slotOk fs bia es b = true := by
  simp only [partOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hX
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hX
  exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem slot_bounds {fs bia b : ℕ} {es : List (ℕ × ℕ × Bool)} (h : slotOk fs bia es b = true) :
    (bia = 0 → 63 * cntS b false es < 2^fs) ∧
      (bia ≠ 0 → 63 * cntS b false es < 2^(fs - 1) ∧ 63 * cntS b true es ≤ 2^(fs - 1)) := by
  unfold slotOk at h
  by_cases hb : bia = 0
  · rw [if_pos hb, decide_eq_true_eq] at h
    exact ⟨fun _ => h, fun h' => absurd hb h'⟩
  · rw [if_neg hb, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact ⟨fun h' => absurd h' hb, fun _ => h⟩
theorem gB_le {q h : ℕ} {cnt : ℕ → ℕ → ℕ} (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) {a : ℕ} (ha : a < q)
    (rho p : ℕ) : gB h cnt rho a p ≤ 63 := by
  unfold gB
  split_ifs with hp
  · have := h64 a ha (p - rho) hp.2
    omega
  · omega
theorem gB_nonreal {h : ℕ} {cnt : ℕ → ℕ → ℕ} (hlast : ∀ a, cnt a (2^h - 1) = 0) {rho a p : ℕ}
    (hp : ¬ (rho ≤ p ∧ p - rho < 2^h - 1)) : gB h cnt rho a p = 0 := by
  unfold gB
  split_ifs with h1
  · have e : p - rho = 2^h - 1 := by omega
    rw [e, hlast]
  · rfl
theorem sumB_le {q h : ℕ} {cnt : ℕ → ℕ → ℕ} (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) {rho b p : ℕ} (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.1 < q) → sumB h cnt rho b p ng es ≤ 63 * cntS b ng es
  | [], _ => by simp [sumB, cntS]
  | (a, c, g) :: rest, hes => by
    have ha : a < q := hes (a, c, g) List.mem_cons_self
    have ih := sumB_le h64 (rho := rho) (b := b) (p := p) ng rest (fun e he => hes e (List.mem_cons_of_mem _ he))
    have hg := gB_le h64 ha rho p
    simp only [sumB, cntS]
    split_ifs <;> omega
theorem sumB_zero {h : ℕ} {cnt : ℕ → ℕ → ℕ} {rho b p : ℕ} (ng : Bool) (hz : ∀ a, gB h cnt rho a p = 0) :
    ∀ es : List (ℕ × ℕ × Bool), sumB h cnt rho b p ng es = 0
  | [] => rfl
  | (a, c, g) :: rest => by
    simp [sumB, hz a, sumB_zero ng hz rest]
theorem digP_far {h fs bia rho p : ℕ} (cnt : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ × Bool)) (b : ℕ)
    (hp : 2^h + rho ≤ p) : digP h fs bia rho cnt es b p = 0 := by
  have hz : ∀ ng, sumB h cnt rho b p ng es = 0 := fun ng => sumB_zero ng (fun a => gF_far (cnt a) hp) es
  unfold digP
  rw [hz false, hz true]
  split_ifs <;> omega
theorem digP_lt {q h fs bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hes : ∀ e ∈ es, e.1 < q) {b : ℕ} (hs : slotOk fs bia es b = true)
    (hfs : 1 ≤ fs) (p : ℕ) : digP h fs bia rho cnt es b p < 2^fs := by
  obtain ⟨h0, h1⟩ := slot_bounds hs
  have hP := sumB_le h64 (rho := rho) (b := b) (p := p) false es hes
  have e2 : 2^fs = 2 * 2^(fs - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold digP
  split_ifs with hb hr
  · exact lt_of_le_of_lt hP (h0 hb)
  · have := (h1 hb).1
    omega
  · have := (h1 hb).1
    omega
theorem lane_cons {w hs fs c : ℕ} (hc : c < hs) (P : Prop) [Decidable P] (X : ℕ → ℕ) (Y : ℕ → ℕ → ℕ) :
    packed w hs (fun b => packed fs 3 (fun r => (if c = b ∧ P then X r else 0) + Y b r)) =
      (if P then packed fs 3 X * 2^(c * w) else 0) + packed w hs (fun b => packed fs 3 (Y b)) := by
  have e1 : ∀ b, packed fs 3 (fun r => (if c = b ∧ P then X r else 0) + Y b r) =
      (if c = b ∧ P then packed fs 3 X else 0) + packed fs 3 (Y b) := by
    intro b
    by_cases hb : c = b ∧ P
    · simp only [if_pos hb]
      exact (pack_add fs 3 X (Y b)).symm
    · simp only [if_neg hb, Nat.zero_add]
  rw [pack_congr w hs (f := fun b => packed fs 3 (fun r => (if c = b ∧ P then X r else 0) + Y b r))
    (g := fun b => (if c = b ∧ P then packed fs 3 X else 0) + packed fs 3 (Y b)) (fun b _ => e1 b), ← pack_add,
    packed_single_and hc P]
theorem nest_add (W w hs fs N : ℕ) (A B : ℕ → ℕ → ℕ → ℕ) :
    packed W N (fun k => packed w hs (fun b => packed fs 3 (A k b))) +
      packed W N (fun k => packed w hs (fun b => packed fs 3 (B k b))) =
    packed W N (fun k => packed w hs (fun b => packed fs 3 (fun r => A k b r + B k b r))) := by
  rw [pack_add]
  apply pack_congr
  intro k _
  rw [pack_add]
  apply pack_congr
  intro b _
  rw [pack_add]
theorem nest_sub (W w hs fs N : ℕ) (A B : ℕ → ℕ → ℕ → ℕ) (hle : ∀ k < N, ∀ b < hs, ∀ r < 3, B k b r ≤ A k b r) :
    packed W N (fun k => packed w hs (fun b => packed fs 3 (A k b))) -
      packed W N (fun k => packed w hs (fun b => packed fs 3 (B k b))) =
    packed W N (fun k => packed w hs (fun b => packed fs 3 (fun r => A k b r - B k b r))) := by
  rw [pack_sub W N (fun k => packed w hs (fun b => packed fs 3 (A k b)))
    (fun k => packed w hs (fun b => packed fs 3 (B k b)))
    (fun k hk => packed_mono w hs (fun b hb => packed_mono fs 3 (fun r hr => hle k hk b hb r hr)))]
  apply pack_congr
  intro k hk
  show packed w hs (fun b => packed fs 3 (A k b)) - packed w hs (fun b => packed fs 3 (B k b)) = _
  rw [pack_sub w hs (fun b => packed fs 3 (A k b)) (fun b => packed fs 3 (B k b))
    (fun b hb => packed_mono fs 3 (fun r hr => hle k hk b hb r hr))]
  apply pack_congr
  intro b hb
  show packed fs 3 (A k b) - packed fs 3 (B k b) = _
  rw [pack_sub fs 3 (A k b) (B k b) (fun r hr => hle k hk b hb r hr)]
theorem toPartW {h hs w fs bia rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (cnt : ℕ → ℕ → ℕ)
    (es : List (ℕ × ℕ × Bool)) (E : ℕ → ℕ → ℕ → ℕ) (hE : ∀ k b r, E k b r = digP h fs bia rho cnt es b (3 * k + r)) :
    packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun b => packed fs 3 (E k b))) = partW h hs w fs bia rho cnt es := by
  have hz : ∀ k, nlQ h ≤ k → k < 2^(h-1) → packed w hs (fun b => packed fs 3 (E k b)) = 0 := by
    intro k hk _
    have e : ∀ b r, E k b r = 0 := fun b r => by
      rw [hE]
      exact digP_far cnt es b (by have := nlQ_ge h; omega)
    rw [pack_congr w hs (f := fun b => packed fs 3 (E k b)) (g := fun _ => 0) (fun b _ => by
      show packed fs 3 (E k b) = 0
      rw [pack_congr fs 3 (f := E k b) (g := fun _ => 0) (fun r _ => e b r)]
      exact packed_zeros fs 3)]
    exact packed_zeros w hs
  rw [packed_trunc (hs * w) (nlQ_le h3) _ hz]
  unfold partW
  apply pack_congr
  intro k _
  apply pack_congr
  intro b _
  apply pack_congr
  intro r _
  exact hE k b r
theorem half_eq {q h hs w fs rho a b : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (hfs3 : 3 * fs ≤ 32) (hQ : 32 ≤ hs * w) (ha : a < q) :
    Pilot.SegP.half h hs w fs rho (YwQ q 128 h cnt) a b =
      packed (hs * w) (2^(h-1)) (fun k => packed fs 3 (fun r => gB h cnt rho a (3 * k + r)) * 2^(b * w)) := by
  have hfit : Fits 32 (2^(h-1)) (fun k => packed fs 3 (fun r => gB h cnt rho a (3 * k + r))) := fun k _ =>
    fit3 hfs3 _ (fun r _ => gB_lt_pow hc hfs _ _ _)
  unfold Pilot.SegP.half
  rw [HistSegRec.spreadRows_link, tri_eq h3 hrho hfs hq ha cnt hc,
    Swar.spreadRows_eq (n := 32) (Q := hs * w) (by norm_num) hQ (h - 1) _ hfit, Nat.shiftLeft_eq, pack_scale]
theorem sumE_eq {q h hs w fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (hfs3 : 3 * fs ≤ 32) (hQ : 32 ≤ hs * w) (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.1 < q ∧ e.2.1 < hs) →
      Pilot.SegP.sumE h hs w fs rho (YwQ q 128 h cnt) ng es =
        packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun b => packed fs 3 (fun r => sumB h cnt rho b (3 * k + r) ng es)))
  | [], _ => by
    simp [Pilot.SegP.sumE, sumB, packed, word]
  | (a, c, g) :: rest, hes => by
    have ha : a < q ∧ c < hs := hes (a, c, g) List.mem_cons_self
    have ih := sumE_eq h3 hrho hq hc hfs hfs3 hQ ng rest (fun e he => hes e (List.mem_cons_of_mem _ he))
    simp only [Pilot.SegP.sumE, sumB]
    cases hg : (g == ng)
    · simp only [cond_false]
      rw [ih]
      apply pack_congr
      intro k _
      have hne : ¬ (g = ng) := by
        intro e
        rw [e] at hg
        simp at hg
      rw [lane_cons ha.2 (g = ng), if_neg hne, Nat.zero_add]
    · simp only [cond_true]
      have heq : g = ng := by simpa using hg
      rw [half_eq h3 hrho hq hc hfs hfs3 hQ ha.1, ih, pack_add]
      apply pack_congr
      intro k _
      rw [lane_cons ha.2 (g = ng), if_pos heq]
theorem triS_eq {q h fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (b : ℕ) (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.1 < q) →
      Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) b ng es =
        packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r => sumB h cnt rho b (3 * k + r) ng es))
  | [], _ => by
    simp [Pilot.SegP.triS, sumB, packed, word]
  | (a, c, g) :: rest, hes => by
    have ha : a < q := hes (a, c, g) List.mem_cons_self
    have ih := triS_eq h3 hrho hq hc hfs b ng rest (fun e he => hes e (List.mem_cons_of_mem _ he))
    simp only [Pilot.SegP.triS, sumB]
    cases hcg : (c == b && g == ng)
    · simp only [cond_false]
      rw [ih]
      have hn : ¬ (c = b ∧ g = ng) := by
        intro e
        rw [e.1, e.2] at hcg
        simp at hcg
      apply pack_congr
      intro k _
      apply pack_congr
      intro r' _
      rw [if_neg hn, Nat.zero_add]
    · simp only [cond_true]
      have hy : c = b ∧ g = ng := by simpa using hcg
      rw [tri_eq h3 hrho hfs hq ha cnt hc, ih, pack_add]
      apply pack_congr
      intro k _
      rw [pack_add]
      apply pack_congr
      intro r' _
      rw [if_pos hy]
theorem sumS_eq {q h hs w fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (hfs3 : 3 * fs ≤ 32) (hQ : 32 ≤ hs * w) (ng : Bool)
    (es : List (ℕ × ℕ × Bool)) (hes : ∀ e ∈ es, e.1 < q) (hsm : ∀ b < hs, ∀ p, sumB h cnt rho b p ng es < 2^fs) :
    ∀ k, k ≤ hs → Pilot.SegP.sumS h hs w fs rho (YwQ q 128 h cnt) ng es k =
      packed (hs * w) (2^(h-1)) (fun k' => packed w k (fun b => packed fs 3 (fun r => sumB h cnt rho b (3 * k' + r) ng es)))
  | 0, _ => by
    simp [Pilot.SegP.sumS, packed, word]
  | k + 1, hk => by
    have hfit : Fits 32 (2^(h-1)) (fun k' => packed fs 3 (fun r => sumB h cnt rho k (3 * k' + r) ng es)) :=
      fun k' _ => fit3 hfs3 _ (fun r _ => hsm k (by omega) _)
    simp only [Pilot.SegP.sumS]
    rw [HistSegRec.spreadRows_link, triS_eq h3 hrho hq hc hfs k ng es hes,
      Swar.spreadRows_eq (n := 32) (Q := hs * w) (by norm_num) hQ (h - 1) _ hfit, Nat.shiftLeft_eq, pack_scale,
      sumS_eq h3 hrho hq hc hfs hfs3 hQ ng es hes hsm k (by omega), pack_add]
    apply pack_congr
    intro k' _
    rw [packed_succ w k]
    ring
theorem biasH_eq {h hs w fs rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs) (hfs3 : 3 * fs ≤ 32)
    (hQ : 32 ≤ hs * w) (hw : 0 < w) :
    Pilot.SegP.biasH h hs w fs rho = packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun _ => packed fs 3 (fun r =>
      if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0))) := by
  have hind : ∀ i, (fun i => if i < 2^h - 1 then 1 else 0) i < 256 := fun i => by
    dsimp only
    split_ifs <;> norm_num
  have hones : ones 8 (2^h - 1) = packed 8 (2^h) (fun i => if i < 2^h - 1 then 1 else 0) := by
    rw [ones_eq 8 (2^h - 1) (by norm_num), packed_extend 8 (2^h - 1) 1, Nat.sub_add_cancel Nat.one_le_two_pow]
  have hG : ∀ p, gF h (fun i => if i < 2^h - 1 then 1 else 0) rho p < 2^fs := by
    intro p
    have h1 : gF h (fun i => if i < 2^h - 1 then 1 else 0) rho p < 256 := gF_lt hind (by norm_num) rho p
    have h2 : (256:ℕ) ≤ 2^fs := le_trans (by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hfs)
    omega
  have hfit : Fits 32 (2^(h-1))
      (fun k => packed fs 3 (fun r => gF h (fun i => if i < 2^h - 1 then 1 else 0) rho (3 * k + r))) :=
    fun k _ => fit3 hfs3 _ (fun r _ => hG _)
  unfold Pilot.SegP.biasH
  rw [HistSegRec.spreadRows_link, HistSegRec.ones_link, HistSegRec.ones_link, Nat.one_shiftLeft, hones,
    triR_eq h3 hrho hfs _ hind, Swar.spreadRows_eq (n := 32) (Q := hs * w) (by norm_num) hQ (h - 1) _ hfit,
    Nat.shiftLeft_eq, constant_eq w hs _ hw, pack_scale]
  apply pack_congr
  intro k _
  rw [scale_pack]
  apply pack_congr
  intro b _
  rw [pack_scale]
  apply pack_congr
  intro r _
  simp only [gF]
  split_ifs <;> omega
theorem part_def (h hs w fs mode bia rho Y : ℕ) (es : List (ℕ × ℕ × Bool)) :
    Pilot.SegP.part h hs w fs mode bia rho Y es =
      bif bia == 0 then
        (bif mode == 0 then Pilot.SegP.sumE h hs w fs rho Y false es else Pilot.SegP.sumS h hs w fs rho Y false es hs)
      else ((bif mode == 0 then Pilot.SegP.sumE h hs w fs rho Y false es
          else Pilot.SegP.sumS h hs w fs rho Y false es hs) + Pilot.SegP.biasH h hs w fs rho) -
        (bif mode == 0 then Pilot.SegP.sumE h hs w fs rho Y true es else Pilot.SegP.sumS h hs w fs rho Y true es hs) :=
  rfl
theorem signW_eq {q h hs w fs mode rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (hfs3 : 3 * fs ≤ 32) (hQ : 32 ≤ hs * w) (ng : Bool)
    (es : List (ℕ × ℕ × Bool)) (hes : ∀ e ∈ es, e.1 < q ∧ e.2.1 < hs)
    (hsm : ∀ b < hs, ∀ p, sumB h cnt rho b p ng es < 2^fs) :
    (bif mode == 0 then Pilot.SegP.sumE h hs w fs rho (YwQ q 128 h cnt) ng es
      else Pilot.SegP.sumS h hs w fs rho (YwQ q 128 h cnt) ng es hs) =
      packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun b => packed fs 3 (fun r => sumB h cnt rho b (3 * k + r) ng es))) := by
  cases (mode == 0)
  · exact sumS_eq h3 hrho hq hc hfs hfs3 hQ ng es (fun e he => (hes e he).1) hsm hs (le_refl hs)
  · exact sumE_eq h3 hrho hq hc hfs hfs3 hQ ng es hes
theorem part_eq {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    Pilot.SegP.part h hs w fs mode bia rho (YwQ q 128 h cnt) es = partW h hs w fs bia rho cnt es := by
  obtain ⟨hfs, hfs3, hfsw, hQ, hes, hslot⟩ := partOk_iff hX
  have hw : 0 < w := by omega
  have hes1 : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have e2 : 2^fs = 2 * 2^(fs - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hsmF : ∀ b < hs, ∀ p, sumB h cnt rho b p false es < 2^fs := fun b hb p => by
    have h1 := sumB_le h64 (rho := rho) (b := b) (p := p) false es hes1
    obtain ⟨h0, h1'⟩ := slot_bounds (hslot b hb)
    by_cases hb0 : bia = 0
    · exact lt_of_le_of_lt h1 (h0 hb0)
    · have := (h1' hb0).1
      omega
  rw [part_def]
  cases hb0 : (bia == 0)
  · have hbia : bia ≠ 0 := by
      intro e
      rw [e] at hb0
      simp at hb0
    have hsmT : ∀ b < hs, ∀ p, sumB h cnt rho b p true es < 2^fs := fun b hb p => by
      have h1 := sumB_le h64 (rho := rho) (b := b) (p := p) true es hes1
      have := ((slot_bounds (hslot b hb)).2 hbia).2
      have hpos : 0 < 2^(fs - 1) := Nat.two_pow_pos _
      omega
    have hle : ∀ k < 2^(h-1), ∀ b < hs, ∀ r < 3, sumB h cnt rho b (3 * k + r) true es ≤
        sumB h cnt rho b (3 * k + r) false es +
          (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0) := by
      intro k _ b hb r _
      by_cases hreal : rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1
      · rw [if_pos hreal]
        have h1 := sumB_le h64 (rho := rho) (b := b) (p := 3 * k + r) true es hes1
        have h2 := ((slot_bounds (hslot b hb)).2 hbia).2
        omega
      · rw [if_neg hreal, sumB_zero true (fun a => gB_nonreal hlast hreal) es]
        omega
    simp only [cond_false]
    rw [signW_eq h3 hrho hq hc hfs hfs3 hQ false es hes hsmF, signW_eq h3 hrho hq hc hfs hfs3 hQ true es hes hsmT,
      biasH_eq h3 hrho hfs hfs3 hQ hw,
      nest_add (hs * w) w hs fs (2^(h-1)) (fun k b r => sumB h cnt rho b (3 * k + r) false es)
        (fun k _ r => if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0),
      nest_sub (hs * w) w hs fs (2^(h-1))
        (fun k b r => sumB h cnt rho b (3 * k + r) false es +
          (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0))
        (fun k b r => sumB h cnt rho b (3 * k + r) true es) hle]
    exact toPartW h3 hrho cnt es _ (fun k b r => by
      show _ = digP h fs bia rho cnt es b (3 * k + r)
      unfold digP
      rw [if_neg hbia])
  · have hbia : bia = 0 := by simpa using hb0
    simp only [cond_true]
    rw [signW_eq h3 hrho hq hc hfs hfs3 hQ false es hes hsmF]
    exact toPartW h3 hrho cnt es _ (fun k b r => by
      show _ = digP h fs bia rho cnt es b (3 * k + r)
      unfold digP
      rw [if_pos hbia])
theorem recP_eq {q h rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0) :
    ∀ (cfg : Pilot.SegP.Cfg) (off : ℕ), cfgOkQ q cfg = true →
      Pilot.SegP.recP h rho (YwQ q 128 h cnt) off cfg = recW h rho cnt off cfg
  | [], _, _ => rfl
  | (hs, w, fs, mode, bia, es) :: rest, off, hok => by
    simp only [cfgOkQ, List.all_cons, Bool.and_eq_true] at hok
    simp only [Pilot.SegP.recP, recW]
    rw [part_eq h3 hrho hq hc h64 hlast hok.1, nl_link, recP_eq h3 hrho hq hc h64 hlast rest _ hok.2]
theorem partW_lt {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hX : partOk q (hs, w, fs, mode, bia, es) = true) :
    partW h hs w fs bia rho cnt es < 2^(nlQ h * (hs * w)) := by
  obtain ⟨hfs, _, hfsw, _, hes, hslot⟩ := partOk_iff hX
  have hd : ∀ b < hs, ∀ p, digP h fs bia rho cnt es b p < 2^fs := fun b hb p =>
    digP_lt h64 (fun e he => (hes e he).1) (hslot b hb) (by omega) p
  have hslotw : ∀ k b, b < hs → packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)) < 2^w :=
    fun k b hb => fit3 hfsw _ (fun r _ => hd b hb _)
  have hlane : ∀ k, packed w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r))) <
      2^(hs * w) := fun k => by
    have h2 := packed_lt w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)))
      (fun b hb => hslotw k b hb)
    rwa [Nat.mul_comm w hs] at h2
  have h3' := packed_lt (hs * w) (nlQ h)
    (fun k => packed w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r))))
    (fun k _ => hlane k)
  unfold partW
  rwa [Nat.mul_comm (hs * w) (nlQ h)] at h3'
end CutSound.SegPSem
end
section
namespace CutSound.SegPSem
open CutSound.Word CutSound.SwarWord CutSound.SegQ
def tOkQ (q ft : ℕ) (us : List ℕ) : Bool :=
  decide (8 ≤ ft) && us.all (fun a => decide (a < q)) && decide (us.length * 63 < 2^ft)
def uOkQ (q w fs ft : ℕ) (us : List ℕ) : Bool :=
  decide (8 ≤ fs) && decide (3 * fs ≤ w) && decide (8 ≤ ft) && us.all (fun a => decide (a < q)) &&
    decide (us.length * 127 < 2^ft)
theorem tOk_dec {q ft : ℕ} {us : List ℕ} (h : tOkQ q ft us = true) :
    8 ≤ ft ∧ (∀ a ∈ us, a < q) ∧ us.length * 63 < 2^ft := by
  simp only [tOkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem uOk_dec {q w fs ft : ℕ} {us : List ℕ} (h : uOkQ q w fs ft us = true) :
    8 ≤ fs ∧ 3 * fs ≤ w ∧ 8 ≤ ft ∧ (∀ a ∈ us, a < q) ∧ us.length * 127 < 2^ft := by
  simp only [uOkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem pre_q {q rb hu cmin cap : ℕ} (h : Hist.pre q rb hu cmin cap = true) : q ≤ rb := by
  simp only [Hist.pre, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.2
theorem tsl_eq {q h ft : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (hft : 8 ≤ ft) : ∀ us : List ℕ, (∀ a ∈ us, a < q) →
      Pilot.SegP.tsl h ft (YwQ q 128 h cnt) us = tslW h ft us cnt
  | [], _ => by
    simp [Pilot.SegP.tsl, tslW, packed, word]
  | a :: rest, hus => by
    simp only [Pilot.SegP.tsl]
    rw [HistSegRec.spreadRows_link, rowP_eq h3 hq (hus a List.mem_cons_self) cnt hc,
      Swar.spreadRows_eq (n := 8) (Q := ft) (by norm_num) hft h (cnt a) (fun i _ => lt256 hc a i),
      tsl_eq h3 hq hc hft rest (fun b hb => hus b (List.mem_cons_of_mem _ hb))]
    unfold tslW
    rw [pack_add]
    apply pack_congr
    intro i _
    simp only [List.map_cons, List.sum_cons]
theorem sum_le_len {us : List ℕ} (F : ℕ → ℕ) {B : ℕ} (hF : ∀ a ∈ us, F a ≤ B) : (us.map F).sum ≤ us.length * B := by
  induction us with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hF a List.mem_cons_self
    have h2 := ih (fun b hb => hF b (List.mem_cons_of_mem _ hb))
    rw [Nat.add_mul, Nat.one_mul]
    omega
theorem tslW_lt {h ft B : ℕ} {us : List ℕ} {cnt : ℕ → ℕ → ℕ} (hb : ∀ a ∈ us, ∀ i < 2^h, cnt a i ≤ B)
    (hlen : us.length * B < 2^ft) : tslW h ft us cnt < 2^(2^h * ft) := by
  unfold tslW
  have := packed_lt ft (2^h) (fun i => (us.map (fun a => cnt a i)).sum)
    (fun i hi => lt_of_le_of_lt (sum_le_len (fun a => cnt a i) (fun a ha => hb a ha i hi)) hlen)
  rwa [Nat.mul_comm ft (2^h)] at this
def triU1 (w fs N t : ℕ) : ℕ :=
  (t - (t &&& (ones w N * (255 <<< 16)))) + ((t &&& (ones w N * (255 <<< 16))) <<< (2 * fs - 16))
def triU2 (w fs N u : ℕ) : ℕ :=
  (u - (u &&& (ones w N * (255 <<< 8)))) + ((u &&& (ones w N * (255 <<< 8))) <<< (fs - 8))
theorem triU_def (h w fs rho Y a : ℕ) : Pilot.SegP.triU h w fs rho Y a =
    triU2 w fs (2^(h-1)) (triU1 w fs (2^(h-1))
      (Swar.spreadRows 24 w (h-1) (h-1) (Pilot.SegP.rowP h a Y <<< (8 * rho)))) := by
  unfold Pilot.SegP.triU triU2 triU1
  simp only [HistSegRec.natStrict_link, strict_eq, HistSegRec.spreadRows_link, HistSegRec.ones_link,
    Nat.one_shiftLeft]
theorem triU1_eq {w fs N : ℕ} (hfs : 8 ≤ fs) (hw : 24 ≤ w) (G : ℕ → ℕ → ℕ) (hG : ∀ k r, G k r < 256) :
    triU1 w fs N (packed w N (fun k => packed 8 3 (G k))) =
      packed w N (fun k => G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs)) := by
  have hfit : Fits w N (fun k => packed 8 3 (G k)) := fun k _ =>
    lt_of_lt_of_le (packed_lt 8 3 (G k) (fun r _ => lt_of_lt_of_le (hG k r) (by norm_num)))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have t2 : packed w N (fun k => packed 8 3 (G k)) &&& (ones w N * (255 <<< 16)) =
      packed w N (fun k => G k 2 <<< 16) := by
    rw [packed_and_const (c := 255 <<< 16) (by omega) _ hfit
      (lt_of_lt_of_le (show (255 <<< 16 : ℕ) < 2^24 by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))]
    exact pack_congr _ _ (fun k _ => lane2 (G k) (hG k))
  have hle : ∀ k < N, (fun k => G k 2 <<< 16) k ≤ (fun k => packed 8 3 (G k)) k := fun k _ => by
    show G k 2 <<< 16 ≤ packed 8 3 (G k)
    rw [packed_three, Nat.shiftLeft_eq, show 2 * 8 = 16 from rfl]
    omega
  unfold triU1
  rw [t2, pack_sub w N _ _ hle, Nat.shiftLeft_eq, pack_scale, pack_add]
  apply pack_congr
  intro k _
  show packed 8 3 (G k) - (G k 2 <<< 16) + (G k 2 <<< 16) * 2^(2 * fs - 16) =
    G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs)
  rw [shl_pow _ 16 (2 * fs) (by omega), packed_three, Nat.shiftLeft_eq, show 2 * 8 = 16 from rfl]
  omega
theorem lane_mid (g0 g1 g2 fs : ℕ) (h0 : g0 < 256) (h1 : g1 < 256) (hfs : 8 ≤ fs) :
    (g0 + g1 * 2^8 + g2 * 2^(2 * fs)) &&& (255 <<< 8) = g1 <<< 8 := by
  have e : g0 + g1 * 2^8 + g2 * 2^(2 * fs) = g0 + 2^8 * (g1 + 2^8 * (g2 * 2^(2 * fs - 16))) := by
    have p : (2:ℕ)^(2 * fs) = 2^8 * 2^8 * 2^(2 * fs - 16) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [p]
    ring
  rw [e, ← lowMask8, and_field,
    slice_mid (lo := g0) (mid := g1) (s := 8) (k := 8) (lt_of_lt_of_le h0 (by norm_num))
      (lt_of_lt_of_le h1 (by norm_num))]
theorem triU2_eq {w fs N : ℕ} (hfs : 8 ≤ fs) (hw : 2 * fs + 8 ≤ w) (G : ℕ → ℕ → ℕ) (hG : ∀ k r, G k r < 256) :
    triU2 w fs N (packed w N (fun k => G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs))) =
      packed w N (fun k => packed fs 3 (G k)) := by
  have hx : ∀ k, G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs) < 2^w := fun k => by
    have a1 : G k 0 + 2^8 * G k 1 < 2^(8 + 8) :=
      lt_concat (lt_of_lt_of_le (hG k 0) (by norm_num)) (lt_of_lt_of_le (hG k 1) (by norm_num))
    have a2 : G k 0 + 2^8 * G k 1 < 2^(2 * fs) := lt_of_lt_of_le a1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have a3 := lt_concat a2 (lt_of_lt_of_le (hG k 2) (show (256:ℕ) ≤ 2^8 by norm_num))
    have a4 : (2:ℕ)^(2 * fs + 8) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
    have e : G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs) = G k 0 + 2^8 * G k 1 + 2^(2 * fs) * G k 2 := by ring
    rw [e]
    omega
  have hfit : Fits w N (fun k => G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs)) := fun k _ => hx k
  have t1 : packed w N (fun k => G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs)) &&& (ones w N * (255 <<< 8)) =
      packed w N (fun k => G k 1 <<< 8) := by
    rw [packed_and_const (c := 255 <<< 8) (by omega) _ hfit
      (lt_of_lt_of_le (show (255 <<< 8 : ℕ) < 2^16 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact pack_congr _ _ (fun k _ => lane_mid _ _ _ fs (hG k 0) (hG k 1) hfs)
  have hle : ∀ k < N, (fun k => G k 1 <<< 8) k ≤ (fun k => G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs)) k :=
    fun k _ => by
      show G k 1 <<< 8 ≤ G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs)
      rw [Nat.shiftLeft_eq]
      omega
  unfold triU2
  rw [t1, pack_sub w N _ _ hle, Nat.shiftLeft_eq, pack_scale, pack_add]
  apply pack_congr
  intro k _
  show G k 0 + G k 1 * 2^8 + G k 2 * 2^(2 * fs) - (G k 1 <<< 8) + (G k 1 <<< 8) * 2^(fs - 8) = packed fs 3 (G k)
  rw [shl_pow _ 8 fs hfs, packed_three, Nat.shiftLeft_eq]
  omega
theorem triU_eq {q h w fs rho a : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs)
    (hfsw : 3 * fs ≤ w) (hq : q ≤ 128) (ha : a < q) (hc : ∀ a i, cnt a i < 256) :
    Pilot.SegP.triU h w fs rho (YwQ q 128 h cnt) a = triW h w fs rho cnt a := by
  have hG : ∀ p, gF h (cnt a) rho p < 256 := gF_lt (fun i => hc a i) (by norm_num) rho
  rw [triU_def, rowP_eq h3 hq ha cnt hc, shift_rows h3 hrho (cnt a),
    Swar.spreadRows_eq (n := 24) (Q := w) (by norm_num) (by omega) (h - 1)
      (fun k => packed 8 3 (fun r => gF h (cnt a) rho (3 * k + r)))
      (fun k _ => packed_lt 8 3 _ (fun r _ => lt_of_lt_of_le (hG _) (by norm_num))),
    triU1_eq (w := w) hfs (by omega) (fun k r => gF h (cnt a) rho (3 * k + r)) (fun k r => hG _),
    triU2_eq (w := w) hfs (by omega) (fun k r => gF h (cnt a) rho (3 * k + r)) (fun k r => hG _)]
  have hz : ∀ k, nlQ h ≤ k → k < 2^(h-1) → packed fs 3 ((fun k r => gF h (cnt a) rho (3 * k + r)) k) = 0 := by
    intro k hk _
    rw [pack_congr fs 3 (f := (fun k r => gF h (cnt a) rho (3 * k + r)) k) (g := fun _ => 0) (fun r _ => by
      show gF h (cnt a) rho (3 * k + r) = 0
      exact gF_far (cnt a) (by have := nlQ_ge h; omega))]
    exact packed_zeros fs 3
  rw [packed_trunc w (nlQ_le h3) _ hz]
  unfold triW
  apply pack_congr
  intro k _
  rfl
theorem recU_eq {q h w fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs)
    (hfsw : 3 * fs ≤ w) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256) :
    ∀ (us : List ℕ) (off : ℕ), (∀ a ∈ us, a < q) →
      Pilot.SegP.recU h w fs rho (YwQ q 128 h cnt) off us = recUW h w fs rho cnt off us
  | [], _, _ => rfl
  | a :: rest, off, hus => by
    simp only [Pilot.SegP.recU, recUW]
    rw [triU_eq h3 hrho hfs hfsw hq (hus a List.mem_cons_self) hc, nl_link,
      recU_eq h3 hrho hfs hfsw hq hc rest _ (fun b hb => hus b (List.mem_cons_of_mem _ hb))]
theorem triW_lt {h w fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs)
    (hfsw : 3 * fs ≤ w) (a : ℕ) : triW h w fs rho cnt a < 2^(nlQ h * w) := by
  unfold triW
  have := packed_lt w (nlQ h) (fun k => packed fs 3 (fun r => gB h cnt rho a (3 * k + r)))
    (fun k _ => fit3 hfsw _ (fun r _ => gB_lt_pow hc hfs _ _ _))
  rwa [Nat.mul_comm w (nlQ h)] at this
theorem recUW_packed (h w fs rho : ℕ) (cnt : ℕ → ℕ → ℕ) : ∀ (us : List ℕ) (off : ℕ),
    recUW h w fs rho cnt off us = 2^off * packed (nlQ h * w) us.length (fun c => triW h w fs rho cnt (us.getD c 0))
  | [], off => by simp [recUW, packed, word]
  | a :: rest, off => by
    simp only [recUW, List.length_cons]
    rw [recUW_packed h w fs rho cnt rest (off + nlQ h * w), packed_cons (nlQ h * w) rest.length, Nat.shiftLeft_eq]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
theorem okSegP_zero (ft lw h : ℕ) : Pilot.SegP.okSegP ft lw h 0 = false := by
  simp [Pilot.SegP.okSegP]
theorem okSegP_condP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true ∧
      (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true := by
  cases hb : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · exfalso
    have h0 : Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = 0 := by
      simp only [Pilot.SegP.segRecP, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_false]
    rw [h0, okSegP_zero] at hok
    exact Bool.false_ne_true hok
  · cases hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0)
    · exfalso
      have h0 : Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = 0 := by
        simp only [Pilot.SegP.segRecP, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_true,
          HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, cond_false]
      rw [h0, okSegP_zero] at hok
      exact Bool.false_ne_true hok
    · exact ⟨rfl, rfl⟩
theorem okSegP_condU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true ∧
      (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0) = true := by
  cases hb : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · exfalso
    have h0 : Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 = 0 := by
      simp only [Pilot.SegP.segRecU, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_false]
    rw [h0, okSegP_zero] at hok
    exact Bool.false_ne_true hok
  · cases hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0)
    · exfalso
      have h0 : Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 = 0 := by
        simp only [Pilot.SegP.segRecU, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_true,
          HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, cond_false]
      rw [h0, okSegP_zero] at hok
      exact Bool.false_ne_true hok
    · exact ⟨rfl, rfl⟩
theorem okSegP_checksP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    (Hist.batchR q 128 s h hu cmin j0 cap).1 = true ∧ Hist.pre q 128 hu cmin cap = true ∧ 3 * a0 ≤ j0 ∧
      ((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) = 0 := by
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2, beq_iff_eq.mp hm⟩
theorem okSegP_checksU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    (Hist.batchR q 128 s h hu cmin j0 cap).1 = true ∧ Hist.pre q 128 hu cmin cap = true ∧ 3 * a0 ≤ j0 ∧
      ((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) = 0 := by
  obtain ⟨hb, hm⟩ := okSegP_condU hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2, beq_iff_eq.mp hm⟩
theorem segRecP_eq_of {q s cap a0 ft : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hb : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true) :
    Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 =
      Pilot.SegP.recP h (Nat.mod (j0 - 3 * a0) 3) (Hist.batchR q 128 s h hu cmin j0 cap).2 0 cfg +
        (Pilot.SegP.tsl h ft (Hist.batchR q 128 s h hu cmin j0 cap).2 us <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg)) +
        2^(Pilot.SegP.nl h * Pilot.SegP.cfgW cfg + 2^h * ft) := by
  simp only [Pilot.SegP.segRecP, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecU_eq_of {q s cap a0 ft w fs : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hb : ((Hist.batchR q 128 s h hu cmin j0 cap).1 && Hist.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0) = true) :
    Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      Pilot.SegP.recU h w fs (Nat.mod (j0 - 3 * a0) 3) (Hist.batchR q 128 s h hu cmin j0 cap).2 0 us +
        (Pilot.SegP.tsl h ft (Hist.batchR q 128 s h hu cmin j0 cap).2 us <<< (Pilot.SegP.nl h * w * us.length)) +
        2^(Pilot.SegP.nl h * w * us.length + 2^h * ft) := by
  simp only [Pilot.SegP.segRecU, HistSegRec.batchR_link, HistSegRec.pre_link, hb, cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecP_val {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true) :
    Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 =
      recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg + (tslW h ft us cnt <<< (nlQ h * cfgWQ cfg)) +
        2^(nlQ h * cfgWQ cfg + 2^h * ft) := by
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hpre : Hist.pre q 128 hu cmin cap = true := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact hb2.1.2
  have hq := pre_q hpre
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hrho : Nat.mod (j0 - 3 * a0) 3 ≤ 2 := by
    have := nmod_lt (j0 - 3 * a0) (show 0 < 3 by norm_num)
    omega
  obtain ⟨hft, hus, _⟩ := tOk_dec hT
  rw [segRecP_eq_of hb hm, hY, recP_eq h3 hrho hq hc h64 hlast cfg 0 hcfg, tsl_eq h3 hq hc hft us hus, nl_link,
    cfgW_link]
theorem segRecU_val {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ} {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hY : (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hU : uOkQ q w fs ft us = true) :
    Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      recUW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt 0 us + (tslW h ft us cnt <<< (nlQ h * w * us.length)) +
        2^(nlQ h * w * us.length + 2^h * ft) := by
  obtain ⟨hb, hm⟩ := okSegP_condU hok
  have hpre : Hist.pre q 128 hu cmin cap = true := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact hb2.1.2
  have hq := pre_q hpre
  have hrho : Nat.mod (j0 - 3 * a0) 3 ≤ 2 := by
    have := nmod_lt (j0 - 3 * a0) (show 0 < 3 by norm_num)
    omega
  obtain ⟨hfs, hfsw, hft, hus, _⟩ := uOk_dec hU
  rw [segRecU_eq_of hb hm, hY, recU_eq h3 hrho hfs hfsw hq hc us 0 hus, tsl_eq h3 hq hc hft us hus, nl_link]
theorem cfgWQ_append (pfx L : Pilot.SegP.Cfg) : cfgWQ (pfx ++ L) = cfgWQ pfx + cfgWQ L := by
  induction pfx with
  | nil => simp [cfgWQ]
  | cons X r ih =>
    obtain ⟨hs, w, fs, mode, bia, es⟩ := X
    simp only [List.cons_append, cfgWQ, ih]
    omega
theorem recW_shift (h rho : ℕ) (cnt : ℕ → ℕ → ℕ) :
    ∀ (L : Pilot.SegP.Cfg) (off : ℕ), recW h rho cnt off L = 2^off * recW h rho cnt 0 L
  | [], off => by simp [recW]
  | (hs, w, fs, mode, bia, es) :: rest, off => by
    simp only [recW]
    rw [recW_shift h rho cnt rest (off + nlQ h * (hs * w)), recW_shift h rho cnt rest (0 + nlQ h * (hs * w)),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    ring
theorem recW_append (h rho : ℕ) (cnt : ℕ → ℕ → ℕ) :
    ∀ (pfx L : Pilot.SegP.Cfg) (off : ℕ),
      recW h rho cnt off (pfx ++ L) = recW h rho cnt off pfx + recW h rho cnt (off + nlQ h * cfgWQ pfx) L
  | [], L, off => by simp [recW, cfgWQ]
  | (hs, w, fs, mode, bia, es) :: rest, L, off => by
    simp only [List.cons_append, recW, cfgWQ]
    rw [recW_append h rho cnt rest L (off + nlQ h * (hs * w)),
      show off + nlQ h * (hs * w + cfgWQ rest) = off + nlQ h * (hs * w) + nlQ h * cfgWQ rest by ring]
    ring
theorem recW_lt {q h rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) :
    ∀ L : Pilot.SegP.Cfg, (∀ X ∈ L, partOk q X = true) → recW h rho cnt 0 L < 2^(nlQ h * cfgWQ L)
  | [], _ => by simp [recW, cfgWQ]
  | (hs, w, fs, mode, bia, es) :: rest, hL => by
    have hX := hL (hs, w, fs, mode, bia, es) List.mem_cons_self
    have ih := recW_lt (rho := rho) h64 rest (fun X hX' => hL X (List.mem_cons_of_mem _ hX'))
    simp only [recW, cfgWQ]
    rw [recW_shift h rho cnt rest (0 + nlQ h * (hs * w)), Nat.shiftLeft_zero, Nat.zero_add, Nat.mul_add]
    exact lt_concat (partW_lt h64 hX) ih
theorem sliceP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg pfx sfx : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ} {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true)
    (hsplit : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&&
        Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) = partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) cnt es := by
  have hv := segRecP_val hok hY h3 hc hlast hcfg hT
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q hb2.1.2
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hall : ∀ X ∈ cfg, partOk q X = true := by
    unfold cfgOkQ at hcfg
    exact List.all_eq_true.mp hcfg
  have hpfx : ∀ X ∈ pfx, partOk q X = true := fun X hX => hall X (by rw [hsplit]; exact List.mem_append.mpr (Or.inl hX))
  have hXok : partOk q (hs, w, fs, mode, bia, es) = true :=
    hall _ (by rw [hsplit]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
  have hR : recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 pfx +
      2^(nlQ h * cfgWQ pfx) * (partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) cnt es +
        2^(nlQ h * (hs * w)) * recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 sfx) := by
    rw [hsplit, recW_append, recW_shift h (Nat.mod (j0 - 3 * a0) 3) cnt ((hs, w, fs, mode, bia, es) :: sfx)
      (0 + nlQ h * cfgWQ pfx)]
    simp only [recW, Nat.shiftLeft_eq]
    rw [recW_shift h (Nat.mod (j0 - 3 * a0) 3) cnt sfx (0 + nlQ h * (hs * w))]
    ring
  have hW : cfgWQ cfg = cfgWQ pfx + (hs * w + cfgWQ sfx) := by
    rw [hsplit, cfgWQ_append]
    rfl
  have hsk : nlQ h * cfgWQ pfx + nlQ h * (hs * w) ≤ nlQ h * cfgWQ cfg := by
    rw [hW, Nat.mul_add, Nat.mul_add]
    omega
  have hv2 : Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg +
      2^(nlQ h * cfgWQ cfg) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, hv2, low_window (recW_lt h64 cfg hall) hsk, hR]
  exact slice_mid (recW_lt h64 pfx hpfx) (partW_lt h64 hXok)
theorem sliceTP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true) :
    (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us cnt := by
  have hv := segRecP_val hok hY h3 hc hlast hcfg hT
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q hb2.1.2
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hall : ∀ X ∈ cfg, partOk q X = true := by
    unfold cfgOkQ at hcfg
    exact List.all_eq_true.mp hcfg
  obtain ⟨_, hus, hlen⟩ := tOk_dec hT
  have hv2 : Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg +
      2^(nlQ h * cfgWQ cfg) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, Nat.one_shiftLeft, hv2]
  exact slice_mid (recW_lt h64 cfg hall)
    (tslW_lt (B := 63) (fun a ha i hi => by have := h64 a (hus a ha) i hi; omega) hlen)
theorem sliceU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ} {cnt : ℕ → ℕ → ℕ} {c : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hY : (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hU : uOkQ q w fs ft us = true) (hcl : c < us.length) :
    (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * c))) &&&
        Pilot.lowMask (Pilot.SegP.nl h * w) = triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0) := by
  have hv := segRecU_val hok hY h3 hc hU
  obtain ⟨hfs, hfsw, _, _, _⟩ := uOk_dec hU
  have hfit : Fits (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) :=
    fun c _ => triW_lt hc hfs hfsw _
  have hv2 : Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      packed (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) +
        2^(nlQ h * w * us.length) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, recUW_packed, Nat.shiftLeft_eq, pow_add]
    ring
  have hsk : nlQ h * (w * c) + nlQ h * w ≤ nlQ h * w * us.length := by
    have e : nlQ h * (w * c) + nlQ h * w = nlQ h * w * (c + 1) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hcl)
  rw [nl_link, HistSegRec.lowMask_link, hv2, low_window (packed_lt _ _ _ hfit) hsk,
    show nlQ h * (w * c) = nlQ h * w * c + 0 by ring,
    HistSegRec.lane_extract (s := 0) (k := nlQ h * w) _ hfit hcl (by omega), Nat.shiftRight_zero, and_lowMask,
    nmod_of_lt (hfit c hcl)]
theorem sliceTU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ} {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hY : (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hU : uOkQ q w fs ft us = true) :
    (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * us.length))) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us cnt := by
  have hv := segRecU_val hok hY h3 hc hU
  obtain ⟨hb, hm⟩ := okSegP_condU hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q hb2.1.2
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 128) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h128 := mask_smallU h3 hq cnt hc hm'
  obtain ⟨hfs, hfsw, _, hus, hlen⟩ := uOk_dec hU
  have hfit : Fits (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) :=
    fun c _ => triW_lt hc hfs hfsw _
  have hv2 : Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      packed (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) +
        2^(nlQ h * w * us.length) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, recUW_packed, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, Nat.one_shiftLeft, hv2, ← Nat.mul_assoc]
  exact slice_mid (packed_lt _ _ _ hfit)
    (tslW_lt (B := 127) (fun a ha i hi => by have := h128 a (hus a ha) i hi; omega) hlen)
end CutSound.SegPSem
end
section
namespace CutSound.SegPBatch
open CutSound.Word CutSound.SegQ CutSound.SegPSem
theorem bcnt_last (q R cap h j0 a : ℕ) : bcnt q R cap h j0 a (2^h - 1) = 0 := by
  unfold bcnt
  rw [if_neg (Nat.lt_irrefl _)]
theorem dataP {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h (bcnt q R cap h j0) ∧
      ∀ a i, bcnt q R cap h j0 a i < 256 := by
  obtain ⟨h1, hpre, _, _⟩ := okSegP_checksP hok
  have hq128 : q ≤ 128 := pre_q hpre
  have hcs : (Hist.compactStage q s h hu cmin j0 cap).1 = true := by
    rw [← HistData.batchR_fst q 128]
    exact h1
  exact BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
theorem dataU {q R s cap a0 ft w fs lw h hu cmin j0 : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    (Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h (bcnt q R cap h j0) ∧
      ∀ a i, bcnt q R cap h j0 a i < 256 := by
  obtain ⟨h1, hpre, _, _⟩ := okSegP_checksU hok
  have hq128 : q ≤ 128 := pre_q hpre
  have hcs : (Hist.compactStage q s h hu cmin j0 cap).1 = true := by
    rw [← HistData.batchR_fst q 128]
    exact h1
  exact BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
theorem batchP_part {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg pfx sfx : Pilot.SegP.Cfg}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hsplit : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&&
        Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) =
      partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) (bcnt q R cap h j0) es := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact sliceP hok hY h3 hc (fun a => bcnt_last q R cap h j0 a) hcfg hT hsplit
theorem batchP_T {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us (bcnt q R cap h j0) := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact sliceTP hok hY h3 hc (fun a => bcnt_last q R cap h j0 a) hcfg hT
theorem batchU_class {q R s cap a0 ft w fs lw h hu cmin j0 c : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hU : uOkQ q w fs ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hcl : c < us.length) :
    (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * c))) &&&
        Pilot.lowMask (Pilot.SegP.nl h * w) = triW h w fs (Nat.mod (j0 - 3 * a0) 3) (bcnt q R cap h j0) (us.getD c 0) := by
  obtain ⟨hY, hc⟩ := dataU hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact sliceU hok hY h3 hc hU hcl
theorem batchU_T {q R s cap a0 ft w fs lw h hu cmin j0 : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hU : uOkQ q w fs ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    (Pilot.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * us.length))) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us (bcnt q R cap h j0) := by
  obtain ⟨hY, hc⟩ := dataU hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact sliceTU hok hY h3 hc hU
end CutSound.SegPBatch
end
section
noncomputable section
namespace CutSound.PWordSeg
open CutSound.Word CutSound.SegQ
def sumF (F : ℕ → ℕ → ℕ) (b j : ℕ) (ng : Bool) : List (ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | (a, c, g) :: r => (if c = b ∧ g = ng then F a j else 0) + sumF F b j ng r
def digF (fs bia : ℕ) (F : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ × Bool)) (b j : ℕ) : ℕ :=
  if bia = 0 then sumF F b j false es else sumF F b j false es + 2^(fs - 1) - sumF F b j true es
theorem gB_in {h rho p j0 : ℕ} {cnt F : ℕ → ℕ → ℕ}
    (hcnt : ∀ a i, i < 2^h - 1 → cnt a i = F a (j0 + i)) (hp : rho ≤ p ∧ p - rho < 2^h - 1) (a : ℕ) :
    gB h cnt rho a p = F a (j0 + (p - rho)) := by
  obtain ⟨hp1, hp2⟩ := hp
  have hp3 : p - rho < 2^h := by omega
  unfold gB
  rw [if_pos ⟨hp1, hp3⟩]
  exact hcnt a (p - rho) hp2
theorem sumB_in {h rho p j0 b : ℕ} {cnt F : ℕ → ℕ → ℕ}
    (hcnt : ∀ a i, i < 2^h - 1 → cnt a i = F a (j0 + i)) (hp : rho ≤ p ∧ p - rho < 2^h - 1) (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), sumB h cnt rho b p ng es = sumF F b (j0 + (p - rho)) ng es
  | [] => rfl
  | (a, c, g) :: r => by
    simp only [sumB, sumF]
    rw [gB_in hcnt hp a, sumB_in hcnt hp ng r]
theorem digP_eq {h fs bia rho p b j0 : ℕ} {cnt F : ℕ → ℕ → ℕ} (es : List (ℕ × ℕ × Bool))
    (hcnt : ∀ a i, i < 2^h - 1 → cnt a i = F a (j0 + i)) (hlast : ∀ a, cnt a (2^h - 1) = 0) :
    digP h fs bia rho cnt es b p =
      if rho ≤ p ∧ p - rho < 2^h - 1 then digF fs bia F es b (j0 + (p - rho)) else 0 := by
  by_cases hp : rho ≤ p ∧ p - rho < 2^h - 1
  · rw [if_pos hp]
    unfold digP digF
    rw [sumB_in hcnt hp false es, sumB_in hcnt hp true es, if_pos hp]
  · rw [if_neg hp]
    have hz : ∀ ng, sumB h cnt rho b p ng es = 0 :=
      fun ng => SegPSem.sumB_zero ng (fun a => SegPSem.gB_nonreal hlast hp) es
    unfold digP
    rw [hz false, hz true, if_neg hp]
    split_ifs <;> omega
def winD (D : ℕ → ℕ → ℕ) (lo hi j b : ℕ) : ℕ := if lo ≤ j ∧ j < hi then D b j else 0
theorem dig_pos {h fs bia rho b j0 a0 s k r : ℕ} {cnt F : ℕ → ℕ → ℕ} (es : List (ℕ × ℕ × Bool))
    (hcnt : ∀ a i, i < 2^h - 1 → cnt a i = F a (j0 + i)) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hsr : j0 = 3 * a0 + 3 * s + rho) :
    digP h fs bia rho cnt es b (3 * k + r) =
      winD (digF fs bia F es) j0 (j0 + (2^h - 1)) (3 * a0 + (3 * (s + k) + r)) b := by
  rw [digP_eq es hcnt hlast]
  unfold winD
  by_cases hp : rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1
  · have hq : j0 ≤ 3 * a0 + (3 * (s + k) + r) ∧ 3 * a0 + (3 * (s + k) + r) < j0 + (2^h - 1) := by omega
    rw [if_pos hp, if_pos hq]
    congr 1
    omega
  · have hq : ¬ (j0 ≤ 3 * a0 + (3 * (s + k) + r) ∧ 3 * a0 + (3 * (s + k) + r) < j0 + (2^h - 1)) := by omega
    rw [if_neg hp, if_neg hq]
def segLane (h fs bia rho : ℕ) (cnt : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ × Bool)) (w hs k : ℕ) : ℕ :=
  packed w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)))
theorem partW_seg (h hs w fs bia rho : ℕ) (cnt : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ × Bool)) :
    partW h hs w fs bia rho cnt es = packed (hs * w) (nlQ h) (segLane h fs bia rho cnt es w hs) := rfl
theorem partW_lanes {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hX : SegPSem.partOk q (hs, w, fs, mode, bia, es) = true) :
    Fits (hs * w) (nlQ h) (segLane h fs bia rho cnt es w hs) := by
  obtain ⟨hfs, _, hfsw, _, hes, hslot⟩ := SegPSem.partOk_iff hX
  have hd : ∀ b < hs, ∀ p, digP h fs bia rho cnt es b p < 2^fs := fun b hb p =>
    SegPSem.digP_lt h64 (fun e he => (hes e he).1) (hslot b hb) (by omega) p
  have hslotw : ∀ k b, b < hs → packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)) < 2^w :=
    fun k b hb => SegPSem.fit3 hfsw _ (fun r _ => hd b hb _)
  intro k _
  have h2 := packed_lt w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r)))
    (fun b hb => hslotw k b hb)
  unfold segLane
  rwa [Nat.mul_comm w hs] at h2
theorem leaf_part {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} (h2 : 2 ≤ h)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hX : SegPSem.partOk q (hs, w, fs, mode, bia, es) = true) :
    Pilot.Swar.spreadRows (hs * w) (2 * hs * w) (h - 1) (h - 1) (partW h hs w fs bia rho cnt es) <<< (hs * w) =
      packed (2 * hs * w) (nlQ h) (segLane h fs bia rho cnt es w hs) * 2 ^ (hs * w) := by
  obtain ⟨_, _, _, hQ, _, _⟩ := SegPSem.partOk_iff hX
  rw [partW_seg]
  exact PWordLeaf.leaf_eq h2 (by omega) (partW_lanes h64 hX)
theorem bcnt64 {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 11) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (Pilot.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    ∀ a < q, ∀ i < 2^h, bcnt q R cap h j0 a i < 64 := by
  obtain ⟨hY, hc⟩ := SegPBatch.dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  obtain ⟨hb', hm⟩ := SegPSem.okSegP_condP hok
  have hb2 := hb'
  simp only [Bool.and_eq_true] at hb2
  have hq128 : q ≤ 128 := SegPSem.pre_q hb2.1.2
  refine SegPSem.mask_small h3 hq128 _ hc ?_
  rw [← hY]
  exact beq_iff_eq.mp hm
def winLane (D : ℕ → ℕ → ℕ) (lo hi a0 w hs fs l : ℕ) : ℕ :=
  packed w hs (fun b => packed fs 3 (fun r => winD D lo hi (3 * a0 + (3 * l + r)) b))
theorem packed_zero_of (W n : ℕ) (F : ℕ → ℕ) (hz : ∀ i, i < n → F i = 0) : packed W n F = 0 :=
  (pack_congr W n hz).trans (SegPSem.packed_zeros W n)
theorem winLane_zero {D : ℕ → ℕ → ℕ} {lo hi a0 w hs fs l : ℕ}
    (h : ∀ r, r < 3 → ¬ (lo ≤ 3 * a0 + (3 * l + r) ∧ 3 * a0 + (3 * l + r) < hi)) :
    winLane D lo hi a0 w hs fs l = 0 := by
  unfold winLane
  apply packed_zero_of
  intro b _
  apply packed_zero_of
  intro r hr
  unfold winD
  rw [if_neg (h r hr)]
theorem winLane_add {D : ℕ → ℕ → ℕ} {lo mid hi : ℕ} (a0 w hs fs : ℕ) (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (l : ℕ) :
    winLane D lo mid a0 w hs fs l + winLane D mid hi a0 w hs fs l = winLane D lo hi a0 w hs fs l := by
  unfold winLane
  rw [pack_add]
  apply pack_congr
  intro b _
  rw [pack_add]
  apply pack_congr
  intro r _
  unfold winD
  split_ifs <;> omega
theorem seg_shift {h fs bia rho j0 a0 s S w hs : ℕ} {cnt F : ℕ → ℕ → ℕ} (L : ℕ) (es : List (ℕ × ℕ × Bool))
    (hcnt : ∀ a i, i < 2^h - 1 → cnt a i = F a (j0 + i)) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hsr : j0 = 3 * a0 + 3 * s + rho) (hrho : rho < 3) (hS : j0 + (2^h - 1) ≤ 3 * a0 + 3 * S) :
    packed L (nlQ h) (segLane h fs bia rho cnt es w hs) * 2 ^ (L * s) =
      packed L S (winLane (digF fs bia F es) j0 (j0 + (2^h - 1)) a0 w hs fs) := by
  have hn : 2^h + 2 ≤ 3 * nlQ h := by
    unfold nlQ
    omega
  have c1 : ∀ i, i < s + nlQ h → (if s ≤ i then segLane h fs bia rho cnt es w hs (i - s) else 0) =
      winLane (digF fs bia F es) j0 (j0 + (2^h - 1)) a0 w hs fs i := by
    intro i _
    by_cases hi : s ≤ i
    · rw [if_pos hi]
      unfold segLane winLane
      apply pack_congr
      intro b _
      apply pack_congr
      intro r _
      have e : s + (i - s) = i := by omega
      rw [dig_pos es hcnt hlast hsr, e]
    · rw [if_neg hi]
      symm
      apply winLane_zero
      intro r hr
      omega
  have c2 : ∀ i, s + nlQ h ≤ i → winLane (digF fs bia F es) j0 (j0 + (2^h - 1)) a0 w hs fs i = 0 := by
    intro i hi
    apply winLane_zero
    intro r _
    omega
  have c3 : ∀ i, S ≤ i → winLane (digF fs bia F es) j0 (j0 + (2^h - 1)) a0 w hs fs i = 0 := by
    intro i hi
    apply winLane_zero
    intro r _
    omega
  rw [packed_shift L (nlQ h) s, pack_congr L (s + nlQ h) c1]
  rcases le_total (s + nlQ h) S with hle | hle
  · exact (SegPSem.packed_trunc L hle _ (fun k hk _ => c2 k hk)).symm
  · exact SegPSem.packed_trunc L hle _ (fun k hk _ => c3 k hk)
theorem seg_word {q R cap h j0 a0 s rho hs w fs mode bia S v pre : ℕ} {es : List (ℕ × ℕ × Bool)}
    (h2 : 2 ≤ h) (hsr : j0 = 3 * a0 + 3 * s + rho) (hrho : rho < 3)
    (hX : SegPSem.partOk q (hs, w, fs, mode, bia, es) = true)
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
    rw [if_pos hi]
  have hlast : ∀ a, bcnt q R cap h j0 a (2^h - 1) = 0 := fun a => SegPBatch.bcnt_last q R cap h j0 a
  rw [hpart, leaf_part h2 h64 hX]
  calc packed (2 * hs * w) (nlQ h) (segLane h fs bia rho (bcnt q R cap h j0) es w hs) * 2 ^ (hs * w) *
        2 ^ (2 * hs * w * s)
      = packed (2 * hs * w) (nlQ h) (segLane h fs bia rho (bcnt q R cap h j0) es w hs) *
          2 ^ (2 * hs * w * s) * 2 ^ (hs * w) := Nat.mul_right_comm _ _ _
    _ = packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j0 (j0 + (2^h - 1)) a0 w hs fs) *
          2 ^ (hs * w) := by
      rw [seg_shift (fs := fs) (bia := bia) (w := w) (hs := hs) (2 * hs * w) es hcnt hlast hsr hrho hS]
section Segs
variable {α : Type*}
def contig (hh jj : α → ℕ) : ℕ → List α → Bool
  | _, [] => true
  | j, x :: r => (jj x == j) && contig hh jj (j + (1 <<< hh x) - 1) r
def endJ (hh : α → ℕ) : ℕ → List α → ℕ
  | j, [] => j
  | j, x :: r => endJ hh (j + (1 <<< hh x) - 1) r
theorem endJ_cons (hh : α → ℕ) (j : ℕ) (x : α) (r : List α) :
    endJ hh j (x :: r) = endJ hh (j + (1 <<< hh x) - 1) r := rfl
theorem endJ_ge (hh : α → ℕ) : ∀ (j : ℕ) (sl : List α), j ≤ endJ hh j sl
  | j, [] => le_refl j
  | j, x :: r => by
    have ih := endJ_ge hh (j + (1 <<< hh x) - 1) r
    rw [Nat.one_shiftLeft] at ih
    have hp := Nat.two_pow_pos (hh x)
    rw [endJ_cons, Nat.one_shiftLeft]
    omega
theorem leavesH_cons (a0 pre hs w j h v : ℕ) (hl vs : List ℕ) :
    Pilot.WordsP.leavesH a0 pre hs w j (h :: hl) (v :: vs) =
      ((j - 3 * a0) / 3, Pilot.Swar.spreadRows (hs * w) (2 * hs * w) (h - 1) (h - 1)
        ((v >>> (Pilot.SegP.nl h * pre)) &&& Pilot.lowMask (Pilot.SegP.nl h * (hs * w))) <<< (hs * w)) ::
        Pilot.WordsP.leavesH a0 pre hs w (j + (1 <<< h) - 1) hl vs := rfl
theorem cval_cons (u s x : ℕ) (r : List (ℕ × ℕ)) :
    PWordCat.cval u ((s, x) :: r) = x * 2 ^ (u * s) + PWordCat.cval u r := rfl
theorem leavesH_len (a0 pre hs w : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ),
    (Pilot.WordsP.leavesH a0 pre hs w j (sl.map hh) (sl.map vv)).length = sl.length
  | [], _ => rfl
  | x :: r, j => by
    rw [List.map_cons, List.map_cons, leavesH_cons, List.length_cons, List.length_cons,
      leavesH_len a0 pre hs w hh vv r]
theorem leaves_ge (a0 pre hs w : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ) (y : ℕ × ℕ),
    y ∈ Pilot.WordsP.leavesH a0 pre hs w j (sl.map hh) (sl.map vv) → (j - 3 * a0) / 3 ≤ y.1
  | [], j, y, hy => by
    have e : Pilot.WordsP.leavesH a0 pre hs w j (([] : List α).map hh) (([] : List α).map vv) = [] := rfl
    rw [e] at hy
    simp at hy
  | x :: r, j, y, hy => by
    rw [List.map_cons, List.map_cons, leavesH_cons, List.mem_cons] at hy
    rcases hy with hy | hy
    · subst hy
      exact le_refl _
    · have ih := leaves_ge a0 pre hs w hh vv r (j + (1 <<< hh x) - 1) y hy
      rw [Nat.one_shiftLeft] at ih
      have hp := Nat.two_pow_pos (hh x)
      omega
theorem leaves_pw (a0 pre hs w : ℕ) (hh vv : α → ℕ) : ∀ (sl : List α) (j : ℕ),
    (Pilot.WordsP.leavesH a0 pre hs w j (sl.map hh) (sl.map vv)).Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => List.Pairwise.nil
  | x :: r, j => by
    rw [List.map_cons, List.map_cons, leavesH_cons]
    refine List.Pairwise.cons ?_ (leaves_pw a0 pre hs w hh vv r _)
    intro y hy
    have ih := leaves_ge a0 pre hs w hh vv r (j + (1 <<< hh x) - 1) y hy
    rw [Nat.one_shiftLeft] at ih
    have hp := Nat.two_pow_pos (hh x)
    show (j - 3 * a0) / 3 ≤ y.1
    omega
structure SegOK (q R cap a0 pre hs w fs bia : ℕ) (es : List (ℕ × ℕ × Bool)) (h j0 v : ℕ) : Prop where
  h2 : 2 ≤ h
  c64 : ∀ a < q, ∀ i < 2^h, bcnt q R cap h j0 a i < 64
  part : (v >>> (Pilot.SegP.nl h * pre)) &&& Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) =
    partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) (bcnt q R cap h j0) es
theorem fine_cval (hh jj vv : α → ℕ) {q R cap a0 pre hs w fs mode bia S : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : SegPSem.partOk q (hs, w, fs, mode, bia, es) = true) :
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
    have ih := fine_cval hh jj vv hX r (j + (2 ^ hh x - 1)) hc' hPr (by omega) hS
    have hmod : Nat.mod (j - 3 * a0) 3 + 3 * ((j - 3 * a0) / 3) = j - 3 * a0 := Nat.mod_add_div _ 3
    have hmlt : Nat.mod (j - 3 * a0) 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [List.map_cons, List.map_cons, leavesH_cons, cval_cons, endJ_cons, e2, ih,
      seg_word (a0 := a0) (s := (j - 3 * a0) / 3) (S := S) hPx.h2 (by omega) hmlt hX hPx.c64 hPx.part
        (by omega)]
    rw [← Nat.add_mul, pack_add]
    congr 1
    apply pack_congr
    intro l _
    exact winLane_add a0 w hs fs (by omega) hge l
theorem fine_word (hh jj vv : α → ℕ) {q R cap a0 pre hs w fs mode bia S K : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : SegPSem.partOk q (hs, w, fs, mode, bia, es) = true) (sl : List α) (j : ℕ)
    (hc : contig hh jj j sl = true) (hP : ∀ x ∈ sl, SegOK q R cap a0 pre hs w fs bia es (hh x) (jj x) (vv x))
    (ha : 3 * a0 ≤ j) (hS : endJ hh j sl ≤ 3 * a0 + 3 * S) (hK : sl.length ≤ 2 ^ K) :
    Pilot.WordsP.catS (2 * hs * w) K (Pilot.WordsP.leavesH a0 pre hs w j (sl.map hh) (sl.map vv)) =
      packed (2 * hs * w) S (winLane (digF fs bia (fcntQ q R cap) es) j (endJ hh j sl) a0 w hs fs) *
        2 ^ (hs * w) := by
  rw [PWordCat.catS_val (2 * hs * w) K _ (leaves_pw a0 pre hs w hh vv sl j)
    (by rw [leavesH_len a0 pre hs w hh vv sl j]; exact hK)]
  exact fine_cval hh jj vv hX sl j hc hP ha hS
end Segs
end CutSound.PWordSeg
end
end
section
noncomputable section
namespace CutSound.Lev2Q
theorem dr2_of_domC {h w b m2 : ℕ} (hbw : b + 2 ≤ w) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT}
    {J : ChainG.GIn} (D : SokC.DomC g I T J) (B2 : ∀ l < m2, ∀ s < h, ChainG.g2 h J l s < 2^b) :
    ChainC.DR h w m2 (ChainC.er2 h g I) ∧ ChainC.DR h w m2 (ChainC.ei2 h g I) :=
  ⟨SokC.dr_of_dom hbw (GaussG.dom_of_dom2_re (SokC.lev2_dom2 h D)) B2,
    SokC.dr_of_dom hbw (GaussG.dom_of_dom2_im (SokC.lev2_dom2 h D)) B2⟩
theorem gaussC_lev2_re {h w b m2 V MS : ℕ} (hw : 0 < w) (hh : 0 < h) (hbw : b + 2 ≤ w)
    {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} {J : ChainG.GIn} (D : SokC.DomC g I T J)
    (B2 : ∀ l < m2, ∀ s < h, ChainG.g2 h J l s < 2^b)
    (hV : (V : ℤ) = Layout.enc ((2:ℤ)^w) h m2 (ChainC.er2 h g I) + (2:ℤ)^(2*h*w*m2))
    (hMS : Nat.mod MS (2^(2*h*w*m2)) = ChainR.msW h w m2) :
    (V + MS) &&& ChainG.mhW h w m2 = Layout.enc (2^w) h m2 (ChainR.bz w (ChainC.er2 h g I)) :=
  LaneG.bias2 hw hh hV (dr2_of_domC hbw D B2).1 hMS
theorem gaussC_lev2_im {h w b m2 V MS : ℕ} (hw : 0 < w) (hh : 0 < h) (hbw : b + 2 ≤ w)
    {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} {J : ChainG.GIn} (D : SokC.DomC g I T J)
    (B2 : ∀ l < m2, ∀ s < h, ChainG.g2 h J l s < 2^b)
    (hV : (V : ℤ) = Layout.enc ((2:ℤ)^w) h m2 (ChainC.ei2 h g I) + (2:ℤ)^(2*h*w*m2))
    (hMS : Nat.mod MS (2^(2*h*w*m2)) = ChainR.msW h w m2) :
    (V + MS) &&& ChainG.mhW h w m2 = Layout.enc (2^w) h m2 (ChainR.bz w (ChainC.ei2 h g I)) :=
  LaneG.bias2 hw hh hV (dr2_of_domC hbw D B2).2 hMS
theorem cx_lev2_re {eis : Bool} {t0 t1 : ℤ} {h w V MS : ℕ} (hw : 0 < w) (hh : 0 < h) {g : Pilot.ChainPX.XSg}
    {I : ChainCXS.XIn} {m : ChainG.Len} (S : ChainCXS.SOKCX eis t0 t1 h w g I m)
    (hV : (V : ℤ) = Layout.enc ((2:ℤ)^w) h m.m2 (ChainCXS.xr2 h g I) + (2:ℤ)^(2*h*w*m.m2))
    (hMS : Nat.mod MS (2^(2*h*w*m.m2)) = ChainR.msW h w m.m2) :
    (V + MS) &&& ChainG.mhW h w m.m2 = Layout.enc (2^w) h m.m2 (ChainR.bz w (ChainCXS.xr2 h g I)) :=
  LaneG.bias2 hw hh hV S.s23.d2r hMS
theorem cx_lev2_im {eis : Bool} {t0 t1 : ℤ} {h w V MS : ℕ} (hw : 0 < w) (hh : 0 < h) {g : Pilot.ChainPX.XSg}
    {I : ChainCXS.XIn} {m : ChainG.Len} (S : ChainCXS.SOKCX eis t0 t1 h w g I m)
    (hV : (V : ℤ) = Layout.enc ((2:ℤ)^w) h m.m2 (ChainCXS.xi2 eis h g I) + (2:ℤ)^(2*h*w*m.m2))
    (hMS : Nat.mod MS (2^(2*h*w*m.m2)) = ChainR.msW h w m.m2) :
    (V + MS) &&& ChainG.mhW h w m.m2 = Layout.enc (2^w) h m.m2 (ChainR.bz w (ChainCXS.xi2 eis h g I)) :=
  LaneG.bias2 hw hh hV S.s23.d2i hMS
end CutSound.Lev2Q
end
end
section
noncomputable section
namespace CutSound.LaneQD
open LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT OrdQD
section Tab
variable {q : ℕ} [NeZero q]
theorem laneTabD {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} (hq : q ∣ LogShort.wheel)
    (hR : resB t q = true) (hM : mulB t q h kd = true) (hK : kdB kd t.J = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} {IP : ℕ → PIn} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (hT : ∀ j < t.J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 →
      (IP j).T = ctQ (slotQ t q h kd hR hM) (chq t j) (chq t (j + 1)) a0 (P0c (kq q) R B) (Wc (kq q) R B)
        (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B))
    (ag : ∀ j < t.J, kd.getD j 0 = 1 → AChain h (-1) 0 n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ae : ∀ j < t.J, kd.getD j 0 = 3 → AChain h (-1) (-1) n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk n m k)
      (fun j => compX h kd (fun j => irQ (slotQ t q h kd hR hM) (chq t j) a0 n (P0c (kq q) R B) (Wc (kq q) R B)
        (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B)) IP m j k) :=
  laneTab hq hR hM hK hF (ordQ_of hT ag ae) (owin_cov (S1CntQ.cov_of_edges hR0 hlo hhi)) ha0 o3 o4 o5 o6 o75 x
    hk1 hk7
theorem laneTabTD {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} (hq : q ∣ LogShort.wheel)
    (hR : resB t q = true) (hM : mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)))
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} {IP : ℕ → PIn} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (hT : ∀ j < t.J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
      (IP j).T = ctQ (slotQT t q h kd tr ti hR hM) (chq t j) (chi kd (chq t) j) a0 (P0c (kq q) R B)
        (Wc (kq q) R B) (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B))
    (ac : ∀ j < t.J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
      ATChain h (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
        n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk n m k)
      (fun j => compX h kd (fun j => irQ (slotQT t q h kd tr ti hR hM) (chq t j) a0 n (P0c (kq q) R B)
        (Wc (kq q) R B) (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B)) IP m j k) :=
  laneTabT hq hR hM hK hF (ordQT_of hT ac) (owin_cov (S1CntQ.cov_of_edges hR0 hlo hhi)) ha0 o3 o4 o5 o6 o75 x
    hk1 hk7
end Tab
end CutSound.LaneQD
end
end
section
namespace CutSound.LinQG55
def kd : List ℕ := [0, 1, 2, 0, 1, 2, 0, 0]
def gs : List ℕ := [1, 2]
def pa : List ℕ := [26, 0, 0, 1, 1, 28, 3, 2, 3, 29, 16, 6, 17, 4, 31, 5, 18, 6, 19, 7, 32, 20, 33, 11, 34, 8, 35, 22, 9, 23, 10, 36, 37, 24, 11, 38, 12, 39, 25, 13]
def pg : List ℕ := [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def dp : List ℕ := [7, 0, 0, 1, 1, 8, 2, 1, 2, 6, 5, 3, 4, 2, 7, 9, 4, 3, 3, 2, 6, 7, 7, 4, 5, 3, 6, 8, 7, 5, 6, 6, 5, 6, 4, 5, 5, 4, 4, 3]
def dvd : 55 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t55 55 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t55 55 5 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t55 55 5 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t55.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t55 kd = true := by decide +kernel
end CutSound.LinQG55
end
section
namespace CutSound.LinQG69
def kd : List ℕ := [0, 0, 0, 0]
def gs : List ℕ := [1, 3]
def pa : List ℕ := [9, 0, 1, 0, 18, 2, 1, 10, 28, 36, 5, 19, 37, 2, 20, 3, 12, 29, 30, 13, 10, 39, 4, 22, 30, 5, 14, 31, 40, 36, 37, 6, 24, 32, 7, 15, 18, 40, 16, 25, 20, 8, 26, 34]
def pg : List ℕ := [1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
def dp : List ℕ := [11, 0, 1, 0, 9, 2, 1, 4, 7, 10, 3, 4, 7, 2, 5, 1, 8, 11, 8, 3, 4, 5, 10, 11, 8, 3, 6, 3, 6, 10, 7, 2, 9, 10, 5, 2, 9, 6, 9, 4, 5, 8, 7, 6]
def dvd : 69 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t69 69 = true := by decide +kernel
def gen : MulGen.genB Pilot.LinT.t69 69 11 kd gs pa pg dp = true := by decide +kernel
def mul : ClassQ.mulB Pilot.LinT.t69 69 11 kd = true := MulGen.mulB_of_gen res gen
def kds : ClassQ.kdB kd Pilot.LinT.t69.J = true := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t69 kd = true := by decide +kernel
end CutSound.LinQG69
end
