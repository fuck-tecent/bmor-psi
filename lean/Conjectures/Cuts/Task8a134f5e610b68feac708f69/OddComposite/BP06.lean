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
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.BP05

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.BP06 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section

namespace EvenEightA524
namespace FastUnpack
open Finset PackedWord HistSieve RowSieve UBound
noncomputable section
set_option maxHeartbeats 3000000 in
theorem buildAllH1Fast_sound {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    {sh w : ℕ} (hsh1 : sp.shMin ≤ sh) (hsh2 : sh ≤ 3) (hw : 16 ≤ w) :
    let hs := buildAllH1Fast sp rows sh w
    hs.length = sp.phi ∧
    ∀ c < sp.phi,
      hs.getD c 0 = word (2 ^ w) (totalLenQ sh)
        (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)) ∧
      ∀ s < totalLenQ sh, countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s) < 2 ^ w := by
  have hshMin3 : sp.shMin ≤ 3 := hsv.2.2.2.2.1
  have hphi_lt : ∀ c < sp.phi, elemIdx sp c < sp.q := fun c hc => (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc).2.1
  let d0 := 15 - sp.shMin
  let rlen0 := 1 <<< d0
  let dsh := sh - sp.shMin
  let rlen := rlen0 >>> dsh
  let dOut := d0 + 4 - dsh
  have hrlen0_eq : rlen0 = 2 ^ d0 := Nat.one_shiftLeft d0
  have hrlen0_row : rlen0 = rowLenQ sp.shMin := by
    dsimp only [rlen0, d0]; unfold rowLenQ NROW; interval_cases sp.shMin <;> decide
  have hrlen_row : rlen = rowLenQ sh := by
    dsimp only [rlen, rlen0, d0, dsh]; unfold rowLenQ NROW
    interval_cases sp.shMin <;> interval_cases sh <;> first | omega | decide
  have hrlen_pow : rlen = 2 ^ (d0 - dsh) := by
    dsimp only [rlen, rlen0, d0, dsh]
    interval_cases sp.shMin <;> interval_cases sh <;> first | omega | decide
  have hrlen_mul : rlen * 2 ^ dsh = rlen0 := by
    rw [hrlen_pow, hrlen0_eq, ← pow_add, Nat.sub_add_cancel (by dsimp [d0, dsh]; omega)]
  have hrow0_mul : rlen0 * 2 ^ sp.shMin = NROW := by
    rw [hrlen0_row]; unfold rowLenQ NROW; interval_cases sp.shMin <;> decide
  have hrow_mul : rlen * 2 ^ sh = NROW := by
    rw [hrlen_row]; unfold rowLenQ NROW; interval_cases sh <;> decide
  have hdOut_eq : 16 * rlen = 2 ^ dOut := by
    rw [hrlen_pow, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; dsimp [dOut, d0, dsh]; omega
  have hF_def : ∀ (r0 cnt b : ℕ) (sub : List (List ℕ)),
      r0 + cnt ≤ 234 → ∀ (hsubl : sub.length = cnt), (b = 1 ∨ b = 2 ∨ b = 4) →
      (∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) →
      ∀ c (hc : c < sp.phi),
        let g := c / 4; let t := c % 4
        let S := (4 * b) <<< dsh
        let sm := repW (4 * b) (16 * rlen0) ((1 <<< b) - 1)
        let em := if S < w then mkExpandMasks w S dOut 1 else []
        let cm := if w < S then mkCompactMasks S w (1 <<< dOut) 0 dOut else []
        (catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub g).map fun p =>
          (p.1, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) dsh ((p.2 >>> (t * b)) &&& sm))))).2 =
        word (2 ^ w) (cnt * rlen) (fun s =>
          countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r0 * rlen + s))) := by
    intro r0 cnt b sub hr0c hsubl hb hsub_eq c hc g t S sm em cm
    have hb_pos : 0 < b := by rcases hb with rfl | rfl | rfl <;> decide
    have ht4 : t < 4 := Nat.mod_lt c (by decide)
    have hg_lt : g < (sp.phi + 3) / 4 := by dsimp [g]; omega
    have hS_eq : S = (4 * b) * 2 ^ dsh := Nat.shiftLeft_eq _ _
    have hcf := chunksOf_flatten 16 (by decide) 256 sub (by omega)
    set cls := chunksOf 16 256 sub
    have hfold_map : ∀ {β : Type} (xs : List (List (List ℕ))) (fn : List (List ℕ) → β),
        (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) 0 = xs.flatten.length := by
      intro β xs fn
      have hgen : ∀ v, (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) v = v + xs.flatten.length := by
        induction xs with
        | nil => intro v; simp
        | cons a tl ih => intro v; simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]; rw [ih]; omega
      simpa using hgen 0
    have hslab_get : ∀ s (hs : s < cls.length) i (hi : i < (cls[s]'hs).length),
        let off := (cls.take s).flatten.length
        ∃ (hlt : off + i < cnt), (cls[s]'hs)[i]'hi = sub[off + i]'(hsubl.symm ▸ hlt) := by
      intro s hs i hi off
      have hfl : cls.flatten = sub := hcf.1
      have hspl : cls = cls.take s ++ cls[s]'hs :: cls.drop (s + 1) := by
        have := List.take_append_drop s cls
        rw [List.drop_eq_getElem_cons hs] at this; exact this.symm
      have hfl2 : sub = (cls.take s).flatten ++ (cls[s]'hs) ++ (cls.drop (s + 1)).flatten := by
        rw [← hfl]; conv_lhs => rw [hspl]
        rw [List.flatten_append, List.flatten_cons, List.append_assoc]
      have hlen_ge : off + (cls[s]'hs).length ≤ cnt := by
        have := congrArg List.length hfl2; simp only [hsubl, List.length_append] at this; omega
      refine ⟨by omega, ?_⟩
      have heq : sub[off + i]'(by rw [hsubl]; omega) =
          (((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten)[off + i]'(by simp only [List.length_append]; omega) := by
        congr 1
      rw [heq, List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega : off ≤ off + i)]
      congr 1; omega
    let ps := (catGroupSlabs 4 b rlen0 sub g).map fun p =>
      (p.1, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) dsh ((p.2 >>> (t * b)) &&& sm)))
    have hps_eq : ps = cls.map fun sl =>
        (sl.length, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) dsh
          (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> (t * b)) &&& sm))) := by
      dsimp only [ps, catGroupSlabs]; rw [List.map_map]; rfl
    have hcv := catVar_spec w rlen ps (fun s =>
      countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r0 * rlen + s))) (fun idx hidx => by
      have hidx' : idx < cls.length := by rw [hps_eq, List.length_map] at hidx; exact hidx
      have htake_fold : (ps.take idx).foldl (fun acc p => acc + p.1) 0 = (cls.take idx).flatten.length := by
        rw [hps_eq, ← List.map_take]; exact hfold_map (cls.take idx) _
      dsimp only; rw [htake_fold]
      set sl := cls[idx]'hidx'
      set off := (cls.take idx).flatten.length
      have hsl_le : sl.length ≤ 16 := hcf.2 sl (List.getElem_mem hidx')
      have hp_get : (ps[idx]'hidx) = (sl.length, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) dsh
          (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> (t * b)) &&& sm))) := by
        simp [hps_eq, sl]
      rw [hp_get]; dsimp only
      let getA := fun c' => if c' < sp.phi then elemIdx sp c' else 1
      let Fslot := fun slot j =>
        if j / rlen0 < sl.length then
          ∑ v ∈ range (2 ^ sp.shMin),
            cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + (off + j / rlen0)) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
              (MicroGrid.endpoint0 (baseOrigin + (r0 + (off + j / rlen0)) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
              (getA (4 * g + slot))
        else 0
      have hrp : 0 < rlen0 := by rw [hrlen0_eq]; exact Nat.two_pow_pos _
      have hF_bd : ∀ j < 16 * rlen0,
          Fslot 0 j < 2 ^ b ∧ Fslot 1 j < 2 ^ b ∧ Fslot 2 j < 2 ^ b ∧ Fslot 3 j < 2 ^ b := fun j _ => by
        dsimp only [Fslot]; split_ifs with hj
        · obtain ⟨h_lt, _⟩ := hslab_get idx hidx' (j / rlen0) hj
          have hrb := (hsub_eq (off + j / rlen0) h_lt).2
          have hrm := (hrows (r0 + (off + j / rlen0)) (by omega)).2 g hg_lt
          have h4 := hrm.2 (j % rlen0) (by rw [← hrlen0_row]; exact Nat.mod_lt j hrp)
          rw [hrb] at h4; simpa only [getA, add_zero] using h4
        · exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b⟩
      have hcat_sl : (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 =
          word (2 ^ (4 * b)) (16 * rlen0) (pack4Fn b (Fslot 0) (Fslot 1) (Fslot 2) (Fslot 3)) := by
        have hc_ := catTree_spec (4 * b) rlen0 (sl.map fun rgs => rgs.getD g 0)
          (pack4Fn b (Fslot 0) (Fslot 1) (Fslot 2) (Fslot 3)) (fun i hi => by
            have hi' : i < sl.length := by simpa using hi
            simp only [List.getElem_map]
            obtain ⟨h_lt, h_eq⟩ := hslab_get idx hidx' i hi'
            have ⟨hs_r, hs_b⟩ := hsub_eq (off + i) h_lt
            rw [h_eq, hs_r]
            have hrm := (hrows (r0 + (off + i)) (by omega)).2 g hg_lt
            have hw0 := hrm.1; rw [hs_b, ← hrlen0_row] at hw0; rw [hw0]
            refine word_congr fun j hj => ?_
            have hdiv : (i * rlen0 + j) / rlen0 = i := by
              rw [mul_comm, Nat.mul_add_div hrp, Nat.div_eq_of_lt hj, add_zero]
            have hmod : (i * rlen0 + j) % rlen0 = j := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            simp only [pack4Fn, Fslot, getA, hdiv, hmod, hi', ↓reduceIte, add_zero])
        rw [hc_.2, List.length_map]
        rw [word_pad_zeros_fu (2 ^ (4 * b)) (sl.length * rlen0) (16 * rlen0) (Nat.mul_le_mul_right _ hsl_le)]
        refine word_congr fun j _ => ?_
        by_cases hj : j < sl.length * rlen0
        · simp [hj]
        · have hge : ¬(j / rlen0 < sl.length) := fun hlt => hj (by
            have hdm : j / rlen0 * rlen0 + j % rlen0 = j := by rw [mul_comm]; exact Nat.div_add_mod j rlen0
            have hml : j % rlen0 < rlen0 := Nat.mod_lt j hrp
            have hle : (j / rlen0 + 1) * rlen0 ≤ sl.length * rlen0 := Nat.mul_le_mul_right _ hlt
            nlinarith only [hdm, hml, hle])
          simp [hj, pack4Fn, Fslot, hge]
      let Fsel := fun j => if t = 0 then Fslot 0 j else if t = 1 then Fslot 1 j else if t = 2 then Fslot 2 j else Fslot 3 j
      have hFsel_eq : ∀ j, Fsel j =
          if j / rlen0 < sl.length then
            ∑ v ∈ range (2 ^ sp.shMin),
              cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + (off + j / rlen0)) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
                (MicroGrid.endpoint0 (baseOrigin + (r0 + (off + j / rlen0)) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
                (elemIdx sp c)
          else 0 := fun j => by
        have hct : 4 * g + t = c := by dsimp [g, t]; omega
        dsimp only [Fsel, Fslot, getA]
        interval_cases t <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, Nat.reduceEqDiff, hct, hc, add_zero]
      have hFsel_lt : ∀ j < 16 * rlen0, Fsel j < 2 ^ (4 * b) := fun j hj => by
        obtain ⟨h0, h1, h2, h3⟩ := hF_bd j hj
        have hle : 2 ^ b ≤ 2 ^ (4 * b) := Nat.pow_le_pow_right (by decide) (by omega)
        dsimp only [Fsel]; split_ifs <;> omega
      have hmask_eq : (1 : ℕ) <<< b = 2 ^ b := Nat.one_shiftLeft b
      rw [hcat_sl]; dsimp only [sm]; rw [hmask_eq, extract_pack4_slot hb_pos ht4 hF_bd]
      have hfold_n : 16 * rlen0 = 2 ^ dOut * 2 ^ dsh := by rw [← hdOut_eq, mul_assoc, hrlen_mul]
      rw [hfold_n, foldInPlace_word dsh (4 * b) (2 ^ dOut) Fsel (by omega) (fun j hj => hFsel_lt j (hfold_n ▸ hj))]
      rw [← hS_eq]
      let Gf := fun s => ∑ u ∈ range (2 ^ dsh), Fsel (s * 2 ^ dsh + u)
      have hGf_lt_16 : ∀ s < 2 ^ dOut, Gf s < 2 ^ 7 := fun s hs => by
        have hdsh3 : dsh ≤ 3 := by dsimp only [dsh]; omega
        have h2d : 2 ^ dsh ≤ 8 := (Nat.pow_le_pow_right (by decide) hdsh3).trans (by decide)
        have h2b : 2 ^ b ≤ 16 := by rcases hb with rfl | rfl | rfl <;> decide
        have hle : Gf s ≤ ∑ _u ∈ range (2 ^ dsh), (2 ^ b - 1) := Finset.sum_le_sum fun u hu => by
          have hu' := mem_range.mp hu
          have hj : s * 2 ^ dsh + u < 16 * rlen0 := by
            rw [hfold_n]
            have h1 : (s + 1) * 2 ^ dsh ≤ 2 ^ dOut * 2 ^ dsh := Nat.mul_le_mul_right _ hs
            rw [add_mul, one_mul] at h1; omega
          obtain ⟨h0, h1, h2, h3⟩ := hF_bd _ hj
          dsimp only [Fsel]; split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
        have h120 : 2 ^ dsh * (2 ^ b - 1) ≤ 8 * 15 := Nat.mul_le_mul h2d (by omega)
        omega
      have hGf_ltS : ∀ s < 2 ^ dOut, Gf s < 2 ^ S := fun s hs => by
        by_cases hd0 : dsh = 0
        · have hgf0 : Gf s = Fsel s := by dsimp only [Gf]; rw [hd0]; simp
          rw [hgf0, hS_eq, hd0, pow_zero, mul_one]
          exact hFsel_lt s (by rw [hfold_n, hd0, pow_zero, mul_one]; exact hs)
        · have h2le : 2 ≤ 2 ^ dsh := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ dsh)
          have hS8 : 8 ≤ S := by
            rw [hS_eq]; exact le_trans (by decide : 8 ≤ 4 * 2) (Nat.mul_le_mul (by omega) h2le)
          exact (hGf_lt_16 s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hGf_ltW : ∀ s < 2 ^ dOut, Gf s < 2 ^ w := fun s hs =>
        (hGf_lt_16 s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [resizeLanes_word (by rw [hS_eq]; positivity) (by omega) (by dsimp [dOut, d0, dsh]; omega) Gf hGf_ltS hGf_ltW]
      rw [word_pad_zeros_fu (2 ^ w) (sl.length * rlen) (2 ^ dOut) (by rw [← hdOut_eq]; exact Nat.mul_le_mul_right _ hsl_le)]
      refine word_congr fun s hs => ?_
      have hrp' : 0 < rlen := by rw [hrlen_pow]; exact Nat.two_pow_pos _
      by_cases hsl_s : s < sl.length * rlen
      · rw [ite_eq_left hsl_s]
        have hq_lt : s / rlen < sl.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hq_sub : off + s / rlen < cnt := (hslab_get idx hidx' (s / rlen) hq_lt).1
        have hsdm : s / rlen * rlen + s % rlen = s := by rw [mul_comm]; exact Nat.div_add_mod s rlen
        have hsu_div : ∀ u < 2 ^ dsh, (s * 2 ^ dsh + u) / rlen0 = s / rlen ∧
            (s * 2 ^ dsh + u) % rlen0 = (s % rlen) * 2 ^ dsh + u := fun u hu => by
          have hrem_lt : (s % rlen) * 2 ^ dsh + u < rlen0 := by
            rw [← hrlen_mul]
            have h1 : (s % rlen + 1) * 2 ^ dsh ≤ rlen * 2 ^ dsh := Nat.mul_le_mul_right _ (Nat.mod_lt s hrp')
            rw [add_mul, one_mul] at h1; omega
          have heq : s * 2 ^ dsh + u = rlen0 * (s / rlen) + ((s % rlen) * 2 ^ dsh + u) := by
            rw [← hrlen_mul]; conv_lhs => rw [← hsdm]
            ring
          exact ⟨by rw [heq, Nat.mul_add_div hrp, Nat.div_eq_of_lt hrem_lt, add_zero],
                 by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]⟩
        dsimp only [Gf]
        have hrewrite : (∑ u ∈ range (2 ^ dsh), Fsel (s * 2 ^ dsh + u)) =
            ∑ u ∈ range (2 ^ dsh), ∑ v ∈ range (2 ^ sp.shMin),
              cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + (off + s / rlen)) * NROW + (((s % rlen) * 2 ^ dsh + u) * 2 ^ sp.shMin + v)))
                (MicroGrid.endpoint0 (baseOrigin + (r0 + (off + s / rlen)) * NROW + (((s % rlen) * 2 ^ dsh + u) * 2 ^ sp.shMin + v)))
                (elemIdx sp c) := Finset.sum_congr rfl fun u hu => by
          rw [hFsel_eq, (hsu_div u (mem_range.mp hu)).1, (hsu_div u (mem_range.mp hu)).2, ite_eq_left hq_lt]
        rw [hrewrite, nest_sum_pow sp.shMin dsh (fun x => cntW9 sp.q
          (MicroGrid.left0 (baseOrigin + (r0 + (off + s / rlen)) * NROW + x))
          (MicroGrid.endpoint0 (baseOrigin + (r0 + (off + s / rlen)) * NROW + x)) (elemIdx sp c)) (s % rlen),
          show sp.shMin + dsh = sh by dsimp [dsh]; omega]
        have hs_tot : r0 * rlen + (off * rlen + s) < totalLenQ sh := by
          unfold totalLenQ; rw [← hrlen_row]
          have h1 : (r0 + off + s / rlen + 1) * rlen ≤ 234 * rlen := Nat.mul_le_mul_right _ (by omega)
          have h2 : s % rlen < rlen := Nat.mod_lt s hrp'
          rw [show (r0 + off + s / rlen + 1) * rlen = r0 * rlen + off * rlen + s / rlen * rlen + rlen by ring] at h1
          omega
        rw [← sum_cntW9_eq_countQ1 hmono (hphi_lt c hc) (by omega) _ hs_tot]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hidx_eq : baseOrigin + (r0 + (off + s / rlen)) * NROW + (s % rlen * 2 ^ sh + v) =
            baseOrigin + ((r0 * rlen + (off * rlen + s)) * 2 ^ sh + v) := by
          rw [← hrow_mul]; conv_rhs => rw [← hsdm]
          ring
        rw [hidx_eq]
      · rw [ite_eq_right hsl_s]; dsimp only [Gf]
        apply Finset.sum_eq_zero; intro u hu
        rw [hFsel_eq, ite_eq_right]
        intro hlt; apply hsl_s
        have h1 : s * 2 ^ dsh + u < sl.length * rlen0 := by
          have hdm := Nat.div_add_mod (s * 2 ^ dsh + u) rlen0
          have hm := Nat.mod_lt (s * 2 ^ dsh + u) hrp
          have hq := Nat.mul_le_mul_right rlen0 hlt
          rw [Nat.succ_eq_add_one, add_mul, one_mul] at hq; rw [mul_comm] at hdm; omega
        rw [← hrlen_mul, ← mul_assoc] at h1
        have hge : sl.length * rlen * 2 ^ dsh ≤ s * 2 ^ dsh := Nat.mul_le_mul_right _ (by omega)
        omega)
    rw [hcv.2, hps_eq, hfold_map, hcf.1, hsubl]
  have h1 := hF_def 0 196 1 (rows.take 196) (by decide) (by simp [hlen]) (Or.inl rfl)
    (fun i hi => ⟨by simp only [List.getElem_take, zero_add]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits, hi]⟩)
  have h2 := hF_def 196 23 2 ((rows.drop 196).take 23) (by decide) (by simp [hlen]) (Or.inr (Or.inl rfl))
    (fun i hi => ⟨by simp only [List.getElem_take, List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
  have h3 := hF_def 219 15 4 (rows.drop 219) (by decide) (by simp [hlen]) (Or.inr (Or.inr rfl))
    (fun i hi => ⟨by simp only [List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
  have href := buildAllH1_sound hsv hmono hlen hrows hsh1 hsh2 hw
  have hlen_fast : (buildAllH1Fast sp rows sh w).length = sp.phi := by
    unfold buildAllH1Fast; dsimp only; split_ifs <;> simp
  refine ⟨hlen_fast, fun c hc => ⟨?_, (href.2 c hc).2⟩⟩
  unfold buildAllH1Fast
  dsimp only
  have h196_23 : 196 * rlen + 23 * rlen = 219 * rlen := by ring
  have h219_15 : 196 * rlen + 23 * rlen + 15 * rlen = totalLenQ sh := by unfold totalLenQ; rw [← hrlen_row]; ring
  have hg_lt : c / 4 < (sp.phi + 3) / 4 := by omega
  by_cases hd0 : dsh = 0
  · have hsh_eq : sh = sp.shMin := by dsimp only [dsh] at hd0; omega
    have hrlen_eq0 : rlen = rlen0 := by dsimp only [rlen]; rw [hd0]; simp
    have hF0 : ∀ (r0 cnt b : ℕ) (sub : List (List ℕ)),
        r0 + cnt ≤ 234 → ∀ (hsubl : sub.length = cnt), (b = 1 ∨ b = 2 ∨ b = 4) →
        (∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) →
        let g := c / 4; let t := c % 4
        let em := if 4 * b < w then mkExpandMasks w (4 * b) dOut 1 else []
        (((catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub g).map fun p =>
            (p.1, resizeLanes (4 * b) w dOut em [] p.2))).2 >>> (t * b)) &&& repW w (cnt * rlen) (2 ^ b - 1)) =
        word (2 ^ w) (cnt * rlen) (fun s =>
          countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r0 * rlen + s))) := by
      intro r0 cnt b sub hr0c hsubl hb hsub_eq g t em
      have hb_pos : 0 < b := by rcases hb with rfl | rfl | rfl <;> decide
      have h4bw : 4 * b ≤ w := by rcases hb with rfl | rfl | rfl <;> omega
      have ht4 : t < 4 := Nat.mod_lt c (by decide)
      have hrp : 0 < rlen0 := by rw [hrlen0_eq]; exact Nat.two_pow_pos _
      let getA := fun c' => if c' < sp.phi then elemIdx sp c' else 1
      let Gslot := fun slot s =>
        if s / rlen0 < cnt then
          ∑ v ∈ range (2 ^ sp.shMin),
            cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + s / rlen0) * NROW + ((s % rlen0) * 2 ^ sp.shMin + v)))
              (MicroGrid.endpoint0 (baseOrigin + (r0 + s / rlen0) * NROW + ((s % rlen0) * 2 ^ sp.shMin + v)))
              (getA (4 * g + slot))
        else 0
      have hG_bd : ∀ s < cnt * rlen,
          Gslot 0 s < 2 ^ b ∧ Gslot 1 s < 2 ^ b ∧ Gslot 2 s < 2 ^ b ∧ Gslot 3 s < 2 ^ b := fun s hs => by
        rw [hrlen_eq0] at hs
        have hq : s / rlen0 < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hrb := (hsub_eq (s / rlen0) hq).2
        have hrm := (hrows (r0 + s / rlen0) (by omega)).2 g hg_lt
        have h4 := hrm.2 (s % rlen0) (by rw [← hrlen0_row]; exact Nat.mod_lt s hrp)
        rw [hrb] at h4; dsimp only [Gslot]; simp only [hq, ↓reduceIte, getA, add_zero]; exact h4
      have hcf := chunksOf_flatten 16 (by decide) 256 sub (by omega)
      set cls := chunksOf 16 256 sub
      have hfold_map : ∀ {β : Type} (xs : List (List (List ℕ))) (fn : List (List ℕ) → β),
          (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) 0 = xs.flatten.length := by
        intro β xs fn
        have hgen : ∀ v, (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) v = v + xs.flatten.length := by
          induction xs with
          | nil => intro v; simp
          | cons a tl ih => intro v; simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]; rw [ih]; omega
        simpa using hgen 0
      have hslab_get : ∀ s (hs : s < cls.length) i (hi : i < (cls[s]'hs).length),
          let off := (cls.take s).flatten.length
          ∃ (hlt : off + i < cnt), (cls[s]'hs)[i]'hi = sub[off + i]'(hsubl.symm ▸ hlt) := by
        intro s hs i hi off
        have hfl : cls.flatten = sub := hcf.1
        have hspl : cls = cls.take s ++ cls[s]'hs :: cls.drop (s + 1) := by
          have := List.take_append_drop s cls; rw [List.drop_eq_getElem_cons hs] at this; exact this.symm
        have hfl2 : sub = (cls.take s).flatten ++ (cls[s]'hs) ++ (cls.drop (s + 1)).flatten := by
          rw [← hfl]; conv_lhs => rw [hspl]; rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
        have hlen_ge : off + (cls[s]'hs).length ≤ cnt := by
          have := congrArg List.length hfl2; simp only [hsubl, List.length_append] at this; omega
        refine ⟨by omega, ?_⟩
        have heq : sub[off + i]'(by rw [hsubl]; omega) =
            (((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten)[off + i]'(by simp only [List.length_append]; omega) := by congr 1
        rw [heq, List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (by omega : off ≤ off + i)]
        congr 1; omega
      let ps := (catGroupSlabs 4 b rlen0 sub g).map fun p => (p.1, resizeLanes (4 * b) w dOut em [] p.2)
      have hps_eq : ps = cls.map fun sl =>
          (sl.length, resizeLanes (4 * b) w dOut em [] (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2) := by
        dsimp only [ps, catGroupSlabs]; rw [List.map_map]; rfl
      have hcv := catVar_spec w rlen ps (pack4Fn b (Gslot 0) (Gslot 1) (Gslot 2) (Gslot 3)) (fun idx hidx => by
        have hidx' : idx < cls.length := by rw [hps_eq, List.length_map] at hidx; exact hidx
        have htake_fold : (ps.take idx).foldl (fun acc p => acc + p.1) 0 = (cls.take idx).flatten.length := by
          rw [hps_eq, ← List.map_take]; exact hfold_map (cls.take idx) _
        dsimp only; rw [htake_fold]
        set sl := cls[idx]'hidx'
        set off := (cls.take idx).flatten.length
        have hsl_le : sl.length ≤ 16 := hcf.2 sl (List.getElem_mem hidx')
        have hp_get : (ps[idx]'hidx) = (sl.length, resizeLanes (4 * b) w dOut em []
            (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2) := by simp [hps_eq, sl]
        rw [hp_get]; dsimp only
        let Fpad := fun j => if j < sl.length * rlen0 then
          pack4Fn b (Gslot 0) (Gslot 1) (Gslot 2) (Gslot 3) (off * rlen0 + j) else 0
        have hcat_sl : (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 =
            word (2 ^ (4 * b)) (2 ^ dOut) Fpad := by
          have hc_ := catTree_spec (4 * b) rlen0 (sl.map fun rgs => rgs.getD g 0)
            (fun j => pack4Fn b (Gslot 0) (Gslot 1) (Gslot 2) (Gslot 3) (off * rlen0 + j)) (fun i hi => by
              have hi' : i < sl.length := by simpa using hi
              simp only [List.getElem_map]
              obtain ⟨h_lt, h_eq⟩ := hslab_get idx hidx' i hi'
              have ⟨hs_r, hs_b⟩ := hsub_eq (off + i) h_lt
              rw [h_eq, hs_r]
              have hrm := (hrows (r0 + (off + i)) (by omega)).2 g hg_lt
              have hw0 := hrm.1; rw [hs_b, ← hrlen0_row] at hw0; rw [hw0]
              refine word_congr fun j hj => ?_
              have hsum_eq : off * rlen0 + (i * rlen0 + j) = rlen0 * (off + i) + j := by ring
              have hdiv : (off * rlen0 + (i * rlen0 + j)) / rlen0 = off + i := by
                rw [hsum_eq, Nat.mul_add_div hrp, Nat.div_eq_of_lt hj, add_zero]
              have hmod : (off * rlen0 + (i * rlen0 + j)) % rlen0 = j := by
                rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              have h_lt' : off + i < cnt := h_lt
              simp only [pack4Fn, Gslot, getA, hdiv, hmod, h_lt', ↓reduceIte, add_zero])
          rw [hc_.2, List.length_map, word_pad_zeros_fu (2 ^ (4 * b)) (sl.length * rlen0) (2 ^ dOut)
              (by rw [← hdOut_eq, hrlen_eq0]; exact Nat.mul_le_mul_right _ hsl_le)]
        have hFpad_lt : ∀ j < 2 ^ dOut, Fpad j < 2 ^ (4 * b) := fun j _ => by
          dsimp only [Fpad]; split_ifs with hj
          · have hq : j / rlen0 < sl.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            have h_lt := (hslab_get idx hidx' (j / rlen0) hq).1
            have htot : off * rlen0 + j < cnt * rlen := by
              rw [hrlen_eq0]
              have h1 : (off + j / rlen0 + 1) * rlen0 ≤ cnt * rlen0 := Nat.mul_le_mul_right _ (by omega)
              have h2 : j / rlen0 * rlen0 + j % rlen0 = j := by rw [mul_comm]; exact Nat.div_add_mod j rlen0
              have h3 : j % rlen0 < rlen0 := Nat.mod_lt j hrp
              rw [show (off + j / rlen0 + 1) * rlen0 = off * rlen0 + j / rlen0 * rlen0 + rlen0 by ring] at h1
              omega
            obtain ⟨h0, h1, h2, h3⟩ := hG_bd _ htot; unfold pack4Fn
            have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
            have h3b : 2 ^ (3 * b) = 2 ^ (2 * b) * 2 ^ b := by rw [show 3 * b = 2 * b + b by omega, pow_add]
            have h4b : 2 ^ (4 * b) = 2 ^ (3 * b) * 2 ^ b := by rw [show 4 * b = 3 * b + b by omega, pow_add]
            nlinarith only [h0, h1, h2, h3, h2b, h3b, h4b, Nat.two_pow_pos b, Nat.two_pow_pos (2 * b), Nat.two_pow_pos (3 * b)]
          · exact Nat.two_pow_pos _
        have hFpad_ltW : ∀ j < 2 ^ dOut, Fpad j < 2 ^ w := fun j hj =>
          (hFpad_lt j hj).trans_le (Nat.pow_le_pow_right (by decide) h4bw)
        have hcm_eq : ([] : List (ℕ × ℕ)) = (if w < 4 * b then mkCompactMasks (4 * b) w (1 <<< dOut) 0 dOut else []) := by
          rw [ite_eq_right (by omega)]
        rw [hcat_sl, hcm_eq, resizeLanes_word (by omega) (by omega) (by dsimp [dOut, d0, dsh]; omega) Fpad hFpad_lt hFpad_ltW]
        rw [word_pad_zeros_fu (2 ^ w) (sl.length * rlen) (2 ^ dOut) (by rw [← hdOut_eq]; exact Nat.mul_le_mul_right _ hsl_le)]
        simp only [Fpad, hrlen_eq0])
      change ((catVar (w * rlen) ps).2 >>> (t * b)) &&& repW w (cnt * rlen) (2 ^ b - 1) = _
      rw [hcv.2, hps_eq, hfold_map, hcf.1, hsubl, extract_pack4_slot_w hb_pos ht4 h4bw hG_bd]
      refine word_congr fun s hs => ?_
      rw [hrlen_eq0] at hs
      have hq : s / rlen0 < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hsdm : s / rlen0 * rlen0 + s % rlen0 = s := by rw [mul_comm]; exact Nat.div_add_mod s rlen0
      have hct : 4 * g + t = c := by dsimp [g, t]; omega
      have hsel : (if t = 0 then Gslot 0 s else if t = 1 then Gslot 1 s else if t = 2 then Gslot 2 s else Gslot 3 s) =
          ∑ v ∈ range (2 ^ sp.shMin),
            cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + s / rlen0) * NROW + ((s % rlen0) * 2 ^ sp.shMin + v)))
              (MicroGrid.endpoint0 (baseOrigin + (r0 + s / rlen0) * NROW + ((s % rlen0) * 2 ^ sp.shMin + v)))
              (elemIdx sp c) := by
        dsimp only [Gslot, getA]; simp only [hq, ↓reduceIte]
        interval_cases t <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, Nat.reduceEqDiff, hct, hc, add_zero]
      rw [hsel]
      have hs_tot : r0 * rlen + s < totalLenQ sh := by
        unfold totalLenQ; rw [← hrlen_row, hrlen_eq0]
        have h1 : (r0 + cnt) * rlen0 ≤ 234 * rlen0 := Nat.mul_le_mul_right _ hr0c
        rw [add_mul] at h1; omega
      rw [← sum_cntW9_eq_countQ1 hmono (hphi_lt c hc) (by omega) _ hs_tot, hsh_eq]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hidx : baseOrigin + (r0 + s / rlen0) * NROW + (s % rlen0 * 2 ^ sp.shMin + v) =
          baseOrigin + ((r0 * rlen + s) * 2 ^ sp.shMin + v) := by
        rw [hrlen_eq0, ← hrow0_mul]
        conv_rhs => rw [← hsdm]
        ring
      rw [hidx]
    rw [ite_eq_left hd0, List.getD_eq_getElem _ _ (by simp [hc])]
    simp only [List.getElem_map, List.getElem_range]
    have hget0 : ∀ (b : ℕ) (sub : List (List ℕ)) (em : List ℕ),
        ((List.range ((sp.phi + 3) / 4)).map fun g =>
          (catVarTree (w * rlen) 8 ((catGroupSlabs 4 b rlen0 sub g).map fun p =>
            (p.1, resizeLanes (4 * b) w dOut em [] p.2))).2).getD (c / 4) 0 =
        (catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub (c / 4)).map fun p =>
          (p.1, resizeLanes (4 * b) w dOut em [] p.2))).2 := fun b sub em => by
      rw [List.getD_eq_getElem _ _ (by simp [hg_lt]), List.getElem_map, List.getElem_range, catVarTree_eq]
    have he1 := hF0 0 196 1 (rows.take 196) (by decide) (by simp [hlen]) (Or.inl rfl)
      (fun i hi => ⟨by simp only [List.getElem_take, zero_add]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits, hi]⟩)
    have he2 := hF0 196 23 2 ((rows.drop 196).take 23) (by decide) (by simp [hlen]) (Or.inr (Or.inl rfl))
      (fun i hi => ⟨by simp only [List.getElem_take, List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
    have he3 := hF0 219 15 4 (rows.drop 219) (by decide) (by simp [hlen]) (Or.inr (Or.inr rfl))
      (fun i hi => ⟨by simp only [List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
    simp only [zero_mul, zero_add, mul_one, show 4 * 1 = 4 from rfl, show 2 ^ 1 - 1 = 1 from rfl] at he1
    simp only [show c % 4 * 2 = 2 * (c % 4) by ring, show c % 4 * 4 = 4 * (c % 4) by ring,
      show 4 * 2 = 8 from rfl, show 4 * 4 = 16 from rfl, show 2 ^ 2 - 1 = 3 from rfl, show 2 ^ 4 - 1 = 15 from rfl] at he2 he3
    rw [show (4 : ℕ) = 4 * 1 from rfl, hget0 1, show (8 : ℕ) = 4 * 2 from rfl, hget0 2, show (16 : ℕ) = 4 * 4 from rfl, hget0 4]
    simp only [show 4 * 1 = 4 from rfl, show 4 * 2 = 8 from rfl, show 4 * 4 = 16 from rfl]
    rw [he1, he2, he3,
        show w * 196 * rlen = w * (196 * rlen) by ring,
        show w * 219 * rlen = w * (196 * rlen + 23 * rlen) by ring,
        ← h196_23, ← h219_15]
    exact word_cat3 w (196 * rlen) (23 * rlen) (15 * rlen) _
  · rw [ite_eq_right hd0]
    by_cases hd1 : dsh = 1
    · have hrlen_mul1 : 2 * rlen = rlen0 := by rw [← hrlen_mul, hd1, pow_one]; ring
      have hF1 : ∀ (r0 cnt b : ℕ) (sub : List (List ℕ)),
          r0 + cnt ≤ 234 → ∀ (hsubl : sub.length = cnt), (b = 1 ∨ b = 2 ∨ b = 4) →
          (∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) →
          let g := c / 4; let t := c % 4; let p0 := t % 2; let hi := t / 2
          let S := 8 * b
          let pm := repW (2 * b) (2 * (16 * rlen0)) (2 ^ b - 1)
          let em := if S < w then mkExpandMasks w S dOut 1 else []
          let cm := if w < S then mkCompactMasks S w (1 <<< dOut) 0 dOut else []
          (((catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub g).map fun p =>
              (p.1, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> (p0 * b)) &&& pm))))).2 >>> (2 * b * hi)) &&&
            repW w (cnt * rlen) (2 ^ (2 * b) - 1)) =
          word (2 ^ w) (cnt * rlen) (fun s =>
            countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + (r0 * rlen + s))) := by
        intro r0 cnt b sub hr0c hsubl hb hsub_eq g t p0 hi S pm em cm
        have hb_pos : 0 < b := by rcases hb with rfl | rfl | rfl <;> decide
        have h4bw : 4 * b ≤ w := by rcases hb with rfl | rfl | rfl <;> omega
        have ht4 : t < 4 := Nat.mod_lt c (by decide)
        have hp02 : p0 < 2 := Nat.mod_lt t (by decide)
        have hhi2 : hi < 2 := by dsimp [hi]; omega
        have hrp : 0 < rlen0 := by rw [hrlen0_eq]; exact Nat.two_pow_pos _
        have hrp' : 0 < rlen := by rw [hrlen_pow]; exact Nat.two_pow_pos _
        let getA := fun c' => if c' < sp.phi then elemIdx sp c' else 1
        let Gslot := fun slot j =>
          if j / rlen0 < cnt then
            ∑ v ∈ range (2 ^ sp.shMin),
              cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + j / rlen0) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
                (MicroGrid.endpoint0 (baseOrigin + (r0 + j / rlen0) * NROW + ((j % rlen0) * 2 ^ sp.shMin + v)))
                (getA (4 * g + slot))
          else 0
        have hG_bd : ∀ j < cnt * rlen0,
            Gslot 0 j < 2 ^ b ∧ Gslot 1 j < 2 ^ b ∧ Gslot 2 j < 2 ^ b ∧ Gslot 3 j < 2 ^ b := fun j hj => by
          have hq : j / rlen0 < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hrb := (hsub_eq (j / rlen0) hq).2
          have hrm := (hrows (r0 + j / rlen0) (by omega)).2 g hg_lt
          have h4 := hrm.2 (j % rlen0) (by rw [← hrlen0_row]; exact Nat.mod_lt j hrp)
          rw [hrb] at h4; dsimp only [Gslot]; simp only [hq, ↓reduceIte, getA, add_zero]; exact h4
        let G0 := fun s => (if p0 = 0 then Gslot 0 (2 * s) else Gslot 1 (2 * s)) +
                           (if p0 = 0 then Gslot 0 (2 * s + 1) else Gslot 1 (2 * s + 1))
        let G1 := fun s => (if p0 = 0 then Gslot 2 (2 * s) else Gslot 3 (2 * s)) +
                           (if p0 = 0 then Gslot 2 (2 * s + 1) else Gslot 3 (2 * s + 1))
        have h2b_ge : 2 * 2 ^ b ≤ 2 ^ (2 * b) := by
          rw [show 2 * b = b + b by omega, pow_add]; exact Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hb_pos; simpa using this)
        have hG01_bd : ∀ s < cnt * rlen, G0 s < 2 ^ (2 * b) ∧ G1 s < 2 ^ (2 * b) := fun s hs => by
          have h0 := hG_bd (2 * s) (by rw [← hrlen_mul1]; nlinarith only [hs])
          have h1 := hG_bd (2 * s + 1) (by rw [← hrlen_mul1]; nlinarith only [hs])
          dsimp only [G0, G1]; split_ifs <;> omega
        have hcf := chunksOf_flatten 16 (by decide) 256 sub (by omega)
        set cls := chunksOf 16 256 sub
        have hfold_map : ∀ {β : Type} (xs : List (List (List ℕ))) (fn : List (List ℕ) → β),
            (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) 0 = xs.flatten.length := by
          intro β xs fn
          have hgen : ∀ v, (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) v = v + xs.flatten.length := by
            induction xs with
            | nil => intro v; simp
            | cons a tl ih => intro v; simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]; rw [ih]; omega
          simpa using hgen 0
        have hslab_get : ∀ s (hs : s < cls.length) i (hi_ : i < (cls[s]'hs).length),
            let off := (cls.take s).flatten.length
            ∃ (hlt : off + i < cnt), (cls[s]'hs)[i]'hi_ = sub[off + i]'(hsubl.symm ▸ hlt) := by
          intro s hs i hi_ off
          have hfl : cls.flatten = sub := hcf.1
          have hspl : cls = cls.take s ++ cls[s]'hs :: cls.drop (s + 1) := by
            have := List.take_append_drop s cls; rw [List.drop_eq_getElem_cons hs] at this; exact this.symm
          have hfl2 : sub = (cls.take s).flatten ++ (cls[s]'hs) ++ (cls.drop (s + 1)).flatten := by
            rw [← hfl]; conv_lhs => rw [hspl]; rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
          have hlen_ge : off + (cls[s]'hs).length ≤ cnt := by
            have := congrArg List.length hfl2; simp only [hsubl, List.length_append] at this; omega
          refine ⟨by omega, ?_⟩
          have heq : sub[off + i]'(by rw [hsubl]; omega) =
              (((cls.take s).flatten ++ cls[s]'hs) ++ (cls.drop (s + 1)).flatten)[off + i]'(by simp only [List.length_append]; omega) := by congr 1
          rw [heq, List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_right (by omega : off ≤ off + i)]
          congr 1; omega
        let ps := (catGroupSlabs 4 b rlen0 sub g).map fun p =>
          (p.1, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> (p0 * b)) &&& pm)))
        have hps_eq : ps = cls.map fun sl =>
            (sl.length, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) 1
              (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> (p0 * b)) &&& pm))) := by
          dsimp only [ps, catGroupSlabs]; rw [List.map_map]; rfl
        have hcv := catVar_spec w rlen ps (fun s => G0 s + 2 ^ (2 * b) * G1 s) (fun idx hidx => by
          have hidx' : idx < cls.length := by rw [hps_eq, List.length_map] at hidx; exact hidx
          have htake_fold : (ps.take idx).foldl (fun acc p => acc + p.1) 0 = (cls.take idx).flatten.length := by
            rw [hps_eq, ← List.map_take]; exact hfold_map (cls.take idx) _
          dsimp only; rw [htake_fold]
          set sl := cls[idx]'hidx'
          set off := (cls.take idx).flatten.length
          have hsl_le : sl.length ≤ 16 := hcf.2 sl (List.getElem_mem hidx')
          have hp_get : (ps[idx]'hidx) = (sl.length, resizeLanes S w dOut em cm (foldInPlace (4 * b) (16 * rlen0) 1
              (((catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 >>> (p0 * b)) &&& pm))) := by simp [hps_eq, sl]
          rw [hp_get]; dsimp only
          let fs := fun slot j => if j < sl.length * rlen0 then Gslot slot (off * rlen0 + j) else 0
          have hfs_bd : ∀ j < 16 * rlen0, fs 0 j < 2 ^ b ∧ fs 1 j < 2 ^ b ∧ fs 2 j < 2 ^ b ∧ fs 3 j < 2 ^ b := fun j _ => by
            dsimp only [fs]; split_ifs with hj
            · have hq : j / rlen0 < sl.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have h_lt := (hslab_get idx hidx' (j / rlen0) hq).1
              have htot : off * rlen0 + j < cnt * rlen0 := by
                have h1 : (off + j / rlen0 + 1) * rlen0 ≤ cnt * rlen0 := Nat.mul_le_mul_right _ (by omega)
                have h2 : j / rlen0 * rlen0 + j % rlen0 = j := by rw [mul_comm]; exact Nat.div_add_mod j rlen0
                have h3 : j % rlen0 < rlen0 := Nat.mod_lt j hrp
                rw [show (off + j / rlen0 + 1) * rlen0 = off * rlen0 + j / rlen0 * rlen0 + rlen0 by ring] at h1; omega
              exact hG_bd _ htot
            · exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b, Nat.two_pow_pos b⟩
          have hcat_sl : (catTree (4 * b * rlen0) (sl.map fun rgs => rgs.getD g 0)).2 =
              word (2 ^ (4 * b)) (16 * rlen0) (pack4Fn b (fs 0) (fs 1) (fs 2) (fs 3)) := by
            have hc_ := catTree_spec (4 * b) rlen0 (sl.map fun rgs => rgs.getD g 0)
              (fun j => pack4Fn b (Gslot 0) (Gslot 1) (Gslot 2) (Gslot 3) (off * rlen0 + j)) (fun i hi_ => by
                have hi' : i < sl.length := by simpa using hi_
                simp only [List.getElem_map]
                obtain ⟨h_lt, h_eq⟩ := hslab_get idx hidx' i hi'
                have ⟨hs_r, hs_b⟩ := hsub_eq (off + i) h_lt
                rw [h_eq, hs_r]
                have hrm := (hrows (r0 + (off + i)) (by omega)).2 g hg_lt
                have hw0 := hrm.1; rw [hs_b, ← hrlen0_row] at hw0; rw [hw0]
                refine word_congr fun j hj => ?_
                have hsum_eq : off * rlen0 + (i * rlen0 + j) = rlen0 * (off + i) + j := by ring
                have hdiv : (off * rlen0 + (i * rlen0 + j)) / rlen0 = off + i := by
                  rw [hsum_eq, Nat.mul_add_div hrp, Nat.div_eq_of_lt hj, add_zero]
                have hmod : (off * rlen0 + (i * rlen0 + j)) % rlen0 = j := by
                  rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
                have h_lt' : off + i < cnt := h_lt
                simp only [pack4Fn, Gslot, getA, hdiv, hmod, h_lt', ↓reduceIte, add_zero])
            rw [hc_.2, List.length_map, word_pad_zeros_fu (2 ^ (4 * b)) (sl.length * rlen0) (16 * rlen0)
                (Nat.mul_le_mul_right _ hsl_le)]
            refine word_congr fun j _ => ?_
            dsimp only [pack4Fn, fs]; split_ifs <;> simp
          have hpair_lt : ∀ j < 16 * rlen0,
              (if p0 = 0 then fs 0 j else fs 1 j) + 2 ^ (2 * b) * (if p0 = 0 then fs 2 j else fs 3 j) < 2 ^ (4 * b) := fun j hj => by
            obtain ⟨h0, h1, h2, h3⟩ := hfs_bd j hj
            have h4b : 2 ^ (4 * b) = 2 ^ (2 * b) * 2 ^ (2 * b) := by rw [show 4 * b = 2 * b + 2 * b by omega, pow_add]
            have hle_b : 2 ^ b ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
            split_ifs <;> nlinarith only [h0, h1, h2, h3, h4b, hle_b, Nat.two_pow_pos (2 * b)]
          have h16n : 16 * rlen0 = 2 ^ dOut * 2 ^ 1 := by rw [← hdOut_eq, pow_one, ← hrlen_mul1]; ring
          rw [hcat_sl, extract_pack4_pair hb_pos hp02 hfs_bd, h16n,
              foldInPlace_word 1 (4 * b) (2 ^ dOut) _ (by omega) (fun j hj => hpair_lt j (by rw [h16n]; exact hj))]
          have hS8 : 4 * b * 2 ^ 1 = S := by dsimp [S]; ring
          rw [hS8]
          let Hfn := fun s => if s < sl.length * rlen then
            G0 (off * rlen + s) + 2 ^ (2 * b) * G1 (off * rlen + s) else 0
          have hsum_eq_H : word (2 ^ S) (2 ^ dOut) (fun s => ∑ u ∈ range (2 ^ 1),
              ((if p0 = 0 then fs 0 (s * 2 ^ 1 + u) else fs 1 (s * 2 ^ 1 + u)) +
               2 ^ (2 * b) * (if p0 = 0 then fs 2 (s * 2 ^ 1 + u) else fs 3 (s * 2 ^ 1 + u)))) =
              word (2 ^ S) (2 ^ dOut) Hfn := by
            refine word_congr fun s _ => ?_
            rw [show range (2 ^ 1) = range 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
            dsimp only [Hfn, fs, G0, G1]
            have hlt_iff : 2 * s < sl.length * rlen0 ↔ s < sl.length * rlen := by
              rw [← hrlen_mul1, show sl.length * (2 * rlen) = 2 * (sl.length * rlen) by ring]; omega
            have hlt_iff1 : 2 * s + 1 < sl.length * rlen0 ↔ s < sl.length * rlen := by
              rw [← hrlen_mul1, show sl.length * (2 * rlen) = 2 * (sl.length * rlen) by ring]; omega
            have h0e : s * 2 ^ 1 + 0 = 2 * s := by ring
            have h1e : s * 2 ^ 1 + 1 = 2 * s + 1 := by ring
            have ha0 : off * rlen0 + 2 * s = 2 * (off * rlen + s) := by rw [← hrlen_mul1]; ring
            have ha1 : off * rlen0 + (2 * s + 1) = 2 * (off * rlen + s) + 1 := by rw [← hrlen_mul1]; ring
            rw [h0e, h1e]; by_cases hs : s < sl.length * rlen
            · simp only [hs, hlt_iff.mpr hs, hlt_iff1.mpr hs, ↓reduceIte, ha0, ha1]; split_ifs <;> ring
            · simp only [hs, show ¬(2 * s < sl.length * rlen0) by omega,
                show ¬(2 * s + 1 < sl.length * rlen0) by omega, ↓reduceIte]; split_ifs <;> simp
          have hH_lt4 : ∀ s < 2 ^ dOut, Hfn s < 2 ^ (4 * b) := fun s _ => by
            dsimp only [Hfn]; split_ifs with hs
            · have hq : s / rlen < sl.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have h_lt := (hslab_get idx hidx' (s / rlen) hq).1
              have htot : off * rlen + s < cnt * rlen := by
                have h1 : (off + s / rlen + 1) * rlen ≤ cnt * rlen := Nat.mul_le_mul_right _ (by omega)
                have h2 : s / rlen * rlen + s % rlen = s := by rw [mul_comm]; exact Nat.div_add_mod s rlen
                have h3 : s % rlen < rlen := Nat.mod_lt s hrp'
                rw [show (off + s / rlen + 1) * rlen = off * rlen + s / rlen * rlen + rlen by ring] at h1; omega
              obtain ⟨ha, hb_⟩ := hG01_bd _ htot
              have h4b : 2 ^ (4 * b) = 2 ^ (2 * b) * 2 ^ (2 * b) := by rw [show 4 * b = 2 * b + 2 * b by omega, pow_add]
              nlinarith only [ha, hb_, h4b, Nat.two_pow_pos (2 * b)]
            · exact Nat.two_pow_pos _
          rw [hsum_eq_H, resizeLanes_word (by dsimp [S]; omega) (by omega) (by dsimp [dOut, d0, dsh]; omega) Hfn
              (fun s hs => (hH_lt4 s hs).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega)))
              (fun s hs => (hH_lt4 s hs).trans_le (Nat.pow_le_pow_right (by decide) h4bw)),
              word_pad_zeros_fu (2 ^ w) (sl.length * rlen) (2 ^ dOut) (by rw [← hdOut_eq]; exact Nat.mul_le_mul_right _ hsl_le)])
        change ((catVar (w * rlen) ps).2 >>> (2 * b * hi)) &&& repW w (cnt * rlen) (2 ^ (2 * b) - 1) = _
        rw [hcv.2, hps_eq, hfold_map, hcf.1, hsubl, extract_pair_slot_w hb_pos hhi2 h4bw hG01_bd]
        refine word_congr fun s hs => ?_
        have hq : s / rlen < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hsdm : s / rlen * rlen + s % rlen = s := by rw [mul_comm]; exact Nat.div_add_mod s rlen
        have hct : 4 * g + t = c := by dsimp [g, t]; omega
        have hslot : 4 * g + (2 * hi + p0) = c := by dsimp [g, t, p0, hi]; omega
        have hdiv0 : (2 * s) / rlen0 = s / rlen ∧ (2 * s) % rlen0 = 2 * (s % rlen) := by
          have hr_lt : 2 * (s % rlen) < rlen0 := by rw [← hrlen_mul1]; have := Nat.mod_lt s hrp'; omega
          have he : 2 * s = rlen0 * (s / rlen) + 2 * (s % rlen) := by
            rw [← hrlen_mul1]
            conv_lhs => rw [← hsdm]
            ring
          exact ⟨by rw [he, Nat.mul_add_div hrp, Nat.div_eq_of_lt hr_lt, add_zero],
                 by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]⟩
        have hdiv1 : (2 * s + 1) / rlen0 = s / rlen ∧ (2 * s + 1) % rlen0 = 2 * (s % rlen) + 1 := by
          have hr_lt : 2 * (s % rlen) + 1 < rlen0 := by rw [← hrlen_mul1]; have := Nat.mod_lt s hrp'; omega
          have he : 2 * s + 1 = rlen0 * (s / rlen) + (2 * (s % rlen) + 1) := by
            rw [← hrlen_mul1]
            conv_lhs => rw [← hsdm]
            ring
          exact ⟨by rw [he, Nat.mul_add_div hrp, Nat.div_eq_of_lt hr_lt, add_zero],
                 by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]⟩
        have hsel_eq : (if hi = 0 then G0 s else G1 s) =
            ∑ u ∈ range (2 ^ 1), ∑ v ∈ range (2 ^ sp.shMin),
              cntW9 sp.q (MicroGrid.left0 (baseOrigin + (r0 + s / rlen) * NROW + (((s % rlen) * 2 ^ 1 + u) * 2 ^ sp.shMin + v)))
                (MicroGrid.endpoint0 (baseOrigin + (r0 + s / rlen) * NROW + (((s % rlen) * 2 ^ 1 + u) * 2 ^ sp.shMin + v)))
                (elemIdx sp c) := by
          rw [show range (2 ^ 1) = range 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
          dsimp only [G0, G1, Gslot, getA]
          have he0 : (s % rlen) * 2 ^ 1 + 0 = 2 * (s % rlen) := by ring
          have he1 : (s % rlen) * 2 ^ 1 + 1 = 2 * (s % rlen) + 1 := by ring
          rw [he0, he1, hdiv0.1, hdiv0.2, hdiv1.1, hdiv1.2]
          interval_cases hi <;> interval_cases p0 <;>
            simp only [↓reduceIte, OfNat.one_ne_ofNat, hq, show 4 * g + 0 = 4 * g by ring] <;>
            (have : 4 * g + (2 * 0 + 0) = c ∨ 4 * g + (2 * 0 + 1) = c ∨ 4 * g + (2 * 1 + 0) = c ∨ 4 * g + (2 * 1 + 1) = c := by omega;
             simp only [show 4 * g = c ∨ 4 * g + 1 = c ∨ 4 * g + 2 = c ∨ 4 * g + 3 = c by omega] at *;
             first | (rw [show 4 * g = c by omega]; simp [hc])
                   | (rw [show 4 * g + 1 = c by omega]; simp [hc])
                   | (rw [show 4 * g + 2 = c by omega]; simp [hc])
                   | (rw [show 4 * g + 3 = c by omega]; simp [hc]))
        rw [hsel_eq, nest_sum_pow sp.shMin 1 (fun x => cntW9 sp.q
          (MicroGrid.left0 (baseOrigin + (r0 + s / rlen) * NROW + x))
          (MicroGrid.endpoint0 (baseOrigin + (r0 + s / rlen) * NROW + x)) (elemIdx sp c)) (s % rlen),
          show sp.shMin + 1 = sh by dsimp [dsh] at hd1; omega]
        have hs_tot : r0 * rlen + s < totalLenQ sh := by
          unfold totalLenQ; rw [← hrlen_row]
          have h1 : (r0 + cnt) * rlen ≤ 234 * rlen := Nat.mul_le_mul_right _ hr0c
          rw [add_mul] at h1; omega
        rw [← sum_cntW9_eq_countQ1 hmono (hphi_lt c hc) (by omega) _ hs_tot]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hidx : baseOrigin + (r0 + s / rlen) * NROW + (s % rlen * 2 ^ sh + v) =
            baseOrigin + ((r0 * rlen + s) * 2 ^ sh + v) := by
          rw [← hrow_mul]
          conv_rhs => rw [← hsdm]
          ring
        rw [hidx]
      rw [ite_eq_left hd1, List.getD_eq_getElem _ _ (by simp [hc])]
      simp only [List.getElem_map, List.getElem_range]
      have hgp_lt : 2 * (c / 4) + c % 4 % 2 < 2 * ((sp.phi + 3) / 4) := by omega
      have hget1q : ∀ (b : ℕ) (sub : List (List ℕ)) (pm : ℕ) (em : List ℕ) (cm : List (ℕ × ℕ)),
          ((List.range ((sp.phi + 3) / 4)).map fun g =>
            (catVarTree (w * rlen) 8 ((((List.range ((sp.phi + 3) / 4)).map (catGroupSlabs 4 b rlen0 sub)).getD g []).map fun p =>
              (p.1, resizeLanes (8 * b) w dOut em cm
                (foldInPlace (4 * b) (16 * rlen0) 1 (p.2 &&& pm) +
                  (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> b) &&& pm) <<< (4 * b)))))).2).getD
            (c / 4) 0 =
          (catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub (c / 4)).map fun p =>
            (p.1, resizeLanes (8 * b) w dOut em cm
              (foldInPlace (4 * b) (16 * rlen0) 1 (p.2 &&& pm) +
                (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> b) &&& pm) <<< (4 * b)))))).2 := by
        intro b sub pm em cm
        rw [List.getD_eq_getElem _ _ (by simp [hg_lt]), List.getElem_map, List.getElem_range, catVarTree_eq,
            List.getD_eq_getElem _ _ (by simp [hg_lt]), List.getElem_map, List.getElem_range]
      have hget1 : ∀ (b : ℕ) (sub : List (List ℕ)) (pm : ℕ) (em : List ℕ) (cm : List (ℕ × ℕ)),
          ((List.range (2 * ((sp.phi + 3) / 4))).map fun gp =>
            (catVarTree (w * rlen) 8 ((((List.range ((sp.phi + 3) / 4)).map (catGroupSlabs 4 b rlen0 sub)).getD (gp / 2) []).map fun p =>
              (p.1, resizeLanes (8 * b) w dOut em cm (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> (b * (gp % 2))) &&& pm))))).2).getD
            (2 * (c / 4) + c % 4 % 2) 0 =
          (catVar (w * rlen) ((catGroupSlabs 4 b rlen0 sub (c / 4)).map fun p =>
            (p.1, resizeLanes (8 * b) w dOut em cm (foldInPlace (4 * b) (16 * rlen0) 1 ((p.2 >>> (c % 4 % 2 * b)) &&& pm))))).2 := by
        intro b sub pm em cm
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, catVarTree_eq]
        have hd_ : (2 * (c / 4) + c % 4 % 2) / 2 = c / 4 := by omega
        have hm_ : (2 * (c / 4) + c % 4 % 2) % 2 = c % 4 % 2 := by omega
        rw [hd_, hm_, List.getD_eq_getElem _ _ (by simp [hg_lt]), List.getElem_map, List.getElem_range,
            show b * (c % 4 % 2) = c % 4 % 2 * b by ring]
      have he1 := buildAllH1Fast_dsh1_quad hsv hmono hrows hsh1 hsh2 hd1 hw hc (r0 := 0) (cnt := 196) (b := 1) (sub := rows.take 196)
        (by decide) (by simp [hlen]) (Or.inl rfl)
        (fun i hi => ⟨by simp only [List.getElem_take, zero_add]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits, hi]⟩)
      have he2 := buildAllH1Fast_dsh1_quad hsv hmono hrows hsh1 hsh2 hd1 hw hc (r0 := 196) (cnt := 23) (b := 2) (sub := (rows.drop 196).take 23)
        (by decide) (by simp [hlen]) (Or.inr rfl)
        (fun i hi => ⟨by simp only [List.getElem_take, List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
      have he3 := hF1 219 15 4 (rows.drop 219) (by decide) (by simp [hlen]) (Or.inr (Or.inr rfl))
        (fun i hi => ⟨by simp only [List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
      simp only [zero_mul, zero_add, mul_one, show 8 * 1 = 8 from rfl, show 4 * 1 = 4 from rfl,
        show 2 * 1 = 2 from rfl, show 2 ^ 1 - 1 = 1 from rfl, show 2 ^ 2 - 1 = 3 from rfl] at he1
      simp only [show 8 * 2 = 16 from rfl, show 4 * 2 = 8 from rfl, show 2 * 2 = 4 from rfl,
        show 2 ^ 2 - 1 = 3 from rfl, show 2 ^ 4 - 1 = 15 from rfl] at he2
      simp only [show 8 * 4 = 32 from rfl, show 4 * 4 = 16 from rfl, show 2 * 4 = 8 from rfl,
        show 2 ^ 4 - 1 = 15 from rfl, show 2 ^ 8 - 1 = 255 from rfl] at he3
      have h1_ := hget1q 1 (rows.take 196) (repW 2 (2 * (16 * rlen0)) 1)
        (if 8 < w then mkExpandMasks w 8 dOut 1 else []) (if w < 8 then mkCompactMasks 8 w (1 <<< dOut) 0 dOut else [])
      have h2_ := hget1q 2 ((rows.drop 196).take 23) (repW 4 (2 * (16 * rlen0)) 3)
        (if 16 < w then mkExpandMasks w 16 dOut 1 else []) (if w < 16 then mkCompactMasks 16 w (1 <<< dOut) 0 dOut else [])
      have h3_ := hget1 4 (rows.drop 219) (repW 8 (2 * (16 * rlen0)) 15)
        (if 32 < w then mkExpandMasks w 32 dOut 1 else []) (if w < 32 then mkCompactMasks 32 w (1 <<< dOut) 0 dOut else [])
      simp only [one_mul, mul_one, show 8 * 1 = 8 from rfl, show 4 * 1 = 4 from rfl] at h1_
      simp only [show 8 * 2 = 16 from rfl, show 4 * 2 = 8 from rfl] at h2_
      simp only [show 8 * 4 = 32 from rfl, show 4 * 4 = 16 from rfl] at h3_
      simp only [show (1 : ℕ) <<< 4 = 16 from rfl]
      rw [h1_, h2_, h3_, he1, he2, he3,
          show w * 196 * rlen = w * (196 * rlen) by ring,
          show w * 219 * rlen = w * (196 * rlen + 23 * rlen) by ring,
          ← h196_23, ← h219_15]
      exact word_cat3 w (196 * rlen) (23 * rlen) (15 * rlen) _
    · rw [ite_eq_right hd1, List.getD_eq_getElem _ _ (by simp [hc])]
      simp only [List.getElem_map, List.getElem_range, catVarTree_eq]
      have hgetG : ∀ (b : ℕ) (sub : List (List ℕ)),
          ((List.range ((sp.phi + 3) / 4)).map (catGroupSlabs 4 b rlen0 sub)).getD (c / 4) [] =
            catGroupSlabs 4 b rlen0 sub (c / 4) := fun b sub => by
        rw [List.getD_eq_getElem _ _ (by simp [hg_lt]), List.getElem_map, List.getElem_range]
      rw [hgetG 1, hgetG 2, hgetG 4]
      have he1 := h1 c hc
      have he2 := h2 c hc
      have he3 := h3 c hc
      simp only [zero_mul, zero_add, mul_one, show 4 * 1 = 4 from rfl, show (1 : ℕ) <<< 1 - 1 = 1 from rfl] at he1
      simp only [show c % 4 * 2 = 2 * (c % 4) by ring, show c % 4 * 4 = 4 * (c % 4) by ring, show 4 * 2 = 8 from rfl, show 4 * 4 = 16 from rfl, show (1 : ℕ) <<< 2 - 1 = 3 from rfl, show (1 : ℕ) <<< 4 - 1 = 15 from rfl] at he2 he3
      simp only [show (1 : ℕ) <<< 4 = 16 from rfl]
      rw [he1, he2, he3]
      rw [show w * 196 * rlen = w * (196 * rlen) by ring,
          show w * 219 * rlen = w * (196 * rlen + 23 * rlen) by ring,
          ← h196_23, ← h219_15]
      exact word_cat3 w (196 * rlen) (23 * rlen) (15 * rlen) _


end
end FastUnpack
end EvenEightA524

namespace EvenEightA524
namespace FastUnpack
open Finset PackedWord HistSieve RowSieve UBound
noncomputable section
theorem sum_spec9_cntW9 (l e : ℕ) :
    (∑ c ∈ range 6, cntW9 9 l e (elemIdx spec9 c)) = cntW9 1 l e 0 := by
  have hdisj : Set.PairwiseDisjoint (↑(range 6) : Set ℕ)
      (fun c => (Ioc l e).filter (fun m => m.Coprime W9 ∧ m % 9 = elemIdx spec9 c)) := by
    intro i hi j hj hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro m hmi hmj
    simp only [mem_filter] at hmi hmj
    have hi' : i < 6 := mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < 6 := mem_range.mp (Finset.mem_coe.mp hj)
    have : elemIdx spec9 i ≠ elemIdx spec9 j := by
      interval_cases i <;> interval_cases j <;> first | contradiction | decide
    omega
  unfold cntW9
  rw [← Finset.card_biUnion hdisj]
  refine congrArg Finset.card (Finset.ext fun m => ?_)
  simp only [mem_biUnion, mem_range, mem_filter, mem_Ioc, Nat.mod_one, and_true]
  constructor
  · rintro ⟨_, _, hI, hcop, _⟩; exact ⟨hI, hcop⟩
  · rintro ⟨hI, hcop⟩
    have h3 : ¬(3 ∣ m) := fun hd => by
      have h3W : 3 ∣ W9 := by decide
      have := Nat.dvd_gcd hd h3W
      rw [hcop.gcd_eq_one] at this; omega
    have hm9 : m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8 := by omega
    have hfind : ∀ r, r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 → ∃ c < 6, r = elemIdx spec9 c := by
      intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨c, hc, hce⟩ := hfind (m % 9) hm9
    exact ⟨c, hc, hI, hcop, hce⟩

theorem sum6Tier_spec {rows9 : List (List ℕ)} (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r []))
    {r0 cnt b : ℕ} {sub : List (List ℕ)} (hr0c : r0 + cnt ≤ 234) (hsubl : sub.length = cnt)
    (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hsub_eq : ∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows9.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) :
    sum6Tier b (cnt * NROW) sub =
      word (2 ^ (4 * b)) (cnt * NROW) (fun j =>
        cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + j))
          (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + j)) 0) ∧
    ∀ j < cnt * NROW,
      cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + j))
        (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + j)) 0 < 6 * 2 ^ b := by
  have hb_pos : 0 < b := by rcases hb with rfl | rfl | rfl <;> decide
  have hrp : 0 < NROW := by decide
  let Fc := fun c j =>
    cntW9 9 (MicroGrid.left0 (baseOrigin + r0 * NROW + j))
      (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + j)) (if c < 6 then elemIdx spec9 c else 1)
  have hFc_bd : ∀ j < cnt * NROW, ∀ c < 8, Fc c j < 2 ^ b := fun j hj c hc => by
    have hq : j / NROW < cnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hdm : j / NROW * NROW + j % NROW = j := by rw [mul_comm]; exact Nat.div_add_mod j NROW
    have hrb := (hsub_eq (j / NROW) hq).2
    have hrm := (hrows (r0 + j / NROW) (by omega)).2 (c / 4) (by show c / 4 < (6 + 3) / 4; omega)
    have h4 := hrm.2 (j % NROW) (by show j % NROW < NROW; exact Nat.mod_lt j hrp)
    rw [hrb] at h4
    simp only [show spec9.q = 9 from rfl, show spec9.phi = 6 from rfl, show spec9.shMin = 0 from rfl, pow_zero, mul_one, range_one, sum_singleton, add_zero] at h4
    have hidx : baseOrigin + r0 * NROW + j = baseOrigin + (r0 + j / NROW) * NROW + j % NROW := by
      conv_lhs => rw [← hdm]
      ring
    dsimp only [Fc]; rw [hidx]
    interval_cases c
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2
  have hcat_g : ∀ g < 2,
      (catTree (4 * b * NROW) (sub.map fun rgs => rgs.getD g 0)).2 =
        word (2 ^ (4 * b)) (cnt * NROW) (pack4Fn b (Fc (4 * g)) (Fc (4 * g + 1)) (Fc (4 * g + 2)) (Fc (4 * g + 3))) := fun g hg => by
    have hc := catTree_spec (4 * b) NROW (sub.map fun rgs => rgs.getD g 0)
      (pack4Fn b (Fc (4 * g)) (Fc (4 * g + 1)) (Fc (4 * g + 2)) (Fc (4 * g + 3))) (fun i hi => by
        have hi' : i < cnt := by simpa [hsubl] using hi
        simp only [List.getElem_map]
        rw [(hsub_eq i hi').1]
        have hrm := (hrows (r0 + i) (by omega)).2 g (by show g < (6 + 3) / 4; omega)
        have hw0 := hrm.1; rw [(hsub_eq i hi').2] at hw0
        rw [hw0]; simp only [show rowLenQ spec9.shMin = NROW by decide]
        refine word_congr fun j _ => ?_
        have hidx : baseOrigin + (r0 + i) * NROW + j = baseOrigin + r0 * NROW + (i * NROW + j) := by ring
        simp only [pack4Fn, Fc, show spec9.q = 9 from rfl, show spec9.phi = 6 from rfl,
          show spec9.shMin = 0 from rfl, pow_zero, mul_one, range_one, sum_singleton, add_zero, hidx])
    rw [hc.2, List.length_map, hsubl]
  have hsum_eq : ∀ j, Fc 0 j + Fc 1 j + Fc 2 j + Fc 3 j + Fc 4 j + Fc 5 j =
      cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + j))
        (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + j)) 0 := fun j => by
    rw [← sum_spec9_cntW9]
    simp only [Fc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show 0 < 6 by decide,
      show 1 < 6 by decide, show 2 < 6 by decide, show 3 < 6 by decide, show 4 < 6 by decide,
      show 5 < 6 by decide, ↓reduceIte]
  constructor
  · unfold sum6Tier; dsimp only
    rw [hcat_g 0 (by decide), hcat_g 1 (by decide), Nat.one_shiftLeft]
    have e0 := extract_pack4_slot (b := b) (t := 0) (n := cnt * NROW) hb_pos (by decide)
      (fun j hj => ⟨hFc_bd j hj 0 (by decide), hFc_bd j hj 1 (by decide), hFc_bd j hj 2 (by decide), hFc_bd j hj 3 (by decide)⟩)
    have e1 := extract_pack4_slot (b := b) (t := 1) (n := cnt * NROW) hb_pos (by decide)
      (fun j hj => ⟨hFc_bd j hj 0 (by decide), hFc_bd j hj 1 (by decide), hFc_bd j hj 2 (by decide), hFc_bd j hj 3 (by decide)⟩)
    have e2 := extract_pack4_slot (b := b) (t := 2) (n := cnt * NROW) hb_pos (by decide)
      (fun j hj => ⟨hFc_bd j hj 0 (by decide), hFc_bd j hj 1 (by decide), hFc_bd j hj 2 (by decide), hFc_bd j hj 3 (by decide)⟩)
    have e3 := extract_pack4_slot (b := b) (t := 3) (n := cnt * NROW) hb_pos (by decide)
      (fun j hj => ⟨hFc_bd j hj 0 (by decide), hFc_bd j hj 1 (by decide), hFc_bd j hj 2 (by decide), hFc_bd j hj 3 (by decide)⟩)
    have e4 := extract_pack4_slot (b := b) (t := 0) (n := cnt * NROW) hb_pos (by decide)
      (fun j hj => ⟨hFc_bd j hj 4 (by decide), hFc_bd j hj 5 (by decide), hFc_bd j hj 6 (by decide), hFc_bd j hj 7 (by decide)⟩)
    have e5 := extract_pack4_slot (b := b) (t := 1) (n := cnt * NROW) hb_pos (by decide)
      (fun j hj => ⟨hFc_bd j hj 4 (by decide), hFc_bd j hj 5 (by decide), hFc_bd j hj 6 (by decide), hFc_bd j hj 7 (by decide)⟩)
    simp only [zero_mul, Nat.shiftRight_zero, one_mul, ↓reduceIte, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff] at e0 e1 e2 e3 e4 e5
    rw [e0, e1, e2, e3, e4, e5]; simp only [word_add]
    exact word_congr fun j _ => hsum_eq j
  · intro j hj; rw [← hsum_eq j]
    have := hFc_bd j hj 0 (by decide); have := hFc_bd j hj 1 (by decide)
    have := hFc_bd j hj 2 (by decide); have := hFc_bd j hj 3 (by decide)
    have := hFc_bd j hj 4 (by decide); have := hFc_bd j hj 5 (by decide)
    omega

theorem sumChunksMod12_spec (b : ℕ) (hb : b = 1 ∨ b = 2 ∨ b = 4) :
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n * 4096, f j < 6 * 2 ^ b) →
      sumChunksMod12 b (word (2 ^ (4 * b)) (n * 4096) f) n =
        word (2 ^ 184) n (fun s => ∑ t ∈ range 4096, f (s * 4096 + t)) := by
  have hb_pos : 0 < b := by rcases hb with rfl | rfl | rfl <;> decide
  have h6_lt : 6 * 2 ^ b ≤ 2 ^ (4 * b) := by rcases hb with rfl | rfl | rfl <;> decide
  have htot_lt : 4096 * (6 * 2 ^ b) < 2 ^ (32 * b) - 1 := by
    have h2b : 2 ^ b ≤ 16 := by rcases hb with rfl | rfl | rfl <;> decide
    have h32 : 2 ^ 32 ≤ 2 ^ (32 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  intro n; induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hf
    unfold sumChunksMod12; dsimp only
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have hsp : word (2 ^ (4 * b)) ((n + 1) * 4096) f =
        word (2 ^ (4 * b)) 4096 f + 2 ^ (4 * b * 4096) * word (2 ^ (4 * b)) (n * 4096) (fun j => f (4096 + j)) := by
      rw [word_split (2 ^ (4 * b)) ((n + 1) * 4096) 4096 (by omega),
          show (n + 1) * 4096 - 4096 = n * 4096 by omega, ← pow_mul]
    have hlow : word (2 ^ (4 * b)) 4096 f < 2 ^ (4 * b * 4096) := by
      rw [show 2 ^ (4 * b * 4096) = (2 ^ (4 * b)) ^ 4096 from pow_mul 2 (4 * b) 4096]
      exact word_bound (2 ^ (4 * b)) 4096 f (Nat.two_pow_pos _) (fun j hj =>
        (hf j (by omega)).trans_le h6_lt)
    rw [hsp]
    have hmod_eq : (word (2 ^ (4 * b)) 4096 f + 2 ^ (4 * b * 4096) * word (2 ^ (4 * b)) (n * 4096) (fun j => f (4096 + j))) %
        2 ^ (4 * b * 4096) = word (2 ^ (4 * b)) 4096 f := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
    have hdiv_eq : (word (2 ^ (4 * b)) 4096 f + 2 ^ (4 * b * 4096) * word (2 ^ (4 * b)) (n * 4096) (fun j => f (4096 + j))) /
        2 ^ (4 * b * 4096) = word (2 ^ (4 * b)) (n * 4096) (fun j => f (4096 + j)) := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, zero_add]
    rw [hmod_eq, hdiv_eq]
    have hf3 := foldInPlace_word 3 (4 * b) 512 f (by omega) (fun j hj => (hf j (by omega)).trans_le h6_lt)
    rw [show 512 * 2 ^ 3 = 4096 by decide, show 4 * b * 2 ^ 3 = 32 * b by ring] at hf3
    rw [hf3, word_mod _ 512 (2 ^ (32 * b)) (Nat.one_lt_two_pow (by omega : 32 * b ≠ 0))]
    have hsum_4096 : (∑ j ∈ range 512, ∑ u ∈ range 8, f (j * 8 + u)) = ∑ t ∈ range 4096, f t := by
      have := nest_sum_pow 3 9 f 0; simpa using this
    rw [show total (fun j => ∑ u ∈ range (2 ^ 3), f (j * 2 ^ 3 + u)) 512 = ∑ t ∈ range 4096, f t from hsum_4096]
    have hs_lt : ∑ t ∈ range 4096, f t < 2 ^ (32 * b) - 1 := by
      have hle : ∑ t ∈ range 4096, f t ≤ ∑ _t ∈ range 4096, (6 * 2 ^ b) :=
        Finset.sum_le_sum fun t ht => (hf t (by have := mem_range.mp ht; omega)).le
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle; omega
    rw [Nat.mod_eq_of_lt hs_lt, ih (fun j => f (4096 + j)) (fun j hj => hf _ (by omega)),
        Nat.shiftLeft_eq, mul_comm _ (2 ^ 184)]
    symm; rw [word_split (2 ^ 184) (n + 1) 1 (by omega), show n + 1 - 1 = n by omega]
    simp only [word, range_one, sum_singleton, pow_zero, mul_one, zero_mul, zero_add, pow_one]
    refine congrArg (_ + 2 ^ 184 * ·) (word_congr fun s _ =>
      Finset.sum_congr rfl fun t _ => congrArg f (by ring))

theorem buildU1_12FastAux_eq {rows9 : List (List ℕ)} (c1 c2 c3 : ℕ)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r []))
    (hc_sum : c1 + c2 + c3 = 234)
    (hb1 : ∀ i < c1, rowBits i = 1)
    (hb2 : ∀ i < c2, rowBits (c1 + i) = 2)
    (hb3 : ∀ i < c3, rowBits (c1 + c2 + i) = 4) :
    buildU1_12FastAux c1 c2 c3 rows9 = word (2 ^ 184) ((c1 + c2 + c3) * 8)
      (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s)) := by
  have h1 := sum6Tier_spec hlen hrows (r0 := 0) (cnt := c1) (b := 1) (sub := rows9.take c1)
    (by omega) (by simp [hlen]; omega) (Or.inl rfl)
    (fun i hi => ⟨by simp only [List.getElem_take, zero_add]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simpa using hb1 i hi⟩)
  have h2 := sum6Tier_spec hlen hrows (r0 := c1) (cnt := c2) (b := 2) (sub := (rows9.drop c1).take c2)
    (by omega) (by simp [hlen]; omega) (Or.inr (Or.inl rfl))
    (fun i hi => ⟨by simp only [List.getElem_take, List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, hb2 i hi⟩)
  have h3 := sum6Tier_spec hlen hrows (r0 := c1 + c2) (cnt := c3) (b := 4) (sub := rows9.drop (c1 + c2))
    (by omega) (by simp [hlen]; omega) (Or.inr (Or.inr rfl))
    (fun i hi => ⟨by simp only [List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, hb3 i hi⟩)
  have hm_of : ∀ (b : ℕ) (hb : b = 1 ∨ b = 2 ∨ b = 4) (cnt r0 : ℕ) (x : ℕ),
      r0 + cnt ≤ 234 →
      x = word (2 ^ (4 * b)) (cnt * NROW) (fun j =>
        cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + j))
          (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + j)) 0) →
      (∀ j < cnt * NROW, cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + j))
          (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + j)) 0 < 6 * 2 ^ b) →
      sumChunksMod12 b x (cnt * 8) = word (2 ^ 184) (cnt * 8)
        (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + (r0 * 8 + s))) := by
    intro b hb cnt r0 x hrc hx hf
    have hmul : cnt * NROW = cnt * 8 * 4096 := by unfold NROW; ring
    rw [hx, hmul, sumChunksMod12_spec b hb (cnt * 8) _ (fun j hj => hf j (hmul.symm ▸ hj))]
    refine word_congr fun s hs => ?_
    have htot : r0 * 8 + s < totalLenQ 12 := by unfold totalLenQ rowLenQ NROW; omega
    rw [← sum_cntW9_eq_countQ1 hmono (by decide : 0 < 1) (by decide : 12 ≤ 12) _ htot]
    exact Finset.sum_congr rfl fun t _ => by
      have : baseOrigin + r0 * NROW + (s * 4096 + t) = baseOrigin + ((r0 * 8 + s) * 2 ^ 12 + t) := by unfold NROW; ring
      rw [this]
  unfold buildU1_12FastAux; dsimp only
  rw [hm_of 1 (Or.inl rfl) c1 0 _ (by omega) h1.1 h1.2,
      hm_of 2 (Or.inr (Or.inl rfl)) c2 c1 _ (by omega) h2.1 h2.2,
      hm_of 4 (Or.inr (Or.inr rfl)) c3 (c1 + c2) _ (by omega) h3.1 h3.2]
  simp only [zero_mul, zero_add]
  rw [show 184 * c1 * 8 = 184 * (c1 * 8) by ring,
      show 184 * (c1 + c2) * 8 = 184 * (c1 * 8 + c2 * 8) by ring,
      show (c1 + c2) * 8 = c1 * 8 + c2 * 8 by ring,
      show (c1 + c2 + c3) * 8 = c1 * 8 + c2 * 8 + c3 * 8 by ring]
  exact word_cat3 184 (c1 * 8) (c2 * 8) (c3 * 8) (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s))

theorem buildU1_12Fast_eq {rows9 : List (List ℕ)}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r [])) :
    buildU1_12Fast rows9 = word (2 ^ 184) (lenK 12 1)
      (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s)) := by
  have h := buildU1_12FastAux_eq (rows9 := rows9) 196 23 15 hmono hlen hrows (by decide)
    (fun i hi => by simp [rowBits, hi])
    (fun i hi => by simp [rowBits]; omega)
    (fun i hi => by simp [rowBits]; omega)
  rwa [show ((196 + 23 + 15) * 8 : ℕ) = lenK 12 1 by decide] at h

theorem buildU1ShFast_eq {rows9 : List (List ℕ)}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r []))
    {sh w : ℕ} (hsh : sh ≤ 3) (hw : 16 ≤ w) :
    buildU1ShFast rows9 sh w = buildU1 rows9 sh w := by
  have htier : ∀ (r0 cnt b d : ℕ) (sub : List (List ℕ)),
      r0 + cnt ≤ 234 → ∀ (hsubl : sub.length = cnt), (b = 1 ∨ b = 2 ∨ b = 4) →
      cnt * (NROW >>> sh) ≤ 2 ^ d → 0 < d →
      (∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows9.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) →
      let S := (4 * b) <<< sh
      resizeLanes S w d
        (if S < w then mkExpandMasks w S d 1 else [])
        (if w < S then mkCompactMasks S w (1 <<< d) 0 d else [])
        (foldInPlace (4 * b) (cnt * NROW) sh (sum6Tier b (cnt * NROW) sub)) =
      word (2 ^ w) (cnt * (NROW >>> sh)) (fun s =>
        countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (origQ sh + (r0 * (NROW >>> sh) + s))) := by
    intro r0 cnt b d sub hr0c hsubl hb hcnt_le hd hsub_eq S
    have hb_pos : 0 < b := by rcases hb with rfl | rfl | rfl <;> decide
    have h6_lt : 6 * 2 ^ b ≤ 2 ^ (4 * b) := by rcases hb with rfl | rfl | rfl <;> decide
    have hS_eq : S = 4 * b * 2 ^ sh := Nat.shiftLeft_eq _ _
    have hrmul : (NROW >>> sh) * 2 ^ sh = NROW := by unfold NROW; interval_cases sh <;> decide
    have hst := sum6Tier_spec hlen hrows hr0c hsubl hb hsub_eq
    rw [hst.1]
    have hnm : cnt * NROW = (cnt * (NROW >>> sh)) * 2 ^ sh := by rw [mul_assoc, hrmul]
    rw [hnm, foldInPlace_word sh (4 * b) (cnt * (NROW >>> sh)) _ (by omega)
        (fun j hj => (hst.2 j (hnm ▸ hj)).trans_le h6_lt), ← hS_eq]
    rw [word_pad_zeros_fu (2 ^ S) (cnt * (NROW >>> sh)) (2 ^ d) hcnt_le]
    let Fgf := fun s => if s < cnt * (NROW >>> sh) then
        ∑ u ∈ range (2 ^ sh), cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + (s * 2 ^ sh + u)))
          (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + (s * 2 ^ sh + u))) 0
      else 0
    have hgf_lt : ∀ s < 2 ^ d, Fgf s < 2 ^ 10 := fun s _ => by
      dsimp only [Fgf]; split_ifs with hs
      · have hle : ∑ u ∈ range (2 ^ sh),
            cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + (s * 2 ^ sh + u)))
              (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + (s * 2 ^ sh + u))) 0 ≤
            ∑ _u ∈ range (2 ^ sh), (6 * 2 ^ b) :=
          Finset.sum_le_sum fun u hu => (hst.2 _ (by rw [hnm]; have hu' := mem_range.mp hu; nlinarith only [hs, hu', Nat.two_pow_pos sh])).le
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
        have h2s : 2 ^ sh ≤ 8 := (Nat.pow_le_pow_right (by decide) hsh).trans (by decide)
        have h2b : 6 * 2 ^ b ≤ 96 := by rcases hb with rfl | rfl | rfl <;> decide
        have hmul : 2 ^ sh * (6 * 2 ^ b) ≤ 8 * 96 := Nat.mul_le_mul h2s h2b
        exact lt_of_le_of_lt (hle.trans hmul) (by decide)
      · decide
    have hgf_S : ∀ s < 2 ^ d, Fgf s < 2 ^ S := fun s hs => by
      dsimp only [Fgf]; split_ifs with hsc
      · by_cases hsh0 : sh = 0
        · subst hsh0; simp only [pow_zero, mul_one, range_one, sum_singleton, add_zero]
          rw [hS_eq, pow_zero, mul_one]; exact (hst.2 s (by rw [hnm]; simpa using hsc)).trans_le h6_lt
        · by_cases hb1 : b = 1 ∧ sh = 1
          · rcases hb1 with ⟨rfl, rfl⟩
            have hle : ∑ u ∈ range 2,
                cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + (s * 2 + u)))
                  (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + (s * 2 + u))) 0 ≤ 2 * 12 := by
              calc _ ≤ ∑ _u ∈ range 2, 12 := Finset.sum_le_sum fun u hu => (hst.2 _ (by rw [hnm]; have := mem_range.mp hu; omega)).le
                _ = 2 * 12 := by simp
            rw [hS_eq]; exact lt_of_le_of_lt hle (by decide)
          · have hS12 : 10 ≤ S := by
              rw [hS_eq]; rcases hb with rfl | rfl | rfl <;> interval_cases sh <;> first | omega | decide | (exfalso; exact hb1 ⟨rfl, rfl⟩)
            have hlt10 : ∑ u ∈ range (2 ^ sh), cntW9 1 (MicroGrid.left0 (baseOrigin + r0 * NROW + (s * 2 ^ sh + u))) (MicroGrid.endpoint0 (baseOrigin + r0 * NROW + (s * 2 ^ sh + u))) 0 < 2 ^ 10 := by simpa only [Fgf, hsc, ↓reduceIte] using hgf_lt s hs
            exact hlt10.trans_le (Nat.pow_le_pow_right (by decide) hS12)
      · exact Nat.two_pow_pos S
    have hgf_W : ∀ s < 2 ^ d, Fgf s < 2 ^ w := fun s hs =>
      (hgf_lt s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [resizeLanes_word (by rw [hS_eq]; positivity) (by omega) hd Fgf hgf_S hgf_W]
    dsimp only [Fgf]
    rw [← word_pad_zeros_fu (2 ^ w) (cnt * (NROW >>> sh)) (2 ^ d) hcnt_le]
    refine word_congr fun s hs => ?_
    have htot : r0 * (NROW >>> sh) + s < totalLenQ sh := by
      unfold totalLenQ rowLenQ
      have h1 : (r0 + cnt) * (NROW >>> sh) ≤ 234 * (NROW >>> sh) := Nat.mul_le_mul_right _ hr0c
      rw [add_mul] at h1; omega
    rw [← sum_cntW9_eq_countQ1 hmono (by decide : 0 < 1) (by omega) _ htot]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : baseOrigin + r0 * NROW + (s * 2 ^ sh + u) =
        baseOrigin + ((r0 * (NROW >>> sh) + s) * 2 ^ sh + u) := by
      conv_lhs => rw [← hrmul]
      ring
    rw [this]
  have htier_slab : ∀ (r0 cnt b : ℕ) (sub : List (List ℕ)),
      r0 + cnt ≤ 234 → ∀ (hsubl : sub.length = cnt), (b = 1 ∨ b = 2 ∨ b = 4) →
      (∀ i (hi : i < cnt), sub[i]'(hsubl.symm ▸ hi) = rows9.getD (r0 + i) [] ∧ rowBits (r0 + i) = b) →
      let S := (4 * b) <<< sh
      let dSlab := 15 - sh
      let em := if S < w then mkExpandMasks w S dSlab 1 else []
      let cm := if w < S then mkCompactMasks S w (1 <<< dSlab) 0 dSlab else []
      (catVarTree (w * (NROW >>> sh)) 8 ((chunksOf 1 256 sub).map fun sl =>
        (sl.length, resizeLanes S w dSlab em cm (foldInPlace (4 * b) (sl.length * NROW) sh (sum6Tier b (sl.length * NROW) sl))))).2 =
      word (2 ^ w) (cnt * (NROW >>> sh)) (fun s =>
        countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (origQ sh + (r0 * (NROW >>> sh) + s))) := by
    intro r0 cnt b sub hr0c hsubl hb hsub_eq S dSlab em cm
    rw [catVarTree_eq]
    have hcf := chunksOf_flatten 1 (by decide) 256 sub (by omega)
    set cls := chunksOf 1 256 sub
    have hfold_map : ∀ (xs : List (List (List ℕ))) (fn : List (List ℕ) → ℕ),
        (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) 0 = xs.flatten.length := by
      intro xs fn
      have hgen : ∀ v, (xs.map fun sl => (sl.length, fn sl)).foldl (fun acc p => acc + p.1) v = v + xs.flatten.length := by
        induction xs with
        | nil => intro v; simp
        | cons a tl ih => intro v; simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]; rw [ih]; omega
      simpa using hgen 0
    have hcv := catVar_spec w (NROW >>> sh)
      (cls.map fun sl => (sl.length, resizeLanes S w dSlab em cm (foldInPlace (4 * b) (sl.length * NROW) sh (sum6Tier b (sl.length * NROW) sl))))
      (fun s => countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (origQ sh + (r0 * (NROW >>> sh) + s)))
      (fun t ht => by
        have ht' : t < cls.length := by simpa using ht
        have hsl_le : (cls[t]'ht').length ≤ 1 := hcf.2 (cls[t]'ht') (List.getElem_mem ht')
        have hspl : cls = cls.take t ++ cls[t]'ht' :: cls.drop (t + 1) := by
          have := List.take_append_drop t cls
          rw [List.drop_eq_getElem_cons ht'] at this; exact this.symm
        have hfl_eq : (cls.take t).flatten ++ cls[t]'ht' ++ (cls.drop (t + 1)).flatten = sub := by
          have h1 := congrArg List.flatten hspl
          rw [hcf.1, List.flatten_append, List.flatten_cons, ← List.append_assoc] at h1
          exact h1.symm
        set off := (cls.take t).flatten.length
        have hoff_le : off + (cls[t]'ht').length ≤ cnt := by
          have := congrArg List.length hfl_eq
          simp only [List.length_append, hsubl] at this; omega
        have htake_fold : ((cls.map fun sl => (sl.length, resizeLanes S w dSlab em cm (foldInPlace (4 * b) (sl.length * NROW) sh (sum6Tier b (sl.length * NROW) sl)))).take t).foldl (fun acc p => acc + p.1) 0 = off := by
          rw [← List.map_take, hfold_map]
        rw [htake_fold]
        simp only [List.getElem_map]
        have hcnt_le : (cls[t]'ht').length * (NROW >>> sh) ≤ 2 ^ dSlab := by
          have h1 : 1 * (NROW >>> sh) = 2 ^ dSlab := by
            dsimp [dSlab]; unfold NROW; interval_cases sh <;> decide
          exact (Nat.mul_le_mul_right _ hsl_le).trans h1.le
        have hsub_sl : ∀ i (hi : i < (cls[t]'ht').length),
            (cls[t]'ht')[i]'hi = rows9.getD ((r0 + off) + i) [] ∧ rowBits ((r0 + off) + i) = b := fun i hi => by
          have hget : (cls[t]'ht')[i]'hi = sub[off + i]'(by rw [hsubl]; omega) := by
            have h1 : (cls[t]'ht')[i]'hi = ((cls.take t).flatten ++ cls[t]'ht' ++ (cls.drop (t + 1)).flatten)[off + i]'(by rw [hfl_eq, hsubl]; omega) := by
              rw [List.getElem_append_left (by simp [off]; omega),
                  List.getElem_append_right (by simp [off])]
              simp [off]
            rw [h1]; congr 1
          rw [hget, Nat.add_assoc]
          exact hsub_eq (off + i) (by omega)
        have ht_spec := htier (r0 + off) (cls[t]'ht').length b dSlab (cls[t]'ht') (by omega) rfl hb hcnt_le (by dsimp [dSlab]; omega) hsub_sl
        dsimp only [S, dSlab, em, cm] at ht_spec ⊢
        rw [ht_spec]
        exact word_congr fun i _ => congrArg (countQ 1 BCUT (MicroGrid.binQ sh) 1 0) (by ring))
    rw [hcv.2, hfold_map, hcf.1, hsubl]
  have he1 := htier_slab 0 196 1 (rows9.take 196) (by decide) (by simp [hlen]) (Or.inl rfl)
    (fun i hi => ⟨by simp only [List.getElem_take, zero_add]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits, hi]⟩)
  have he2 := htier_slab 196 23 2 ((rows9.drop 196).take 23) (by decide) (by simp [hlen]) (Or.inr (Or.inl rfl))
    (fun i hi => ⟨by simp only [List.getElem_take, List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
  have he3 := htier_slab 219 15 4 (rows9.drop 219) (by decide) (by simp [hlen]) (Or.inr (Or.inr rfl))
    (fun i hi => ⟨by simp only [List.getElem_drop]; exact (List.getD_eq_getElem _ _ (by omega)).symm, by simp [rowBits]; omega⟩)
  have hLHS : buildU1ShFast rows9 sh w = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (origQ sh + s)) := by
    unfold buildU1ShFast; dsimp only
    dsimp only at he1 he2 he3
    simp only [show 4 * 1 = 4 from rfl, show 4 * 2 = 8 from rfl, show 4 * 4 = 16 from rfl] at he1 he2 he3
    rw [he1, he2, he3]
    simp only [zero_mul, zero_add]
    set rl := NROW >>> sh
    rw [show w * 196 * rl = w * (196 * rl) by ring,
        show w * 219 * rl = w * (196 * rl + 23 * rl) by ring,
        show 219 * rl = 196 * rl + 23 * rl by ring,
        show totalLenQ sh = 196 * rl + 23 * rl + 15 * rl by unfold totalLenQ rowLenQ; dsimp [rl]; ring]
    exact word_cat3 w (196 * rl) (23 * rl) (15 * rl) _
  have hRHS : buildU1 rows9 sh w = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ 1 BCUT (MicroGrid.binQ sh) 1 0 (origQ sh + s)) := by
    have hh := buildAllH1_sound (specValid_of_idx 10 (by decide)) hmono hlen hrows (Nat.zero_le sh : spec9.shMin ≤ sh) hsh hw
    unfold buildU1; dsimp only
    dsimp only at hh
    rw [show allSpecs11[10]'(by decide) = spec9 from rfl] at hh
    rw [(hh.2 0 (by decide)).1, (hh.2 1 (by decide)).1, (hh.2 2 (by decide)).1,
        (hh.2 3 (by decide)).1, (hh.2 4 (by decide)).1, (hh.2 5 (by decide)).1]
    simp only [word_add]
    refine word_congr fun s hs => ?_
    rw [← sum_cntW9_eq_countQ1 hmono (by decide : 0 < 1) (by omega) s hs]
    have hc_eq : ∀ c < 6, countQ 9 BCUT (MicroGrid.binQ sh) 1 (elemIdx spec9 c) (origQ sh + s) =
        ∑ t ∈ range (2 ^ sh), cntW9 9 (MicroGrid.left0 (baseOrigin + (s * 2 ^ sh + t)))
          (MicroGrid.endpoint0 (baseOrigin + (s * 2 ^ sh + t))) (elemIdx spec9 c) := fun c hc =>
      (sum_cntW9_eq_countQ1 hmono (by interval_cases c <;> decide) (by omega) s hs).symm
    change countQ 9 _ _ 1 (elemIdx spec9 0) _ + countQ 9 _ _ 1 (elemIdx spec9 1) _ +
      countQ 9 _ _ 1 (elemIdx spec9 2) _ + countQ 9 _ _ 1 (elemIdx spec9 3) _ +
      countQ 9 _ _ 1 (elemIdx spec9 4) _ + countQ 9 _ _ 1 (elemIdx spec9 5) _ = _
    rw [hc_eq 0 (by decide), hc_eq 1 (by decide), hc_eq 2 (by decide),
        hc_eq 3 (by decide), hc_eq 4 (by decide), hc_eq 5 (by decide)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sum_spec9_cntW9]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact hLHS.trans hRHS.symm

theorem checkU5_sound {rows9 : List (List ℕ)}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hlen : rows9.length = 234)
    (hrows : ∀ r < 234, RowModValid spec9 r (rowBits r) (rows9.getD r []))
    (h12 : checkU12F rows9 = true)
    (h3 : checkUShF rows9 3 35 7 = true)
    (h2 : checkUShF rows9 2 23 7 = true)
    (h1 : checkUShF rows9 1 22 7 = true)
    (h0 : checkUShF rows9 0 21 4 = true) :
    ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k := by
  have hsh_eq : ∀ sh w kMax, sh ≤ 3 → 16 ≤ w → checkUShF rows9 sh w kMax = checkShiftU rows9 sh w kMax :=
    fun sh w kMax hs hw => by unfold checkUShF checkShiftU; rw [buildU1ShFast_eq hmono hlen hrows hs hw]
  -- Prove checkCoarse12 rows9 = true directly from checkU12F rows9 = true using buildU1Coarse12_eq!
  have hc12 : checkCoarse12 rows9 = true := by
    have hfast := buildU1_12Fast_eq hmono hlen hrows
    have hslow : buildU1Coarse12 rows9 = word (2 ^ 184) (lenK 12 1)
        (fun s => countQ 1 BCUT (MicroGrid.binQ 12) 1 0 (origQ 12 + s)) :=
      buildU1Coarse12_eq hmono hlen hrows
    unfold checkCoarse12; unfold checkU12F at h12; rwa [hfast, ← hslow] at h12
  apply checkAllU_sound hmono hlen hrows
  unfold checkAllU
  rw [hc12, ← hsh_eq 3 35 7 (by decide) (by decide), h3,
      ← hsh_eq 2 23 7 (by decide) (by decide), h2,
      ← hsh_eq 1 22 7 (by decide) (by decide), h1,
      ← hsh_eq 0 21 4 (by decide) (by decide), h0]
  rfl

end
end FastUnpack
end EvenEightA524

namespace EvenEightA524
namespace PowerEngine
open Finset PackedWord HistSieve RowSieve ZModEngine UBound FastUnpack
noncomputable section
noncomputable def cast2 {N' N : ℕ} (h : N' ≤ N) : ZMod (2 ^ N) →+* ZMod (2 ^ N') :=
  ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ N'))

theorem maskNat_lt {N' x : ℕ} : maskNat (2 ^ N' - 1) x < 2 ^ N' := by
  unfold maskNat; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos N')

theorem maskNat_cast {N' N : ℕ} (h : N' ≤ N) (x : ℕ) :
    ((maskNat (2 ^ N' - 1) x : ℕ) : ZMod (2 ^ N')) = cast2 h (x : ZMod (2 ^ N)) := by
  unfold maskNat cast2
  rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, map_natCast]

theorem maskList_spec {N' N : ℕ} (h : N' ≤ N) {xs : List ℕ} :
    (maskList (2 ^ N' - 1) xs).length = xs.length ∧
    ∀ j < xs.length,
      (maskList (2 ^ N' - 1) xs).getD j 0 < 2 ^ N' ∧
      ((maskList (2 ^ N' - 1) xs).getD j 0 : ZMod (2 ^ N')) = cast2 h (xs.getD j 0 : ZMod (2 ^ N)) := by
  refine ⟨by simp [maskList], fun j hj => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [maskList]; exact hj),
      List.getD_eq_getElem _ _ hj]
  simp only [maskList, List.getElem_map]
  exact ⟨maskNat_lt, maskNat_cast h _⟩

structure GRFamSpec {α ι : Type} (dom : ι → Prop)
    (M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)))
    (fam : GRFam α ι) where
  spec : ∀ N, GRSpec N dom (M N) (fam.mkG N)
  hs2  : ∀ N, (fam.mkG N).scale2 = fam.s2
  hsO  : ∀ N, (fam.mkG N).scaleO = fam.sO
  mask_ok : ∀ {N' N : ℕ} (h : N' ≤ N) {x : α} {F : ι → ZMod (2 ^ N)},
    (spec N).valid x → (spec N).rep x F →
    (spec N').valid (fam.maskFn (2 ^ N' - 1) x) ∧
    (spec N').rep (fam.maskFn (2 ^ N' - 1) x) (fun i => cast2 h (F i))

noncomputable def reindexGRSpec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    {G1 G2 : GroupRing α ι} (h : G1 = G2) (s : GRSpec N dom M G1) : GRSpec N dom M G2 where
  valid := s.valid
  rep := s.rep
  rep_congr := s.rep_congr
  okAdd := by cases h; exact s.okAdd
  okSub := by cases h; exact s.okSub
  okMul := by cases h; exact s.okMul
  okSq := by cases h; exact s.okSq
  scaleO_pos := by cases h; exact s.scaleO_pos
  scaleO_odd := by cases h; exact s.scaleO_odd
  fwd_ok := by cases h; exact s.fwd_ok
  inv_ok := by cases h; exact s.inv_ok

noncomputable def famUnitSpec : GRFamSpec (fun _ : Unit => True) (fun _ => mulUnit) famUnit where
  spec N := reindexGRSpec (by dsimp only [famUnit]; rw [Nat.one_shiftLeft]) (grUnitSpec N)
  hs2 _ := rfl
  hsO _ := rfl
  mask_ok := by intro N' N h x F _ hrx; exact ⟨maskNat_lt, by dsimp [reindexGRSpec, grUnitSpec, famUnit] at hrx ⊢; rw [maskNat_cast h, hrx]⟩

noncomputable def famPrimeCycSpec {p : ℕ} (hp3 : 3 ≤ p) (hp9 : p ≤ 9) (hodd : p.Coprime 2) :
    GRFamSpec (fun i => i < p) (fun _ => cyc1 p) (famPrimeCyc p) where
  spec N := reindexGRSpec (by dsimp only [famPrimeCyc]; rw [Nat.one_shiftLeft]) (grPrimeCycSpec hp3 hp9 hodd N)
  hs2 _ := rfl
  hsO _ := rfl
  mask_ok := by
    intro N' N h x F hx hrx
    dsimp only [reindexGRSpec, famPrimeCyc, maskPair] at hx hrx ⊢
    obtain ⟨hl, hg⟩ := maskList_spec h (xs := x.2)
    refine ⟨⟨maskNat_lt, hl.trans hx.2.1, fun i hi => (hg i (hx.2.1.symm ▸ hi)).1⟩,
      by rw [maskNat_cast h, hrx.1, map_sum],
      fun i hi => by rw [(hg i (hx.2.1.symm ▸ hi)).2, hrx.2 i hi, map_sub]⟩

noncomputable def famC9Spec : GRFamSpec (fun i => i < 9) (fun _ => cyc1 9) famC9 where
  spec N := reindexGRSpec (by dsimp only [famC9]; rw [Nat.one_shiftLeft]) (grC9Spec N)
  hs2 _ := rfl
  hsO _ := rfl
  mask_ok := by
    intro N' N h x F hx hrx
    dsimp only [reindexGRSpec] at hx hrx ⊢
    obtain ⟨hl1, hg1⟩ := maskList_spec h (xs := x.2.1)
    obtain ⟨hl2, hg2⟩ := maskList_spec h (xs := x.2.2)
    refine ⟨⟨maskNat_lt, maskNat_lt, maskNat_lt, hl1.trans hx.2.2.2.1, hl2.trans hx.2.2.2.2.1,
      fun j hj => ⟨(hg1 j (hx.2.2.2.1.symm ▸ hj)).1, (hg2 j (hx.2.2.2.2.1.symm ▸ hj)).1⟩⟩,
      ?_, ?_, ?_, fun j hj => ?_⟩
    · dsimp [famC9, maskPair]; rw [maskNat_cast h, hrx.1]; simp [map_add]
    · dsimp [famC9, maskPair]; rw [maskNat_cast h, hrx.2.1]; simp [map_add, map_sub]
    · dsimp [famC9, maskPair]; rw [maskNat_cast h, hrx.2.2.1]; simp [map_add, map_sub]
    · dsimp [famC9, maskPair]
      rw [(hg1 j (hx.2.2.2.1.symm ▸ hj)).2, (hg2 j (hx.2.2.2.2.1.symm ▸ hj)).2,
          (hrx.2.2.2 j hj).1, (hrx.2.2.2 j hj).2]
      exact ⟨map_sub .., map_sub ..⟩

noncomputable def famC16Spec : GRFamSpec (fun i => i < 16) (fun _ => cyc1 16) famC16 where
  spec N := reindexGRSpec (by dsimp only [famC16]; rw [Nat.one_shiftLeft]) (grC16Spec N)
  hs2 _ := rfl
  hsO _ := rfl
  mask_ok := by
    intro N' N h x F hx hrx
    dsimp only [reindexGRSpec] at hx hrx ⊢
    obtain ⟨hl1, hg1⟩ := maskList_spec h (xs := x.2.1)
    obtain ⟨hl2, hg2⟩ := maskList_spec h (xs := x.2.2.1)
    obtain ⟨hl3, hg3⟩ := maskList_spec h (xs := x.2.2.2)
    refine ⟨⟨maskNat_lt, maskNat_lt, maskNat_lt, maskNat_lt,
      hl1.trans hx.2.2.2.2.1, hl2.trans hx.2.2.2.2.2.1, hl3.trans hx.2.2.2.2.2.2.1,
      fun j hj => ⟨(hg1 j (hx.2.2.2.2.1.symm ▸ hj)).1, (hg2 j (hx.2.2.2.2.2.1.symm ▸ hj)).1,
                   (hg3 j (hx.2.2.2.2.2.2.1.symm ▸ hj)).1⟩⟩,
      ?_, ?_, ?_, ?_, fun j hj => ?_⟩
    · dsimp [famC16, maskPair]; rw [maskNat_cast h, hrx.1, map_sum]
    · dsimp [famC16, maskPair]; rw [maskNat_cast h, hrx.2.1, map_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [map_neg]
    · dsimp [famC16, maskPair]; rw [maskNat_cast h, hrx.2.2.1]; simp [map_add, map_sub]
    · dsimp [famC16, maskPair]; rw [maskNat_cast h, hrx.2.2.2.1]; simp [map_add, map_sub]
    · dsimp [famC16, maskPair]
      rw [(hg1 j (hx.2.2.2.2.1.symm ▸ hj)).2, (hg2 j (hx.2.2.2.2.2.1.symm ▸ hj)).2,
          (hg3 j (hx.2.2.2.2.2.2.1.symm ▸ hj)).2,
          (hrx.2.2.2.2 j hj).1, (hrx.2.2.2.2 j hj).2.1, (hrx.2.2.2.2 j hj).2.2]
      exact ⟨by simp [map_add, map_sub], map_sub .., map_sub ..⟩

noncomputable def famC2Spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {f : GRFam α ι} (fs : GRFamSpec dom M f) :
    GRFamSpec (fun p : ℕ × ι => p.1 < 2 ∧ dom p.2) (fun N => prodCyc 2 (M N)) (famC2 f) where
  spec N := liftC2Spec (hB N) (fs.spec N)
  hs2 N := by dsimp [famC2, liftC2]; rw [fs.hs2 N]
  hsO N := by dsimp [famC2, liftC2]; rw [fs.hsO N]
  mask_ok := by
    intro N' N h x F hx hrx
    have h1 := fs.mask_ok h hx.1 hrx.1
    have h2 := fs.mask_ok h hx.2 hrx.2
    exact ⟨⟨h1.1, h2.1⟩,
      (fs.spec _).rep_congr (fun j => map_add ..) h1.2,
      (fs.spec _).rep_congr (fun j => map_sub ..) h2.2⟩

noncomputable def famC3Spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {f : GRFam α ι} (fs : GRFamSpec dom M f) :
    GRFamSpec (fun p : ℕ × ι => p.1 < 3 ∧ dom p.2) (fun N => prodCyc 3 (M N)) (famC3 f) where
  spec N := liftC3Spec (hB N) (fs.spec N)
  hs2 N := by dsimp [famC3, liftC3]; rw [fs.hs2 N]
  hsO N := by dsimp [famC3, liftC3]; rw [fs.hsO N, mul_comm]
  mask_ok := by
    intro N' N h x F hx hrx
    have h1 := fs.mask_ok h hx.1 hrx.1
    have h2 := fs.mask_ok h hx.2.1 hrx.2.1
    have h3 := fs.mask_ok h hx.2.2 hrx.2.2
    exact ⟨⟨h1.1, h2.1, h3.1⟩,
      (fs.spec _).rep_congr (fun j => by simp [map_add]) h1.2,
      (fs.spec _).rep_congr (fun j => map_sub ..) h2.2,
      (fs.spec _).rep_congr (fun j => map_sub ..) h3.2⟩

noncomputable def famC4Spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {f : GRFam α ι} (fs : GRFamSpec dom M f) :
    GRFamSpec (fun p : ℕ × ι => p.1 < 4 ∧ dom p.2) (fun N => prodCyc 4 (M N)) (famC4 f) where
  spec N := liftC4Spec (hB N) (fs.spec N)
  hs2 N := by dsimp [famC4, liftC4]; rw [fs.hs2 N]
  hsO N := by dsimp [famC4, liftC4]; rw [fs.hsO N]
  mask_ok := by
    intro N' N h x F hx hrx
    have h1 := fs.mask_ok h hx.1 hrx.1
    have h2 := fs.mask_ok h hx.2.1 hrx.2.1
    have h3 := fs.mask_ok h hx.2.2.1 hrx.2.2.1
    have h4 := fs.mask_ok h hx.2.2.2 hrx.2.2.2
    exact ⟨⟨h1.1, h2.1, h3.1, h4.1⟩,
      (fs.spec _).rep_congr (fun j => by simp [map_add]) h1.2,
      (fs.spec _).rep_congr (fun j => by simp [map_add, map_sub]) h2.2,
      (fs.spec _).rep_congr (fun j => map_sub ..) h3.2,
      (fs.spec _).rep_congr (fun j => map_sub ..) h4.2⟩

noncomputable def genNat (q sh w k a : ℕ) : ℕ :=
  ∑ t : Tuple BCUT k,
    if Nat.mod (tprod t) q = Nat.mod a q then (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t - k * origQ sh) else 0

noncomputable def powRep {ι : Type} (sp : ModSpec) (sh w k N : ℕ) (elemOf : ι → ℕ) (i : ι) : ZMod (2 ^ N) :=
  (genNat sp.q sh w k (elemOf i) : ZMod (2 ^ N))

theorem tindex_ge_orig {sh k : ℕ} (t : Tuple BCUT k) :
    k * origQ sh ≤ tindex (MicroGrid.binQ sh) t := by
  unfold tindex
  calc k * origQ sh = ∑ _r : Fin k, origQ sh := by simp
    _ ≤ ∑ r : Fin k, MicroGrid.binQ sh (aval (t r)) := Finset.sum_le_sum fun r _ => by
          have := MicroGrid.bin0_ge_first0 (aval_ge29 (t r)) (aval_le (t r))
          unfold origQ MicroGrid.binQ; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          exact Nat.div_le_div_right (by unfold baseOrigin MicroGrid.first0 at *; omega)

theorem genNat_one_eq {q sh w a : ℕ} (hsh : sh ≤ 3) :
    word (2 ^ w) (totalLenQ sh) (fun s => countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s)) =
      genNat q sh w 1 a := by
  unfold word countQ genNat
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hge := tindex_ge_orig (sh := sh) t
  have hlt : MicroGrid.binQ sh (aval (t 0)) < origQ sh + totalLenQ sh := by
    have hle := MicroGrid.bin0_le_last0 (aval_le (t 0))
    unfold origQ MicroGrid.binQ totalLenQ rowLenQ baseOrigin NROW MicroGrid.last0 at *
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    interval_cases sh <;> omega
  simp only [tindex, Fin.sum_univ_one, one_mul] at hge ⊢
  by_cases hm : Nat.mod (tprod t) q = Nat.mod a q
  · rw [ite_eq_left hm]
    let s0 := MicroGrid.binQ sh (aval (t 0)) - origQ sh
    rw [Finset.sum_eq_single_of_mem s0 (mem_range.mpr (by omega))]
    · rw [ite_eq_left ⟨by dsimp [s0]; omega, hm⟩]
    · intro s _ hne; rw [ite_eq_right (by rintro ⟨he, _⟩; apply hne; dsimp [s0]; omega)]
  · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun s _ => ite_eq_right (by rintro ⟨_, h⟩; exact hm h)

set_option maxHeartbeats 800000 in
theorem genNat_mul_group {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (sh w k1 k2 u v r : ℕ) (hu : u < sp.m1) (hv : v < sp.m2) (hr : r < sp.m3) :
    (∑ u1 ∈ range sp.m1, ∑ v1 ∈ range sp.m2, ∑ r1 ∈ range sp.m3,
      genNat sp.q sh w k1 (elem sp u1 v1 r1) *
      genNat sp.q sh w k2 (elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3))) =
    genNat sp.q sh w (k1 + k2) (elem sp u v r) := by
  have ⟨hq9, _, _, _, _, _, _, hm1, hm2, hm3, hphi, _, _, _, _, _, _, _, _, _, hel, hinj, hsurj, _⟩ := hsv
  have hsub_add : ∀ m a b, 0 < m → a < m → b < m → (b + (a + m - b) % m) % m = a := fun m a b hm ha hb => by
    by_cases hba : b ≤ a
    · have h1 : (a + m - b) % m = a - b := by
        rw [show a + m - b = m + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show b + (a - b) = a by omega, Nat.mod_eq_of_lt ha]
    · have h1 : (a + m - b) % m = a + m - b := Nat.mod_eq_of_lt (by omega)
      rw [h1, show b + (a + m - b) = m + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  have he_lt : ∀ a b c, elem sp a b c < sp.q := fun _ _ _ => Nat.mod_lt _ (by omega)
  have huniq : ∀ (x y : ℕ), x < sp.q → x.Coprime sp.q →
      ∃! t : Fin sp.m1 × Fin sp.m2 × Fin sp.m3, elem sp t.1.val t.2.1.val t.2.2.val = x := by
    intro x _ hx hxc
    obtain ⟨idx, hidx, hix⟩ := hsurj x hx hxc
    let u0 := idx / (sp.m2 * sp.m3)
    let v0 := (idx / sp.m3) % sp.m2
    let r0 := idx % sp.m3
    have hm2p : 0 < sp.m2 := by rcases hm2 with h | h | h <;> omega
    have hm3p : 0 < sp.m3 := by rcases hm3 with h | h | h | h | h | h <;> omega
    have hu0 : u0 < sp.m1 := by
      dsimp [u0]; apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm2p hm3p)).mpr; nlinarith
    refine ⟨(⟨u0, hu0⟩, ⟨v0, Nat.mod_lt _ hm2p⟩, ⟨r0, Nat.mod_lt _ hm3p⟩), hix, ?_⟩
    rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩, ⟨r', hr'⟩⟩ heq
    have ⟨hi', he'⟩ := elemIdx_triple hsv hu' hv' hr'
    have hidx_eq : (u' * sp.m2 + v') * sp.m3 + r' = idx := hinj _ hi' idx hidx (he'.trans (heq.trans hix.symm))
    have e1 : r' = r0 := by
      dsimp [r0]; rw [← hidx_eq, mul_comm _ sp.m3, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    have e2 : u' * sp.m2 + v' = idx / sp.m3 := by
      rw [← hidx_eq, mul_comm _ sp.m3, Nat.mul_add_div hm3p, Nat.div_eq_of_lt hr', add_zero]
    have e3 : v' = v0 := by
      dsimp [v0]; rw [← e2, mul_comm u' sp.m2, Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
    have e4 : u' = u0 := by
      dsimp [u0]; rw [← hidx_eq, show (u' * sp.m2 + v') * sp.m3 + r' = (sp.m2 * sp.m3) * u' + (v' * sp.m3 + r') by ring,
        Nat.mul_add_div (Nat.mul_pos hm2p hm3p), Nat.div_eq_of_lt (by nlinarith), add_zero]
    exact Prod.ext (Fin.ext e4) (Prod.ext (Fin.ext e3) (Fin.ext e1))
  have htprod_cop : ∀ (k : ℕ) (t : Tuple BCUT k), (tprod t).Coprime sp.q := fun k t => by
    have hW : (tprod t).Coprime W9 := by
      unfold tprod; exact Nat.Coprime.prod_left fun i _ => (t i).prop.2
    exact Nat.Coprime.coprime_dvd_right hqW9 (hW.pow_right 3)
  -- Split RHS Tuple (k1 + k2) into Tuple k1 x Tuple k2
  let splitT : Tuple BCUT (k1 + k2) → Tuple BCUT k1 × Tuple BCUT k2 := fun t =>
    (fun i => t ⟨i.val, by omega⟩, fun i => t ⟨k1 + i.val, by omega⟩)
  let joinT : Tuple BCUT k1 × Tuple BCUT k2 → Tuple BCUT (k1 + k2) := fun p i =>
    if h : i.val < k1 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k1, by omega⟩
  have hRHS : genNat sp.q sh w (k1 + k2) (elem sp u v r) =
      ∑ t1 : Tuple BCUT k1, ∑ t2 : Tuple BCUT k2,
        if (tprod t1 * tprod t2) % sp.q = elem sp u v r then
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t1 - k1 * origQ sh) *
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t2 - k2 * origQ sh)
        else 0 := by
    trans (∑ p : Tuple BCUT k1 × Tuple BCUT k2,
        if (tprod p.1 * tprod p.2) % sp.q = elem sp u v r then
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) p.1 - k1 * origQ sh) *
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) p.2 - k2 * origQ sh)
        else 0)
    swap
    · exact Fintype.sum_prod_type _
    unfold genNat
    refine Finset.sum_bij (fun t _ => splitT t) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro t1 _ t2 _ h; funext i
      by_cases hi : i.val < k1
      · exact congrFun (congrArg Prod.fst h) ⟨i.val, hi⟩
      · simpa [splitT, show k1 + (i.val - k1) = i.val by omega] using congrFun (congrArg Prod.snd h) ⟨i.val - k1, by omega⟩
    · intro p _; refine ⟨joinT p, mem_univ _, Prod.ext ?_ ?_⟩
      · funext i; dsimp only [splitT, joinT]; rw [dite_eq_left i.isLt]
      · funext i; dsimp only [splitT, joinT]; rw [dite_eq_right (by omega)]; congr 1; simp
    · intro t _
      have hp : tprod t = tprod (splitT t).1 * tprod (splitT t).2 := Fin.prod_univ_add _
      have hi : tindex (MicroGrid.binQ sh) t = tindex (MicroGrid.binQ sh) (splitT t).1 + tindex (MicroGrid.binQ sh) (splitT t).2 :=
        Fin.sum_univ_add _
      have h1 := tindex_ge_orig (sh := sh) (splitT t).1
      have h2 := tindex_ge_orig (sh := sh) (splitT t).2
      change (if tprod t % sp.q = elem sp u v r % sp.q then _ else 0) = _
      rw [hp, Nat.mod_eq_of_lt (he_lt u v r), hi, ← pow_add,
          show tindex (MicroGrid.binQ sh) (splitT t).1 + tindex (MicroGrid.binQ sh) (splitT t).2 - (k1 + k2) * origQ sh =
            (tindex (MicroGrid.binQ sh) (splitT t).1 - k1 * origQ sh) +
            (tindex (MicroGrid.binQ sh) (splitT t).2 - k2 * origQ sh) by rw [add_mul]; omega]
  rw [hRHS]
  -- Swap LHS triple sum with Tuple k1 x Tuple k2 sums
  have hLHS : ∀ u1 v1 r1,
      genNat sp.q sh w k1 (elem sp u1 v1 r1) *
      genNat sp.q sh w k2 (elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3)) =
      ∑ t1 : Tuple BCUT k1, ∑ t2 : Tuple BCUT k2,
        if tprod t1 % sp.q = elem sp u1 v1 r1 ∧
           tprod t2 % sp.q = elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3) then
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t1 - k1 * origQ sh) *
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t2 - k2 * origQ sh)
        else 0 := fun u1 v1 r1 => by
    unfold genNat; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    change (if tprod t1 % sp.q = elem sp u1 v1 r1 % sp.q then _ else 0) *
           (if tprod t2 % sp.q = elem sp _ _ _ % sp.q then _ else 0) = _
    rw [Nat.mod_eq_of_lt (he_lt ..), Nat.mod_eq_of_lt (he_lt ..)]
    by_cases h1 : tprod t1 % sp.q = elem sp u1 v1 r1 <;>
    by_cases h2 : tprod t2 % sp.q = elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3) <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hLHS]
  trans (∑ t1 : Tuple BCUT k1, ∑ t2 : Tuple BCUT k2,
      ∑ u1 ∈ range sp.m1, ∑ v1 ∈ range sp.m2, ∑ r1 ∈ range sp.m3,
        if tprod t1 % sp.q = elem sp u1 v1 r1 ∧
           tprod t2 % sp.q = elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3) then
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t1 - k1 * origQ sh) *
          (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t2 - k2 * origQ sh)
        else 0)
  · have hswap3 : ∀ {A B C D : Type} (sa : Finset A) (sb : Finset B) (sc : Finset C) (sd : Finset D)
        (f : A → B → C → D → ℕ),
        (∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, f a b c d) =
        ∑ d ∈ sd, ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, f a b c d := by
      intro A B C D sa sb sc sd f
      trans (∑ a ∈ sa, ∑ b ∈ sb, ∑ d ∈ sd, ∑ c ∈ sc, f a b c d)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      trans (∑ a ∈ sa, ∑ d ∈ sd, ∑ b ∈ sb, ∑ c ∈ sc, f a b c d)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_comm
    clear hsub_add he_lt huniq hRHS hLHS hqW9 hsv hel hinj hsurj hm1 hm2 hm3 hphi hq9
    rw [hswap3]; refine Finset.sum_congr rfl fun t1 _ => hswap3 _ _ _ _ _
  · refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    have hc1 : (tprod t1 % sp.q).Coprime sp.q := by
      change Nat.gcd (tprod t1 % sp.q) sp.q = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact (htprod_cop k1 t1).gcd_eq_one
    have hc2 : (tprod t2 % sp.q).Coprime sp.q := by
      change Nat.gcd (tprod t2 % sp.q) sp.q = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact (htprod_cop k2 t2).gcd_eq_one
    obtain ⟨⟨⟨u1, hu1⟩, ⟨v1, hv1⟩, ⟨r1, hr1⟩⟩, he1, hu1_uniq⟩ := huniq (tprod t1 % sp.q) 0 (Nat.mod_lt _ (by omega)) hc1
    obtain ⟨⟨⟨u2, hu2⟩, ⟨v2, hv2⟩, ⟨r2, hr2⟩⟩, he2, hu2_uniq⟩ := huniq (tprod t2 % sp.q) 0 (Nat.mod_lt _ (by omega)) hc2
    dsimp only at he1 he2
    have hprod_eq : (tprod t1 * tprod t2) % sp.q =
        elem sp ((u1 + u2) % sp.m1) ((v1 + v2) % sp.m2) ((r1 + r2) % sp.m3) := by
      rw [Nat.mul_mod, ← he1, ← he2, elem_mul hsv]
    rw [Finset.sum_eq_single_of_mem u1 (mem_range.mpr hu1)]
    · rw [Finset.sum_eq_single_of_mem v1 (mem_range.mpr hv1)]
      · rw [Finset.sum_eq_single_of_mem r1 (mem_range.mpr hr1)]
        · have hiff : (tprod t1 % sp.q = elem sp u1 v1 r1 ∧
              tprod t2 % sp.q = elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3)) ↔
              (tprod t1 * tprod t2) % sp.q = elem sp u v r := by
            constructor
            · rintro ⟨h1, h2⟩
              rw [Nat.mul_mod, h1, h2, elem_mul hsv,
                  hsub_add sp.m1 u u1 (by omega) hu hu1,
                  hsub_add sp.m2 v v1 (by omega) hv hv1,
                  hsub_add sp.m3 r r1 (by omega) hr hr1]
            · intro hpm; refine ⟨he1.symm, ?_⟩
              rw [hprod_eq] at hpm
              have hpm' : ((⟨(u1 + u2) % sp.m1, Nat.mod_lt _ (by omega)⟩ : Fin sp.m1),
                           (⟨(v1 + v2) % sp.m2, Nat.mod_lt _ (by omega)⟩ : Fin sp.m2),
                           (⟨(r1 + r2) % sp.m3, Nat.mod_lt _ (by omega)⟩ : Fin sp.m3)) =
                          (⟨u, hu⟩, ⟨v, hv⟩, ⟨r, hr⟩) := by
                have hc := (hel _ (elemIdx_triple hsv hu hv hr).1).2.2
                rw [(elemIdx_triple hsv hu hv hr).2] at hc
                obtain ⟨_, _, hqu⟩ := huniq (elem sp u v r) 0 (he_lt u v r) hc
                exact (hqu _ hpm).trans (hqu _ rfl).symm
              have e1 : (u1 + u2) % sp.m1 = u := congrArg (fun p => p.1.val) hpm'
              have e2 : (v1 + v2) % sp.m2 = v := congrArg (fun p => p.2.1.val) hpm'
              have e3 : (r1 + r2) % sp.m3 = r := congrArg (fun p => p.2.2.val) hpm'
              have hsolve : ∀ m a b c, 0 < m → a < m → b < m → c < m → (b + c) % m = a → c = (a + m - b) % m := by
                intro m a b c hm ha hb hc hbc; subst hbc; symm
                by_cases hlt : b + c < m
                · rw [Nat.mod_eq_of_lt hlt, show b + c + m - b = m + c by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hc]
                · have hbm : (b + c) % m = b + c - m := by
                    calc (b + c) % m = (m + (b + c - m)) % m := by congr 1; omega
                      _ = (b + c - m) % m := Nat.add_mod_left ..
                      _ = b + c - m := Nat.mod_eq_of_lt (by omega)
                  rw [hbm, show b + c - m + m - b = c by omega, Nat.mod_eq_of_lt hc]
              rw [← he2]
              rw [show u2 = (u + sp.m1 - u1) % sp.m1 from hsolve sp.m1 u u1 u2 (by omega) hu hu1 hu2 e1,
                  show v2 = (v + sp.m2 - v1) % sp.m2 from hsolve sp.m2 v v1 v2 (by omega) hv hv1 hv2 e2,
                  show r2 = (r + sp.m3 - r1) % sp.m3 from hsolve sp.m3 r r1 r2 (by omega) hr hr1 hr2 e3]
          by_cases h : (tprod t1 * tprod t2) % sp.q = elem sp u v r
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hp => h (hiff.mp hp)), ite_eq_right h]
        · intro r' hr' hne; rw [ite_eq_right]; rintro ⟨he', _⟩; apply hne
          have := hu1_uniq (⟨u1, hu1⟩, ⟨v1, hv1⟩, ⟨r', mem_range.mp hr'⟩) he'.symm
          exact congrArg (fun p => p.2.2.val) this
      · intro v' hv' hne; exact Finset.sum_eq_zero fun r' hr' => ite_eq_right (by
          rintro ⟨he', _⟩; apply hne
          have := hu1_uniq (⟨u1, hu1⟩, ⟨v', mem_range.mp hv'⟩, ⟨r', mem_range.mp hr'⟩) he'.symm
          exact congrArg (fun p => p.2.1.val) this)
    · intro u' hu' hne; exact Finset.sum_eq_zero fun v' hv' => Finset.sum_eq_zero fun r' hr' => ite_eq_right (by
        rintro ⟨he', _⟩; apply hne
        have := hu1_uniq (⟨u', mem_range.mp hu'⟩, ⟨v', mem_range.mp hv'⟩, ⟨r', mem_range.mp hr'⟩) he'.symm
        exact congrArg (fun p => p.1.val) this)

theorem genNat_unscale_eq {q sh w k a L s2 sO y : ℕ}
    (hsO_pos : 0 < sO) (hsO_odd : sO.Coprime 2)
    (hcnt : ∀ s < L, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ w)
    (hyN : y < 2 ^ (w * L + s2))
    (hy : (y : ZMod (2 ^ (w * L + s2))) =
      ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ (w * L + s2))) * (genNat q sh w k a : ZMod (2 ^ (w * L + s2)))) :
    unscaleN (2 ^ (w * L + s2)) s2 sO y =
      word (2 ^ w) L (fun s => countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s)) := by
  let T := word (2 ^ w) L (fun s => countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s))
  let Q := ∑ t ∈ univ.filter (fun t : Tuple BCUT k => L ≤ tindex (MicroGrid.binQ sh) t - k * origQ sh),
    if Nat.mod (tprod t) q = Nat.mod a q then (2 ^ w) ^ (tindex (MicroGrid.binQ sh) t - k * origQ sh - L) else 0
  have hsplit : genNat q sh w k a = T + 2 ^ (w * L) * Q := by
    unfold genNat
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : Tuple BCUT k => tindex (MicroGrid.binQ sh) t - k * origQ sh < L)]
    refine congrArg₂ (· + ·) ?_ ?_
    · dsimp only [T]; unfold word countQ
      simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not univ (fun t : Tuple BCUT k => tindex (MicroGrid.binQ sh) t - k * origQ sh < L)]
      have hz : ∑ t ∈ univ.filter (fun t : Tuple BCUT k => ¬tindex (MicroGrid.binQ sh) t - k * origQ sh < L),
          ∑ s ∈ range L, (if tindex (MicroGrid.binQ sh) t = k * origQ sh + s ∧ Nat.mod (tprod t) q = Nat.mod a q then (2 ^ w) ^ s else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun s hs => ite_eq_right (by
          rintro ⟨he, _⟩; have hnt := (mem_filter.mp ht).2; have := mem_range.mp hs; omega)
      rw [hz, add_zero]; symm
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : tindex (MicroGrid.binQ sh) t - k * origQ sh < L := (mem_filter.mp ht).2
      have hge := tindex_ge_orig (sh := sh) t
      by_cases hm : Nat.mod (tprod t) q = Nat.mod a q
      · rw [ite_eq_left hm, Finset.sum_eq_single_of_mem (tindex (MicroGrid.binQ sh) t - k * origQ sh) (mem_range.mpr hlt)]
        · rw [ite_eq_left ⟨by omega, hm⟩]
        · intro s _ hne; rw [ite_eq_right (by rintro ⟨he, _⟩; apply hne; omega)]
      · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun s _ => ite_eq_right (by rintro ⟨_, h⟩; exact hm h)
    · dsimp only [Q]; rw [Finset.mul_sum, show univ.filter (fun t : Tuple BCUT k => ¬tindex (MicroGrid.binQ sh) t - k * origQ sh < L) =
        univ.filter (fun t : Tuple BCUT k => L ≤ tindex (MicroGrid.binQ sh) t - k * origQ sh) by ext; simp]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hle : L ≤ tindex (MicroGrid.binQ sh) t - k * origQ sh := (mem_filter.mp ht).2
      split_ifs
      · rw [pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
      · simp
  have hhy : (y : ZMod (2 ^ (w * L + s2))) = (((2 ^ s2 * sO) * T : ℕ) : ZMod (2 ^ (w * L + s2))) := by
    rw [hy, ← Nat.cast_mul, hsplit, mul_add]
    have hkill : ((2 ^ s2 * sO * (2 ^ (w * L) * Q) : ℕ) : ZMod (2 ^ (w * L + s2))) = 0 := by
      rw [show 2 ^ s2 * sO * (2 ^ (w * L) * Q) = 2 ^ (w * L + s2) * (sO * Q) by rw [pow_add]; ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_add, hkill, add_zero]
  have hT_lt : 2 ^ s2 * T < 2 ^ (w * L + s2) := by
    have hb : T < (2 ^ w) ^ L := word_bound (2 ^ w) L _ (Nat.two_pow_pos w) hcnt
    rw [← pow_mul] at hb
    rw [pow_add, mul_comm (2 ^ (w * L))]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos s2)
  exact unscaleN_eq hsO_pos hsO_odd hhy hyN hT_lt

theorem lenK_anti {sh k1 k2 : ℕ} (hk1 : 2 ≤ k1) (hle : k1 ≤ k2) :
    lenK sh k2 ≤ lenK sh k1 := by
  unfold lenK; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have := Nat.mul_le_mul_right (origQ sh) hle; omega

theorem elem_periodic {sp : ModSpec} (hsv : SpecValid sp) (u v r : ℕ) :
    elem sp (u % sp.m1) (v % sp.m2) (r % sp.m3) = elem sp u v r := by
  have h := elem_mul hsv u v r 0 0 0
  have h0 : elem sp 0 0 0 = 1 := by
    unfold elem; have := hsv.1; simp [Nat.mod_eq_of_lt (by omega : 1 < sp.q)]
  rw [h0, mul_one, add_zero, add_zero, add_zero] at h
  have hlt : elem sp u v r < sp.q := Nat.mod_lt _ (by have := hsv.1; omega)
  rw [Nat.mod_eq_of_lt hlt] at h; exact h.symm

theorem genNat_mul_group_all {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (sh w k1 k2 u v r : ℕ) :
    (∑ u1 ∈ range sp.m1, ∑ v1 ∈ range sp.m2, ∑ r1 ∈ range sp.m3,
      genNat sp.q sh w k1 (elem sp u1 v1 r1) *
      genNat sp.q sh w k2 (elem sp ((u + sp.m1 - u1) % sp.m1) ((v + sp.m2 - v1) % sp.m2) ((r + sp.m3 - r1) % sp.m3))) =
    genNat sp.q sh w (k1 + k2) (elem sp u v r) := by
  have ⟨_, _, _, _, _, _, _, hm1, hm2, hm3, _⟩ := hsv
  have hm1p : 0 < sp.m1 := by omega
  have hm2p : 0 < sp.m2 := by omega
  have hm3p : 0 < sp.m3 := by omega
  have hmod_sub : ∀ m a b, 0 < m → b < m → (a + m - b) % m = (a % m + m - b) % m := fun m a b hm hb => by
    have hdm := Nat.div_add_mod a m
    have he : a + m - b = m * (a / m) + (a % m + m - b) := by omega
    rw [he, Nat.mul_add_mod]
  rw [← elem_periodic hsv u v r, ← genNat_mul_group hsv hqW9 sh w k1 k2 (u % sp.m1) (v % sp.m2) (r % sp.m3)
    (Nat.mod_lt _ hm1p) (Nat.mod_lt _ hm2p) (Nat.mod_lt _ hm3p)]
  refine Finset.sum_congr rfl fun u1 hu1 => Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun r1 hr1 => ?_
  rw [hmod_sub sp.m1 u u1 hm1p (mem_range.mp hu1),
      hmod_sub sp.m2 v v1 hm2p (mem_range.mp hv1),
      hmod_sub sp.m3 r r1 hm3p (mem_range.mp hr1)]

theorem runChainFam_sound {α ι β : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w : ℕ} {toIdx : ι → ℕ} {ofIdx : ℕ → ι} {elOf : ι → ℕ}
    (hsh : sh ≤ 3)
    (hdom : ∀ c < sp.phi, dom (ofIdx c))
    (hto : ∀ i, dom i → toIdx i < sp.phi ∧ elemIdx sp (toIdx i) = elOf i)
    (hof : ∀ c < sp.phi, elOf (ofIdx c) = elemIdx sp c)
    (hconv : ∀ N k1 k2 i,
      M N (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) i =
      powRep sp sh w (k1 + k2) N elOf i)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    {ks : List ℕ}
    (hks_bd : ∀ k ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh k,
      countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ w)
    (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ p ∈ runChainFam fam toIdx ofIdx sp.phi sh w ks h1s onClass,
      p.1 ∈ ks ∧ p.2.length = sp.phi ∧ ∀ c < sp.phi,
        p.2.getD c (onClass p.1 sh w 0) =
          onClass p.1 sh w (word (2 ^ w) (lenK sh p.1)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp c) (p.1 * origQ sh + s))) := by
  let R := fun k N => powRep sp sh w k N elOf
  let nOf := fun k => w * lenK sh k + fam.s2
  let mOf := fun k => ((1 : ℕ) <<< nOf k) - 1
  have hmOf_eq : ∀ k, mOf k = 2 ^ nOf k - 1 := fun k => by dsimp [mOf]; rw [Nat.one_shiftLeft]
  have hN_le : ∀ {k1 k2}, 2 ≤ k1 → k1 ≤ k2 → nOf k2 ≤ nOf k1 := fun {k1 k2} h1 h12 => by
    dsimp [nOf]; have h := lenK_anti (sh := sh) h1 h12; nlinarith only [h]
  have hfwd : ∀ k,
      let x := (fam.mkG (nOf k)).fwd (fun i => (h1s.getD (toIdx i) 0) &&& mOf k)
      (fs.spec (nOf k)).valid x ∧ (fs.spec (nOf k)).rep x (R 1 (nOf k)) := fun k => by
    apply (fs.spec (nOf k)).fwd_ok
    intro i hi
    rw [hmOf_eq k, Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rw [ZMod.natCast_mod, hh1 (toIdx i) (hto i hi).1, genNat_one_eq hsh, (hto i hi).2]; rfl
  have hmk : ∀ {k1 k2} (h1 : 2 ≤ k1) (h12 : k1 ≤ k2) {t : ℕ} {x : α},
      (fs.spec (nOf k1)).valid x → (fs.spec (nOf k1)).rep x (R t (nOf k1)) →
      (fs.spec (nOf k2)).valid (fam.maskFn (mOf k2) x) ∧
      (fs.spec (nOf k2)).rep (fam.maskFn (mOf k2) x) (R t (nOf k2)) := fun {k1 k2} h1 h12 {t x} hv hr => by
    rw [hmOf_eq]
    have h := fs.mask_ok (hN_le h1 h12) hv hr
    exact ⟨h.1, (fs.spec _).rep_congr (fun i => by dsimp [R, powRep]; exact map_natCast (cast2 _) _) h.2⟩
  have hmul : ∀ {N t1 t2 : ℕ} {x y : α},
      (fs.spec N).valid x → (fs.spec N).valid y →
      (fs.spec N).rep x (R t1 N) → (fs.spec N).rep y (R t2 N) →
      (fs.spec N).valid ((fam.mkG N).ops.mul x y) ∧
      (fs.spec N).rep ((fam.mkG N).ops.mul x y) (R (t1 + t2) N) := fun {N t1 t2 x y} hvx hvy hrx hry => by
    have h := (fs.spec N).okMul hvx hvy hrx hry
    exact ⟨h.1, (fs.spec N).rep_congr (hconv N t1 t2) h.2⟩
  have hext : ∀ {k : ℕ} (hk : k ∈ ks) {x : α},
      (fs.spec (nOf k)).valid x → (fs.spec (nOf k)).rep x (R k (nOf k)) →
      let out := extractLvl fam ofIdx sp.phi sh w k onClass x
      k ∈ ks ∧ out.length = sp.phi ∧ ∀ c < sp.phi,
        out.getD c (onClass k sh w 0) =
          onClass k sh w (word (2 ^ w) (lenK sh k)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s))) := by
    intro k hk x hv hr
    refine ⟨hk, by simp [extractLvl], fun c hc => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [extractLvl]; exact hc)]
    unfold extractLvl; simp only [List.getElem_map, List.getElem_range, Nat.one_shiftLeft]
    congr 1
    have hi := (fs.spec (nOf k)).inv_ok hv hr (hdom c hc)
    rw [fs.hs2, fs.hsO] at hi
    have hsp := (fs.spec (nOf k)).scaleO_pos; rw [fs.hsO] at hsp
    have hso := (fs.spec (nOf k)).scaleO_odd; rw [fs.hsO] at hso
    exact genNat_unscale_eq hsp hso (hks_bd k hk c hc) hi.1 (by simpa [R, powRep, hof c hc] using hi.2)
  have hsq : ∀ {N t : ℕ} {x : α},
      (fs.spec N).valid x → (fs.spec N).rep x (R t N) →
      (fs.spec N).valid ((fam.mkG N).ops.sq x) ∧
      (fs.spec N).rep ((fam.mkG N).ops.sq x) (R (t + t) N) := fun {N t x} hvx hrx => by
    have h := (fs.spec N).okSq hvx hrx
    exact ⟨h.1, (fs.spec N).rep_congr (hconv N t t) h.2⟩
  unfold runChainFam
  split <;> intro p hp
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b1_3 := hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b3 := hmul b2_3.1 b1_3.1 b2_3.2 b1_3.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 3 ≤ 5) b1_3.1 b1_3.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4_5.1 b4_5.2
    have b2_6 := hmk (by decide) (by decide : 4 ≤ 6) b2_4.1 b2_4.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b4_7 := hmk (by decide) (by decide : 5 ≤ 7) b4_5.1 b4_5.2
    have b3_7 := hmk (by decide) (by decide : 3 ≤ 7) b3.1 b3.2
    have b7 := hmul b4_7.1 b3_7.1 b4_7.2 b3_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b1_3 := hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2
    have b3 := hmul b2_3.1 b1_3.1 b2_3.2 b1_3.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b1_3 := hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2
    have b3 := hmul b2_3.1 b1_3.1 b2_3.2 b1_3.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b1_5 := hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    have b2_6 := hmk (by decide) (by decide : 4 ≤ 6) b2.1 b2.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4_5.1 b4_5.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b2_7 := hmk (by decide) (by decide : 6 ≤ 7) b2_6.1 b2_6.2
    have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1_5.1 b1_5.2
    have b3_7 := hmul b2_7.1 b1_7.1 b2_7.2 b1_7.2
    have b4_7 := hmk (by decide) (by decide : 5 ≤ 7) b4_5.1 b4_5.2
    have b7 := hmul b4_7.1 b3_7.1 b4_7.2 b3_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b5 := hmul b4.1 b1.1 b4.2 b1.2
    have b2_6 := hmk (by decide) (by decide : 5 ≤ 6) b2.1 b2.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4.1 b4.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b2_7 := hmk (by decide) (by decide : 6 ≤ 7) b2_6.1 b2_6.2
    have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1.1 b1.2
    have b3_7 := hmul b2_7.1 b1_7.1 b2_7.2 b1_7.2
    have b4_7 := hmk (by decide) (by decide : 5 ≤ 7) b4.1 b4.2
    have b7 := hmul b4_7.1 b3_7.1 b4_7.2 b3_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b5 := hmul b4.1 b1.1 b4.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 6; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b6 := hsq b3.1 b3.2
    have b6_7 := hmk (by decide) (by decide : 6 ≤ 7) b6.1 b6.2
    have b1_7 := hmk (by decide) (by decide : 6 ≤ 7) b1.1 b1.2
    have b7 := hmul b6_7.1 b1_7.1 b6_7.2 b1_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b2.1 b2.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2
    have b3 := hmul b2.1 b1.1 b2.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b3.1 b3.2
  · simp at hp

theorem conv_2u {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    {m2 m3 : ℕ} (hm1 : sp.m1 = 1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ × Unit) :
    prodCyc m2 (prodCyc m3 mulUnit)
      (powRep sp sh w k1 N (fun (v, r, _) => elem sp 0 v r))
      (powRep sp sh w k2 N (fun (v, r, _) => elem sp 0 v r)) i =
    powRep sp sh w (k1 + k2) N (fun (v, r, _) => elem sp 0 v r) i := by
  rcases i with ⟨v, r, ⟨⟩⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv hqW9 sh w k1 k2 0 v r)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h

theorem conv_2c {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    {m2 m3 : ℕ} (hm1 : sp.m1 = 1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ) :
    prodCyc m2 (cyc1 m3)
      (powRep sp sh w k1 N (fun (v, r) => elem sp 0 v r))
      (powRep sp sh w k2 N (fun (v, r) => elem sp 0 v r)) i =
    powRep sp sh w (k1 + k2) N (fun (v, r) => elem sp 0 v r) i := by
  rcases i with ⟨v, r⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv hqW9 sh w k1 k2 0 v r)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h

theorem conv_3u {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    {m1 m2 m3 : ℕ} (hm1 : sp.m1 = m1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ × ℕ × Unit) :
    prodCyc m1 (prodCyc m2 (prodCyc m3 mulUnit))
      (powRep sp sh w k1 N (fun (u, v, r, _) => elem sp u v r))
      (powRep sp sh w k2 N (fun (u, v, r, _) => elem sp u v r)) i =
    powRep sp sh w (k1 + k2) N (fun (u, v, r, _) => elem sp u v r) i := by
  rcases i with ⟨u, v, r, ⟨⟩⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv hqW9 sh w k1 k2 u v r)
  simp only [hm1, hm2, hm3, Nat.cast_sum, Nat.cast_mul] at h
  exact h

theorem conv_3c {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    {m1 m2 m3 : ℕ} (hm1 : sp.m1 = m1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ × ℕ) :
    prodCyc m1 (prodCyc m2 (cyc1 m3))
      (powRep sp sh w k1 N (fun (u, v, r) => elem sp u v r))
      (powRep sp sh w k2 N (fun (u, v, r) => elem sp u v r)) i =
    powRep sp sh w (k1 + k2) N (fun (u, v, r) => elem sp u v r) i := by
  rcases i with ⟨u, v, r⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv hqW9 sh w k1 k2 u v r)
  simp only [hm1, hm2, hm3, Nat.cast_sum, Nat.cast_mul] at h
  exact h


end
end PowerEngine
end EvenEightA524
