import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Histogram
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBase
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.UnitCore
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongTable

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, K10 (Apache-2.0).
Row packing without an intermediate 32-bit lane. -/

noncomputable section

namespace PrimeAP.Seg3
open CutSound CutSound.Word CutSound.SwarWord CutSound.SegQ
open CutSound.SegPSem hiding half_eq sumE_eq biasH_eq part_eq recP_eq partW_lt recW_lt
  okSegP_condP okSegP_checksP segRecP_eq_of segRecP_val sliceP sliceTP


theorem tri24_def (h w fs rho R : ℕ) : tri24 h w fs rho R =
    triU2 w fs (2^(h-1)) (triU1 w fs (2^(h-1))
      (Swar.spreadRows 24 w (h-1) (h-1) (R <<< (8 * rho)))) := by
  unfold tri24 triU2 triU1
  simp only [HistSegRec.natStrict_link, strict_eq, HistSegRec.spreadRows_link, HistSegRec.ones_link,
    Nat.one_shiftLeft]

theorem tri24_eq {h w fs rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs)
    (hfsw : 3 * fs ≤ w) (f : ℕ → ℕ) (hf : ∀ i, f i < 256) :
    tri24 h w fs rho (packed 8 (2^h) f) =
      packed w (2^(h-1)) (fun k => packed fs 3 (fun r => gF h f rho (3 * k + r))) := by
  have hG : ∀ p, gF h f rho p < 256 := gF_lt hf (by norm_num) rho
  rw [tri24_def, shift_rows h3 hrho f,
    Swar.spreadRows_eq (n := 24) (Q := w) (by norm_num) (by omega) (h - 1)
      (fun k => packed 8 3 (fun r => gF h f rho (3 * k + r)))
      (fun k _ => packed_lt 8 3 _ (fun r _ => lt_of_lt_of_le (hG _) (by norm_num))),
    triU1_eq (w := w) hfs (by omega) (fun k r => gF h f rho (3 * k + r)) (fun k r => hG _),
    triU2_eq (w := w) hfs (by omega) (fun k r => gF h f rho (3 * k + r)) (fun k r => hG _)]

theorem half_eq {q h hs w fs rho a b : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (hQ : 3 * fs ≤ hs * w) (ha : a < q) :
    half h hs w fs rho (YwQ q 128 h cnt) a b =
      packed (hs * w) (2^(h-1)) (fun k => packed fs 3 (fun r => gB h cnt rho a (3 * k + r)) * 2^(b * w)) := by
  unfold half
  rw [rowP_eq h3 hq ha cnt hc, tri24_eq h3 hrho hfs hQ (cnt a) (hc a), Nat.shiftLeft_eq, pack_scale]
  rfl

theorem sumE_eq {q h hs w fs rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (hfs : 8 ≤ fs) (hQ : 3 * fs ≤ hs * w) (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.1 < q ∧ e.2.1 < hs) →
      sumE h hs w fs rho (YwQ q 128 h cnt) ng es =
        packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun b => packed fs 3 (fun r => sumB h cnt rho b (3 * k + r) ng es)))
  | [], _ => by
    simp [sumE, sumB, packed, word]
  | (a, c, g) :: rest, hes => by
    have ha : a < q ∧ c < hs := hes (a, c, g) List.mem_cons_self
    have ih := sumE_eq h3 hrho hq hc hfs hQ ng rest (fun e he => hes e (List.mem_cons_of_mem _ he))
    simp only [sumE, sumB]
    cases hg : (g == ng)
    · simp only [Bool.cond_false]
      rw [ih]
      apply pack_congr
      intro k _
      have hne : ¬ (g = ng) := by
        intro e
        rw [e] at hg
        simp at hg
      rw [lane_cons ha.2 (g = ng), ite_eq_right hne, Nat.zero_add]
    · simp only [Bool.cond_true]
      have heq : g = ng := by simpa using hg
      rw [half_eq h3 hrho hq hc hfs hQ ha.1, ih, pack_add]
      apply pack_congr
      intro k _
      rw [lane_cons ha.2 (g = ng), ite_eq_left heq]

theorem biasH_eq {h hs w fs rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs)
    (hQ : 3 * fs ≤ hs * w) (hw : 0 < w) :
    biasH h hs w fs rho = packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun _ => packed fs 3 (fun r =>
      if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0))) := by
  have hind : ∀ i, (fun i => if i < 2^h - 1 then 1 else 0) i < 256 := fun i => by
    dsimp only
    split_ifs <;> norm_num
  have hones : ones 8 (2^h - 1) = packed 8 (2^h) (fun i => if i < 2^h - 1 then 1 else 0) := by
    rw [ones_eq 8 (2^h - 1) (by norm_num), packed_extend 8 (2^h - 1) 1, Nat.sub_add_cancel Nat.one_le_two_pow]
  unfold biasH
  rw [HistSegRec.ones_link, HistSegRec.ones_link, Nat.one_shiftLeft, hones,
    tri24_eq h3 hrho hfs hQ _ hind,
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

theorem part_eq {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hX : PWordG.partOk q (hs, w, fs, mode, bia, es) = true) :
    part h hs w fs bia rho (YwQ q 128 h cnt) es = partW h hs w fs bia rho cnt es := by
  obtain ⟨hfs, _, hfsw, hQ0, hes, hslot⟩ := PWordG.partOk_iff hX
  have hhs : 0 < hs := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ0; omega
  have hQ := hfsw.trans (Nat.le_mul_of_pos_left w hhs)
  have hw : 0 < w := by omega
  have hes1 : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  unfold part
  cases hb0 : (bia == 0)
  · have hbia : bia ≠ 0 := by
      intro e
      rw [e] at hb0
      simp at hb0
    have hle : ∀ k < 2^(h-1), ∀ b < hs, ∀ r < 3, sumB h cnt rho b (3 * k + r) true es ≤
        sumB h cnt rho b (3 * k + r) false es +
          (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0) := by
      intro k _ b hb r _
      by_cases hreal : rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1
      · rw [ite_eq_left hreal]
        have h1 := sumB_le h64 (rho := rho) (b := b) (p := 3 * k + r) true es hes1
        have h2 := ((slot_bounds (hslot b hb)).2 hbia).2
        omega
      · rw [ite_eq_right hreal, sumB_zero true (fun a => gB_nonreal hlast hreal) es]
        omega
    simp only [Bool.cond_false]
    rw [sumE_eq h3 hrho hq hc hfs hQ false es hes, sumE_eq h3 hrho hq hc hfs hQ true es hes,
      biasH_eq h3 hrho hfs hQ hw,
      nest_add (hs * w) w hs fs (2^(h-1)) (fun k b r => sumB h cnt rho b (3 * k + r) false es)
        (fun k _ r => if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0),
      nest_sub (hs * w) w hs fs (2^(h-1))
        (fun k b r => sumB h cnt rho b (3 * k + r) false es +
          (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0))
        (fun k b r => sumB h cnt rho b (3 * k + r) true es) hle]
    exact toPartW h3 hrho cnt es _ (fun k b r => by
      show _ = digP h fs bia rho cnt es b (3 * k + r)
      unfold digP
      rw [ite_eq_right hbia])
  · have hbia : bia = 0 := by simpa using hb0
    simp only [Bool.cond_true]
    rw [sumE_eq h3 hrho hq hc hfs hQ false es hes]
    exact toPartW h3 hrho cnt es _ (fun k b r => by
      show _ = digP h fs bia rho cnt es b (3 * k + r)
      unfold digP
      rw [ite_eq_left hbia])

theorem recP_eq {q h rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0) :
    ∀ (cfg : Pilot.SegP.Cfg) (off : ℕ), (∀ X ∈ cfg, PWordG.partOk q X = true) →
      recP h rho (YwQ q 128 h cnt) off cfg = recW h rho cnt off cfg
  | [], _, _ => rfl
  | (hs, w, fs, mode, bia, es) :: rest, off, hok => by
    simp only [recP, recW]
    rw [part_eq h3 hrho hq hc h64 hlast (hok _ List.mem_cons_self), nl_link, recP_eq h3 hrho hq hc h64 hlast rest _
      (fun X hX => hok X (List.mem_cons_of_mem _ hX))]

theorem partW_lt {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hX : PWordG.partOk q (hs, w, fs, mode, bia, es) = true) :
    partW h hs w fs bia rho cnt es < 2^(nlQ h * (hs * w)) := by
  rw [PWordSeg.partW_seg, Nat.mul_comm (nlQ h)]
  exact packed_lt _ _ _ (PWordG.partW_lanes' h64 hX)

theorem recW_lt {q h rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) :
    ∀ L : Pilot.SegP.Cfg, (∀ X ∈ L, PWordG.partOk q X = true) → recW h rho cnt 0 L < 2^(nlQ h * cfgWQ L)
  | [], _ => by simp [recW, cfgWQ]
  | (hs, w, fs, mode, bia, es) :: rest, hL => by
    have hX := hL (hs, w, fs, mode, bia, es) List.mem_cons_self
    have ih := recW_lt (rho := rho) h64 rest (fun X hX' => hL X (List.mem_cons_of_mem _ hX'))
    simp only [recW, cfgWQ]
    rw [recW_shift h rho cnt rest (0 + nlQ h * (hs * w)), Nat.shiftLeft_zero, Nat.zero_add, Nat.mul_add]
    exact lt_concat (partW_lt h64 hX) ih

open CutSound.SegPBatch (bcnt_last)

theorem okSegP_condP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true) :
    ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true ∧
      (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true := by
  cases hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · exfalso
    have h0 : segRec q s cap a0 ft us cfg h hu cmin j0 = 0 := by
      simp only [segRec, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_false]
    rw [h0, okSegP_zero] at hok
    exact Bool.false_ne_true hok
  · cases hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0)
    · exfalso
      have h0 : segRec q s cap a0 ft us cfg h hu cmin j0 = 0 := by
        simp only [segRec, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
          HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, Bool.cond_false]
      rw [h0, okSegP_zero] at hok
      exact Bool.false_ne_true hok
    · exact ⟨rfl, rfl⟩

theorem okSegP_checksP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true) :
    (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 = true ∧ PrimeAP.Hist3.pre q 128 hu cmin cap = true ∧ 3 * a0 ≤ j0 ∧
      ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) = 0 := by
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2, beq_iff_eq.mp hm⟩

theorem segRecP_eq_of {q s cap a0 ft : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true) :
    segRec q s cap a0 ft us cfg h hu cmin j0 =
      recP h (Nat.mod (j0 - 3 * a0) 3) (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 0 cfg +
        (Pilot.SegP.tsl h ft (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 us <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg)) +
        2^(Pilot.SegP.nl h * Pilot.SegP.cfgW cfg + 2^h * ft) := by
  simp only [segRec, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]

theorem segRecP_val {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : ∀ X ∈ cfg, PWordG.partOk q X = true) (hT : tOkQ q ft us = true) :
    segRec q s cap a0 ft us cfg h hu cmin j0 =
      recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg + (tslW h ft us cnt <<< (nlQ h * cfgWQ cfg)) +
        2^(nlQ h * cfgWQ cfg + 2^h * ft) := by
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hpre : PrimeAP.Hist3.pre q 128 hu cmin cap = true := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact hb2.1.2
  have hq := pre_q (PrimeAP.Hist.pre_base hpre)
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

theorem sliceP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg pfx sfx : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ} {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : ∀ X ∈ cfg, PWordG.partOk q X = true) (hT : tOkQ q ft us = true)
    (hsplit : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (segRec q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&&
        Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) = partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) cnt es := by
  have hv := segRecP_val hok hY h3 hc hlast hcfg hT
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hall := hcfg
  have hpfx : ∀ X ∈ pfx, PWordG.partOk q X = true := fun X hX => hall X (by rw [hsplit]; exact List.mem_append.mpr (Or.inl hX))
  have hXok : PWordG.partOk q (hs, w, fs, mode, bia, es) = true :=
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
  have hv2 : segRec q s cap a0 ft us cfg h hu cmin j0 = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg +
      2^(nlQ h * cfgWQ cfg) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, hv2, low_window (recW_lt h64 cfg hall) hsk, hR]
  exact slice_mid (recW_lt h64 pfx hpfx) (partW_lt h64 hXok)

theorem sliceTP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : ∀ X ∈ cfg, PWordG.partOk q X = true) (hT : tOkQ q ft us = true) :
    (segRec q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us cnt := by
  have hv := segRecP_val hok hY h3 hc hlast hcfg hT
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hall := hcfg
  obtain ⟨_, hus, hlen⟩ := tOk_dec hT
  have hv2 : segRec q s cap a0 ft us cfg h hu cmin j0 = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg +
      2^(nlQ h * cfgWQ cfg) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, Nat.one_shiftLeft, hv2]
  exact slice_mid (recW_lt h64 cfg hall)
    (tslW_lt (B := 63) (fun a ha i hi => by have := h64 a (hus a ha) i hi; omega) hlen)

theorem dataP {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true) :
    (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h (bcnt q R cap h j0) ∧
      ∀ a i, bcnt q R cap h j0 a i < 256 := by
  obtain ⟨h1, hpre, _, _⟩ := okSegP_checksP hok
  have hq128 : q ≤ 128 := pre_q (PrimeAP.Hist.pre_base hpre)
  have hcs : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true := by
    rw [← PrimeAP.HistData.batchR_fst q 128]
    exact h1
  exact PrimeAP.BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs

theorem batchP_part {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg pfx sfx : Pilot.SegP.Cfg}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hcfg : ∀ X ∈ cfg, PWordG.partOk q X = true) (hT : tOkQ q ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true)
    (hsplit : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (segRec q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&&
        Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) =
      partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) (bcnt q R cap h j0) es := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact sliceP hok hY h3 hc (fun a => bcnt_last q R cap h j0 a) hcfg hT hsplit

theorem batchP_T {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hcfg : ∀ X ∈ cfg, PWordG.partOk q X = true) (hT : tOkQ q ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true) :
    (segRec q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us (bcnt q R cap h j0) := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact sliceTP hok hY h3 hc (fun a => bcnt_last q R cap h j0 a) hcfg hT

theorem bcnt64 {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (segRec q s cap a0 ft us cfg h hu cmin j0) = true) :
    ∀ a < q, ∀ i < 2^h, bcnt q R cap h j0 a i < 64 := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  obtain ⟨hb', hm⟩ := okSegP_condP hok
  have hb2 := hb'
  simp only [Bool.and_eq_true] at hb2
  have hq128 : q ≤ 128 := pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  refine mask_small h3 hq128 _ hc ?_
  rw [← hY]
  exact beq_iff_eq.mp hm

end PrimeAP.Seg3
end
end

section
/-!
Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d,
K12, K26, and K27 (Apache-2.0). The two rows of the prime cyclic table
occupy one lane each. Only the metadata checks depend on a choice of
modulus and mesh. Segment values are supplied by the histogram certificate.
-/
noncomputable section
open CutSound
namespace PrimeAP.SegCert

def pm : List (List ℕ) := [[0], [1]]
def wf : List (List ℕ) := [[], [0], [1]]
def wix : List ℕ := [1, 2]
def jx : List ℕ := [2, 0, 1]
def ck (q : ℕ) := [S1DigQ.tkeys (Cyclic.tab q) q 0, S1DigQ.tkeys (Cyclic.tab q) q 1]

theorem wf_wix : ∀ j < 2, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 2, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 3, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel

theorem tab (q : ℕ) : S1DigQ.tabB (Cyclic.tab q) q (ck q) = true := by
  rw [S1DigQ.tabB, ClassQ.allBelow_iff]
  intro j hj
  change j < 2 at hj
  rw [decide_eq_true_eq]
  interval_cases j <;> rfl

theorem table {q : ℕ} {cfg : Pilot.SegP.Cfg} (hm : Cyclic.Allowed q)
    (hk : S1DigQ.cfgB (Cyclic.tab q) pm (ck q) cfg = true) :
    PWordG.TabCtx q (Cyclic.tab q) pm (ck q) cfg := by
  obtain ⟨n, hn⟩ := hm.1.odd_of_ne_two (by have := hm.2.1; omega)
  exact ⟨Cyclic.tab_resB hm, tab q, hk, by change q % 2 = 1; omega⟩

section
open S1DigQ
private theorem coeff {k1 k2 : List (ℕ × ℕ × ℤ)} (hp : k1.Perm k2) (a b : ℕ) :
    coefK a b k1 = coefK a b k2 := by
  induction hp with
  | nil => rfl
  | cons c hp ih => simp only [coefK, ih]
  | swap c d k => simp only [coefK]; exact add_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem key {k1 k2 : List (ℕ × ℕ × ℤ)} (hp : k1.Perm k2) :
    keysB k1 k2 = true := by
  have eq : ∀ l, allK (fun k => decide (coefK k.1 k.2.1 k1 = coefK k.1 k.2.1 k2)) l = true := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [allK, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨coeff hp _ _, ih⟩
  rw [keysB, eq k1, eq k2]
  rfl

theorem tableOfPerm {q : ℕ} {cfg : Pilot.SegP.Cfg} (hm : Cyclic.Allowed q)
    (hk : (pkeys cfg [0]).Perm (tkeys (Cyclic.tab q) q 0) ∧
       (pkeys cfg [1]).Perm (tkeys (Cyclic.tab q) q 1)) :
    PWordG.TabCtx q (Cyclic.tab q) pm (ck q) cfg := by
  apply table hm
  rw [cfgB, ClassQ.allBelow_iff]
  intro i hi
  change i < 2 at hi
  interval_cases i
  · exact key hk.1
  · exact key hk.2
end

theorem cover {R3 seed : ℕ} (hR : 0 < R3) (ok : EdgeG.seedOk 160 R3 12 seed = true) :
    Edge.Covers R3 1 (Edge.unit seed) :=
  EdgeG.seed_covers hR (by decide) ok

def winCheck (R M B a0 n lm p0 rt lo hi vhi seed : ℕ) : Bool :=
  decide (0 < R ∧ 1 ≤ B ∧ 2 ≤ n ∧ lm ≤ n ∧ p0 ≤ 2 ∧ rt ≤ 2 ∧ 1 ≤ a0 ∧
    3 * a0 + p0 = lo ∧ 3 * a0 + 3 * (n - 1) + rt + 1 = hi ∧
    lo < 2 ^ 40 ∧ hi < 2 ^ 40 ∧ 3 * (a0 + lm) + 2 < 2 ^ 40 ∧
    Edge.edgeOk seed lo 43 = true ∧ Edge.edgeOk seed hi vhi = true ∧ B + 1 ≤ vhi ∧
    Edge.edgeOk seed (3 * (a0 + lm) + 2) M = true)

theorem window {R M B a0 n lm p0 rt lo hi seed : ℕ} (vhi : ℕ)
    (cov : Edge.Covers (3 * R) 1 (Edge.unit seed))
    (ok : winCheck R M B a0 n lm p0 rt lo hi vhi seed = true) :
    PWordG.WinCtx R M B a0 n lm p0 rt lo hi := by
  unfold winCheck at ok
  obtain ⟨hR, hB, hn, hlm, hp0, hrt, ha0, hlo, hhi, lo40, hi40, mx40, elo, ehi, hv, emx⟩ :=
    of_decide_eq_true ok
  obtain ⟨e1, e2, e3⟩ := PWordG.edges_of cov rfl lo40 hi40 mx40 elo ehi hv emx
  exact ⟨hR, hB, hn, hlm, hp0, hrt, ha0, hlo, hhi, e1, e2, e3⟩

open CutSound.PWordSeg CutSound.SegPSem
def checklist (gate : Bool) {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (q seed cap a0 ft lo hi n K : ℕ)
    (us : List ℕ) (cfg : Pilot.SegP.Cfg) (segs : List (Pilot.SegBox sg))
    (hl widths : List ℕ) : Bool :=
  decide (q / 2 * 2 + 1 = q ∧ 3 ≤ q ∧ cap < 2 ^ 32 ∧ gate = true ∧
    tOkQ q ft us = true ∧ SegQB.cfgSorted cfg = true ∧ us.length * 127 < 2 ^ 16 ∧
    (∀ h ∈ widths, 3 ≤ h ∧ h ≤ 17 ∧ (HEdge.mhi seed h).1 ≤ 2 ^ 161 ∧
      (HEdge.mhi seed h).2 ≤ 2 ^ 161) ∧
    segs.all (fun x => decide (x.2.2.2.1 < 2 ^ 40 ∧ x.1 ∈ widths)) = true ∧
    contig (fun x => x.1) (fun x => x.2.2.2.1) lo segs = true ∧
    endJ (fun x => x.1) lo segs = hi ∧ segs.length ≤ 2 ^ K ∧
    3 * a0 ≤ lo ∧ hi ≤ 3 * a0 + 3 * n ∧ hl = segs.map (fun x => x.1))

open CutSound.SegQ

structure Read (q R3 cap a0 ft h j v : ℕ) (us : List ℕ) (cfg : Pilot.SegP.Cfg) : Prop where
  c64 : ∀ a < q, ∀ i < 2 ^ h, bcnt q R3 cap h j a i < 64
  part : ∀ (pfx sfx : Pilot.SegP.Cfg) (hs w fs mode bia : ℕ) (es : List (ℕ × ℕ × Bool)),
    cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx →
    (v >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) =
      partW h hs w fs bia (Nat.mod (j - 3 * a0) 3) (bcnt q R3 cap h j) es
  tsl : (v >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&& Pilot.lowMask ((1 <<< h) * ft) =
    tslW h ft us (bcnt q R3 cap h j)

def Rule (q R3 seed cap a0 ft lw : ℕ) (us : List ℕ) (cfg : Pilot.SegP.Cfg)
    (sg : ℕ → ℕ → ℕ → ℕ → ℕ) (gate : Bool) : Prop :=
  Edge.Covers R3 1 (Edge.unit seed) → q / 2 * 2 + 1 = q → 3 ≤ q → cap < 2 ^ 32 →
  gate = true → tOkQ q ft us = true → SegQB.cfgSorted cfg = true → us.length * 127 < 2 ^ 16 →
  (∀ X ∈ cfg, PWordG.partOk q X = true) ∧
    ∀ h hu cmin j, j < 2 ^ 40 → (HEdge.mhi seed h).1 ≤ 2 ^ 161 ∧ (HEdge.mhi seed h).2 ≤ 2 ^ 161 →
      3 ≤ h → h ≤ 17 → Pilot.SegP.okSegP ft lw h (sg h hu cmin j) = true →
      Read q R3 cap a0 ft h j (sg h hu cmin j) us cfg

theorem regular {q R3 seed cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} :
    Rule q R3 seed cap a0 ft lw us cfg
      (PrimeAP.SegQ.segRecB q seed cap a0 ft us cfg) (cfgOkQ q cfg) := by
  intro cov hodd hq3 hcap cfgOk tOk srt t16
  refine ⟨PWordG.parts_of_cfgOk cfgOk, ?_⟩
  intro h hu cmin j hj hb h3 h17 ok
  have hqL := PrimeAP.Hist.phasePrimes_length q
  rw [SegQB.segRecB_eq cov hj hb h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at ok ⊢
  exact ⟨PrimeAP.PWordSeg.bcnt64 cov hj hb h3 h17 hodd hq3 hqL hcap ok,
    fun _ _ _ _ _ _ _ _ hsplit =>
      PrimeAP.SegPBatch.batchP_part cov hj hb h3 h17 hodd hq3 hqL hcap cfgOk tOk ok hsplit,
    PrimeAP.SegPBatch.batchP_T cov hj hb h3 h17 hodd hq3 hqL hcap cfgOk tOk ok⟩

theorem contextsOf {sg : ℕ → ℕ → ℕ → ℕ → ℕ} {gate : Bool}
    {q R3 seed cap a0 ft lw lo hi n K : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    {segs : List (Pilot.SegBox sg)} {hl ls : List ℕ}
    (rule : Rule q R3 seed cap a0 ft lw us cfg sg gate)
    (widths : List ℕ) (cov : Edge.Covers R3 1 (Edge.unit seed))
    (ok : segs.all (fun x => Pilot.SegP.okSegP ft lw x.1 x.2.2.2.2.val) = true)
    (chk : checklist gate q seed cap a0 ft lo hi n K us cfg segs hl widths = true)
    (els : ls = segs.map (fun x => x.2.2.2.2.val)) :
    PWordG.FineCtx (fun x => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val)
        q R3 cap a0 lo hi n K cfg segs hl ls ∧
    PWordG.FineT (fun x => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val)
        q R3 cap ft cfg us segs := by
  unfold checklist at chk
  obtain ⟨hodd, hq3, hcap, cfgOk, tOk, srt, t16, hw, helem, hc, hend, len, ha, hS, ehl⟩ :=
    of_decide_eq_true chk
  obtain ⟨parts, reader⟩ := rule cov hodd hq3 hcap cfgOk tOk srt t16
  have elem : ∀ x ∈ segs, x.2.2.2.1 < 2 ^ 40 ∧ 3 ≤ x.1 ∧ x.1 ≤ 17 ∧
      (HEdge.mhi seed x.1).1 ≤ 2 ^ 161 ∧ (HEdge.mhi seed x.1).2 ≤ 2 ^ 161 := by
    intro x hx
    obtain ⟨hj, h⟩ := of_decide_eq_true (List.all_eq_true.mp helem x hx)
    exact ⟨hj, hw _ h⟩
  have result : ∀ x ∈ segs, Read q R3 cap a0 ft x.1 x.2.2.2.1 x.2.2.2.2.val us cfg := by
    intro x hx
    obtain ⟨hj, h3, h17, hb⟩ := elem x hx
    have h := List.all_eq_true.mp ok x hx
    rw [x.2.2.2.2.property] at h ⊢
    exact reader _ _ _ _ hj hb h3 h17 h
  exact ⟨⟨parts, fun x hx => le_trans (by decide : 2 ≤ 3) (elem x hx).2.1,
      fun x hx => (result x hx).c64, fun x hx => (result x hx).part, hc, hend, len, ha, hS, ehl, els⟩,
    ⟨fun x hx => (result x hx).tsl, tOk⟩⟩

def segCheck {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (q seed cap a0 ft lo hi n K : ℕ)
    (us : List ℕ) (cfg : Pilot.SegP.Cfg) (segs : List (Pilot.SegBox sg))
    (hl widths : List ℕ) : Bool :=
  checklist (cfgOkQ q cfg) q seed cap a0 ft lo hi n K us cfg segs hl widths

theorem contexts {q R3 seed cap a0 ft lw lo hi n K : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    {segs : List (Pilot.SegBox (PrimeAP.SegQ.segRecB q seed cap a0 ft us cfg))} {hl ls : List ℕ}
    (widths : List ℕ) (cov : Edge.Covers R3 1 (Edge.unit seed))
    (ok : segs.all (fun x => Pilot.SegP.okSegP ft lw x.1 x.2.2.2.2.val) = true)
    (chk : segCheck q seed cap a0 ft lo hi n K us cfg segs hl widths = true)
    (els : ls = segs.map (fun x => x.2.2.2.2.val)) :
    PWordG.FineCtx (fun x => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val)
        q R3 cap a0 lo hi n K cfg segs hl ls ∧
    PWordG.FineT (fun x => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val)
        q R3 cap ft cfg us segs := by
  exact contextsOf regular widths cov ok chk els

end PrimeAP.SegCert
end
end

section
/-! The narrow cyclic table.
The histogram semantics follow wanyank, Task6e0f1bf5168b5b9e6f14218d, K10 (Apache-2.0). -/
noncomputable section
open CutSound
namespace PrimeAP.SegCert

def narrowGate (q : ℕ) (cfg : Pilot.SegP.Cfg) : Bool :=
  cfg.all (PWordG.partOk q)

theorem narrow {q R3 seed cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} :
    Rule q R3 seed cap a0 ft lw us cfg
      (Seg3.segRec q seed cap a0 ft us cfg) (narrowGate q cfg) := by
  intro cov hodd hq3 hcap cfgOk tOk _ _
  simp only [narrowGate, List.all_eq_true] at cfgOk
  refine ⟨cfgOk, ?_⟩
  intro h hu cmin j hj hb h3 h17 ok
  have hqL := PrimeAP.Hist.phasePrimes_length q
  exact ⟨Seg3.bcnt64 cov hj hb h3 h17 hodd hq3 hqL hcap ok,
    fun _ _ _ _ _ _ _ _ hsplit =>
      Seg3.batchP_part cov hj hb h3 h17 hodd hq3 hqL hcap cfgOk tOk ok hsplit,
    Seg3.batchP_T cov hj hb h3 h17 hodd hq3 hqL hcap cfgOk tOk ok⟩

end PrimeAP.SegCert
end
end
