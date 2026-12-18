import Conjectures.TwinPrimes.ChenMidRangeGrh
import Conjectures.Goldbach.GmUnsmoothPsiAp

namespace ChenMiddle482CellsGrhAux

open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto SwitchedLinearCheckProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneSwCell MidZoneNatLib MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck

def checkPatchedCell (cfg : RegimeStreamCert) (winTbl : WinTree) (mc : MidCellCert)
    (patch : ℕ × ℕ × ℕ) : Bool :=
  match lookupSnap? cfg mc.ord.jzOrd with
  | none => false
  | some snOrd =>
    match patch with
    | (0, 0, 0) =>
      decide (11001 * 3 * 16 * S12 * S8 ≤
        5000000 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8))
    | (nq, np, swUB8') =>
      decide (swUB8' < mc.ord.ordLB8 ∧
        11001 * 3 * 16 * S12 * S8 ≤
          5000000 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - swUB8')) &&
      checkSwCellNat cfg winTbl { mc.sw with nQ := nq, nP := np, swUB8 := swUB8' }

def checkPatchedBatch (cfg : RegimeStreamCert) (winTbl : WinTree) :
    List MidCellCert → List (ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | mc :: cs, p :: ps =>
    checkPatchedCell cfg winTbl mc p && checkPatchedBatch cfg winTbl cs ps
  | _, _ => false

def refineBands (bs : List OrdBandCert) : List OrdBandCert :=
  bs.flatMap fun b =>
    if b.kA16 + 2 ≤ b.kB16 then
      let mid := (b.kA16 + b.kB16) / 2
      [⟨b.kA16, mid, b.K⟩, ⟨mid, b.kB16, b.K⟩]
    else [b]

def checkN0Refined : Bool :=
  match MidRegime0.cellsB0_s0 with
  | mc :: _ =>
    let ord' : OrdCellCert := { mc.ord with qBands := refineBands (refineBands mc.ord.qBands),
                                            sqBands := refineBands mc.ord.sqBands,
                                            ordLB8 := 15463225 }
    let sw' : SwCellCert := { mc.sw with nQ := 40, nP := 120, swUB8 := 14872317 }
    decide (ord'.lo16 = 759 ∧ ord'.hi16 = 760 ∧
            ord'.lo16 = sw'.lo16 ∧ ord'.hi16 = sw'.hi16 ∧
            ord'.jzOrd = sw'.jzOrd ∧ ord'.ky16 = sw'.ky16 ∧
            ord'.hi16 + 1 ≤ ord'.jzOrd * MidRegime0.cfg.step16 + 3 * ord'.ky16 ∧
            sw'.swUB8 < ord'.ordLB8) &&
    (match lookupSnap? MidRegime0.cfg ord'.jzOrd with
     | none => false
     | some sn =>
       decide (0 < sn.volLB12 ∧
               9 * 16 * S12 * S8 ≤ 200 * ord'.lo16 * sn.volLB12 * (ord'.ordLB8 - sw'.swUB8))) &&
    checkOrdCellNat MidRegime0.cfg ord' &&
    checkSwCellNat MidRegime0.cfg MidRegime0.winTbl sw'
  | [] => false

private theorem checkN0Refined_ok : checkN0Refined = true := by decide +kernel

private theorem mid_cell_counted_ratio {x z y : ℕ} {lo hi V_lb ord_lb sw_ub c : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x)
    (hL_lo : lo ≤ Real.log (x : ℝ)) (hL_hi : Real.log (x : ℝ) ≤ hi)
    (hcap : x + 2 < (z + 1) * (y + 1) ^ 3)
    (hV : V_lb ≤ CellSpec.volume z) (hV_pos : 0 < V_lb)
    (hord : ord_lb * ((x : ℝ) / 6 * CellSpec.volume z) ≤
      ∑ p ∈ sifted x z, ordinaryWeight y (p + 2) (weight x p))
    (hsw : (∑ p ∈ sifted x z, switchedWeight y (p + 2) (profile x hi (p + 2))) ≤
      sw_ub * ((x : ℝ) / 6 * CellSpec.volume z) - 3)
    (hmargin : 3 * c ≤ 2 * lo * V_lb * (ord_lb - sw_ub))
    (hnet_nn : 0 ≤ ord_lb - sw_ub) :
    c * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hxpos : 0 < x := by omega
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hw : ∀ p ∈ Finset.range (x + 1), 0 ≤ weight x p := fun p hp =>
    (weight_bounds hxpos (Nat.le_of_lt_succ (Finset.mem_range.mp hp))).1
  have hcharge := ChenMidRange.charging hcap (weight x) hw
  have hshift := shifted_weight_sum x z y hi (by omega) hL_hi
  have hlog4 : 2 * Real.log 4 ≤ 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith only [Real.log_two_lt_d9]
  have hsw_w : (∑ p ∈ sifted x z, switchedWeight y (p + 2) (weight x p)) ≤
      sw_ub * ((x : ℝ) / 6 * CellSpec.volume z) := by linarith only [hsw, hshift, hlog4]
  have hcount : (∑ p ∈ counted x, weight x p) ≤ ((counted x).card : ℝ) * (Real.log (x : ℝ) / 4) := by
    calc ∑ p ∈ counted x, weight x p
        ≤ ∑ _ ∈ counted x, Real.log (x : ℝ) / 4 :=
          Finset.sum_le_sum fun p hp =>
            (weight_bounds hxpos (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))).2
      _ = ((counted x).card : ℝ) * (Real.log (x : ℝ) / 4) := by simp
  have hV_mul : (ord_lb - sw_ub) * ((x : ℝ) / 6 * V_lb) ≤
      (ord_lb - sw_ub) * ((x : ℝ) / 6 * CellSpec.volume z) := by
    gcongr
  have hweight : (ord_lb - sw_ub) * ((x : ℝ) / 6 * V_lb) ≤ ((counted x).card : ℝ) * (Real.log (x : ℝ) / 4) := by
    refine hV_mul.trans ?_
    have hdiff : (ord_lb - sw_ub) * ((x : ℝ) / 6 * CellSpec.volume z) =
        ord_lb * ((x : ℝ) / 6 * CellSpec.volume z) - sw_ub * ((x : ℝ) / 6 * CellSpec.volume z) := by ring
    linarith only [hord, hsw_w, hcharge, hcount, hdiff]
  have hcoeff : 3 * c ≤ 2 * Real.log (x : ℝ) * V_lb * (ord_lb - sw_ub) :=
    hmargin.trans (by gcongr)
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg x : (0 : ℝ) ≤ (x : ℝ)),
    mul_le_mul_of_nonneg_right hweight hlog.le]

private theorem hcap_from_log {x kz16 ky16 hi16 : ℕ}
    (hx : 4 * 10 ^ 20 ≤ x)
    (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hle : hi16 + 1 ≤ kz16 + 3 * ky16) :
    x + 2 < (CellSpec.cut kz16 + 1) * (CellSpec.cut ky16 + 1) ^ 3 := by
  have hx_le : (x : ℝ) ≤ Real.exp ((hi16 : ℝ) / 16) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < x by omega))).mp hhi
  have hzgt : Real.exp ((kz16 : ℝ) / 16) < ((CellSpec.cut kz16 + 1 : ℕ) : ℝ) := by
    unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
  have hygt : Real.exp ((ky16 : ℝ) / 16) < ((CellSpec.cut ky16 + 1 : ℕ) : ℝ) := by
    unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
  have hprod : Real.exp (((kz16 + 3 * ky16 : ℕ) : ℝ) / 16) <
      (((CellSpec.cut kz16 + 1) * (CellSpec.cut ky16 + 1) ^ 3 : ℕ) : ℝ) := by
    have heq : Real.exp (((kz16 + 3 * ky16 : ℕ) : ℝ) / 16) =
        Real.exp ((kz16 : ℝ) / 16) * (Real.exp ((ky16 : ℝ) / 16)) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [Nat.cast_add, Nat.cast_mul]; norm_num; ring
    rw [heq]; conv_rhs => rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_lt_mul hzgt (pow_le_pow_left₀ (Real.exp_pos _).le hygt.le 3) (by positivity) (by positivity)
  have he16 : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
  have hstep_e : Real.exp ((hi16 : ℝ) / 16) * (1 + 1 / 16) ≤ Real.exp (((kz16 + 3 * ky16 : ℕ) : ℝ) / 16) := by
    refine (mul_le_mul_of_nonneg_left he16 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have hcapR : ((hi16 + 1 : ℕ) : ℝ) ≤ ((kz16 + 3 * ky16 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_add, Nat.cast_one] at hcapR
    exact Real.exp_le_exp.mpr (by linarith)
  have hxbig : (4 * 10 ^ 20 : ℝ) ≤ Real.exp ((hi16 : ℝ) / 16) :=
    (by exact_mod_cast hx : (4 * 10 ^ 20 : ℝ) ≤ (x : ℝ)).trans hx_le
  have hx_step : (x : ℝ) + 2 ≤ Real.exp ((hi16 : ℝ) / 16) * (1 + 1 / 16) := by linarith
  have hltR : ((x + 2 : ℕ) : ℝ) < (((CellSpec.cut kz16 + 1) * (CellSpec.cut ky16 + 1) ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  exact_mod_cast hltR

private theorem checkMidCellNat_parts {cfg : RegimeStreamCert} {winTbl : WinTree} {mc : MidCellCert}
    (hchk : checkMidCellNat cfg winTbl mc = true) :
    mc.ord.lo16 = mc.sw.lo16 ∧ mc.ord.hi16 = mc.sw.hi16 ∧
    mc.ord.jzOrd = mc.sw.jzOrd ∧ mc.ord.ky16 = mc.sw.ky16 ∧
    mc.ord.hi16 + 1 ≤ mc.ord.jzOrd * cfg.step16 + 3 * mc.ord.ky16 ∧
    mc.sw.swUB8 < mc.ord.ordLB8 ∧
    (∃ snOrd, lookupSnap? cfg mc.ord.jzOrd = some snOrd ∧ 0 < snOrd.volLB12) ∧
    checkOrdCellNat cfg mc.ord = true ∧
    checkSwCellNat cfg winTbl mc.sw = true := by
  unfold checkMidCellNat at hchk; dsimp only at hchk
  set kz16 := mc.ord.jzOrd * cfg.step16
  by_cases h1 : mc.ord.lo16 = mc.sw.lo16 ∧ mc.ord.hi16 = mc.sw.hi16 ∧
      mc.ord.jzOrd = mc.sw.jzOrd ∧ mc.ord.ky16 = mc.sw.ky16 ∧
      mc.ord.hi16 + 1 ≤ kz16 + 3 * mc.ord.ky16 ∧ mc.sw.swUB8 < mc.ord.ordLB8
  · rw [show (!(decide (mc.ord.lo16 = mc.sw.lo16 ∧ mc.ord.hi16 = mc.sw.hi16 ∧
        mc.ord.jzOrd = mc.sw.jzOrd ∧ mc.ord.ky16 = mc.sw.ky16 ∧
        mc.ord.hi16 + 1 ≤ kz16 + 3 * mc.ord.ky16 ∧ mc.sw.swUB8 < mc.ord.ordLB8))) = false by
        rw [decide_eq_true h1]; rfl, ite_eq_right (by decide)] at hchk
    cases hsn : lookupSnap? cfg mc.ord.jzOrd with
    | none => simp [hsn] at hchk
    | some snOrd =>
      simp only [hsn] at hchk
      by_cases h2 : 0 < snOrd.volLB12 ∧
          3 * 16 * S12 * S8 ≤ 500 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8)
      · rw [show (!(decide (0 < snOrd.volLB12 ∧
            3 * 16 * S12 * S8 ≤ 500 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8)))) = false by
            rw [decide_eq_true h2]; rfl, ite_eq_right (by decide)] at hchk
        simp only [Bool.and_eq_true] at hchk
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
          ⟨snOrd, rfl, h2.1⟩, hchk.1, hchk.2⟩
      · rw [show (!(decide (0 < snOrd.volLB12 ∧
            3 * 16 * S12 * S8 ≤ 500 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8)))) = true by
            rw [decide_eq_false h2]; rfl, ite_eq_left rfl] at hchk; simp at hchk
  · rw [show (!(decide (mc.ord.lo16 = mc.sw.lo16 ∧ mc.ord.hi16 = mc.sw.hi16 ∧
        mc.ord.jzOrd = mc.sw.jzOrd ∧ mc.ord.ky16 = mc.sw.ky16 ∧
        mc.ord.hi16 + 1 ≤ kz16 + 3 * mc.ord.ky16 ∧ mc.sw.swUB8 < mc.ord.ordLB8))) = true by
        rw [decide_eq_false h1]; rfl, ite_eq_left rfl] at hchk; simp at hchk

private theorem margin_11001_from_nat {lo16 volLB12 ordLB8 swUB8 : ℕ}
    (hlt : swUB8 < ordLB8)
    (hnat : 11001 * 3 * 16 * S12 * S8 ≤ 5000000 * lo16 * volLB12 * (ordLB8 - swUB8)) :
    3 * (11001 / 2500000 : ℝ) ≤
      2 * ((lo16 : ℝ) / 16) * ((volLB12 : ℝ) / (S12 : ℝ)) *
        ((ordLB8 : ℝ) / (S8 : ℝ) - (swUB8 : ℝ) / (S8 : ℝ)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hdiff : (ordLB8 : ℝ) / (S8 : ℝ) - (swUB8 : ℝ) / (S8 : ℝ) =
      ((ordLB8 - swUB8 : ℕ) : ℝ) / (S8 : ℝ) := by
    rw [← sub_div, Nat.cast_sub hlt.le]
  rw [hdiff]
  have hR : ((11001 * 3 * 16 * S12 * S8 : ℕ) : ℝ) ≤
      ((5000000 * lo16 * volLB12 * (ordLB8 - swUB8) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 2500000 * 16 * (S12 : ℝ) * (S8 : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hR hpos.le
  refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
  · push_cast; field_simp [hS12.ne', hS8.ne']; ring
  · push_cast; field_simp [hS12.ne', hS8.ne']; ring

private theorem checkPatchedCell_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {mc : MidCellCert} {p : ℕ × ℕ × ℕ}
    (horig : checkMidCellNat cfg winTbl mc = true)
    (hpat : checkPatchedCell cfg winTbl mc p = true)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (mc.ord.lo16 : ℝ) / 16 ≤ Real.log (x : ℝ))
    (hhi : Real.log (x : ℝ) ≤ (mc.ord.hi16 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  obtain ⟨hloEq, hhiEq, hjzEq, hkyEq, hcapNat, hswLt0, ⟨snOrd, hsn, hvolPos⟩, hordOk, hswOk0⟩ :=
    checkMidCellNat_parts horig
  obtain ⟨hsn_m, hsn_jz⟩ := lookupSnap_mem hsn
  have hvO := hreg.2 snOrd hsn_m; rw [hsn_jz] at hvO
  have hord := checkOrdCellNat_sound H hreg hordOk hx hlo hhi
  have hcap := hcap_from_log hx hhi hcapNat
  unfold checkPatchedCell at hpat
  rw [hsn] at hpat
  rcases p with ⟨nq, np, swUB8'⟩
  by_cases hz : nq = 0 ∧ np = 0 ∧ swUB8' = 0
  · rcases hz with ⟨rfl, rfl, rfl⟩
    simp only [decide_eq_true_eq] at hpat
    have hsw := checkSwCellNat_sound H hreg hwin hswOk0 hx (hloEq ▸ hlo) (hhiEq ▸ hhi)
    rw [← hhiEq, ← hjzEq, ← hkyEq] at hsw
    have hdiff_nn : 0 ≤ (mc.ord.ordLB8 : ℝ) / (S8 : ℝ) - (mc.sw.swUB8 : ℝ) / (S8 : ℝ) := by
      rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hswLt0.le)) hS8.le
    exact mid_cell_counted_ratio hx hlo hhi hcap hvO.1 (div_pos (by exact_mod_cast hvolPos) hS12)
      hord hsw (margin_11001_from_nat hswLt0 hpat) hdiff_nn
  · have hpat' : (swUB8' < mc.ord.ordLB8 ∧
        11001 * 3 * 16 * S12 * S8 ≤
          5000000 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - swUB8')) ∧
        checkSwCellNat cfg winTbl { mc.sw with nQ := nq, nP := np, swUB8 := swUB8' } = true := by
      cases nq with
      | zero =>
        cases np with
        | zero =>
          cases swUB8' with
          | zero => exact absurd ⟨rfl, rfl, rfl⟩ hz
          | succ s =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpat
            exact hpat
        | succ b =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpat
          exact hpat
      | succ a =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpat
        exact hpat
    have hsw := checkSwCellNat_sound H hreg hwin hpat'.2 hx (hloEq ▸ hlo) (hhiEq ▸ hhi)
    dsimp only at hsw
    rw [← hhiEq, ← hjzEq, ← hkyEq] at hsw
    have hdiff_nn : 0 ≤ (mc.ord.ordLB8 : ℝ) / (S8 : ℝ) - (swUB8' : ℝ) / (S8 : ℝ) := by
      rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hpat'.1.1.le)) hS8.le
    exact mid_cell_counted_ratio hx hlo hhi hcap hvO.1 (div_pos (by exact_mod_cast hvolPos) hS12)
      hord hsw (margin_11001_from_nat hpat'.1.1 hpat'.1.2) hdiff_nn

private theorem checkPatchedBatch_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid) :
    ∀ (cells : List MidCellCert) (patches : List (ℕ × ℕ × ℕ)) (loStart16 hiEnd16 : ℕ),
      checkMidCellBatch cfg winTbl loStart16 hiEnd16 cells = true →
      checkPatchedBatch cfg winTbl cells patches = true →
      ∀ x : ℕ, 4 * 10 ^ 20 ≤ x →
        (loStart16 : ℝ) / 16 ≤ Real.log (x : ℝ) → Real.log (x : ℝ) ≤ (hiEnd16 : ℝ) / 16 →
        (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  intro cells
  induction cells with
  | nil =>
    intro patches lo16 hi16 horig
    simp [checkMidCellBatch] at horig
  | cons mc rest ih =>
    intro patches lo16 hi16 horig hpat x hx hlo hhi
    cases patches with
    | nil => simp [checkPatchedBatch] at hpat
    | cons p prest =>
      simp only [checkPatchedBatch, Bool.and_eq_true] at hpat
      cases rest with
      | nil =>
        unfold checkMidCellBatch at horig
        simp only [Bool.and_eq_true, decide_eq_true_eq] at horig
        have hhi_mc : Real.log (x : ℝ) ≤ (mc.ord.hi16 : ℝ) / 16 :=
          hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast horig.1.2) (by norm_num))
        exact checkPatchedCell_sound H hreg hwin horig.2 hpat.1 hx (horig.1.1 ▸ hlo) hhi_mc
      | cons nxt rest2 =>
        unfold checkMidCellBatch at horig
        simp only [Bool.and_eq_true, decide_eq_true_eq] at horig
        by_cases hle : Real.log (x : ℝ) ≤ (mc.ord.hi16 : ℝ) / 16
        · exact checkPatchedCell_sound H hreg hwin horig.1.2 hpat.1 hx (horig.1.1 ▸ hlo) hle
        · exact ih prest mc.ord.hi16 hi16 horig.2 hpat.2 x hx (not_le.mp hle).le hhi


namespace PatchedRegime0
open MidRegime0
private def cellsB0_s0_pat : List (ℕ × ℕ × ℕ) := [(19,40,15112693), (14,46,15299044), (15,36,15486512)]
private theorem cellsB0_s0_pok : checkPatchedBatch cfg winTbl cellsB0_s0 cellsB0_s0_pat = true := by decide +kernel
private def cellsB0_s1_pat : List (ℕ × ℕ × ℕ) := [(14,35,15667939), (13,33,15856429), (16,64,16045833)]
private theorem cellsB0_s1_pok : checkPatchedBatch cfg winTbl cellsB0_s1 cellsB0_s1_pat = true := by decide +kernel
private def cellsB0_s2_pat : List (ℕ × ℕ × ℕ) := [(15,49,16412684), (17,40,16748180), (16,37,17091029)]
private theorem cellsB0_s2_pok : checkPatchedBatch cfg winTbl cellsB0_s2 cellsB0_s2_pat = true := by decide +kernel
private def cellsB0_s3_pat : List (ℕ × ℕ × ℕ) := [(15,37,17424098), (16,33,17750818), (14,34,18094874)]
private theorem cellsB0_s3_pok : checkPatchedBatch cfg winTbl cellsB0_s3 cellsB0_s3_pat = true := by decide +kernel
private def cellsB0_s4_pat : List (ℕ × ℕ × ℕ) := [(15,38,18051063), (16,33,18388683), (11,41,18763354)]
private theorem cellsB0_s4_pok : checkPatchedBatch cfg winTbl cellsB0_s4 cellsB0_s4_pat = true := by decide +kernel
private def cellsB0_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,33,19460539), (12,32,19797170)]
private theorem cellsB0_s5_pok : checkPatchedBatch cfg winTbl cellsB0_s5 cellsB0_s5_pat = true := by decide +kernel
private def cellsB1_s0_pat : List (ℕ × ℕ × ℕ) := [(12,33,20113056), (12,35,20413639), (12,37,20717097)]
private theorem cellsB1_s0_pok : checkPatchedBatch cfg winTbl cellsB1_s0 cellsB1_s0_pat = true := by decide +kernel
private def cellsB1_s1_pat : List (ℕ × ℕ × ℕ) := [(13,36,21022981), (12,41,21328570), (13,42,21622731)]
private theorem cellsB1_s1_pok : checkPatchedBatch cfg winTbl cellsB1_s1 cellsB1_s1_pat = true := by decide +kernel
private def cellsB1_s2_pat : List (ℕ × ℕ × ℕ) := [(15,42,21905439), (18,40,22178443), (19,43,22462849)]
private theorem cellsB1_s2_pok : checkPatchedBatch cfg winTbl cellsB1_s2 cellsB1_s2_pat = true := by decide +kernel
private def cellsB1_s3_pat : List (ℕ × ℕ × ℕ) := [(15,37,19004538), (17,33,19298278), (13,43,19602226)]
private theorem cellsB1_s3_pok : checkPatchedBatch cfg winTbl cellsB1_s3 cellsB1_s3_pat = true := by decide +kernel
private def cellsB1_s4_pat : List (ℕ × ℕ × ℕ) := [(15,37,19752417), (15,37,20062476), (15,39,19887025)]
private theorem cellsB1_s4_pok : checkPatchedBatch cfg winTbl cellsB1_s4 cellsB1_s4_pat = true := by decide +kernel
private def cellsB1_s5_pat : List (ℕ × ℕ × ℕ) := [(15,40,20188950), (16,38,20023860), (15,43,19850967)]
private theorem cellsB1_s5_pok : checkPatchedBatch cfg winTbl cellsB1_s5 cellsB1_s5_pat = true := by decide +kernel
private def cellsB2_s0_pat : List (ℕ × ℕ × ℕ) := [(18,42,20132444), (18,41,19975037), (18,40,19818605)]
private theorem cellsB2_s0_pok : checkPatchedBatch cfg winTbl cellsB2_s0 cellsB2_s0_pat = true := by decide +kernel
private def cellsB2_s1_pat : List (ℕ × ℕ × ℕ) := [(18,43,20099965), (18,47,19921727), (18,48,19762836)]
private theorem cellsB2_s1_pok : checkPatchedBatch cfg winTbl cellsB2_s1 cellsB2_s1_pat = true := by decide +kernel
private def cellsB2_s2_pat : List (ℕ × ℕ × ℕ) := [(18,50,20053034), (20,47,19898964), (20,44,19758451)]
private theorem cellsB2_s2_pok : checkPatchedBatch cfg winTbl cellsB2_s2 cellsB2_s2_pat = true := by decide +kernel
private def cellsB2_s3_pat : List (ℕ × ℕ × ℕ) := [(21,44,20034259), (18,41,19930148), (13,48,19834445)]
private theorem cellsB2_s3_pok : checkPatchedBatch cfg winTbl cellsB2_s3 cellsB2_s3_pat = true := by decide +kernel
private def cellsB2_s4_pat : List (ℕ × ℕ × ℕ) := [(16,44,20093603), (14,34,20166941), (14,31,20060091)]
private theorem cellsB2_s4_pok : checkPatchedBatch cfg winTbl cellsB2_s4 cellsB2_s4_pat = true := by decide +kernel
private def cellsB2_s5_pat : List (ℕ × ℕ × ℕ) := [(15,28,20135998), (14,27,20029884), (13,26,19934609)]
private theorem cellsB2_s5_pok : checkPatchedBatch cfg winTbl cellsB2_s5 cellsB2_s5_pat = true := by decide +kernel
private def cellsB3_s0_pat : List (ℕ × ℕ × ℕ) := [(14,34,19852859), (15,30,19866718), (16,27,19893090)]
private theorem cellsB3_s0_pok : checkPatchedBatch cfg winTbl cellsB3_s0 cellsB3_s0_pat = true := by decide +kernel
private def cellsB3_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,30,19993685), (0,0,0)]
private theorem cellsB3_s1_pok : checkPatchedBatch cfg winTbl cellsB3_s1 cellsB3_s1_pat = true := by decide +kernel
private def cellsB3_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (11,28,20061559), (16,28,20095880)]
private theorem cellsB3_s2_pok : checkPatchedBatch cfg winTbl cellsB3_s2 cellsB3_s2_pat = true := by decide +kernel
private def cellsB3_s3_pat : List (ℕ × ℕ × ℕ) := [(16,28,20241741), (12,31,20047295), (12,33,19931427)]
private theorem cellsB3_s3_pok : checkPatchedBatch cfg winTbl cellsB3_s3 cellsB3_s3_pat = true := by decide +kernel
private def cellsB3_s4_pat : List (ℕ × ℕ × ℕ) := [(12,28,19730898), (12,26,19508127), (16,28,19683404)]
private theorem cellsB3_s4_pok : checkPatchedBatch cfg winTbl cellsB3_s4 cellsB3_s4_pat = true := by decide +kernel
private def cellsB3_s5_pat : List (ℕ × ℕ × ℕ) := [(15,26,19620638), (0,0,0), (11,31,19842773)]
private theorem cellsB3_s5_pok : checkPatchedBatch cfg winTbl cellsB3_s5 cellsB3_s5_pat = true := by decide +kernel
private def cellsB4_s0_pat : List (ℕ × ℕ × ℕ) := [(11,29,19630264), (10,28,19578608), (10,29,19844650)]
private theorem cellsB4_s0_pok : checkPatchedBatch cfg winTbl cellsB4_s0 cellsB4_s0_pat = true := by decide +kernel
private def cellsB4_s1_pat : List (ℕ × ℕ × ℕ) := [(13,31,19754710), (11,32,19836449), (0,0,0)]
private theorem cellsB4_s1_pok : checkPatchedBatch cfg winTbl cellsB4_s1 cellsB4_s1_pat = true := by decide +kernel
private def cellsB4_s2_pat : List (ℕ × ℕ × ℕ) := [(16,28,19567618), (0,0,0), (0,0,0)]
private theorem cellsB4_s2_pok : checkPatchedBatch cfg winTbl cellsB4_s2 cellsB4_s2_pat = true := by decide +kernel
private def cellsB4_s3_pat : List (ℕ × ℕ × ℕ) := [(11,24,19507653), (12,22,19540264), (9,26,19628177)]
private theorem cellsB4_s3_pok : checkPatchedBatch cfg winTbl cellsB4_s3 cellsB4_s3_pat = true := by decide +kernel
private def cellsB4_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,33,19312955), (12,31,19144465)]
private theorem cellsB4_s4_pok : checkPatchedBatch cfg winTbl cellsB4_s4 cellsB4_s4_pat = true := by decide +kernel
private def cellsB4_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (11,21,19362986), (0,0,0)]
private theorem cellsB4_s5_pok : checkPatchedBatch cfg winTbl cellsB4_s5 cellsB4_s5_pat = true := by decide +kernel
private def cellsB5_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (15,29,19373442)]
private theorem cellsB5_s0_pok : checkPatchedBatch cfg winTbl cellsB5_s0 cellsB5_s0_pat = true := by decide +kernel
private def cellsB5_s1_pat : List (ℕ × ℕ × ℕ) := [(11,27,19367166), (0,0,0), (0,0,0)]
private theorem cellsB5_s1_pok : checkPatchedBatch cfg winTbl cellsB5_s1 cellsB5_s1_pat = true := by decide +kernel
private def cellsB5_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (13,30,19162395), (0,0,0)]
private theorem cellsB5_s2_pok : checkPatchedBatch cfg winTbl cellsB5_s2 cellsB5_s2_pat = true := by decide +kernel
private def cellsB5_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB5_s3_pok : checkPatchedBatch cfg winTbl cellsB5_s3 cellsB5_s3_pat = true := by decide +kernel
private def cellsB5_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (14,26,19359930), (11,31,18848848)]
private theorem cellsB5_s4_pok : checkPatchedBatch cfg winTbl cellsB5_s4 cellsB5_s4_pat = true := by decide +kernel
private def cellsB5_s5_pat : List (ℕ × ℕ × ℕ) := [(11,28,19026109), (11,26,19196555), (11,32,18812857)]
private theorem cellsB5_s5_pok : checkPatchedBatch cfg winTbl cellsB5_s5 cellsB5_s5_pat = true := by decide +kernel
private def cellsB6_s0_pat : List (ℕ × ℕ × ℕ) := [(11,30,18794717), (0,0,0), (14,27,18799080)]
private theorem cellsB6_s0_pok : checkPatchedBatch cfg winTbl cellsB6_s0 cellsB6_s0_pat = true := by decide +kernel
private def cellsB6_s1_pat : List (ℕ × ℕ × ℕ) := [(11,28,19016883), (0,0,0), (13,29,18971846)]
private theorem cellsB6_s1_pok : checkPatchedBatch cfg winTbl cellsB6_s1 cellsB6_s1_pat = true := by decide +kernel
private def cellsB6_s2_pat : List (ℕ × ℕ × ℕ) := [(12,30,19036422), (0,0,0), (0,0,0)]
private theorem cellsB6_s2_pok : checkPatchedBatch cfg winTbl cellsB6_s2 cellsB6_s2_pat = true := by decide +kernel
private def cellsB6_s3_pat : List (ℕ × ℕ × ℕ) := [(11,25,18589392), (10,24,18843670), (0,0,0)]
private theorem cellsB6_s3_pok : checkPatchedBatch cfg winTbl cellsB6_s3 cellsB6_s3_pat = true := by decide +kernel
private def cellsB6_s4_pat : List (ℕ × ℕ × ℕ) := [(10,23,18786253), (11,29,18995251), (12,25,18943411)]
private theorem cellsB6_s4_pok : checkPatchedBatch cfg winTbl cellsB6_s4 cellsB6_s4_pat = true := by decide +kernel
private def cellsB6_s5_pat : List (ℕ × ℕ × ℕ) := [(11,27,18990514), (11,27,19005187), (0,0,0)]
private theorem cellsB6_s5_pok : checkPatchedBatch cfg winTbl cellsB6_s5 cellsB6_s5_pat = true := by decide +kernel
private def cellsB7_pat : List (ℕ × ℕ × ℕ) := [(12,28,18447837), (11,26,21856308)]
private theorem cellsB7_pok : checkPatchedBatch cfg winTbl cellsB7 cellsB7_pat = true := by decide +kernel
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (759 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (790 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (762 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s0 cellsB0_s0_pat 759 762 cellsB0_s0_ok cellsB0_s0_pok x hx hlo hs0
  have hlo : (762 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (766 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s1 cellsB0_s1_pat 762 766 cellsB0_s1_ok cellsB0_s1_pok x hx hlo hs1
  have hlo : (766 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (772 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s2 cellsB0_s2_pat 766 772 cellsB0_s2_ok cellsB0_s2_pok x hx hlo hs2
  have hlo : (772 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (778 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s3 cellsB0_s3_pat 772 778 cellsB0_s3_ok cellsB0_s3_pok x hx hlo hs3
  have hlo : (778 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (784 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s4 cellsB0_s4_pat 778 784 cellsB0_s4_ok cellsB0_s4_pok x hx hlo hs4
  have hlo : (784 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB0_s5 cellsB0_s5_pat 784 790 cellsB0_s5_ok cellsB0_s5_pok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (790 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (826 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (796 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s0 cellsB1_s0_pat 790 796 cellsB1_s0_ok cellsB1_s0_pok x hx hlo hs0
  have hlo : (796 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (802 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s1 cellsB1_s1_pat 796 802 cellsB1_s1_ok cellsB1_s1_pok x hx hlo hs1
  have hlo : (802 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (808 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s2 cellsB1_s2_pat 802 808 cellsB1_s2_ok cellsB1_s2_pok x hx hlo hs2
  have hlo : (808 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (814 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s3 cellsB1_s3_pat 808 814 cellsB1_s3_ok cellsB1_s3_pok x hx hlo hs3
  have hlo : (814 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (820 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s4 cellsB1_s4_pat 814 820 cellsB1_s4_ok cellsB1_s4_pok x hx hlo hs4
  have hlo : (820 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB1_s5 cellsB1_s5_pat 820 826 cellsB1_s5_ok cellsB1_s5_pok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (826 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (862 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (832 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s0 cellsB2_s0_pat 826 832 cellsB2_s0_ok cellsB2_s0_pok x hx hlo hs0
  have hlo : (832 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (838 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s1 cellsB2_s1_pat 832 838 cellsB2_s1_ok cellsB2_s1_pok x hx hlo hs1
  have hlo : (838 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (844 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s2 cellsB2_s2_pat 838 844 cellsB2_s2_ok cellsB2_s2_pok x hx hlo hs2
  have hlo : (844 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (850 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s3 cellsB2_s3_pat 844 850 cellsB2_s3_ok cellsB2_s3_pok x hx hlo hs3
  have hlo : (850 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (856 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s4 cellsB2_s4_pat 850 856 cellsB2_s4_ok cellsB2_s4_pok x hx hlo hs4
  have hlo : (856 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB2_s5 cellsB2_s5_pat 856 862 cellsB2_s5_ok cellsB2_s5_pok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (862 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (930 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (871 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s0 cellsB3_s0_pat 862 871 cellsB3_s0_ok cellsB3_s0_pok x hx hlo hs0
  have hlo : (871 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (880 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s1 cellsB3_s1_pat 871 880 cellsB3_s1_ok cellsB3_s1_pok x hx hlo hs1
  have hlo : (880 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (890 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s2 cellsB3_s2_pat 880 890 cellsB3_s2_ok cellsB3_s2_pok x hx hlo hs2
  have hlo : (890 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (902 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s3 cellsB3_s3_pat 890 902 cellsB3_s3_ok cellsB3_s3_pok x hx hlo hs3
  have hlo : (902 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (915 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s4 cellsB3_s4_pat 902 915 cellsB3_s4_ok cellsB3_s4_pok x hx hlo hs4
  have hlo : (915 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB3_s5 cellsB3_s5_pat 915 930 cellsB3_s5_ok cellsB3_s5_pok x hx hlo hhi
private theorem batchB4_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (930 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1048 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (945 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s0 cellsB4_s0_pat 930 945 cellsB4_s0_ok cellsB4_s0_pok x hx hlo hs0
  have hlo : (945 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (963 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s1 cellsB4_s1_pat 945 963 cellsB4_s1_ok cellsB4_s1_pok x hx hlo hs1
  have hlo : (963 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (982 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s2 cellsB4_s2_pat 963 982 cellsB4_s2_ok cellsB4_s2_pok x hx hlo hs2
  have hlo : (982 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1000 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s3 cellsB4_s3_pat 982 1000 cellsB4_s3_ok cellsB4_s3_pok x hx hlo hs3
  have hlo : (1000 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1024 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s4 cellsB4_s4_pat 1000 1024 cellsB4_s4_ok cellsB4_s4_pok x hx hlo hs4
  have hlo : (1024 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB4_s5 cellsB4_s5_pat 1024 1048 cellsB4_s5_ok cellsB4_s5_pok x hx hlo hhi
private theorem batchB5_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1048 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1217 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1075 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s0 cellsB5_s0_pat 1048 1075 cellsB5_s0_ok cellsB5_s0_pok x hx hlo hs0
  have hlo : (1075 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1099 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s1 cellsB5_s1_pat 1075 1099 cellsB5_s1_ok cellsB5_s1_pok x hx hlo hs1
  have hlo : (1099 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1128 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s2 cellsB5_s2_pat 1099 1128 cellsB5_s2_ok cellsB5_s2_pok x hx hlo hs2
  have hlo : (1128 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1155 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s3 cellsB5_s3_pat 1128 1155 cellsB5_s3_ok cellsB5_s3_pok x hx hlo hs3
  have hlo : (1155 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1186 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s4 cellsB5_s4_pat 1155 1186 cellsB5_s4_ok cellsB5_s4_pok x hx hlo hs4
  have hlo : (1186 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB5_s5 cellsB5_s5_pat 1186 1217 cellsB5_s5_ok cellsB5_s5_pok x hx hlo hhi
private theorem batchB6_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1217 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1416 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1248 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB6_s0 cellsB6_s0_pat 1217 1248 cellsB6_s0_ok cellsB6_s0_pok x hx hlo hs0
  have hlo : (1248 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1281 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB6_s1 cellsB6_s1_pat 1248 1281 cellsB6_s1_ok cellsB6_s1_pok x hx hlo hs1
  have hlo : (1281 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1313 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB6_s2 cellsB6_s2_pat 1281 1313 cellsB6_s2_ok cellsB6_s2_pok x hx hlo hs2
  have hlo : (1313 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1346 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB6_s3 cellsB6_s3_pat 1313 1346 cellsB6_s3_ok cellsB6_s3_pok x hx hlo hs3
  have hlo : (1346 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1380 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB6_s4 cellsB6_s4_pat 1346 1380 cellsB6_s4_ok cellsB6_s4_pok x hx hlo hs4
  have hlo : (1380 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB6_s5 cellsB6_s5_pat 1380 1416 cellsB6_s5_ok cellsB6_s5_pok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (759 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1440 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (790 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (790 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (826 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (826 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (862 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (862 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (930 : ℝ) / 16
  · exact batchB3_counted H hreg hwin hx hlo h3
  have hlo : (930 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  by_cases h4 : Real.log (x : ℝ) ≤ (1048 : ℝ) / 16
  · exact batchB4_counted H hreg hwin hx hlo h4
  have hlo : (1048 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h4).le
  by_cases h5 : Real.log (x : ℝ) ≤ (1217 : ℝ) / 16
  · exact batchB5_counted H hreg hwin hx hlo h5
  have hlo : (1217 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h5).le
  by_cases h6 : Real.log (x : ℝ) ≤ (1416 : ℝ) / 16
  · exact batchB6_counted H hreg hwin hx hlo h6
  have hlo : (1416 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h6).le
  exact checkPatchedBatch_sound H hreg hwin cellsB7 cellsB7_pat 1416 1440 cellsB7_ok cellsB7_pok x hx hlo hhi
end PatchedRegime0

namespace PatchedRegime1
open MidRegime1
private def cellsB0_s0_pat : List (ℕ × ℕ × ℕ) := [(11,28,18862605), (11,29,18801103), (0,0,0)]
private theorem cellsB0_s0_pok : checkPatchedBatch cfg winTbl cellsB0_s0 cellsB0_s0_pat = true := by decide +kernel
private def cellsB0_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (11,25,18610528)]
private theorem cellsB0_s1_pok : checkPatchedBatch cfg winTbl cellsB0_s1 cellsB0_s1_pat = true := by decide +kernel
private def cellsB0_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (11,29,18788249)]
private theorem cellsB0_s2_pok : checkPatchedBatch cfg winTbl cellsB0_s2 cellsB0_s2_pat = true := by decide +kernel
private def cellsB0_s3_pat : List (ℕ × ℕ × ℕ) := [(11,30,18686335), (0,0,0), (0,0,0)]
private theorem cellsB0_s3_pok : checkPatchedBatch cfg winTbl cellsB0_s3 cellsB0_s3_pat = true := by decide +kernel
private def cellsB0_s4_pat : List (ℕ × ℕ × ℕ) := [(11,28,18285844), (12,29,18466437), (12,26,18492704)]
private theorem cellsB0_s4_pok : checkPatchedBatch cfg winTbl cellsB0_s4 cellsB0_s4_pat = true := by decide +kernel
private def cellsB0_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB0_s5_pok : checkPatchedBatch cfg winTbl cellsB0_s5 cellsB0_s5_pat = true := by decide +kernel
private def cellsB1_s0_pat : List (ℕ × ℕ × ℕ) := [(13,27,18503464), (0,0,0), (0,0,0)]
private theorem cellsB1_s0_pok : checkPatchedBatch cfg winTbl cellsB1_s0 cellsB1_s0_pat = true := by decide +kernel
private def cellsB1_s1_pat : List (ℕ × ℕ × ℕ) := [(10,26,18626055), (0,0,0), (12,21,21538065)]
private theorem cellsB1_s1_pok : checkPatchedBatch cfg winTbl cellsB1_s1 cellsB1_s1_pat = true := by decide +kernel
private def cellsB1_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s2_pok : checkPatchedBatch cfg winTbl cellsB1_s2 cellsB1_s2_pat = true := by decide +kernel
private def cellsB1_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s3_pok : checkPatchedBatch cfg winTbl cellsB1_s3 cellsB1_s3_pat = true := by decide +kernel
private def cellsB1_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s4_pok : checkPatchedBatch cfg winTbl cellsB1_s4 cellsB1_s4_pat = true := by decide +kernel
private def cellsB1_s5_pat : List (ℕ × ℕ × ℕ) := [(11,22,21407497)]
private theorem cellsB1_s5_pok : checkPatchedBatch cfg winTbl cellsB1_s5 cellsB1_s5_pat = true := by decide +kernel
private def cellsB2_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (11,28,21522934)]
private theorem cellsB2_s0_pok : checkPatchedBatch cfg winTbl cellsB2_s0 cellsB2_s0_pat = true := by decide +kernel
private def cellsB2_s1_pat : List (ℕ × ℕ × ℕ) := [(11,27,18281630), (12,24,18387934), (0,0,0)]
private theorem cellsB2_s1_pok : checkPatchedBatch cfg winTbl cellsB2_s1 cellsB2_s1_pat = true := by decide +kernel
private def cellsB2_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (13,25,24555327)]
private theorem cellsB2_s2_pok : checkPatchedBatch cfg winTbl cellsB2_s2 cellsB2_s2_pat = true := by decide +kernel
private def cellsB2_s3_pat : List (ℕ × ℕ × ℕ) := [(10,30,21135032), (14,25,21128233), (0,0,0)]
private theorem cellsB2_s3_pok : checkPatchedBatch cfg winTbl cellsB2_s3 cellsB2_s3_pat = true := by decide +kernel
private def cellsB2_s4_pat : List (ℕ × ℕ × ℕ) := [(11,28,21242843), (0,0,0), (14,25,21253681)]
private theorem cellsB2_s4_pok : checkPatchedBatch cfg winTbl cellsB2_s4 cellsB2_s4_pat = true := by decide +kernel
private def cellsB2_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB2_s5_pok : checkPatchedBatch cfg winTbl cellsB2_s5 cellsB2_s5_pat = true := by decide +kernel
private def cellsB3_s0_pat : List (ℕ × ℕ × ℕ) := [(12,31,21211946), (0,0,0), (9,27,24437508)]
private theorem cellsB3_s0_pok : checkPatchedBatch cfg winTbl cellsB3_s0 cellsB3_s0_pat = true := by decide +kernel
private def cellsB3_s1_pat : List (ℕ × ℕ × ℕ) := [(13,27,20962484), (13,24,20982800), (12,26,20998439)]
private theorem cellsB3_s1_pok : checkPatchedBatch cfg winTbl cellsB3_s1 cellsB3_s1_pat = true := by decide +kernel
private def cellsB3_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (13,22,21063168), (0,0,0)]
private theorem cellsB3_s2_pok : checkPatchedBatch cfg winTbl cellsB3_s2 cellsB3_s2_pat = true := by decide +kernel
private def cellsB3_s3_pat : List (ℕ × ℕ × ℕ) := [(12,27,21136984), (13,25,21037817), (0,0,0)]
private theorem cellsB3_s3_pok : checkPatchedBatch cfg winTbl cellsB3_s3 cellsB3_s3_pat = true := by decide +kernel
private def cellsB3_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (13,26,20923438), (0,0,0)]
private theorem cellsB3_s4_pok : checkPatchedBatch cfg winTbl cellsB3_s4 cellsB3_s4_pat = true := by decide +kernel
private def cellsB3_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB3_s5_pok : checkPatchedBatch cfg winTbl cellsB3_s5 cellsB3_s5_pat = true := by decide +kernel
private def cellsB4_s0_pat : List (ℕ × ℕ × ℕ) := [(11,26,20971832), (0,0,0), (10,30,20984173)]
private theorem cellsB4_s0_pok : checkPatchedBatch cfg winTbl cellsB4_s0 cellsB4_s0_pat = true := by decide +kernel
private def cellsB4_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,27,20986878), (12,27,20766076)]
private theorem cellsB4_s1_pok : checkPatchedBatch cfg winTbl cellsB4_s1 cellsB4_s1_pat = true := by decide +kernel
private def cellsB4_s2_pat : List (ℕ × ℕ × ℕ) := [(11,25,20849130), (0,0,0), (0,0,0)]
private theorem cellsB4_s2_pok : checkPatchedBatch cfg winTbl cellsB4_s2 cellsB4_s2_pat = true := by decide +kernel
private def cellsB4_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (13,22,20925876)]
private theorem cellsB4_s3_pok : checkPatchedBatch cfg winTbl cellsB4_s3 cellsB4_s3_pat = true := by decide +kernel
private def cellsB4_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (13,27,20800263)]
private theorem cellsB4_s4_pok : checkPatchedBatch cfg winTbl cellsB4_s4 cellsB4_s4_pat = true := by decide +kernel
private def cellsB4_s5_pat : List (ℕ × ℕ × ℕ) := [(12,22,23929217)]
private theorem cellsB4_s5_pok : checkPatchedBatch cfg winTbl cellsB4_s5 cellsB4_s5_pat = true := by decide +kernel
private def cellsB5_s0_pat : List (ℕ × ℕ × ℕ) := [(11,22,23979718), (11,21,23999436), (11,22,23923379)]
private theorem cellsB5_s0_pok : checkPatchedBatch cfg winTbl cellsB5_s0 cellsB5_s0_pat = true := by decide +kernel
private def cellsB5_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (10,24,23993601), (12,23,23895651)]
private theorem cellsB5_s1_pok : checkPatchedBatch cfg winTbl cellsB5_s1 cellsB5_s1_pat = true := by decide +kernel
private def cellsB5_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,27,26350192)]
private theorem cellsB5_s2_pok : checkPatchedBatch cfg winTbl cellsB5_s2 cellsB5_s2_pat = true := by decide +kernel
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1440 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1687 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1482 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s0 cellsB0_s0_pat 1440 1482 cellsB0_s0_ok cellsB0_s0_pok x hx hlo hs0
  have hlo : (1482 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1526 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s1 cellsB0_s1_pat 1482 1526 cellsB0_s1_ok cellsB0_s1_pok x hx hlo hs1
  have hlo : (1526 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1572 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s2 cellsB0_s2_pat 1526 1572 cellsB0_s2_ok cellsB0_s2_pok x hx hlo hs2
  have hlo : (1572 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1620 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s3 cellsB0_s3_pat 1572 1620 cellsB0_s3_ok cellsB0_s3_pok x hx hlo hs3
  have hlo : (1620 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1670 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s4 cellsB0_s4_pat 1620 1670 cellsB0_s4_ok cellsB0_s4_pok x hx hlo hs4
  have hlo : (1670 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB0_s5 cellsB0_s5_pat 1670 1687 cellsB0_s5_ok cellsB0_s5_pok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1687 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1952 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1738 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s0 cellsB1_s0_pat 1687 1738 cellsB1_s0_ok cellsB1_s0_pok x hx hlo hs0
  have hlo : (1738 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1784 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s1 cellsB1_s1_pat 1738 1784 cellsB1_s1_ok cellsB1_s1_pok x hx hlo hs1
  have hlo : (1784 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1832 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s2 cellsB1_s2_pat 1784 1832 cellsB1_s2_ok cellsB1_s2_pok x hx hlo hs2
  have hlo : (1832 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1882 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s3 cellsB1_s3_pat 1832 1882 cellsB1_s3_ok cellsB1_s3_pok x hx hlo hs3
  have hlo : (1882 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1934 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s4 cellsB1_s4_pat 1882 1934 cellsB1_s4_ok cellsB1_s4_pok x hx hlo hs4
  have hlo : (1934 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB1_s5 cellsB1_s5_pat 1934 1952 cellsB1_s5_ok cellsB1_s5_pok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1952 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (2260 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (2007 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s0 cellsB2_s0_pat 1952 2007 cellsB2_s0_ok cellsB2_s0_pok x hx hlo hs0
  have hlo : (2007 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (2064 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s1 cellsB2_s1_pat 2007 2064 cellsB2_s1_ok cellsB2_s1_pok x hx hlo hs1
  have hlo : (2064 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (2112 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s2 cellsB2_s2_pat 2064 2112 cellsB2_s2_ok cellsB2_s2_pok x hx hlo hs2
  have hlo : (2112 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (2174 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s3 cellsB2_s3_pat 2112 2174 cellsB2_s3_ok cellsB2_s3_pok x hx hlo hs3
  have hlo : (2174 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (2238 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s4 cellsB2_s4_pat 2174 2238 cellsB2_s4_ok cellsB2_s4_pok x hx hlo hs4
  have hlo : (2238 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB2_s5 cellsB2_s5_pat 2238 2260 cellsB2_s5_ok cellsB2_s5_pok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (2260 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (2639 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (2318 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s0 cellsB3_s0_pat 2260 2318 cellsB3_s0_ok cellsB3_s0_pok x hx hlo hs0
  have hlo : (2318 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (2388 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s1 cellsB3_s1_pat 2318 2388 cellsB3_s1_ok cellsB3_s1_pok x hx hlo hs1
  have hlo : (2388 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (2461 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s2 cellsB3_s2_pat 2388 2461 cellsB3_s2_ok cellsB3_s2_pok x hx hlo hs2
  have hlo : (2461 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (2532 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s3 cellsB3_s3_pat 2461 2532 cellsB3_s3_ok cellsB3_s3_pok x hx hlo hs3
  have hlo : (2532 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (2612 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s4 cellsB3_s4_pat 2532 2612 cellsB3_s4_ok cellsB3_s4_pok x hx hlo hs4
  have hlo : (2612 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB3_s5 cellsB3_s5_pat 2612 2639 cellsB3_s5_ok cellsB3_s5_pok x hx hlo hhi
private theorem batchB4_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (2639 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3130 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (2724 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s0 cellsB4_s0_pat 2639 2724 cellsB4_s0_ok cellsB4_s0_pok x hx hlo hs0
  have hlo : (2724 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (2812 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s1 cellsB4_s1_pat 2724 2812 cellsB4_s1_ok cellsB4_s1_pok x hx hlo hs1
  have hlo : (2812 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (2904 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s2 cellsB4_s2_pat 2812 2904 cellsB4_s2_ok cellsB4_s2_pok x hx hlo hs2
  have hlo : (2904 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (3001 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s3 cellsB4_s3_pat 2904 3001 cellsB4_s3_ok cellsB4_s3_pok x hx hlo hs3
  have hlo : (3001 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (3102 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s4 cellsB4_s4_pat 3001 3102 cellsB4_s4_ok cellsB4_s4_pok x hx hlo hs4
  have hlo : (3102 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB4_s5 cellsB4_s5_pat 3102 3130 cellsB4_s5_ok cellsB4_s5_pok x hx hlo hhi
private theorem batchB5_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3130 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3360 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (3215 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s0 cellsB5_s0_pat 3130 3215 cellsB5_s0_ok cellsB5_s0_pok x hx hlo hs0
  have hlo : (3215 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (3303 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB5_s1 cellsB5_s1_pat 3215 3303 cellsB5_s1_ok cellsB5_s1_pok x hx hlo hs1
  have hlo : (3303 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  exact checkPatchedBatch_sound H hreg hwin cellsB5_s2 cellsB5_s2_pat 3303 3360 cellsB5_s2_ok cellsB5_s2_pok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1440 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3360 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (1687 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (1687 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (1952 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (1952 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (2260 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (2260 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (2639 : ℝ) / 16
  · exact batchB3_counted H hreg hwin hx hlo h3
  have hlo : (2639 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  by_cases h4 : Real.log (x : ℝ) ≤ (3130 : ℝ) / 16
  · exact batchB4_counted H hreg hwin hx hlo h4
  have hlo : (3130 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h4).le
  exact batchB5_counted H hreg hwin hx hlo hhi
end PatchedRegime1

namespace PatchedRegime2
open MidRegime2
private def cellsB0_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (11,23,23904099), (0,0,0)]
private theorem cellsB0_s0_pok : checkPatchedBatch cfg winTbl cellsB0_s0 cellsB0_s0_pat = true := by decide +kernel
private def cellsB0_s1_pat : List (ℕ × ℕ × ℕ) := [(10,26,23890459), (0,0,0), (12,23,23872550)]
private theorem cellsB0_s1_pok : checkPatchedBatch cfg winTbl cellsB0_s1 cellsB0_s1_pat = true := by decide +kernel
private def cellsB0_s2_pat : List (ℕ × ℕ × ℕ) := [(12,23,23801106), (0,0,0), (11,26,23667627)]
private theorem cellsB0_s2_pok : checkPatchedBatch cfg winTbl cellsB0_s2 cellsB0_s2_pat = true := by decide +kernel
private def cellsB0_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (12,28,26361750)]
private theorem cellsB0_s3_pok : checkPatchedBatch cfg winTbl cellsB0_s3 cellsB0_s3_pat = true := by decide +kernel
private def cellsB0_s4_pat : List (ℕ × ℕ × ℕ) := [(10,24,23827207), (0,0,0), (0,0,0)]
private theorem cellsB0_s4_pok : checkPatchedBatch cfg winTbl cellsB0_s4 cellsB0_s4_pat = true := by decide +kernel
private def cellsB0_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB0_s5_pok : checkPatchedBatch cfg winTbl cellsB0_s5 cellsB0_s5_pat = true := by decide +kernel
private def cellsB1_s0_pat : List (ℕ × ℕ × ℕ) := [(11,28,23572302), (0,0,0), (0,0,0)]
private theorem cellsB1_s0_pok : checkPatchedBatch cfg winTbl cellsB1_s0 cellsB1_s0_pat = true := by decide +kernel
private def cellsB1_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,27,26273861), (12,27,26214915)]
private theorem cellsB1_s1_pok : checkPatchedBatch cfg winTbl cellsB1_s1 cellsB1_s1_pat = true := by decide +kernel
private def cellsB1_s2_pat : List (ℕ × ℕ × ℕ) := [(12,28,26237625), (0,0,0), (0,0,0)]
private theorem cellsB1_s2_pok : checkPatchedBatch cfg winTbl cellsB1_s2 cellsB1_s2_pat = true := by decide +kernel
private def cellsB1_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (13,23,26174266), (0,0,0)]
private theorem cellsB1_s3_pok : checkPatchedBatch cfg winTbl cellsB1_s3 cellsB1_s3_pat = true := by decide +kernel
private def cellsB1_s4_pat : List (ℕ × ℕ × ℕ) := [(12,30,23481135), (12,30,23517263), (13,23,26175792)]
private theorem cellsB1_s4_pok : checkPatchedBatch cfg winTbl cellsB1_s4 cellsB1_s4_pat = true := by decide +kernel
private def cellsB1_s5_pat : List (ℕ × ℕ × ℕ) := [(11,28,26030576)]
private theorem cellsB1_s5_pok : checkPatchedBatch cfg winTbl cellsB1_s5 cellsB1_s5_pat = true := by decide +kernel
private def cellsB2_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (12,30,23380873)]
private theorem cellsB2_s0_pok : checkPatchedBatch cfg winTbl cellsB2_s0 cellsB2_s0_pat = true := by decide +kernel
private def cellsB2_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (15,25,23453592), (12,30,23406675)]
private theorem cellsB2_s1_pok : checkPatchedBatch cfg winTbl cellsB2_s1 cellsB2_s1_pat = true := by decide +kernel
private def cellsB2_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (12,29,23340466)]
private theorem cellsB2_s2_pok : checkPatchedBatch cfg winTbl cellsB2_s2 cellsB2_s2_pat = true := by decide +kernel
private def cellsB2_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (13,26,23412737), (12,29,23379816)]
private theorem cellsB2_s3_pok : checkPatchedBatch cfg winTbl cellsB2_s3 cellsB2_s3_pat = true := by decide +kernel
private def cellsB2_s4_pat : List (ℕ × ℕ × ℕ) := [(12,29,23356279), (10,30,28663361), (12,29,23238321)]
private theorem cellsB2_s4_pok : checkPatchedBatch cfg winTbl cellsB2_s4 cellsB2_s4_pat = true := by decide +kernel
private def cellsB2_s5_pat : List (ℕ × ℕ × ℕ) := [(13,26,23303516)]
private theorem cellsB2_s5_pok : checkPatchedBatch cfg winTbl cellsB2_s5 cellsB2_s5_pat = true := by decide +kernel
private def cellsB3_s0_pat : List (ℕ × ℕ × ℕ) := [(14,24,23362723), (0,0,0), (12,29,23280649)]
private theorem cellsB3_s0_pok : checkPatchedBatch cfg winTbl cellsB3_s0 cellsB3_s0_pat = true := by decide +kernel
private def cellsB3_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (14,24,23289749)]
private theorem cellsB3_s1_pok : checkPatchedBatch cfg winTbl cellsB3_s1 cellsB3_s1_pat = true := by decide +kernel
private def cellsB3_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (13,27,23286673), (0,0,0)]
private theorem cellsB3_s2_pok : checkPatchedBatch cfg winTbl cellsB3_s2 cellsB3_s2_pat = true := by decide +kernel
private def cellsB3_s3_pat : List (ℕ × ℕ × ℕ) := [(11,30,25766388), (12,29,23187143), (11,27,23264129)]
private theorem cellsB3_s3_pok : checkPatchedBatch cfg winTbl cellsB3_s3 cellsB3_s3_pat = true := by decide +kernel
private def cellsB3_s4_pat : List (ℕ × ℕ × ℕ) := [(13,27,23201125), (12,29,23203528), (0,0,0)]
private theorem cellsB3_s4_pok : checkPatchedBatch cfg winTbl cellsB3_s4 cellsB3_s4_pat = true := by decide +kernel
private def cellsB3_s5_pat : List (ℕ × ℕ × ℕ) := [(13,27,23154630)]
private theorem cellsB3_s5_pok : checkPatchedBatch cfg winTbl cellsB3_s5 cellsB3_s5_pat = true := by decide +kernel
private def cellsB4_s0_pat : List (ℕ × ℕ × ℕ) := [(11,27,23206397), (12,28,23184830), (12,29,23152036)]
private theorem cellsB4_s0_pok : checkPatchedBatch cfg winTbl cellsB4_s0 cellsB4_s0_pat = true := by decide +kernel
private def cellsB4_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB4_s1_pok : checkPatchedBatch cfg winTbl cellsB4_s1 cellsB4_s1_pat = true := by decide +kernel
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3360 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3940 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (3457 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s0 cellsB0_s0_pat 3360 3457 cellsB0_s0_ok cellsB0_s0_pok x hx hlo hs0
  have hlo : (3457 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (3560 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s1 cellsB0_s1_pat 3457 3560 cellsB0_s1_ok cellsB0_s1_pok x hx hlo hs1
  have hlo : (3560 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (3667 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s2 cellsB0_s2_pat 3560 3667 cellsB0_s2_ok cellsB0_s2_pok x hx hlo hs2
  have hlo : (3667 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (3780 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s3 cellsB0_s3_pat 3667 3780 cellsB0_s3_ok cellsB0_s3_pok x hx hlo hs3
  have hlo : (3780 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (3899 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s4 cellsB0_s4_pat 3780 3899 cellsB0_s4_ok cellsB0_s4_pok x hx hlo hs4
  have hlo : (3899 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB0_s5 cellsB0_s5_pat 3899 3940 cellsB0_s5_ok cellsB0_s5_pok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3940 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (4727 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (4067 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s0 cellsB1_s0_pat 3940 4067 cellsB1_s0_ok cellsB1_s0_pok x hx hlo hs0
  have hlo : (4067 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (4202 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s1 cellsB1_s1_pat 4067 4202 cellsB1_s1_ok cellsB1_s1_pok x hx hlo hs1
  have hlo : (4202 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (4343 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s2 cellsB1_s2_pat 4202 4343 cellsB1_s2_ok cellsB1_s2_pok x hx hlo hs2
  have hlo : (4343 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (4493 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s3 cellsB1_s3_pat 4343 4493 cellsB1_s3_ok cellsB1_s3_pok x hx hlo hs3
  have hlo : (4493 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (4672 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s4 cellsB1_s4_pat 4493 4672 cellsB1_s4_ok cellsB1_s4_pok x hx hlo hs4
  have hlo : (4672 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB1_s5 cellsB1_s5_pat 4672 4727 cellsB1_s5_ok cellsB1_s5_pok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (4727 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (5931 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (4910 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s0 cellsB2_s0_pat 4727 4910 cellsB2_s0_ok cellsB2_s0_pok x hx hlo hs0
  have hlo : (4910 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (5129 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s1 cellsB2_s1_pat 4910 5129 cellsB2_s1_ok cellsB2_s1_pok x hx hlo hs1
  have hlo : (5129 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (5337 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s2 cellsB2_s2_pat 5129 5337 cellsB2_s2_ok cellsB2_s2_pok x hx hlo hs2
  have hlo : (5337 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (5586 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s3 cellsB2_s3_pat 5337 5586 cellsB2_s3_ok cellsB2_s3_pok x hx hlo hs3
  have hlo : (5586 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (5838 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s4 cellsB2_s4_pat 5586 5838 cellsB2_s4_ok cellsB2_s4_pok x hx hlo hs4
  have hlo : (5838 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB2_s5 cellsB2_s5_pat 5838 5931 cellsB2_s5_ok cellsB2_s5_pok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (5931 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (7735 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (6224 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s0 cellsB3_s0_pat 5931 6224 cellsB3_s0_ok cellsB3_s0_pok x hx hlo hs0
  have hlo : (6224 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (6522 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s1 cellsB3_s1_pat 6224 6522 cellsB3_s1_ok cellsB3_s1_pok x hx hlo hs1
  have hlo : (6522 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (6841 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s2 cellsB3_s2_pat 6522 6841 cellsB3_s2_ok cellsB3_s2_pok x hx hlo hs2
  have hlo : (6841 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (7204 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s3 cellsB3_s3_pat 6841 7204 cellsB3_s3_ok cellsB3_s3_pok x hx hlo hs3
  have hlo : (7204 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (7597 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s4 cellsB3_s4_pat 7204 7597 cellsB3_s4_ok cellsB3_s4_pok x hx hlo hs4
  have hlo : (7597 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB3_s5 cellsB3_s5_pat 7597 7735 cellsB3_s5_ok cellsB3_s5_pok x hx hlo hhi
private theorem batchB4_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (7735 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (8640 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (8170 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB4_s0 cellsB4_s0_pat 7735 8170 cellsB4_s0_ok cellsB4_s0_pok x hx hlo hs0
  have hlo : (8170 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  exact checkPatchedBatch_sound H hreg hwin cellsB4_s1 cellsB4_s1_pat 8170 8640 cellsB4_s1_ok cellsB4_s1_pok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3360 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (8640 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (3940 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (3940 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (4727 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (4727 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (5931 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (5931 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (7735 : ℝ) / 16
  · exact batchB3_counted H hreg hwin hx hlo h3
  have hlo : (7735 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  exact batchB4_counted H hreg hwin hx hlo hhi
end PatchedRegime2

namespace PatchedRegime3
open MidRegime3
private def cellsB0_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (11,27,23099454), (0,0,0)]
private theorem cellsB0_s0_pok : checkPatchedBatch cfg winTbl cellsB0_s0 cellsB0_s0_pat = true := by decide +kernel
private def cellsB0_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,28,23105193), (0,0,0)]
private theorem cellsB0_s1_pok : checkPatchedBatch cfg winTbl cellsB0_s1 cellsB0_s1_pat = true := by decide +kernel
private def cellsB0_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB0_s2_pok : checkPatchedBatch cfg winTbl cellsB0_s2 cellsB0_s2_pat = true := by decide +kernel
private def cellsB0_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (12,29,23007678), (0,0,0)]
private theorem cellsB0_s3_pok : checkPatchedBatch cfg winTbl cellsB0_s3 cellsB0_s3_pat = true := by decide +kernel
private def cellsB0_s4_pat : List (ℕ × ℕ × ℕ) := [(13,26,25572214), (11,27,23018696), (0,0,0)]
private theorem cellsB0_s4_pok : checkPatchedBatch cfg winTbl cellsB0_s4 cellsB0_s4_pat = true := by decide +kernel
private def cellsB0_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB0_s5_pok : checkPatchedBatch cfg winTbl cellsB0_s5 cellsB0_s5_pat = true := by decide +kernel
private def cellsB1_s0_pat : List (ℕ × ℕ × ℕ) := [(11,29,25448416), (11,30,25493325), (0,0,0)]
private theorem cellsB1_s0_pok : checkPatchedBatch cfg winTbl cellsB1_s0 cellsB1_s0_pat = true := by decide +kernel
private def cellsB1_s1_pat : List (ℕ × ℕ × ℕ) := [(12,29,22958846), (8,30,28266370), (9,25,28235694)]
private theorem cellsB1_s1_pok : checkPatchedBatch cfg winTbl cellsB1_s1 cellsB1_s1_pat = true := by decide +kernel
private def cellsB1_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s2_pok : checkPatchedBatch cfg winTbl cellsB1_s2 cellsB1_s2_pat = true := by decide +kernel
private def cellsB1_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (8,29,28214596), (0,0,0)]
private theorem cellsB1_s3_pok : checkPatchedBatch cfg winTbl cellsB1_s3 cellsB1_s3_pat = true := by decide +kernel
private def cellsB1_s4_pat : List (ℕ × ℕ × ℕ) := [(9,25,28149946), (0,0,0), (0,0,0)]
private theorem cellsB1_s4_pok : checkPatchedBatch cfg winTbl cellsB1_s4 cellsB1_s4_pat = true := by decide +kernel
private def cellsB1_s5_pat : List (ℕ × ℕ × ℕ) := [(9,30,28102428)]
private theorem cellsB1_s5_pok : checkPatchedBatch cfg winTbl cellsB1_s5 cellsB1_s5_pat = true := by decide +kernel
private def cellsB2_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s0_pok : checkPatchedBatch cfg winTbl cellsB2_s0 cellsB2_s0_pat = true := by decide +kernel
private def cellsB2_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s1_pok : checkPatchedBatch cfg winTbl cellsB2_s1 cellsB2_s1_pat = true := by decide +kernel
private def cellsB2_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (10,27,28039666)]
private theorem cellsB2_s2_pok : checkPatchedBatch cfg winTbl cellsB2_s2 cellsB2_s2_pat = true := by decide +kernel
private def cellsB2_s3_pat : List (ℕ × ℕ × ℕ) := [(12,25,28025296), (0,0,0), (0,0,0)]
private theorem cellsB2_s3_pok : checkPatchedBatch cfg winTbl cellsB2_s3 cellsB2_s3_pat = true := by decide +kernel
private def cellsB2_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s4_pok : checkPatchedBatch cfg winTbl cellsB2_s4 cellsB2_s4_pat = true := by decide +kernel
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (8640 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (11339 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (9070 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s0 cellsB0_s0_pat 8640 9070 cellsB0_s0_ok cellsB0_s0_pok x hx hlo hs0
  have hlo : (9070 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (9532 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s1 cellsB0_s1_pat 9070 9532 cellsB0_s1_ok cellsB0_s1_pok x hx hlo hs1
  have hlo : (9532 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (10027 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s2 cellsB0_s2_pat 9532 10027 cellsB0_s2_ok cellsB0_s2_pok x hx hlo hs2
  have hlo : (10027 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (10561 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s3 cellsB0_s3_pat 10027 10561 cellsB0_s3_ok cellsB0_s3_pok x hx hlo hs3
  have hlo : (10561 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (11137 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s4 cellsB0_s4_pat 10561 11137 cellsB0_s4_ok cellsB0_s4_pok x hx hlo hs4
  have hlo : (11137 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB0_s5 cellsB0_s5_pat 11137 11339 cellsB0_s5_ok cellsB0_s5_pok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (11339 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (14893 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (11976 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s0 cellsB1_s0_pat 11339 11976 cellsB1_s0_ok cellsB1_s0_pok x hx hlo hs0
  have hlo : (11976 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (12585 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s1 cellsB1_s1_pat 11976 12585 cellsB1_s1_ok cellsB1_s1_pok x hx hlo hs1
  have hlo : (12585 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (13281 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s2 cellsB1_s2_pat 12585 13281 cellsB1_s2_ok cellsB1_s2_pok x hx hlo hs2
  have hlo : (13281 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (13941 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s3 cellsB1_s3_pat 13281 13941 cellsB1_s3_ok cellsB1_s3_pok x hx hlo hs3
  have hlo : (13941 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (14647 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s4 cellsB1_s4_pat 13941 14647 cellsB1_s4_ok cellsB1_s4_pok x hx hlo hs4
  have hlo : (14647 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB1_s5 cellsB1_s5_pat 14647 14893 cellsB1_s5_ok cellsB1_s5_pok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (14893 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (19200 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (15667 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s0 cellsB2_s0_pat 14893 15667 cellsB2_s0_ok cellsB2_s0_pok x hx hlo hs0
  have hlo : (15667 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (16496 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s1 cellsB2_s1_pat 15667 16496 cellsB2_s1_ok cellsB2_s1_pok x hx hlo hs1
  have hlo : (16496 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (17384 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s2 cellsB2_s2_pat 16496 17384 cellsB2_s2_ok cellsB2_s2_pok x hx hlo hs2
  have hlo : (17384 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (18339 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s3 cellsB2_s3_pat 17384 18339 cellsB2_s3_ok cellsB2_s3_pok x hx hlo hs3
  have hlo : (18339 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  exact checkPatchedBatch_sound H hreg hwin cellsB2_s4 cellsB2_s4_pat 18339 19200 cellsB2_s4_ok cellsB2_s4_pok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (8640 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (19200 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (11339 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (11339 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (14893 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (14893 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  exact batchB2_counted H hreg hwin hx hlo hhi
end PatchedRegime3

namespace PatchedRegime4
open MidRegime4
private def cellsB0_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (11,30,27746469), (0,0,0)]
private theorem cellsB0_s0_pok : checkPatchedBatch cfg winTbl cellsB0_s0 cellsB0_s0_pat = true := by decide +kernel
private def cellsB0_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB0_s1_pok : checkPatchedBatch cfg winTbl cellsB0_s1 cellsB0_s1_pat = true := by decide +kernel
private def cellsB0_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB0_s2_pok : checkPatchedBatch cfg winTbl cellsB0_s2 cellsB0_s2_pat = true := by decide +kernel
private def cellsB0_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB0_s3_pok : checkPatchedBatch cfg winTbl cellsB0_s3 cellsB0_s3_pat = true := by decide +kernel
private def cellsB0_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (11,31,27637325), (0,0,0)]
private theorem cellsB0_s4_pok : checkPatchedBatch cfg winTbl cellsB0_s4 cellsB0_s4_pat = true := by decide +kernel
private def cellsB0_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB0_s5_pok : checkPatchedBatch cfg winTbl cellsB0_s5 cellsB0_s5_pat = true := by decide +kernel
private def cellsB1_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s0_pok : checkPatchedBatch cfg winTbl cellsB1_s0 cellsB1_s0_pat = true := by decide +kernel
private def cellsB1_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s1_pok : checkPatchedBatch cfg winTbl cellsB1_s1 cellsB1_s1_pat = true := by decide +kernel
private def cellsB1_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (11,22,27859733)]
private theorem cellsB1_s2_pok : checkPatchedBatch cfg winTbl cellsB1_s2 cellsB1_s2_pat = true := by decide +kernel
private def cellsB1_s3_pat : List (ℕ × ℕ × ℕ) := [(9,25,27854983), (9,25,27848726), (9,25,27815514)]
private theorem cellsB1_s3_pok : checkPatchedBatch cfg winTbl cellsB1_s3 cellsB1_s3_pat = true := by decide +kernel
private def cellsB1_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (10,28,27705804), (0,0,0)]
private theorem cellsB1_s4_pok : checkPatchedBatch cfg winTbl cellsB1_s4 cellsB1_s4_pat = true := by decide +kernel
private def cellsB1_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB1_s5_pok : checkPatchedBatch cfg winTbl cellsB1_s5 cellsB1_s5_pat = true := by decide +kernel
private def cellsB2_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s0_pok : checkPatchedBatch cfg winTbl cellsB2_s0 cellsB2_s0_pat = true := by decide +kernel
private def cellsB2_s1_pat : List (ℕ × ℕ × ℕ) := [(10,28,27692789), (0,0,0), (0,0,0)]
private theorem cellsB2_s1_pok : checkPatchedBatch cfg winTbl cellsB2_s1 cellsB2_s1_pat = true := by decide +kernel
private def cellsB2_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s2_pok : checkPatchedBatch cfg winTbl cellsB2_s2 cellsB2_s2_pat = true := by decide +kernel
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (19200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (24249 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (20014 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s0 cellsB0_s0_pat 19200 20014 cellsB0_s0_ok cellsB0_s0_pok x hx hlo hs0
  have hlo : (20014 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (20887 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s1 cellsB0_s1_pat 20014 20887 cellsB0_s1_ok cellsB0_s1_pok x hx hlo hs1
  have hlo : (20887 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (21774 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s2 cellsB0_s2_pat 20887 21774 cellsB0_s2_ok cellsB0_s2_pok x hx hlo hs2
  have hlo : (21774 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (22782 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s3 cellsB0_s3_pat 21774 22782 cellsB0_s3_ok cellsB0_s3_pok x hx hlo hs3
  have hlo : (22782 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (23868 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s4 cellsB0_s4_pat 22782 23868 cellsB0_s4_ok cellsB0_s4_pok x hx hlo hs4
  have hlo : (23868 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB0_s5 cellsB0_s5_pat 23868 24249 cellsB0_s5_ok cellsB0_s5_pok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (24249 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (30886 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (25384 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s0 cellsB1_s0_pat 24249 25384 cellsB1_s0_ok cellsB1_s0_pok x hx hlo hs0
  have hlo : (25384 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (26679 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s1 cellsB1_s1_pat 25384 26679 cellsB1_s1_ok cellsB1_s1_pok x hx hlo hs1
  have hlo : (26679 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (27843 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s2 cellsB1_s2_pat 26679 27843 cellsB1_s2_ok cellsB1_s2_pok x hx hlo hs2
  have hlo : (27843 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (29088 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s3 cellsB1_s3_pat 27843 29088 cellsB1_s3_ok cellsB1_s3_pok x hx hlo hs3
  have hlo : (29088 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (30421 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s4 cellsB1_s4_pat 29088 30421 cellsB1_s4_ok cellsB1_s4_pok x hx hlo hs4
  have hlo : (30421 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB1_s5 cellsB1_s5_pat 30421 30886 cellsB1_s5_ok cellsB1_s5_pok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (30886 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (35200 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (32349 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s0 cellsB2_s0_pat 30886 32349 cellsB2_s0_ok cellsB2_s0_pok x hx hlo hs0
  have hlo : (32349 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (33920 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s1 cellsB2_s1_pat 32349 33920 cellsB2_s1_ok cellsB2_s1_pok x hx hlo hs1
  have hlo : (33920 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  exact checkPatchedBatch_sound H hreg hwin cellsB2_s2 cellsB2_s2_pat 33920 35200 cellsB2_s2_ok cellsB2_s2_pok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (19200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (35200 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (24249 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (24249 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (30886 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (30886 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  exact batchB2_counted H hreg hwin hx hlo hhi
end PatchedRegime4

namespace PatchedRegime5
open MidRegime5
private def cellsB0_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB0_s0_pok : checkPatchedBatch cfg winTbl cellsB0_s0 cellsB0_s0_pat = true := by decide +kernel
private def cellsB0_s1_pat : List (ℕ × ℕ × ℕ) := [(13,30,24815678), (15,27,24849019), (8,36,27573294)]
private theorem cellsB0_s1_pok : checkPatchedBatch cfg winTbl cellsB0_s1 cellsB0_s1_pat = true := by decide +kernel
private def cellsB0_s2_pat : List (ℕ × ℕ × ℕ) := [(15,27,24842137), (15,27,24774728), (0,0,0)]
private theorem cellsB0_s2_pok : checkPatchedBatch cfg winTbl cellsB0_s2 cellsB0_s2_pat = true := by decide +kernel
private def cellsB0_s3_pat : List (ℕ × ℕ × ℕ) := [(10,39,27338826), (0,0,0), (13,30,24828579)]
private theorem cellsB0_s3_pok : checkPatchedBatch cfg winTbl cellsB0_s3 cellsB0_s3_pat = true := by decide +kernel
private def cellsB0_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB0_s4_pok : checkPatchedBatch cfg winTbl cellsB0_s4 cellsB0_s4_pat = true := by decide +kernel
private def cellsB0_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB0_s5_pok : checkPatchedBatch cfg winTbl cellsB0_s5 cellsB0_s5_pat = true := by decide +kernel
private def cellsB1_s0_pat : List (ℕ × ℕ × ℕ) := [(10,39,27314676), (0,0,0), (0,0,0)]
private theorem cellsB1_s0_pok : checkPatchedBatch cfg winTbl cellsB1_s0 cellsB1_s0_pat = true := by decide +kernel
private def cellsB1_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (10,39,27368746), (0,0,0)]
private theorem cellsB1_s1_pok : checkPatchedBatch cfg winTbl cellsB1_s1 cellsB1_s1_pat = true := by decide +kernel
private def cellsB1_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB1_s2_pok : checkPatchedBatch cfg winTbl cellsB1_s2 cellsB1_s2_pat = true := by decide +kernel
private def cellsB1_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (15,27,24762065), (0,0,0)]
private theorem cellsB1_s3_pok : checkPatchedBatch cfg winTbl cellsB1_s3 cellsB1_s3_pat = true := by decide +kernel
private def cellsB1_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (9,36,27497140)]
private theorem cellsB1_s4_pok : checkPatchedBatch cfg winTbl cellsB1_s4 cellsB1_s4_pat = true := by decide +kernel
private def cellsB1_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB1_s5_pok : checkPatchedBatch cfg winTbl cellsB1_s5 cellsB1_s5_pat = true := by decide +kernel
private def cellsB2_s0_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s0_pok : checkPatchedBatch cfg winTbl cellsB2_s0 cellsB2_s0_pat = true := by decide +kernel
private def cellsB2_s1_pat : List (ℕ × ℕ × ℕ) := [(11,32,27352648), (10,30,27386599), (0,0,0)]
private theorem cellsB2_s1_pok : checkPatchedBatch cfg winTbl cellsB2_s1 cellsB2_s1_pat = true := by decide +kernel
private def cellsB2_s2_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0)]
private theorem cellsB2_s2_pok : checkPatchedBatch cfg winTbl cellsB2_s2 cellsB2_s2_pat = true := by decide +kernel
private def cellsB2_s3_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (10,39,27282593), (0,0,0)]
private theorem cellsB2_s3_pok : checkPatchedBatch cfg winTbl cellsB2_s3 cellsB2_s3_pat = true := by decide +kernel
private def cellsB2_s4_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (10,39,27231488), (0,0,0)]
private theorem cellsB2_s4_pok : checkPatchedBatch cfg winTbl cellsB2_s4 cellsB2_s4_pat = true := by decide +kernel
private def cellsB2_s5_pat : List (ℕ × ℕ × ℕ) := [(0,0,0)]
private theorem cellsB2_s5_pok : checkPatchedBatch cfg winTbl cellsB2_s5 cellsB2_s5_pat = true := by decide +kernel
private def cellsB3_s0_pat : List (ℕ × ℕ × ℕ) := [(8,30,27341525), (0,0,0), (0,0,0)]
private theorem cellsB3_s0_pok : checkPatchedBatch cfg winTbl cellsB3_s0 cellsB3_s0_pat = true := by decide +kernel
private def cellsB3_s1_pat : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (10,30,27162573)]
private theorem cellsB3_s1_pok : checkPatchedBatch cfg winTbl cellsB3_s1 cellsB3_s1_pat = true := by decide +kernel
private def cellsB3_s2_pat : List (ℕ × ℕ × ℕ) := [(11,33,27079903), (0,0,0), (3,14,28000442)]
private theorem cellsB3_s2_pok : checkPatchedBatch cfg winTbl cellsB3_s2 cellsB3_s2_pat = true := by decide +kernel
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (35200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (42841 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (36375 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s0 cellsB0_s0_pat 35200 36375 cellsB0_s0_ok cellsB0_s0_pok x hx hlo hs0
  have hlo : (36375 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (37703 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s1 cellsB0_s1_pat 36375 37703 cellsB0_s1_ok cellsB0_s1_pok x hx hlo hs1
  have hlo : (37703 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (39207 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s2 cellsB0_s2_pat 37703 39207 cellsB0_s2_ok cellsB0_s2_pok x hx hlo hs2
  have hlo : (39207 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (40819 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s3 cellsB0_s3_pat 39207 40819 cellsB0_s3_ok cellsB0_s3_pok x hx hlo hs3
  have hlo : (40819 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (42345 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB0_s4 cellsB0_s4_pat 40819 42345 cellsB0_s4_ok cellsB0_s4_pok x hx hlo hs4
  have hlo : (42345 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB0_s5 cellsB0_s5_pat 42345 42841 cellsB0_s5_ok cellsB0_s5_pok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (42841 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (52584 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (44498 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s0 cellsB1_s0_pat 42841 44498 cellsB1_s0_ok cellsB1_s0_pok x hx hlo hs0
  have hlo : (44498 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (46148 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s1 cellsB1_s1_pat 44498 46148 cellsB1_s1_ok cellsB1_s1_pok x hx hlo hs1
  have hlo : (46148 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (47900 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s2 cellsB1_s2_pat 46148 47900 cellsB1_s2_ok cellsB1_s2_pok x hx hlo hs2
  have hlo : (47900 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (49897 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s3 cellsB1_s3_pat 47900 49897 cellsB1_s3_ok cellsB1_s3_pok x hx hlo hs3
  have hlo : (49897 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (51891 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB1_s4 cellsB1_s4_pat 49897 51891 cellsB1_s4_ok cellsB1_s4_pok x hx hlo hs4
  have hlo : (51891 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB1_s5 cellsB1_s5_pat 51891 52584 cellsB1_s5_ok cellsB1_s5_pok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (52584 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (66006 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (54754 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s0 cellsB2_s0_pat 52584 54754 cellsB2_s0_ok cellsB2_s0_pok x hx hlo hs0
  have hlo : (54754 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (57070 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s1 cellsB2_s1_pat 54754 57070 cellsB2_s1_ok cellsB2_s1_pok x hx hlo hs1
  have hlo : (57070 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (59543 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s2 cellsB2_s2_pat 57070 59543 cellsB2_s2_ok cellsB2_s2_pok x hx hlo hs2
  have hlo : (59543 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (62188 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s3 cellsB2_s3_pat 59543 62188 cellsB2_s3_ok cellsB2_s3_pok x hx hlo hs3
  have hlo : (62188 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (65018 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB2_s4 cellsB2_s4_pat 62188 65018 cellsB2_s4_ok cellsB2_s4_pok x hx hlo hs4
  have hlo : (65018 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkPatchedBatch_sound H hreg hwin cellsB2_s5 cellsB2_s5_pat 65018 66006 cellsB2_s5_ok cellsB2_s5_pok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (66006 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (73600 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (68758 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s0 cellsB3_s0_pat 66006 68758 cellsB3_s0_ok cellsB3_s0_pok x hx hlo hs0
  have hlo : (68758 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (71502 : ℝ) / 16
  · exact checkPatchedBatch_sound H hreg hwin cellsB3_s1 cellsB3_s1_pat 68758 71502 cellsB3_s1_ok cellsB3_s1_pok x hx hlo hs1
  have hlo : (71502 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  exact checkPatchedBatch_sound H hreg hwin cellsB3_s2 cellsB3_s2_pat 71502 73600 cellsB3_s2_ok cellsB3_s2_pok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (35200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (73600 : ℝ) / 16) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (42841 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (42841 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (52584 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (52584 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (66006 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (66006 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  exact batchB3_counted H hreg hwin hx hlo hhi
end PatchedRegime5

private theorem full_range_counted_11001 (H : ChenMidRange.GRH) {x : ℕ}
    (hx : 4 * 10 ^ 20 ≤ x) (hmax : Real.log (x : ℝ) ≤ 4600) :
    (11001 / 2500000 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hlo : (759 : ℝ) / 16 ≤ Real.log (x : ℝ) := ChenMidRange.log_lower hx
  have hhi : Real.log (x : ℝ) ≤ (73600 : ℝ) / 16 := by linarith
  by_cases h0 : Real.log (x : ℝ) ≤ (1440 : ℝ) / 16
  · exact PatchedRegime0.regime_counted H hx hlo h0
  have hlo1 : (1440 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (3360 : ℝ) / 16
  · exact PatchedRegime1.regime_counted H hx hlo1 h1
  have hlo2 : (3360 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (8640 : ℝ) / 16
  · exact PatchedRegime2.regime_counted H hx hlo2 h2
  have hlo3 : (8640 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (19200 : ℝ) / 16
  · exact PatchedRegime3.regime_counted H hx hlo3 h3
  have hlo4 : (19200 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  by_cases h4 : Real.log (x : ℝ) ≤ (35200 : ℝ) / 16
  · exact PatchedRegime4.regime_counted H hx hlo4 h4
  have hlo5 : (35200 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h4).le
  exact PatchedRegime5.regime_counted H hx hlo5 hhi


private theorem exp_1_div_16_lb : (1064494458917 : ℝ) / 1000000000000 ≤ Real.exp (1 / 16 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 / 16 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem exp_2_div_16_lb : (141643556633 : ℝ) / 125000000000 ≤ Real.exp (2 / 16 : ℝ) := by
  have h1 := exp_1_div_16_lb
  have hsq : ((1064494458917 : ℝ) / 1000000000000) * ((1064494458917 : ℝ) / 1000000000000) ≤ Real.exp (1 / 16 : ℝ) * Real.exp (1 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (1 / 16 : ℝ) + (1 / 16 : ℝ) = (2 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_4_div_16_lb : (1284025416681 : ℝ) / 1000000000000 ≤ Real.exp (4 / 16 : ℝ) := by
  have h1 := exp_2_div_16_lb
  have hsq : ((141643556633 : ℝ) / 125000000000) * ((141643556633 : ℝ) / 125000000000) ≤ Real.exp (2 / 16 : ℝ) * Real.exp (2 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (2 / 16 : ℝ) + (2 / 16 : ℝ) = (4 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_8_div_16_lb : (824360635341 : ℝ) / 500000000000 ≤ Real.exp (8 / 16 : ℝ) := by
  have h1 := exp_4_div_16_lb
  have hsq : ((1284025416681 : ℝ) / 1000000000000) * ((1284025416681 : ℝ) / 1000000000000) ≤ Real.exp (4 / 16 : ℝ) * Real.exp (4 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (4 / 16 : ℝ) + (4 / 16 : ℝ) = (8 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_16_div_16_lb : (2718281828399 : ℝ) / 1000000000000 ≤ Real.exp (16 / 16 : ℝ) := by
  have h1 := exp_8_div_16_lb
  have hsq : ((824360635341 : ℝ) / 500000000000) * ((824360635341 : ℝ) / 500000000000) ≤ Real.exp (8 / 16 : ℝ) * Real.exp (8 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (8 / 16 : ℝ) + (8 / 16 : ℝ) = (16 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_32_div_16_lb : (1847264024651 : ℝ) / 250000000000 ≤ Real.exp (32 / 16 : ℝ) := by
  have h1 := exp_16_div_16_lb
  have hsq : ((2718281828399 : ℝ) / 1000000000000) * ((2718281828399 : ℝ) / 1000000000000) ≤ Real.exp (16 / 16 : ℝ) * Real.exp (16 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (16 / 16 : ℝ) + (16 / 16 : ℝ) = (32 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_64_div_16_lb : (5459815002831 : ℝ) / 100000000000 ≤ Real.exp (64 / 16 : ℝ) := by
  have h1 := exp_32_div_16_lb
  have hsq : ((1847264024651 : ℝ) / 250000000000) * ((1847264024651 : ℝ) / 250000000000) ≤ Real.exp (32 / 16 : ℝ) * Real.exp (32 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (32 / 16 : ℝ) + (32 / 16 : ℝ) = (64 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_128_div_16_lb : (2980957986513 : ℝ) / 1000000000 ≤ Real.exp (128 / 16 : ℝ) := by
  have h1 := exp_64_div_16_lb
  have hsq : ((5459815002831 : ℝ) / 100000000000) * ((5459815002831 : ℝ) / 100000000000) ≤ Real.exp (64 / 16 : ℝ) * Real.exp (64 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (64 / 16 : ℝ) + (64 / 16 : ℝ) = (128 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_256_div_16_lb : (1777222103471 : ℝ) / 200000 ≤ Real.exp (256 / 16 : ℝ) := by
  have h1 := exp_128_div_16_lb
  have hsq : ((2980957986513 : ℝ) / 1000000000) * ((2980957986513 : ℝ) / 1000000000) ≤ Real.exp (128 / 16 : ℝ) * Real.exp (128 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (128 / 16 : ℝ) + (128 / 16 : ℝ) = (256 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_512_div_16_lb : (78962960126647 : ℝ) ≤ Real.exp (512 / 16 : ℝ) := by
  have h1 := exp_256_div_16_lb
  have hsq : ((1777222103471 : ℝ) / 200000) * ((1777222103471 : ℝ) / 200000) ≤ Real.exp (256 / 16 : ℝ) * Real.exp (256 / 16 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (256 / 16 : ℝ) + (256 / 16 : ℝ) = (512 / 16 : ℝ) by norm_num] at hsq
  exact le_trans (by norm_num) hsq

private theorem exp_759_div_16_lb : (3998015 * 10 ^ 14 : ℝ) ≤ Real.exp (759 / 16 : ℝ) := by
  have h512 := exp_512_div_16_lb
  have h640 : (235385266628235944 : ℝ) ≤ Real.exp (640 / 16 : ℝ) := by
    have hm := mul_le_mul h512 exp_128_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (512 / 16 : ℝ) + (128 / 16 : ℝ) = (640 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  have h704 : (12851600101822177204 : ℝ) ≤ Real.exp (704 / 16 : ℝ) := by
    have hm := mul_le_mul h640 exp_64_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (640 / 16 : ℝ) + (64 / 16 : ℝ) = (704 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  have h736 : (94961194109188945842 : ℝ) ≤ Real.exp (736 / 16 : ℝ) := by
    have hm := mul_le_mul h704 exp_32_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (704 / 16 : ℝ) + (32 / 16 : ℝ) = (736 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  have h752 : (258131288350078475750 : ℝ) ≤ Real.exp (752 / 16 : ℝ) := by
    have hm := mul_le_mul h736 exp_16_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (736 / 16 : ℝ) + (16 / 16 : ℝ) = (752 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  have h756 : (331447135082112875823 : ℝ) ≤ Real.exp (756 / 16 : ℝ) := by
    have hm := mul_le_mul h752 exp_4_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (752 / 16 : ℝ) + (4 / 16 : ℝ) = (756 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  have h758 : (375578808390790849855 : ℝ) ≤ Real.exp (758 / 16 : ℝ) := by
    have hm := mul_le_mul h756 exp_2_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (756 / 16 : ℝ) + (2 / 16 : ℝ) = (758 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  have h759 : (399801560418646525202 : ℝ) ≤ Real.exp (759 / 16 : ℝ) := by
    have hm := mul_le_mul h758 exp_1_div_16_lb (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, show (758 / 16 : ℝ) + (1 / 16 : ℝ) = (759 / 16 : ℝ) by norm_num] at hm
    exact le_trans (by norm_num) hm
  exact le_trans (by norm_num) h759

private theorem log_N0_le : Real.log ((4 * 10 ^ 20 : ℕ) : ℝ) ≤ (760 : ℝ) / 16 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hm := mul_le_mul exp_759_div_16_lb exp_1_div_16_lb (by norm_num) (Real.exp_pos _).le
  rw [← Real.exp_add, show (759 / 16 : ℝ) + (1 / 16 : ℝ) = (760 / 16 : ℝ) by norm_num] at hm
  exact le_trans (by norm_num) hm


private theorem margin_3_100_from_nat {lo16 volLB12 ordLB8 swUB8 : ℕ}
    (hlt : swUB8 < ordLB8)
    (hnat : 9 * 16 * S12 * S8 ≤ 200 * lo16 * volLB12 * (ordLB8 - swUB8)) :
    3 * (3 / 100 : ℝ) ≤
      2 * ((lo16 : ℝ) / 16) * ((volLB12 : ℝ) / (S12 : ℝ)) *
        ((ordLB8 : ℝ) / (S8 : ℝ) - (swUB8 : ℝ) / (S8 : ℝ)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hdiff : (ordLB8 : ℝ) / (S8 : ℝ) - (swUB8 : ℝ) / (S8 : ℝ) =
      ((ordLB8 - swUB8 : ℕ) : ℝ) / (S8 : ℝ) := by
    rw [← sub_div, Nat.cast_sub hlt.le]
  rw [hdiff]
  have hR : ((9 * 16 * S12 * S8 : ℕ) : ℝ) ≤
      ((200 * lo16 * volLB12 * (ordLB8 - swUB8) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 100 * 16 * (S12 : ℝ) * (S8 : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hR hpos.le
  refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
  · push_cast; field_simp [hS12.ne', hS8.ne']; ring
  · push_cast; field_simp [hS12.ne', hS8.ne']; ring

private theorem counted_N0_lower (H : ChenMidRange.GRH) :
    (5318 * 10 ^ 12 : ℝ) ≤ ((counted (4 * 10 ^ 20)).card : ℝ) := by
  have hok := checkN0Refined_ok
  unfold checkN0Refined at hok
  cases hlist : MidRegime0.cellsB0_s0 with
  | nil => rw [hlist] at hok; dsimp only at hok; exact False.elim (Bool.false_ne_true hok)
  | cons mc rest =>
    rw [hlist] at hok
    dsimp only at hok
    set ord' : OrdCellCert := { mc.ord with qBands := refineBands (refineBands mc.ord.qBands),
                                            sqBands := refineBands mc.ord.sqBands,
                                            ordLB8 := 15463225 }
    set sw' : SwCellCert := { mc.sw with nQ := 40, nP := 120, swUB8 := 14872317 }
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hgeo, hsnChk⟩, hordOk⟩, hswOk⟩ := hok
    cases hsn : lookupSnap? MidRegime0.cfg ord'.jzOrd with
    | none => rw [hsn] at hsnChk; dsimp only at hsnChk; exact False.elim (Bool.false_ne_true hsnChk)
    | some sn =>
      rw [hsn] at hsnChk
      simp only [decide_eq_true_eq] at hsnChk
      have hreg := MidRegime0.snaps_valid H
      have hwin := MidRegime0.win_valid
      obtain ⟨hsn_m, hsn_jz⟩ := lookupSnap_mem hsn
      have hvO := hreg.2 sn hsn_m; rw [hsn_jz] at hvO
      have hloN0 : (ord'.lo16 : ℝ) / 16 ≤ Real.log ((4 * 10 ^ 20 : ℕ) : ℝ) := by
        rw [hgeo.1]; exact ChenMidRange.log_lower le_rfl
      have hhiN0 : Real.log ((4 * 10 ^ 20 : ℕ) : ℝ) ≤ (ord'.hi16 : ℝ) / 16 := by
        rw [hgeo.2.1]; exact log_N0_le
      have hord := checkOrdCellNat_sound H hreg hordOk le_rfl hloN0 hhiN0
      have hsw := checkSwCellNat_sound H hreg hwin hswOk le_rfl (hgeo.2.2.1 ▸ hloN0) (hgeo.2.2.2.1 ▸ hhiN0)
      rw [← hgeo.2.2.2.1, ← hgeo.2.2.2.2.1, ← hgeo.2.2.2.2.2.1] at hsw
      have hcap := hcap_from_log le_rfl hhiN0 hgeo.2.2.2.2.2.2.1
      have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
      have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
      have hlt : sw'.swUB8 < ord'.ordLB8 := hgeo.2.2.2.2.2.2.2
      have hdiff_nn : 0 ≤ (ord'.ordLB8 : ℝ) / (S8 : ℝ) - (sw'.swUB8 : ℝ) / (S8 : ℝ) := by
        rw [← sub_div]
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt.le)) hS8.le
      have hmargin := margin_3_100_from_nat hlt hsnChk.2
      have hmain := mid_cell_counted_ratio (c := (3 / 100 : ℝ)) le_rfl hloN0 hhiN0 hcap hvO.1
        (div_pos (by exact_mod_cast hsnChk.1) hS12) hord hsw hmargin hdiff_nn
      have hlog_pos : 0 < Real.log ((4 * 10 ^ 20 : ℕ) : ℝ) :=
        lt_of_lt_of_le (by norm_num) (ChenMidRange.log_lower (x := 4 * 10 ^ 20) le_rfl)
      have hsq_le : (Real.log ((4 * 10 ^ 20 : ℕ) : ℝ)) ^ 2 ≤ ((760 : ℝ) / 16) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le log_N0_le 2
      have hstep : (5318 * 10 ^ 12 : ℝ) ≤
          (3 / 100 : ℝ) * ((4 * 10 ^ 20 : ℕ) : ℝ) / (Real.log ((4 * 10 ^ 20 : ℕ) : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
        have hnum : (5318 * 10 ^ 12 : ℝ) * ((760 : ℝ) / 16) ^ 2 ≤
            (3 / 100 : ℝ) * ((4 * 10 ^ 20 : ℕ) : ℝ) := by norm_num
        nlinarith only [hnum, hsq_le]
      exact hstep.trans hmain

private theorem gm_err_bound {t : ℝ} (ht1 : 100 ≤ t) (ht2 : t ≤ (4 * 10 ^ 20 : ℝ)) :
    Real.sqrt t * ((Real.log t) ^ 2 / (8 * Real.pi) + Real.log (3 : ℝ) * Real.log t / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (3 : ℝ)) ≤ 4 * 10 ^ 12 := by
  have htpos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog_le : Real.log t ≤ 760 / 16 := by
    have := Real.log_le_log htpos ht2
    exact this.trans (by convert log_N0_le using 2; norm_num)
  have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : Real.sqrt t ≤ 2 * 10 ^ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have ht1' : (Real.log t) ^ 2 / (8 * Real.pi) ≤ (760 / 16 : ℝ) ^ 2 / 24 := by
    have h1 : (Real.log t) ^ 2 ≤ (760 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    have h2 : (24 : ℝ) ≤ 8 * Real.pi := by linarith
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2)
  have ht2' : Real.log (3 : ℝ) * Real.log t / (2 * Real.pi) ≤ 2 * (760 / 16 : ℝ) / 6 := by
    have h1 : Real.log (3 : ℝ) * Real.log t ≤ 2 * (760 / 16 : ℝ) :=
      mul_le_mul hlog3_le hlog_le hlog_nn (by norm_num)
    have h2 : (6 : ℝ) ≤ 2 * Real.pi := by linarith
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2)
  have hbr : (Real.log t) ^ 2 / (8 * Real.pi) + Real.log (3 : ℝ) * Real.log t / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (3 : ℝ) ≤ 200 := by
    linarith
  have hbr_nn : 0 ≤ (Real.log t) ^ 2 / (8 * Real.pi) + Real.log (3 : ℝ) * Real.log t / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (3 : ℝ) := by positivity
  calc Real.sqrt t * _
      ≤ (2 * 10 ^ 10) * 200 := mul_le_mul hsqrt hbr hbr_nn (by norm_num)
    _ = 4 * 10 ^ 12 := by norm_num

private theorem psi_diff_mod3 (H : ChenMidRange.GRH) {n : ℕ}
    (hn1 : 100 ≤ (n : ℝ)) (hn2 : n ≤ 4 * 10 ^ 20) (a : ℕ) (ha : Nat.Coprime a 3) :
    (∑ m ∈ (Finset.Icc 1 (4 * 10 ^ 20)).filter (fun m => Nat.ModEq 3 m a),
        ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.ModEq 3 m a),
        ArithmeticFunction.vonMangoldt m) ≤
      (((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12 := by
  have hN0_gm := Conjectures.Goldbach.GmUnsmoothPsiAp H ((4 * 10 ^ 20 : ℕ) : ℝ) 3 a
    (by norm_num) le_rfl ha
  have hn_gm := Conjectures.Goldbach.GmUnsmoothPsiAp H (n : ℝ) 3 a hn1 le_rfl ha
  rw [Nat.floor_natCast] at hN0_gm hn_gm
  have htot : (Nat.totient 3 : ℝ) = 2 := by
    rw [show Nat.totient 3 = 2 by decide]; norm_num
  rw [htot] at hN0_gm hn_gm
  have hE1 := gm_err_bound (t := ((4 * 10 ^ 20 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  have hE2 := gm_err_bound (t := (n : ℝ)) hn1 (by exact_mod_cast hn2)
  have h1 := (abs_le.mp hN0_gm).2
  have h2 := (abs_le.mp hn_gm).1
  linarith

private theorem sliver_counted (H : ChenMidRange.GRH) {x : ℝ}
    (hxpos : 0 < x) (hlo : (759 / 16 : ℝ) ≤ Real.log x) (hxlt : x < (4 * 10 ^ 20 : ℝ)) :
    (11 / 2500 : ℝ) * x / (Real.log x) ^ 2 < ((counted ⌊x⌋₊).card : ℝ) := by
  set N0 : ℕ := 4 * 10 ^ 20
  set n : ℕ := ⌊x⌋₊
  have hexp : Real.exp (759 / 16 : ℝ) ≤ x := (Real.le_log_iff_exp_le hxpos).mp hlo
  have hx_lb : (3998015 * 10 ^ 14 : ℝ) ≤ x := exp_759_div_16_lb.trans hexp
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hx_lt_ns : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN0_cast : (N0 : ℝ) = 4 * 10 ^ 20 := by norm_num [N0]
  have hn_le_N0 : n ≤ N0 := by
    have : (n : ℝ) ≤ (N0 : ℝ) := by linarith
    exact_mod_cast this
  have hn_ge_100 : (100 : ℝ) ≤ (n : ℝ) := by linarith
  have hdiff_le : ((N0 : ℝ) - (n : ℝ)) ≤ 1986 * 10 ^ 14 := by
    linarith
  have hsub : counted n ⊆ counted N0 := by
    intro p hp
    simp only [counted, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.add_le_add_right hn_le_N0 1), hp.2⟩
  set S := counted N0 \ counted n
  have hcard_eq : (counted N0).card = (counted n).card + S.card := by
    rw [add_comm]; exact (Finset.card_sdiff_add_card_eq_card hsub).symm
  set S1 := S.filter (fun p => Nat.ModEq 3 p 1)
  set S2 := S.filter (fun p => Nat.ModEq 3 p 2)
  have hS_sub : S ⊆ S1 ∪ S2 := by
    intro p hp
    have hpN0 : p ∈ counted N0 := (Finset.mem_sdiff.mp hp).1
    have hpn : p ∉ counted n := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpN0).2.1
    have hp_gt_n : n < p := by
      by_contra hle
      push Not at hle
      apply hpn
      simp only [counted, Finset.mem_filter, Finset.mem_range] at hpN0 ⊢
      exact ⟨Nat.lt_succ_of_le hle, hpN0.2⟩
    have hp_ge_4 : 4 ≤ p := by
      have : (4 : ℝ) ≤ (p : ℝ) := by
        have : (n : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_n
        linarith
      exact_mod_cast this
    have hp_ne3 : p ≠ 3 := by omega
    have hndiv : ¬ 3 ∣ p := by
      intro hd
      rcases hp_prime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hmod_ne0 : Nat.mod p 3 ≠ 0 := by
      intro h0
      exact hndiv (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : Nat.mod p 3 < 3 := Nat.mod_lt p (by decide)
    rw [Finset.mem_union]
    by_cases hm1 : Nat.mod p 3 = 1
    · left; exact Finset.mem_filter.mpr ⟨hp, hm1⟩
    · right
      have hm2 : Nat.mod p 3 = 2 := by omega
      exact Finset.mem_filter.mpr ⟨hp, hm2⟩
  have hsum_lb : (759 / 16 : ℝ) * (S.card : ℝ) ≤ ∑ p ∈ S, ArithmeticFunction.vonMangoldt p := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpN0 : p ∈ counted N0 := (Finset.mem_sdiff.mp hp).1
    have hpn : p ∉ counted n := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpN0).2.1
    have hp_gt_n : n < p := by
      by_contra hle
      push Not at hle
      apply hpn
      simp only [counted, Finset.mem_filter, Finset.mem_range] at hpN0 ⊢
      exact ⟨Nat.lt_succ_of_le hle, hpN0.2⟩
    have hx_lt_p : x < (p : ℝ) := by
      have : (n + 1 : ℕ) ≤ p := hp_gt_n
      have : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    exact hlo.trans (Real.log_le_log hxpos hx_lt_p.le)
  have hdisj : Disjoint S1 S2 := by
    refine Finset.disjoint_filter.mpr fun p _ hm1 hm2 => ?_
    change Nat.mod p 3 = Nat.mod 1 3 at hm1
    change Nat.mod p 3 = Nat.mod 2 3 at hm2
    exact absurd (hm1.symm.trans hm2) (by decide)
  have hS_le_union : ∑ p ∈ S, ArithmeticFunction.vonMangoldt p ≤
      (∑ p ∈ S1, ArithmeticFunction.vonMangoldt p) + (∑ p ∈ S2, ArithmeticFunction.vonMangoldt p) := by
    have h1 : ∑ p ∈ S, ArithmeticFunction.vonMangoldt p ≤
        ∑ p ∈ S1 ∪ S2, ArithmeticFunction.vonMangoldt p :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rwa [Finset.sum_union hdisj] at h1
  have hSa_le : ∀ a : ℕ,
      ∑ p ∈ S.filter (fun p => Nat.ModEq 3 p a), ArithmeticFunction.vonMangoldt p ≤
      (∑ m ∈ (Finset.Icc 1 N0).filter (fun m => Nat.ModEq 3 m a), ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.ModEq 3 m a), ArithmeticFunction.vonMangoldt m) := by
    intro a
    set A := (Finset.Icc 1 N0).filter (fun m => Nat.ModEq 3 m a)
    set B := (Finset.Icc 1 n).filter (fun m => Nat.ModEq 3 m a)
    have hBA : B ⊆ A := by
      intro m hm
      simp only [A, B, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1, hm.1.2.trans hn_le_N0⟩, hm.2⟩
    have hSa_sub : S.filter (fun p => Nat.ModEq 3 p a) ⊆ A \ B := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpMod := (Finset.mem_filter.mp hp).2
      have hpN0 := (Finset.mem_sdiff.mp hpS).1
      have hpn := (Finset.mem_sdiff.mp hpS).2
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpN0).2.1
      have hp_le_N0 : p ≤ N0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpN0).1)
      have hp_gt_n : n < p := by
        by_contra hle
        push Not at hle
        apply hpn
        simp only [counted, Finset.mem_filter, Finset.mem_range] at hpN0 ⊢
        exact ⟨Nat.lt_succ_of_le hle, hpN0.2⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hp_le_N0⟩, hpMod⟩, ?_⟩
      intro hmem
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      omega
    have hs1 : ∑ p ∈ S.filter (fun p => Nat.ModEq 3 p a), ArithmeticFunction.vonMangoldt p ≤
        ∑ m ∈ A \ B, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_le_sum_of_subset_of_nonneg hSa_sub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hs2 : (∑ m ∈ A \ B, ArithmeticFunction.vonMangoldt m) + (∑ m ∈ B, ArithmeticFunction.vonMangoldt m) =
        ∑ m ∈ A, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_sdiff hBA
    linarith
  have hp1 := psi_diff_mod3 H hn_ge_100 hn_le_N0 1 (by decide)
  have hp2 := psi_diff_mod3 H hn_ge_100 hn_le_N0 2 (by decide)
  have h1 : ∑ p ∈ S1, ArithmeticFunction.vonMangoldt p ≤
      (((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12 :=
    (hSa_le 1).trans hp1
  have h2 : ∑ p ∈ S2, ArithmeticFunction.vonMangoldt p ≤
      (((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12 :=
    (hSa_le 2).trans hp2
  have hS_bound : (759 / 16 : ℝ) * (S.card : ℝ) ≤ 199 * 10 ^ 15 := by
    have h3 : (759 / 16 : ℝ) * (S.card : ℝ) ≤
        ((((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12) +
        ((((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12) :=
      hsum_lb.trans (hS_le_union.trans (add_le_add h1 h2))
    have h4 : ((((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12) +
        ((((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) / 2 + 8 * 10 ^ 12) =
        (((4 * 10 ^ 20 : ℕ) : ℝ) - (n : ℝ)) + 16 * 10 ^ 12 := by ring
    have h5 : ((4 * 10 ^ 20 : ℕ) : ℝ) = (4 * 10 ^ 20 : ℝ) := by norm_num
    rw [h4, h5] at h3
    linarith only [h3, hx_lb, hx_lt_ns]
  have hS_card : (S.card : ℝ) ≤ 4200 * 10 ^ 12 := by linarith
  have hN0_lb := counted_N0_lower H
  have hn_card : (1118 * 10 ^ 12 : ℝ) ≤ ((counted n).card : ℝ) := by
    have hc : ((counted N0).card : ℝ) = ((counted n).card : ℝ) + (S.card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  have hlhs_lt : (11 / 2500 : ℝ) * x / (Real.log x) ^ 2 < 1118 * 10 ^ 12 := by
    have hlog_pos : 0 < Real.log x := by linarith
    rw [div_lt_iff₀ (sq_pos_of_pos hlog_pos)]
    have hsq : (759 / 16 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlo 2
    nlinarith only [hxlt, hsq]
  exact hlhs_lt.trans_le hn_card

end ChenMiddle482CellsGrhAux

theorem Conjectures.TwinPrimes.ChenMiddle482CellsGrh : (by
  classical
  exact
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ x : ℝ, (759 / 16 : ℝ) ≤ Real.log x → Real.log x < 4600 →
      (11 / 2500 : ℝ) * x / (Real.log x) ^ 2 <
        (((Finset.range (⌊x⌋₊ + 1)).filter fun p : ℕ =>
          p.Prime ∧ 2 < p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) := by
  classical
  intro hGRH x hlo hhi
  have hfilter :
      (Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ =>
        p.Prime ∧ 2 < p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2) =
      ChenMidRange.counted ⌊x⌋₊ := by
    ext p
    simp only [ChenMidRange.counted, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hp, _, hsq, hlen⟩
      exact ⟨hr, hp, hsq, hlen⟩
    · rintro ⟨hr, hp, hsq, hlen⟩
      refine ⟨hr, hp, ?_, hsq, hlen⟩
      by_contra hle
      have hp2 : p = 2 := by have := hp.two_le; omega
      rw [hp2] at hsq
      have hu : IsUnit (2 : ℕ) := hsq 2 (by norm_num)
      exact absurd (Nat.isUnit_iff.mp hu) (by decide)
  rw [hfilter]
  by_cases hx0 : x ≤ 0
  · by_cases hxeq : x = 0
    · subst hxeq; norm_num at hlo
    · have hxneg : x < 0 := lt_of_le_of_ne hx0 hxeq
      have hlog_pos : 0 < Real.log x := by linarith
      have hlhs_neg : (11 / 2500 : ℝ) * x / (Real.log x) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hxneg) (sq_pos_of_pos hlog_pos)
      exact hlhs_neg.trans_le (Nat.cast_nonneg _)
  have hxpos : 0 < x := lt_of_not_ge hx0
  by_cases hsmall : ⌊x⌋₊ < 4 * 10 ^ 20
  · have hxlt : x < (4 * 10 ^ 20 : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ + 1 : ℕ) ≤ 4 * 10 ^ 20 := hsmall
      have h3 : (⌊x⌋₊ : ℝ) + 1 ≤ (4 * 10 ^ 20 : ℝ) := by exact_mod_cast h2
      linarith
    exact ChenMiddle482CellsGrhAux.sliver_counted hGRH hxpos hlo hxlt
  · have hn_ge : 4 * 10 ^ 20 ≤ ⌊x⌋₊ := le_of_not_gt hsmall
    have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
      have : (4 * 10 ^ 20 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn_ge
      linarith
    have hn_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hlog_n_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le_x
    have hlog_n_max : Real.log (⌊x⌋₊ : ℝ) ≤ 4600 := hlog_n_le.trans hhi.le
    have hmain := ChenMiddle482CellsGrhAux.full_range_counted_11001 hGRH hn_ge hlog_n_max
    have hlog_n_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := by
      have := ChenMidRange.log_lower hn_ge; linarith
    have hlog_x_pos : 0 < Real.log x := hlog_n_pos.trans_le hlog_n_le
    have hnum_lt : (11 / 2500 : ℝ) * x < (11001 / 2500000 : ℝ) * (⌊x⌋₊ : ℝ) := by
      have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hn_big : (4 * 10 ^ 20 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn_ge
      linarith
    have hsq_le : (Real.log (⌊x⌋₊ : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlog_n_pos.le hlog_n_le 2
    have hstep1 : (11 / 2500 : ℝ) * x / (Real.log x) ^ 2 <
        (11001 / 2500000 : ℝ) * (⌊x⌋₊ : ℝ) / (Real.log x) ^ 2 :=
      div_lt_div_of_pos_right hnum_lt (sq_pos_of_pos hlog_x_pos)
    have hstep2 : (11001 / 2500000 : ℝ) * (⌊x⌋₊ : ℝ) / (Real.log x) ^ 2 ≤
        (11001 / 2500000 : ℝ) * (⌊x⌋₊ : ℝ) / (Real.log (⌊x⌋₊ : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlog_n_pos) hsq_le
    exact (hstep1.trans_le hstep2).trans_le hmain

