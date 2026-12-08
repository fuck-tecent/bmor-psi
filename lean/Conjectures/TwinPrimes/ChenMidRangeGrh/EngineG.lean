import Conjectures.TwinPrimes.ChenMidRangeGrh.EngineF

namespace MidZoneSwCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto SwitchedLinearCheckProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneSwCell MidZoneNatLib MidZoneStreamCheck MidZoneOrdCheck
open scoped Classical
theorem checkMidCellNat_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {mc : MidCellCert} (hchk : checkMidCellNat cfg winTbl mc = true)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (mc.ord.lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (mc.ord.hi16 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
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
        obtain ⟨hsn_m, hsn_jz⟩ := lookupSnap_mem hsn
        have hvO := hreg.2 snOrd hsn_m; rw [hsn_jz] at hvO
        have hord := checkOrdCellNat_sound H hreg hchk.1 hx hlo hhi
        have hsw := checkSwCellNat_sound H hreg hwin hchk.2 hx (h1.1 ▸ hlo) (h1.2.1 ▸ hhi)
        rw [← h1.2.1, ← h1.2.2.1, ← h1.2.2.2.1] at hsw
        have hcap : x + 2 < (CellSpec.cut kz16 + 1) * (CellSpec.cut mc.ord.ky16 + 1) ^ 3 := by
          have hx_le : (x : ℝ) ≤ Real.exp ((mc.ord.hi16 : ℝ) / 16) :=
            (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < x by omega))).mp hhi
          have hzgt : Real.exp ((kz16 : ℝ) / 16) < ((CellSpec.cut kz16 + 1 : ℕ) : ℝ) := by
            unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
          have hygt : Real.exp ((mc.ord.ky16 : ℝ) / 16) < ((CellSpec.cut mc.ord.ky16 + 1 : ℕ) : ℝ) := by
            unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
          have hprod : Real.exp (((kz16 + 3 * mc.ord.ky16 : ℕ) : ℝ) / 16) <
              (((CellSpec.cut kz16 + 1) * (CellSpec.cut mc.ord.ky16 + 1) ^ 3 : ℕ) : ℝ) := by
            have heq : Real.exp (((kz16 + 3 * mc.ord.ky16 : ℕ) : ℝ) / 16) =
                Real.exp ((kz16 : ℝ) / 16) * (Real.exp ((mc.ord.ky16 : ℝ) / 16)) ^ 3 := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
              rw [Nat.cast_add, Nat.cast_mul]; norm_num; ring
            rw [heq]; conv_rhs => rw [Nat.cast_mul, Nat.cast_pow]
            exact mul_lt_mul hzgt (pow_le_pow_left₀ (Real.exp_pos _).le hygt.le 3) (by positivity) (by positivity)
          have he16 : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
          have hstep_e : Real.exp ((mc.ord.hi16 : ℝ) / 16) * (1 + 1 / 16) ≤ Real.exp (((kz16 + 3 * mc.ord.ky16 : ℕ) : ℝ) / 16) := by
            refine (mul_le_mul_of_nonneg_left he16 (Real.exp_pos _).le).trans ?_
            rw [← Real.exp_add]
            have hcapR : ((mc.ord.hi16 + 1 : ℕ) : ℝ) ≤ ((kz16 + 3 * mc.ord.ky16 : ℕ) : ℝ) := by exact_mod_cast h1.2.2.2.2.1
            rw [Nat.cast_add, Nat.cast_one] at hcapR
            exact Real.exp_le_exp.mpr (by linarith)
          have hxbig : (4 * 10 ^ 20 : ℝ) ≤ Real.exp ((mc.ord.hi16 : ℝ) / 16) := (by exact_mod_cast hx : (4 * 10 ^ 20 : ℝ) ≤ (x : ℝ)).trans hx_le
          have hx_step : (x : ℝ) + 2 ≤ Real.exp ((mc.ord.hi16 : ℝ) / 16) * (1 + 1 / 16) := by linarith
          have hltR : ((x + 2 : ℕ) : ℝ) < (((CellSpec.cut kz16 + 1) * (CellSpec.cut mc.ord.ky16 + 1) ^ 3 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_ofNat]; linarith
          exact_mod_cast hltR
        have hdiff : (mc.ord.ordLB8 : ℝ) / (S8 : ℝ) - (mc.sw.swUB8 : ℝ) / (S8 : ℝ) =
            ((mc.ord.ordLB8 - mc.sw.swUB8 : ℕ) : ℝ) / (S8 : ℝ) := by
          rw [← sub_div, Nat.cast_sub h1.2.2.2.2.2.le]
        have hmargin : (3 : ℝ) ≤ 500 * ((mc.ord.lo16 : ℝ) / 16) * ((snOrd.volLB12 : ℝ) / (S12 : ℝ)) *
            ((mc.ord.ordLB8 : ℝ) / (S8 : ℝ) - (mc.sw.swUB8 : ℝ) / (S8 : ℝ)) := by
          rw [hdiff]
          have hR : ((3 * 16 * S12 * S8 : ℕ) : ℝ) ≤ ((500 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8) : ℕ) : ℝ) := by
            exact_mod_cast h2.2
          have hpos : (0 : ℝ) < 16 * (S12 : ℝ) * (S8 : ℝ) := by positivity
          have hdiv := div_le_div_of_nonneg_right hR hpos.le
          refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
          · push_cast; field_simp [hS12.ne', hS8.ne']; norm_num
          · push_cast; field_simp [hS12.ne', hS8.ne']
        exact mid_cell_counted hx hlo hhi hcap hvO.1 (div_pos (by exact_mod_cast h2.1) hS12)
          hord hsw hmargin (by rw [hdiff]; positivity)
      · rw [show (!(decide (0 < snOrd.volLB12 ∧
            3 * 16 * S12 * S8 ≤ 500 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8)))) = true by
            rw [decide_eq_false h2]; rfl, ite_eq_left rfl] at hchk; simp at hchk
  · rw [show (!(decide (mc.ord.lo16 = mc.sw.lo16 ∧ mc.ord.hi16 = mc.sw.hi16 ∧
        mc.ord.jzOrd = mc.sw.jzOrd ∧ mc.ord.ky16 = mc.sw.ky16 ∧
        mc.ord.hi16 + 1 ≤ kz16 + 3 * mc.ord.ky16 ∧ mc.sw.swUB8 < mc.ord.ordLB8))) = true by
        rw [decide_eq_false h1]; rfl, ite_eq_left rfl] at hchk; simp at hchk
theorem checkMidCellBatch_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    {winTbl : WinTree} (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid) :
    ∀ (cells : List MidCellCert) (loStart16 hiEnd16 : ℕ),
      checkMidCellBatch cfg winTbl loStart16 hiEnd16 cells = true →
      ∀ x : ℕ, 4 * 10 ^ 20 ≤ x →
        (loStart16 : ℝ) / 16 ≤ Real.log (x : ℝ) → Real.log (x : ℝ) ≤ (hiEnd16 : ℝ) / 16 →
        (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  intro cells
  induction cells with
  | nil =>
    intro lo16 hi16 h
    simp [checkMidCellBatch] at h
  | cons mc rest ih =>
    intro lo16 hi16 h x hx hlo hhi
    cases rest with
    | nil =>
      unfold checkMidCellBatch at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hhi_mc : Real.log (x : ℝ) ≤ (mc.ord.hi16 : ℝ) / 16 :=
        hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.1.2) (by norm_num))
      exact checkMidCellNat_sound H hreg hwin h.2 hx (h.1.1 ▸ hlo) hhi_mc
    | cons nxt rest2 =>
      unfold checkMidCellBatch at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hle : Real.log (x : ℝ) ≤ (mc.ord.hi16 : ℝ) / 16
      · exact checkMidCellNat_sound H hreg hwin h.1.2 hx (h.1.1 ▸ hlo) hle
      · exact ih mc.ord.hi16 hi16 h.2 x hx (not_le.mp hle).le hhi
end MidZoneSwCheck
