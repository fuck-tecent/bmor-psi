import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA.Numerics.BuchstabGridProof

open MeasureTheory intervalIntegral Set

private def checkPhiInit (i : Nat) : Bool :=
  PhiLoTab.getD i 0 ≤ cLoNat && cHiNat ≤ PhiHiTab.getD i 0

private def checkphiInitZero (i : Nat) : Bool :=
  phiLoTab.getD i 0 == 0 && phiHiTab.getD i 0 == 0

private def checkphiLog (i : Nat) : Bool :=
  phiLoTab.getD i 0 ≤ (cLoNat * logAnyLo (i - gridM) gridM) / scaleS &&
  ceilDiv (cHiNat * logAnyHi (i - gridM) gridM) scaleS ≤ phiHiTab.getD i 0

private def checkPhiStep (i : Nat) : Bool :=
  PhiLoTab.getD (i + 1) 0 ≤ PhiLoTab.getD i 0 + (phiLoTab.getD (i - gridM) 0) / (i - gridM) &&
  PhiHiTab.getD i 0 + ceilDiv (phiHiTab.getD (i + 1 - gridM) 0) (i + 1 - gridM) ≤ PhiHiTab.getD (i + 1) 0

private def checkphiStep (i : Nat) : Bool :=
  phiLoTab.getD (i + 1) 0 ≤ phiLoTab.getD i 0 + (PhiLoTab.getD (i + 1 - gridM) 0) / (i + 1 - gridM) &&
  phiHiTab.getD i 0 + ceilDiv (PhiHiTab.getD (i - gridM) 0) (i - gridM) ≤ phiHiTab.getD (i + 1) 0

private def checkWInit1 (i : Nat) : Bool :=
  WLoTab.getD i 0 ≤ scaleS && scaleS ≤ WHiTab.getD i 0

private def checkWLog (i : Nat) : Bool :=
  WLoTab.getD i 0 ≤ scaleS + logAnyLo (i - gridM) gridM &&
  scaleS + logAnyHi (i - gridM) gridM ≤ WHiTab.getD i 0

private def checkWStep (i : Nat) : Bool :=
  WLoTab.getD (i + 1) 0 ≤ WLoTab.getD i 0 + wCellLoNat (i - gridM) / gridM &&
  WHiTab.getD i 0 + ceilDiv (wCellHiNat (i - gridM)) gridM ≤ WHiTab.getD (i + 1) 0

private def checkW8Tail (i : Nat) : Bool :=
  561053000000 ≤ wCellLoNat i && wCellHiNat i ≤ 561867000000

private def checkF9Tail : Bool :=
  999852000000 ≤ (PhiLoTab.getD gridN 0 * gridM) / gridN &&
  ceilDiv (PhiHiTab.getD gridN 0 * gridM) gridN ≤ 1000148000000 &&
  999882000000 ≤ (phiLoTab.getD gridN 0 * gridM) / gridN &&
  ceilDiv (phiHiTab.getD gridN 0 * gridM) gridN ≤ 1000118000000

private theorem v_PhiInit_00 :
    (List.range 100).all (fun k => checkPhiInit (1 + k)) = true := by decide
private theorem v_PhiInit_01 :
    (List.range 100).all (fun k => checkPhiInit (101 + k)) = true := by decide
private theorem v_PhiInit_02 :
    (List.range 100).all (fun k => checkPhiInit (201 + k)) = true := by decide
private theorem v_PhiInit_03 :
    (List.range 100).all (fun k => checkPhiInit (301 + k)) = true := by decide
private theorem v_PhiInit_04 :
    (List.range 100).all (fun k => checkPhiInit (401 + k)) = true := by decide
private theorem v_PhiInit_05 :
    (List.range 100).all (fun k => checkPhiInit (501 + k)) = true := by decide
private theorem v_PhiInit_06 :
    (List.range 100).all (fun k => checkPhiInit (601 + k)) = true := by decide
private theorem v_PhiInit_07 :
    (List.range 100).all (fun k => checkPhiInit (701 + k)) = true := by decide
private theorem v_PhiInit_08 :
    (List.range 100).all (fun k => checkPhiInit (801 + k)) = true := by decide
private theorem v_PhiInit_09 :
    (List.range 100).all (fun k => checkPhiInit (901 + k)) = true := by decide
private theorem v_PhiInit_10 :
    (List.range 100).all (fun k => checkPhiInit (1001 + k)) = true := by decide
private theorem v_PhiInit_11 :
    (List.range 100).all (fun k => checkPhiInit (1101 + k)) = true := by decide
private theorem v_PhiInit_12 :
    (List.range 100).all (fun k => checkPhiInit (1201 + k)) = true := by decide
private theorem v_PhiInit_13 :
    (List.range 100).all (fun k => checkPhiInit (1301 + k)) = true := by decide
private theorem v_PhiInit_14 :
    (List.range 100).all (fun k => checkPhiInit (1401 + k)) = true := by decide
private theorem v_PhiInit : ∀ k, k < 1500 → checkPhiInit (1 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_PhiInit_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 1 + (k - 0) = 1 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_PhiInit_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 101 + (k - 100) = 1 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_PhiInit_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 201 + (k - 200) = 1 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_PhiInit_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 301 + (k - 300) = 1 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_PhiInit_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 401 + (k - 400) = 1 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_PhiInit_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 501 + (k - 500) = 1 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_PhiInit_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 601 + (k - 600) = 1 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_PhiInit_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 701 + (k - 700) = 1 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_PhiInit_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 801 + (k - 800) = 1 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_PhiInit_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 901 + (k - 900) = 1 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_PhiInit_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 1001 + (k - 1000) = 1 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_PhiInit_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 1101 + (k - 1100) = 1 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1300
                          · have hchk := List.all_eq_true.mp v_PhiInit_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 1201 + (k - 1200) = 1 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · by_cases h13 : k < 1400
                            · have hchk := List.all_eq_true.mp v_PhiInit_13 (k - 1300) (List.mem_range.mpr (by omega))
                              have hidx : 1301 + (k - 1300) = 1 + k := by omega
                              rw [hidx] at hchk
                              exact hchk
                            · by_cases h14 : k < 1500
                              · have hchk := List.all_eq_true.mp v_PhiInit_14 (k - 1400) (List.mem_range.mpr (by omega))
                                have hidx : 1401 + (k - 1400) = 1 + k := by omega
                                rw [hidx] at hchk
                                exact hchk
                              · omega

private theorem v_phiZero_00 :
    (List.range 100).all (fun k => checkphiInitZero (0 + k)) = true := by decide
private theorem v_phiZero_01 :
    (List.range 100).all (fun k => checkphiInitZero (100 + k)) = true := by decide
private theorem v_phiZero_02 :
    (List.range 100).all (fun k => checkphiInitZero (200 + k)) = true := by decide
private theorem v_phiZero_03 :
    (List.range 100).all (fun k => checkphiInitZero (300 + k)) = true := by decide
private theorem v_phiZero_04 :
    (List.range 100).all (fun k => checkphiInitZero (400 + k)) = true := by decide
private theorem v_phiZero_05 :
    (List.range 100).all (fun k => checkphiInitZero (500 + k)) = true := by decide
private theorem v_phiZero_06 :
    (List.range 100).all (fun k => checkphiInitZero (600 + k)) = true := by decide
private theorem v_phiZero_07 :
    (List.range 100).all (fun k => checkphiInitZero (700 + k)) = true := by decide
private theorem v_phiZero_08 :
    (List.range 100).all (fun k => checkphiInitZero (800 + k)) = true := by decide
private theorem v_phiZero_09 :
    (List.range 100).all (fun k => checkphiInitZero (900 + k)) = true := by decide
private theorem v_phiZero_10 :
    (List.range 1).all (fun k => checkphiInitZero (1000 + k)) = true := by decide
private theorem v_phiZero : ∀ k, k < 1001 → checkphiInitZero k = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_phiZero_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 0 + (k - 0) = k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_phiZero_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 100 + (k - 100) = k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_phiZero_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 200 + (k - 200) = k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_phiZero_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 300 + (k - 300) = k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_phiZero_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 400 + (k - 400) = k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_phiZero_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 500 + (k - 500) = k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_phiZero_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 600 + (k - 600) = k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_phiZero_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 700 + (k - 700) = k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_phiZero_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 800 + (k - 800) = k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_phiZero_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 900 + (k - 900) = k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1001
                      · have hchk := List.all_eq_true.mp v_phiZero_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 1000 + (k - 1000) = k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · omega

private theorem v_phiLog1_00 :
    (List.range 100).all (fun k => checkphiLog (1001 + k)) = true := by decide
private theorem v_phiLog1_01 :
    (List.range 100).all (fun k => checkphiLog (1101 + k)) = true := by decide
private theorem v_phiLog1_02 :
    (List.range 100).all (fun k => checkphiLog (1201 + k)) = true := by decide
private theorem v_phiLog1_03 :
    (List.range 100).all (fun k => checkphiLog (1301 + k)) = true := by decide
private theorem v_phiLog1_04 :
    (List.range 100).all (fun k => checkphiLog (1401 + k)) = true := by decide
private theorem v_phiLog1 : ∀ k, k < 500 → checkphiLog (1001 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_phiLog1_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 1001 + (k - 0) = 1001 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_phiLog1_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 1101 + (k - 100) = 1001 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_phiLog1_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 1201 + (k - 200) = 1001 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_phiLog1_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 1301 + (k - 300) = 1001 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_phiLog1_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 1401 + (k - 400) = 1001 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · omega

private theorem v_phiLog2_00 :
    (List.range 100).all (fun k => checkphiLog (1501 + k)) = true := by decide
private theorem v_phiLog2_01 :
    (List.range 100).all (fun k => checkphiLog (1601 + k)) = true := by decide
private theorem v_phiLog2_02 :
    (List.range 100).all (fun k => checkphiLog (1701 + k)) = true := by decide
private theorem v_phiLog2_03 :
    (List.range 100).all (fun k => checkphiLog (1801 + k)) = true := by decide
private theorem v_phiLog2_04 :
    (List.range 100).all (fun k => checkphiLog (1901 + k)) = true := by decide
private theorem v_phiLog2 : ∀ k, k < 500 → checkphiLog (1501 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_phiLog2_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 1501 + (k - 0) = 1501 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_phiLog2_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 1601 + (k - 100) = 1501 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_phiLog2_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 1701 + (k - 200) = 1501 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_phiLog2_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 1801 + (k - 300) = 1501 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_phiLog2_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 1901 + (k - 400) = 1501 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · omega

private theorem v_PhiStep1_00 :
    (List.range 100).all (fun k => checkPhiStep (1500 + k)) = true := by decide
private theorem v_PhiStep1_01 :
    (List.range 100).all (fun k => checkPhiStep (1600 + k)) = true := by decide
private theorem v_PhiStep1_02 :
    (List.range 100).all (fun k => checkPhiStep (1700 + k)) = true := by decide
private theorem v_PhiStep1_03 :
    (List.range 100).all (fun k => checkPhiStep (1800 + k)) = true := by decide
private theorem v_PhiStep1_04 :
    (List.range 100).all (fun k => checkPhiStep (1900 + k)) = true := by decide
private theorem v_PhiStep1_05 :
    (List.range 100).all (fun k => checkPhiStep (2000 + k)) = true := by decide
private theorem v_PhiStep1_06 :
    (List.range 100).all (fun k => checkPhiStep (2100 + k)) = true := by decide
private theorem v_PhiStep1_07 :
    (List.range 100).all (fun k => checkPhiStep (2200 + k)) = true := by decide
private theorem v_PhiStep1_08 :
    (List.range 100).all (fun k => checkPhiStep (2300 + k)) = true := by decide
private theorem v_PhiStep1_09 :
    (List.range 100).all (fun k => checkPhiStep (2400 + k)) = true := by decide
private theorem v_PhiStep1_10 :
    (List.range 100).all (fun k => checkPhiStep (2500 + k)) = true := by decide
private theorem v_PhiStep1_11 :
    (List.range 100).all (fun k => checkPhiStep (2600 + k)) = true := by decide
private theorem v_PhiStep1_12 :
    (List.range 100).all (fun k => checkPhiStep (2700 + k)) = true := by decide
private theorem v_PhiStep1_13 :
    (List.range 100).all (fun k => checkPhiStep (2800 + k)) = true := by decide
private theorem v_PhiStep1_14 :
    (List.range 100).all (fun k => checkPhiStep (2900 + k)) = true := by decide
private theorem v_PhiStep1 : ∀ k, k < 1500 → checkPhiStep (1500 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_PhiStep1_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 1500 + (k - 0) = 1500 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_PhiStep1_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 1600 + (k - 100) = 1500 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_PhiStep1_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 1700 + (k - 200) = 1500 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_PhiStep1_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 1800 + (k - 300) = 1500 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_PhiStep1_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 1900 + (k - 400) = 1500 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_PhiStep1_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 2000 + (k - 500) = 1500 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_PhiStep1_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 2100 + (k - 600) = 1500 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_PhiStep1_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 2200 + (k - 700) = 1500 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_PhiStep1_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 2300 + (k - 800) = 1500 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_PhiStep1_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 2400 + (k - 900) = 1500 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_PhiStep1_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 2500 + (k - 1000) = 1500 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_PhiStep1_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 2600 + (k - 1100) = 1500 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1300
                          · have hchk := List.all_eq_true.mp v_PhiStep1_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 2700 + (k - 1200) = 1500 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · by_cases h13 : k < 1400
                            · have hchk := List.all_eq_true.mp v_PhiStep1_13 (k - 1300) (List.mem_range.mpr (by omega))
                              have hidx : 2800 + (k - 1300) = 1500 + k := by omega
                              rw [hidx] at hchk
                              exact hchk
                            · by_cases h14 : k < 1500
                              · have hchk := List.all_eq_true.mp v_PhiStep1_14 (k - 1400) (List.mem_range.mpr (by omega))
                                have hidx : 2900 + (k - 1400) = 1500 + k := by omega
                                rw [hidx] at hchk
                                exact hchk
                              · omega

private theorem v_PhiStep2_00 :
    (List.range 100).all (fun k => checkPhiStep (3000 + k)) = true := by decide
private theorem v_PhiStep2_01 :
    (List.range 100).all (fun k => checkPhiStep (3100 + k)) = true := by decide
private theorem v_PhiStep2_02 :
    (List.range 100).all (fun k => checkPhiStep (3200 + k)) = true := by decide
private theorem v_PhiStep2_03 :
    (List.range 100).all (fun k => checkPhiStep (3300 + k)) = true := by decide
private theorem v_PhiStep2_04 :
    (List.range 100).all (fun k => checkPhiStep (3400 + k)) = true := by decide
private theorem v_PhiStep2_05 :
    (List.range 100).all (fun k => checkPhiStep (3500 + k)) = true := by decide
private theorem v_PhiStep2_06 :
    (List.range 100).all (fun k => checkPhiStep (3600 + k)) = true := by decide
private theorem v_PhiStep2_07 :
    (List.range 100).all (fun k => checkPhiStep (3700 + k)) = true := by decide
private theorem v_PhiStep2_08 :
    (List.range 100).all (fun k => checkPhiStep (3800 + k)) = true := by decide
private theorem v_PhiStep2_09 :
    (List.range 100).all (fun k => checkPhiStep (3900 + k)) = true := by decide
private theorem v_PhiStep2_10 :
    (List.range 100).all (fun k => checkPhiStep (4000 + k)) = true := by decide
private theorem v_PhiStep2_11 :
    (List.range 100).all (fun k => checkPhiStep (4100 + k)) = true := by decide
private theorem v_PhiStep2_12 :
    (List.range 100).all (fun k => checkPhiStep (4200 + k)) = true := by decide
private theorem v_PhiStep2_13 :
    (List.range 100).all (fun k => checkPhiStep (4300 + k)) = true := by decide
private theorem v_PhiStep2_14 :
    (List.range 100).all (fun k => checkPhiStep (4400 + k)) = true := by decide
private theorem v_PhiStep2 : ∀ k, k < 1500 → checkPhiStep (3000 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_PhiStep2_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 3000 + (k - 0) = 3000 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_PhiStep2_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 3100 + (k - 100) = 3000 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_PhiStep2_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 3200 + (k - 200) = 3000 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_PhiStep2_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 3300 + (k - 300) = 3000 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_PhiStep2_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 3400 + (k - 400) = 3000 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_PhiStep2_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 3500 + (k - 500) = 3000 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_PhiStep2_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 3600 + (k - 600) = 3000 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_PhiStep2_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 3700 + (k - 700) = 3000 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_PhiStep2_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 3800 + (k - 800) = 3000 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_PhiStep2_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 3900 + (k - 900) = 3000 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_PhiStep2_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 4000 + (k - 1000) = 3000 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_PhiStep2_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 4100 + (k - 1100) = 3000 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1300
                          · have hchk := List.all_eq_true.mp v_PhiStep2_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 4200 + (k - 1200) = 3000 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · by_cases h13 : k < 1400
                            · have hchk := List.all_eq_true.mp v_PhiStep2_13 (k - 1300) (List.mem_range.mpr (by omega))
                              have hidx : 4300 + (k - 1300) = 3000 + k := by omega
                              rw [hidx] at hchk
                              exact hchk
                            · by_cases h14 : k < 1500
                              · have hchk := List.all_eq_true.mp v_PhiStep2_14 (k - 1400) (List.mem_range.mpr (by omega))
                                have hidx : 4400 + (k - 1400) = 3000 + k := by omega
                                rw [hidx] at hchk
                                exact hchk
                              · omega

private theorem v_phiStep1_00 :
    (List.range 100).all (fun k => checkphiStep (2000 + k)) = true := by decide
private theorem v_phiStep1_01 :
    (List.range 100).all (fun k => checkphiStep (2100 + k)) = true := by decide
private theorem v_phiStep1_02 :
    (List.range 100).all (fun k => checkphiStep (2200 + k)) = true := by decide
private theorem v_phiStep1_03 :
    (List.range 100).all (fun k => checkphiStep (2300 + k)) = true := by decide
private theorem v_phiStep1_04 :
    (List.range 100).all (fun k => checkphiStep (2400 + k)) = true := by decide
private theorem v_phiStep1_05 :
    (List.range 100).all (fun k => checkphiStep (2500 + k)) = true := by decide
private theorem v_phiStep1_06 :
    (List.range 100).all (fun k => checkphiStep (2600 + k)) = true := by decide
private theorem v_phiStep1_07 :
    (List.range 100).all (fun k => checkphiStep (2700 + k)) = true := by decide
private theorem v_phiStep1_08 :
    (List.range 100).all (fun k => checkphiStep (2800 + k)) = true := by decide
private theorem v_phiStep1_09 :
    (List.range 100).all (fun k => checkphiStep (2900 + k)) = true := by decide
private theorem v_phiStep1_10 :
    (List.range 100).all (fun k => checkphiStep (3000 + k)) = true := by decide
private theorem v_phiStep1_11 :
    (List.range 100).all (fun k => checkphiStep (3100 + k)) = true := by decide
private theorem v_phiStep1_12 :
    (List.range 50).all (fun k => checkphiStep (3200 + k)) = true := by decide
private theorem v_phiStep1 : ∀ k, k < 1250 → checkphiStep (2000 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_phiStep1_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 2000 + (k - 0) = 2000 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_phiStep1_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 2100 + (k - 100) = 2000 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_phiStep1_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 2200 + (k - 200) = 2000 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_phiStep1_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 2300 + (k - 300) = 2000 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_phiStep1_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 2400 + (k - 400) = 2000 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_phiStep1_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 2500 + (k - 500) = 2000 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_phiStep1_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 2600 + (k - 600) = 2000 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_phiStep1_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 2700 + (k - 700) = 2000 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_phiStep1_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 2800 + (k - 800) = 2000 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_phiStep1_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 2900 + (k - 900) = 2000 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_phiStep1_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 3000 + (k - 1000) = 2000 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_phiStep1_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 3100 + (k - 1100) = 2000 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1250
                          · have hchk := List.all_eq_true.mp v_phiStep1_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 3200 + (k - 1200) = 2000 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · omega

private theorem v_phiStep2_00 :
    (List.range 100).all (fun k => checkphiStep (3250 + k)) = true := by decide
private theorem v_phiStep2_01 :
    (List.range 100).all (fun k => checkphiStep (3350 + k)) = true := by decide
private theorem v_phiStep2_02 :
    (List.range 100).all (fun k => checkphiStep (3450 + k)) = true := by decide
private theorem v_phiStep2_03 :
    (List.range 100).all (fun k => checkphiStep (3550 + k)) = true := by decide
private theorem v_phiStep2_04 :
    (List.range 100).all (fun k => checkphiStep (3650 + k)) = true := by decide
private theorem v_phiStep2_05 :
    (List.range 100).all (fun k => checkphiStep (3750 + k)) = true := by decide
private theorem v_phiStep2_06 :
    (List.range 100).all (fun k => checkphiStep (3850 + k)) = true := by decide
private theorem v_phiStep2_07 :
    (List.range 100).all (fun k => checkphiStep (3950 + k)) = true := by decide
private theorem v_phiStep2_08 :
    (List.range 100).all (fun k => checkphiStep (4050 + k)) = true := by decide
private theorem v_phiStep2_09 :
    (List.range 100).all (fun k => checkphiStep (4150 + k)) = true := by decide
private theorem v_phiStep2_10 :
    (List.range 100).all (fun k => checkphiStep (4250 + k)) = true := by decide
private theorem v_phiStep2_11 :
    (List.range 100).all (fun k => checkphiStep (4350 + k)) = true := by decide
private theorem v_phiStep2_12 :
    (List.range 50).all (fun k => checkphiStep (4450 + k)) = true := by decide
private theorem v_phiStep2 : ∀ k, k < 1250 → checkphiStep (3250 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_phiStep2_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 3250 + (k - 0) = 3250 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_phiStep2_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 3350 + (k - 100) = 3250 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_phiStep2_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 3450 + (k - 200) = 3250 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_phiStep2_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 3550 + (k - 300) = 3250 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_phiStep2_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 3650 + (k - 400) = 3250 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_phiStep2_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 3750 + (k - 500) = 3250 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_phiStep2_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 3850 + (k - 600) = 3250 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_phiStep2_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 3950 + (k - 700) = 3250 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_phiStep2_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 4050 + (k - 800) = 3250 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_phiStep2_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 4150 + (k - 900) = 3250 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_phiStep2_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 4250 + (k - 1000) = 3250 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_phiStep2_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 4350 + (k - 1100) = 3250 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1250
                          · have hchk := List.all_eq_true.mp v_phiStep2_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 4450 + (k - 1200) = 3250 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · omega

private theorem v_WInit1_00 :
    (List.range 100).all (fun k => checkWInit1 (500 + k)) = true := by decide
private theorem v_WInit1_01 :
    (List.range 100).all (fun k => checkWInit1 (600 + k)) = true := by decide
private theorem v_WInit1_02 :
    (List.range 100).all (fun k => checkWInit1 (700 + k)) = true := by decide
private theorem v_WInit1_03 :
    (List.range 100).all (fun k => checkWInit1 (800 + k)) = true := by decide
private theorem v_WInit1_04 :
    (List.range 100).all (fun k => checkWInit1 (900 + k)) = true := by decide
private theorem v_WInit1_05 :
    (List.range 1).all (fun k => checkWInit1 (1000 + k)) = true := by decide
private theorem v_WInit1 : ∀ k, k < 501 → checkWInit1 (500 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_WInit1_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 500 + (k - 0) = 500 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_WInit1_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 600 + (k - 100) = 500 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_WInit1_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 700 + (k - 200) = 500 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_WInit1_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 800 + (k - 300) = 500 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_WInit1_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 900 + (k - 400) = 500 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 501
            · have hchk := List.all_eq_true.mp v_WInit1_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 1000 + (k - 500) = 500 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · omega

private theorem v_WLog_00 :
    (List.range 100).all (fun k => checkWLog (1001 + k)) = true := by decide
private theorem v_WLog_01 :
    (List.range 100).all (fun k => checkWLog (1101 + k)) = true := by decide
private theorem v_WLog_02 :
    (List.range 100).all (fun k => checkWLog (1201 + k)) = true := by decide
private theorem v_WLog_03 :
    (List.range 100).all (fun k => checkWLog (1301 + k)) = true := by decide
private theorem v_WLog_04 :
    (List.range 100).all (fun k => checkWLog (1401 + k)) = true := by decide
private theorem v_WLog : ∀ k, k < 500 → checkWLog (1001 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_WLog_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 1001 + (k - 0) = 1001 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_WLog_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 1101 + (k - 100) = 1001 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_WLog_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 1201 + (k - 200) = 1001 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_WLog_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 1301 + (k - 300) = 1001 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_WLog_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 1401 + (k - 400) = 1001 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · omega

private theorem v_WStep1_00 :
    (List.range 100).all (fun k => checkWStep (1500 + k)) = true := by decide
private theorem v_WStep1_01 :
    (List.range 100).all (fun k => checkWStep (1600 + k)) = true := by decide
private theorem v_WStep1_02 :
    (List.range 100).all (fun k => checkWStep (1700 + k)) = true := by decide
private theorem v_WStep1_03 :
    (List.range 100).all (fun k => checkWStep (1800 + k)) = true := by decide
private theorem v_WStep1_04 :
    (List.range 100).all (fun k => checkWStep (1900 + k)) = true := by decide
private theorem v_WStep1_05 :
    (List.range 100).all (fun k => checkWStep (2000 + k)) = true := by decide
private theorem v_WStep1_06 :
    (List.range 100).all (fun k => checkWStep (2100 + k)) = true := by decide
private theorem v_WStep1_07 :
    (List.range 100).all (fun k => checkWStep (2200 + k)) = true := by decide
private theorem v_WStep1_08 :
    (List.range 100).all (fun k => checkWStep (2300 + k)) = true := by decide
private theorem v_WStep1_09 :
    (List.range 100).all (fun k => checkWStep (2400 + k)) = true := by decide
private theorem v_WStep1_10 :
    (List.range 100).all (fun k => checkWStep (2500 + k)) = true := by decide
private theorem v_WStep1_11 :
    (List.range 100).all (fun k => checkWStep (2600 + k)) = true := by decide
private theorem v_WStep1_12 :
    (List.range 100).all (fun k => checkWStep (2700 + k)) = true := by decide
private theorem v_WStep1_13 :
    (List.range 100).all (fun k => checkWStep (2800 + k)) = true := by decide
private theorem v_WStep1_14 :
    (List.range 100).all (fun k => checkWStep (2900 + k)) = true := by decide
private theorem v_WStep1 : ∀ k, k < 1500 → checkWStep (1500 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_WStep1_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 1500 + (k - 0) = 1500 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_WStep1_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 1600 + (k - 100) = 1500 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_WStep1_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 1700 + (k - 200) = 1500 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_WStep1_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 1800 + (k - 300) = 1500 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_WStep1_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 1900 + (k - 400) = 1500 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_WStep1_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 2000 + (k - 500) = 1500 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_WStep1_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 2100 + (k - 600) = 1500 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_WStep1_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 2200 + (k - 700) = 1500 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_WStep1_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 2300 + (k - 800) = 1500 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_WStep1_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 2400 + (k - 900) = 1500 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_WStep1_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 2500 + (k - 1000) = 1500 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_WStep1_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 2600 + (k - 1100) = 1500 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1300
                          · have hchk := List.all_eq_true.mp v_WStep1_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 2700 + (k - 1200) = 1500 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · by_cases h13 : k < 1400
                            · have hchk := List.all_eq_true.mp v_WStep1_13 (k - 1300) (List.mem_range.mpr (by omega))
                              have hidx : 2800 + (k - 1300) = 1500 + k := by omega
                              rw [hidx] at hchk
                              exact hchk
                            · by_cases h14 : k < 1500
                              · have hchk := List.all_eq_true.mp v_WStep1_14 (k - 1400) (List.mem_range.mpr (by omega))
                                have hidx : 2900 + (k - 1400) = 1500 + k := by omega
                                rw [hidx] at hchk
                                exact hchk
                              · omega

private theorem v_WStep2_00 :
    (List.range 100).all (fun k => checkWStep (3000 + k)) = true := by decide
private theorem v_WStep2_01 :
    (List.range 100).all (fun k => checkWStep (3100 + k)) = true := by decide
private theorem v_WStep2_02 :
    (List.range 100).all (fun k => checkWStep (3200 + k)) = true := by decide
private theorem v_WStep2_03 :
    (List.range 100).all (fun k => checkWStep (3300 + k)) = true := by decide
private theorem v_WStep2_04 :
    (List.range 100).all (fun k => checkWStep (3400 + k)) = true := by decide
private theorem v_WStep2_05 :
    (List.range 100).all (fun k => checkWStep (3500 + k)) = true := by decide
private theorem v_WStep2_06 :
    (List.range 100).all (fun k => checkWStep (3600 + k)) = true := by decide
private theorem v_WStep2_07 :
    (List.range 100).all (fun k => checkWStep (3700 + k)) = true := by decide
private theorem v_WStep2_08 :
    (List.range 100).all (fun k => checkWStep (3800 + k)) = true := by decide
private theorem v_WStep2_09 :
    (List.range 100).all (fun k => checkWStep (3900 + k)) = true := by decide
private theorem v_WStep2_10 :
    (List.range 100).all (fun k => checkWStep (4000 + k)) = true := by decide
private theorem v_WStep2_11 :
    (List.range 100).all (fun k => checkWStep (4100 + k)) = true := by decide
private theorem v_WStep2_12 :
    (List.range 100).all (fun k => checkWStep (4200 + k)) = true := by decide
private theorem v_WStep2_13 :
    (List.range 100).all (fun k => checkWStep (4300 + k)) = true := by decide
private theorem v_WStep2_14 :
    (List.range 100).all (fun k => checkWStep (4400 + k)) = true := by decide
private theorem v_WStep2 : ∀ k, k < 1500 → checkWStep (3000 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_WStep2_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 3000 + (k - 0) = 3000 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_WStep2_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 3100 + (k - 100) = 3000 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_WStep2_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 3200 + (k - 200) = 3000 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_WStep2_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 3300 + (k - 300) = 3000 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_WStep2_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 3400 + (k - 400) = 3000 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · by_cases h05 : k < 600
            · have hchk := List.all_eq_true.mp v_WStep2_05 (k - 500) (List.mem_range.mpr (by omega))
              have hidx : 3500 + (k - 500) = 3000 + k := by omega
              rw [hidx] at hchk
              exact hchk
            · by_cases h06 : k < 700
              · have hchk := List.all_eq_true.mp v_WStep2_06 (k - 600) (List.mem_range.mpr (by omega))
                have hidx : 3600 + (k - 600) = 3000 + k := by omega
                rw [hidx] at hchk
                exact hchk
              · by_cases h07 : k < 800
                · have hchk := List.all_eq_true.mp v_WStep2_07 (k - 700) (List.mem_range.mpr (by omega))
                  have hidx : 3700 + (k - 700) = 3000 + k := by omega
                  rw [hidx] at hchk
                  exact hchk
                · by_cases h08 : k < 900
                  · have hchk := List.all_eq_true.mp v_WStep2_08 (k - 800) (List.mem_range.mpr (by omega))
                    have hidx : 3800 + (k - 800) = 3000 + k := by omega
                    rw [hidx] at hchk
                    exact hchk
                  · by_cases h09 : k < 1000
                    · have hchk := List.all_eq_true.mp v_WStep2_09 (k - 900) (List.mem_range.mpr (by omega))
                      have hidx : 3900 + (k - 900) = 3000 + k := by omega
                      rw [hidx] at hchk
                      exact hchk
                    · by_cases h10 : k < 1100
                      · have hchk := List.all_eq_true.mp v_WStep2_10 (k - 1000) (List.mem_range.mpr (by omega))
                        have hidx : 4000 + (k - 1000) = 3000 + k := by omega
                        rw [hidx] at hchk
                        exact hchk
                      · by_cases h11 : k < 1200
                        · have hchk := List.all_eq_true.mp v_WStep2_11 (k - 1100) (List.mem_range.mpr (by omega))
                          have hidx : 4100 + (k - 1100) = 3000 + k := by omega
                          rw [hidx] at hchk
                          exact hchk
                        · by_cases h12 : k < 1300
                          · have hchk := List.all_eq_true.mp v_WStep2_12 (k - 1200) (List.mem_range.mpr (by omega))
                            have hidx : 4200 + (k - 1200) = 3000 + k := by omega
                            rw [hidx] at hchk
                            exact hchk
                          · by_cases h13 : k < 1400
                            · have hchk := List.all_eq_true.mp v_WStep2_13 (k - 1300) (List.mem_range.mpr (by omega))
                              have hidx : 4300 + (k - 1300) = 3000 + k := by omega
                              rw [hidx] at hchk
                              exact hchk
                            · by_cases h14 : k < 1500
                              · have hchk := List.all_eq_true.mp v_WStep2_14 (k - 1400) (List.mem_range.mpr (by omega))
                                have hidx : 4400 + (k - 1400) = 3000 + k := by omega
                                rw [hidx] at hchk
                                exact hchk
                              · omega

private theorem v_W8Tail_00 :
    (List.range 100).all (fun k => checkW8Tail (4000 + k)) = true := by decide
private theorem v_W8Tail_01 :
    (List.range 100).all (fun k => checkW8Tail (4100 + k)) = true := by decide
private theorem v_W8Tail_02 :
    (List.range 100).all (fun k => checkW8Tail (4200 + k)) = true := by decide
private theorem v_W8Tail_03 :
    (List.range 100).all (fun k => checkW8Tail (4300 + k)) = true := by decide
private theorem v_W8Tail_04 :
    (List.range 100).all (fun k => checkW8Tail (4400 + k)) = true := by decide
private theorem v_W8Tail : ∀ k, k < 500 → checkW8Tail (4000 + k) = true := by
  intro k hk
  by_cases h00 : k < 100
  · have hchk := List.all_eq_true.mp v_W8Tail_00 (k - 0) (List.mem_range.mpr (by omega))
    have hidx : 4000 + (k - 0) = 4000 + k := by omega
    rw [hidx] at hchk
    exact hchk
  · by_cases h01 : k < 200
    · have hchk := List.all_eq_true.mp v_W8Tail_01 (k - 100) (List.mem_range.mpr (by omega))
      have hidx : 4100 + (k - 100) = 4000 + k := by omega
      rw [hidx] at hchk
      exact hchk
    · by_cases h02 : k < 300
      · have hchk := List.all_eq_true.mp v_W8Tail_02 (k - 200) (List.mem_range.mpr (by omega))
        have hidx : 4200 + (k - 200) = 4000 + k := by omega
        rw [hidx] at hchk
        exact hchk
      · by_cases h03 : k < 400
        · have hchk := List.all_eq_true.mp v_W8Tail_03 (k - 300) (List.mem_range.mpr (by omega))
          have hidx : 4300 + (k - 300) = 4000 + k := by omega
          rw [hidx] at hchk
          exact hchk
        · by_cases h04 : k < 500
          · have hchk := List.all_eq_true.mp v_W8Tail_04 (k - 400) (List.mem_range.mpr (by omega))
            have hidx : 4400 + (k - 400) = 4000 + k := by omega
            rw [hidx] at hchk
            exact hchk
          · omega

private theorem v_F9Tail : checkF9Tail = true := by decide

private lemma range_all_sound {len : Nat} {p : Nat → Bool}
    (h : ∀ k, k < len → p k = true) : ∀ k, k < len → p k = true := h

private lemma cBuchstab_pos : (0 : ℝ) < cBuchstab := by
  have := cBuchstab_bounds.1
  linarith

private lemma cLoNat_le_cBuchstab : (cLoNat : ℝ) / (scaleS : ℝ) ≤ cBuchstab := by
  have h := cBuchstab_bounds.1
  have h1 : (cLoNat : ℝ) / (scaleS : ℝ) = 3562140 / 1000000 := by
    unfold cLoNat scaleS; norm_num
  linarith

private lemma cBuchstab_le_cHiNat : cBuchstab ≤ (cHiNat : ℝ) / (scaleS : ℝ) := by
  have h := cBuchstab_bounds.2
  have h1 : (cHiNat : ℝ) / (scaleS : ℝ) = 3562150 / 1000000 := by
    unfold cHiNat scaleS; norm_num
  linarith

private lemma real_le_ceilDiv_nat {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDiv a b : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h3 : a ≤ ceilDiv a b * b := by
    by_cases ha : a = 0
    · subst ha; simp
    · unfold ceilDiv
      have h1 := Nat.div_add_mod (a + b - 1) b
      have h2 := Nat.mod_lt (a + b - 1) hb
      have hcomm : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
      omega
  exact_mod_cast h3

private lemma floorDiv_div_S {a b : Nat} (hb : 0 < b) :
    ((a / b : Nat) : ℝ) / (scaleS : ℝ) ≤ ((a : ℝ) / (scaleS : ℝ)) / (b : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hf := floorDiv_le_real (a := a) hb
  calc ((a / b : Nat) : ℝ) / (scaleS : ℝ)
      ≤ ((a : ℝ) / (b : ℝ)) / (scaleS : ℝ) := div_le_div_of_nonneg_right hf hS.le
    _ = ((a : ℝ) / (scaleS : ℝ)) / (b : ℝ) := by ring

private lemma div_S_le_ceilDiv {a b : Nat} (hb : 0 < b) :
    ((a : ℝ) / (scaleS : ℝ)) / (b : ℝ) ≤ ((ceilDiv a b : Nat) : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hc := real_le_ceilDiv_nat (a := a) hb
  calc ((a : ℝ) / (scaleS : ℝ)) / (b : ℝ)
      = ((a : ℝ) / (b : ℝ)) / (scaleS : ℝ) := by ring
    _ ≤ ((ceilDiv a b : Nat) : ℝ) / (scaleS : ℝ) := div_le_div_of_nonneg_right hc hS.le

private lemma gridS_pos {i : Nat} (hi : 0 < i) : 0 < gridS i := by
  unfold gridS gridM
  positivity

private lemma gridS_step (i : Nat) : gridS (i + 1) - gridS i = 1 / (gridM : ℝ) := by
  unfold gridS
  push_cast
  ring

private lemma gridS_sub_one {i : Nat} (hi : gridM ≤ i) :
    gridS i - 1 = gridS (i - gridM) := by
  unfold gridS
  have hm : (gridM : ℝ) ≠ 0 := by unfold gridM; norm_num
  have hcast : ((i - gridM : Nat) : ℝ) = (i : ℝ) - (gridM : ℝ) := Nat.cast_sub hi
  rw [hcast]
  field_simp [hm]

private lemma grid_step_div {k : Nat} (hk : 0 < k) (X : ℝ) :
    (1 / (gridM : ℝ)) * X = (gridS k * X) / (k : ℝ) := by
  have hM : (gridM : ℝ) ≠ 0 := by unfold gridM; norm_num
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold gridS
  field_simp [hM, hk_ne]

private lemma gridM_val : gridM = 500 := rfl
private lemma gridN_val : gridN = 4500 := rfl

private theorem Phi_phi_node_bounds :
    ∀ n : Nat, n ≤ gridN →
      (1 ≤ n →
        (PhiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ gridS n * buchstabF cBuchstab (gridS n) ∧
        gridS n * buchstabF cBuchstab (gridS n) ≤ (PhiHiTab.getD n 0 : ℝ) / (scaleS : ℝ)) ∧
      ((phiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ gridS n * buchstabf cBuchstab (gridS n) ∧
        gridS n * buchstabf cBuchstab (gridS n) ≤ (phiHiTab.getD n 0 : ℝ) / (scaleS : ℝ)) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hM500 := gridM_val
  have hN4500 := gridN_val
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hPhi : 1 ≤ n →
        (PhiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ gridS n * buchstabF cBuchstab (gridS n) ∧
        gridS n * buchstabF cBuchstab (gridS n) ≤ (PhiHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := by
      intro hn1
      by_cases hle1500 : n ≤ 1500
      · have hchk := range_all_sound v_PhiInit (n - 1) (by omega)
        have hidx : 1 + (n - 1) = n := by omega
        rw [hidx] at hchk
        simp only [checkPhiInit, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hs0 : 0 < gridS n := gridS_pos (by omega)
        have hs3 : gridS n ≤ 3 := by
          unfold gridS gridM
          rw [div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : n ≤ 3 * 500)
        rw [buchstabF_on_zero_three cBuchstab hs0 hs3, mul_div_cancel₀ _ hs0.ne']
        have hlo : (PhiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ (cLoNat : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) hS.le
        have hhi : (cHiNat : ℝ) / (scaleS : ℝ) ≤ (PhiHiTab.getD n 0 : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) hS.le
        exact ⟨hlo.trans cLoNat_le_cBuchstab, cBuchstab_le_cHiNat.trans hhi⟩
      · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
        have hi1500 : 1500 ≤ i := by omega
        have hiN : i < gridN := by omega
        have hstep_chk : checkPhiStep i = true := by
          by_cases hlt : i < 3000
          · have h := range_all_sound v_PhiStep1 (i - 1500) (by omega)
            rwa [show 1500 + (i - 1500) = i by omega] at h
          · have h := range_all_sound v_PhiStep2 (i - 3000) (by omega)
            rwa [show 3000 + (i - 3000) = i by omega] at h
        simp only [checkPhiStep, Bool.and_eq_true, decide_eq_true_eq] at hstep_chk
        have ih_prev := (ih i (by omega) (by omega)).1 (by omega)
        have ih_lag0 := (ih (i - gridM) (by omega) (by omega)).2
        have ih_lag1 := (ih (i + 1 - gridM) (by omega) (by omega)).2
        have ha2 : 2 ≤ gridS i := by
          unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i)
        have hab : gridS i ≤ gridS (i + 1) := by
          unfold gridS; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hM.le
        have hEq := buchstabF_integral_eq cBuchstab ha2 hab
        have hsub0 : gridS i - 1 = gridS (i - gridM) := gridS_sub_one (by omega)
        have hsub1 : gridS (i + 1) - 1 = gridS (i + 1 - gridM) := gridS_sub_one (by omega)
        have hint : IntervalIntegrable (fun t => buchstabf cBuchstab (t - 1)) volume (gridS i) (gridS (i + 1)) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hab]
          refine (buchstabf_continuousOn cBuchstab).comp (continuousOn_id.sub continuousOn_const) ?_
          intro t ht
          show 0 < t - 1
          linarith [ht.1, ha2]
        have hf_bnd : ∀ t ∈ Set.Icc (gridS i) (gridS (i + 1)),
            buchstabf cBuchstab (gridS (i - gridM)) ≤ buchstabf cBuchstab (t - 1) ∧
            buchstabf cBuchstab (t - 1) ≤ buchstabf cBuchstab (gridS (i + 1 - gridM)) := by
          intro t ht
          have hmono := buchstabf_monotoneOn cBuchstab_pos
          have ht1_pos : (0 : ℝ) < t - 1 := by linarith [ht.1, ha2]
          have hs0_pos : (0 : ℝ) < gridS (i - gridM) := gridS_pos (by omega)
          have hs1_pos : (0 : ℝ) < gridS (i + 1 - gridM) := gridS_pos (by omega)
          have hle0 : gridS (i - gridM) ≤ t - 1 := by rw [← hsub0]; exact sub_le_sub_right ht.1 1
          have hle1 : t - 1 ≤ gridS (i + 1 - gridM) := by rw [← hsub1]; exact sub_le_sub_right ht.2 1
          exact ⟨hmono hs0_pos ht1_pos hle0, hmono ht1_pos hs1_pos hle1⟩
        have hint_lo : (1 / (gridM : ℝ)) * buchstabf cBuchstab (gridS (i - gridM)) ≤
            ∫ t in (gridS i)..(gridS (i + 1)), buchstabf cBuchstab (t - 1) := by
          have hc := intervalIntegral.integral_const (a := gridS i) (b := gridS (i + 1))
            (buchstabf cBuchstab (gridS (i - gridM)))
          rw [smul_eq_mul, gridS_step] at hc
          rw [← hc]
          exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun t ht => (hf_bnd t ht).1
        have hint_hi : ∫ t in (gridS i)..(gridS (i + 1)), buchstabf cBuchstab (t - 1) ≤
            (1 / (gridM : ℝ)) * buchstabf cBuchstab (gridS (i + 1 - gridM)) := by
          have hc := intervalIntegral.integral_const (a := gridS i) (b := gridS (i + 1))
            (buchstabf cBuchstab (gridS (i + 1 - gridM)))
          rw [smul_eq_mul, gridS_step] at hc
          rw [← hc]
          exact intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t ht => (hf_bnd t ht).2
        have hl0_pos : 0 < i - gridM := by omega
        have hl1_pos : 0 < i + 1 - gridM := by omega
        have hterm_lo : (((phiLoTab.getD (i - gridM) 0) / (i - gridM) : Nat) : ℝ) / (scaleS : ℝ) ≤
            (1 / (gridM : ℝ)) * buchstabf cBuchstab (gridS (i - gridM)) := by
          rw [grid_step_div hl0_pos]
          refine (floorDiv_div_S hl0_pos).trans ?_
          exact div_le_div_of_nonneg_right ih_lag0.1 (by positivity)
        have hterm_hi : (1 / (gridM : ℝ)) * buchstabf cBuchstab (gridS (i + 1 - gridM)) ≤
            ((ceilDiv (phiHiTab.getD (i + 1 - gridM) 0) (i + 1 - gridM) : Nat) : ℝ) / (scaleS : ℝ) := by
          rw [grid_step_div hl1_pos]
          refine (div_le_div_of_nonneg_right ih_lag1.2 (by positivity)).trans ?_
          exact div_S_le_ceilDiv hl1_pos
        have hc1 : (PhiLoTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) ≤
            (PhiLoTab.getD i 0 : ℝ) / (scaleS : ℝ) +
              (((phiLoTab.getD (i - gridM) 0) / (i - gridM) : Nat) : ℝ) / (scaleS : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hstep_chk.1) hS.le
        have hc2 : (PhiHiTab.getD i 0 : ℝ) / (scaleS : ℝ) +
              ((ceilDiv (phiHiTab.getD (i + 1 - gridM) 0) (i + 1 - gridM) : Nat) : ℝ) / (scaleS : ℝ) ≤
            (PhiHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hstep_chk.2) hS.le
        constructor
        · linarith
        · linarith
    have hphi : (phiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ gridS n * buchstabf cBuchstab (gridS n) ∧
        gridS n * buchstabf cBuchstab (gridS n) ≤ (phiHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := by
      by_cases hle1000 : n ≤ 1000
      · have hchk := range_all_sound v_phiZero n (by omega)
        simp only [checkphiInitZero, Bool.and_eq_true, beq_iff_eq] at hchk
        have hs2 : gridS n ≤ 2 := by
          unfold gridS gridM
          rw [div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : n ≤ 2 * 500)
        rw [buchstabf_le_two cBuchstab hs2, mul_zero, hchk.1, hchk.2]
        simp
      · by_cases hle2000 : n ≤ 2000
        · have hchk : checkphiLog n = true := by
            by_cases hle1500 : n ≤ 1500
            · have h := range_all_sound v_phiLog1 (n - 1001) (by omega)
              rwa [show 1001 + (n - 1001) = n by omega] at h
            · have h := range_all_sound v_phiLog2 (n - 1501) (by omega)
              rwa [show 1501 + (n - 1501) = n by omega] at h
          simp only [checkphiLog, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hs2 : 2 ≤ gridS n := by
            unfold gridS gridM
            rw [le_div_iff₀ (by norm_num)]
            exact_mod_cast (by omega : 2 * 500 ≤ n)
          have hs4 : gridS n ≤ 4 := by
            unfold gridS gridM
            rw [div_le_iff₀ (by norm_num)]
            exact_mod_cast (by omega : n ≤ 4 * 500)
          have hs0 : 0 < gridS n := gridS_pos (by omega)
          rw [buchstabf_eq_on_2_4 cBuchstab hs2 hs4, mul_div_cancel₀ _ hs0.ne']
          have hsub : gridS n - 1 = ((n - gridM : Nat) : ℝ) / (gridM : ℝ) := by
            unfold gridS
            have hcast : ((n - gridM : Nat) : ℝ) = (n : ℝ) - (gridM : ℝ) :=
              Nat.cast_sub (by unfold gridM; omega)
            rw [hcast]; field_simp [hM.ne']
          rw [hsub]
          have hlog := logAnyAux_sound 64 (n - gridM) gridM gridM_pos (by unfold gridM; omega)
            (by unfold gridM; norm_num; omega)
          have hll : ((logAnyLo (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
              Real.log (((n - gridM : Nat) : ℝ) / (gridM : ℝ)) := hlog.1
          have hlh : Real.log (((n - gridM : Nat) : ℝ) / (gridM : ℝ)) ≤
              ((logAnyHi (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) := hlog.2
          have h1 : (phiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤
              ((cLoNat : ℝ) / (scaleS : ℝ)) * ((logAnyLo (n - gridM) gridM : ℝ) / (scaleS : ℝ)) := by
            have hd : (phiLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤
                (((cLoNat * logAnyLo (n - gridM) gridM) / scaleS : Nat) : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hchk.1) hS.le
            have hf := floorDiv_le_real (a := cLoNat * logAnyLo (n - gridM) gridM) (b := scaleS) (by unfold scaleS; omega)
            calc (phiLoTab.getD n 0 : ℝ) / (scaleS : ℝ)
                ≤ (((cLoNat * logAnyLo (n - gridM) gridM) / scaleS : Nat) : ℝ) / (scaleS : ℝ) := hd
              _ ≤ ((cLoNat * logAnyLo (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) / (scaleS : ℝ) :=
                  div_le_div_of_nonneg_right hf hS.le
              _ = ((cLoNat : ℝ) / (scaleS : ℝ)) * ((logAnyLo (n - gridM) gridM : ℝ) / (scaleS : ℝ)) := by
                  push_cast; ring
          have h2 : ((cHiNat : ℝ) / (scaleS : ℝ)) * ((logAnyHi (n - gridM) gridM : ℝ) / (scaleS : ℝ)) ≤
              (phiHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := by
            have hd : ((ceilDiv (cHiNat * logAnyHi (n - gridM) gridM) scaleS : Nat) : ℝ) / (scaleS : ℝ) ≤
                (phiHiTab.getD n 0 : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hchk.2) hS.le
            have hc := real_le_ceilDiv_nat (a := cHiNat * logAnyHi (n - gridM) gridM) (b := scaleS) (by unfold scaleS; omega)
            calc ((cHiNat : ℝ) / (scaleS : ℝ)) * ((logAnyHi (n - gridM) gridM : ℝ) / (scaleS : ℝ))
                = ((cHiNat * logAnyHi (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) / (scaleS : ℝ) := by
                    push_cast; ring
              _ ≤ ((ceilDiv (cHiNat * logAnyHi (n - gridM) gridM) scaleS : Nat) : ℝ) / (scaleS : ℝ) :=
                    div_le_div_of_nonneg_right hc hS.le
              _ ≤ (phiHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := hd
          have hmul_lo : ((cLoNat : ℝ) / (scaleS : ℝ)) * ((logAnyLo (n - gridM) gridM : ℝ) / (scaleS : ℝ)) ≤
              cBuchstab * Real.log (((n - gridM : Nat) : ℝ) / (gridM : ℝ)) :=
            mul_le_mul cLoNat_le_cBuchstab hll (by positivity) cBuchstab_pos.le
          have hmul_hi : cBuchstab * Real.log (((n - gridM : Nat) : ℝ) / (gridM : ℝ)) ≤
              ((cHiNat : ℝ) / (scaleS : ℝ)) * ((logAnyHi (n - gridM) gridM : ℝ) / (scaleS : ℝ)) :=
            mul_le_mul cBuchstab_le_cHiNat hlh (Real.log_nonneg (by
              rw [le_div_iff₀ hM]; exact_mod_cast (by unfold gridM; omega : gridM ≤ n - gridM))) (by positivity)
          exact ⟨h1.trans hmul_lo, hmul_hi.trans h2⟩
        · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
          have hi2000 : 2000 ≤ i := by omega
          have hiN : i < gridN := by omega
          have hstep_chk : checkphiStep i = true := by
            by_cases hlt : i < 3250
            · have h := range_all_sound v_phiStep1 (i - 2000) (by omega)
              rwa [show 2000 + (i - 2000) = i by omega] at h
            · have h := range_all_sound v_phiStep2 (i - 3250) (by omega)
              rwa [show 3250 + (i - 3250) = i by omega] at h
          simp only [checkphiStep, Bool.and_eq_true, decide_eq_true_eq] at hstep_chk
          have ih_prev := (ih i (by omega) (by omega)).2
          have ih_lag0 := (ih (i - gridM) (by omega) (by omega)).1 (by omega)
          have ih_lag1 := (ih (i + 1 - gridM) (by omega) (by omega)).1 (by omega)
          have ha2 : 2 ≤ gridS i := by
            unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i)
          have hab : gridS i ≤ gridS (i + 1) := by
            unfold gridS; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hM.le
          have hEq := buchstabf_integral_eq cBuchstab ha2 hab
          have hsub0 : gridS i - 1 = gridS (i - gridM) := gridS_sub_one (by omega)
          have hsub1 : gridS (i + 1) - 1 = gridS (i + 1 - gridM) := gridS_sub_one (by omega)
          have hint : IntervalIntegrable (fun t => buchstabF cBuchstab (t - 1)) volume (gridS i) (gridS (i + 1)) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hab]
            refine (buchstabF_continuousOn cBuchstab).comp (continuousOn_id.sub continuousOn_const) ?_
            intro t ht
            show 0 < t - 1
            linarith [ht.1, ha2]
          have hF_bnd : ∀ t ∈ Set.Icc (gridS i) (gridS (i + 1)),
              buchstabF cBuchstab (gridS (i + 1 - gridM)) ≤ buchstabF cBuchstab (t - 1) ∧
              buchstabF cBuchstab (t - 1) ≤ buchstabF cBuchstab (gridS (i - gridM)) := by
            intro t ht
            have hanti := buchstabF_antitoneOn cBuchstab_pos
            have ht1_pos : (0 : ℝ) < t - 1 := by linarith [ht.1, ha2]
            have hs0_pos : (0 : ℝ) < gridS (i - gridM) := gridS_pos (by omega)
            have hs1_pos : (0 : ℝ) < gridS (i + 1 - gridM) := gridS_pos (by omega)
            have hle0 : gridS (i - gridM) ≤ t - 1 := by rw [← hsub0]; exact sub_le_sub_right ht.1 1
            have hle1 : t - 1 ≤ gridS (i + 1 - gridM) := by rw [← hsub1]; exact sub_le_sub_right ht.2 1
            exact ⟨hanti ht1_pos hs1_pos hle1, hanti hs0_pos ht1_pos hle0⟩
          have hint_lo : (1 / (gridM : ℝ)) * buchstabF cBuchstab (gridS (i + 1 - gridM)) ≤
              ∫ t in (gridS i)..(gridS (i + 1)), buchstabF cBuchstab (t - 1) := by
            have hc := intervalIntegral.integral_const (a := gridS i) (b := gridS (i + 1))
              (buchstabF cBuchstab (gridS (i + 1 - gridM)))
            rw [smul_eq_mul, gridS_step] at hc
            rw [← hc]
            exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun t ht => (hF_bnd t ht).1
          have hint_hi : ∫ t in (gridS i)..(gridS (i + 1)), buchstabF cBuchstab (t - 1) ≤
              (1 / (gridM : ℝ)) * buchstabF cBuchstab (gridS (i - gridM)) := by
            have hc := intervalIntegral.integral_const (a := gridS i) (b := gridS (i + 1))
              (buchstabF cBuchstab (gridS (i - gridM)))
            rw [smul_eq_mul, gridS_step] at hc
            rw [← hc]
            exact intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t ht => (hF_bnd t ht).2
          have hl0_pos : 0 < i - gridM := by omega
          have hl1_pos : 0 < i + 1 - gridM := by omega
          have hterm_lo : (((PhiLoTab.getD (i + 1 - gridM) 0) / (i + 1 - gridM) : Nat) : ℝ) / (scaleS : ℝ) ≤
              (1 / (gridM : ℝ)) * buchstabF cBuchstab (gridS (i + 1 - gridM)) := by
            rw [grid_step_div hl1_pos]
            exact (floorDiv_div_S hl1_pos).trans (div_le_div_of_nonneg_right ih_lag1.1 (by positivity))
          have hterm_hi : (1 / (gridM : ℝ)) * buchstabF cBuchstab (gridS (i - gridM)) ≤
              ((ceilDiv (PhiHiTab.getD (i - gridM) 0) (i - gridM) : Nat) : ℝ) / (scaleS : ℝ) := by
            rw [grid_step_div hl0_pos]
            exact (div_le_div_of_nonneg_right ih_lag0.2 (by positivity)).trans (div_S_le_ceilDiv hl0_pos)
          have hc1 : (phiLoTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) ≤
              (phiLoTab.getD i 0 : ℝ) / (scaleS : ℝ) +
                (((PhiLoTab.getD (i + 1 - gridM) 0) / (i + 1 - gridM) : Nat) : ℝ) / (scaleS : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hstep_chk.1) hS.le
          have hc2 : (phiHiTab.getD i 0 : ℝ) / (scaleS : ℝ) +
                ((ceilDiv (PhiHiTab.getD (i - gridM) 0) (i - gridM) : Nat) : ℝ) / (scaleS : ℝ) ≤
              (phiHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hstep_chk.2) hS.le
          constructor <;> linarith
    exact ⟨hPhi, hphi⟩

theorem FCell_sound_aux {i : Nat} (hi : 0 < i) (hiN : i < gridN) {s : ℝ}
    (hs1 : gridS i ≤ s) (hs2 : s ≤ gridS (i + 1)) :
    (FCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabF cBuchstab s ∧
    buchstabF cBuchstab s ≤ (FCellHiNat i : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hi0 := gridS_pos hi
  have hi1 := gridS_pos (Nat.succ_pos i)
  have hs_pos : 0 < s := lt_of_lt_of_le hi0 hs1
  have hanti := buchstabF_antitoneOn cBuchstab_pos
  have hnode0 := (Phi_phi_node_bounds i hiN.le).1 hi
  have hnode1 := (Phi_phi_node_bounds (i + 1) hiN).1 (Nat.succ_pos i)
  constructor
  · have hle := hanti hs_pos hi1 hs2
    have hdiv : (PhiLoTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) / (gridS (i + 1)) ≤
        buchstabF cBuchstab (gridS (i + 1)) := by
      rw [div_le_iff₀ hi1, mul_comm]; exact hnode1.1
    have hnat : (FCellLoNat i : ℝ) / (scaleS : ℝ) ≤
        (PhiLoTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) / (gridS (i + 1)) := by
      unfold FCellLoNat gridS
      have heq : ((PhiLoTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ)) / (((i + 1 : Nat) : ℝ) / (gridM : ℝ)) =
          ((PhiLoTab.getD (i + 1) 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / ((i + 1 : Nat) : ℝ) := by
        push_cast; field_simp [hS.ne', hM.ne']
      rw [heq]
      exact floorDiv_div_S (Nat.succ_pos i)
    exact hnat.trans (hdiv.trans hle)
  · have hle := hanti hi0 hs_pos hs1
    have hdiv : buchstabF cBuchstab (gridS i) ≤
        (PhiHiTab.getD i 0 : ℝ) / (scaleS : ℝ) / (gridS i) := by
      rw [le_div_iff₀ hi0, mul_comm]; exact hnode0.2
    have hnat : (PhiHiTab.getD i 0 : ℝ) / (scaleS : ℝ) / (gridS i) ≤
        (FCellHiNat i : ℝ) / (scaleS : ℝ) := by
      unfold FCellHiNat gridS
      have heq : ((PhiHiTab.getD i 0 : ℝ) / (scaleS : ℝ)) / ((i : ℝ) / (gridM : ℝ)) =
          ((PhiHiTab.getD i 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / (i : ℝ) := by
        push_cast; field_simp [hS.ne', hM.ne']
      rw [heq]
      exact div_S_le_ceilDiv hi
    exact hle.trans (hdiv.trans hnat)

theorem fCell_sound_aux {i : Nat} (hi : 0 < i) (hiN : i < gridN) {s : ℝ}
    (hs1 : gridS i ≤ s) (hs2 : s ≤ gridS (i + 1)) :
    (fCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabf cBuchstab s ∧
    buchstabf cBuchstab s ≤ (fCellHiNat i : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hi0 := gridS_pos hi
  have hi1 := gridS_pos (Nat.succ_pos i)
  have hs_pos : 0 < s := lt_of_lt_of_le hi0 hs1
  have hmono := buchstabf_monotoneOn cBuchstab_pos
  have hnode0 := (Phi_phi_node_bounds i hiN.le).2
  have hnode1 := (Phi_phi_node_bounds (i + 1) hiN).2
  constructor
  · have hle := hmono hi0 hs_pos hs1
    have hdiv : (phiLoTab.getD i 0 : ℝ) / (scaleS : ℝ) / (gridS i) ≤
        buchstabf cBuchstab (gridS i) := by
      rw [div_le_iff₀ hi0, mul_comm]; exact hnode0.1
    have hnat : (fCellLoNat i : ℝ) / (scaleS : ℝ) ≤
        (phiLoTab.getD i 0 : ℝ) / (scaleS : ℝ) / (gridS i) := by
      unfold fCellLoNat gridS
      have heq : ((phiLoTab.getD i 0 : ℝ) / (scaleS : ℝ)) / ((i : ℝ) / (gridM : ℝ)) =
          ((phiLoTab.getD i 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / (i : ℝ) := by
        push_cast; field_simp [hS.ne', hM.ne']
      rw [heq]
      exact floorDiv_div_S hi
    exact hnat.trans (hdiv.trans hle)
  · have hle := hmono hs_pos hi1 hs2
    have hdiv : buchstabf cBuchstab (gridS (i + 1)) ≤
        (phiHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) / (gridS (i + 1)) := by
      rw [le_div_iff₀ hi1, mul_comm]; exact hnode1.2
    have hnat : (phiHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) / (gridS (i + 1)) ≤
        (fCellHiNat i : ℝ) / (scaleS : ℝ) := by
      unfold fCellHiNat gridS
      have heq : ((phiHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ)) / (((i + 1 : Nat) : ℝ) / (gridM : ℝ)) =
          ((phiHiTab.getD (i + 1) 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / ((i + 1 : Nat) : ℝ) := by
        push_cast; field_simp [hS.ne', hM.ne']
      rw [heq]
      exact div_S_le_ceilDiv (Nat.succ_pos i)
    exact hle.trans (hdiv.trans hnat)

theorem F_tail_nine_aux {s : ℝ} (hs : 9 ≤ s) :
    buchstabF cBuchstab s ≤ (1000148 / 1000000 : ℝ) := by
  have hs9_eq : gridS gridN = 9 := by unfold gridS gridN gridM; norm_num
  have hs9 : gridS gridN ≤ s := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hanti := buchstabF_antitoneOn cBuchstab_pos (by linarith : (0 : ℝ) < gridS gridN) hs_pos hs9
  have hnode := (Phi_phi_node_bounds gridN le_rfl).1 (by unfold gridN; omega)
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hchk := v_F9Tail
  simp only [checkF9Tail, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hdiv : buchstabF cBuchstab (gridS gridN) ≤
      (PhiHiTab.getD gridN 0 : ℝ) / (scaleS : ℝ) / (gridS gridN) := by
    rw [le_div_iff₀ (gridS_pos (by unfold gridN; omega)), mul_comm]; exact hnode.2
  have hnat : (PhiHiTab.getD gridN 0 : ℝ) / (scaleS : ℝ) / (gridS gridN) ≤
      ((ceilDiv (PhiHiTab.getD gridN 0 * gridM) gridN : Nat) : ℝ) / (scaleS : ℝ) := by
    unfold gridS
    have heq : ((PhiHiTab.getD gridN 0 : ℝ) / (scaleS : ℝ)) / ((gridN : ℝ) / (gridM : ℝ)) =
        ((PhiHiTab.getD gridN 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / (gridN : ℝ) := by
      push_cast; field_simp [hS.ne', hM.ne']
    rw [heq]
    exact div_S_le_ceilDiv (by unfold gridN; omega)
  have hnum : ((ceilDiv (PhiHiTab.getD gridN 0 * gridM) gridN : Nat) : ℝ) / (scaleS : ℝ) ≤
      (1000148000000 : ℝ) / (scaleS : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk.1.1.2) hS.le
  have hnorm : (1000148000000 : ℝ) / (scaleS : ℝ) = 1000148 / 1000000 := by
    unfold scaleS; norm_num
  linarith

theorem f_tail_nine_aux {s : ℝ} (hs : 9 ≤ s) :
    (999882 / 1000000 : ℝ) ≤ buchstabf cBuchstab s := by
  have hs9_eq : gridS gridN = 9 := by unfold gridS gridN gridM; norm_num
  have hs9 : gridS gridN ≤ s := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hmono := buchstabf_monotoneOn cBuchstab_pos (by linarith : (0 : ℝ) < gridS gridN) hs_pos hs9
  have hnode := (Phi_phi_node_bounds gridN le_rfl).2
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hchk := v_F9Tail
  simp only [checkF9Tail, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hdiv : (phiLoTab.getD gridN 0 : ℝ) / (scaleS : ℝ) / (gridS gridN) ≤
      buchstabf cBuchstab (gridS gridN) := by
    rw [div_le_iff₀ (gridS_pos (by unfold gridN; omega)), mul_comm]; exact hnode.1
  have hnat : (((phiLoTab.getD gridN 0 * gridM) / gridN : Nat) : ℝ) / (scaleS : ℝ) ≤
      (phiLoTab.getD gridN 0 : ℝ) / (scaleS : ℝ) / (gridS gridN) := by
    unfold gridS
    have heq : ((phiLoTab.getD gridN 0 : ℝ) / (scaleS : ℝ)) / ((gridN : ℝ) / (gridM : ℝ)) =
        ((phiLoTab.getD gridN 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / (gridN : ℝ) := by
      push_cast; field_simp [hS.ne', hM.ne']
    rw [heq]
    exact floorDiv_div_S (by unfold gridN; omega)
  have hnum : (999882000000 : ℝ) / (scaleS : ℝ) ≤
      (((phiLoTab.getD gridN 0 * gridM) / gridN : Nat) : ℝ) / (scaleS : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk.1.2) hS.le
  have hnorm : (999882000000 : ℝ) / (scaleS : ℝ) = 999882 / 1000000 := by
    unfold scaleS; norm_num
  linarith

private theorem W_node_and_cell_bounds :
    ∀ n : Nat, gridM ≤ n → n ≤ gridN →
      (gridM < n →
        (WLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ gridS n * buchstabW (gridS n) ∧
        gridS n * buchstabW (gridS n) ≤ (WHiTab.getD n 0 : ℝ) / (scaleS : ℝ)) ∧
      (∀ i, gridM ≤ i → i < n → ∀ u ∈ Set.Icc (gridS i) (gridS (i + 1)), 1 < u →
        (wCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabW u ∧
        buchstabW u ≤ (wCellHiNat i : ℝ) / (scaleS : ℝ)) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hM500 := gridM_val
  have hN4500 := gridN_val
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnM hnN
    have hnode : gridM < n →
        (WLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ gridS n * buchstabW (gridS n) ∧
        gridS n * buchstabW (gridS n) ≤ (WHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := by
      intro hgt
      by_cases hle1000 : n ≤ 1000
      · have hchk := range_all_sound v_WInit1 (n - 500) (by unfold gridM at hgt; omega)
        rw [show 500 + (n - 500) = n by unfold gridM at hgt; omega] at hchk
        simp only [checkWInit1, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hs1 : 1 < gridS n := by
          unfold gridS gridM
          rw [one_lt_div (by norm_num)]
          exact_mod_cast (by unfold gridM at hgt; omega : 500 < n)
        have hs2 : gridS n ≤ 2 := by
          unfold gridS gridM
          rw [div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : n ≤ 2 * 500)
        rw [buchstabW_on_one_two hs1 hs2, mul_one_div_cancel (by linarith : gridS n ≠ 0)]
        have hlo : (WLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ 1 := by
          have : (WLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤ (scaleS : ℝ) / (scaleS : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) hS.le
          simpa [div_self hS.ne'] using this
        have hhi : 1 ≤ (WHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := by
          have : (scaleS : ℝ) / (scaleS : ℝ) ≤ (WHiTab.getD n 0 : ℝ) / (scaleS : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) hS.le
          simpa [div_self hS.ne'] using this
        exact ⟨hlo, hhi⟩
      · by_cases hle1500 : n ≤ 1500
        · have hchk := range_all_sound v_WLog (n - 1001) (by omega)
          rw [show 1001 + (n - 1001) = n by omega] at hchk
          simp only [checkWLog, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hs2 : 2 ≤ gridS n := by
            unfold gridS gridM; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 2 * 500 ≤ n)
          have hs3 : gridS n ≤ 3 := by
            unfold gridS gridM; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ 3 * 500)
          have hs0 : 0 < gridS n := gridS_pos (by unfold gridM at hgt; omega)
          rw [buchstabW_on_two_three hs2 hs3, mul_div_cancel₀ _ hs0.ne']
          have hsub : gridS n - 1 = ((n - gridM : Nat) : ℝ) / (gridM : ℝ) := gridS_sub_one (by unfold gridM; omega)
          rw [hsub]
          have hlog := logAnyAux_sound 64 (n - gridM) gridM gridM_pos (by unfold gridM; omega)
            (by unfold gridM; norm_num; omega)
          have hlo : (WLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤
              1 + ((logAnyLo (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) := by
            have hdiv : (WLoTab.getD n 0 : ℝ) / (scaleS : ℝ) ≤
                ((scaleS + logAnyLo (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hchk.1) hS.le
            push_cast at hdiv; rw [add_div, div_self hS.ne'] at hdiv; exact hdiv
          have hhi : 1 + ((logAnyHi (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
              (WHiTab.getD n 0 : ℝ) / (scaleS : ℝ) := by
            have hdiv : ((scaleS + logAnyHi (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
                (WHiTab.getD n 0 : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hchk.2) hS.le
            push_cast at hdiv; rw [add_div, div_self hS.ne'] at hdiv; exact hdiv
          have hll : ((logAnyLo (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
              Real.log (((n - gridM : Nat) : ℝ) / (gridM : ℝ)) := hlog.1
          have hlh : Real.log (((n - gridM : Nat) : ℝ) / (gridM : ℝ)) ≤
              ((logAnyHi (n - gridM) gridM : Nat) : ℝ) / (scaleS : ℝ) := hlog.2
          exact ⟨hlo.trans (add_le_add le_rfl hll), (add_le_add le_rfl hlh).trans hhi⟩
        · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
          have hi1500 : 1500 ≤ i := by omega
          have hiN : i < gridN := by omega
          have hchk : checkWStep i = true := by
            by_cases hlt : i < 3000
            · have h := range_all_sound v_WStep1 (i - 1500) (by omega)
              rwa [show 1500 + (i - 1500) = i by omega] at h
            · have h := range_all_sound v_WStep2 (i - 3000) (by omega)
              rwa [show 3000 + (i - 3000) = i by omega] at h
          simp only [checkWStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have ih_prev := ih i (by omega) (by omega) (by omega)
          have hnode_prev := ih_prev.1 (by omega)
          have ih_lag := ih (i - gridM + 1) (by omega) (by omega) (by omega)
          have hcell_lag := ih_lag.2 (i - gridM) (by omega) (by omega)
          have ha2 : 2 ≤ gridS i := by
            unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i)
          have hab : gridS i ≤ gridS (i + 1) := by
            unfold gridS; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hM.le
          have hEq := buchstabW_integral_eq ha2 hab
          have hsub0 : gridS i - 1 = gridS (i - gridM) := gridS_sub_one (by omega)
          have hsub1 : gridS (i + 1) - 1 = gridS (i - gridM + 1) := by
            rw [show i - gridM + 1 = i + 1 - gridM by omega]
            exact gridS_sub_one (by omega)
          have hint : IntervalIntegrable (fun t => buchstabW (t - 1)) volume (gridS i) (gridS (i + 1)) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hab]
            refine buchstabW_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_
            intro t ht
            show 1 < t - 1
            have : 3 ≤ gridS i := by
              unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 3 * 500 ≤ i)
            linarith [ht.1]
          have hw_bnd : ∀ t ∈ Set.Icc (gridS i) (gridS (i + 1)),
              (wCellLoNat (i - gridM) : ℝ) / (scaleS : ℝ) ≤ buchstabW (t - 1) ∧
              buchstabW (t - 1) ≤ (wCellHiNat (i - gridM) : ℝ) / (scaleS : ℝ) := by
            intro t ht
            have hle0 : gridS (i - gridM) ≤ t - 1 := by rw [← hsub0]; exact sub_le_sub_right ht.1 1
            have hle1 : t - 1 ≤ gridS (i - gridM + 1) := by rw [← hsub1]; exact sub_le_sub_right ht.2 1
            refine hcell_lag (t - 1) ⟨hle0, hle1⟩ ?_
            have : 3 ≤ gridS i := by
              unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 3 * 500 ≤ i)
            linarith [ht.1]
          have hint_lo : ((wCellLoNat (i - gridM) / gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
              ∫ t in (gridS i)..(gridS (i + 1)), buchstabW (t - 1) := by
            have hc := intervalIntegral.integral_const (a := gridS i) (b := gridS (i + 1))
              ((wCellLoNat (i - gridM) : ℝ) / (scaleS : ℝ))
            rw [smul_eq_mul, gridS_step] at hc
            have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
              fun t ht => (hw_bnd t ht).1
            rw [hc] at hmono
            have hdiv : ((wCellLoNat (i - gridM) / gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
                (1 / (gridM : ℝ)) * ((wCellLoNat (i - gridM) : ℝ) / (scaleS : ℝ)) := by
              rw [one_div_mul_eq_div]
              exact floorDiv_div_S gridM_pos
            exact hdiv.trans hmono
          have hint_hi : ∫ t in (gridS i)..(gridS (i + 1)), buchstabW (t - 1) ≤
              ((ceilDiv (wCellHiNat (i - gridM)) gridM : Nat) : ℝ) / (scaleS : ℝ) := by
            have hc := intervalIntegral.integral_const (a := gridS i) (b := gridS (i + 1))
              ((wCellHiNat (i - gridM) : ℝ) / (scaleS : ℝ))
            rw [smul_eq_mul, gridS_step] at hc
            have hmono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
              fun t ht => (hw_bnd t ht).2
            rw [hc] at hmono
            have hdiv : (1 / (gridM : ℝ)) * ((wCellHiNat (i - gridM) : ℝ) / (scaleS : ℝ)) ≤
                ((ceilDiv (wCellHiNat (i - gridM)) gridM : Nat) : ℝ) / (scaleS : ℝ) := by
              rw [one_div_mul_eq_div]
              exact div_S_le_ceilDiv gridM_pos
            exact hmono.trans hdiv
          have hc1 : (WLoTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) ≤
              (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) +
                ((wCellLoNat (i - gridM) / gridM : Nat) : ℝ) / (scaleS : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) hS.le
          have hc2 : (WHiTab.getD i 0 : ℝ) / (scaleS : ℝ) +
                ((ceilDiv (wCellHiNat (i - gridM)) gridM : Nat) : ℝ) / (scaleS : ℝ) ≤
              (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) hS.le
          constructor <;> linarith
    have hcell : ∀ i, gridM ≤ i → i < n → ∀ u ∈ Set.Icc (gridS i) (gridS (i + 1)), 1 < u →
        (wCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabW u ∧
        buchstabW u ≤ (wCellHiNat i : ℝ) / (scaleS : ℝ) := by
      intro i hiM hin u hu hu1
      have hW_int : (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) ≤ u * buchstabW u ∧
          u * buchstabW u ≤ (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) := by
        by_cases hlt1000 : i < 1000
        · have hu2 : u ≤ 2 := by
            have hs2 : gridS (i + 1) ≤ 2 := by
              unfold gridS gridM; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : i + 1 ≤ 2 * 500)
            linarith [hu.2, hs2]
          rw [buchstabW_on_one_two hu1 hu2, mul_one_div_cancel (by linarith)]
          have hchk0 := range_all_sound v_WInit1 (i - 500) (by unfold gridM at hiM; omega)
          rw [show 500 + (i - 500) = i by unfold gridM at hiM; omega] at hchk0
          have hchk1 := range_all_sound v_WInit1 (i + 1 - 500) (by unfold gridM at hiM; omega)
          rw [show 500 + (i + 1 - 500) = i + 1 by unfold gridM at hiM; omega] at hchk1
          simp only [checkWInit1, Bool.and_eq_true, decide_eq_true_eq] at hchk0 hchk1
          constructor
          · have : (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) ≤ (scaleS : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hchk0.1) hS.le
            simpa [div_self hS.ne'] using this
          · have : (scaleS : ℝ) / (scaleS : ℝ) ≤ (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hchk1.2) hS.le
            simpa [div_self hS.ne'] using this
        · by_cases hlt1500 : i < 1500
          · have hs2 : 2 ≤ u := by
              have : 2 ≤ gridS i := by
                unfold gridS gridM; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 2 * 500 ≤ i)
              linarith [hu.1]
            have hs3 : u ≤ 3 := by
              have : gridS (i + 1) ≤ 3 := by
                unfold gridS gridM; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : i + 1 ≤ 3 * 500)
              linarith [hu.2]
            rw [buchstabW_on_two_three hs2 hs3, mul_div_cancel₀ _ (by linarith : u ≠ 0)]
            have hlog_lo : 1 + Real.log (gridS i - 1) ≤ 1 + Real.log (u - 1) := by
              have : 0 < gridS i - 1 := by
                have : 2 ≤ gridS i := by
                  unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i)
                linarith
              exact add_le_add le_rfl (Real.log_le_log this (sub_le_sub_right hu.1 1))
            have hlog_hi : 1 + Real.log (u - 1) ≤ 1 + Real.log (gridS (i + 1) - 1) := by
              exact add_le_add le_rfl (Real.log_le_log (by linarith [hs2]) (sub_le_sub_right hu.2 1))
            have hn0 : (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) ≤ 1 + Real.log (gridS i - 1) := by
              by_cases hieq : i = 1000
              · subst hieq
                have hchk := range_all_sound v_WInit1 500 (by omega)
                simp only [checkWInit1, Bool.and_eq_true, decide_eq_true_eq] at hchk
                have heq : gridS 1000 - 1 = 1 := by unfold gridS; rw [hM500]; norm_num
                rw [heq, Real.log_one, add_zero]
                have : (WLoTab.getD 1000 0 : ℝ) / (scaleS : ℝ) ≤ (scaleS : ℝ) / (scaleS : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) hS.le
                simpa [div_self hS.ne'] using this
              · have hni : gridS i * buchstabW (gridS i) = 1 + Real.log (gridS i - 1) := by
                  have h2i : 2 ≤ gridS i := by
                    unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i)
                  have h3i : gridS i ≤ 3 := by
                    unfold gridS; rw [div_le_iff₀ hM, hM500]; exact_mod_cast (by omega : i ≤ 3 * 500)
                  rw [buchstabW_on_two_three h2i h3i, mul_div_cancel₀ _ (gridS_pos (by omega)).ne']
                rw [← hni]
                exact ((ih i (by omega) hiM (by omega)).1 (by omega)).1
            have hn1 : 1 + Real.log (gridS (i + 1) - 1) ≤ (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) := by
              have hni : gridS (i + 1) * buchstabW (gridS (i + 1)) = 1 + Real.log (gridS (i + 1) - 1) := by
                have h2i : 2 ≤ gridS (i + 1) := by
                  unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i + 1)
                have h3i : gridS (i + 1) ≤ 3 := by
                  unfold gridS; rw [div_le_iff₀ hM, hM500]; exact_mod_cast (by omega : i + 1 ≤ 3 * 500)
                rw [buchstabW_on_two_three h2i h3i, mul_div_cancel₀ _ (gridS_pos (Nat.succ_pos i)).ne']
              rw [← hni]
              by_cases hin1 : i + 1 = n
              · rw [hin1]; exact (hnode (by omega)).2
              · exact ((ih (i + 1) (by omega) (by omega) (by omega)).1 (by omega)).2
            exact ⟨hn0.trans hlog_lo, hlog_hi.trans hn1⟩
          ·
            have ha2 : 2 ≤ gridS i := by
              unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 2 * 500 ≤ i)
            have hi_eq := buchstabW_integral_eq ha2 hu.1
            have hu_eq := buchstabW_integral_eq ha2 (le_trans hu.1 hu.2)
            have hau : gridS i ≤ gridS (i + 1) := by
              unfold gridS; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hM.le
            have hint1 : IntervalIntegrable (fun t => buchstabW (t - 1)) volume (gridS i) u := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le hu.1]
              refine buchstabW_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_
              intro t ht; show 1 < t - 1
              have : 3 ≤ gridS i := by
                unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 3 * 500 ≤ i)
              linarith [ht.1]
            have hint2 : IntervalIntegrable (fun t => buchstabW (t - 1)) volume u (gridS (i + 1)) := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le hu.2]
              refine buchstabW_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_
              intro t ht; show 1 < t - 1
              have : 3 ≤ gridS i := by
                unfold gridS; rw [le_div_iff₀ hM, hM500]; exact_mod_cast (by omega : 3 * 500 ≤ i)
              linarith [ht.1, hu.1]
            have hnonneg1 : 0 ≤ ∫ t in (gridS i)..u, buchstabW (t - 1) :=
              intervalIntegral.integral_nonneg hu.1 fun t _ => buchstabW_nonneg _
            have hnonneg2 : 0 ≤ ∫ t in u..(gridS (i + 1)), buchstabW (t - 1) :=
              intervalIntegral.integral_nonneg hu.2 fun t _ => buchstabW_nonneg _
            have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
            have hn0 : (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) ≤ gridS i * buchstabW (gridS i) :=
              ((ih i (by omega) hiM (by omega)).1 (by omega)).1
            have hn1 : gridS (i + 1) * buchstabW (gridS (i + 1)) ≤ (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) := by
              by_cases hin1 : i + 1 = n
              · rw [hin1]; exact (hnode (by omega)).2
              · exact ((ih (i + 1) (by omega) (by omega) (by omega)).1 (by omega)).2
            constructor <;> linarith
      have hi0 := gridS_pos (by unfold gridM at hiM; omega : 0 < i)
      have hi1 := gridS_pos (Nat.succ_pos i)
      have hu_pos : 0 < u := lt_of_lt_of_le hi0 hu.1
      constructor
      · have h1 : (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) / (gridS (i + 1)) ≤ buchstabW u := by
          rw [div_le_iff₀ hi1]
          have : (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) ≤ u * buchstabW u := hW_int.1
          have hnn : 0 ≤ buchstabW u := buchstabW_nonneg u
          have : u * buchstabW u ≤ gridS (i + 1) * buchstabW u := mul_le_mul_of_nonneg_right hu.2 hnn
          linarith
        have hnat : (wCellLoNat i : ℝ) / (scaleS : ℝ) ≤
            (WLoTab.getD i 0 : ℝ) / (scaleS : ℝ) / (gridS (i + 1)) := by
          unfold wCellLoNat gridS
          have heq : ((WLoTab.getD i 0 : ℝ) / (scaleS : ℝ)) / (((i + 1 : Nat) : ℝ) / (gridM : ℝ)) =
              ((WLoTab.getD i 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / ((i + 1 : Nat) : ℝ) := by
            push_cast; field_simp [hS.ne', hM.ne']
          rw [heq]; exact floorDiv_div_S (Nat.succ_pos i)
        exact hnat.trans h1
      · have h1 : buchstabW u ≤ (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) / (gridS i) := by
          rw [le_div_iff₀ hi0]
          have hnn : 0 ≤ buchstabW u := buchstabW_nonneg u
          have : gridS i * buchstabW u ≤ u * buchstabW u := mul_le_mul_of_nonneg_right hu.1 hnn
          linarith [hW_int.2]
        have hnat : (WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ) / (gridS i) ≤
            (wCellHiNat i : ℝ) / (scaleS : ℝ) := by
          unfold wCellHiNat gridS
          have heq : ((WHiTab.getD (i + 1) 0 : ℝ) / (scaleS : ℝ)) / ((i : ℝ) / (gridM : ℝ)) =
              ((WHiTab.getD (i + 1) 0 * gridM : Nat) : ℝ) / (scaleS : ℝ) / (i : ℝ) := by
            push_cast; field_simp [hS.ne', hM.ne']
          rw [heq]; exact div_S_le_ceilDiv (by unfold gridM at hiM; omega)
        exact h1.trans hnat
    exact ⟨hnode, hcell⟩

theorem wCell_sound_aux {i : Nat} (hiM : gridM ≤ i) (hiN : i < gridN) {u : ℝ}
    (hu1 : gridS i ≤ u) (hu2 : u ≤ gridS (i + 1)) (hgt1 : 1 < u) :
    (wCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabW u ∧
    buchstabW u ≤ (wCellHiNat i : ℝ) / (scaleS : ℝ) :=
  (W_node_and_cell_bounds gridN (by unfold gridN gridM; omega) le_rfl).2 i hiM hiN u ⟨hu1, hu2⟩ hgt1

theorem buchstabW_tail_eight_aux {u : ℝ} (hu : 8 ≤ u) :
    (561053 / 1000000 : ℝ) ≤ buchstabW u ∧ buchstabW u ≤ (561867 / 1000000 : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  refine buchstabW_tail_bounds (K := 8) (by omega) ?_ u (by exact_mod_cast hu)
  intro x hx
  have hx8 : (8 : ℝ) ≤ x := by simpa using hx.1
  have hx9 : x ≤ 9 := by have h := hx.2; norm_num at h; exact h
  have hM : (0 : ℝ) < (gridM : ℝ) := by unfold gridM; positivity
  have hM500 : (gridM : ℝ) = 500 := by unfold gridM; norm_num
  have hm8 : 4000 ≤ ⌊x * (gridM : ℝ)⌋₊ := by
    have h4000 : (4000 : ℝ) ≤ x * (gridM : ℝ) := by rw [hM500]; linarith
    exact Nat.le_floor h4000
  by_cases hx_eq9 : x = 9
  · subst hx_eq9
    have hchk := range_all_sound v_W8Tail 499 (by omega)
    rw [show 4000 + 499 = 4499 by omega] at hchk
    simp only [checkW8Tail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hc := wCell_sound_aux (i := 4499) (by unfold gridM; omega) (by unfold gridN; omega)
      (u := (9 : ℝ))
      (by unfold gridS; rw [div_le_iff₀ hM, hM500]; norm_num)
      (by unfold gridS; rw [le_div_iff₀ hM, hM500]; norm_num)
      (by norm_num)
    have hlo : (561053000000 : ℝ) / (scaleS : ℝ) ≤ (wCellLoNat 4499 : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) hS.le
    have hhi : (wCellHiNat 4499 : ℝ) / (scaleS : ℝ) ≤ (561867000000 : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) hS.le
    have hn1 : (561053000000 : ℝ) / (scaleS : ℝ) = 561053 / 1000000 := by unfold scaleS; norm_num
    have hn2 : (561867000000 : ℝ) / (scaleS : ℝ) = 561867 / 1000000 := by unfold scaleS; norm_num
    exact ⟨by linarith, by linarith⟩
  · have hxlt9 : x < 9 := lt_of_le_of_ne hx9 hx_eq9
    set idx : Nat := ⌊x * (gridM : ℝ)⌋₊
    have hidx_lt : idx < 4500 := by
      have : x * (gridM : ℝ) < (4500 : ℝ) := by rw [hM500]; linarith
      exact (Nat.floor_lt' (by omega)).mpr this
    have hchk := range_all_sound v_W8Tail (idx - 4000) (by omega)
    rw [show 4000 + (idx - 4000) = idx by omega] at hchk
    simp only [checkW8Tail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hs1 : gridS idx ≤ x := by
      unfold gridS
      rw [div_le_iff₀ hM]
      exact Nat.floor_le (by positivity)
    have hs2 : x ≤ gridS (idx + 1) := by
      unfold gridS
      rw [le_div_iff₀ hM]
      push_cast
      exact (Nat.lt_floor_add_one (x * (gridM : ℝ))).le
    have hc := wCell_sound_aux (i := idx) (by unfold gridM; omega) (by unfold gridN; omega)
      hs1 hs2 (by linarith)
    have hlo : (561053000000 : ℝ) / (scaleS : ℝ) ≤ (wCellLoNat idx : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.1) hS.le
    have hhi : (wCellHiNat idx : ℝ) / (scaleS : ℝ) ≤ (561867000000 : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) hS.le
    have hn1 : (561053000000 : ℝ) / (scaleS : ℝ) = 561053 / 1000000 := by unfold scaleS; norm_num
    have hn2 : (561867000000 : ℝ) / (scaleS : ℝ) = 561867 / 1000000 := by unfold scaleS; norm_num
    exact ⟨by linarith, by linarith⟩

end OnePlusA.Numerics.BuchstabGridProof
