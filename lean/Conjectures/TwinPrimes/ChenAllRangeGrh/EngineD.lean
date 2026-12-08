import Conjectures.TwinPrimes.ChenAllRangeGrh.EngineC

namespace MidZoneOrdCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedFold19Proto Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneNatLib MidZoneStreamCheck
open scoped Classical
private theorem ordMiscFeesNat12_sound {x step16 lo16 hi16 kAtriv16 kR16 K_L gL d0_L V_lbN : ℕ}
    (hx : 4 * 10 ^ 20 ≤ x) (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ))
    (hAt72 : 72 ≤ kAtriv16) (hR72 : 72 ≤ kR16) (hVpos : 0 < V_lbN)
    (hcapL : 4 * (K_L * step16) < 2 * lo16 + 65536) (hcapR : 4 * kR16 < 2 * lo16 + 65536) :
    let h := (step16 : ℝ) / 16
    let hi := (hi16 : ℝ) / 16
    let V_lb := (V_lbN : ℝ) / (S12 : ℝ)
    let W := (x : ℝ) / 6
    let gLR := (gL : ℝ) / (S : ℝ)
    let L0_L := ((d0_L : ℝ) / (S : ℝ)) * Real.exp ((K_L : ℝ) * h)
    let feeL_noPole := (50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ) +
      Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4)
    let feeL_pole := (600000 : ℝ) * (1 + gLR) * Real.sqrt (x : ℝ)
    let R := CellSpec.cut kR16
    let A_triv := CellSpec.cut kAtriv16
    let feeTriv := (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) +
        (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) + (R : ℝ) * (hi / 4)
    let tailR := (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (hi / 4)
    let pdeb := (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi) / 4 + hi / 4
    (feeL_noPole + feeTriv + pdeb + tailR) / (W * V_lb) + feeL_pole / W ≤
      (ordMiscFeesNat12 step16 lo16 hi16 kAtriv16 kR16 K_L gL d0_L V_lbN : ℝ) / (S12 : ℝ) := by
  intro h hi V_lb W gLR L0_L feeL_noPole feeL_pole R A_triv feeTriv tailR pdeb
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_big : (4 * 10 ^ 20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hexp_x : Real.exp ((lo16 : ℝ) / 16) ≤ (x : ℝ) := (Real.le_log_iff_exp_le hxR).mp hlo
  have hV_pos : 0 < V_lb := div_pos (by exact_mod_cast hVpos) hS12
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have hsq_div : Real.sqrt (x : ℝ) / W ≤ 6 * Real.exp (-(lo16 : ℝ) / 32) := by
    have hsq_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxR
    have hsq_ge : Real.exp ((lo16 : ℝ) / 32) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (Real.exp_pos _).le hxR.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * ((lo16 : ℝ) / 32) = (lo16 : ℝ) / 16 := by push_cast; ring
      rw [this]; exact hexp_x
    have h1 : Real.sqrt (x : ℝ) / W = 6 / Real.sqrt (x : ℝ) := by
      dsimp [W]
      rw [div_div_eq_mul_div, div_eq_div_iff hxR.ne' hsq_pos.ne']
      calc Real.sqrt (x : ℝ) * 6 * Real.sqrt (x : ℝ)
          = 6 * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) := by ring
        _ = 6 * (x : ℝ) := by rw [Real.mul_self_sqrt hxR.le]
    rw [h1, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsq_ge
  have hinv_x : 1 / W ≤ 6 * Real.exp (-(lo16 : ℝ) / 16) := by
    dsimp [W]; rw [one_div_div, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hexp_x
  have hR_le_exp : (R : ℝ) ≤ Real.exp ((kR16 : ℝ) / 16) := by
    dsimp [R]; unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
  have hR90 : 90 ≤ R := cut_ge_90_of_ge_72 hR72
  have hR_log : Real.log (R : ℝ) ≤ (kR16 : ℝ) / 16 :=
    (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < R by omega))).mpr hR_le_exp
  have hR1_lb : Real.exp ((kR16 : ℝ) / 16) / 2 ≤ (R : ℝ) - 1 := by
    have hgt : Real.exp ((kR16 : ℝ) / 16) - 1 < (R : ℝ) := by
      dsimp [R]; unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((kR16 : ℝ) / 16))]
    have h90R : (90 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR90
    linarith
  set khL16 := K_L * step16
  have hkhL_eq : (K_L : ℝ) * h = (khL16 : ℝ) / 16 := by dsimp [h, khL16]; push_cast; ring

  have hfeeL : feeL_noPole / (W * V_lb) + feeL_pole / W ≤
      (((divCeil (divCeil (6 * divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) *
          expSigned64UB (4 * khL16) (2 * lo16)) S12 * S12) V_lbN +
        divCeil (6 * 600000 * (S12 + divCeil (gL * S12) S) * expUB64 (2 * lo16)) S12 +
        divCeil (divCeil (divCeil (6 * khL16 * hi16 * expSigned64UB (4 * khL16) (4 * lo16)) 1024) 1 * S12) V_lbN : ℕ) : ℝ) / (S12 : ℝ)) := by
    have hl0_le : (50 / 193 : ℝ) * h * ((d0_L : ℝ) / (S : ℝ)) ≤ (divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 50 * step16 * d0_L * S12) (b := 193 * 16 * S) (Nat.mul_pos (by omega) S_pos)) hS12.le
      exact (le_of_eq (by dsimp [h]; push_cast; field_simp [hS.ne', hS12.ne']; ring)).trans hc
    have hesq : Real.exp ((K_L : ℝ) * h) * Real.exp (-(lo16 : ℝ) / 32) ≤ (expSigned64UB (4 * khL16) (2 * lo16) : ℝ) / (S12 : ℝ) := by
      rw [hkhL_eq, ← Real.exp_add]
      have : (khL16 : ℝ) / 16 + -(lo16 : ℝ) / 32 = (((4 * khL16 : ℕ) : ℝ) - ((2 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
      rw [this]; exact expSigned64UB_sound (by omega)
    have hedel : Real.exp ((K_L : ℝ) * h) * Real.exp (-(lo16 : ℝ) / 16) ≤ (expSigned64UB (4 * khL16) (4 * lo16) : ℝ) / (S12 : ℝ) := by
      rw [hkhL_eq, ← Real.exp_add]
      have : (khL16 : ℝ) / 16 + -(lo16 : ℝ) / 16 = (((4 * khL16 : ℕ) : ℝ) - ((4 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
      rw [this]; exact expSigned64UB_sound (by omega)
    have hp1 : ((50 / 193 : ℝ) * h * L0_L * Real.sqrt (x : ℝ)) / (W * V_lb) ≤
        (divCeil (divCeil (6 * divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) *
          expSigned64UB (4 * khL16) (2 * lo16)) S12 * S12) V_lbN : ℝ) / (S12 : ℝ) := by
      rw [← div_div]
      refine div12_ceil_le (by dsimp [L0_L, h]; positivity) hVpos ?_ le_rfl
      rw [mul_div_assoc]
      have hcore : (50 / 193 : ℝ) * h * L0_L ≤
          ((divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) : ℝ) / (S12 : ℝ)) * Real.exp ((K_L : ℝ) * h) := by
        dsimp [L0_L]
        have h1 := mul_le_mul_of_nonneg_right hl0_le (Real.exp_pos ((K_L : ℝ) * h)).le
        linarith
      have hmul := mul_le_mul hcore hsq_div (by positivity) (by positivity)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) *
          expSigned64UB (4 * khL16) (2 * lo16)) (b := S12) (by unfold S12; omega)) hS12.le
      refine hmul.trans ?_
      have hrew : (divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) : ℝ) / (S12 : ℝ) *
            Real.exp ((K_L : ℝ) * h) * (6 * Real.exp (-(lo16 : ℝ) / 32)) =
          (6 * (divCeil (50 * step16 * d0_L * S12) (193 * 16 * S) : ℝ) / (S12 : ℝ)) *
            (Real.exp ((K_L : ℝ) * h) * Real.exp (-(lo16 : ℝ) / 32)) := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hesq (by positivity)).trans ((le_of_eq (by push_cast; ring)).trans hc)
    have hppole : feeL_pole / W ≤
        (divCeil (6 * 600000 * (S12 + divCeil (gL * S12) S) * expUB64 (2 * lo16)) S12 : ℝ) / (S12 : ℝ) := by
      dsimp only [feeL_pole]; rw [mul_div_assoc]
      have h1g : 1 + gLR ≤ ((S12 + divCeil (gL * S12) S : ℕ) : ℝ) / (S12 : ℝ) := by
        dsimp only [gLR]; rw [Nat.cast_add, add_div, div_self hS12.ne']
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := gL * S12) (b := S) S_pos) hS12.le
        exact add_le_add le_rfl ((le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc)
      have heLo2 : Real.exp (-(lo16 : ℝ) / 32) ≤ (expUB64 (2 * lo16) : ℝ) / (S12 : ℝ) := by
        have : -(lo16 : ℝ) / 32 = -((2 * lo16 : ℕ) : ℝ) / 64 := by push_cast; ring
        rw [this]; exact expUB64_sound _
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h1g (by norm_num : (0 : ℝ) ≤ 600000))
        (hsq_div.trans (mul_le_mul_of_nonneg_left heLo2 (by norm_num : (0 : ℝ) ≤ 6)))
        (by positivity) (by positivity)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * 600000 * (S12 + divCeil (gL * S12) S) * expUB64 (2 * lo16)) (b := S12) (by unfold S12; omega)) hS12.le
      exact hm1.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have hp2 : (Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4)) / (W * V_lb) ≤
        (divCeil (divCeil (divCeil (6 * khL16 * hi16 * expSigned64UB (4 * khL16) (4 * lo16)) 1024) 1 * S12) V_lbN : ℝ) / (S12 : ℝ) := by
      rw [← div_div]
      refine div12_ceil_le (by dsimp [h, hi]; positivity) hVpos ?_ le_rfl
      have h1 : Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4) / W =
          (Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4)) * (1 / W) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hinv_x (by dsimp [h, hi]; positivity : 0 ≤ Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4))
      have hrew : Real.exp ((K_L : ℝ) * h) * ((K_L : ℝ) * h) * (hi / 4) * (6 * Real.exp (-(lo16 : ℝ) / 16)) =
          (6 * (khL16 : ℝ) * (hi16 : ℝ) / 1024) * (Real.exp ((K_L : ℝ) * h) * Real.exp (-(lo16 : ℝ) / 16)) := by
        rw [hkhL_eq]; dsimp [hi]; ring
      rw [hrew] at h2
      have h3 := h2.trans (mul_le_mul_of_nonneg_left hedel (by positivity))
      have hdiv1 : divCeil (divCeil (6 * khL16 * hi16 * expSigned64UB (4 * khL16) (4 * lo16)) 1024) 1 =
          divCeil (6 * khL16 * hi16 * expSigned64UB (4 * khL16) (4 * lo16)) 1024 := by unfold divCeil; simp
      rw [hdiv1]
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * khL16 * hi16 * expSigned64UB (4 * khL16) (4 * lo16)) (b := 1024) (by decide)) hS12.le
      exact h3.trans ((le_of_eq (by push_cast; ring)).trans hc)
    dsimp only [feeL_noPole]; rw [add_div]; simp only [Nat.cast_add, add_div]; linarith

  have hfeeTriv : feeTriv / (W * V_lb) ≤
      (divCeil ((divCeil (300 * kR16 * expSigned64UB (4 * kR16) (2 * lo16)) (193 * 8) +
        divCeil (6 * 600001 * expUB64 (2 * lo16)) (if kAtriv16 ≤ 272 then SmallArithmetic.gridCut kAtriv16 else 24154952) +
        divCeil (6 * hi16 * expSigned64UB (4 * kR16) (4 * lo16)) 64) * S12) V_lbN : ℝ) / (S12 : ℝ) := by
    rw [← div_div]
    have haTriv_le : (if kAtriv16 ≤ 272 then SmallArithmetic.gridCut kAtriv16 else 24154952) ≤ A_triv :=
      cut_ge_gridCut_or_24M hAt72
    have haTriv_90 : 90 ≤ (if kAtriv16 ≤ 272 then SmallArithmetic.gridCut kAtriv16 else 24154952) := by
      by_cases h272 : kAtriv16 ≤ 272
      · rw [ite_eq_left h272, ← SmallArithmetic.gridCut_eq (by change 72 ≤ kAtriv16; omega) (by change kAtriv16 ≤ 272; omega)]
        exact cut_ge_90_of_ge_72 hAt72
      · rw [ite_eq_right h272]; omega
    generalize (if kAtriv16 ≤ 272 then SmallArithmetic.gridCut kAtriv16 else 24154952) = aTrivLb at haTriv_le haTriv_90 ⊢
    refine div12_ceil_le (by dsimp [feeTriv, hi]; have := Real.log_natCast_nonneg R; positivity) hVpos ?_ le_rfl
    have heRsq : Real.exp ((kR16 : ℝ) / 16) * Real.exp (-(lo16 : ℝ) / 32) ≤ (expSigned64UB (4 * kR16) (2 * lo16) : ℝ) / (S12 : ℝ) := by
      rw [← Real.exp_add]
      have : (kR16 : ℝ) / 16 + -(lo16 : ℝ) / 32 = (((4 * kR16 : ℕ) : ℝ) - ((2 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
      rw [this]; exact expSigned64UB_sound (by omega)
    have heRdel : Real.exp ((kR16 : ℝ) / 16) * Real.exp (-(lo16 : ℝ) / 16) ≤ (expSigned64UB (4 * kR16) (4 * lo16) : ℝ) / (S12 : ℝ) := by
      rw [← Real.exp_add]
      have : (kR16 : ℝ) / 16 + -(lo16 : ℝ) / 16 = (((4 * kR16 : ℕ) : ℝ) - ((4 * lo16 : ℕ) : ℝ)) / 64 := by push_cast; ring
      rw [this]; exact expSigned64UB_sound (by omega)
    have heLo2 : Real.exp (-(lo16 : ℝ) / 32) ≤ (expUB64 (2 * lo16) : ℝ) / (S12 : ℝ) := by
      have : -(lo16 : ℝ) / 32 = -((2 * lo16 : ℕ) : ℝ) / 64 := by push_cast; ring
      rw [this]; exact expUB64_sound _
    have ht1 : ((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) * Real.sqrt (x : ℝ)) / W ≤
        (divCeil (300 * kR16 * expSigned64UB (4 * kR16) (2 * lo16)) (193 * 8) : ℝ) / (S12 : ℝ) := by
      rw [mul_div_assoc]
      have h1 : (50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) ≤ (50 / 193 : ℝ) * (2 * ((kR16 : ℝ) / 16)) * Real.exp ((kR16 : ℝ) / 16) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hR_le_exp (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hsq_div (by positivity) (by positivity)
      have hrew : (50 / 193 : ℝ) * (2 * ((kR16 : ℝ) / 16)) * Real.exp ((kR16 : ℝ) / 16) * (6 * Real.exp (-(lo16 : ℝ) / 32)) =
          (300 * (kR16 : ℝ) / (193 * 8)) * (Real.exp ((kR16 : ℝ) / 16) * Real.exp (-(lo16 : ℝ) / 32)) := by ring
      rw [hrew] at h2
      have h3 := h2.trans (mul_le_mul_of_nonneg_left heRsq (by positivity))
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 300 * kR16 * expSigned64UB (4 * kR16) (2 * lo16)) (b := 193 * 8) (by omega)) hS12.le
      exact h3.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have ht2 : (((600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) / W ≤
        (divCeil (6 * 600001 * expUB64 (2 * lo16)) aTrivLb : ℝ) / (S12 : ℝ) := by
      rw [mul_div_assoc]
      have h1 : (600000 + 1 / 16 : ℝ) / (A_triv : ℝ) ≤ 600001 / (aTrivLb : ℝ) :=
        (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < aTrivLb by omega)) (by exact_mod_cast haTriv_le))
      have h2 := (mul_le_mul h1 hsq_div (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heLo2 (by norm_num : (0 : ℝ) ≤ 6)) (by positivity))
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * 600001 * expUB64 (2 * lo16)) (b := aTrivLb) (by omega)) hS12.le
      exact h2.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have ht3 : ((R : ℝ) * (hi / 4)) / W ≤ (divCeil (6 * hi16 * expSigned64UB (4 * kR16) (4 * lo16)) 64 : ℝ) / (S12 : ℝ) := by
      have h1 : (R : ℝ) * (hi / 4) / W = ((R : ℝ) * (hi / 4)) * (1 / W) := by ring
      rw [h1]
      have hhi_nn : 0 ≤ hi / 4 := by dsimp [hi]; positivity
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hR_le_exp hhi_nn) hinv_x (by positivity) (by positivity)
      have hrew : Real.exp ((kR16 : ℝ) / 16) * (hi / 4) * (6 * Real.exp (-(lo16 : ℝ) / 16)) =
          (6 * (hi16 : ℝ) / 64) * (Real.exp ((kR16 : ℝ) / 16) * Real.exp (-(lo16 : ℝ) / 16)) := by dsimp [hi]; ring
      rw [hrew] at h2
      have h3 := h2.trans (mul_le_mul_of_nonneg_left heRdel (by positivity))
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * hi16 * expSigned64UB (4 * kR16) (4 * lo16)) (b := 64) (by omega)) hS12.le
      exact h3.trans ((le_of_eq (by push_cast; ring)).trans hc)
    dsimp only [feeTriv]
    have hsp : (((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) + (600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) *
          Real.sqrt (x : ℝ) + (R : ℝ) * (hi / 4)) / W =
        ((50 / 193 : ℝ) * (2 * Real.log (R : ℝ)) * (R : ℝ) * Real.sqrt (x : ℝ)) / W +
        (((600000 + 1 / 16 : ℝ) / (A_triv : ℝ)) * Real.sqrt (x : ℝ)) / W + ((R : ℝ) * (hi / 4)) / W := by ring
    rw [hsp]; conv_rhs => simp only [Nat.cast_add, add_div]
    linarith

  have hpdeb : pdeb / (W * V_lb) ≤
      (divCeil ((divCeil (2081 * expUB64 (2 * lo16)) 1000 +
        divCeil (3 * hi16 * expUB64 ((8 * lo16) / 3)) 16 +
        divCeil (3 * hi16 * expUB64 (4 * lo16)) 32) * S12) V_lbN : ℝ) / (S12 : ℝ) := by
    rw [← div_div]
    refine div12_ceil_le (by dsimp [pdeb, hi]; have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity) hVpos ?_ le_rfl
    have heLo2 : Real.exp (-(lo16 : ℝ) / 32) ≤ (expUB64 (2 * lo16) : ℝ) / (S12 : ℝ) := by
      have : -(lo16 : ℝ) / 32 = -((2 * lo16 : ℕ) : ℝ) / 64 := by push_cast; ring
      rw [this]; exact expUB64_sound _
    have heLo1 : Real.exp (-(lo16 : ℝ) / 16) ≤ (expUB64 (4 * lo16) : ℝ) / (S12 : ℝ) := by
      have : -(lo16 : ℝ) / 16 = -((4 * lo16 : ℕ) : ℝ) / 64 := by push_cast; ring
      rw [this]; exact expUB64_sound _
    have hlog4 : Real.log 4 ≤ 1387 / 1000 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have ht1 : (Real.log 4 * Real.sqrt (x : ℝ) / 4) / W ≤ (divCeil (2081 * expUB64 (2 * lo16)) 1000 : ℝ) / (S12 : ℝ) := by
      have hrew : Real.log 4 * Real.sqrt (x : ℝ) / 4 / W = (Real.log 4 / 4) * (Real.sqrt (x : ℝ) / W) := by ring
      rw [hrew]
      have h1 := mul_le_mul (div_le_div_of_nonneg_right hlog4 (by norm_num : (0 : ℝ) ≤ 4)) hsq_div (by positivity) (by norm_num)
      have h2 := h1.trans (by
        have h3 : (1387 / 1000 / 4 : ℝ) * (6 * Real.exp (-(lo16 : ℝ) / 32)) ≤ (2081 / 1000 : ℝ) * ((expUB64 (2 * lo16) : ℝ) / (S12 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left heLo2 (by norm_num : (0 : ℝ) ≤ 2081 / 1000)
          linarith [Real.exp_pos (-(lo16 : ℝ) / 32)]
        exact h3)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 2081 * expUB64 (2 * lo16)) (b := 1000) (by omega)) hS12.le
      exact h2.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have ht2 : (2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi / 4) / W ≤ (divCeil (3 * hi16 * expUB64 ((8 * lo16) / 3)) 16 : ℝ) / (S12 : ℝ) := by
      have hrp : (x : ℝ) ^ (1 / 3 : ℝ) / (x : ℝ) = Real.exp (-(2 / 3 : ℝ) * Real.log (x : ℝ)) := by
        rw [Real.rpow_def_of_pos hxR]
        have hx_eq : (x : ℝ) = Real.exp (Real.log (x : ℝ)) := (Real.exp_log hxR).symm
        conv_lhs => rhs; rw [hx_eq]
        rw [← Real.exp_sub]; congr 1; ring
      have hexp23 : Real.exp (-(2 / 3 : ℝ) * Real.log (x : ℝ)) ≤ (expUB64 ((8 * lo16) / 3) : ℝ) / (S12 : ℝ) := by
        have hd : (((8 * lo16) / 3 : ℕ) : ℝ) / 64 ≤ (2 / 3 : ℝ) * ((lo16 : ℝ) / 16) := by
          have : 3 * ((8 * lo16) / 3) ≤ 8 * lo16 := Nat.mul_div_le (8 * lo16) 3
          have : (3 : ℝ) * (((8 * lo16) / 3 : ℕ) : ℝ) ≤ 8 * (lo16 : ℝ) := by exact_mod_cast this
          linarith
        exact (Real.exp_le_exp.mpr (by linarith)).trans (expUB64_sound _)
      have hrew : 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi / 4 / W = (3 * hi) * ((x : ℝ) ^ (1 / 3 : ℝ) / (x : ℝ)) := by dsimp [W]; ring
      rw [hrew, hrp]
      have h1 := mul_le_mul_of_nonneg_left hexp23 (by dsimp [hi]; positivity : 0 ≤ 3 * hi)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 3 * hi16 * expUB64 ((8 * lo16) / 3)) (b := 16) (by omega)) hS12.le
      exact h1.trans ((le_of_eq (by dsimp [hi]; push_cast; ring)).trans hc)
    have ht3 : (hi / 4) / W ≤ (divCeil (3 * hi16 * expUB64 (4 * lo16)) 32 : ℝ) / (S12 : ℝ) := by
      have hrew : hi / 4 / W = (hi / 4) * (1 / W) := by ring
      rw [hrew]
      have hhi_nn : 0 ≤ hi / 4 := by dsimp [hi]; positivity
      have h1 := (mul_le_mul_of_nonneg_left hinv_x hhi_nn).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heLo1 (by norm_num : (0 : ℝ) ≤ 6)) hhi_nn)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 3 * hi16 * expUB64 (4 * lo16)) (b := 32) (by omega)) hS12.le
      exact h1.trans ((le_of_eq (by dsimp [hi]; push_cast; ring)).trans hc)
    dsimp only [pdeb]
    have hsp : ((Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi) / 4 + hi / 4) / W =
        (Real.log 4 * Real.sqrt (x : ℝ) / 4) / W + (2 * (x : ℝ) ^ (1 / 3 : ℝ) * hi / 4) / W + (hi / 4) / W := by ring
    rw [hsp]; conv_rhs => simp only [Nat.cast_add, add_div]
    linarith

  have htailR : tailR / (W * V_lb) ≤
      (divCeil ((divCeil (301 * hi16 * expUB64 (4 * kR16)) 6400 +
        divCeil (601 * hi16 * expUB64 (2 * lo16)) 6400 +
        divCeil (6 * hi16 * expUB64 (4 * lo16)) 64) * S12) V_lbN : ℝ) / (S12 : ℝ) := by
    rw [← div_div]
    have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
      have : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
      linarith
    refine div12_ceil_le (by dsimp [tailR, hi]; positivity) hVpos ?_ le_rfl
    have heR : Real.exp (-(kR16 : ℝ) / 16) ≤ (expUB64 (4 * kR16) : ℝ) / (S12 : ℝ) := by
      have : -(kR16 : ℝ) / 16 = -((4 * kR16 : ℕ) : ℝ) / 64 := by push_cast; ring
      rw [this]; exact expUB64_sound _
    have heLo2 : Real.exp (-(lo16 : ℝ) / 32) ≤ (expUB64 (2 * lo16) : ℝ) / (S12 : ℝ) := by
      have : -(lo16 : ℝ) / 32 = -((2 * lo16 : ℕ) : ℝ) / 64 := by push_cast; ring
      rw [this]; exact expUB64_sound _
    have heLo1 : Real.exp (-(lo16 : ℝ) / 16) ≤ (expUB64 (4 * lo16) : ℝ) / (S12 : ℝ) := by
      have : -(lo16 : ℝ) / 16 = -((4 * lo16 : ℕ) : ℝ) / 64 := by push_cast; ring
      rw [this]; exact expUB64_sound _
    have ht1 : (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) * (hi / 4)) / W ≤ (divCeil (301 * hi16 * expUB64 (4 * kR16)) 6400 : ℝ) / (S12 : ℝ) := by
      have hx2 : ((x : ℝ) + 2) / W ≤ 602 / 100 := by
        dsimp [W]; rw [div_le_iff₀ (by positivity)]; linarith
      have hRinv : 1 / (4 * ((R : ℝ) - 1)) ≤ Real.exp (-(kR16 : ℝ) / 16) / 2 := by
        rw [neg_div, Real.exp_neg, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hrew : ((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) * (hi / 4) / W =
          (((x : ℝ) + 2) / W) * (1 / (4 * ((R : ℝ) - 1))) * (hi / 4) := by ring
      rw [hrew]
      have hhi_nn : 0 ≤ hi / 4 := by dsimp [hi]; positivity
      have h1 : (((x : ℝ) + 2) / W) * (1 / (4 * ((R : ℝ) - 1))) * (hi / 4) ≤
          (602 / 100 : ℝ) * (Real.exp (-(kR16 : ℝ) / 16) / 2) * (hi / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hx2 hRinv (by positivity) (by norm_num)) hhi_nn
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right heR (by norm_num)) (by norm_num)) hhi_nn)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 301 * hi16 * expUB64 (4 * kR16)) (b := 6400) (by omega)) hS12.le
      exact h2.trans ((le_of_eq (by dsimp [hi]; push_cast; ring)).trans hc)
    have ht2 : (Real.sqrt ((x : ℝ) + 2) * (hi / 4)) / W ≤ (divCeil (601 * hi16 * expUB64 (2 * lo16)) 6400 : ℝ) / (S12 : ℝ) := by
      have hsq2 : Real.sqrt ((x : ℝ) + 2) ≤ (601 / 600 : ℝ) * Real.sqrt (x : ℝ) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hxR.le]; nlinarith
      have hrew : Real.sqrt ((x : ℝ) + 2) * (hi / 4) / W = (Real.sqrt ((x : ℝ) + 2) / W) * (hi / 4) := by ring
      rw [hrew]
      have h1 : Real.sqrt ((x : ℝ) + 2) / W ≤ (601 / 100 : ℝ) * ((expUB64 (2 * lo16) : ℝ) / (S12 : ℝ)) := by
        have hstep1 : Real.sqrt ((x : ℝ) + 2) / W ≤ (601 / 600 : ℝ) * (Real.sqrt (x : ℝ) / W) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsq2 hW_pos.le
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hsq_div (by norm_num)).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left heLo2 (by norm_num))))
      have h2 := mul_le_mul_of_nonneg_right h1 (by dsimp [hi]; positivity : 0 ≤ hi / 4)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 601 * hi16 * expUB64 (2 * lo16)) (b := 6400) (by omega)) hS12.le
      exact h2.trans ((le_of_eq (by dsimp [hi]; push_cast; ring)).trans hc)
    have ht3 : (1 * (hi / 4)) / W ≤ (divCeil (6 * hi16 * expUB64 (4 * lo16)) 64 : ℝ) / (S12 : ℝ) := by
      have hrew : 1 * (hi / 4) / W = (hi / 4) * (1 / W) := by ring
      rw [hrew]
      have hhi_nn : 0 ≤ hi / 4 := by dsimp [hi]; positivity
      have h1 := (mul_le_mul_of_nonneg_left hinv_x hhi_nn).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heLo1 (by norm_num : (0 : ℝ) ≤ 6)) hhi_nn)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 6 * hi16 * expUB64 (4 * lo16)) (b := 64) (by omega)) hS12.le
      exact h1.trans ((le_of_eq (by dsimp [hi]; push_cast; ring)).trans hc)
    dsimp only [tailR]
    have hsp : (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * (hi / 4) / W =
        (((x : ℝ) + 2) / (4 * ((R : ℝ) - 1)) * (hi / 4)) / W +
        (Real.sqrt ((x : ℝ) + 2) * (hi / 4)) / W + (1 * (hi / 4)) / W := by ring
    rw [hsp]; conv_rhs => simp only [Nat.cast_add, add_div]
    linarith
  unfold ordMiscFeesNat12; dsimp only
  simp only [Nat.cast_add, add_div] at hfeeL ⊢
  dsimp only [khL16] at hfeeL
  linarith [hfeeL, hfeeTriv, hpdeb, htailR]
theorem checkOrdCellNat_sound (H : ChenMidRange.GRH) {cfg : RegimeStreamCert}
    (hreg : RegimeSnapValid cfg) {c : OrdCellCert}
    (hchk : checkOrdCellNat cfg c = true)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (c.lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (c.hi16 : ℝ) / 16) :
    ((c.ordLB8 : ℝ) / (S8 : ℝ)) * ((x : ℝ) / 6 * CellSpec.volume (CellSpec.cut (c.jzOrd * cfg.step16))) ≤
      ∑ p ∈ sifted x (CellSpec.cut (c.jzOrd * cfg.step16)),
        ordinaryWeight (CellSpec.cut c.ky16) (p + 2) (weight x p) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  unfold checkOrdCellNat at hchk; dsimp only at hchk
  set kz16 := c.jzOrd * cfg.step16
  set khL16 := c.K_L * cfg.step16
  by_cases h1 : 72 ≤ kz16 ∧ kz16 ≤ c.ky16 ∧ kz16 ≤ c.kAtriv16 ∧ c.kAtriv16 ≤ c.kR16 ∧ 72 ≤ c.kR16
  · rw [show (!(decide (72 ≤ kz16 ∧ kz16 ≤ c.ky16 ∧ kz16 ≤ c.kAtriv16 ∧ c.kAtriv16 ≤ c.kR16 ∧ 72 ≤ c.kR16))) = false by simp [h1], ite_eq_right (by decide)] at hchk
    by_cases h2 : c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600 ∧ 2 * c.kR16 ≤ 73600 ∧ khL16 ≤ 73600
    · rw [show (!(decide (c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600 ∧ 2 * c.kR16 ≤ 73600 ∧ khL16 ≤ 73600))) = false by simp [h2], ite_eq_right (by decide)] at hchk
      by_cases h3 : 2 * c.jzOrd ≤ c.K_L
      · rw [show (!(decide (2 * c.jzOrd ≤ c.K_L))) = false by simp [h3], ite_eq_right (by decide)] at hchk
        by_cases h4 : 4 * khL16 < 2 * c.lo16 + 65536 ∧ 4 * c.kR16 < 2 * c.lo16 + 65536
        · rw [show (!(decide (4 * khL16 < 2 * c.lo16 + 65536 ∧ 4 * c.kR16 < 2 * c.lo16 + 65536))) = false by simp [h4], ite_eq_right (by decide)] at hchk
          cases hsn : lookupSnap? cfg c.jzOrd with
          | none => simp [hsn] at hchk
          | some sn =>
            simp only [hsn] at hchk
            by_cases hVp : 0 < sn.volLB12
            · rw [show (!(decide (0 < sn.volLB12))) = false by simp [hVp], ite_eq_right (by decide)] at hchk
              cases hgp : lookupGap? sn false c.K_L with
              | none => simp [hgp] at hchk
              | some gL =>
                cases hm0 : lookupM0? sn false c.K_L with
                | none => simp [hgp, hm0] at hchk
                | some md =>
                  rcases md with ⟨m0_L, d0_L⟩
                  cases hqB : evalOrdBandListNat cfg.step16 c.lo16 c.hi16 sn.volLB12 kz16 false sn kz16 c.ky16 c.qBands with
                  | none => simp [hgp, hm0, hqB] at hchk
                  | some qP =>
                    rcases qP with ⟨qM12, qF12⟩
                    cases hsqB : evalOrdBandListNat cfg.step16 c.lo16 c.hi16 sn.volLB12 kz16 true sn kz16 c.kAtriv16 c.sqBands with
                    | none => simp [hgp, hm0, hqB, hsqB] at hchk
                    | some sqP =>
                      rcases sqP with ⟨sqM12, sqF12⟩
                      cases htr : sqTrivMainNat12 c.kAtriv16 with
                      | none => simp [hgp, hm0, hqB, hsqB, htr] at hchk
                      | some sqTriv12 =>
                        simp only [hgp, hm0, hqB, hsqB, htr, decide_eq_true_eq] at hchk
                        obtain ⟨hsn_m, hsn_jz⟩ := lookupSnap_mem hsn
                        have hsn_v := hreg.2 sn hsn_m
                        rw [hsn_jz] at hsn_v
                        obtain ⟨qg, hqg_m, hqg_u, hqg_k, hqg_l⟩ := lookupGap_mem hgp
                        obtain ⟨qm, hqm_m, hqm_u, hqm_k, hqm_M, hqm_D⟩ := lookupM0_mem hm0
                        have hgap_L := hsn_v.2.2.1 qg hqg_m; rw [hqg_u, hqg_k, hqg_l] at hgap_L
                        have hm0_L := hsn_v.2.2.2.1 qm hqm_m; rw [hqm_u, hqm_k, hqm_M, hqm_D] at hm0_L
                        have hkz_eq : sn.jz * cfg.step16 = kz16 := by rw [hsn_jz]
                        have hqB' : evalOrdBandListNat cfg.step16 c.lo16 c.hi16 sn.volLB12 (sn.jz * cfg.step16) false sn (sn.jz * cfg.step16) c.ky16 c.qBands = some (qM12, qF12) := by
                          rwa [hkz_eq]
                        have hsqB' : evalOrdBandListNat cfg.step16 c.lo16 c.hi16 sn.volLB12 (sn.jz * cfg.step16) true sn (sn.jz * cfg.step16) c.kAtriv16 c.sqBands = some (sqM12, sqF12) := by
                          rwa [hkz_eq]
                        obtain ⟨qObs, hqCov, hqVal, hqM, hqF⟩ :=
                          evalOrdBandListNat_sound H hreg hsn_m hx hlo hVp false c.qBands (sn.jz * cfg.step16) c.ky16 qM12 qF12 hqB'
                        obtain ⟨sqObs, hsqCov, hsqVal, hsqM, hsqF⟩ :=
                          evalOrdBandListNat_sound H hreg hsn_m hx hlo hVp true c.sqBands (sn.jz * cfg.step16) c.kAtriv16 sqM12 sqF12 hsqB'
                        rw [hkz_eq] at hqCov hqVal hsqCov hsqVal
                        simp only [Bool.false_eq_true, ↓reduceIte] at hqM hqF
                        simp only [↓reduceIte] at hsqM hsqF
                        have htr_b := sqTrivMainNat12_sound (kR16 := c.kR16) htr
                        have hmisc := ordMiscFeesNat12_sound (step16 := cfg.step16) (lo16 := c.lo16) (hi16 := c.hi16)
                          (kAtriv16 := c.kAtriv16) (kR16 := c.kR16) (K_L := c.K_L) (gL := gL) (d0_L := d0_L)
                          (V_lbN := sn.volLB12) hx hlo (by omega) h1.2.2.2.2 hVp h4.1 h4.2
                        have hR_log : 2 * Real.log (CellSpec.cut c.kR16 : ℝ) ≤ 4600 := by
                          have hR90 := cut_ge_90_of_ge_72 h1.2.2.2.2
                          have hfl : (CellSpec.cut c.kR16 : ℝ) ≤ Real.exp ((c.kR16 : ℝ) / 16) := by
                            unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
                          have hl := (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < CellSpec.cut c.kR16 by omega))).mpr hfl
                          have h2R : ((2 * c.kR16 : ℕ) : ℝ) ≤ 73600 := by exact_mod_cast h2.2.2.1
                          push_cast at h2R; linarith
                        have hfalse_L : ∀ p ∈ sievePrimes (CellSpec.cut kz16), 2 * exactDeg cfg.step16 p ≤ c.K_L := fun p hp => by
                          have hpm := mem_sievePrimes.mp hp
                          have hle := exactDeg_le_of_le_cut hreg.1 (by omega) hpm.1.2
                          omega
                        have hKL46 : (c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16) ≤ 4600 := by
                          have h1' : (khL16 : ℝ) ≤ 73600 := by exact_mod_cast h2.2.2.2
                          dsimp [khL16] at h1'; push_cast at h1'; linarith
                        have hhi46 : (c.hi16 : ℝ) / 16 ≤ 4600 := by
                          have : (c.hi16 : ℝ) ≤ 73600 := by exact_mod_cast h2.2.1
                          linarith
                        have hz19 : 19 ≤ CellSpec.cut kz16 := by have := cut_ge_90_of_ge_72 h1.1; omega
                        refine mid_ordinary_cell_lb H (exactDeg cfg.step16) hx hhi hhi46 hz19
                          (cut_mono_16 h1.2.1) (cut_mono_16 h1.2.2.1) (cut_mono_16 h1.2.2.2.1) hR_log
                          hsn_v.1 (div_pos (by exact_mod_cast hVp) hS12) (by positivity) (by positivity)
                          (exactDeg_sievePrimes_anti _ _) (fun _ _ => exactDeg_log_le hreg.1)
                          hfalse_L hKL46 hgap_L hm0_L.2
                          qObs sqObs hqCov hqVal hsqCov hsqVal htr_b ?_
                        dsimp only
                        have hord_eq : (c.ordLB8 : ℝ) / (S8 : ℝ) = ((c.ordLB8 * 10000 : ℕ) : ℝ) / (S12 : ℝ) := by
                          unfold S12 S8; push_cast; ring
                        have hgL_le : (gL : ℝ) / (S : ℝ) ≤ (divCeil (gL * S12) S : ℝ) / (S12 : ℝ) := by
                          have hc := div_le_div_of_nonneg_right (divCeil_sound (a := gL * S12) (b := S) S_pos) hS12.le
                          exact (le_of_eq (by push_cast; field_simp [hS.ne', hS12.ne'])).trans hc
                        have hsqT_le : ((sqTriv12 : ℝ) / (S12 : ℝ)) / ((sn.volLB12 : ℝ) / (S12 : ℝ)) ≤
                            (divCeil (sqTriv12 * S12) sn.volLB12 : ℝ) / (S12 : ℝ) :=
                          div12_ceil_le (by positivity) hVp le_rfl le_rfl
                        have hqM2 : (qObs.map ordQBandMain).sum / 2 ≤ (divCeil qM12 2 : ℝ) / (S12 : ℝ) :=
                          (div_le_div_of_nonneg_right hqM (by norm_num)).trans
                            ((le_of_eq (by rw [div_right_comm]; push_cast; rfl)).trans
                              (div_le_div_of_nonneg_right (divCeil_sound (a := qM12) (b := 2) (by decide)) hS12.le))
                        have hqF2 : ((qObs.map (ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum / 2) /
                              (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
                            ((qObs.map (ordQBandFeePole (x : ℝ))).sum / 2) / ((x : ℝ) / 6) ≤ (divCeil qF12 2 : ℝ) / (S12 : ℝ) := by
                          have hhalf := div_le_div_of_nonneg_right hqF (by norm_num : (0 : ℝ) ≤ 2)
                          have hrew : ((qObs.map (ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum / 2) /
                                (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
                              ((qObs.map (ordQBandFeePole (x : ℝ))).sum / 2) / ((x : ℝ) / 6) =
                              ((qObs.map (ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum /
                                (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
                              (qObs.map (ordQBandFeePole (x : ℝ))).sum / ((x : ℝ) / 6)) / 2 := by ring
                          rw [hrew]
                          exact hhalf.trans ((le_of_eq (by rw [div_right_comm]; push_cast; rfl)).trans
                            (div_le_div_of_nonneg_right (divCeil_sound (a := qF12) (b := 2) (by decide)) hS12.le))
                        have hchkR : ((c.ordLB8 * 10000 : ℕ) : ℝ) / (S12 : ℝ) +
                            ((divCeil (gL * S12) S : ℝ) / (S12 : ℝ) + (divCeil qM12 2 : ℝ) / (S12 : ℝ) +
                              (sqM12 : ℝ) / (S12 : ℝ) + (divCeil (sqTriv12 * S12) sn.volLB12 : ℝ) / (S12 : ℝ) +
                              (divCeil qF12 2 : ℝ) / (S12 : ℝ) + (sqF12 : ℝ) / (S12 : ℝ) +
                              (ordMiscFeesNat12 cfg.step16 c.lo16 c.hi16 c.kAtriv16 c.kR16 c.K_L gL d0_L sn.volLB12 : ℝ) / (S12 : ℝ)) ≤ 1 := by
                          have hleR : ((c.ordLB8 * 10000 + (divCeil (gL * S12) S + divCeil qM12 2 + sqM12 +
                              divCeil (sqTriv12 * S12) sn.volLB12 + divCeil qF12 2 + sqF12 +
                              ordMiscFeesNat12 cfg.step16 c.lo16 c.hi16 c.kAtriv16 c.kR16 c.K_L gL d0_L sn.volLB12) : ℕ) : ℝ) ≤ (S12 : ℝ) := by
                            exact_mod_cast hchk
                          have hd := (div_le_one hS12).mpr hleR
                          simp only [Nat.cast_add, add_div] at hd
                          linarith
                        have hsplitF :
                            ((((50 / 193 : ℝ) * ((cfg.step16 : ℝ) / 16) * (((d0_L : ℝ) / (S : ℝ)) * Real.exp ((c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16))) * Real.sqrt (x : ℝ) +
                                Real.exp ((c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16)) * ((c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16)) * ((c.hi16 : ℝ) / 16 / 4)) +
                              (qObs.map (ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum / 2 +
                              (sqObs.map (ordSqBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum +
                              ((((50 / 193 : ℝ) * (2 * Real.log (CellSpec.cut c.kR16 : ℝ)) * (CellSpec.cut c.kR16 : ℝ) +
                                (600000 + 1 / 16 : ℝ) / (CellSpec.cut c.kAtriv16 : ℝ)) * Real.sqrt (x : ℝ)) + (CellSpec.cut c.kR16 : ℝ) * ((c.hi16 : ℝ) / 16 / 4)) +
                              ((Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * ((c.hi16 : ℝ) / 16)) / 4 + ((c.hi16 : ℝ) / 16) / 4) +
                              (((x : ℝ) + 2) / (4 * ((CellSpec.cut c.kR16 : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * ((c.hi16 : ℝ) / 16 / 4)) /
                             (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ)))) +
                            (((600000 : ℝ) * (1 + (gL : ℝ) / (S : ℝ)) * Real.sqrt (x : ℝ) +
                              (qObs.map (ordQBandFeePole (x : ℝ))).sum / 2 +
                              (sqObs.map (ordSqBandFeePole (x : ℝ))).sum) / ((x : ℝ) / 6)) =
                            (((((50 / 193 : ℝ) * ((cfg.step16 : ℝ) / 16) * (((d0_L : ℝ) / (S : ℝ)) * Real.exp ((c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16))) * Real.sqrt (x : ℝ) +
                                Real.exp ((c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16)) * ((c.K_L : ℝ) * ((cfg.step16 : ℝ) / 16)) * ((c.hi16 : ℝ) / 16 / 4)) +
                              ((((50 / 193 : ℝ) * (2 * Real.log (CellSpec.cut c.kR16 : ℝ)) * (CellSpec.cut c.kR16 : ℝ) +
                                (600000 + 1 / 16 : ℝ) / (CellSpec.cut c.kAtriv16 : ℝ)) * Real.sqrt (x : ℝ)) + (CellSpec.cut c.kR16 : ℝ) * ((c.hi16 : ℝ) / 16 / 4)) +
                              ((Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * ((c.hi16 : ℝ) / 16)) / 4 + ((c.hi16 : ℝ) / 16) / 4) +
                              (((x : ℝ) + 2) / (4 * ((CellSpec.cut c.kR16 : ℝ) - 1)) + Real.sqrt ((x : ℝ) + 2) + 1) * ((c.hi16 : ℝ) / 16 / 4)) /
                             (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ)))) +
                             ((600000 : ℝ) * (1 + (gL : ℝ) / (S : ℝ)) * Real.sqrt (x : ℝ)) / ((x : ℝ) / 6)) +
                            (((qObs.map (ordQBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum / 2) /
                              (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
                             ((qObs.map (ordQBandFeePole (x : ℝ))).sum / 2) / ((x : ℝ) / 6)) +
                            ((sqObs.map (ordSqBandFeeNoPole ((cfg.step16 : ℝ) / 16) ((c.hi16 : ℝ) / 16) (x : ℝ))).sum /
                              (((x : ℝ) / 6) * ((sn.volLB12 : ℝ) / (S12 : ℝ))) +
                             (sqObs.map (ordSqBandFeePole (x : ℝ))).sum / ((x : ℝ) / 6)) := by ring
                        rw [hord_eq]
                        linarith [hgL_le, hqM2, hsqM, hsqT_le, hqF2, hsqF, hmisc, hchkR, hsplitF]
            · rw [show (!(decide (0 < sn.volLB12))) = true by simp [hVp], ite_eq_left rfl] at hchk; simp at hchk
        · rw [show (!(decide (4 * khL16 < 2 * c.lo16 + 65536 ∧ 4 * c.kR16 < 2 * c.lo16 + 65536))) = true by simp [h4], ite_eq_left rfl] at hchk; simp at hchk
      · rw [show (!(decide (2 * c.jzOrd ≤ c.K_L))) = true by simp [h3], ite_eq_left rfl] at hchk; simp at hchk
    · rw [show (!(decide (c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600 ∧ 2 * c.kR16 ≤ 73600 ∧ khL16 ≤ 73600))) = true by simp [h2], ite_eq_left rfl] at hchk; simp at hchk
  · rw [show (!(decide (72 ≤ kz16 ∧ kz16 ≤ c.ky16 ∧ kz16 ≤ c.kAtriv16 ∧ c.kAtriv16 ≤ c.kR16 ∧ 72 ≤ c.kR16))) = true by simp [h1], ite_eq_left rfl] at hchk; simp at hchk
end MidZoneOrdCheck
namespace MidZoneSwCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto SwitchedLinearCheckProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneSwCell MidZoneNatLib MidZoneStreamCheck MidZoneOrdCheck
open scoped Classical
theorem list_getLast!_cons {α : Type*} [Inhabited α] {a : α} {l : List α} (h : l ≠ []) :
    (a :: l).getLast! = l.getLast! := by
  cases l with
  | nil => exact absurd rfl h
  | cons b t => rfl
theorem list_getLast!_mem {α : Type*} [Inhabited α] :
    ∀ {l : List α}, l ≠ [] → l.getLast! ∈ l
  | [], h => absurd rfl h
  | [a], _ => List.mem_cons_self
  | a :: b :: t, _ => by
    rw [list_getLast!_cons (List.cons_ne_nil b t)]
    exact List.mem_cons_of_mem a (list_getLast!_mem (List.cons_ne_nil b t))
theorem list_getElem_last {α : Type*} [Inhabited α] :
    ∀ (l : List α) (h : l ≠ []),
      l[l.length - 1]'(by cases l with | nil => exact absurd rfl h | cons _ _ => simp) = l.getLast!
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: t, _ => by
    rw [list_getLast!_cons (List.cons_ne_nil b t)]
    simpa using list_getElem_last (b :: t) (List.cons_ne_nil b t)
theorem finset_sum_le_of_ne_zero {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ t, 0 ≤ f a) (hsub : ∀ a ∈ s, f a ≠ 0 → a ∈ t) :
    ∑ a ∈ s, f a ≤ ∑ a ∈ t, f a := by
  rw [← Finset.sum_filter_ne_zero s]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => let h := Finset.mem_filter.mp ha; hsub a h.1 h.2)
    (fun a ha _ => hf a ha)
private theorem sieveProduct_nonneg_of_le_one {g : ℕ → ℝ} :
    ∀ {ps : List ℕ}, (∀ p ∈ ps, g p ≤ 1) → 0 ≤ ChenSections.UpperMass.sieveProduct g ps
  | [], _ => by simp [ChenSections.UpperMass.sieveProduct]
  | p :: rest, h => by
    simp only [ChenSections.UpperMass.sieveProduct]
    exact mul_nonneg (sub_nonneg.mpr (h p List.mem_cons_self))
      (sieveProduct_nonneg_of_le_one fun q hq => h q (List.mem_cons_of_mem _ hq))
theorem stoppedRow_true_mass_nonneg (passes : List ℕ → ℕ → Bool) (z_cut : ℕ) :
    0 ≤ (stoppedRow passes true z_cut).mass := by
  rw [stoppedRow_mass]; simp only [ite_true]
  have hdecomp := (ChenSections.UpperMass.firstRejectionDecomposition primeDensity passes (sievePrimes z_cut) []).1
  have hg0 : ∀ p ∈ sievePrimes z_cut, 0 ≤ primeDensity p := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; exact div_nonneg zero_le_one (by linarith)
  have hg1 : ∀ p ∈ sievePrimes z_cut, primeDensity p ≤ 1 := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; rw [div_le_one (by linarith)]; linarith
  have hsp : 0 ≤ ChenSections.UpperMass.sieveProduct primeDensity (sievePrimes z_cut) :=
    sieveProduct_nonneg_of_le_one hg1
  have hrej : 0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes (sievePrimes z_cut) []).1 := by
    have haux : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 ≤ primeDensity p) → (∀ p ∈ ps, primeDensity p ≤ 1) →
        ∀ sel, 0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes ps sel).1 ∧
          0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes ps sel).2 := by
      intro ps
      induction ps with
      | nil => intro _ _ _; simp [ChenSections.UpperMass.rejectedMass]
      | cons a t ih =>
        intro h0 h1 sel
        have ht0 : ∀ p ∈ t, 0 ≤ primeDensity p := fun p hp => h0 p (List.mem_cons_of_mem _ hp)
        have ht1 : ∀ p ∈ t, primeDensity p ≤ 1 := fun p hp => h1 p (List.mem_cons_of_mem _ hp)
        simp only [ChenSections.UpperMass.rejectedMass]
        constructor
        · refine add_nonneg (ih ht0 ht1 sel).1 ?_
          split_ifs
          · exact mul_nonneg (h0 a List.mem_cons_self) (ih ht0 ht1 (a :: sel)).2
          · exact mul_nonneg (h0 a List.mem_cons_self) (sieveProduct_nonneg_of_le_one ht1)
        · exact add_nonneg (ih ht0 ht1 sel).2 (mul_nonneg (h0 a List.mem_cons_self) (ih ht0 ht1 (a :: sel)).1)
    exact (haux (sievePrimes z_cut) hg0 hg1 []).1
  linarith
def abelStepsNatOk : Bool :=
  decide (abelStepsNat.length = 40) &&
  (let t0 := abelStepsNat.getD 0 (0, 0, 0)
   decide ((t0.1 : ℚ) / 4 = (abelNodeAt 0).T ∧
           (t0.2.1 : ℚ) / 10000 = (abelNodeAt 1).cN ∧
           (t0.2.2 : ℚ) / 10000 = (abelNodeAt 1).bN)) &&
  (List.range 39).all (fun k =>
    let tk := abelStepsNat.getD (k + 1) (0, 0, 0)
    decide ((tk.1 : ℚ) / 4 = (abelNodeAt (k + 1)).T ∧
            (tk.2.1 : ℚ) / 10000 = (abelNodeAt (k + 2)).cN - (abelNodeAt (k + 1)).cN ∧
            (tk.2.2 : ℚ) / 10000 = (abelNodeAt (k + 2)).bN - (abelNodeAt (k + 1)).bN))
private theorem abelStepsNat_checked : abelStepsNatOk = true := by decide +kernel
theorem sn_eq (n : ℕ) (k : ℕ → ℕ) : sn n k = k n := by
  cases n <;> rfl
private theorem snP_eq (n : ℕ) (k : ℕ → ℕ × ℕ) : snP n k = k n := by
  cases n <;> rfl
private theorem snB_eq (n : ℕ) (k : ℕ → Bool) : snB n k = k n := by
  cases n <;> rfl
theorem snO_eq (n : ℕ) (k : ℕ → Option ℕ) : snO n k = k n := by
  cases n <;> rfl
def trapEnvNat12 (lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2 t4 : ℕ) : ℕ :=
  if t4 = 0 then I0_12
  else
    let p1 := min p1Cap (divCeil (524288 * S12) (d1 * lo256 * t4))
    let p2 := min p2Cap (divCeil (524288 * S12) (a256 * a256 * t4))
    let p3 := min p3Cap (divCeil (524288 * hi256 * S12) (d2 * b256 * b256 * t4))
    min I0_12 (divCeil (4 * (p1 + p2 + p3)) t4)
def abelSumPairAux (env : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], sA, sB => (sA, sB)
  | (t4, dc, db) :: rest, sA, sB =>
    let e := env t4
    abelSumPairAux env rest (sA + divCeil (e * dc) 10000) (sB + divCeil (e * db) 10000)
def linearBoundNat12 (lo256 a256 b256 hi256 : ℕ) : ℕ × ℕ :=
  let d1 := a256 - lo256
  let d2 := hi256 - b256
  let l_ba := logRatUB12 a256 b256
  let l_hb := logRatUB12 b256 hi256
  let l_al := logRatLB12 lo256 a256
  let I0_12 := (l_ba + divCeil (hi256 * l_hb) d2) - (lo256 * l_al) / d1
  let V2_12 :=
    divCeil (131072 * S12) (d1 * lo256) +
    divCeil (131072 * S12) (a256 * a256) +
    divCeil (131072 * hi256 * S12) (d2 * b256 * b256)
  let p1Cap := divCeil (256 * S12) a256
  let p2Cap := divCeil (256 * (b256 - a256) * S12) (a256 * b256)
  let p3Cap := divCeil (256 * S12) b256
  let env := trapEnvNat12 lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2
  let sums := abelSumPairAux env abelStepsNat 0 0
  let ct12 := divCeil V2_12 2457
  let ctB12 := divCeil (ct12 * 955245) 100000
  let eL12 := divCeil (100000 * expUB64 ((3 * lo256) / 16)) 628318
  let A12 := sums.1 + ct12 + divCeil (eL12 * (10 * (I0_12 + V2_12))) S12
  let eHalf12 := expUB64 (lo256 / 8)
  let eL_B_fac12 := divCeil (1909862 * I0_12) 10000 + 210 * V2_12
  let B12 :=
    sums.2 + ctB12 +
    divCeil (I0_12 * eHalf12) S12 +
    divCeil (eL12 * eL_B_fac12) S12 +
    divCeil (logRatUB12 lo256 hi256) 2 +
    23000000000 +
    divCeil (7 * expUB64 (lo256 / 24)) 10 +
    divCeil (21 * expUB64 (lo256 / 16)) 10
  (A12, B12)
noncomputable def linA_exact (lo a b hi : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 40,
    (SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt k).T : ℝ) -
     SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt (k + 1)).T : ℝ)) *
      ((abelNodeAt (k + 1)).cN : ℝ)) +
  SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt 40).T : ℝ) *
    ((abelNodeAt 40).cN : ℝ) +
  (5 / 3 : ℝ) * SwitchedSpectralCoreProto.trapV2 lo a b hi / (((abelNodeAt 40).T : ℝ) - 1) +
  ((1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo)) *
    (10 * (SwitchedSpectralCoreProto.trapI0 lo a b hi + SwitchedSpectralCoreProto.trapV2 lo a b hi))
noncomputable def linB_exact (lo a b hi : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 40,
    (SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt k).T : ℝ) -
     SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt (k + 1)).T : ℝ)) *
      ((abelNodeAt (k + 1)).bN : ℝ)) +
  SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt 40).T : ℝ) *
    ((abelNodeAt 40).bN : ℝ) +
  ((5 / 3 : ℝ) * SwitchedSpectralCoreProto.trapV2 lo a b hi / (((abelNodeAt 40).T : ℝ) - 1)) *
    (Real.log (1 + ((abelNodeAt 40).T : ℝ) / 4) + 262 / 100) +
  SwitchedSpectralCoreProto.trapI0 lo a b hi * Real.exp (-(1 / 2 : ℝ) * lo) +
  ((1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo)) *
    (180 * (SwitchedSpectralCoreProto.trapI0 lo a b hi + SwitchedSpectralCoreProto.trapV2 lo a b hi) +
     10 * (SwitchedSpectralCoreProto.trapI0 lo a b hi * Real.log 3 +
       3 * SwitchedSpectralCoreProto.trapV2 lo a b hi)) +
  ((1 / 2 : ℝ) * Real.log (hi / lo) + 23 / 1000 +
    (7 / 10 : ℝ) * Real.exp (-lo / 6) + (21 / 10 : ℝ) * Real.exp (-lo / 4))
private theorem abelSumPairAux_eq (env : ℕ → ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (sA sB : ℕ),
      abelSumPairAux env L sA sB =
        (sA + (L.map fun t => divCeil (env t.1 * t.2.1) 10000).sum,
         sB + (L.map fun t => divCeil (env t.1 * t.2.2) 10000).sum) := by
  intro L
  induction L with
  | nil => intro sA sB; simp [abelSumPairAux]
  | cons hd tl ih =>
    intro sA sB
    rcases hd with ⟨t4, dc, db⟩
    simp only [abelSumPairAux, List.map_cons, List.sum_cons]
    rw [ih]
    exact Prod.ext (by omega) (by omega)
private theorem list_sum_map_eq_finset {α : Type*} (d : α) (f : α → ℝ) :
    ∀ (L : List α), (L.map f).sum = ∑ k ∈ Finset.range L.length, f (L.getD k d)
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', list_sum_map_eq_finset d f t]
    simp [List.getD, add_comm]
private theorem list_sum_natCast_div {α : Type*} (c : ℝ) (f : α → ℕ) :
    ∀ (L : List α), (((L.map f).sum : ℕ) : ℝ) / c = (L.map fun x => (f x : ℝ) / c).sum
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, list_sum_natCast_div c f t]
private theorem nat_sub_ge_sub (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]; push_cast
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
    linarith
private theorem exp_neg_div_le_expUB64 {n q d : ℕ} (hd : 0 < d) (h : q * d ≤ 64 * n) :
    Real.exp (-(n : ℝ) / (d : ℝ)) ≤ (expUB64 q : ℝ) / (S12 : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : -(n : ℝ) / (d : ℝ) ≤ -(q : ℝ) / 64 := by
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hdR]
    have hR : (q : ℝ) * (d : ℝ) ≤ 64 * (n : ℝ) := by exact_mod_cast h
    linarith
  exact (Real.exp_le_exp.mpr h1).trans (expUB64_sound q)
private theorem log_three_le_nat12 : Real.log (3 : ℝ) ≤ 109862 / 100000 := by
  have h := (logRat12_sound (a := 1) (b := 3) (by decide) (by decide) (by decide)).2
  have hdec : logRatUB12 1 3 ≤ 1098620000000 := by decide +kernel
  have hdecR : (logRatUB12 1 3 : ℝ) / (S12 : ℝ) ≤ 109862 / 100000 := by
    have : (logRatUB12 1 3 : ℝ) ≤ 1098620000000 := by exact_mod_cast hdec
    unfold S12; push_cast; linarith
  simpa using h.trans hdecR
private theorem log_1025_le_nat12 : Real.log (1025 : ℝ) ≤ 693245 / 100000 := by
  have h := (logRat12_sound (a := 1) (b := 1025) (by decide) (by decide) (by decide)).2
  have hdec : logRatUB12 1 1025 ≤ 6932450000000 := by decide +kernel
  have hdecR : (logRatUB12 1 1025 : ℝ) / (S12 : ℝ) ≤ 693245 / 100000 := by
    have : (logRatUB12 1 1025 : ℝ) ≤ 6932450000000 := by exact_mod_cast hdec
    unfold S12; push_cast; linarith
  simpa using h.trans hdecR
private theorem min_div_S12 (u v : ℕ) :
    min ((u : ℝ) / (S12 : ℝ)) ((v : ℝ) / (S12 : ℝ)) = ((min u v : ℕ) : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  rcases le_total u v with h | h
  · rw [Nat.min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hS12.le)]
  · rw [Nat.min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hS12.le)]
theorem linearBoundNat12_sound {lo256 a256 b256 hi256 : ℕ}
    (h14 : 3584 ≤ lo256) (h1 : lo256 < a256) (h2 : a256 ≤ b256) (h3 : b256 < hi256)
    (hcap : hi256 ≤ 2 ^ 25 * lo256) :
    let lo : ℝ := (lo256 : ℝ) / 256
    let a : ℝ := (a256 : ℝ) / 256
    let b : ℝ := (b256 : ℝ) / 256
    let hi : ℝ := (hi256 : ℝ) / 256
    let res := linearBoundNat12 lo256 a256 b256 hi256
    linA_exact lo a b hi ≤ (res.1 : ℝ) / (S12 : ℝ) ∧
    linB_exact lo a b hi ≤ (res.2 : ℝ) / (S12 : ℝ) := by
  intro lo a b hi res
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS12_nat : 0 < S12 := by unfold S12; decide
  have hlo_pos_n : 0 < lo256 := by omega
  have ha_pos_n : 0 < a256 := by omega
  have hb_pos_n : 0 < b256 := by omega
  have hhi_pos_n : 0 < hi256 := by omega
  set d1 := a256 - lo256
  set d2 := hi256 - b256
  have hd1_pos_n : 0 < d1 := by omega
  have hd2_pos_n : 0 < d2 := by omega
  have hloR : (0 : ℝ) < lo := by dsimp [lo]; positivity
  have haR : (0 : ℝ) < a := by dsimp [a]; positivity
  have hbR : (0 : ℝ) < b := by dsimp [b]; positivity
  have hhiR : (0 : ℝ) < hi := by dsimp [hi]; positivity
  have hlo256R : (0 : ℝ) < (lo256 : ℝ) := by exact_mod_cast hlo_pos_n
  have ha256R : (0 : ℝ) < (a256 : ℝ) := by exact_mod_cast ha_pos_n
  have hb256R : (0 : ℝ) < (b256 : ℝ) := by exact_mod_cast hb_pos_n
  have hhi256R : (0 : ℝ) < (hi256 : ℝ) := by exact_mod_cast hhi_pos_n
  have hd1R : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1_pos_n
  have hd2R : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast hd2_pos_n
  have h1R : lo < a := div_lt_div_of_pos_right (by exact_mod_cast h1) (by norm_num)
  have h2R : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)
  have h3R : b < hi := div_lt_div_of_pos_right (by exact_mod_cast h3) (by norm_num)
  have hd1_eq : a - lo = (d1 : ℝ) / 256 := by dsimp [a, lo, d1]; rw [Nat.cast_sub h1.le]; ring
  have hd2_eq : hi - b = (d2 : ℝ) / 256 := by dsimp [hi, b, d2]; rw [Nat.cast_sub h3.le]; ring
  have hba_eq : b / a = (b256 : ℝ) / (a256 : ℝ) := by dsimp [a, b]; field_simp
  have hhb_eq : hi / b = (hi256 : ℝ) / (b256 : ℝ) := by dsimp [hi, b]; field_simp
  have hal_eq : a / lo = (a256 : ℝ) / (lo256 : ℝ) := by dsimp [a, lo]; field_simp
  have hhl_eq : hi / lo = (hi256 : ℝ) / (lo256 : ℝ) := by dsimp [hi, lo]; field_simp
  have hl_ba := (logRat12_sound ha_pos_n h2 (by nlinarith : b256 ≤ 2 ^ 25 * a256)).2
  have hl_hb := (logRat12_sound hb_pos_n h3.le (by nlinarith : hi256 ≤ 2 ^ 25 * b256)).2
  have hl_al := (logRat12_sound hlo_pos_n h1.le (by nlinarith : a256 ≤ 2 ^ 25 * lo256)).1
  have hl_hl := (logRat12_sound hlo_pos_n (by omega : lo256 ≤ hi256) hcap).2
  set l_ba := logRatUB12 a256 b256
  set l_hb := logRatUB12 b256 hi256
  set l_al := logRatLB12 lo256 a256
  set I0_12 := (l_ba + divCeil (hi256 * l_hb) d2) - (lo256 * l_al) / d1
  set V2_12 :=
    divCeil (131072 * S12) (d1 * lo256) +
    divCeil (131072 * S12) (a256 * a256) +
    divCeil (131072 * hi256 * S12) (d2 * b256 * b256)
  set p1Cap := divCeil (256 * S12) a256
  set p2Cap := divCeil (256 * (b256 - a256) * S12) (a256 * b256)
  set p3Cap := divCeil (256 * S12) b256
  set env := trapEnvNat12 lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2
  have hI0_nn : 0 ≤ SwitchedSpectralCoreProto.trapI0 lo a b hi :=
    SwitchedSpectralCoreProto.trapI0_nonneg hloR h1R h2R h3R
  have hV2_nn : 0 ≤ SwitchedSpectralCoreProto.trapV2 lo a b hi :=
    SwitchedSpectralCoreProto.trapV2_nonneg hloR h1R h2R h3R
  have hI0_le : SwitchedSpectralCoreProto.trapI0 lo a b hi ≤ (I0_12 : ℝ) / (S12 : ℝ) := by
    unfold SwitchedSpectralCoreProto.trapI0
    rw [hba_eq, hhb_eq, hal_eq, hd1_eq, hd2_eq]
    have ht2_eq : hi / ((d2 : ℝ) / 256) = (hi256 : ℝ) / (d2 : ℝ) := by dsimp [hi]; field_simp [hd2R.ne']
    have ht3_eq : lo / ((d1 : ℝ) / 256) = (lo256 : ℝ) / (d1 : ℝ) := by dsimp [lo]; field_simp [hd1R.ne']
    rw [ht2_eq, ht3_eq]
    have ht2 : ((hi256 : ℝ) / (d2 : ℝ)) * Real.log ((hi256 : ℝ) / (b256 : ℝ)) ≤
        (divCeil (hi256 * l_hb) d2 : ℝ) / (S12 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hl_hb (div_nonneg hhi256R.le hd2R.le)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := hi256 * l_hb) (b := d2) hd2_pos_n) hS12.le
      exact hm.trans ((le_of_eq (by push_cast; field_simp [hd2R.ne', hS12.ne'])).trans hc)
    have ht3 : ((((lo256 * l_al) / d1 : ℕ) : ℝ) / (S12 : ℝ)) ≤
        ((lo256 : ℝ) / (d1 : ℝ)) * Real.log ((a256 : ℝ) / (lo256 : ℝ)) := by
      have hf := div_le_div_of_nonneg_right (divFloor_sound (a := lo256 * l_al) (b := d1) hd1_pos_n) hS12.le
      have hm := mul_le_mul_of_nonneg_left hl_al (div_nonneg hlo256R.le hd1R.le)
      exact (hf.trans_eq (by push_cast; field_simp [hd1R.ne', hS12.ne'])).trans hm
    have hsub : (((l_ba + divCeil (hi256 * l_hb) d2 : ℕ) : ℝ) - (((lo256 * l_al) / d1 : ℕ) : ℝ)) / (S12 : ℝ) ≤
        (I0_12 : ℝ) / (S12 : ℝ) :=
      div_le_div_of_nonneg_right (nat_sub_ge_sub _ _) hS12.le
    rw [sub_div, Nat.cast_add, add_div] at hsub
    linarith
  have hV2_le : SwitchedSpectralCoreProto.trapV2 lo a b hi ≤ (V2_12 : ℝ) / (S12 : ℝ) := by
    unfold SwitchedSpectralCoreProto.trapV2
    rw [hd1_eq, hd2_eq]
    have hv1 : 2 / (((d1 : ℝ) / 256) * lo) ≤ (divCeil (131072 * S12) (d1 * lo256) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 131072 * S12) (b := d1 * lo256) (Nat.mul_pos hd1_pos_n hlo_pos_n)) hS12.le
      refine (le_of_eq ?_).trans hc
      dsimp [lo]; push_cast; field_simp [hd1R.ne', hlo256R.ne', hS12.ne']; ring
    have hv2 : 2 / a ^ 2 ≤ (divCeil (131072 * S12) (a256 * a256) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 131072 * S12) (b := a256 * a256) (Nat.mul_pos ha_pos_n ha_pos_n)) hS12.le
      refine (le_of_eq ?_).trans hc
      dsimp [a]; push_cast; field_simp [ha256R.ne', hS12.ne']; ring
    have hv3 : 2 * hi / (((d2 : ℝ) / 256) * b ^ 2) ≤ (divCeil (131072 * hi256 * S12) (d2 * b256 * b256) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right
        (divCeil_sound (a := 131072 * hi256 * S12) (b := d2 * b256 * b256) (Nat.mul_pos (Nat.mul_pos hd2_pos_n hb_pos_n) hb_pos_n)) hS12.le
      refine (le_of_eq ?_).trans hc
      dsimp [hi, b]; push_cast; field_simp [hd2R.ne', hb256R.ne', hS12.ne']; ring
    dsimp only [V2_12]; simp only [Nat.cast_add, add_div]; linarith
  have henv_le : ∀ t4 : ℕ, SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((t4 : ℝ) / 4) ≤ (env t4 : ℝ) / (S12 : ℝ) := by
    intro t4
    unfold SwitchedSpectralCoreProto.trapPieceEnv
    dsimp only [env]; unfold trapEnvNat12
    by_cases ht0 : t4 = 0
    · subst ht0
      rw [ite_eq_left (by norm_num : ((0 : ℕ) : ℝ) / 4 ≤ 0), ite_eq_left rfl]
      exact hI0_le
    · have ht_pos_n : 0 < t4 := by omega
      have htR : (0 : ℝ) < (t4 : ℝ) := by exact_mod_cast ht_pos_n
      have ht_not : ¬ ((t4 : ℝ) / 4 ≤ 0) := by linarith
      rw [ite_eq_right ht_not, ite_eq_right ht0]
      dsimp only
      rw [hd1_eq, hd2_eq]
      have hp1a : 1 / a ≤ (p1Cap : ℝ) / (S12 : ℝ) := by
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 256 * S12) (b := a256) ha_pos_n) hS12.le
        exact (le_of_eq (by dsimp [a]; push_cast; field_simp [ha256R.ne', hS12.ne'])).trans hc
      have hp1b : 2 / (((d1 : ℝ) / 256) * lo * ((t4 : ℝ) / 4)) ≤
          (divCeil (524288 * S12) (d1 * lo256 * t4) : ℝ) / (S12 : ℝ) := by
        have hc := div_le_div_of_nonneg_right
          (divCeil_sound (a := 524288 * S12) (b := d1 * lo256 * t4) (Nat.mul_pos (Nat.mul_pos hd1_pos_n hlo_pos_n) ht_pos_n)) hS12.le
        exact (le_of_eq (by dsimp [lo]; push_cast; field_simp [hd1R.ne', hlo256R.ne', htR.ne', hS12.ne']; ring)).trans hc
      have hp2a : 1 / a - 1 / b ≤ (p2Cap : ℝ) / (S12 : ℝ) := by
        have hc := div_le_div_of_nonneg_right
          (divCeil_sound (a := 256 * (b256 - a256) * S12) (b := a256 * b256) (Nat.mul_pos ha_pos_n hb_pos_n)) hS12.le
        refine (le_of_eq ?_).trans hc
        dsimp [a, b]; push_cast; rw [Nat.cast_sub h2]; field_simp [ha256R.ne', hb256R.ne', hS12.ne']
      have hp2b : 2 / (a ^ 2 * ((t4 : ℝ) / 4)) ≤
          (divCeil (524288 * S12) (a256 * a256 * t4) : ℝ) / (S12 : ℝ) := by
        have hc := div_le_div_of_nonneg_right
          (divCeil_sound (a := 524288 * S12) (b := a256 * a256 * t4) (Nat.mul_pos (Nat.mul_pos ha_pos_n ha_pos_n) ht_pos_n)) hS12.le
        exact (le_of_eq (by dsimp [a]; push_cast; field_simp [ha256R.ne', htR.ne', hS12.ne']; ring)).trans hc
      have hp3a : 1 / b ≤ (p3Cap : ℝ) / (S12 : ℝ) := by
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 256 * S12) (b := b256) hb_pos_n) hS12.le
        exact (le_of_eq (by dsimp [b]; push_cast; field_simp [hb256R.ne', hS12.ne'])).trans hc
      have hp3b : 2 * hi / (((d2 : ℝ) / 256) * b ^ 2 * ((t4 : ℝ) / 4)) ≤
          (divCeil (524288 * hi256 * S12) (d2 * b256 * b256 * t4) : ℝ) / (S12 : ℝ) := by
        have hc := div_le_div_of_nonneg_right
          (divCeil_sound (a := 524288 * hi256 * S12) (b := d2 * b256 * b256 * t4)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd2_pos_n hb_pos_n) hb_pos_n) ht_pos_n)) hS12.le
        exact (le_of_eq (by dsimp [hi, b]; push_cast; field_simp [hd2R.ne', hb256R.ne', htR.ne', hS12.ne']; ring)).trans hc
      set p1 := min p1Cap (divCeil (524288 * S12) (d1 * lo256 * t4))
      set p2 := min p2Cap (divCeil (524288 * S12) (a256 * a256 * t4))
      set p3 := min p3Cap (divCeil (524288 * hi256 * S12) (d2 * b256 * b256 * t4))
      have hm1 : min (1 / a) (2 / (((d1 : ℝ) / 256) * lo * ((t4 : ℝ) / 4))) ≤ (p1 : ℝ) / (S12 : ℝ) :=
        (min_le_min hp1a hp1b).trans_eq (min_div_S12 _ _)
      have hm2 : min (1 / a - 1 / b) (2 / (a ^ 2 * ((t4 : ℝ) / 4))) ≤ (p2 : ℝ) / (S12 : ℝ) :=
        (min_le_min hp2a hp2b).trans_eq (min_div_S12 _ _)
      have hm3 : min (1 / b) (2 * hi / (((d2 : ℝ) / 256) * b ^ 2 * ((t4 : ℝ) / 4))) ≤ (p3 : ℝ) / (S12 : ℝ) :=
        (min_le_min hp3a hp3b).trans_eq (min_div_S12 _ _)
      have hdiv : (min (1 / a) (2 / (((d1 : ℝ) / 256) * lo * ((t4 : ℝ) / 4))) +
          min (1 / a - 1 / b) (2 / (a ^ 2 * ((t4 : ℝ) / 4))) +
          min (1 / b) (2 * hi / (((d2 : ℝ) / 256) * b ^ 2 * ((t4 : ℝ) / 4)))) / ((t4 : ℝ) / 4) ≤
          (divCeil (4 * (p1 + p2 + p3)) t4 : ℝ) / (S12 : ℝ) := by
        have hsum_le : min (1 / a) (2 / (((d1 : ℝ) / 256) * lo * ((t4 : ℝ) / 4))) +
            min (1 / a - 1 / b) (2 / (a ^ 2 * ((t4 : ℝ) / 4))) +
            min (1 / b) (2 * hi / (((d2 : ℝ) / 256) * b ^ 2 * ((t4 : ℝ) / 4))) ≤
            ((p1 + p2 + p3 : ℕ) : ℝ) / (S12 : ℝ) := by
          simp only [Nat.cast_add, add_div]; linarith
        have h1' := div_le_div_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ (t4 : ℝ) / 4)
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 4 * (p1 + p2 + p3)) (b := t4) ht_pos_n) hS12.le
        exact h1'.trans ((le_of_eq (by push_cast; field_simp [htR.ne', hS12.ne'])).trans hc)
      exact (min_le_min hI0_le hdiv).trans_eq (min_div_S12 _ _)

  have hst := abelStepsNat_checked
  unfold abelStepsNatOk at hst
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst
  obtain ⟨⟨hlen40, ht0_eq⟩, htk_eq⟩ := hst
  have hpair := abelSumPairAux_eq env abelStepsNat 0 0
  simp only [Nat.zero_add] at hpair
  have hsumA_le : (∑ k ∈ Finset.range 40,
      (SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt k).T : ℝ) -
       SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt (k + 1)).T : ℝ)) *
        ((abelNodeAt (k + 1)).cN : ℝ)) +
      SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt 40).T : ℝ) *
        ((abelNodeAt 40).cN : ℝ) ≤ ((abelSumPairAux env abelStepsNat 0 0).1 : ℝ) / (S12 : ℝ) := by
    have hre := abel_sum_rearrange 40
      (fun k => SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt k).T : ℝ))
      (fun k => ((abelNodeAt k).cN : ℝ))
    simp only [show (40 : ℕ) ≠ 0 by decide, ite_false, show 40 - 1 = 39 by decide] at hre
    rw [hre, hpair]; dsimp only
    rw [list_sum_natCast_div, list_sum_map_eq_finset (0, 0, 0), hlen40]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
    · set t0 := abelStepsNat.getD 0 (0, 0, 0)
      have hT0R : ((abelNodeAt 0).T : ℝ) = (t0.1 : ℝ) / 4 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) ht0_eq.1.symm; push_cast at this; exact this
      have hc1R : ((abelNodeAt 1).cN : ℝ) = (t0.2.1 : ℝ) / 10000 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) ht0_eq.2.1.symm; push_cast at this; exact this
      rw [hT0R, hc1R]
      have he := mul_le_mul_of_nonneg_right (henv_le t0.1) (by positivity : (0 : ℝ) ≤ (t0.2.1 : ℝ) / 10000)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := env t0.1 * t0.2.1) (b := 10000) (by decide)) hS12.le
      exact he.trans ((le_of_eq (by push_cast; ring)).trans hc)
    · have hk39 := Finset.mem_range.mp hk
      have htk := htk_eq k (List.mem_range.mpr hk39)
      set tk := abelStepsNat.getD (k + 1) (0, 0, 0)
      have hTkR : ((abelNodeAt (k + 1)).T : ℝ) = (tk.1 : ℝ) / 4 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) htk.1.symm; push_cast at this; exact this
      have hdcR : ((abelNodeAt (k + 2)).cN : ℝ) - ((abelNodeAt (k + 1)).cN : ℝ) = (tk.2.1 : ℝ) / 10000 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) htk.2.1.symm; push_cast at this; exact this
      rw [hTkR, hdcR]
      have he := mul_le_mul_of_nonneg_right (henv_le tk.1) (by positivity : (0 : ℝ) ≤ (tk.2.1 : ℝ) / 10000)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := env tk.1 * tk.2.1) (b := 10000) (by decide)) hS12.le
      exact he.trans ((le_of_eq (by push_cast; ring)).trans hc)
  have hsumB_le : (∑ k ∈ Finset.range 40,
      (SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt k).T : ℝ) -
       SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt (k + 1)).T : ℝ)) *
        ((abelNodeAt (k + 1)).bN : ℝ)) +
      SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt 40).T : ℝ) *
        ((abelNodeAt 40).bN : ℝ) ≤ ((abelSumPairAux env abelStepsNat 0 0).2 : ℝ) / (S12 : ℝ) := by
    have hre := abel_sum_rearrange 40
      (fun k => SwitchedSpectralCoreProto.trapPieceEnv lo a b hi ((abelNodeAt k).T : ℝ))
      (fun k => ((abelNodeAt k).bN : ℝ))
    simp only [show (40 : ℕ) ≠ 0 by decide, ite_false, show 40 - 1 = 39 by decide] at hre
    rw [hre, hpair]; dsimp only
    rw [list_sum_natCast_div, list_sum_map_eq_finset (0, 0, 0), hlen40]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
    · set t0 := abelStepsNat.getD 0 (0, 0, 0)
      have hT0R : ((abelNodeAt 0).T : ℝ) = (t0.1 : ℝ) / 4 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) ht0_eq.1.symm; push_cast at this; exact this
      have hb1R : ((abelNodeAt 1).bN : ℝ) = (t0.2.2 : ℝ) / 10000 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) ht0_eq.2.2.symm; push_cast at this; exact this
      rw [hT0R, hb1R]
      have he := mul_le_mul_of_nonneg_right (henv_le t0.1) (by positivity : (0 : ℝ) ≤ (t0.2.2 : ℝ) / 10000)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := env t0.1 * t0.2.2) (b := 10000) (by decide)) hS12.le
      exact he.trans ((le_of_eq (by push_cast; ring)).trans hc)
    · have hk39 := Finset.mem_range.mp hk
      have htk := htk_eq k (List.mem_range.mpr hk39)
      set tk := abelStepsNat.getD (k + 1) (0, 0, 0)
      have hTkR : ((abelNodeAt (k + 1)).T : ℝ) = (tk.1 : ℝ) / 4 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) htk.1.symm; push_cast at this; exact this
      have hdbR : ((abelNodeAt (k + 2)).bN : ℝ) - ((abelNodeAt (k + 1)).bN : ℝ) = (tk.2.2 : ℝ) / 10000 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) htk.2.2.symm; push_cast at this; exact this
      rw [hTkR, hdbR]
      have he := mul_le_mul_of_nonneg_right (henv_le tk.1) (by positivity : (0 : ℝ) ≤ (tk.2.2 : ℝ) / 10000)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := env tk.1 * tk.2.2) (b := 10000) (by decide)) hS12.le
      exact he.trans ((le_of_eq (by push_cast; ring)).trans hc)
  have hT40_eq : ((abelNodeAt 40).T : ℝ) = 4096 := by
    have hq : (abelNodeAt 40).T = 4096 := by decide +kernel
    rw [hq]; norm_num
  set ct12 := divCeil V2_12 2457
  have hct_le : (5 / 3 : ℝ) * SwitchedSpectralCoreProto.trapV2 lo a b hi / (((abelNodeAt 40).T : ℝ) - 1) ≤
      (ct12 : ℝ) / (S12 : ℝ) := by
    rw [hT40_eq]
    have h1' : (5 / 3 : ℝ) * SwitchedSpectralCoreProto.trapV2 lo a b hi / (4096 - 1) =
        SwitchedSpectralCoreProto.trapV2 lo a b hi / 2457 := by ring
    rw [h1']
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := V2_12) (b := 2457) (by decide)) hS12.le
    exact (div_le_div_of_nonneg_right hV2_le (by norm_num)).trans ((le_of_eq (by push_cast; ring)).trans hc)
  set eL12 := divCeil (100000 * expUB64 ((3 * lo256) / 16)) 628318
  have heL_le : (1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo) ≤ (eL12 : ℝ) / (S12 : ℝ) := by
    have hpi : 1 / (2 * Real.pi) ≤ (100000 / 628318 : ℝ) := by
      have := Real.pi_gt_d6; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hexp : Real.exp (-(3 / 4 : ℝ) * lo) ≤ (expUB64 ((3 * lo256) / 16) : ℝ) / (S12 : ℝ) := by
      have harg : -(3 / 4 : ℝ) * lo = -((3 * lo256 : ℕ) : ℝ) / ((1024 : ℕ) : ℝ) := by dsimp [lo]; push_cast; ring
      rw [harg]; exact exp_neg_div_le_expUB64 (by decide) (by omega)
    have hm := mul_le_mul hpi hexp (Real.exp_pos _).le (by norm_num)
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 100000 * expUB64 ((3 * lo256) / 16)) (b := 628318) (by decide)) hS12.le
    exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
  constructor
  · dsimp only [res, linearBoundNat12, linA_exact]
    have heL_A : ((1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo)) *
        (10 * (SwitchedSpectralCoreProto.trapI0 lo a b hi + SwitchedSpectralCoreProto.trapV2 lo a b hi)) ≤
        (divCeil (eL12 * (10 * (I0_12 + V2_12))) S12 : ℝ) / (S12 : ℝ) := by
      have hfac : 10 * (SwitchedSpectralCoreProto.trapI0 lo a b hi + SwitchedSpectralCoreProto.trapV2 lo a b hi) ≤
          ((10 * (I0_12 + V2_12) : ℕ) : ℝ) / (S12 : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_div_assoc, add_div]; linarith
      exact mul12_ceil_le (by positivity) (by positivity) heL_le hfac
    simp only [Nat.cast_add, add_div]
    linarith [hsumA_le, hct_le, heL_A]
  · dsimp only [res, linearBoundNat12, linB_exact]
    have hctB : ((5 / 3 : ℝ) * SwitchedSpectralCoreProto.trapV2 lo a b hi / (((abelNodeAt 40).T : ℝ) - 1)) *
        (Real.log (1 + ((abelNodeAt 40).T : ℝ) / 4) + 262 / 100) ≤
        (divCeil (ct12 * 955245) 100000 : ℝ) / (S12 : ℝ) := by
      have hltail : Real.log (1 + ((abelNodeAt 40).T : ℝ) / 4) + 262 / 100 ≤ 955245 / 100000 := by
        rw [hT40_eq, show (1 : ℝ) + 4096 / 4 = 1025 by norm_num]; linarith [log_1025_le_nat12]
      have hlnn : 0 ≤ Real.log (1 + ((abelNodeAt 40).T : ℝ) / 4) + 262 / 100 := by
        rw [hT40_eq]; exact add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      have hm := mul_le_mul hct_le hltail hlnn (by positivity)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := ct12 * 955245) (b := 100000) (by decide)) hS12.le
      exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have hI0_exp : SwitchedSpectralCoreProto.trapI0 lo a b hi * Real.exp (-(1 / 2 : ℝ) * lo) ≤
        (divCeil (I0_12 * expUB64 (lo256 / 8)) S12 : ℝ) / (S12 : ℝ) := by
      have hexp : Real.exp (-(1 / 2 : ℝ) * lo) ≤ (expUB64 (lo256 / 8) : ℝ) / (S12 : ℝ) := by
        have harg : -(1 / 2 : ℝ) * lo = -(lo256 : ℝ) / ((512 : ℕ) : ℝ) := by dsimp [lo]; ring
        rw [harg]; exact exp_neg_div_le_expUB64 (by decide) (by omega)
      exact mul12_ceil_le hI0_nn (Real.exp_pos _).le hI0_le hexp
    have heL_B : ((1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo)) *
        (180 * (SwitchedSpectralCoreProto.trapI0 lo a b hi + SwitchedSpectralCoreProto.trapV2 lo a b hi) +
         10 * (SwitchedSpectralCoreProto.trapI0 lo a b hi * Real.log 3 +
           3 * SwitchedSpectralCoreProto.trapV2 lo a b hi)) ≤
        (divCeil (eL12 * (divCeil (1909862 * I0_12) 10000 + 210 * V2_12)) S12 : ℝ) / (S12 : ℝ) := by
      have hfac : 180 * (SwitchedSpectralCoreProto.trapI0 lo a b hi + SwitchedSpectralCoreProto.trapV2 lo a b hi) +
          10 * (SwitchedSpectralCoreProto.trapI0 lo a b hi * Real.log 3 +
            3 * SwitchedSpectralCoreProto.trapV2 lo a b hi) ≤
          ((divCeil (1909862 * I0_12) 10000 + 210 * V2_12 : ℕ) : ℝ) / (S12 : ℝ) := by
        have h1' : SwitchedSpectralCoreProto.trapI0 lo a b hi * Real.log 3 ≤
            SwitchedSpectralCoreProto.trapI0 lo a b hi * (109862 / 100000) :=
          mul_le_mul_of_nonneg_left log_three_le_nat12 hI0_nn
        have h2' : (1909862 / 10000 : ℝ) * SwitchedSpectralCoreProto.trapI0 lo a b hi ≤
            (divCeil (1909862 * I0_12) 10000 : ℝ) / (S12 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hI0_le (by norm_num : (0 : ℝ) ≤ 1909862 / 10000)
          have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 1909862 * I0_12) (b := 10000) (by decide)) hS12.le
          exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
        have h3' : 210 * SwitchedSpectralCoreProto.trapV2 lo a b hi ≤ ((210 * V2_12 : ℕ) : ℝ) / (S12 : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith
        rw [Nat.cast_add, add_div]; linarith
      have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      exact mul12_ceil_le (by positivity) (by positivity) heL_le hfac
    have hlog_hl : (1 / 2 : ℝ) * Real.log (hi / lo) ≤ (divCeil (logRatUB12 lo256 hi256) 2 : ℝ) / (S12 : ℝ) := by
      rw [hhl_eq]
      have hm := mul_le_mul_of_nonneg_left hl_hl (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := logRatUB12 lo256 hi256) (b := 2) (by decide)) hS12.le
      exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have h23 : (23 / 1000 : ℝ) = ((23000000000 : ℕ) : ℝ) / (S12 : ℝ) := by unfold S12; norm_num
    have hexp6 : (7 / 10 : ℝ) * Real.exp (-lo / 6) ≤ (divCeil (7 * expUB64 (lo256 / 24)) 10 : ℝ) / (S12 : ℝ) := by
      have hexp : Real.exp (-lo / 6) ≤ (expUB64 (lo256 / 24) : ℝ) / (S12 : ℝ) := by
        have harg : -lo / 6 = -(lo256 : ℝ) / ((1536 : ℕ) : ℝ) := by dsimp [lo]; ring
        rw [harg]; exact exp_neg_div_le_expUB64 (by decide) (by omega)
      have hm := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 7 / 10)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 7 * expUB64 (lo256 / 24)) (b := 10) (by decide)) hS12.le
      exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
    have hexp4 : (21 / 10 : ℝ) * Real.exp (-lo / 4) ≤ (divCeil (21 * expUB64 (lo256 / 16)) 10 : ℝ) / (S12 : ℝ) := by
      have hexp : Real.exp (-lo / 4) ≤ (expUB64 (lo256 / 16) : ℝ) / (S12 : ℝ) := by
        have harg : -lo / 4 = -(lo256 : ℝ) / ((1024 : ℕ) : ℝ) := by dsimp [lo]; ring
        rw [harg]; exact exp_neg_div_le_expUB64 (by decide) (by omega)
      have hm := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 21 / 10)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 21 * expUB64 (lo256 / 16)) (b := 10) (by decide)) hS12.le
      exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
    simp only [Nat.cast_add, add_div]
    linarith [hsumB_le, hctB, hI0_exp, heL_B, hlog_hl, h23, hexp6, hexp4]
def checkLinWin (w : LinWinCert) : Bool :=
  if !(3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256) then false
  else
    let p := linearBoundNat12 w.lo256 w.a256 w.b256 w.hi256
    decide (p.1 ≤ w.A6 * 1000000) && decide (p.2 ≤ w.B6 * 1000000)
def LinWinValid (w : LinWinCert) : Prop :=
  14 ≤ (w.lo256 : ℚ) / 256 ∧
  (w.lo256 : ℚ) / 256 < (w.a256 : ℚ) / 256 ∧
  (w.a256 : ℚ) / 256 ≤ (w.b256 : ℚ) / 256 ∧
  (w.b256 : ℚ) / 256 < (w.hi256 : ℚ) / 256 ∧
  linA_exact (((w.lo256 : ℚ) / 256 : ℚ) : ℝ) (((w.a256 : ℚ) / 256 : ℚ) : ℝ)
    (((w.b256 : ℚ) / 256 : ℚ) : ℝ) (((w.hi256 : ℚ) / 256 : ℚ) : ℝ) ≤
    (w.A6 : ℝ) / 1000000 ∧
  linB_exact (((w.lo256 : ℚ) / 256 : ℚ) : ℝ) (((w.a256 : ℚ) / 256 : ℚ) : ℝ)
    (((w.b256 : ℚ) / 256 : ℚ) : ℝ) (((w.hi256 : ℚ) / 256 : ℚ) : ℝ) ≤
    (w.B6 : ℝ) / 1000000
theorem checkLinWin_sound {w : LinWinCert} (h : checkLinWin w = true) : LinWinValid w := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold checkLinWin at h
  by_cases hc : 3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256
  · rw [show (!(decide (3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256))) = false by rw [decide_eq_true hc]; rfl,
      ite_eq_right (by decide)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hnat := linearBoundNat12_sound hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    dsimp only at hnat
    have hq_cast : ∀ n : ℕ, (((n : ℚ) / 256 : ℚ) : ℝ) = (n : ℝ) / 256 := fun n => by push_cast; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (3584 : ℚ) ≤ (w.lo256 : ℚ) := by exact_mod_cast hc.1
      linarith
    · have : (w.lo256 : ℚ) < (w.a256 : ℚ) := by exact_mod_cast hc.2.1
      linarith
    · have : (w.a256 : ℚ) ≤ (w.b256 : ℚ) := by exact_mod_cast hc.2.2.1
      linarith
    · have : (w.b256 : ℚ) < (w.hi256 : ℚ) := by exact_mod_cast hc.2.2.2.1
      linarith
    · rw [hq_cast, hq_cast, hq_cast, hq_cast]
      refine hnat.1.trans ?_
      have h1 : ((linearBoundNat12 w.lo256 w.a256 w.b256 w.hi256).1 : ℝ) ≤ ((w.A6 * 1000000 : ℕ) : ℝ) := by
        exact_mod_cast h.1
      have h2 := div_le_div_of_nonneg_right h1 hS12.le
      refine h2.trans_eq ?_; unfold S12; push_cast; ring
    · rw [hq_cast, hq_cast, hq_cast, hq_cast]
      refine hnat.2.trans ?_
      have h1 : ((linearBoundNat12 w.lo256 w.a256 w.b256 w.hi256).2 : ℝ) ≤ ((w.B6 * 1000000 : ℕ) : ℝ) := by
        exact_mod_cast h.2
      have h2 := div_le_div_of_nonneg_right h1 hS12.le
      refine h2.trans_eq ?_; unfold S12; push_cast; ring
  · rw [show (!(decide (3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256))) = true by rw [decide_eq_false hc]; rfl,
      ite_eq_left rfl] at h
    simp at h
def WinTree.AllValid (t : WinTree) : Prop :=
  ∀ i w, t.get? i = some w → LinWinValid w
theorem WinTree.node_valid {m : ℕ} {l r : WinTree} (hl : l.AllValid) (hr : r.AllValid) :
    (WinTree.node m l r).AllValid := fun i w hg => by
  unfold WinTree.get? at hg
  cases hb : Nat.ble (Nat.add i 1) m with
  | true => rw [hb] at hg; exact hl i w hg
  | false => rw [hb] at hg; exact hr (Nat.sub i m) w hg
theorem lookupWin_valid {tbl : WinTree} (htbl : tbl.AllValid)
    {id : ℕ} {w : LinWinCert} (h : lookupWin? tbl id = some w) : LinWinValid w :=
  htbl id w h
theorem primeLogBand_subset_cut256 {a256 b256 : ℕ} :
    primeLogBand ((a256 : ℝ) / 256) ((b256 : ℝ) / 256) ⊆
      (Finset.Ioc (cut256 a256) (cut256 b256)).filter Nat.Prime := by
  intro p hp
  simp only [primeLogBand, Finset.mem_filter, Finset.mem_Icc] at hp
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 : Real.exp ((a256 : ℝ) / 256) < (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mp hp.2.2.1
  have h2 : (p : ℝ) ≤ Real.exp ((b256 : ℝ) / 256) := (Real.log_le_iff_le_exp hp_pos).mp hp.2.2.2
  have hA : (cut256 a256 : ℝ) < (p : ℝ) := (Nat.floor_le (Real.exp_pos _).le).trans_lt h1
  refine ⟨⟨by exact_mod_cast hA, Nat.le_floor h2⟩, hp.2.1⟩
theorem primeLogOpen_subset_cut256 {a256 b256 : ℕ} :
    primeLogOpen ((a256 : ℝ) / 256) ((b256 : ℝ) / 256) ⊆
      (Finset.Ioc (cut256 a256) (cut256 b256)).filter Nat.Prime := by
  intro p hp
  simp only [primeLogOpen, Finset.mem_filter, Finset.mem_Icc] at hp
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 : Real.exp ((a256 : ℝ) / 256) < (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mp hp.2.2.1
  have h2 : (p : ℝ) ≤ Real.exp ((b256 : ℝ) / 256) := (Real.log_le_iff_le_exp hp_pos).mp hp.2.2.2.le
  have hA : (cut256 a256 : ℝ) < (p : ℝ) := (Nat.floor_le (Real.exp_pos _).le).trans_lt h1
  refine ⟨⟨by exact_mod_cast hA, Nat.le_floor h2⟩, hp.2.1⟩
theorem strip_subset_cut256 {ky16 d256 : ℕ} (hd : d256 ≤ 16 * ky16) :
    ((Finset.Icc (2 : ℕ) ⌊Real.exp ((ky16 : ℝ) / 16)⌋₊).filter fun p : ℕ =>
        p.Prime ∧ (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (ky16 : ℝ) / 16) ⊆
      (Finset.Ioc (cut256 (16 * ky16 - d256)) (cut256 (16 * ky16))).filter Nat.Prime := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hsub : ((16 * ky16 - d256 : ℕ) : ℝ) / 256 = (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 := by
    rw [Nat.cast_sub hd]; push_cast; ring
  have h1 : Real.exp (((16 * ky16 - d256 : ℕ) : ℝ) / 256) < (p : ℝ) :=
    (Real.lt_log_iff_exp_lt hp_pos).mp (hsub ▸ hp.2.2.1)
  have hA : (cut256 (16 * ky16 - d256) : ℝ) < (p : ℝ) := (Nat.floor_le (Real.exp_pos _).le).trans_lt h1
  have hB : cut256 (16 * ky16) = ⌊Real.exp ((ky16 : ℝ) / 16)⌋₊ := by
    rw [cut256_mul16]; rfl
  exact ⟨⟨by exact_mod_cast hA, hB ▸ hp.1.2⟩, hp.2.1⟩
theorem peff_subset_cut256 {ky16 hi16 d256 u256 : ℕ}
    (hd : d256 ≤ 16 * ky16) (h3y : 2 * ky16 ≤ hi16) :
    (((Finset.Icc (2 : ℕ) ⌊Real.exp ((hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256)⌋₊).filter
        Nat.Prime).filter fun p : ℕ => (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ)) ⊆
      (Finset.Ioc (cut256 (16 * ky16 - d256)) (cut256 (16 * hi16 - 32 * ky16 + u256))).filter Nat.Prime := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hsub : ((16 * ky16 - d256 : ℕ) : ℝ) / 256 = (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 := by
    rw [Nat.cast_sub hd]; push_cast; ring
  have h1 : Real.exp (((16 * ky16 - d256 : ℕ) : ℝ) / 256) < (p : ℝ) :=
    (Real.lt_log_iff_exp_lt hp_pos).mp (hsub ▸ hp.2)
  have hA : (cut256 (16 * ky16 - d256) : ℝ) < (p : ℝ) := (Nat.floor_le (Real.exp_pos _).le).trans_lt h1
  have htop : ((16 * hi16 - 32 * ky16 + u256 : ℕ) : ℝ) / 256 =
      (hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 32 * ky16 ≤ 16 * hi16)]; push_cast; ring
  have hB : cut256 (16 * hi16 - 32 * ky16 + u256) =
      ⌊Real.exp ((hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256)⌋₊ := by
    unfold cut256; rw [htop]
  exact ⟨⟨by exact_mod_cast hA, hB ▸ hp.1.1.2⟩, hp.1.2⟩
theorem log_mem_Ioc_cut256 {a256 b256 p : ℕ}
    (hp : p ∈ Finset.Ioc (cut256 a256) (cut256 b256)) :
    (a256 : ℝ) / 256 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (b256 : ℝ) / 256 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlt : Real.exp ((a256 : ℝ) / 256) < (p : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.exp ((a256 : ℝ) / 256))
    have hle : (cut256 a256 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    unfold cut256 at hle; linarith
  have hle : (p : ℝ) ≤ Real.exp ((b256 : ℝ) / 256) :=
    (by exact_mod_cast h2 : (p : ℝ) ≤ (cut256 b256 : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le)
  exact ⟨(Real.lt_log_iff_exp_lt hp_pos).mpr hlt, (Real.log_le_iff_le_exp hp_pos).mpr hle⟩
theorem log_cut256_4_eq {g64 : ℕ} :
    ((4 * g64 : ℕ) : ℝ) / 256 = (g64 : ℝ) / 64 := by
  push_cast; ring
theorem dropFacUB12_sound {kzsw16 qA64 q : ℕ}
    (hqA288 : 288 ≤ qA64) (halign : qA64 ≤ 1088 → Nat.mod qA64 4 = 0)
    (hq : cut256 (4 * qA64) < q) :
    dropFac (CellSpec.cut kzsw16) q ≤ (dropFacUB12 kzsw16 qA64 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold dropFacUB12
  by_cases hgt : 4 * kzsw16 ≤ qA64
  · rw [ite_eq_left hgt, div_self hS12.ne']
    have hcut_le : CellSpec.cut kzsw16 ≤ cut256 (4 * qA64) := by
      rw [← cut256_mul16]; exact cut256_mono (by omega)
    unfold dropFac; rw [ite_eq_right (by omega : ¬ (q ≤ CellSpec.cut kzsw16))]
  · rw [ite_eq_right hgt]
    dsimp only
    have hqLb_le : (if qA64 ≤ 1088 then SmallArithmetic.gridCut (qA64 / 4) else 24154952) ≤ cut256 (4 * qA64) := by
      by_cases h1088 : qA64 ≤ 1088
      · rw [ite_eq_left h1088]
        have hmod := halign h1088
        have hmul : 4 * (qA64 / 4) = qA64 := by
          have := Nat.div_add_mod qA64 4; change qA64 % 4 = 0 at hmod; omega
        have h16 : 4 * qA64 = 16 * (qA64 / 4) := by omega
        rw [h16, cut256_mul16, SmallArithmetic.gridCut_eq (by change 72 ≤ qA64 / 4; omega) (by change qA64 / 4 ≤ 272; omega)]
      · rw [ite_eq_right h1088]
        exact cut256_ge_24M (by omega)
    have hqLb_90 : 90 ≤ (if qA64 ≤ 1088 then SmallArithmetic.gridCut (qA64 / 4) else 24154952) := by
      by_cases h1088 : qA64 ≤ 1088
      · rw [ite_eq_left h1088, ← SmallArithmetic.gridCut_eq (by change 72 ≤ qA64 / 4; omega) (by change qA64 / 4 ≤ 272; omega)]
        have h72 : CellSpec.cut 72 = 90 := by
          rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
        have hm : CellSpec.cut 72 ≤ CellSpec.cut (qA64 / 4) := by
          unfold CellSpec.cut
          exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (show 72 ≤ qA64 / 4 by omega)) (by norm_num)))
        omega
      · rw [ite_eq_right h1088]; omega
    generalize (if qA64 ≤ 1088 then SmallArithmetic.gridCut (qA64 / 4) else 24154952) = qLb at hqLb_le hqLb_90 ⊢
    have hrem := dropFac_le_removal (z_cut := CellSpec.cut kzsw16) (z := qLb) (q := q) (by omega) (by omega)
    refine hrem.trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := (qLb - 1) * S12) (b := qLb - 2) (by omega)) hS12.le
    refine (le_of_eq ?_).trans hc
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ qLb), Nat.cast_sub (by omega : 2 ≤ qLb), Nat.cast_one, Nat.cast_ofNat]
    have hq2_pos : (0 : ℝ) < (qLb : ℝ) - 2 := by
      have : (90 : ℝ) ≤ (qLb : ℝ) := by exact_mod_cast hqLb_90
      linarith
    field_simp [hS12.ne', hq2_pos.ne']
private theorem makeGrid64Aux_valid (a64 b64 n : ℕ) (alignBelow1088 : Bool) :
    ∀ (rem prev : ℕ), prev < b64 →
      let g := makeGrid64Aux a64 b64 n alignBelow1088 rem prev
      g ≠ [] ∧ g.getLast! = b64 ∧ (∀ x ∈ g, prev < x ∧ x ≤ b64) ∧
      g.Pairwise (· < ·) ∧
      (alignBelow1088 = true → ∀ x ∈ g, x < b64 → x < 1088 → Nat.mod x 4 = 0) := by
  intro rem
  induction rem with
  | zero =>
    intro prev hlt
    unfold makeGrid64Aux
    refine ⟨List.cons_ne_nil _ _, rfl, fun x hx => ?_, List.pairwise_singleton _ _, fun _ x hx hxb _ => ?_⟩
    · rw [List.mem_singleton.mp hx]; exact ⟨hlt, le_rfl⟩
    · rw [List.mem_singleton.mp hx] at hxb; omega
  | succ m ih =>
    intro prev hlt
    unfold makeGrid64Aux; dsimp only
    set raw := if alignBelow1088 = true then a64 + ((n - (m + 1)) * (b64 - a64)) / n else a64 + (((n - (m + 1)) * n * n + (n * n * n - (m + 1) * (m + 1) * (m + 1))) * (b64 - a64)) / (2 * n * n * n)
    set pt := if (alignBelow1088 && decide (raw < 1088)) = true then raw / 4 * 4 else raw
    by_cases hc : prev < pt ∧ pt < b64
    · rw [ite_eq_left hc]
      obtain ⟨hne, hlast, hall, hpw, hal⟩ := ih pt hc.2
      refine ⟨List.cons_ne_nil _ _, by rw [list_getLast!_cons hne, hlast], fun x hx => ?_, ?_, fun ha x hx hxb hx1 => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hc.1, hc.2.le⟩
        · have := hall x hx'; exact ⟨hc.1.trans this.1, this.2⟩
      · exact List.pairwise_cons.mpr ⟨fun x hx => (hall x hx).1, hpw⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · dsimp only [pt] at hx1 ⊢
          by_cases hr : raw < 1088
          · rw [ite_eq_left (by simp [ha, hr])]; change (raw / 4 * 4) % 4 = 0; omega
          · rw [ite_eq_right (by simp [ha, hr])] at hx1; omega
        · exact hal ha x hx' hxb hx1
    · rw [ite_eq_right hc]
      exact ih prev hlt
theorem makeGrid64_valid {a64 b64 n : ℕ} {alignBelow1088 : Bool} (hab : a64 < b64)
    (ha_align : alignBelow1088 = true → a64 < 1088 → Nat.mod a64 4 = 0)
    (hb_align : alignBelow1088 = true → b64 < 1088 → Nat.mod b64 4 = 0) :
    let g := makeGrid64 a64 b64 n alignBelow1088
    ∃ tl, g = a64 :: tl ∧ tl ≠ [] ∧ tl.getLast! = b64 ∧
      (a64 :: tl).Pairwise (· < ·) ∧
      (∀ x ∈ a64 :: tl, a64 ≤ x ∧ x ≤ b64) ∧
      (alignBelow1088 = true → ∀ x ∈ a64 :: tl, x < 1088 → Nat.mod x 4 = 0) := by
  unfold makeGrid64
  rw [ite_eq_right (by omega : ¬ (b64 ≤ a64))]
  by_cases hn : n ≤ 1
  · rw [ite_eq_left hn]
    refine ⟨[b64], rfl, List.cons_ne_nil _ _, rfl, ?_, fun x hx => ?_, fun ha x hx hx1 => ?_⟩
    · simp [hab]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha_align ha hx1
      · exact hb_align ha hx1
  · rw [ite_eq_right hn]
    obtain ⟨hne, hlast, hall, hpw, hal⟩ := makeGrid64Aux_valid a64 b64 n alignBelow1088 (n - 1) a64 hab
    refine ⟨_, rfl, hne, hlast, List.pairwise_cons.mpr ⟨fun x hx => (hall x hx).1, hpw⟩, fun x hx => ?_, fun ha x hx hx1 => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨le_rfl, hab.le⟩
      · have := hall x hx'; exact ⟨this.1.le, this.2⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha_align ha hx1
      · by_cases hxb : x < b64
        · exact hal ha x hx' hxb hx1
        · have heq : x = b64 := by have := (hall x hx').2; omega
          subst heq; exact hb_align ha hx1
theorem finset_Ioc_cut256_partition_sum (F : ℕ → ℝ) :
    ∀ (tl : List ℕ) (cur : ℕ), tl ≠ [] → (cur :: tl).Pairwise (· < ·) →
      (∑ p ∈ (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * tl.getLast!))).filter Nat.Prime, F p) =
      (List.zipWith (fun a b => ∑ p ∈ (Finset.Ioc (cut256 (4 * a)) (cut256 (4 * b))).filter Nat.Prime, F p)
        (cur :: tl) tl).sum := by
  intro tl
  induction tl with
  | nil => intro _ hne _; exact absurd rfl hne
  | cons nxt rest ih =>
    intro cur _ hpw
    obtain ⟨hcur, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hlt : cur < nxt := hcur nxt List.mem_cons_self
    cases rest with
    | nil =>
      simp [List.zipWith]
    | cons nxt2 rest2 =>
      have hne_r : nxt2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have hlast : (nxt :: nxt2 :: rest2).getLast! = (nxt2 :: rest2).getLast! := list_getLast!_cons hne_r
      have hnxt_le : nxt ≤ (nxt2 :: rest2).getLast! := by
        have hm : (nxt2 :: rest2).getLast! ∈ nxt2 :: rest2 := list_getLast!_mem hne_r
        exact ((List.pairwise_cons.mp hpw_tl).1 _ hm).le
      have hc1 : cut256 (4 * cur) ≤ cut256 (4 * nxt) := cut256_mono (by omega)
      have hc2 : cut256 (4 * nxt) ≤ cut256 (4 * (nxt2 :: rest2).getLast!) := cut256_mono (by omega)
      have hu : (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * (nxt2 :: rest2).getLast!))).filter Nat.Prime =
          (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * nxt))).filter Nat.Prime ∪
          (Finset.Ioc (cut256 (4 * nxt)) (cut256 (4 * (nxt2 :: rest2).getLast!))).filter Nat.Prime := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hm : p ≤ cut256 (4 * nxt)
          · exact Or.inl ⟨⟨h1, hm⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, h2.trans hc2⟩, hp⟩
          · exact ⟨⟨hc1.trans_lt h1, h2⟩, hp⟩
      have hdisj : Disjoint ((Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * nxt))).filter Nat.Prime)
          ((Finset.Ioc (cut256 (4 * nxt)) (cut256 (4 * (nxt2 :: rest2).getLast!))).filter Nat.Prime) := by
        refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      rw [hlast, hu, Finset.sum_union hdisj, ih nxt hne_r hpw_tl]
      simp [List.zipWith]
noncomputable def upperTriLoop (G : ℕ → ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (a, b) :: rest =>
    let Sa := (Finset.Ioc (cut256 (4 * a)) (cut256 (4 * b))).filter Nat.Prime
    (∑ p1 ∈ Sa, ∑ p2 ∈ Sa, if p1 < p2 then G p1 p2 else 0) +
    (rest.map fun (c, d) =>
      let Sb := (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime
      ∑ p1 ∈ Sa, ∑ p2 ∈ Sb, G p1 p2).sum +
    upperTriLoop G rest
theorem finset_upper_tri_partition_sum (G : ℕ → ℕ → ℝ) :
    ∀ (tl : List ℕ) (cur : ℕ), tl ≠ [] → (cur :: tl).Pairwise (· < ·) →
      (∑ p1 ∈ (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * tl.getLast!))).filter Nat.Prime,
        ∑ p2 ∈ (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * tl.getLast!))).filter Nat.Prime,
          if p1 < p2 then G p1 p2 else 0) =
      upperTriLoop G (List.zipWith Prod.mk (cur :: tl) tl) := by
  intro tl
  induction tl with
  | nil => intro _ hne _; exact absurd rfl hne
  | cons nxt rest ih =>
    intro cur _ hpw
    obtain ⟨hcur, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hlt : cur < nxt := hcur nxt List.mem_cons_self
    cases rest with
    | nil =>
      simp [List.zipWith, upperTriLoop]
    | cons nxt2 rest2 =>
      have hne_r : nxt2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have hlast : (nxt :: nxt2 :: rest2).getLast! = (nxt2 :: rest2).getLast! := list_getLast!_cons hne_r
      have hnxt_le : nxt ≤ (nxt2 :: rest2).getLast! :=
        ((List.pairwise_cons.mp hpw_tl).1 _ (list_getLast!_mem hne_r)).le
      have hc1 : cut256 (4 * cur) ≤ cut256 (4 * nxt) := cut256_mono (by omega)
      have hc2 : cut256 (4 * nxt) ≤ cut256 (4 * (nxt2 :: rest2).getLast!) := cut256_mono (by omega)
      set Sa := (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * nxt))).filter Nat.Prime
      set Stail := (Finset.Ioc (cut256 (4 * nxt)) (cut256 (4 * (nxt2 :: rest2).getLast!))).filter Nat.Prime
      have hu : (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * (nxt2 :: rest2).getLast!))).filter Nat.Prime = Sa ∪ Stail := by
        ext p; simp only [Sa, Stail, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hm : p ≤ cut256 (4 * nxt)
          · exact Or.inl ⟨⟨h1, hm⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, h2.trans hc2⟩, hp⟩
          · exact ⟨⟨hc1.trans_lt h1, h2⟩, hp⟩
      have hdisj : Disjoint Sa Stail := by
        refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      have hlt_ab : ∀ p1 ∈ Sa, ∀ p2 ∈ Stail, p1 < p2 := fun p1 h1 p2 h2 => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      have hba0 : (∑ p1 ∈ Stail, ∑ p2 ∈ Sa, if p1 < p2 then G p1 p2 else 0) = 0 :=
        Finset.sum_eq_zero fun p1 h1 => Finset.sum_eq_zero fun p2 h2 =>
          ite_eq_right (by have := hlt_ab p2 h2 p1 h1; omega)
      have hab_eq : (∑ p1 ∈ Sa, ∑ p2 ∈ Stail, if p1 < p2 then G p1 p2 else 0) =
          ∑ p1 ∈ Sa, ∑ p2 ∈ Stail, G p1 p2 :=
        Finset.sum_congr rfl fun p1 h1 => Finset.sum_congr rfl fun p2 h2 => ite_eq_left (hlt_ab p1 h1 p2 h2)
      have hcross : (∑ p1 ∈ Sa, ∑ p2 ∈ Stail, G p1 p2) =
          ((List.zipWith Prod.mk (nxt :: nxt2 :: rest2) (nxt2 :: rest2)).map fun (c, d) =>
            ∑ p1 ∈ Sa, ∑ p2 ∈ (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime, G p1 p2).sum := by
        rw [Finset.sum_comm]
        have hpart := finset_Ioc_cut256_partition_sum (fun p2 => ∑ p1 ∈ Sa, G p1 p2) (nxt2 :: rest2) nxt hne_r hpw_tl
        rw [hpart]
        clear hpart
        generalize (nxt :: nxt2 :: rest2) = L1
        generalize (nxt2 :: rest2) = L2
        induction L1 generalizing L2 with
        | nil => simp
        | cons a1 t1 ih1 =>
          cases L2 with
          | nil => simp
          | cons a2 t2 =>
            simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]
            rw [Finset.sum_comm, ih1 t2]
      rw [hlast, hu, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hba0, zero_add, hab_eq, hcross, ih nxt hne_r hpw_tl]
      simp only [List.zipWith_cons_cons, upperTriLoop]
      ring
def s1BoxW8 (lo64 hi64 qA64 qB64 pA pB : ℕ) : ℕ :=
  if hi64 ≤ qA64 + 2 * pA then 0
  else sixLogxBoxNat8 pA pB (qB64 + pB) lo64 hi64 (hi64 - (qA64 + pA))
def evalS1P2AbelLoop (lo64 hi64 qA64 qB64 : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [pA, pB] =>
    let w := s1BoxW8 lo64 hi64 qA64 qB64 pA pB
    (divCeil (logRatUB12 pA pB * w) S8, w, w)
  | pA :: pB :: pC :: rest =>
    let r := evalS1P2AbelLoop lo64 hi64 qA64 qB64 (pB :: pC :: rest)
    let w := s1BoxW8 lo64 hi64 qA64 qB64 pA pB
    let diff := if w ≤ r.2.2 then r.2.2 - w else w - r.2.2
    (divCeil (logRatUB12 pA pB * w) S8 + r.1, diff + r.2.1, w)
  | _ => (0, 0, 0)
def evalS1P2Loop (lo64 hi64 qA64 qB64 : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | [_] => some 0
  | p0 :: p1 :: rest =>
    let r := evalS1P2AbelLoop lo64 hi64 qA64 qB64 (p0 :: p1 :: rest)
    let pLast := (p1 :: rest).getLast!
    let err12 := rhDensityErr12 (4 * p0) (4 * pLast)
    some (r.1 + divCeil (err12 * r.2.1) S8)
def evalS1QLoop (kzsw16 lo64 hi64 : ℕ) (p2Grid : List ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | [_] => some 0
  | qA :: qB :: rest =>
    match evalS1QLoop kzsw16 lo64 hi64 p2Grid (qB :: rest),
          recipPrimeUB12 (4 * qA) (4 * qB),
          evalS1P2Loop lo64 hi64 qA qB p2Grid with
    | some tl, some rQ12, some inner12 =>
      let df12 := dropFacUB12 kzsw16 qA
      let qFac12 := divCeil (df12 * rQ12) S12
      some (divCeil (qFac12 * inner12) S12 + tl)
    | _, _, _ => none
theorem nat_ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h
theorem nat_ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h
def eUB0C (r : ℕ) : ℕ := Nat.land (0xb82f27a94fbb15ad7586be07e4ac2ac105fc70efc41024a591c7268decd5ca4969ad8fcd78ea15c0d0b5421db2d3fea58b2ad75548f4a5dab961c4a1de2b263cf4e1aacd7a2ee5388f770ee8d4a51000 >>> (Nat.mul r 40)) 0xffffffffff
def eUB1C (r : ℕ) : ℕ := Nat.land (0x579c452c70707e7810709071f75620b978a5fdb0ee265bfe4131ca5adf0188a4889041f829c8a392875bbf2b133f3980c2d42b50442d655a752cb2e6dfb3d96be8d380b6596b55424deede8d4a51000 >>> (Nat.mul r 40)) 0xffffffffff
def eUB2C (r : ℕ) : ℕ := Nat.land (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000026000000080e000001b79800005dc0d50013fec0e50443b2786fe8d4a51000 >>> (Nat.mul r 40)) 0xffffffffff
def eLB0C (r : ℕ) : ℕ := Nat.land (0xb82f27a936bb15ad756ebe07e4ac14c105fc70dbc41024a57fc7268decc3ca4969ad7fcd78ea15b2d0b5421da5d3fea58b1fd75548f49cdab961c49ade2b263cefe1aacd7a2be5388f770de8d4a51000 >>> (Nat.mul r 40)) 0xffffffffff
def eLB1C (r : ℕ) : ℕ := Nat.land (0x579c452ba0707e780f709071f754f0b978a5fc50ee265bfca131ca5add1188a4888e11f829c8a122875bbf28633f3980bfe42b50442a455a752cafb6dfb3d968e8d380b656db55424ded3e8d4a51000 >>> (Nat.mul r 40)) 0xffffffffff
def eLB2C (r : ℕ) : ℕ := Nat.land (0x25000000080d000001b79700005dc0d40013fec0e30443b27863e8d4a51000 >>> (Nat.mul r 40)) 0xffffffffff
private theorem expLutC_ok :
    (List.range 16).all (fun r =>
      decide (eUB0C r = eUB0 r ∧ eUB1C r = eUB1 r ∧ eUB2C r = eUB2 r ∧
        eLB0C r = eLB0 r ∧ eLB1C r = eLB1 r ∧ eLB2C r = eLB2 r ∧
        0 < eUB0 r ∧ eUB0 r ≤ S12 ∧ 0 < eUB1 r ∧ eUB1 r ≤ S12 ∧
        (7 ≤ r → eUB2 r = 1 ∧ eLB2 r = 0))) = true := by
  decide +kernel
theorem expUB64C_eq (d : ℕ) : expUB64C d = expUB64 d := by
  unfold expUB64C expUB64
  by_cases hd : 1792 ≤ d
  · rw [nat_ble_true hd]; dsimp only
    set m := min d 4095
    have hm_lo : 1792 ≤ m := le_min hd (by omega)
    have hm_hi : m ≤ 4095 := min_le_right d 4095
    set r0 := Nat.mod m 16
    set q1 := m / 16
    set r1 := Nat.mod q1 16
    set r2 := q1 / 16
    have hr0 : r0 < 16 := Nat.mod_lt m (by decide)
    have hr1 : r1 < 16 := Nat.mod_lt q1 (by decide)
    have hr2_lo : 7 ≤ r2 := by dsimp [r2, q1]; omega
    have hr2_hi : r2 < 16 := by dsimp [r2, q1]; omega
    have h0 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok r0 (List.mem_range.mpr hr0))
    have h1 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok r1 (List.mem_range.mpr hr1))
    have h2 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok r2 (List.mem_range.mpr hr2_hi))
    rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, hge7⟩
    have hr2_ne : r2 ≠ 0 := by omega
    rw [ite_eq_right hr2_ne, (hge7 hr2_lo).1, mul_one]
    have hprod_pos : 1 ≤ eUB0 r0 * eUB1 r1 := Nat.mul_pos h0.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.1
    have hprod_le : eUB0 r0 * eUB1 r1 ≤ S12 * S12 := Nat.mul_le_mul h0.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.1
    set p01 := (eUB0 r0 * eUB1 r1 + S12 - 1) / S12
    have hp_lo : 1 ≤ p01 := by
      dsimp [p01]; have hS : S12 = 1000000000000 := rfl; rw [hS] at *; omega
    have hp_hi : p01 ≤ S12 := by
      have hSpos : 1 ≤ S12 := by unfold S12; decide
      have hlt : eUB0 r0 * eUB1 r1 + S12 - 1 < S12 * (S12 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hd : p01 < S12 + 1 := Nat.div_lt_of_lt_mul hlt
      omega
    have hS : S12 = 1000000000000 := rfl
    rw [hS] at hp_hi ⊢
    omega
  · rw [nat_ble_false hd]; dsimp only
    have hmin : min d 4095 = d := Nat.min_eq_left (by omega)
    rw [hmin]
    have hr0 : Nat.mod d 16 < 16 := Nat.mod_lt d (by decide)
    have hr1 : Nat.mod (d / 16) 16 < 16 := Nat.mod_lt (d / 16) (by decide)
    have hr2 : (d / 16) / 16 < 16 := by omega
    have h0 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr0))
    have h1 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr1))
    have h2 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr2))
    have hq1_sh : d >>> 4 = d / 16 := Nat.shiftRight_eq_div_pow d 4
    have hl0_eq : Nat.land d 15 = Nat.mod d 16 := Nat.and_two_pow_sub_one_eq_mod d 4
    rw [hq1_sh]
    cases hq1 : d / 16 with
    | zero =>
      rw [ite_eq_left (show 0 / 16 = 0 from rfl)]; dsimp only
      change eUB0C (Nat.land d 15) = _; rw [hl0_eq, h0.1]
      have he1_0 : eUB1 0 = S12 := rfl
      have hS12 : S12 = 1000000000000 := rfl
      rw [he1_0, hS12]
      have hmul : (eUB0 (Nat.mod d 16) * 1000000000000 + 1000000000000 - 1) / 1000000000000 = eUB0 (Nat.mod d 16) := by
        rw [Nat.add_sub_assoc (by decide : 1 ≤ 1000000000000), Nat.mul_comm, Nat.mul_add_div (by decide)]; simp
      exact hmul.symm
    | succ q1m =>
      dsimp only
      have hq1a : Nat.add q1m 1 = d / 16 := hq1.symm
      have hq1b : q1m + 1 = d / 16 := hq1.symm
      simp only [hq1a, hq1b]
      have hl1_eq : Nat.land (d / 16) 15 = Nat.mod (d / 16) 16 := Nat.and_two_pow_sub_one_eq_mod (d / 16) 4
      have hr2_sh : (d / 16) >>> 4 = (d / 16) / 16 := Nat.shiftRight_eq_div_pow (d / 16) 4
      rw [hr2_sh]
      have hadd : ∀ x : ℕ, 999999999999 + x = x + S12 - 1 := fun x => by unfold S12; omega
      have hS : (1000000000000 : ℕ) = S12 := rfl
      cases hr2 : (d / 16) / 16 with
      | zero =>
        rw [ite_eq_left rfl]
        change (999999999999 + eUB0C (Nat.land d 15) * eUB1C (Nat.land (d / 16) 15)) / 1000000000000 = _
        rw [hl0_eq, hl1_eq, h0.1, h1.2.1, hadd, hS]
      | succ r2m =>
        dsimp only
        rw [ite_eq_right (Nat.succ_ne_zero r2m)]
        have hr2a : Nat.add r2m 1 = (d / 16) / 16 := hr2.symm
        have hr2b : r2m + 1 = (d / 16) / 16 := hr2.symm
        simp only [hr2a, hr2b]
        change (999999999999 + (999999999999 + eUB0C (Nat.land d 15) * eUB1C (Nat.land (d / 16) 15)) / 1000000000000 * eUB2C ((d / 16) / 16)) / 1000000000000 = _
        rw [hl0_eq, hl1_eq, h0.1, h1.2.1, h2.2.2.1, hadd, hadd, hS]
theorem expLB64C_eq (d : ℕ) : expLB64C d = expLB64 d := by
  unfold expLB64C expLB64
  by_cases hd : 1792 ≤ d
  · rw [nat_ble_true hd]; dsimp only
    by_cases h4096 : d < 4096
    · rw [ite_eq_left h4096]
      have hr2_lo : 7 ≤ (d / 16) / 16 := by omega
      have hr2_hi : (d / 16) / 16 < 16 := by omega
      have h2 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr2_hi))
      rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, hge7⟩
      rw [ite_eq_right (show (d / 16) / 16 ≠ 0 by omega), (hge7 hr2_lo).2, mul_zero, Nat.zero_div]
    · rw [ite_eq_right h4096]
  · rw [nat_ble_false hd, ite_eq_left (show d < 4096 by omega)]; dsimp only
    have hr0 : Nat.mod d 16 < 16 := Nat.mod_lt d (by decide)
    have hr1 : Nat.mod (d / 16) 16 < 16 := Nat.mod_lt (d / 16) (by decide)
    have hr2 : (d / 16) / 16 < 16 := by omega
    have h0 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr0))
    have h1 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr1))
    have h2 := of_decide_eq_true (List.all_eq_true.mp expLutC_ok _ (List.mem_range.mpr hr2))
    have hq1_sh : d >>> 4 = d / 16 := Nat.shiftRight_eq_div_pow d 4
    have hl0_eq : Nat.land d 15 = Nat.mod d 16 := Nat.and_two_pow_sub_one_eq_mod d 4
    rw [hq1_sh]
    cases hq1 : d / 16 with
    | zero =>
      rw [ite_eq_left (show 0 / 16 = 0 from rfl)]; dsimp only
      change eLB0C (Nat.land d 15) = _; rw [hl0_eq, h0.2.2.2.1]
      have he1_0 : eLB1 0 = S12 := rfl
      have hS12 : S12 = 1000000000000 := rfl
      rw [he1_0, hS12]; exact (Nat.mul_div_cancel _ (by decide)).symm
    | succ q1m =>
      dsimp only
      have hq1a : Nat.add q1m 1 = d / 16 := hq1.symm
      have hq1b : q1m + 1 = d / 16 := hq1.symm
      simp only [hq1a, hq1b]
      have hl1_eq : Nat.land (d / 16) 15 = Nat.mod (d / 16) 16 := Nat.and_two_pow_sub_one_eq_mod (d / 16) 4
      have hr2_sh : (d / 16) >>> 4 = (d / 16) / 16 := Nat.shiftRight_eq_div_pow (d / 16) 4
      rw [hr2_sh]
      have hS : (1000000000000 : ℕ) = S12 := rfl
      cases hr2 : (d / 16) / 16 with
      | zero =>
        rw [ite_eq_left rfl]
        change (eLB0C (Nat.land d 15) * eLB1C (Nat.land (d / 16) 15)) / 1000000000000 = _
        rw [hl0_eq, hl1_eq, h0.2.2.2.1, h1.2.2.2.2.1, hS]
      | succ r2m =>
        cases r2m with
        | zero =>
          dsimp only; rw [ite_eq_right (Nat.succ_ne_zero 0)]
          have he2_1 : (18315638883 : ℕ) = eLB2 1 := rfl
          change ((eLB0C (Nat.land d 15) * eLB1C (Nat.land (d / 16) 15)) / 1000000000000 * 18315638883) / 1000000000000 = _
          rw [hl0_eq, hl1_eq, h0.2.2.2.1, h1.2.2.2.2.1, he2_1, hS]
        | succ r2m2 =>
          dsimp only
          rw [ite_eq_right (Nat.succ_ne_zero (r2m2 + 1))]
          have hr2a : Nat.add r2m2 2 = (d / 16) / 16 := hr2.symm
          have hr2b : r2m2 + 1 + 1 = (d / 16) / 16 := hr2.symm
          simp only [hr2a, hr2b]
          change ((eLB0C (Nat.land d 15) * eLB1C (Nat.land (d / 16) 15)) / 1000000000000 * eLB2C ((d / 16) / 16)) / 1000000000000 = _
          rw [hl0_eq, hl1_eq, h0.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.2.1, hS]
theorem expUB64_ge_1792 {d : ℕ} (hd : 1792 ≤ d) : expUB64 d = 1 := by
  rw [← expUB64C_eq]; unfold expUB64C; rw [nat_ble_true hd]
theorem divC_add_eq (a b : ℕ) (hb : 0 < b) : Nat.div (Nat.add (b - 1) a) b = divCeil a b := by
  unfold divCeil; change ((b - 1) + a) / b = (a + b - 1) / b; rw [Nat.add_comm, Nat.add_sub_assoc hb]
private theorem trapEnvFast_eq (lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2 t4 : ℕ) :
    trapEnvFast I0_12 p1Cap p2Cap p3Cap (d1 * lo256) (a256 * a256) (d2 * (b256 * b256)) (524288000000000000 * hi256) t4 =
    trapEnvNat12 lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2 t4 := by
  cases t4 with
  | zero => rfl
  | succ tm =>
    unfold trapEnvFast trapEnvNat12 divCeil S12; dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero tm)]
    have hmul : d2 * (b256 * b256) * (tm + 1) = d2 * b256 * b256 * (tm + 1) := by ring
    have h524 : 524288000000000000 * hi256 = 524288 * hi256 * 1000000000000 := by ring
    let q1 := (524288 * 1000000000000 + d1 * lo256 * (tm + 1) - 1) / (d1 * lo256 * (tm + 1))
    let q2 := (524288 * 1000000000000 + a256 * a256 * (tm + 1) - 1) / (a256 * a256 * (tm + 1))
    let q3 := (524288 * hi256 * 1000000000000 + d2 * b256 * b256 * (tm + 1) - 1) / (d2 * b256 * b256 * (tm + 1))
    have hq1 : ((Nat.add 524288000000000000 ((d1 * lo256).mul (tm.add 1))).sub 1).div ((d1 * lo256).mul (tm.add 1)) = q1 := rfl
    have hq2 : ((Nat.add 524288000000000000 ((a256 * a256).mul (tm.add 1))).sub 1).div ((a256 * a256).mul (tm.add 1)) = q2 := rfl
    have hq3 : (((524288000000000000 * hi256).add ((d2 * (b256 * b256)).mul (tm.add 1))).sub 1).div ((d2 * (b256 * b256)).mul (tm.add 1)) = q3 := by
      change (524288000000000000 * hi256 + d2 * (b256 * b256) * (tm + 1) - 1) / (d2 * (b256 * b256) * (tm + 1)) = _
      rw [hmul, h524]
    rw [hq1, hq2, hq3]
    change _ = min I0_12 ((4 * (min p1Cap q1 + min p2Cap q2 + min p3Cap q3) + (tm + 1) - 1) / (tm + 1))
    have hstep : ∀ a b : ℕ, (Nat.ble a b = true ∧ min a b = a) ∨ (Nat.ble a b = false ∧ min a b = b) := fun a b =>
      if h : a ≤ b then Or.inl ⟨nat_ble_true h, Nat.min_eq_left h⟩
      else Or.inr ⟨nat_ble_false h, Nat.min_eq_right (Nat.le_of_not_le h)⟩
    have hs : ∀ x1 x2 x3 : ℕ,
        (((Nat.mul 4 ((x1.add x2).add x3)).add (tm.add 1)).sub 1).div (tm.add 1) =
        (4 * (x1 + x2 + x3) + (tm + 1) - 1) / (tm + 1) := fun _ _ _ => rfl
    rcases hstep p1Cap q1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rw [h1a, h1b] <;>
    rcases hstep p2Cap q2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> rw [h2a, h2b] <;>
    rcases hstep p3Cap q3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> rw [h3a, h3b] <;>
    ( dsimp only; rw [hs]; split
      · rename_i h0; exact (Nat.min_eq_left (Nat.ble_eq.mp h0)).symm
      · rename_i h0; exact (Nat.min_eq_right (Nat.le_of_not_le (fun hle => by rw [nat_ble_true hle] at h0; cases h0))).symm )
private theorem abelWinFast_eq (lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2 : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (sA sB : ℕ),
      abelWinFast I0_12 p1Cap p2Cap p3Cap (d1 * lo256) (a256 * a256) (d2 * (b256 * b256)) (524288000000000000 * hi256) L sA sB =
      abelSumPairAux (trapEnvNat12 lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2) L sA sB := by
  intro L; induction L with
  | nil => intro _ _; rfl
  | cons hd tl ih =>
    intro sA sB; rcases hd with ⟨t4, dc, db⟩; unfold abelWinFast abelSumPairAux; rw [trapEnvFast_eq]
    cases he : trapEnvNat12 lo256 a256 b256 hi256 I0_12 p1Cap p2Cap p3Cap d1 d2 t4 with
    | zero =>
      dsimp only
      have h0 : ∀ c : ℕ, divCeil (0 * c) 10000 = 0 := fun c => by unfold divCeil; simp
      rw [h0, h0, Nat.add_zero, Nat.add_zero]; exact ih sA sB
    | succ em =>
      dsimp only; simp only [snP_eq]
      simp only [divC_add_eq _ 10000 (by decide)]
      exact ih _ _
private theorem checkLinWin_body_eq (p : ℕ × ℕ) (I0 V2 eL0 eH0 e24 e16 lr A6 B6 : ℕ) :
    (match p with
     | (sumA, sumB) =>
       let ct12 := Nat.div (Nat.add 2456 V2) 2457
       let ctB12 := Nat.div (Nat.add 99999 (Nat.mul 955245 ct12)) 100000
       let eL12 := Nat.div (Nat.add 628317 (Nat.mul 100000 eL0)) 628318
       let A12 := Nat.add (Nat.add sumA ct12) (Nat.div (Nat.add 999999999999 (Nat.mul eL12 (Nat.mul 10 (Nat.add I0 V2)))) 1000000000000)
       let eL_B_fac12 := Nat.add (Nat.div (Nat.add 9999 (Nat.mul 1909862 I0)) 10000) (Nat.mul 210 V2)
       let B12 :=
         Nat.add (Nat.add (Nat.add 23000000000 (Nat.add (Nat.add (Nat.add (Nat.add sumB ctB12)
           (Nat.div (Nat.add 999999999999 (Nat.mul I0 eH0)) 1000000000000))
           (Nat.div (Nat.add 999999999999 (Nat.mul eL12 eL_B_fac12)) 1000000000000))
           (Nat.div (Nat.add 1 lr) 2)))
           (Nat.div (Nat.add 9 (Nat.mul 7 e24)) 10))
           (Nat.div (Nat.add 9 (Nat.mul 21 e16)) 10)
       Nat.ble A12 (Nat.mul 1000000 A6) && Nat.ble B12 (Nat.mul 1000000 B6)) =
    (let pair :=
       match p with
       | (sumA, sumB) =>
         let ct12 := divCeil V2 2457
         let ctB12 := divCeil (ct12 * 955245) 100000
         let eL12 := divCeil (100000 * eL0) 628318
         let A12 := sumA + ct12 + divCeil (eL12 * (10 * (I0 + V2))) S12
         let eL_B_fac12 := divCeil (1909862 * I0) 10000 + 210 * V2
         let B12 := sumB + ctB12 + divCeil (I0 * eH0) S12 + divCeil (eL12 * eL_B_fac12) S12 +
           divCeil lr 2 + 23000000000 + divCeil (7 * e24) 10 + divCeil (21 * e16) 10
         (A12, B12)
     decide (pair.1 ≤ A6 * 1000000) && decide (pair.2 ≤ B6 * 1000000)) := by
  rcases p with ⟨sumA, sumB⟩
  have hble_dec : ∀ a b : ℕ, Nat.ble a b = decide (a ≤ b) := fun a b => by
    by_cases h : a ≤ b
    · rw [nat_ble_true h, decide_eq_true h]
    · rw [nat_ble_false h, decide_eq_false h]
  have hct12 : Nat.div (Nat.add 2456 V2) 2457 = divCeil V2 2457 := divC_add_eq V2 2457 (by decide)
  have hctB12 : ∀ c : ℕ, Nat.div (Nat.add 99999 (Nat.mul 955245 c)) 100000 = divCeil (c * 955245) 100000 := fun c => by
    rw [show Nat.mul 955245 c = c * 955245 from Nat.mul_comm _ _]; exact divC_add_eq _ 100000 (by decide)
  have heL12 : Nat.div (Nat.add 628317 (Nat.mul 100000 eL0)) 628318 = divCeil (100000 * eL0) 628318 :=
    divC_add_eq (100000 * eL0) 628318 (by decide)
  have hfB : Nat.div (Nat.add 9999 (Nat.mul 1909862 I0)) 10000 = divCeil (1909862 * I0) 10000 :=
    divC_add_eq (1909862 * I0) 10000 (by decide)
  have hdivS12 : ∀ a : ℕ, Nat.div (Nat.add 999999999999 a) 1000000000000 = divCeil a S12 := fun a => divC_add_eq a 1000000000000 (by decide)
  have h23 : ∀ x : ℕ, Nat.add 23000000000 x = x + 23000000000 := fun x => Nat.add_comm _ _
  have h1e6 : ∀ x : ℕ, Nat.mul 1000000 x = x * 1000000 := fun x => Nat.mul_comm _ _
  have he24 : Nat.div (Nat.add 9 (Nat.mul 7 e24)) 10 = divCeil (7 * e24) 10 := divC_add_eq _ 10 (by decide)
  have he16 : Nat.div (Nat.add 9 (Nat.mul 21 e16)) 10 = divCeil (21 * e16) 10 := divC_add_eq _ 10 (by decide)
  have hlr2 : Nat.div (Nat.add 1 lr) 2 = divCeil lr 2 := divC_add_eq _ 2 (by decide)
  dsimp only
  rw [hct12, hctB12, heL12, hfB, hdivS12, hdivS12, hdivS12, hlr2, h23, he24, he16, h1e6 A6, h1e6 B6, hble_dec, hble_dec]
  rfl
private theorem checkLinWinFast_eq (w : LinWinCert) : checkLinWinFast w = checkLinWin w := by
  unfold checkLinWinFast checkLinWin
  have hcond : (Nat.ble 3584 w.lo256 && Nat.ble (Nat.add w.lo256 1) w.a256 && Nat.ble w.a256 w.b256 &&
      Nat.ble (Nat.add w.b256 1) w.hi256 && Nat.ble w.hi256 (Nat.mul 33554432 w.lo256)) =
      decide (3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256) := by
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
    change ((((3584 ≤ w.lo256 ∧ w.lo256 + 1 ≤ w.a256) ∧ w.a256 ≤ w.b256) ∧ w.b256 + 1 ≤ w.hi256) ∧ w.hi256 ≤ 33554432 * w.lo256) ↔ _
    omega
  rw [hcond]
  by_cases hc : 3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256
  · have hbf : (!(decide (3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256))) = false := by
      rw [decide_eq_true hc]; rfl
    rw [hbf, ite_eq_right (by decide), ite_eq_right (by decide)]; simp only [snB_eq]
    let d1 := w.a256 - w.lo256; let d2 := w.hi256 - w.b256
    let I0_12 := (logRatUB12 w.a256 w.b256 + divCeil (w.hi256 * logRatUB12 w.b256 w.hi256) d2) - (w.lo256 * logRatLB12 w.lo256 w.a256) / d1
    let p1Cap := divCeil (256 * S12) w.a256; let p2Cap := divCeil (256 * (w.b256 - w.a256) * S12) (w.a256 * w.b256); let p3Cap := divCeil (256 * S12) w.b256
    have hp2 : Nat.div (Nat.sub (Nat.add (Nat.mul 256000000000000 (Nat.sub w.b256 w.a256)) (Nat.mul w.a256 w.b256)) 1) (Nat.mul w.a256 w.b256) = p2Cap := by
      unfold p2Cap divCeil S12
      have h256 : 256000000000000 * (w.b256 - w.a256) = 256 * (w.b256 - w.a256) * 1000000000000 := by ring
      change (256000000000000 * (w.b256 - w.a256) + w.a256 * w.b256 - 1) / (w.a256 * w.b256) = _; rw [h256]
    let V2 := divCeil (131072 * S12) (d1 * w.lo256) + divCeil (131072 * S12) (w.a256 * w.a256) + divCeil (131072 * w.hi256 * S12) (d2 * w.b256 * w.b256)
    have hV2 : Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add 131072000000000000 (Nat.mul (Nat.sub w.a256 w.lo256) w.lo256)) 1) (Nat.mul (Nat.sub w.a256 w.lo256) w.lo256))
          (Nat.div (Nat.sub (Nat.add 131072000000000000 (Nat.mul w.a256 w.a256)) 1) (Nat.mul w.a256 w.a256)))
          (Nat.div (Nat.sub (Nat.add (Nat.mul 131072000000000000 w.hi256) (Nat.mul (Nat.sub w.hi256 w.b256) (Nat.mul w.b256 w.b256))) 1) (Nat.mul (Nat.sub w.hi256 w.b256) (Nat.mul w.b256 w.b256))) = V2 := by
      unfold V2 divCeil S12
      have hdb : d2 * (w.b256 * w.b256) = d2 * w.b256 * w.b256 := by ring
      have h131 : 131072000000000000 * w.hi256 = 131072 * w.hi256 * 1000000000000 := by ring
      change ((131072000000000000 + d1 * w.lo256 - 1) / (d1 * w.lo256) +
          (131072000000000000 + w.a256 * w.a256 - 1) / (w.a256 * w.a256)) +
          (131072000000000000 * w.hi256 + d2 * (w.b256 * w.b256) - 1) / (d2 * (w.b256 * w.b256)) = _
      rw [hdb, h131]
    have hab : abelWinFast
        (Nat.sub (Nat.add (logRatUB12 w.a256 w.b256) (Nat.div (Nat.sub (Nat.add (Nat.mul w.hi256 (logRatUB12 w.b256 w.hi256)) (Nat.sub w.hi256 w.b256)) 1) (Nat.sub w.hi256 w.b256)))
          (Nat.div (Nat.mul w.lo256 (logRatLB12 w.lo256 w.a256)) (Nat.sub w.a256 w.lo256)))
        (Nat.div (Nat.sub (Nat.add 256000000000000 w.a256) 1) w.a256) p2Cap
        (Nat.div (Nat.sub (Nat.add 256000000000000 w.b256) 1) w.b256)
        (Nat.mul (Nat.sub w.a256 w.lo256) w.lo256) (Nat.mul w.a256 w.a256)
        (Nat.mul (Nat.sub w.hi256 w.b256) (Nat.mul w.b256 w.b256)) (Nat.mul 524288000000000000 w.hi256) abelStepsNat 0 0 =
        abelSumPairAux (trapEnvNat12 w.lo256 w.a256 w.b256 w.hi256 I0_12 p1Cap p2Cap p3Cap d1 d2) abelStepsNat 0 0 :=
      abelWinFast_eq w.lo256 w.a256 w.b256 w.hi256 I0_12 p1Cap p2Cap p3Cap d1 d2 abelStepsNat 0 0
    have heL_eq : expUB64C (Nat.div (Nat.mul 3 w.lo256) 16) = expUB64 ((3 * w.lo256) / 16) := expUB64C_eq _
    have heH_eq : expUB64C (Nat.div w.lo256 8) = expUB64 (w.lo256 / 8) := expUB64C_eq _
    have he24_eq : expUB64C (Nat.div w.lo256 24) = expUB64 (w.lo256 / 24) := expUB64C_eq _
    have he16_eq : expUB64C (Nat.div w.lo256 16) = expUB64 (w.lo256 / 16) := expUB64C_eq _
    rw [hp2, hab, hV2, heL_eq, heH_eq, he24_eq, he16_eq]; unfold linearBoundNat12
    exact checkLinWin_body_eq (abelSumPairAux (trapEnvNat12 w.lo256 w.a256 w.b256 w.hi256 I0_12 p1Cap p2Cap p3Cap d1 d2) abelStepsNat 0 0) I0_12 V2
      (expUB64 ((3 * w.lo256) / 16)) (expUB64 (w.lo256 / 8)) (expUB64 (w.lo256 / 24)) (expUB64 (w.lo256 / 16))
      (logRatUB12 w.lo256 w.hi256) w.A6 w.B6
  · have hbt : (!(decide (3584 ≤ w.lo256 ∧ w.lo256 < w.a256 ∧ w.a256 ≤ w.b256 ∧ w.b256 < w.hi256 ∧ w.hi256 ≤ 2 ^ 25 * w.lo256))) = true := by
      rw [decide_eq_false hc]; rfl
    rw [hbt, ite_eq_left rfl, ite_eq_left rfl]
theorem WinTree.checkAll_sound : ∀ t : WinTree, t.checkAll = true → t.AllValid
  | .leaf w, h => fun i w' hg => by
    cases i with
    | zero =>
      have hw : w = w' := Option.some.inj hg
      subst hw
      rw [WinTree.checkAll, checkLinWinFast_eq] at h
      exact checkLinWin_sound h
    | succ _ => simp [WinTree.get?] at hg
  | .node m l r, h => fun i w' hg => by
    simp only [WinTree.checkAll, Bool.and_eq_true] at h
    unfold WinTree.get? at hg
    cases hb : Nat.ble (Nat.add i 1) m with
    | true => rw [hb] at hg; exact WinTree.checkAll_sound l h.1 i w' hg
    | false => rw [hb] at hg; exact WinTree.checkAll_sound r h.2 (Nat.sub i m) w' hg
private theorem cubicSqFast_eq (A B e : ℕ) :
    cubicSqFast A B e (Nat.div (Nat.mul e e) 1000000000000) = cubicLB12 A B e := by
  unfold cubicSqFast cubicLB12 divCeil S12; rw [sn_eq]
  have hbe : Nat.div (Nat.add 999999999999 (Nat.mul B e)) 1000000000000 = (B * e + 1000000000000 - 1) / 1000000000000 := by
    change (999999999999 + B * e) / 1000000000000 = _; omega
  dsimp only; rw [hbe]
  by_cases h : A ≤ (B * e + 1000000000000 - 1) / 1000000000000
  · rw [nat_ble_true h, ite_eq_left h]
  · rw [nat_ble_false h, ite_eq_right h]; rfl
theorem minCubicFast_eq (A B e1 e2 : ℕ) :
    minCubicFast A B e1 (Nat.div (Nat.mul e1 e1) 1000000000000) e2 (Nat.div (Nat.mul e2 e2) 1000000000000) =
      min (cubicLB12 A B e1) (cubicLB12 A B e2) := by
  unfold minCubicFast; rw [cubicSqFast_eq A B e1]
  generalize cubicLB12 A B e1 = x
  cases x with
  | zero => simp
  | succ xm =>
    dsimp only; rw [sn_eq, cubicSqFast_eq A B e2]
    generalize cubicLB12 A B e2 = y
    by_cases h : xm + 1 ≤ y
    · rw [nat_ble_true h, Nat.min_eq_left h]
    · rw [nat_ble_false h, Nat.min_eq_right (by omega)]
end MidZoneSwCheck
