import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseOrdinarySoundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedPrep_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedPrep (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

open Complex MeasureTheory Set

set_option maxHeartbeats 800000 in
theorem computeEnvAlpha1U_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {cellB firstU lastU N : ℕ}
    (hfirst300 : 30100000 ≤ firstU) (hle : firstU ≤ lastU)
    (hlast_ratio : lastU + 1000 ≤ 2 ^ 20 * (firstU - 1000))
    (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ (cellB : ℝ))
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t : ℝ) :
    let res := computeEnvAlpha1U gs cellB firstU lastU
    let a : ℝ := (firstU : ℝ) / 100000
    let b : ℝ := (lastU : ℝ) / 100000
    let w : ℝ := 1 / 100
    0 ≤ res.1.mant ∧ 0 ≤ res.2.1.mant ∧ 0 ≤ res.2.2.mant ∧
    0 ≤ res.1.val ∧ 0 ≤ res.2.1.val ∧ 0 ≤ res.2.2.val ∧
    ‖trapezoidPrimeSum a b w w N ψ t‖ ≤
      res.1.val + res.2.1.val * Real.log (f : ℝ) + res.2.2.val * Real.log (4 + |t|) := by
  intro res a b w
  have hS := SCALE_real_pos
  have hS_posZ : (0 : ℤ) < SCALE := by unfold SCALE; decide
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true, beq_iff_eq] at hGrids'
  have hgAlpha_eq : gs.gAlpha1Hi = computeGAlpha1Hi := hGrids'.1.1.1.2
  have hbins64_eq : gs.fixedZeroBins64 = computeFixedZeroBins64 := hGrids'.1.1.2
  set loU := firstU - 1000
  set hiU := lastU + 1000
  have hloU_ge : 30099000 ≤ loU := by omega
  have hloU_le_hiU : loU ≤ hiU := by omega
  have ha_ge : (301 : ℝ) ≤ a := by
    dsimp [a]
    have h1 : (30100000 : ℝ) ≤ (firstU : ℝ) := by exact_mod_cast hfirst300
    linarith
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
  have hw_pos : (0 : ℝ) < w := by dsimp [w]; norm_num
  have hlo_eq : a - w = (loU : ℝ) / 100000 := by
    dsimp [a, w, loU]; rw [Nat.cast_sub (by omega : 1000 ≤ firstU)]; push_cast; ring
  have hhi_eq : b + w = (hiU : ℝ) / 100000 := by
    dsimp [b, w, hiU]; push_cast; ring
  have hlo300 : (300 : ℝ) ≤ a - w := by
    rw [hlo_eq]
    have h1 : (30099000 : ℝ) ≤ (loU : ℝ) := by exact_mod_cast hloU_ge
    linarith
  have hlo_pos : (0 : ℝ) < a - w := by linarith

  set zeroHi := (logRatI hiU loU).hi
  set firstHi := (GridI.ofRatParts 200000 firstU).hi
  set j1 := ceilDiv (10000000 * SCALE) (loU : ℤ) + ceilDiv (10000000 * SCALE) (firstU : ℤ) +
            ceilDiv (10000000 * SCALE) (lastU : ℤ) + ceilDiv (10000000 * SCALE) (hiU : ℤ)
  set v1 := ceilDiv ((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE) ((loU * firstU * firstU : ℕ) : ℤ)
  set v2 := ceilDiv ((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE) ((firstU * firstU * lastU * lastU : ℕ) : ℤ)
  set v3 := ceilDiv ((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE) ((lastU * lastU * hiU : ℕ) : ℤ)
  set secondHi := j1 + v1 + v2 + v3
  have hzero_bd : Real.log ((b + w) / (a - w)) ≤ (zeroHi : ℝ) / (SCALE : ℝ) := by
    rw [hlo_eq, hhi_eq]
    have hdiv : ((hiU : ℝ) / 100000) / ((loU : ℝ) / 100000) = (hiU : ℝ) / (loU : ℝ) := by ring
    rw [hdiv]
    exact (logRatI_mem_of_le (by omega) hloU_le_hiU hlast_ratio).2
  have hwin_le_zero : windowIntegral a b w w ≤ (zeroHi : ℝ) / (SCALE : ℝ) :=
    (windowIntegral_le_log_ratio hw_pos hw_pos hlo_pos hab).trans hzero_bd
  have hzero_nn : (0 : ℤ) ≤ zeroHi :=
    nonneg_of_div_scale_nonneg ((windowIntegral_nonneg hw_pos hw_pos hlo_pos hab).trans hwin_le_zero)
  have hfirst_bd : 2 / a ≤ (firstHi : ℝ) / (SCALE : ℝ) := by
    have hmem := (GridI.ofRatParts_mem 200000 (den := firstU) (by omega)).2
    have hrew : 2 / a = ((200000 : ℤ) : ℝ) / (firstU : ℝ) := by
      dsimp [a]; push_cast; field_simp [(by exact_mod_cast (by omega : firstU ≠ 0) : (firstU : ℝ) ≠ 0)]; ring
    rwa [← hrew] at hmem
  have hfirst_nn : (0 : ℤ) ≤ firstHi := nonneg_of_div_scale_nonneg ((by positivity : (0 : ℝ) ≤ 2 / a).trans hfirst_bd)
  set lo := a - w
  set hi := b + w
  set jumps := (1 / lo + 1 / a) / w + (1 / b + 1 / hi) / w
  set variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / w + (1 / a ^ 2 - 1 / b ^ 2) + hi * (1 / b ^ 2 - 1 / hi ^ 2) / w
  have hsecond_bd : jumps + variation ≤ (secondHi : ℝ) / (SCALE : ℝ) := by
    have hloU_pos : (0 : ℝ) < (loU : ℝ) := by exact_mod_cast (by omega : 0 < loU)
    have hfU_pos : (0 : ℝ) < (firstU : ℝ) := by exact_mod_cast (by omega : 0 < firstU)
    have hlU_pos : (0 : ℝ) < (lastU : ℝ) := by exact_mod_cast (by omega : 0 < lastU)
    have hhiU_pos : (0 : ℝ) < (hiU : ℝ) := by exact_mod_cast (by omega : 0 < hiU)
    have hloU_posZ : (0 : ℤ) < (loU : ℤ) := by exact_mod_cast (by omega : 0 < loU)
    have hfU_posZ : (0 : ℤ) < (firstU : ℤ) := by exact_mod_cast (by omega : 0 < firstU)
    have hlU_posZ : (0 : ℤ) < (lastU : ℤ) := by exact_mod_cast (by omega : 0 < lastU)
    have hhiU_posZ : (0 : ℤ) < (hiU : ℤ) := by exact_mod_cast (by omega : 0 < hiU)
    have hj_lo : (1 / lo) / w ≤ (ceilDiv (10000000 * SCALE) (loU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hloU_posZ) hS.le
      have hrew : (1 / lo) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((loU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        rw [show lo = (loU : ℝ) / 100000 from hlo_eq]; dsimp [w]; push_cast; field_simp [hS.ne', hloU_pos.ne']; ring
      rwa [hrew]
    have hj_a : (1 / a) / w ≤ (ceilDiv (10000000 * SCALE) (firstU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hfU_posZ) hS.le
      have hrew : (1 / a) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((firstU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        dsimp [a, w]; push_cast; field_simp [hS.ne', hfU_pos.ne']; ring
      rwa [hrew]
    have hj_b : (1 / b) / w ≤ (ceilDiv (10000000 * SCALE) (lastU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hlU_posZ) hS.le
      have hrew : (1 / b) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((lastU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        dsimp [b, w]; push_cast; field_simp [hS.ne', hlU_pos.ne']; ring
      rwa [hrew]
    have hj_hi : (1 / hi) / w ≤ (ceilDiv (10000000 * SCALE) (hiU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hhiU_posZ) hS.le
      have hrew : (1 / hi) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((hiU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        rw [show hi = (hiU : ℝ) / 100000 from hhi_eq]; dsimp [w]; push_cast; field_simp [hS.ne', hhiU_pos.ne']; ring
      rwa [hrew]
    have hloU_p : 0 < loU := by omega
    have hfU_p : 0 < firstU := by omega
    have hlU_p : 0 < lastU := by omega
    have hhiU_p : 0 < hiU := by omega
    have hv1_bd : lo * (1 / lo ^ 2 - 1 / a ^ 2) / w ≤ (v1 : ℝ) / (SCALE : ℝ) := by
      have hd_pos : (0 : ℤ) < ((loU * firstU * firstU : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < loU * firstU * firstU)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE) hd_pos) hS.le
      have hsub1 : ((firstU * firstU - loU * loU : ℕ) : ℝ) = (firstU : ℝ) ^ 2 - (loU : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.mul_le_mul (by omega) (by omega))]; push_cast; ring
      have hrew : lo * (1 / lo ^ 2 - 1 / a ^ 2) / w =
          ((((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) /
            (((loU * firstU * firstU : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
        have hden1 : (((loU * firstU * firstU : ℕ) : ℤ) : ℝ) = (loU : ℝ) * (firstU : ℝ) * (firstU : ℝ) := by
          push_cast; rfl
        have hnum1 : (((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) =
            (10000000 : ℝ) * ((firstU : ℝ) ^ 2 - (loU : ℝ) ^ 2) * (SCALE : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hsub1]; norm_num only
        rw [show lo = (loU : ℝ) / 100000 from hlo_eq, hnum1, hden1]; dsimp [a, w]
        have halg : ∀ x y s : ℝ, x ≠ 0 → y ≠ 0 → s ≠ 0 →
            (x / 100000) * (1 / (x / 100000) ^ 2 - 1 / (y / 100000) ^ 2) / (1 / 100) =
            (10000000 * (y ^ 2 - x ^ 2) * s) / (x * y * y) / s := fun x y s hx hy hs => by
          field_simp [hx, hy, hs]; ring
        exact halg (loU : ℝ) (firstU : ℝ) (SCALE : ℝ) hloU_pos.ne' hfU_pos.ne' hS.ne'
      rwa [hrew]
    have hv2_bd : (1 / a ^ 2 - 1 / b ^ 2) ≤ (v2 : ℝ) / (SCALE : ℝ) := by
      have hd_pos : (0 : ℤ) < ((firstU * firstU * lastU * lastU : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < firstU * firstU * lastU * lastU)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE) hd_pos) hS.le
      have hsub2 : ((lastU * lastU - firstU * firstU : ℕ) : ℝ) = (lastU : ℝ) ^ 2 - (firstU : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.mul_le_mul hle hle)]; push_cast; ring
      have hrew : (1 / a ^ 2 - 1 / b ^ 2) =
          ((((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) /
            (((firstU * firstU * lastU * lastU : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
        have hden2 : (((firstU * firstU * lastU * lastU : ℕ) : ℤ) : ℝ) =
            (firstU : ℝ) * (firstU : ℝ) * (lastU : ℝ) * (lastU : ℝ) := by
          push_cast; rfl
        have hnum2 : (((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) =
            (10000000000 : ℝ) * ((lastU : ℝ) ^ 2 - (firstU : ℝ) ^ 2) * (SCALE : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hsub2]; norm_num only
        rw [hnum2, hden2]; dsimp [a, b]
        have halg : ∀ x y s : ℝ, x ≠ 0 → y ≠ 0 → s ≠ 0 →
            (1 / (x / 100000) ^ 2 - 1 / (y / 100000) ^ 2) =
            (10000000000 * (y ^ 2 - x ^ 2) * s) / (x * x * y * y) / s := fun x y s hx hy hs => by
          field_simp [hx, hy, hs]; ring
        exact halg (firstU : ℝ) (lastU : ℝ) (SCALE : ℝ) hfU_pos.ne' hlU_pos.ne' hS.ne'
      rwa [hrew]
    have hv3_bd : hi * (1 / b ^ 2 - 1 / hi ^ 2) / w ≤ (v3 : ℝ) / (SCALE : ℝ) := by
      have hd_pos : (0 : ℤ) < ((lastU * lastU * hiU : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < lastU * lastU * hiU)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE) hd_pos) hS.le
      have hsub3 : ((hiU * hiU - lastU * lastU : ℕ) : ℝ) = (hiU : ℝ) ^ 2 - (lastU : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.mul_le_mul (by omega) (by omega))]; push_cast; ring
      have hrew : hi * (1 / b ^ 2 - 1 / hi ^ 2) / w =
          ((((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) /
            (((lastU * lastU * hiU : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
        have hden3 : (((lastU * lastU * hiU : ℕ) : ℤ) : ℝ) = (lastU : ℝ) * (lastU : ℝ) * (hiU : ℝ) := by
          push_cast; rfl
        have hnum3 : (((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) =
            (10000000 : ℝ) * ((hiU : ℝ) ^ 2 - (lastU : ℝ) ^ 2) * (SCALE : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hsub3]; norm_num only
        rw [show hi = (hiU : ℝ) / 100000 from hhi_eq, hnum3, hden3]; dsimp [b, w]
        have halg : ∀ x y s : ℝ, x ≠ 0 → y ≠ 0 → s ≠ 0 →
            (y / 100000) * (1 / (x / 100000) ^ 2 - 1 / (y / 100000) ^ 2) / (1 / 100) =
            (10000000 * (y ^ 2 - x ^ 2) * s) / (x * x * y) / s := fun x y s hx hy hs => by
          field_simp [hx, hy, hs]; ring
        exact halg (lastU : ℝ) (hiU : ℝ) (SCALE : ℝ) hlU_pos.ne' hhiU_pos.ne' hS.ne'
      rwa [hrew]
    have hsplit_j : jumps = (1 / lo) / w + (1 / a) / w + (1 / b) / w + (1 / hi) / w := by dsimp [jumps]; ring
    have hcast_s : (secondHi : ℝ) / (SCALE : ℝ) =
        (ceilDiv (10000000 * SCALE) (loU : ℤ) : ℝ) / (SCALE : ℝ) +
        (ceilDiv (10000000 * SCALE) (firstU : ℤ) : ℝ) / (SCALE : ℝ) +
        (ceilDiv (10000000 * SCALE) (lastU : ℤ) : ℝ) / (SCALE : ℝ) +
        (ceilDiv (10000000 * SCALE) (hiU : ℤ) : ℝ) / (SCALE : ℝ) +
        (v1 : ℝ) / (SCALE : ℝ) + (v2 : ℝ) / (SCALE : ℝ) + (v3 : ℝ) / (SCALE : ℝ) := by
      dsimp [secondHi, j1]; push_cast; ring
    rw [hsplit_j, hcast_s]; dsimp [variation]; linarith
  have hsecond_nn : (0 : ℤ) ≤ secondHi := by
    have h1 : 0 ≤ jumps + variation := by
      dsimp [jumps, variation]
      have hlo_lt_a : lo ≤ a := by dsimp [lo, w]; linarith
      have hb_lt_hi : b ≤ hi := by dsimp [hi, w]; linarith
      have h1' : 0 ≤ 1 / lo ^ 2 - 1 / a ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hlo_pos) (sq_le_sq' (by linarith) hlo_lt_a))
      have h2' : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) (sq_le_sq' (by linarith) hab))
      have h3' : 0 ≤ 1 / b ^ 2 - 1 / hi ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) (sq_le_sq' (by linarith) hb_lt_hi))
      have h4' : 0 ≤ (1 / lo + 1 / a) / w + (1 / b + 1 / hi) / w := by positivity
      have h5' : 0 ≤ lo * (1 / lo ^ 2 - 1 / a ^ 2) / w := by positivity
      have h6' : 0 ≤ hi * (1 / b ^ 2 - 1 / hi ^ 2) / w := by positivity
      linarith
    exact nonneg_of_div_scale_nonneg (h1.trans hsecond_bd)

  let binsR : List (ℝ × ℝ × ℝ × ℝ) := (List.range 64).map fun n =>
    (((1 + 4 * n : ℕ) : ℝ) / 2, ((5 + 4 * n : ℕ) : ℝ) / 2, (1 : ℝ), ((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ))
  have hbins_valid : ∀ b4 ∈ binsR,
      0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff 1 (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2 := by
    intro b4 hb4
    rcases List.mem_map.mp hb4 with ⟨n, hn, rfl⟩
    have hn64 : n < 64 := List.mem_range.mp hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨by positivity, by push_cast; linarith, Or.inl ⟨?_, ?_⟩⟩
    · have hspan : ((5 + 4 * n : ℕ) : ℝ) / 2 - ((1 + 4 * n : ℕ) : ℝ) / 2 = 2 := by push_cast; ring
      rw [hspan]; norm_num
    · have hmem := (logRatI_mem_of_le (num := 5 + 4 * n) (den := 2) (by decide) (by omega) (by omega)).2
      have harg : 1 + (((1 + 4 * n : ℕ) : ℝ) / 2 + ((5 + 4 * n : ℕ) : ℝ) / 2) / 2 / 4 ≤ ((5 + 4 * n : ℕ) : ℝ) / 2 := by
        push_cast; linarith
      exact (Real.log_le_log (by positivity) harg).trans (by simpa using hmem)
  have hbins_cover : ∀ ξ : ℝ, (1 / 2 : ℝ) < ξ → ξ < (253 / 2 : ℝ) + 2 →
      ∃ b4 ∈ binsR, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1 := by
    intro ξ hloξ hhiξ
    set n := Nat.floor ((ξ - 1 / 2) / 2)
    have hn_lt : n < 64 := by
      have h1 : (ξ - 1 / 2) / 2 < 64 := by linarith
      have h2 : (n : ℝ) ≤ (ξ - 1 / 2) / 2 := Nat.floor_le (by linarith)
      exact_mod_cast (h2.trans_lt h1)
    refine ⟨(((1 + 4 * n : ℕ) : ℝ) / 2, ((5 + 4 * n : ℕ) : ℝ) / 2, 1, ((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ)),
      List.mem_map.mpr ⟨n, List.mem_range.mpr hn_lt, rfl⟩, ?_, ?_⟩
    · have h2 : (n : ℝ) ≤ (ξ - 1 / 2) / 2 := Nat.floor_le (by linarith)
      push_cast; linarith
    · have h3 : (ξ - 1 / 2) / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast; linarith

  set short0 := ceilDiv (zeroHi * 5) 8
  have hshort0_bd : windowIntegral a b w w * (((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * 1)) ≤ (short0 : ℝ) / (SCALE : ℝ) := by
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (zeroHi * 5) (by decide : (0 : ℤ) < 8)) hS.le
    have hrew : (((zeroHi * 5 : ℤ) : ℝ) / ((8 : ℤ) : ℝ)) / (SCALE : ℝ) = ((zeroHi : ℝ) / (SCALE : ℝ)) * (5 / 8) := by
      push_cast; ring
    have hfac : (((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * 1)) = 5 / 8 := by norm_num
    rw [hfac]
    exact (mul_le_mul_of_nonneg_right hwin_le_zero (by norm_num)).trans (hrew ▸ hcd)
  have hshort0_nn : (0 : ℤ) ≤ short0 := ceilDiv_nonneg_local (mul_nonneg hzero_nn (by decide)) (by decide)

  have hfold_gen : ∀ (ns : List ℕ), (∀ n ∈ ns, n < 64) → ∀ (acc1 acc2 : ℤ), 0 ≤ acc1 → 0 ≤ acc2 →
      let resF := (ns.map fun n => (1 + 4 * n, 2, (logRatI (5 + 4 * n) 2).hi)).foldl
        (fun (acc : ℤ × ℤ) (x : ℕ × ℕ × ℤ) =>
          let (p, q, lgHi) := x
          let e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
          let e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
          let m12 := if bleInt zeroHi e1 then zeroHi else e1
          let env := if bleInt m12 e2 then m12 else e2
          let wt := 2 * env
          (acc.1 + wt, acc.2 + ceilDiv (wt * lgHi) SCALE)) (acc1, acc2)
      0 ≤ resF.1 ∧ 0 ≤ resF.2 ∧
      (acc1 : ℝ) / (SCALE : ℝ) +
        ((ns.map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2)).sum) ≤
          (resF.1 : ℝ) / (SCALE : ℝ) ∧
      (acc2 : ℝ) / (SCALE : ℝ) +
        ((ns.map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2) *
            (((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ))).sum) ≤
          (resF.2 : ℝ) / (SCALE : ℝ) := by
    intro ns
    induction ns with
    | nil => intro _ acc1 acc2 ha1 ha2; simp [ha1, ha2]
    | cons n tl ih =>
      intro hns acc1 acc2 ha1 ha2
      have hn64 : n < 64 := hns n (List.mem_cons_self ..)
      have htl64 : ∀ m ∈ tl, m < 64 := fun m hm => hns m (List.mem_cons_of_mem _ hm)
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      set p := 1 + 4 * n
      set q := 2
      set lgHi := (logRatI (5 + 4 * n) 2).hi
      set e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
      set e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
      set m12 := if bleInt zeroHi e1 then zeroHi else e1
      set env := if bleInt m12 e2 then m12 else e2
      set wt := 2 * env
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (by omega : 0 < p)
      have hp2_pos : (0 : ℤ) < ((p * p : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < p * p)
      have he1_nn : 0 ≤ e1 := ceilDiv_nonneg_local (mul_nonneg hfirst_nn (by decide)) hp_pos
      have he2_nn : 0 ≤ e2 := ceilDiv_nonneg_local (mul_nonneg hsecond_nn (by decide)) hp2_pos
      have hm12_nn : 0 ≤ m12 := by
        dsimp [m12]; by_cases h : bleInt zeroHi e1 = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
        · exact hzero_nn
        · exact he1_nn
      have henv_nn : 0 ≤ env := by
        dsimp [env]; by_cases h : bleInt m12 e2 = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
        · exact hm12_nn
        · exact he2_nn
      have hwt_nn : 0 ≤ wt := by dsimp [wt]; omega
      have hlg_nn : (0 : ℤ) ≤ lgHi := by
        have hmem := (logRatI_mem_of_le (num := 5 + 4 * n) (den := 2) (by decide) (by omega) (by omega)).2
        have hpos : (0 : ℝ) ≤ Real.log (((5 + 4 * n : ℕ) : ℝ) / 2) :=
          Real.log_nonneg (by have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; linarith)
        exact nonneg_of_div_scale_nonneg (hpos.trans (by simpa using hmem))
      have hrec := ih htl64 (acc1 + wt) (acc2 + ceilDiv (wt * lgHi) SCALE) (by omega)
        (add_nonneg ha2 (ceilDiv_nonneg_local (mul_nonneg hwt_nn hlg_nn) hS_posZ))

      set ξ : ℝ := (p : ℝ) / 2
      have hξ_pos : 0 < ξ := by dsimp [ξ, p]; positivity
      have henv_bd : trapezoidFourierEnvelope a b w w ξ ≤ (env : ℝ) / (SCALE : ℝ) := by
        have hle_z : trapezoidFourierEnvelope a b w w ξ ≤ (zeroHi : ℝ) / (SCALE : ℝ) := by
          unfold trapezoidFourierEnvelope
          simp only [not_le.mpr hξ_pos, ↓reduceIte]
          exact (min_le_left _ _).trans ((min_le_left _ _).trans hwin_le_zero)
        have hle_e1 : trapezoidFourierEnvelope a b w w ξ ≤ (e1 : ℝ) / (SCALE : ℝ) := by
          unfold trapezoidFourierEnvelope
          simp only [not_le.mpr hξ_pos, ↓reduceIte]
          have h1 : (2 / a) / ξ ≤ (e1 : ℝ) / (SCALE : ℝ) := by
            have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (firstHi * (q : ℤ)) hp_pos) hS.le
            have hrew : ((firstHi : ℝ) / (SCALE : ℝ)) / ξ = (((firstHi * (q : ℤ) : ℤ) : ℝ) / ((p : ℤ) : ℝ)) / (SCALE : ℝ) := by
              dsimp [ξ, q]; push_cast; field_simp [hS.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0))]
            exact (div_le_div_of_nonneg_right hfirst_bd hξ_pos.le).trans (hrew.le.trans hcd)
          exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans h1))
        have hle_e2 : trapezoidFourierEnvelope a b w w ξ ≤ (e2 : ℝ) / (SCALE : ℝ) := by
          unfold trapezoidFourierEnvelope
          simp only [not_le.mpr hξ_pos, ↓reduceIte]
          have h1 : (jumps + variation) / ξ ^ 2 ≤ (e2 : ℝ) / (SCALE : ℝ) := by
            have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (secondHi * ((q * q : ℕ) : ℤ)) hp2_pos) hS.le
            have hrew : ((secondHi : ℝ) / (SCALE : ℝ)) / ξ ^ 2 =
                (((secondHi * ((q * q : ℕ) : ℤ) : ℤ) : ℝ) / (((p * p : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
              dsimp [ξ, q]; push_cast; field_simp [hS.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0))]; ring
            exact (div_le_div_of_nonneg_right hsecond_bd (sq_nonneg ξ)).trans (hrew.le.trans hcd)
          exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans h1))
        dsimp [env, m12]
        by_cases h1 : bleInt zeroHi e1 = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte]
        · by_cases h2 : bleInt zeroHi e2 = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte]
          · exact hle_z
          · exact hle_e2
        · by_cases h2 : bleInt e1 e2 = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte]
          · exact hle_e1
          · exact hle_e2
      have hwt_bd : (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w ξ ≤ (wt : ℝ) / (SCALE : ℝ) := by
        dsimp [wt]; push_cast; rw [mul_div_assoc]; linarith only [henv_bd]
      have hwt_lg_bd : (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w ξ * ((lgHi : ℝ) / (SCALE : ℝ)) ≤
          (ceilDiv (wt * lgHi) SCALE : ℝ) / (SCALE : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hwt_bd (div_nonneg (by exact_mod_cast hlg_nn : (0 : ℝ) ≤ (lgHi : ℝ)) hS.le)
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (wt * lgHi) hS_posZ) hS.le
        have hrew : ((wt : ℝ) / (SCALE : ℝ)) * ((lgHi : ℝ) / (SCALE : ℝ)) =
            (((wt * lgHi : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
        exact h1.trans (hrew.le.trans hcd)
      refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
      · have hcast1 : ((acc1 + wt : ℤ) : ℝ) / (SCALE : ℝ) = (acc1 : ℝ) / (SCALE : ℝ) + (wt : ℝ) / (SCALE : ℝ) := by push_cast; ring
        linarith [hrec.2.2.1]
      · have hcast2 : ((acc2 + ceilDiv (wt * lgHi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) =
            (acc2 : ℝ) / (SCALE : ℝ) + (ceilDiv (wt * lgHi) SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
        linarith [hrec.2.2.2]
  have hfold64 := hfold_gen (List.range 64) (fun n hn => List.mem_range.mp hn) short0 0 hshort0_nn le_rfl
  set foldPair := gs.fixedZeroBins64.foldl (fun (acc : ℤ × ℤ) (x : ℕ × ℕ × ℤ) =>
    let (p, q, lgHi) := x
    let e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
    let e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
    let m12 := if bleInt zeroHi e1 then zeroHi else e1
    let env := if bleInt m12 e2 then m12 else e2
    let wt := 2 * env
    (acc.1 + wt, acc.2 + ceilDiv (wt * lgHi) SCALE)) (short0, 0)
  have hfold_eq : foldPair = ((List.range 64).map fun n => (1 + 4 * n, 2, (logRatI (5 + 4 * n) 2).hi)).foldl
      (fun (acc : ℤ × ℤ) (x : ℕ × ℕ × ℤ) =>
        let (p, q, lgHi) := x
        let e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
        let e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
        let m12 := if bleInt zeroHi e1 then zeroHi else e1
        let env := if bleInt m12 e2 then m12 else e2
        let wt := 2 * env
        (acc.1 + wt, acc.2 + ceilDiv (wt * lgHi) SCALE)) (short0, 0) := by
    dsimp [foldPair]; rw [hbins64_eq]; rfl

  set shortHi := foldPair.1 + ceilDiv (secondHi * 2) 253
  set lgEndHi := (logRatI 253 2).hi
  set tailLFactor := ceilDiv (2 * (lgEndHi + SCALE)) 253 + (GridI.ofRatParts 4 64009).hi
  set longHi := foldPair.2 + ceilDiv (secondHi * tailLFactor) SCALE
  set trivHi := ceilDiv zeroHi (SCALE - 1) + 1
  set powHi := ceilDiv (zeroHi + 1) 2 + 2
  set constHi := ceilDiv (gs.gAlpha1Hi * shortHi) SCALE + longHi + trivHi + powHi + (cellB : ℤ)
  set slopeHi := shortHi + 1
  have hshortHi_nn : 0 ≤ shortHi := add_nonneg (hfold_eq ▸ hfold64.1) (ceilDiv_nonneg_local (mul_nonneg hsecond_nn (by decide)) (by decide))
  have hlgEnd_bd : Real.log (253 / 2 : ℝ) ≤ (lgEndHi : ℝ) / (SCALE : ℝ) := by
    simpa using (logRatI_mem_of_le (num := 253) (den := 2) (by decide) (by decide) (by decide)).2
  have hlgEnd_nn : (0 : ℤ) ≤ lgEndHi :=
    nonneg_of_div_scale_nonneg ((Real.log_nonneg (by norm_num)).trans hlgEnd_bd)
  have htailL_bd : (Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) + (1 + 2 / 2) / (2 * (253 / 2 : ℝ) ^ 2) ≤
      (tailLFactor : ℝ) / (SCALE : ℝ) := by
    have h1 : (Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) ≤ (ceilDiv (2 * (lgEndHi + SCALE)) 253 : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (2 * (lgEndHi + SCALE)) (by decide : (0 : ℤ) < 253)) hS.le
      have hrew : (((2 * (lgEndHi + SCALE) : ℤ) : ℝ) / ((253 : ℤ) : ℝ)) / (SCALE : ℝ) =
          (((lgEndHi : ℝ) / (SCALE : ℝ)) + 1) / (253 / 2 : ℝ) := by
        push_cast; field_simp [hS.ne']
      rw [hrew] at hcd
      exact (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans hcd
    have h2 : (1 + 2 / 2 : ℝ) / (2 * (253 / 2 : ℝ) ^ 2) ≤ ((GridI.ofRatParts 4 64009).hi : ℝ) / (SCALE : ℝ) := by
      have hmem := (GridI.ofRatParts_mem 4 (den := 64009) (by decide)).2
      have hrew : (1 + 2 / 2 : ℝ) / (2 * (253 / 2 : ℝ) ^ 2) = ((4 : ℤ) : ℝ) / ((64009 : ℕ) : ℝ) := by norm_num
      rwa [hrew]
    have hcast : (tailLFactor : ℝ) / (SCALE : ℝ) =
        (ceilDiv (2 * (lgEndHi + SCALE)) 253 : ℝ) / (SCALE : ℝ) + ((GridI.ofRatParts 4 64009).hi : ℝ) / (SCALE : ℝ) := by
      dsimp [tailLFactor]; push_cast; ring
    linarith
  have htailL_nn : (0 : ℤ) ≤ tailLFactor :=
    nonneg_of_div_scale_nonneg ((add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one) (by norm_num)) (by positivity)).trans htailL_bd)
  have hlongHi_nn : 0 ≤ longHi := add_nonneg (hfold_eq ▸ hfold64.2.1)
    (ceilDiv_nonneg_local (mul_nonneg hsecond_nn htailL_nn) hS_posZ)
  have htriv_nn : 0 ≤ trivHi := add_nonneg (ceilDiv_nonneg_local hzero_nn (by unfold SCALE; decide)) (by decide)
  have hpow_nn : 0 ≤ powHi := add_nonneg (ceilDiv_nonneg_local (by omega) (by decide)) (by decide)
  have hgAlpha_bd : clampedGAlpha 1 ≤ (gs.gAlpha1Hi : ℝ) / (SCALE : ℝ) := by
    rw [hgAlpha_eq]; exact computeGAlpha1Hi_sound
  have hgAlpha_nn : (0 : ℤ) ≤ gs.gAlpha1Hi := nonneg_of_div_scale_nonneg ((clampedGAlpha_nonneg 1).trans hgAlpha_bd)
  have hconstHi_nn : 0 ≤ constHi := by
    have h1 : 0 ≤ ceilDiv (gs.gAlpha1Hi * shortHi) SCALE := ceilDiv_nonneg_local (mul_nonneg hgAlpha_nn hshortHi_nn) hS_posZ
    dsimp [constHi]; omega
  have hslopeHi_nn : 0 ≤ slopeHi := by dsimp [slopeHi]; omega

  have hpsi_bd : ‖trapezoidPsiSum a b w w ψ t‖ ≤
      ((shortHi : ℝ) / (SCALE : ℝ)) * (Real.log (f : ℝ) + clampedGAlpha 1 + Real.log (4 + |t|)) +
      (longHi : ℝ) / (SCALE : ℝ) +
      windowIntegral a b w w * (Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w)))) := by
    refine norm_trapezoidPsiSum_le_of_grh hGRH hw_pos hw_pos hlo_pos hab ψ hprim hψ t _ fun S hS_z => ?_
    have hz := trapezoidZeroSum_le_of_binPartition hGRH ψ hprim hψ hw_pos hw_pos hlo_pos hab
      (α := 1) (r := 1 / 2) (E := 253 / 2) (w := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      binsR hbins_valid hbins_cover t S hS_z
    refine hz.trans ?_
    have hL_nn : 0 ≤ Real.log (f : ℝ) + clampedGAlpha 1 + Real.log (4 + |t|) := add_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))) (clampedGAlpha_nonneg 1))
        (Real.log_nonneg (by linarith [abs_nonneg t]))
    have hA_le :
        windowIntegral a b w w * (((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * 1)) +
        (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1).sum +
        (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) / (253 / 2 : ℝ) ≤
          (shortHi : ℝ) / (SCALE : ℝ) := by
      have hmap1 : (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1) =
          (List.range 64).map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2) := by
        simp [binsR, List.map_map]
      have htail1 : (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) / (253 / 2 : ℝ) ≤
          (ceilDiv (secondHi * 2) 253 : ℝ) / (SCALE : ℝ) := by
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (secondHi * 2) (by decide : (0 : ℤ) < 253)) hS.le
        have hrew : (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) / (253 / 2 : ℝ) =
            (jumps + variation) * 2 / 253 := by ring
        have hrew2 : (((secondHi * 2 : ℤ) : ℝ) / ((253 : ℤ) : ℝ)) / (SCALE : ℝ) =
            ((secondHi : ℝ) / (SCALE : ℝ)) * 2 / 253 := by push_cast; ring
        rw [hrew]; rw [hrew2] at hcd
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsecond_bd (by norm_num)) (by norm_num)).trans hcd
      have hcast : (shortHi : ℝ) / (SCALE : ℝ) = (foldPair.1 : ℝ) / (SCALE : ℝ) + (ceilDiv (secondHi * 2) 253 : ℝ) / (SCALE : ℝ) := by
        dsimp [shortHi]; push_cast; ring
      have hf1 := hfold64.2.2.1; rw [← hfold_eq] at hf1
      rw [hmap1, hcast]; linarith
    have hB_le :
        (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1 * b4.2.2.2).sum +
        (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) *
          ((Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) + (1 + 2 / 2) / (2 * (253 / 2 : ℝ) ^ 2)) ≤
          (longHi : ℝ) / (SCALE : ℝ) := by
      have hmap2 : (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1 * b4.2.2.2) =
          (List.range 64).map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2) *
            (((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ)) := by
        simp [binsR, List.map_map]
      have htail2 : (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) *
          ((Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) + (1 + 2 / 2) / (2 * (253 / 2 : ℝ) ^ 2)) ≤
          (ceilDiv (secondHi * tailLFactor) SCALE : ℝ) / (SCALE : ℝ) := by
        have h1 : 2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation) = jumps + variation := by ring
        rw [h1]
        have hmul := mul_le_mul hsecond_bd htailL_bd
          (add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one) (by norm_num)) (by positivity))
          (div_nonneg (by exact_mod_cast hsecond_nn) hS.le)
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (secondHi * tailLFactor) hS_posZ) hS.le
        have hrew : ((secondHi : ℝ) / (SCALE : ℝ)) * ((tailLFactor : ℝ) / (SCALE : ℝ)) =
            (((secondHi * tailLFactor : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
        exact hmul.trans (hrew.le.trans hcd)
      have hcast : (longHi : ℝ) / (SCALE : ℝ) = (foldPair.2 : ℝ) / (SCALE : ℝ) + (ceilDiv (secondHi * tailLFactor) SCALE : ℝ) / (SCALE : ℝ) := by
        dsimp [longHi]; push_cast; ring
      have hf2 := hfold64.2.2.2; rw [← hfold_eq] at hf2
      simp only [Int.cast_zero, zero_div, zero_add] at hf2
      rw [hmap2, hcast]; linarith
    exact add_le_add (mul_le_mul_of_nonneg_right hA_le hL_nn) hB_le

  have htriv_bd : windowIntegral a b w w * (Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w)))) ≤
      (trivHi : ℝ) / (SCALE : ℝ) := by
    have he1 : Real.exp (-(a - w) / 2) ≤ 1 / (20 : ℝ) ^ 10 := by
      have : -(a - w) / 2 = -(lo / 2) := by dsimp [lo]; ring
      rw [this]; exact exp_neg_le_of_ge_30 (by linarith only [hlo300])
    have he2 : Real.exp (-2 * (a - w)) ≤ 1 / (20 : ℝ) ^ 10 := by
      have : -2 * (a - w) = -(2 * lo) := by dsimp [lo]; ring
      rw [this]; exact exp_neg_le_of_ge_30 (by linarith only [hlo300])
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * (a - w)) := by
      have h20 : (1 / (20 : ℝ) ^ 10) ≤ 1 / 2 := by norm_num
      linarith only [he2, h20]
    have hfrac : Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w))) ≤ 1 / ((SCALE : ℝ) - 1) := by
      have h1 : Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w))) ≤ 2 / (20 : ℝ) ^ 10 := by
        calc _ ≤ (1 / (20 : ℝ) ^ 10) / (1 / 2 : ℝ) := div_le_div₀ (by norm_num) he1 (by norm_num) hden_ge
          _ = 2 / (20 : ℝ) ^ 10 := by ring
      have h2 : 2 / (20 : ℝ) ^ 10 ≤ 1 / ((SCALE : ℝ) - 1) := by unfold SCALE; norm_num
      exact h1.trans h2
    have hSm1_posZ : (0 : ℤ) < SCALE - 1 := by unfold SCALE; decide
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real zeroHi hSm1_posZ) hS.le
    have hrew : ((zeroHi : ℝ) / (SCALE : ℝ)) * (1 / ((SCALE : ℝ) - 1)) =
        ((zeroHi : ℝ) / ((SCALE - 1 : ℤ) : ℝ)) / (SCALE : ℝ) := by push_cast; ring
    have hcast : (trivHi : ℝ) / (SCALE : ℝ) = (ceilDiv zeroHi (SCALE - 1) : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ) := by
      dsimp [trivHi]; push_cast; ring
    have hmul := mul_le_mul hwin_le_zero hfrac (div_nonneg (Real.exp_pos _).le (by linarith only [hden_ge]))
      (div_nonneg (by exact_mod_cast hzero_nn : (0 : ℝ) ≤ (zeroHi : ℝ)) hS.le)
    rw [hrew] at hmul; rw [hcast]; linarith only [hmul, hcd, div_nonneg zero_le_one hS.le]
  have hsub_bd := norm_trapezoidPrimeSum_sub_psi_le_large hw_pos hw_pos hlo300 hab hN_pos hlogN ψ t
  have homit_bd : (cellB : ℝ) * (Real.exp (-(a - w) / 2) / (a - w)) ≤ (cellB : ℝ) / (SCALE : ℝ) := by
    have he1 : Real.exp (-(a - w) / 2) ≤ 1 / (20 : ℝ) ^ 10 := by
      have : -(a - w) / 2 = -(lo / 2) := by dsimp [lo]; ring
      rw [this]; exact exp_neg_le_of_ge_30 (by linarith only [hlo300])
    have hfrac : Real.exp (-(a - w) / 2) / (a - w) ≤ 1 / (SCALE : ℝ) := by
      have h1 : (1 / (20 : ℝ) ^ 10) / 300 ≤ 1 / (SCALE : ℝ) := by unfold SCALE; norm_num
      exact (div_le_div₀ (by norm_num) he1 (by norm_num) hlo300).trans h1
    calc (cellB : ℝ) * (Real.exp (-(a - w) / 2) / (a - w))
        ≤ (cellB : ℝ) * (1 / (SCALE : ℝ)) := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = (cellB : ℝ) / (SCALE : ℝ) := by ring
  have hsq_bd :
      (1 / 2 : ℝ) * (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
          (fun p : ℕ => p.Prime ∧ (a - w) / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        1 / (2 * (SCALE : ℝ)) ≤ (powHi : ℝ) / (SCALE : ℝ) := by
    have hfilt_eq :
        (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
          (fun p : ℕ => p.Prime ∧ (a - w) / 2 ≤ Real.log (p : ℝ)) =
        (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp ((a - w) / 2) ≤ (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter]
      exact and_congr_right fun _ => and_congr_right fun hp => Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)
    rw [hfilt_eq]
    have hsp := sum_inv_primes_Icc_le_log_add_inv_scale hGRH (u := lo / 2) (v := hi / 2)
      (by linarith only [hlo300]) (by dsimp [lo, hi]; linarith only [hab, hw_pos])
    have hdiv2 : (hi / 2) / (lo / 2) = hi / lo := by ring
    rw [hdiv2] at hsp
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (zeroHi + 1) (by decide : (0 : ℤ) < 2)) hS.le
    have hrew : ((zeroHi + 1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) / (SCALE : ℝ) = (1 / 2 : ℝ) * ((zeroHi : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ)) := by
      push_cast; ring
    have hcast : (powHi : ℝ) / (SCALE : ℝ) = (ceilDiv (zeroHi + 1) 2 : ℝ) / (SCALE : ℝ) + 2 / (SCALE : ℝ) := by
      dsimp [powHi]; push_cast; ring
    have h12 : 1 / (2 * (SCALE : ℝ)) ≤ 2 / (SCALE : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hS]; linarith only [hS]
    rw [hrew] at hcd; rw [hcast]; exact by
      change (1 / 2 : ℝ) * (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) + 1 / (2 * (SCALE : ℝ)) ≤ _
      linarith only [hsp, hzero_bd, hcd, h12]
  have hshort_nnR : (0 : ℝ) ≤ (shortHi : ℝ) := by exact_mod_cast hshortHi_nn
  have hconst_nnR : (0 : ℝ) ≤ (constHi : ℝ) := by exact_mod_cast hconstHi_nn
  have hslope_nnR : (0 : ℝ) ≤ (slopeHi : ℝ) := by exact_mod_cast hslopeHi_nn
  have hg_mul_bd : ((shortHi : ℝ) / (SCALE : ℝ)) * clampedGAlpha 1 ≤
      (ceilDiv (gs.gAlpha1Hi * shortHi) SCALE : ℝ) / (SCALE : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hgAlpha_bd (div_nonneg hshort_nnR hS.le)
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (gs.gAlpha1Hi * shortHi) hS_posZ) hS.le
    have hrew : ((shortHi : ℝ) / (SCALE : ℝ)) * ((gs.gAlpha1Hi : ℝ) / (SCALE : ℝ)) =
        (((gs.gAlpha1Hi * shortHi : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
    exact h1.trans (hrew.le.trans hcd)
  have hres_eq : res = (SciHi.normPos constHi (-10), SciHi.normPos slopeHi (-10), SciHi.normPos shortHi (-10)) := rfl
  have hpow10 : (10 : ℝ) ^ (-10 : ℤ) = (SCALE : ℝ)⁻¹ := by unfold SCALE; norm_num
  have hdiv10 : ∀ z : ℤ, (z : ℝ) / (SCALE : ℝ) ≤ (z : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := fun z => by
    rw [hpow10, ← div_eq_mul_inv]
  have hc_mem := SciHi.normPos_mem (div_nonneg hconst_nnR hS.le) constHi (-10) (hdiv10 constHi)
  have hs_mem := SciHi.normPos_mem (div_nonneg hslope_nnR hS.le) slopeHi (-10) (hdiv10 slopeHi)
  have hf_mem := SciHi.normPos_mem (div_nonneg hshort_nnR hS.le) shortHi (-10) (hdiv10 shortHi)
  have hc_val_nn : 0 ≤ (SciHi.normPos constHi (-10)).val := (div_nonneg hconst_nnR hS.le).trans hc_mem.2
  have hs_val_nn : 0 ≤ (SciHi.normPos slopeHi (-10)).val := (div_nonneg hslope_nnR hS.le).trans hs_mem.2
  have hf_val_nn : 0 ≤ (SciHi.normPos shortHi (-10)).val := (div_nonneg hshort_nnR hS.le).trans hf_mem.2
  rw [hres_eq]
  dsimp only
  refine ⟨hc_mem.1, hs_mem.1, hf_mem.1, hc_val_nn, hs_val_nn, hf_val_nn, ?_⟩
  have htri : ‖trapezoidPrimeSum a b w w N ψ t‖ ≤
      ‖trapezoidPsiSum a b w w ψ t‖ + ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b w w ψ t) (trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t)
    simpa [add_sub_cancel] using h
  have hconst_cast : (constHi : ℝ) / (SCALE : ℝ) =
      (ceilDiv (gs.gAlpha1Hi * shortHi) SCALE : ℝ) / (SCALE : ℝ) +
      (longHi : ℝ) / (SCALE : ℝ) + (trivHi : ℝ) / (SCALE : ℝ) +
      (powHi : ℝ) / (SCALE : ℝ) + (cellB : ℝ) / (SCALE : ℝ) := by
    have hdef : constHi = ceilDiv (gs.gAlpha1Hi * shortHi) SCALE + longHi + trivHi + powHi + (cellB : ℤ) := rfl
    rw [hdef]; push_cast; ring
  have hslope_ge : (shortHi : ℝ) / (SCALE : ℝ) ≤ (slopeHi : ℝ) / (SCALE : ℝ) := by
    have hdef : slopeHi = shortHi + 1 := rfl
    rw [hdef]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hS.le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hlogt_nn : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hterm_f : ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (f : ℝ) ≤ (SciHi.normPos slopeHi (-10)).val * Real.log (f : ℝ) :=
    mul_le_mul_of_nonneg_right (hslope_ge.trans hs_mem.2) hlogf_nn
  have hterm_t : ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (4 + |t|) ≤ (SciHi.normPos shortHi (-10)).val * Real.log (4 + |t|) :=
    mul_le_mul_of_nonneg_right hf_mem.2 hlogt_nn
  have hconst_le : (constHi : ℝ) / (SCALE : ℝ) ≤ (SciHi.normPos constHi (-10)).val := hc_mem.2
  calc ‖trapezoidPrimeSum a b w w N ψ t‖
      ≤ ‖trapezoidPsiSum a b w w ψ t‖ + ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ := htri
    _ ≤ ((shortHi : ℝ) / (SCALE : ℝ) * (clampedGAlpha 1 + Real.log (f : ℝ) + Real.log (4 + |t|)) +
          (longHi : ℝ) / (SCALE : ℝ) + (trivHi : ℝ) / (SCALE : ℝ)) +
        ((cellB : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ)) := by
          have h1 : ‖trapezoidPsiSum a b w w ψ t‖ ≤
              (shortHi : ℝ) / (SCALE : ℝ) * (clampedGAlpha 1 + Real.log (f : ℝ) + Real.log (4 + |t|)) +
              (longHi : ℝ) / (SCALE : ℝ) + (trivHi : ℝ) / (SCALE : ℝ) := by
            linarith only [hpsi_bd, htriv_bd]
          have h2 : ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ ≤
              (cellB : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ) := by
            linarith only [hsub_bd, homit_bd, hsq_bd]
          exact add_le_add h1 h2
    _ = ((shortHi : ℝ) / (SCALE : ℝ) * clampedGAlpha 1 + (longHi : ℝ) / (SCALE : ℝ) +
          (trivHi : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ) + (cellB : ℝ) / (SCALE : ℝ)) +
        ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (f : ℝ) +
        ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (4 + |t|) := by ring
    _ ≤ (constHi : ℝ) / (SCALE : ℝ) +
        (SciHi.normPos slopeHi (-10)).val * Real.log (f : ℝ) +
        (SciHi.normPos shortHi (-10)).val * Real.log (4 + |t|) := by
          have h0 : (shortHi : ℝ) / (SCALE : ℝ) * clampedGAlpha 1 + (longHi : ℝ) / (SCALE : ℝ) +
              (trivHi : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ) + (cellB : ℝ) / (SCALE : ℝ) ≤
              (constHi : ℝ) / (SCALE : ℝ) := by rw [hconst_cast]; linarith only [hg_mul_bd]
          linarith only [h0, hterm_f, hterm_t]
    _ ≤ (SciHi.normPos constHi (-10)).val +
        (SciHi.normPos slopeHi (-10)).val * Real.log (f : ℝ) +
        (SciHi.normPos shortHi (-10)).val * Real.log (4 + |t|) := by
          linarith only [hconst_le]

theorem checkCoarseEnvList_mem_of_get
    {gs : CoarseSharedGrids} {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {idx : ℕ} {e : CoarseEnvEntry} (hget : envTab.get idx = some e) :
    801000 ≤ e.sLoU ∧ e.sLoU ≤ e.sHiU ∧
    (e.cSci, e.sSci, e.fSci) = computeEnvAlpha1U gs e.cellB e.sLoU e.sHiU := by
  have hfin_supp : ∀ t : CoarseEnvTab, ∃ S : Finset ℕ, S.card = t.size ∧ ∀ k, k ∈ S ↔ (t.get k).isSome := by
    intro t
    induction t with
    | empty => exact ⟨∅, rfl, fun k => by simp [CoarseEnvTab.get]⟩
    | node e0 ev od ihev ihod =>
      rcases ihev with ⟨Se, hSe_c, hSe_m⟩
      rcases ihod with ⟨So, hSo_c, hSo_m⟩
      let S1 := Se.image (fun m => 2 * m + 1)
      let S2 := So.image (fun m => 2 * m + 2)
      refine ⟨insert 0 (S1 ∪ S2), ?_, ?_⟩
      · have h0not : 0 ∉ S1 ∪ S2 := by
          simp only [S1, S2, Finset.mem_union, Finset.mem_image]; rintro (⟨m, _, hm⟩ | ⟨m, _, hm⟩) <;> omega
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro k h1 h2
          rcases Finset.mem_image.mp h1 with ⟨m1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨m2, _, heq⟩; omega
        rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          Finset.card_image_of_injective _ (fun a b h => by omega), hSe_c, hSo_c]
        simp only [CoarseEnvTab.size]; omega
      · intro k
        cases k with
        | zero => simp [CoarseEnvTab.get]
        | succ k' =>
          simp only [Finset.mem_insert, Finset.mem_union, S1, S2, Finset.mem_image, CoarseEnvTab.get]
          split_ifs with hpar
          · have hpar0 : k' % 2 = 0 := beq_iff_eq.mp hpar
            rw [← hSe_m]
            constructor
            · rintro (h0 | ⟨m, hm, hmk⟩ | ⟨m, _, hmk⟩)
              · exact False.elim h0
              · have : m = k' / 2 := by omega
                exact this ▸ hm
              · omega
            · intro hk; exact Or.inr (Or.inl ⟨k' / 2, hk, by omega⟩)
          · have hpar1 : k' % 2 ≠ 0 := fun h => hpar (beq_iff_eq.mpr h)
            rw [← hSo_m]
            constructor
            · rintro (h0 | ⟨m, _, hmk⟩ | ⟨m, hm, hmk⟩)
              · exact False.elim h0
              · omega
              · have : m = k' / 2 := by omega
                exact this ▸ hm
            · intro hk; exact Or.inr (Or.inr ⟨k' / 2, hk, by omega⟩)
  have hlist_ok : ∀ (start : ℕ) (xs : List CoarseEnvEntry),
      checkCoarseEnvList gs envTab start xs = true →
      ∀ j < xs.length, ∃ e', envTab.get (start + j) = some e' ∧
        801000 ≤ e'.sLoU ∧ e'.sLoU ≤ e'.sHiU ∧
        (e'.cSci, e'.sSci, e'.fSci) = computeEnvAlpha1U gs e'.cellB e'.sLoU e'.sHiU := by
    intro start xs
    induction xs generalizing start with
    | nil => intro _ j hj; simp at hj
    | cons hd tl ih =>
      intro hchk j hj
      simp only [checkCoarseEnvList, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hchk
      cases j with
      | zero =>
        exact ⟨hd, by simpa using hchk.1.1.1.1, hchk.1.1.1.2, hchk.1.1.2, hchk.1.2⟩
      | succ j' =>
        have h1 := ih (start + 1) hchk.2 j' (by simp at hj; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  rcases hfin_supp envTab with ⟨S, hS_card, hS_mem⟩
  have hsub : Finset.range envs.length ⊆ S := fun k hk => by
    rw [hS_mem]
    obtain ⟨e', he', _⟩ := hlist_ok 0 envs hEnvs k (Finset.mem_range.mp hk)
    simp only [Nat.zero_add] at he'
    simp [he']
  have heq_fin : Finset.range envs.length = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hS_card, hSz])
  have hidx_lt : idx < envs.length := by
    rw [← Finset.mem_range, heq_fin, hS_mem]; simp [hget]
  obtain ⟨e', he', h1, h2, h3⟩ := hlist_ok 0 envs hEnvs idx hidx_lt
  simp only [Nat.zero_add, hget, Option.some.injEq] at he'
  subst he'
  exact ⟨h1, h2, h3⟩

theorem evalCoarseSingleEnv_sound
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {envTab : CoarseEnvTab} {cellB sLoU sHiU envIdx : ℕ}
    {massS logMS intS : SciHi}
    (heval : evalCoarseSingleEnv gs envTab cellB sLoU sHiU envIdx massS logMS = some intS)
    {c s f_c mass logM : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f_c) (hmass0 : 0 ≤ mass) (hlogM0 : 0 ≤ logM)
    (hEnv : ∀ e, envTab.get envIdx = some e →
      c ≤ e.cSci.val ∧ s ≤ e.sSci.val ∧ f_c ≤ e.fSci.val)
    (hmass : SciHi.MemUpper mass massS) (hlogM : SciHi.MemUpper logM logMS) :
    let Δ : ℝ := 1 / 1000
    let ksc : ℝ := Real.exp (3 * Δ / 2)
    let km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / ksc
    let km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / ksc
    SciHi.MemUpper (singleEnvReal km0 km1 ksc c s f_c mass logM) intS := by
  intro Δ ksc km0 km1
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true, beq_iff_eq] at hGrids'
  have hmoms_eq : gs.linearMomentsSci = computeKernelMomentsSci := hGrids'.1.1.1.1.1.1.1.2
  have hexp32_eq : gs.expThreeHalfDelta = expSciHiRat 3 2000 := hGrids'.1.1.1.1.1.1.2
  unfold evalCoarseSingleEnv at heval
  cases hget : envTab.get envIdx with
  | none => simp [hget, Bind.bind, Option.bind] at heval
  | some e =>
    simp only [hget, Bind.bind, Option.bind] at heval
    split_ifs at heval with hbad1 hbad2
    simp only [Option.some.injEq] at heval
    have he_wf : e.cSci.isWF = true ∧ e.sSci.isWF = true ∧ e.fSci.isWF = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad2
      exact ⟨hbad2.1.1, hbad2.1.2, hbad2.2⟩
    obtain ⟨hc_le, hs_le, hf_le⟩ := hEnv e hget
    have hc_mem : SciHi.MemUpper c e.cSci := ⟨SciHi.mant_nonneg_of_isWF he_wf.1, hc_le⟩
    have hs_mem : SciHi.MemUpper s e.sSci := ⟨SciHi.mant_nonneg_of_isWF he_wf.2.1, hs_le⟩
    have hf_mem : SciHi.MemUpper f_c e.fSci := ⟨SciHi.mant_nonneg_of_isWF he_wf.2.2, hf_le⟩
    have hkm := computeKernelMomentsSci_sound
    have hksc_pos : 0 < ksc := Real.exp_pos _
    have hkm0_nn : 0 ≤ km0 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) hksc_pos.le
    have hkm1_nn : 0 ≤ km1 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) hksc_pos.le
    have hkm0_mem : SciHi.MemUpper km0 gs.linearMomentsSci.1 := by
      rw [hmoms_eq]
      refine ⟨by decide, ?_⟩
      rw [div_le_iff₀ hksc_pos, mul_comm]; exact hkm.1
    have hkm1_mem : SciHi.MemUpper km1 gs.linearMomentsSci.2 := by
      rw [hmoms_eq]
      refine ⟨by decide, ?_⟩
      rw [div_le_iff₀ hksc_pos, mul_comm]; exact hkm.2.1
    have hksc_mem : SciHi.MemUpper ksc gs.expThreeHalfDelta := by
      rw [hexp32_eq]; exact hkm.2.2
    have hfixed_mem : SciHi.MemUpper (km0 * c + km1 * f_c)
        ((gs.linearMomentsSci.1.mul e.cSci).add (gs.linearMomentsSci.2.mul e.fSci)) :=
      SciHi.add_mem (mul_nonneg hkm0_nn hc0) (mul_nonneg hkm1_nn hf0)
        (SciHi.mul_mem hkm0_nn hc0 hkm0_mem hc_mem) (SciHi.mul_mem hkm1_nn hf0 hkm1_mem hf_mem)
    have hlogf_mem : SciHi.MemUpper (km0 * s) (gs.linearMomentsSci.1.mul e.sSci) :=
      SciHi.mul_mem hkm0_nn hs0 hkm0_mem hs_mem
    have hraw_mem : SciHi.MemUpper ((km0 * c + km1 * f_c) * mass + (km0 * s) * logM)
        ((((gs.linearMomentsSci.1.mul e.cSci).add (gs.linearMomentsSci.2.mul e.fSci)).mul massS).add
          ((gs.linearMomentsSci.1.mul e.sSci).mul logMS)) :=
      SciHi.add_mem (mul_nonneg (add_nonneg (mul_nonneg hkm0_nn hc0) (mul_nonneg hkm1_nn hf0)) hmass0)
        (mul_nonneg (mul_nonneg hkm0_nn hs0) hlogM0)
        (SciHi.mul_mem (add_nonneg (mul_nonneg hkm0_nn hc0) (mul_nonneg hkm1_nn hf0)) hmass0 hfixed_mem hmass)
        (SciHi.mul_mem (mul_nonneg hkm0_nn hs0) hlogM0 hlogf_mem hlogM)
    have hnum_nn : 0 ≤ ((km0 * c + km1 * f_c) * mass + (km0 * s) * logM) * ksc := by positivity
    have hnum_mem := SciHi.mul_mem (by positivity) hksc_pos.le hraw_mem hksc_mem
    have hpi_lo : (((GridI.ofRatParts 314 100).lo : ℝ) / (SCALE : ℝ)) ≤ Real.pi := by
      have h1 := (GridI.ofRatParts_mem 314 (den := 100) (by decide)).1
      have h2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have h3 : ((314 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) = (3.14 : ℝ) := by norm_num
      linarith
    have hpi_pos : (0 : ℤ) < (GridI.ofRatParts 314 100).lo := by decide
    have hdiv_mem := SciHi.divPosLo_mem hnum_nn hpi_pos hpi_lo hnum_mem
    rw [← heval]
    have hrew : singleEnvReal km0 km1 ksc c s f_c mass logM =
        (((km0 * c + km1 * f_c) * mass + (km0 * s) * logM) * ksc) / Real.pi := by
      unfold singleEnvReal; ring
    rw [hrew]
    exact hdiv_mem

end BuchstabSwitchingK2.FiniteSlabs
