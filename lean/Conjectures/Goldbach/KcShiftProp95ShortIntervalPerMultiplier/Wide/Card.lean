import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Base
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Diag
namespace KcShift95.Wide
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10.MW
noncomputable section
theorem block_card_wide (P : ModelParamsW) (d : ℕ) (v : Point)
    (hY : 1 ≤ P.Y) (hD : 1 ≤ P.D) (hW : P.Wn = (2^18 * P.R * P.D * P.Y : ℕ))
    (hR : P.R ≤ P.Y) :
    (((KSC.wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d).card : ℕ) : ℝ) ≤
      100000000000000 * (P.D : ℝ)^2 * (P.Y : ℝ)^5 := by
  have hsub : KSC.wgS P.wbox P.Y d P.r v ⊆
      Finset.Icc (-P.Wn) P.Wn ×ˢ Finset.Icc (-P.Wn) P.Wn :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at hcard
  have hW0 : 0 ≤ P.Wn := by rw [hW]; positivity
  have hn : (P.Wn + 1 - -P.Wn).toNat ≤ 1000000 * P.D * P.Y^2 := by
    rw [hW]
    have he : ((((2^18 * P.R * P.D * P.Y : ℕ) : ℤ) : ℤ) + 1 - -((2^18 * P.R * P.D * P.Y : ℕ) : ℤ)) =
        ((2*(2^18 * P.R * P.D * P.Y)+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
    have h1 : P.R * P.D * P.Y ≤ P.Y * P.D * P.Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)
    have h2 : 1 ≤ P.D * P.Y^2 := Nat.mul_pos hD (Nat.pow_pos hY)
    norm_num at h1 ⊢
    nlinarith
  have hAc : (Ad P.lam P.H P.Jp P.Y d).card ≤ 4*P.Y := by
    have hs : Ad P.lam P.H P.Jp P.Y d ⊆ Finset.Icc P.Y (4*P.Y) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hh := Finset.card_le_card hs
    rw [Nat.card_Icc] at hh
    omega
  rw [Finset.card_product]
  have hh := Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul hn hn)) hAc
  have hhR : ((KSC.wgS P.wbox P.Y d P.r v).card : ℝ) * ((Ad P.lam P.H P.Jp P.Y d).card : ℝ) ≤
      ((1000000 * P.D * P.Y^2 : ℕ) : ℝ)^2 * (4*P.Y) := by simpa only [sq] using (show ((KSC.wgS P.wbox P.Y d P.r v).card : ℝ) * ((Ad P.lam P.H P.Jp P.Y d).card : ℝ) ≤ ((1000000 * P.D * P.Y^2 : ℕ) : ℝ)*((1000000 * P.D * P.Y^2 : ℕ) : ℝ)*(4*P.Y) by exact_mod_cast hh)
  push_cast at hhR ⊢
  nlinarith [show (0:ℝ) ≤ (P.D:ℝ)^2*(P.Y:ℝ)^5 by positivity]

theorem staircase_factor_le_sq {θ₂ ι : ℝ} (hθ₂ : 0 < θ₂) (hι : 0 < ι)
    {L : ℝ} (hL1 : 1 ≤ L) (hL20 : Real.exp 20 ≤ L) (hLgap : 330 ≤ L ^ (1 - (θ₂ + ι)))
    {Y D m : ℕ} (hY : 1 ≤ Y) (hD : 1 ≤ D)
    (hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂)
    (hDhi : D ≤ (4 * Y) ^ (2 * ⌊L ^ ι⌋₊))
    (hm : (m : ℝ) ≤ 100000000000000 * (D : ℝ) ^ 2 * (Y : ℝ) ^ 5) :
    ((2 * (Nat.log 2 m + 2 : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by
  have hLpos : 0 < L := by linarith
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι.le
  have hLθι : L ^ θ₂ * L ^ ι = L ^ (θ₂ + ι) := (Real.rpow_add hLpos θ₂ ι).symm
  have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL1 (by linarith)
  have hlogm : (Nat.log 2 m : ℝ) ≤ 160 * L ^ (θ₂ + ι) := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.log_zero_right, Nat.cast_zero]; positivity
    · have h2pow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hmpos.ne'
      have h2pos : (0 : ℝ) < ((2 ^ Nat.log 2 m : ℕ) : ℝ) := by positivity
      have hlog1 : Real.log ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log h2pos h2pow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog1
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have hlogD : Real.log (D : ℝ) ≤ (2 * L ^ ι) * (2 + 4 * L ^ θ₂) := by
        have hDR : (D : ℝ) ≤ (4 * (Y : ℝ)) ^ (2 * ⌊L ^ ι⌋₊) := by exact_mod_cast hDhi
        have hlD := Real.log_le_log hDpos hDR
        rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at hlD
        have hlog4 : Real.log 4 ≤ 2 := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_lt_d9]
        have hfl : (⌊L ^ ι⌋₊ : ℝ) ≤ L ^ ι := Nat.floor_le (by positivity)
        have h2fl : ((2 * ⌊L ^ ι⌋₊ : ℕ) : ℝ) ≤ 2 * L ^ ι := by push_cast; linarith
        have h4Y0 : 0 ≤ Real.log 4 + Real.log (Y : ℝ) := add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by exact_mod_cast hY))
        calc Real.log (D : ℝ) ≤ ((2 * ⌊L ^ ι⌋₊ : ℕ) : ℝ) * (Real.log 4 + Real.log (Y : ℝ)) := hlD
          _ ≤ (2 * L ^ ι) * (2 + 4 * L ^ θ₂) :=
              mul_le_mul h2fl (by linarith) h4Y0 (by positivity)
      have hlog5e6 : Real.log (100000000000000 : ℝ) ≤ 36 := by
        have h5 : (100000000000000 : ℝ) ≤ Real.exp 36 := by
          have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h16 : Real.exp 36 = (Real.exp 1) ^ 36 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h16]
          have h2 : (2.718 : ℝ) ^ 36 ≤ (Real.exp 1) ^ 36 :=
            pow_le_pow_left₀ (by norm_num) he.le 36
          norm_num at h2
          linarith
        have := Real.log_le_log (by norm_num) h5
        rwa [Real.log_exp] at this
      have hlogM : Real.log (m : ℝ) ≤ 80 * L ^ (θ₂ + ι) := by
        have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
        have hl := Real.log_le_log hmposR hm
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        have h1 : (2 : ℝ) * ((2 * L ^ ι) * (2 + 4 * L ^ θ₂)) =
            8 * L ^ ι + 16 * (L ^ θ₂ * L ^ ι) := by ring
        rw [hLθι] at h1
        have hLιle : L ^ ι ≤ L ^ (θ₂ + ι) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hLθle : L ^ θ₂ ≤ L ^ (θ₂ + ι) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hlogY' : 5 * Real.log (Y : ℝ) ≤ 20 * L ^ θ₂ := by linarith
        linarith
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
  have hbase : (2 * (Nat.log 2 m + 2 : ℕ) : ℝ) ≤ L := by
    have hsplit : L ^ (1 - (θ₂ + ι)) * L ^ (θ₂ + ι) = L := by
      rw [← Real.rpow_add hLpos]; ring_nf; exact Real.rpow_one L
    have hmul := mul_le_mul_of_nonneg_right hLgap (by positivity : 0 ≤ L ^ (θ₂ + ι))
    rw [hsplit] at hmul
    push_cast
    linarith
  exact pow_le_pow_left₀ (by positivity) hbase 2


end
end KcShift95.Wide
