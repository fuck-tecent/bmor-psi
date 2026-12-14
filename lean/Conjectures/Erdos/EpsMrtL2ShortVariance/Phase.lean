import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Finset MeasureTheory OAI.JointDickman OAI.Problem337 OAI.TwoPointCorrelations
open scoped Classical ComplexConjugate

noncomputable section

private theorem log_phase_window_norm {t x H : ℝ} (hx : 1 ≤ x)
    (hH : H ≤ x) (ht : |t| ≤ x) (ht0 : t ≠ 0) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, halaszPowerPhase t n‖ ≤ 64 * x / |t| := by
  let L := ⌊x⌋₊ + 1
  let R := ⌊x + H⌋₊
  let Z := |t| / (2 * Real.pi)
  have hZ : 0 < Z := div_pos (abs_pos.mpr ht0) (by positivity)
  have hZx : Z ≤ x / 4 := by
    apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2 * Real.pi)).trans
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    linarith [Real.pi_gt_three]
  have hL : x ≤ (L : ℝ) := by simpa only [L, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have hR : (R : ℝ) ≤ 2 * x := by
    by_cases h : 0 ≤ x + H
    · exact (Nat.floor_le h).trans (by linarith)
    · simp only [R, Nat.floor_of_nonpos (le_of_not_ge h), Nat.cast_zero]
      linarith
  have hsum := positive_log_phase_first_bound hx hZ hZx L R hL hR
  have he : Ioc ⌊x⌋₊ R = Icc L R := by ext n; simp [L]
  rw [he]
  have hs : ‖∑ n ∈ Icc L R, halaszPowerPhase t n‖ ≤ 8 * x / Z := by
    by_cases htpos : 0 ≤ t
    · have hpoint (n : ℕ) :
          halaszPowerPhase t n = ExponentialSum.phase (-Z * Real.log (n : ℝ)) := by
        unfold halaszPowerPhase ExponentialSum.phase Z
        rw [abs_of_nonneg htpos]
        congr 2
        field_simp
      simp_rw [hpoint]
      rw [log_phase_sum_neg, Complex.norm_conj]
      exact hsum
    · have hpoint (n : ℕ) :
          halaszPowerPhase t n = ExponentialSum.phase (Z * Real.log (n : ℝ)) := by
        unfold halaszPowerPhase ExponentialSum.phase Z
        rw [abs_of_nonpos (le_of_not_ge htpos)]
        congr 2
        field_simp
      simpa only [hpoint] using hsum
  apply hs.trans
  have heq : 8 * x / Z = (16 * Real.pi * x) / |t| := by unfold Z; field_simp; ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by linarith)

private theorem phase_integral_nearby (t : ℝ) (a b a' b' : ℝ) :
    ‖(∫ u in a'..b', halaszPowerPhase t u) - (∫ u in a..b, halaszPowerPhase t u)‖ ≤
      |b' - b| + |a' - a| := by
  let P := fun z : ℝ => ∫ u in (0 : ℝ)..z, halaszPowerPhase t u
  have he (x y : ℝ) : (∫ u in x..y, halaszPowerPhase t u) = P y - P x :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_powerPhase t 0 x) (intervalIntegrable_powerPhase t x y))
  have hh :
      (∫ u in a'..b', halaszPowerPhase t u) - (∫ u in a..b, halaszPowerPhase t u) =
        (∫ u in b..b', halaszPowerPhase t u) - (∫ u in a..a', halaszPowerPhase t u) := by
    simp_rw [he]
    ring
  rw [hh]
  exact (norm_sub_le _ _).trans (add_le_add
    (halasz_power_phase_integral_norm t b b') (halasz_power_phase_integral_norm t a a'))

private theorem phase_window_cell_bound {X H t x : ℝ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hx : X ≤ x) (ht : |t| ≤ X / Real.sqrt H) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, halaszPowerPhase t n) -
      ∫ u in x..x + H, halaszPowerPhase t u‖ ≤ 6 := by
  let A := ⌊x⌋₊
  let N := ⌊x + H⌋₊
  let J := fun n : ℕ => ∫ u in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), halaszPowerPhase t u
  have hA : 1 ≤ A := Nat.le_floor (by simp only [Nat.cast_one]; linarith)
  have hAN : A ≤ N := Nat.floor_mono (by linarith)
  have hHs : 0 < Real.sqrt H := Real.sqrt_pos.mpr (by linarith)
  have hHs₁ : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr hH
  have hHsH : Real.sqrt H ≤ H := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hu : 1 ≤ X / Real.sqrt H := (one_le_div hHs).mpr (hHsH.trans hHX)
  have hq : t ^ 2 + |t| ≤ 2 * (X / Real.sqrt H) ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hh
    nlinarith only [hh, ht, mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ X / Real.sqrt H by positivity)]
  have hpoint (n : ℕ) (hn : n ∈ Ioc A N) :
      ‖halaszPowerPhase t n - J n‖ ≤ 2 / H := by
    have hnpos : x < (n : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ x)).mp (mem_Ioc.mp hn).1
    have hXn := hx.trans hnpos.le
    have htt := ht.trans ((div_le_self (by linarith) hHs₁).trans hXn)
    have hb := halasz_power_phase_cell_integral t n (hX.trans hXn) htt
    rw [intervalIntegral.integral_comp_add_left] at hb
    have he : (n : ℝ) + (-1 / 2) = (n : ℝ) - 1 / 2 := by ring
    rw [he, norm_sub_rev] at hb
    apply hb.trans
    calc
      _ ≤ (2 * (X / Real.sqrt H) ^ 2) / X ^ 2 :=
        (div_le_div_of_nonneg_right hq (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < X ^ 2)
            (pow_le_pow_left₀ (by linarith) hXn 2))
      _ = _ := by rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ H)]; field_simp
  have hsum : ‖(∑ n ∈ Ioc A N, halaszPowerPhase t n) - ∑ n ∈ Ioc A N, J n‖ ≤ 4 := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans ((sum_le_sum hpoint).trans _)
    rw [sum_const, nsmul_eq_mul]
    have hc := mellin_short_interval_card_le (show 0 ≤ x by linarith) (show 0 ≤ H by linarith)
    change ((Ioc A N).card : ℝ) ≤ H + 1 at hc
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < H by linarith)).mpr
    linarith
  have hAclose : |((A : ℝ) + 1 / 2) - x| ≤ 1 := by
    apply abs_le.mpr
    have h₁ := Nat.floor_le (show 0 ≤ x by linarith)
    have h₂ := Nat.lt_floor_add_one x
    change (A : ℝ) ≤ x at h₁
    change x < (A : ℝ) + 1 at h₂
    constructor <;> linarith
  have hNclose : |((N : ℝ) + 1 / 2) - (x + H)| ≤ 1 := by
    apply abs_le.mpr
    have h₁ := Nat.floor_le (show 0 ≤ x + H by linarith)
    have h₂ := Nat.lt_floor_add_one (x + H)
    change (N : ℝ) ≤ x + H at h₁
    change x + H < (N : ℝ) + 1 at h₂
    constructor <;> linarith
  have hnear := phase_integral_nearby t x (x + H) ((A : ℝ) + 1 / 2) ((N : ℝ) + 1 / 2)
  have hcell := halasz_phase_cells_telescope t A N hA hAN
  change (∑ n ∈ Ioc A N, J n) = _ at hcell
  rw [hcell] at hsum
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (∑ n ∈ Ioc A N, halaszPowerPhase t n)
    (∫ u in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), halaszPowerPhase t u)
    (∫ u in x..x + H, halaszPowerPhase t u)
  exact hh.trans (by linarith)

theorem discrete_phase_le (X H x t : ℝ) (hX : 1 ≤ X)
    (hH : 1 ≤ H) (hHX : H ≤ X) (hx : x ∈ Set.Icc X (3 * X)) (ht : |t| ≤ X) :
    ‖shortMean (fun n : ℕ => halaszPowerPhase (-t) n) x H - phaseMean t x H‖ ≤
      200 / Real.sqrt H := by
  have hH0 : 0 < H := by linarith
  have hX0 : 0 < X := by linarith
  have hHs : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hHsH : Real.sqrt H ≤ H := (Real.sqrt_le_iff).mpr ⟨hH0.le, by nlinarith⟩
  have hxt : |t| ≤ x := ht.trans hx.1
  unfold shortMean phaseMean
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / H)]
  by_cases hs : |t| ≤ X / Real.sqrt H
  · have hh := phase_window_cell_bound hX hH hHX hx.1 (t := -t) (by simpa only [abs_neg] using hs)
    calc
      _ ≤ (1 / H) * 6 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 6 / H := by ring
      _ ≤ 200 / Real.sqrt H :=
        (div_le_div_of_nonneg_left (by norm_num) hHs hHsH).trans
          (div_le_div_of_nonneg_right (by norm_num) hHs.le)
  · have hs' : X / Real.sqrt H ≤ |t| := le_of_not_ge hs
    have htpos : 0 < |t| := (div_pos hX0 hHs).trans_le hs'
    have ht0 : t ≠ 0 := abs_pos.mp htpos
    have hs₁ := log_phase_window_norm (hX.trans hx.1) (hHX.trans hx.1)
      (t := -t) (by rwa [abs_neg]) (neg_ne_zero.mpr ht0)
    rw [abs_neg] at hs₁
    have hs₂ : ‖∫ u in x..x + H, halaszPowerPhase (-t) u‖ ≤ (2 * x + H) / |t| := by
      have hx0 : 0 < x := hX0.trans_le hx.1
      rw [halasz_power_phase_integral _ _ _ hx0.le (by positivity), norm_div]
      have hd : |t| ≤ ‖1 + (-( -t) : ℂ) * Complex.I‖ := by
        simpa [Complex.mul_im] using Complex.abs_im_le_norm (1 + (-( -t) : ℂ) * Complex.I)
      have hb :=
        norm_sub_le ((x + H : ℝ) * halaszPowerPhase (-t) (x + H))
          ((x : ℂ) * halaszPowerPhase (-t) x)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le,
        Real.norm_of_nonneg (by positivity : 0 ≤ x + H), halasz_power_phase_norm, mul_one] at hb
      exact (div_le_div_of_nonneg_right (hb.trans_eq (by ring)) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) htpos hd)
    have hg := (norm_sub_le _ _).trans (add_le_add hs₁ hs₂)
    have hcoeff : (64 * x + (2 * x + H)) / |t| ≤ 200 * Real.sqrt H := by
      apply (div_le_iff₀ htpos).mpr
      have hv := (div_le_iff₀ hHs).mp hs'
      have hmul := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 200)
      nlinarith only [hx.2, hHX, hX, hmul]
    rw [← add_div] at hg
    refine (mul_le_mul_of_nonneg_left (hg.trans hcoeff) (by positivity)).trans_eq ?_
    have hsq := Real.sq_sqrt hH0.le
    field_simp
    nlinarith

end

end MrtShortVariance
