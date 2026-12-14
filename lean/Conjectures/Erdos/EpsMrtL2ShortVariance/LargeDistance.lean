import Conjectures.Erdos.EpsMrtL2ShortVariance.Pretentious
import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

private theorem large_distance_loss :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      (Real.log L / 16 + 1) * Real.exp (-(Real.log L / 16)) + 4 * Real.log L / L ≤
        6 / L ^ (1 / 50 : ℝ) := by
  have h₁ := (log_power_div_power_tendsto_zero 1 (by norm_num : (0 : ℝ) < 1 / 16 - 1 / 50)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  have h₂ := (log_power_div_power_tendsto_zero 1 (by norm_num : (0 : ℝ) < 49 / 50)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h₁, h₂, eventually_ge_atTop (1 : ℝ)] with L h₁ h₂ hL
  have hL₀ : 0 < L := by linarith
  let k : ℝ := 1 / 16 - 1 / 50
  change Real.log L ^ (1 : ℝ) / L ^ k ≤ 1 at h₁
  rw [Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hL₀ _), one_mul] at h₁ h₂
  have he : Real.exp (-(Real.log L / 16)) = L ^ (-(1 / 16 : ℝ)) := by
    rw [Real.rpow_def_of_pos hL₀]
    congr 1
    ring
  have hmul : L ^ k * L ^ (-(1 / 16 : ℝ)) = 1 / L ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_add hL₀, show k + -(1 / 16 : ℝ) = -(1 / 50) by unfold k; norm_num,
      Real.rpow_neg hL₀.le]
    simp only [one_div]
  have hpow : L ^ (49 / 50 : ℝ) / L = 1 / L ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_sub_one hL₀.ne', show (49 / 50 : ℝ) - 1 = -(1 / 50) by norm_num,
      Real.rpow_neg hL₀.le]
    simp only [one_div]
  refine ⟨hL, ?_⟩
  rw [he]
  calc
    _ ≤ (2 * L ^ k) * L ^ (-(1 / 16 : ℝ)) + 4 * L ^ (49 / 50 : ℝ) / L := by
      have hk := Real.one_le_rpow hL (show 0 ≤ k by unfold k; norm_num)
      have hb : Real.log L / 16 + 1 ≤ 2 * L ^ k := by
        have hh := div_le_div_of_nonneg_right h₁ (show (0 : ℝ) ≤ 16 by norm_num)
        have hsmall := div_le_self (zero_le_one.trans hk) (show (1 : ℝ) ≤ 16 by norm_num)
        exact (add_le_add (hh.trans hsmall) hk).trans_eq (by ring)
      apply add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hL₀.le
    _ = _ := by rw [mul_assoc, hmul, mul_div_assoc, hpow]; ring

set_option maxHeartbeats 1000000 in
theorem large_distance_center_small :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ f : ℕ → ℂ, f 1 = 1 → OneBounded f → Multiplicative f →
      (∀ t : ℝ, |t| ≤ X → Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t) →
      ‖shortMean f X X‖ ^ 2 ≤ C / (Real.log X) ^ (1 / 50 : ℝ) := by
  obtain ⟨C, X₀, hC, hmean⟩ := halasz_general_mean_value
  obtain ⟨K, _, hcut⟩ := halasz_distance_cutoff_loss
  let B := (18 * C) ^ 2
  refine ⟨B, by unfold B; positivity, ?_⟩
  have hsmall := (log_power_div_power_tendsto_zero 8 (by norm_num : (0 : ℝ) < 1)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have h4 : Tendsto (fun X : ℝ => 4 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [h4.eventually hsmall, eventually_ge_atTop (max 8 (2 * X₀)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (max 1 (16 * K)),
    Real.tendsto_log_atTop.eventually large_distance_loss] with X hsmall hX hLL hLoss
  intro f hf₁ hf hfm hdist
  let L := Real.log X
  have hX₈ : 8 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : 0 < X := by linarith
  have hL₁ : 1 ≤ L := hLoss.1
  have hL₀ : 0 < L := by linarith
  change max 1 (16 * K) ≤ Real.log L at hLL
  have hLL₁ : 1 ≤ Real.log L := (le_max_left _ _).trans hLL
  let M := Real.log L / 16
  have hM : 0 ≤ M := by unfold M; linarith
  have hLL4 : Real.log L ≤ Real.log (Real.log (4 * X)) :=
    Real.log_le_log hL₀ (Real.log_le_log hX₀ (by linarith))
  have hfreq : Real.log (4 * X) ^ 8 ≤ X := by
    change Real.log (4 * X) ^ (8 : ℝ) / (4 * X) ^ (1 : ℝ) ≤ 1 / 4 at hsmall
    rw [Real.rpow_ofNat, Real.rpow_one] at hsmall
    linarith [(div_le_iff₀ (by positivity : 0 < 4 * X)).mp hsmall]
  have hprefix (n : ℕ) (hn₁ : X / 2 ≤ (n : ℝ)) (hn₂ : (n : ℝ) ≤ 2 * X) :
      ‖∑ m ∈ Icc 1 n, f m‖ ≤ 6 * C * (n : ℝ) / L ^ (1 / 50 : ℝ) := by
    have hn₀ : 0 < (n : ℝ) := by linarith
    have hnX : X₀ ≤ (n : ℝ) := by linarith [(le_max_right 8 (2 * X₀)).trans hX]
    have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
    have hn₄ : n ≤ ⌊4 * X⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
    have hpow : ⌊4 * X⌋₊ ≤ n ^ 3 := by
      have hn₃ := pow_le_pow_left₀ (show 0 ≤ X / 2 by positivity) hn₁ 3
      have hh : 4 * X ≤ (X / 2) ^ 3 := by
        have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX₈ 2) hX₀.le
        nlinarith only [hw, hX₀]
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 4 * X)).trans (hh.trans hn₃)
    have hnL : Real.log (n : ℝ) ≤ Real.log (4 * X) := Real.log_le_log hn₀ (by linarith)
    have hnL₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hh := hmean n hnX f hf₁ hfm hf M hM (by
      intro t ht
      have htX := (abs_le.mpr ht).trans ((pow_le_pow_left₀ hnL₀ hnL 8).trans hfreq)
      have hDist := hdist t htX
      have hCut := hcut f hf n ⌊4 * X⌋₊ hn hn₄ hpow t
      change distanceSquared f ⌊4 * X⌋₊ t ≤ distanceSquared f n t + K at hCut
      change M ≤ distanceSquared f n t
      unfold M
      linarith only [hDist, hCut, hLL4, (le_max_right 1 (16 * K)).trans hLL])
    have hroot : Real.sqrt X ≤ (n : ℝ) := by
      apply le_trans _ hn₁
      apply (Real.sqrt_le_iff).mpr
      have hh := mul_le_mul_of_nonneg_right (show 4 ≤ X by linarith) hX₀.le
      exact ⟨by positivity, by nlinarith only [hh]⟩
    have hlo : L / 2 ≤ Real.log (n : ℝ) := by
      have hh := Real.log_le_log (Real.sqrt_pos.mpr hX₀) hroot
      rwa [Real.log_sqrt hX₀.le] at hh
    have hhi : Real.log (n : ℝ) ≤ 2 * L := by
      apply (Real.log_le_log hn₀ hn₂).trans
      rw [Real.log_mul (by norm_num) hX₀.ne']
      have hb := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ X)
      change Real.log 2 ≤ L at hb
      change Real.log 2 + L ≤ _
      linarith only [hb]
    have hlhi : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log L := by
      have hpos : 0 < Real.log (n : ℝ) := by linarith
      have hh := Real.log_le_log hpos hhi
      rw [Real.log_mul (by norm_num) hL₀.ne'] at hh
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hratio : Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 4 * Real.log L / L := by
      calc
        _ ≤ (2 * Real.log L) / (L / 2) := by
          exact (div_le_div_of_nonneg_right hlhi hnL₀).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo)
        _ = _ := by ring
    apply hh.trans
    calc
      _ ≤ C * (n : ℝ) * ((M + 1) * Real.exp (-M) + 4 * Real.log L / L) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by positivity)
      _ ≤ C * (n : ℝ) * (6 / L ^ (1 / 50 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [M, add_comm] using hLoss.2) (by positivity)
      _ = _ := by ring
  have hprefix' (a : ℝ) (ha : a ∈ Set.Icc X (2 * X)) :
      ‖∑ m ∈ Ioc 0 ⌊a⌋₊, f m‖ ≤ 6 * C * (⌊a⌋₊ : ℝ) / L ^ (1 / 50 : ℝ) := by
    have hset : Ioc 0 ⌊a⌋₊ = Icc 1 ⌊a⌋₊ := by ext m; simp only [mem_Ioc, mem_Icc]; omega
    rw [hset]
    exact hprefix ⌊a⌋₊ (by linarith [Nat.lt_floor_add_one a, ha.1])
      ((Nat.floor_le (by linarith [ha.1])).trans ha.2)
  let r := L ^ (1 / 50 : ℝ)
  have hr₁ : 1 ≤ r := Real.one_le_rpow hL₁ (by norm_num)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hL₀ _
  have hp : ‖shortMean f X X‖ ≤ 18 * C / r := by
    have ha := hprefix' X ⟨le_rfl, by linarith⟩
    have hb := hprefix' (2 * X) ⟨by linarith, le_rfl⟩
    have he := sum_Ioc_consecutive f (Nat.zero_le ⌊X⌋₊) (Nat.floor_mono (show X ≤ 2 * X by linarith))
    have hh : (∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n) =
        (∑ n ∈ Ioc 0 ⌊2 * X⌋₊, f n) - ∑ n ∈ Ioc 0 ⌊X⌋₊, f n :=
      eq_sub_of_add_eq' he
    unfold shortMean
    rw [show X + X = 2 * X by ring, hh, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 / X : ℝ))]
    apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb ha))
      (by positivity)).trans
    have h₁ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le hX₀.le) (show 0 ≤ 6 * C by positivity)) hr₀.le
    have h₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 2 * X))
        (show 0 ≤ 6 * C by positivity)) hr₀.le
    apply (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity : 0 ≤ 1 / X)).trans_eq
    field_simp
    ring
  have hb : (18 * C / r) ^ 2 ≤ B / r := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hr₀
      (by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le])
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans hb

end

end MrtShortVariance
