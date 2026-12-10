import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.HigherMoment
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.WindowEstimate

namespace KcDevProgSqrtMain

open Real Finset Filter KcDeviation KcDevProgSqrt ShortIntervalExceptions
open scoped BigOperators Classical

noncomputable section

private lemma exp_linear_beats_const_exp {α β K : ℝ} (hαβ : α < β) (hK : 0 < K) :
    ∀ᶠ T : ℝ in atTop, K * Real.exp (α * T) ≤ Real.exp (β * T) := by
  have hd : 0 < β - α := sub_pos.mpr hαβ
  filter_upwards [eventually_ge_atTop (Real.log K / (β - α))] with T hT
  have h1 : Real.log K ≤ T * (β - α) := (div_le_iff₀ hd).mp hT
  have h2 : Real.log K + α * T ≤ β * T := by linarith
  calc K * Real.exp (α * T)
      = Real.exp (Real.log K) * Real.exp (α * T) := by rw [Real.exp_log hK]
    _ = Real.exp (Real.log K + α * T) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (β * T) := Real.exp_le_exp.mpr h2

private lemma sqrt_mul_exp_half_lt_exp_half {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, Real.log 2 + η * Real.exp (T / 2) * Real.sqrt T ≤ Real.exp T / 2 := by
  have h1 := exp_linear_beats_const_exp (α := 3 / 4) (β := 1) (K := 4 * η) (by norm_num) (by positivity)
  have h2 := exp_linear_beats_const_exp (α := 0) (β := 1) (K := 4 * Real.log 2) (by norm_num)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with T ht1 ht2 hT16
  have hT0 : 0 < T := by linarith
  have hsq : Real.sqrt T ≤ Real.exp (T / 4) := by
    have hq : Real.sqrt T ≤ T / 4 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    exact hq.trans (by linarith [Real.add_one_le_exp (T / 4)])
  have hterm1 : η * Real.exp (T / 2) * Real.sqrt T ≤ Real.exp T / 4 := by
    calc η * Real.exp (T / 2) * Real.sqrt T
        ≤ η * Real.exp (T / 2) * Real.exp (T / 4) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (4 * η * Real.exp ((3 / 4 : ℝ) * T)) / 4 := by
          rw [mul_assoc, ← Real.exp_add]
          have : T / 2 + T / 4 = (3 / 4 : ℝ) * T := by ring
          rw [this]; ring
      _ ≤ Real.exp T / 4 := by
          have : 4 * η * Real.exp ((3 / 4 : ℝ) * T) ≤ Real.exp T := by simpa using ht1
          linarith
  have hterm2 : Real.log 2 ≤ Real.exp T / 4 := by
    have : 4 * Real.log 2 ≤ Real.exp T := by simpa using ht2
    linarith
  linarith

private lemma line_bound_from_threshold
    {C_thresh N ϑ₀ : ℝ} (hN : 3 ≤ N) (hϑ0 : 0 < ϑ₀) (hϑ1 : ϑ₀ ≤ 1)
    (hthresh : ∀ (a d : ℤ) (m : ℕ), d ≠ 0 →
      (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
          |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ₀ * (n : ℝ))).card : ℝ) ≤
        C_thresh * (1 / ϑ₀ ^ 2) * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3)
    (B : Finset ℤ)
    (hB : ∀ n ∈ B, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ₀ * (n : ℝ)) :
    ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 2 ≤ t →
      ((B ∩ ProgressionLine.line x h t).card : ℝ) ≤
        max 1 C_thresh * Real.sqrt (t : ℝ) * (Real.log (3 * N) * (1 / ϑ₀ ^ 2)) ^ 3 := by
  intro x h t hh _
  let F := (Finset.range t).filter (fun k : ℕ => let n := x + h * (k : ℤ);
    N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ₀ * (n : ℝ))
  have hsub : B ∩ ProgressionLine.line x h t ⊆ F.image (fun k : ℕ => x + h * (k : ℤ)) := by
    intro z hz
    obtain ⟨hzB, hzL⟩ := Finset.mem_inter.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzL
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, by ring⟩
    simpa [mul_comm] using hB (x + (k : ℤ) * h) hzB
  have hcard : ((B ∩ ProgressionLine.line x h t).card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hF := hthresh x h t hh
  have hL_ge : 1 ≤ Real.log (3 * N) := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hinv_ge : 1 ≤ 1 / ϑ₀ ^ 2 := by
    rw [one_le_div (pow_pos hϑ0 2)]
    nlinarith
  have hinv_le3 : 1 / ϑ₀ ^ 2 ≤ (1 / ϑ₀ ^ 2) ^ 3 := by
    have : (1 / ϑ₀ ^ 2) ^ 1 ≤ (1 / ϑ₀ ^ 2) ^ 3 := pow_le_pow_right₀ hinv_ge (by decide)
    simpa using this
  have hC_le : C_thresh ≤ max 1 C_thresh := le_max_right _ _
  calc ((B ∩ ProgressionLine.line x h t).card : ℝ)
      ≤ (F.card : ℝ) := hcard
    _ ≤ C_thresh * (1 / ϑ₀ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := hF
    _ ≤ max 1 C_thresh * (1 / ϑ₀ ^ 2) ^ 3 * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
        have h1 : C_thresh * (1 / ϑ₀ ^ 2) ≤ max 1 C_thresh * (1 / ϑ₀ ^ 2) ^ 3 :=
          mul_le_mul hC_le hinv_le3 (by positivity) (le_trans zero_le_one (le_max_left _ _))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (by positivity)
    _ = max 1 C_thresh * Real.sqrt (t : ℝ) * (Real.log (3 * N) * (1 / ϑ₀ ^ 2)) ^ 3 := by
        rw [mul_pow]; ring

private lemma sign_class_bound
    {C_mom C_thresh C N ϑ₀ L_eff A v T sgn : ℝ} {a d : ℤ} {m J : ℕ}
    (hN3 : 3 ≤ N) (hd : d ≠ 0) (hm_pos : 0 < (m : ℝ))
    (hC1 : 1 ≤ C) (hCmom_nn : 0 ≤ C_mom) (hCmom_le : C_mom ≤ C) (hCthresh_le : max 1 C_thresh ≤ C)
    (hϑ0_pos : 0 < ϑ₀) (hϑ0_le1 : ϑ₀ ≤ 1) (hinv_ge1 : 1 ≤ 1 / ϑ₀ ^ 2)
    (hLeff_eq : L_eff = Real.log (3 * N) * (1 / ϑ₀ ^ 2))
    (hLeff1 : 1 ≤ L_eff) (hA0 : 0 ≤ A) (hv0 : 0 ≤ v) (hJpos : 0 < J)
    (hsgn_abs : |sgn| = 1)
    (hexpT : Real.exp T = Real.log (m : ℝ))
    (hhalf : Real.log 2 + A ≤ Real.exp T / 2)
    (hcost : Real.log L_eff + ((2 ^ J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L_eff) ≤ A)
    (hspan : 2 * A ≤ (J : ℝ) * v)
    (hnum : logCost v + rankCost v * (2 * Real.log C + 6 * Real.log L_eff + 4 * A + 2 * logCost v) <
      Real.exp T / 2 - A)
    (hwin : ∀ k : ℕ, k ∈ Finset.range m →
      N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N)
    (hmom_at : ∀ B : Finset ℤ, 2 ≤ B.card →
      (∀ n ∈ B, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
        ϑ₀ * (n : ℝ) < sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat)) →
      ∀ j : ℕ, 1 ≤ j →
        (B.card : ℝ) ^ (2 * j) ≤
          (C_mom / ϑ₀ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B)
    (hthresh_at : ∀ (a' d' : ℤ) (m' : ℕ), d' ≠ 0 →
      (((Finset.range m').filter (fun k : ℕ => let n := a' + d' * (k : ℤ);
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
          |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ₀ * (n : ℝ))).card : ℝ) ≤
        C_thresh * (1 / ϑ₀ ^ 2) * Real.sqrt (m' : ℝ) * (Real.log (3 * N)) ^ 3) :
    (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
      Even n ∧ ϑ₀ * (n : ℝ) < sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat))).card : ℝ) <
      Real.sqrt (m : ℝ) * Real.exp (-A) := by
  have hLeff_pos : 0 < L_eff := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  let Es := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
    Even n ∧ ϑ₀ * (n : ℝ) < sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat))
  let B := Es.image (fun k : ℕ => a + d * (k : ℤ))
  have hinj : Function.Injective (fun k : ℕ => a + d * (k : ℤ)) := fun i j hij => by
    have : d * (i : ℤ) = d * (j : ℤ) := by linarith
    exact_mod_cast mul_left_cancel₀ hd this
  have hBcard : B.card = Es.card := Finset.card_image_of_injective Es hinj
  change (Es.card : ℝ) < Real.sqrt (m : ℝ) * Real.exp (-A)
  rw [← hBcard]
  by_contra hnot
  push Not at hnot
  have hB_ge2_R : (2 : ℝ) ≤ (B.card : ℝ) := by
    have hlog2 : Real.log 2 ≤ Real.log (Real.sqrt (m : ℝ) * Real.exp (-A)) := by
      rw [Real.log_mul (Real.sqrt_pos.mpr hm_pos).ne' (Real.exp_pos _).ne',
        Real.log_sqrt hm_pos.le, Real.log_exp, ← hexpT]
      linarith
    have h2le : (2 : ℝ) ≤ Real.sqrt (m : ℝ) * Real.exp (-A) :=
      (Real.log_le_log_iff (by norm_num) (mul_pos (Real.sqrt_pos.mpr hm_pos) (Real.exp_pos _))).mp hlog2
    exact h2le.trans hnot
  have hBcard2 : 2 ≤ B.card := by exact_mod_cast hB_ge2_R
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBprop : ∀ n ∈ B, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
      N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      ϑ₀ * (n : ℝ) < sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hkr, hev, hsgn⟩ := Finset.mem_filter.mp hk
    exact ⟨k, hkr, rfl, (hwin k hkr).1, (hwin k hkr).2, hev, hsgn⟩
  have hBabs : ∀ n ∈ B, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
      |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ₀ * (n : ℝ) := by
    intro n hn
    obtain ⟨_, _, _, hlo, hhi, hev, hsgn⟩ := hBprop n hn
    refine ⟨hlo, hhi, hev, ?_⟩
    have habs : |sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat)| =
        |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| := by
      rw [abs_mul, hsgn_abs, one_mul]
    rw [← habs]
    exact lt_of_lt_of_le hsgn (le_abs_self _)
  have hmom_eff : ∀ j : ℕ, 1 ≤ j →
      (B.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ j) ≤ energy j B := by
    intro j hj
    have hm_j := hmom_at B hBcard2 hBprop j hj
    have hden_pos : 0 < Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ j := by positivity
    rw [div_le_iff₀ hden_pos]
    have hcoef : (C_mom / ϑ₀ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) ≤ L_eff * (C * L_eff ^ 2) ^ j := by
      have hinv_pow : (1 / ϑ₀ ^ 2) ^ j ≤ (1 / ϑ₀ ^ 2) ^ (2 * j + 1) :=
        pow_le_pow_right₀ hinv_ge1 (by omega)
      have hC_pow : C_mom ^ j ≤ C ^ j := pow_le_pow_left₀ hCmom_nn hCmom_le j
      calc (C_mom / ϑ₀ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1)
          = C_mom ^ j * (1 / ϑ₀ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) := by
            rw [div_eq_mul_inv, mul_pow, one_div]
        _ ≤ C ^ j * (1 / ϑ₀ ^ 2) ^ (2 * j + 1) * (Real.log (3 * N)) ^ (2 * j + 1) := by
            have h1 := mul_le_mul hC_pow hinv_pow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C ^ j * L_eff ^ (2 * j + 1) := by rw [hLeff_eq, mul_pow]; ring
        _ = L_eff * (C * L_eff ^ 2) ^ j := by
            rw [mul_pow C (L_eff ^ 2) j, pow_succ L_eff (2 * j), ← pow_mul L_eff 2 j]; ring
    have hE_nn : 0 ≤ energy j B := by
      unfold energy
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc (B.card : ℝ) ^ (2 * j)
        ≤ (C_mom / ϑ₀ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B := hm_j
      _ ≤ (L_eff * (C * L_eff ^ 2) ^ j) * Real.sqrt (m : ℝ) * energy j B := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hE_nn
      _ = energy j B * (Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ j) := by ring
  have hbud := endpoint_budget hm_pos hLeff_pos (by linarith : 0 < C) hnot hcost hspan
  have hmom_J := hmom_eff (2 ^ J) (Nat.one_le_pow J 2 (by decide))
  obtain ⟨i, hiJ, hslow⟩ := slow_collision_scale hBne hJpos hm_pos hLeff_pos (by linarith : 0 < C)
    (Real.exp_pos v) hmom_J hbud
  have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have h2i_le : 2 ^ i ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hiJ.le
  let Di : ℝ := Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ (2 ^ i)
  have hDi_pos : 0 < Di := by dsimp [Di]; positivity
  have hDi_le : Di ≤ Real.sqrt (m : ℝ) * Real.exp A := by
    have hCL1 : 1 ≤ C * L_eff ^ 2 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hLeff1)
    have hpow_le : (C * L_eff ^ 2) ^ (2 ^ i) ≤ (C * L_eff ^ 2) ^ (2 ^ J) := pow_le_pow_right₀ hCL1 h2i_le
    have hlog_D : Real.log (L_eff * (C * L_eff ^ 2) ^ (2 ^ J)) ≤ A := by
      rw [Real.log_mul (x := L_eff) hLeff_pos.ne' (by positivity), Real.log_pow,
        Real.log_mul (x := C) (by linarith) (by positivity), Real.log_pow]
      exact hcost
    have hexp_D : L_eff * (C * L_eff ^ 2) ^ (2 ^ J) ≤ Real.exp A := by
      have := Real.exp_le_exp.mpr hlog_D
      rwa [Real.exp_log (by positivity)] at this
    calc Di ≤ Real.sqrt (m : ℝ) * (L_eff * (C * L_eff ^ 2) ^ (2 ^ J)) := by
          dsimp [Di]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hLeff_pos.le) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (m : ℝ) * Real.exp A := mul_le_mul_of_nonneg_left hexp_D (Real.sqrt_nonneg _)
  have hP_i : 1 / Di ≤ collision B (2 ^ i) := by
    have hmi := hmom_eff (2 ^ i) h2i_pos
    have hbp : 0 < (B.card : ℝ) ^ (2 * 2 ^ i) := pow_pos (by exact_mod_cast hBne.card_pos) _
    rw [collision, le_div_iff₀ hbp]
    have hrew : 1 / Di * (B.card : ℝ) ^ (2 * 2 ^ i) = (B.card : ℝ) ^ (2 * 2 ^ i) / Di := by
      rw [one_div, mul_comm, div_eq_mul_inv]
    rw [hrew]
    exact hmi
  have hβ : Real.exp (-2 * A) ≤ (B.card : ℝ) * collision B (2 ^ i) :=
    mass_lower (Nat.cast_nonneg _) hDi_pos hnot hDi_le hP_i
  have hupper : (B.card : ℝ) * collision B (2 ^ i) ≤ 1 := mass_upper hBne h2i_pos
  have hheavy : TupleLaw.Heavy B (2 ^ i) (Real.exp v) :=
    TupleLaw.heavy_of_slow B hBne (2 ^ i) (Real.one_le_exp hv0)
      (by simpa only [pow_succ, Nat.mul_two] using hslow)
  have hidx : 2 ^ i = (2 ^ i - 1) + 1 := by omega
  rw [hidx] at hβ hupper hheavy
  have hline : ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 2 ≤ t →
      ((B ∩ ProgressionLine.line x h t).card : ℝ) ≤ C * Real.sqrt (t : ℝ) * L_eff ^ 3 := by
    intro x h t hh ht
    have h1 := line_bound_from_threshold hN3 hϑ0_pos hϑ0_le1 hthresh_at B hBabs x h t hh ht
    rw [← hLeff_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCthresh_le (Real.sqrt_nonneg _)) (by positivity))
  have hres := plateau_log_bound B hBne (2 ^ i - 1) (Real.one_le_exp hv0) hA0 hC1 hLeff1 hβ hupper hheavy hline
  simp only [Real.log_exp] at hres
  have hlow := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hm_pos) (Real.exp_pos _)) hnot
  rw [Real.log_mul (Real.sqrt_pos.mpr hm_pos).ne' (Real.exp_pos _).ne',
    Real.log_sqrt hm_pos.le, Real.log_exp, ← hexpT] at hlow
  have hlow' : Real.exp T / 2 - A ≤ Real.log (B.card : ℝ) := by linarith
  exact not_lt_of_ge hlow' (hres.trans_lt hnum)

theorem progression_sqrt_saving_core
    (γ δ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ : 0 < δ) :
    ∃ c lam0 : ℝ, 0 < c ∧ (2 : ℝ) ^ 10 ≤ lam0 ∧
      ∀ (N : ℝ) (a d : ℤ) (m : ℕ), 3 ≤ N → d ≠ 0 →
        (∀ k : ℕ, k ∈ Finset.range m → N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
        Real.log (m : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * N))) ^ (2 + δ)) →
        ∀ ϑ : ℝ, (1 / 2 : ℝ) * Real.exp (-(Real.log (m : ℝ)) ^ γ) ≤ ϑ →
          (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
            Even n ∧ |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ * (n : ℝ))).card : ℝ) <
            Real.sqrt (m : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) := by
  have hGRH : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2 :=
    fun q _ ψ _ s h0 h1 hz => LFunction_eq_zero_re q ψ s h0 h1 hz
  obtain ⟨C_mom, C_disc, hCmom1, hCdisc, hmom⟩ := signed_deviation_moment_bound
  obtain ⟨C_thresh, hCthresh, hthresh⟩ := kc_deviation_progression_threshold_under_grh hGRH
  let C : ℝ := max C_mom (max 1 C_thresh)
  have hC1 : 1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCmom_le : C_mom ≤ C := le_max_left _ _
  have hCthresh_le : max 1 C_thresh ≤ C := le_max_right _ _
  let ω₀ : ℝ := 1 / (2 + δ)
  have hω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity
  have hω₀_lt : ω₀ < 1 / 2 := by
    dsimp [ω₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  let ω : ℝ := max ((ω₀ + 1 / 2) / 2) ((γ + 1 / 2) / 2)
  have hω_pos : 0 < ω := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hω_lt : ω < 1 / 2 := max_lt (by linarith) (by linarith)
  have hω₀_lt_ω : ω₀ < ω := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hγ_lt_ω : γ < ω := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let κ : ℝ := (1 / 2 - ω) / 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨η, hη, hsave⟩ := choose_saving hκ hω_lt hC1
  obtain ⟨κ', _, hκ_eq, hdepth⟩ := choose_depth_fixed hC1 hη hω_pos.le hω_lt
  subst hκ_eq
  let N_min : ℝ := max 3000 ((2 * Real.exp 2 * C_disc) ^ 16 + 1)
  have hNmin_pos : 0 < N_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hev_ω0 := exp_linear_beats_const_exp hω₀_lt_ω (by norm_num : (0 : ℝ) < 3)
  have hev_log4 := exp_linear_beats_const_exp hω_pos (show (0 : ℝ) < 3 * Real.log 4 by
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hev_γ := exp_linear_beats_const_exp hγ_lt_ω (by norm_num : (0 : ℝ) < 6)
  have hev_half := sqrt_mul_exp_half_lt_exp_half hη
  have hev_ϑ := exp_linear_beats_const_exp (α := γ) (β := 1) (K := 8) (by linarith) (by norm_num)
  have hev_Nmin : ∀ᶠ T : ℝ in atTop, Real.log (2 * N_min) ≤ Real.exp T := by
    filter_upwards [eventually_ge_atTop (max 1 (Real.log (max 1 (Real.log (2 * N_min)))))] with T hT
    have h1 : Real.log (max 1 (Real.log (2 * N_min))) ≤ T := (le_max_right _ _).trans hT
    have h2 : max 1 (Real.log (2 * N_min)) ≤ Real.exp T :=
      (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp h1
    exact (le_max_right _ _).trans h2
  have hev_eta2 : ∀ᶠ T : ℝ in atTop, 2 * Real.log 2 ≤ η * Real.exp (T / 2) * Real.sqrt T := by
    have h1 := exp_linear_beats_const_exp (α := 0) (β := 1 / 2) (K := 2 * Real.log 2 / η) (by norm_num)
      (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hη)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with T hT1 hTge
    have hsq1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hTge
    have h2 : 2 * Real.log 2 / η ≤ Real.exp (T / 2) := by simpa [div_eq_inv_mul] using hT1
    have h3 : 2 * Real.log 2 ≤ η * Real.exp (T / 2) := by linarith [(div_le_iff₀ hη).mp h2]
    calc 2 * Real.log 2 ≤ η * Real.exp (T / 2) := h3
      _ ≤ η * Real.exp (T / 2) * Real.sqrt T := le_mul_of_one_le_right (by positivity) hsq1
  have hev_all := hsave.and (hdepth.and (hev_ω0.and (hev_log4.and (hev_γ.and (hev_half.and
    (hev_ϑ.and (hev_Nmin.and (hev_eta2.and (eventually_ge_atTop (max 16 (Real.log (16 * Real.log 2))))))))))))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_all
  let c : ℝ := η / 2
  let lam0 : ℝ := max ((2 : ℝ) ^ 10) (Real.exp (max 1 T₀))
  refine ⟨c, lam0, by dsimp [c]; linarith, le_max_left _ _, ?_⟩
  intro N a d m hN3 hd hwin hfloor ϑ hϑ_ge
  let lam : ℝ := Real.log (m : ℝ)
  let T : ℝ := Real.log lam
  have hlam_ge : (2 : ℝ) ^ 10 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hfloor)
  have hlam_pos : 0 < lam := by linarith
  have hT_ge : max 1 T₀ ≤ T := (Real.le_log_iff_exp_le hlam_pos).mpr
    ((le_max_right _ _).trans ((le_max_left _ _).trans hfloor))
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT_ge
  have hT_T0 : T₀ ≤ T := (le_max_right _ _).trans hT_ge
  obtain ⟨hsaveT, hdepthT, hω0T, hlog4T, hγT, hhalfT, hϑT, hNminT, heta2T, hT16⟩ := hT₀ T hT_T0
  have hT_ge16 : 16 ≤ T := (le_max_left _ _).trans hT16
  have hT_log16 : Real.log (16 * Real.log 2) ≤ T := (le_max_right _ _).trans hT16
  have hm2 : 2 ≤ m := by
    by_contra hm
    have h01 : m = 0 ∨ m = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [lam] at hlam_ge <;> norm_num at hlam_ge
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hexpT : Real.exp T = lam := Real.exp_log hlam_pos
  -- Show m ≤ 2 * N from progression lying in [N, 2N]
  have hm_le_2N : (m : ℝ) ≤ 2 * N := by
    have h0 := hwin 0 (Finset.mem_range.mpr (by omega))
    have h1 := hwin (m - 1) (Finset.mem_range.mpr (by omega))
    have hdiff : |(d : ℝ)| * ((m - 1 : ℕ) : ℝ) ≤ N := by
      have heq : (((a + d * ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) - ((a + d * ((0 : ℕ) : ℤ) : ℤ) : ℝ)) =
          (d : ℝ) * ((m - 1 : ℕ) : ℝ) := by push_cast; ring
      have habs : |(d : ℝ) * ((m - 1 : ℕ) : ℝ)| ≤ N := by
        rw [← heq, abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
      rwa [abs_mul, abs_of_nonneg (a := ((m - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)] at habs
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ N := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ m by omega)
    linarith
  have hN_ge_Nmin : N_min ≤ N := by
    have h2N : 2 * N_min ≤ (m : ℝ) := by
      have hlogm : Real.log (2 * N_min) ≤ Real.log (m : ℝ) := by rwa [hexpT] at hNminT
      exact (Real.log_le_log_iff (by positivity) hm_pos).mp hlogm
    linarith
  have hN3000 : 3000 ≤ N := (le_max_left _ _).trans hN_ge_Nmin
  have hN_disc : (2 * Real.exp 2 * C_disc) ^ 16 + 1 ≤ N := (le_max_right _ _).trans hN_ge_Nmin
  let ϑ₀ : ℝ := (1 / 2 : ℝ) * Real.exp (-(lam ^ γ))
  have hϑ0_pos : 0 < ϑ₀ := by dsimp [ϑ₀]; positivity
  have hϑ0_le1 : ϑ₀ ≤ 1 := by
    have : Real.exp (-(lam ^ γ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hlam_pos.le γ])
    dsimp [ϑ₀]; linarith
  have hϑ0_gt_pow : N ^ (-(1 / 4 : ℝ)) < ϑ₀ := by
    have hNpos : 0 < N := by linarith
    have hlog2N : lam ≤ Real.log (2 * N) := Real.log_le_log hm_pos hm_le_2N
    rw [Real.log_mul (by norm_num) hNpos.ne'] at hlog2N
    have hlogN : lam - Real.log 2 ≤ Real.log N := by linarith
    have h16 : 16 * Real.log 2 ≤ lam := by
      rw [← hexpT]
      exact (Real.log_le_iff_le_exp (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).mp hT_log16
    have h8g : 8 * lam ^ γ ≤ lam := by
      have h1 : lam ^ γ = Real.exp (γ * T) := by
        rw [Real.rpow_def_of_pos hlam_pos]; dsimp [T]; ring_nf
      rw [h1, ← hexpT]
      simpa using hϑT
    have hexp_lt : -(1 / 4 : ℝ) * Real.log N < -(Real.log 2 + lam ^ γ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    calc N ^ (-(1 / 4 : ℝ))
        = Real.exp (-(1 / 4 : ℝ) * Real.log N) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf
      _ < Real.exp (-(Real.log 2 + lam ^ γ)) := Real.exp_lt_exp.mpr hexp_lt
      _ = ϑ₀ := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          dsimp [ϑ₀]; ring
  set L : ℝ := Real.log (3 * N)
  have hL1 : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hL_pos : 0 < L := by linarith
  let L_eff : ℝ := L * (1 / ϑ₀ ^ 2)
  have hinv_eq : 1 / ϑ₀ ^ 2 = 4 * Real.exp (2 * lam ^ γ) := by
    dsimp [ϑ₀]
    rw [mul_pow, ← Real.exp_nat_mul]
    have h2 : Real.exp (((2 : ℕ) : ℝ) * -(lam ^ γ)) = (Real.exp (2 * lam ^ γ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [h2]
    field_simp [(Real.exp_pos _).ne']
    ring
  have hinv_ge1 : 1 ≤ 1 / ϑ₀ ^ 2 := by
    rw [hinv_eq]
    have : 1 ≤ Real.exp (2 * lam ^ γ) := Real.one_le_exp (by positivity)
    linarith
  have hLeff1 : 1 ≤ L_eff := one_le_mul_of_one_le_of_one_le hL1 hinv_ge1
  have hLeff_pos : 0 < L_eff := by linarith
  have hLeff_loc : Real.log L_eff ≤ Real.exp (ω * T) := by
    have hlog_eq : Real.log L_eff = Real.log L + Real.log 4 + 2 * lam ^ γ := by
      dsimp [L_eff]
      rw [Real.log_mul hL_pos.ne' (by positivity), hinv_eq,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hlogL_le : Real.log L ≤ Real.exp (ω₀ * T) := by
      have hfl : (1 + Real.log L) ^ (2 + δ) ≤ lam := (le_max_right _ _).trans hfloor
      have hnn : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL1]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (2 + δ)) hfl hω₀_pos.le
      rw [← Real.rpow_mul hnn, show (2 + δ) * ω₀ = 1 by dsimp [ω₀]; field_simp [(show 2 + δ ≠ 0 by linarith)],
        Real.rpow_one] at hpow
      have hlam_w : lam ^ ω₀ = Real.exp (ω₀ * T) := by
        rw [Real.rpow_def_of_pos hlam_pos]; dsimp [T]; ring_nf
      linarith
    have hlamg : lam ^ γ = Real.exp (γ * T) := by
      rw [Real.rpow_def_of_pos hlam_pos]; dsimp [T]; ring_nf
    have h1 : Real.exp (ω₀ * T) ≤ Real.exp (ω * T) / 3 := by linarith
    have h2 : Real.log 4 ≤ Real.exp (ω * T) / 3 := by
      have : 3 * Real.log 4 ≤ Real.exp (ω * T) := by simpa using hlog4T
      linarith
    have h3 : 2 * Real.exp (γ * T) ≤ Real.exp (ω * T) / 3 := by linarith
    rw [hlog_eq, hlamg]
    linarith
  have hroot : Real.sqrt (lam * T) = Real.exp (T / 2) * Real.sqrt T := by
    rw [Real.sqrt_mul hlam_pos.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlam_pos]
    congr 2; dsimp [T]; ring
  let A : ℝ := η * Real.exp (T / 2) * Real.sqrt T
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hJpos, hcost, hspan⟩ := hdepthT L_eff hLeff1 hLeff_loc
  let J : ℕ := ⌊κ * T⌋₊
  let v : ℝ := (4 * η / κ) * Real.exp (T / 2) / Real.sqrt T
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hnum_at := hsaveT L_eff hLeff1 hLeff_loc
  dsimp only at hnum_at
  have hv_eq : (4 * η / κ) * (Real.exp (T / 2) / Real.sqrt T) = v := by dsimp [v]; ring
  rw [hv_eq] at hnum_at
  have hsign_bound : ∀ sgn : ℝ, |sgn| = 1 →
      (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
        Even n ∧ ϑ₀ * (n : ℝ) < sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat))).card : ℝ) <
      Real.sqrt (m : ℝ) * Real.exp (-A) := fun sgn hsgn_abs =>
    sign_class_bound hN3 hd hm_pos hC1 (by linarith) hCmom_le hCthresh_le hϑ0_pos hϑ0_le1 hinv_ge1
      rfl hLeff1 hA0 hv0 hJpos hsgn_abs hexpT hhalfT hcost hspan hnum_at hwin
      (fun B hB2 hBp j hj => hmom N ϑ₀ sgn a d m B hN3000 hϑ0_pos hϑ0_le1 hsgn_abs hN_disc hϑ0_gt_pow hd hm2 hB2 hBp j hj)
      (fun a' d' m' hd' => hthresh N ϑ₀ hN3 hϑ0_pos hϑ0_le1 a' d' m' hd')
  -- Combine the two signs and pass from ϑ₀ to ϑ ≥ ϑ₀
  let E := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
    Even n ∧ |goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat| > ϑ * (n : ℝ))
  let Epos := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
    Even n ∧ ϑ₀ * (n : ℝ) < (1 : ℝ) * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat))
  let Eneg := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
    Even n ∧ ϑ₀ * (n : ℝ) < (-1 : ℝ) * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat))
  have hsub : E ⊆ Epos ∪ Eneg := by
    intro k hk
    obtain ⟨hkr, hev, hgt⟩ := Finset.mem_filter.mp hk
    have hnpos : (0 : ℝ) < ((a + d * (k : ℤ) : ℤ) : ℝ) := by linarith [(hwin k hkr).1]
    have hgt0 : ϑ₀ * ((a + d * (k : ℤ) : ℤ) : ℝ) <
        |goldbachR (a + d * (k : ℤ)).toNat - ((a + d * (k : ℤ) : ℤ) : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϑ_ge hnpos.le) hgt
    rw [Finset.mem_union]
    rcases lt_or_ge (goldbachR (a + d * (k : ℤ)).toNat - ((a + d * (k : ℤ) : ℤ) : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat) 0 with hlt | hge
    · right
      refine Finset.mem_filter.mpr ⟨hkr, hev, ?_⟩
      rw [abs_of_neg hlt] at hgt0
      linarith
    · left
      refine Finset.mem_filter.mpr ⟨hkr, hev, ?_⟩
      rw [abs_of_nonneg hge] at hgt0
      linarith
  have hcard_le : (E.card : ℝ) ≤ (Epos.card : ℝ) + (Eneg.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos_lt := hsign_bound 1 (by norm_num)
  have hneg_lt := hsign_bound (-1) (by norm_num)
  have hhalf_exp : 2 * Real.exp (-A) ≤ Real.exp (-c * Real.sqrt (lam * T)) := by
    rw [hroot]
    have hdiff : Real.log 2 + (-A) ≤ -c * (Real.exp (T / 2) * Real.sqrt T) := by
      dsimp [c, A]; linarith [heta2T]
    calc 2 * Real.exp (-A)
        = Real.exp (Real.log 2 + (-A)) := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (-c * (Real.exp (T / 2) * Real.sqrt T)) := Real.exp_le_exp.mpr hdiff
  calc (E.card : ℝ)
      ≤ (Epos.card : ℝ) + (Eneg.card : ℝ) := hcard_le
    _ < Real.sqrt (m : ℝ) * Real.exp (-A) + Real.sqrt (m : ℝ) * Real.exp (-A) := by
        exact add_lt_add hpos_lt hneg_lt
    _ = Real.sqrt (m : ℝ) * (2 * Real.exp (-A)) := by ring
    _ ≤ Real.sqrt (m : ℝ) * Real.exp (-c * Real.sqrt (lam * T)) :=
        mul_le_mul_of_nonneg_left hhalf_exp (Real.sqrt_nonneg _)

end

end KcDevProgSqrtMain

