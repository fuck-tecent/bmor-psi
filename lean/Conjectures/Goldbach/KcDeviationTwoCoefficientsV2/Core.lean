import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.ShiftedMoment
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.WindowEstimate

namespace KcTwoCoeff

open Real Finset Filter KcDeviation ShortIntervalExceptions
open scoped BigOperators Classical

noncomputable section

private lemma exp_linear_beats_const_exp {α β K : ℝ} (hαβ : α < β) (hK : 0 < K) :
    ∀ᶠ T : ℝ in atTop, K * Real.exp (α * T) ≤ Real.exp (β * T) := by
  have hd : 0 < β - α := sub_pos.mpr hαβ
  filter_upwards [eventually_ge_atTop (Real.log K / (β - α))] with T hT
  have h1 : Real.log K ≤ T * (β - α) := (div_le_iff₀ hd).mp hT
  calc K * Real.exp (α * T)
      = Real.exp (Real.log K) * Real.exp (α * T) := by rw [Real.exp_log hK]
    _ = Real.exp (Real.log K + α * T) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (β * T) := Real.exp_le_exp.mpr (by linarith)

private lemma sqrt_mul_exp_half_lt_exp_half {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, Real.log 2 + η * Real.exp (T / 2) * Real.sqrt T ≤ Real.exp T / 2 := by
  have h1 := exp_linear_beats_const_exp (α := 3 / 4) (β := 1) (K := 4 * η) (by norm_num) (by positivity)
  have h2 := exp_linear_beats_const_exp (α := 0) (β := 1) (K := 4 * Real.log 2) (by norm_num)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with T ht1 ht2 hT16
  have hsq : Real.sqrt T ≤ Real.exp (T / 4) := by
    have hq : Real.sqrt T ≤ T / 4 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact hq.trans (by linarith [Real.add_one_le_exp (T / 4)])
  have hterm1 : η * Real.exp (T / 2) * Real.sqrt T ≤ Real.exp T / 4 := by
    calc η * Real.exp (T / 2) * Real.sqrt T
        ≤ η * Real.exp (T / 2) * Real.exp (T / 4) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (4 * η * Real.exp ((3 / 4 : ℝ) * T)) / 4 := by
          rw [mul_assoc, ← Real.exp_add, show T / 2 + T / 4 = (3 / 4 : ℝ) * T by ring]; ring
      _ ≤ Real.exp T / 4 := by
          have : 4 * η * Real.exp ((3 / 4 : ℝ) * T) ≤ Real.exp T := by simpa using ht1
          linarith
  have hterm2 : Real.log 2 ≤ Real.exp T / 4 := by
    have : 4 * Real.log 2 ≤ Real.exp T := by simpa using ht2
    linarith
  linarith

private lemma sign_class_bound_box_AB
    {C_mom C N ϑ L_eff Asave v T sgn a₀ b₀ : ℝ} {A B : ℕ} {a d : ℤ} {m J : ℕ}
    (hA : 0 < A) (hB : 0 < B)
    (hN3 : 3 ≤ N) (hd : d ≠ 0) (hm_pos : 0 < (m : ℝ))
    (hC1 : 1 ≤ C) (hCmom_nn : 0 ≤ C_mom) (hCmom_le : C_mom ≤ C)
    (hϑ_pos : 0 < ϑ)
    (hF_ge1 : 1 ≤ 4 * ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2)
    (hLeff_eq : L_eff = Real.log (3 * N) * (4 * ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2))
    (hLeff1 : 1 ≤ L_eff) (hA0 : 0 ≤ Asave) (hv0 : 0 ≤ v) (hJpos : 0 < J)
    (hexpT : Real.exp T = Real.log (m : ℝ))
    (hhalf : Real.log 2 + Asave ≤ Real.exp T / 2)
    (hcost : Real.log L_eff + ((2 ^ J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L_eff) ≤ Asave)
    (hspan : 2 * Asave ≤ (J : ℝ) * v)
    (hnum : logCost v + rankCost v * (2 * Real.log C + 6 * Real.log L_eff + 4 * Asave + 2 * logCost v) <
      Real.exp T / 2 - Asave)
    (hwin : ∀ k : ℕ, k ∈ Finset.range m →
      N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N)
    (hmom_at : ∀ Bset : Finset ℤ, 2 ≤ Bset.card →
      (∀ n ∈ Bset, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
        Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
        (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
          sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
            (1 / ((A : ℝ) * (B : ℝ))) *
              (∫ v' in (0 : ℝ)..(n.toNat : ℝ),
                smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v') *
              singularSeriesS (A * B * n.toNat))) →
      ∀ j : ℕ, 1 ≤ j →
        (Bset.card : ℝ) ^ (2 * j) ≤
          (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j *
            (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset)
    (hline_at : ∀ Bset : Finset ℤ,
      (∀ n ∈ Bset, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
        Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
        (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
          sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
            (1 / ((A : ℝ) * (B : ℝ))) *
              (∫ v' in (0 : ℝ)..(n.toNat : ℝ),
                smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v') *
              singularSeriesS (A * B * n.toNat))) →
      ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 2 ≤ t →
        ((Bset ∩ ProgressionLine.line x h t).card : ℝ) ≤ C * Real.sqrt (t : ℝ) * L_eff ^ 3) :
    (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
      Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
      (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
        sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
          (1 / ((A : ℝ) * (B : ℝ))) *
            (∫ v' in (0 : ℝ)..(n.toNat : ℝ),
              smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v') *
            singularSeriesS (A * B * n.toNat)))).card : ℝ) <
      Real.sqrt (m : ℝ) * Real.exp (-Asave) := by
  have hLeff_pos : 0 < L_eff := by linarith
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
    have ha : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith only [ha, hb]
  let σ := ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))
  let Es := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
    Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
    (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
      sgn * (smoothRepAB σ a₀ b₀ A B n.toNat -
        (1 / ((A : ℝ) * (B : ℝ))) * (∫ v' in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v') *
          singularSeriesS (A * B * n.toNat)))
  let Bset := Es.image (fun k : ℕ => a + d * (k : ℤ))
  have hinj : Function.Injective (fun k : ℕ => a + d * (k : ℤ)) := fun i j hij => by
    have : d * (i : ℤ) = d * (j : ℤ) := by linarith
    exact_mod_cast mul_left_cancel₀ hd this
  have hBcard : Bset.card = Es.card := Finset.card_image_of_injective Es hinj
  change (Es.card : ℝ) < Real.sqrt (m : ℝ) * Real.exp (-Asave)
  rw [← hBcard]
  by_contra hnot
  push Not at hnot
  have hB_ge2_R : (2 : ℝ) ≤ (Bset.card : ℝ) := by
    have hlog2 : Real.log 2 ≤ Real.log (Real.sqrt (m : ℝ) * Real.exp (-Asave)) := by
      rw [Real.log_mul (Real.sqrt_pos.mpr hm_pos).ne' (Real.exp_pos _).ne',
        Real.log_sqrt hm_pos.le, Real.log_exp, ← hexpT]
      linarith
    exact ((Real.log_le_log_iff (by norm_num) (mul_pos (Real.sqrt_pos.mpr hm_pos) (Real.exp_pos _))).mp hlog2).trans hnot
  have hBcard2 : 2 ≤ Bset.card := by exact_mod_cast hB_ge2_R
  have hBne : Bset.Nonempty := Finset.card_pos.mp (by omega)
  have hBprop : ∀ n ∈ Bset, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
      N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
      Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
      (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
        sgn * (smoothRepAB σ a₀ b₀ A B n.toNat -
          (1 / ((A : ℝ) * (B : ℝ))) * (∫ v' in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v') *
            singularSeriesS (A * B * n.toNat)) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hkr, hAn, hBn, hev, hsgn⟩ := Finset.mem_filter.mp hk
    exact ⟨k, hkr, rfl, (hwin k hkr).1, (hwin k hkr).2, hAn, hBn, hev, hsgn⟩
  have hB_simple : ∀ n ∈ Bset, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
      Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
      (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
        sgn * (smoothRepAB σ a₀ b₀ A B n.toNat -
          (1 / ((A : ℝ) * (B : ℝ))) * (∫ v' in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v') *
            singularSeriesS (A * B * n.toNat)) := fun n hn => by
    obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ := hBprop n hn; exact ⟨h1, h2, h3, h4, h5, h6⟩
  let F_scale : ℝ := 4 * ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2
  have hmom_eff : ∀ j : ℕ, 1 ≤ j →
      (Bset.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ j) ≤ energy j Bset := by
    intro j hj
    have hm_j := hmom_at Bset hBcard2 hBprop j hj
    have hden_pos : 0 < Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ j := by positivity
    rw [div_le_iff₀ hden_pos]
    have hcoef : (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) ≤
        L_eff * (C * L_eff ^ 2) ^ j := by
      have hAB8 : (A : ℝ) * (B : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 8 := le_self_pow₀ hAB1 (by omega)
      have h1 : ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤ F_scale := by
        dsimp [F_scale]
        rw [div_le_div_iff_of_pos_right (pow_pos hϑ_pos 2)]
        have hsq := sq_nonneg (Real.log (2 / ϑ))
        have hmul := mul_le_mul_of_nonneg_right hAB8 hsq
        have hnn : 0 ≤ ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 := by positivity
        linarith only [hmul, hnn]
      have h2 : (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j ≤ F_scale ^ (2 * j + 1) :=
        (pow_le_pow_left₀ (by positivity) h1 j).trans (pow_le_pow_right₀ hF_ge1 (by omega))
      have hCp : C_mom ^ j ≤ C ^ j := pow_le_pow_left₀ hCmom_nn hCmom_le j
      have hL_nn : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
      calc (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1)
          = C_mom ^ j * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) := by
            rw [mul_assoc, mul_div_assoc, mul_pow]
        _ ≤ C ^ j * F_scale ^ (2 * j + 1) * (Real.log (3 * N)) ^ (2 * j + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCp h2 (by positivity) (by positivity)) (pow_nonneg hL_nn _)
        _ = C ^ j * L_eff ^ (2 * j + 1) := by rw [hLeff_eq, mul_pow]; ring
        _ = L_eff * (C * L_eff ^ 2) ^ j := by
            rw [mul_pow C (L_eff ^ 2) j, pow_succ L_eff (2 * j), ← pow_mul L_eff 2 j]; ring
    have hE_nn : 0 ≤ energy j Bset := by
      unfold energy; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc (Bset.card : ℝ) ^ (2 * j)
        ≤ (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
            Real.sqrt (m : ℝ) * energy j Bset := hm_j
      _ ≤ (L_eff * (C * L_eff ^ 2) ^ j) * Real.sqrt (m : ℝ) * energy j Bset :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hE_nn
      _ = energy j Bset * (Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ j) := by ring
  have hbud := endpoint_budget hm_pos hLeff_pos (by linarith : 0 < C) hnot hcost hspan
  have hmom_J := hmom_eff (2 ^ J) (Nat.one_le_pow J 2 (by decide))
  obtain ⟨i, hiJ, hslow⟩ := slow_collision_scale hBne hJpos hm_pos hLeff_pos (by linarith : 0 < C)
    (Real.exp_pos v) hmom_J hbud
  have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have h2i_le : 2 ^ i ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hiJ.le
  let Di : ℝ := Real.sqrt (m : ℝ) * L_eff * (C * L_eff ^ 2) ^ (2 ^ i)
  have hDi_pos : 0 < Di := by dsimp [Di]; positivity
  have hDi_le : Di ≤ Real.sqrt (m : ℝ) * Real.exp Asave := by
    have hCL1 : 1 ≤ C * L_eff ^ 2 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hLeff1)
    have hpow_le : (C * L_eff ^ 2) ^ (2 ^ i) ≤ (C * L_eff ^ 2) ^ (2 ^ J) := pow_le_pow_right₀ hCL1 h2i_le
    have hlog_D : Real.log (L_eff * (C * L_eff ^ 2) ^ (2 ^ J)) ≤ Asave := by
      rw [Real.log_mul (x := L_eff) hLeff_pos.ne' (by positivity), Real.log_pow,
        Real.log_mul (x := C) (by linarith) (by positivity), Real.log_pow]
      exact hcost
    have hexp_D : L_eff * (C * L_eff ^ 2) ^ (2 ^ J) ≤ Real.exp Asave := by
      have := Real.exp_le_exp.mpr hlog_D; rwa [Real.exp_log (by positivity)] at this
    calc Di ≤ Real.sqrt (m : ℝ) * (L_eff * (C * L_eff ^ 2) ^ (2 ^ J)) := by
          dsimp [Di]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hLeff_pos.le) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (m : ℝ) * Real.exp Asave := mul_le_mul_of_nonneg_left hexp_D (Real.sqrt_nonneg _)
  have hP_i : 1 / Di ≤ collision Bset (2 ^ i) := by
    have hmi := hmom_eff (2 ^ i) h2i_pos
    have hbp : 0 < (Bset.card : ℝ) ^ (2 * 2 ^ i) := pow_pos (by exact_mod_cast hBne.card_pos) _
    rw [collision, le_div_iff₀ hbp]
    have hrew : 1 / Di * (Bset.card : ℝ) ^ (2 * 2 ^ i) = (Bset.card : ℝ) ^ (2 * 2 ^ i) / Di := by
      rw [one_div, mul_comm, div_eq_mul_inv]
    rw [hrew]; exact hmi
  have hβ : Real.exp (-2 * Asave) ≤ (Bset.card : ℝ) * collision Bset (2 ^ i) :=
    mass_lower (Nat.cast_nonneg _) hDi_pos hnot hDi_le hP_i
  have hupper : (Bset.card : ℝ) * collision Bset (2 ^ i) ≤ 1 := mass_upper hBne h2i_pos
  have hheavy : TupleLaw.Heavy Bset (2 ^ i) (Real.exp v) :=
    TupleLaw.heavy_of_slow Bset hBne (2 ^ i) (Real.one_le_exp hv0)
      (by simpa only [pow_succ, Nat.mul_two] using hslow)
  have hidx : 2 ^ i = (2 ^ i - 1) + 1 := by omega
  rw [hidx] at hβ hupper hheavy
  have hres := plateau_log_bound Bset hBne (2 ^ i - 1) (Real.one_le_exp hv0) hA0 hC1 hLeff1 hβ hupper hheavy
    (hline_at Bset hB_simple)
  simp only [Real.log_exp] at hres
  have hlow := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hm_pos) (Real.exp_pos _)) hnot
  rw [Real.log_mul (Real.sqrt_pos.mpr hm_pos).ne' (Real.exp_pos _).ne',
    Real.log_sqrt hm_pos.le, Real.log_exp, ← hexpT] at hlow
  exact not_lt_of_ge (by linarith : Real.exp T / 2 - Asave ≤ Real.log (Bset.card : ℝ)) (hres.trans_lt hnum)

/-- Fixed-box, fixed-`(A, B)` square-root saving theorem, uniform in `1 ≤ A, B ≤ exp(λ^γ)`,
`Nat.Coprime A B`, and `(a₀, b₀)` with `a₀ ≤ b₀`, `b₀ - a₀ ≤ 3 N`. -/
theorem fixed_box_sqrt_saving_AB
    (γ δ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ : 0 < δ) :
    ∃ η lam0 : ℝ, 0 < η ∧ (2 : ℝ) ^ 10 ≤ lam0 ∧
      ∀ (N : ℝ) (a d : ℤ) (m : ℕ), 3 ≤ N → d ≠ 0 →
        (∀ k : ℕ, k ∈ Finset.range m →
          N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
        Real.log (m : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * N))) ^ (2 + δ)) →
        let ϑ := Real.exp (-2 * (Real.log (m : ℝ)) ^ γ)
        let σ := ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))
        ∀ (A B : ℕ), 0 < A → 0 < B → Nat.Coprime A B →
          (A : ℝ) ≤ Real.exp ((Real.log (m : ℝ)) ^ γ) →
          (B : ℝ) ≤ Real.exp ((Real.log (m : ℝ)) ^ γ) →
        ∀ (a₀ b₀ sgn : ℝ), a₀ ≤ b₀ → b₀ - a₀ ≤ 3 * N → |sgn| = 1 →
          (((Finset.range m).filter (fun k : ℕ =>
            let n := a + d * (k : ℤ)
            Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
            (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
              sgn * (smoothRepAB σ a₀ b₀ A B n.toNat -
                (1 / ((A : ℝ) * (B : ℝ))) * (∫ v' in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v') *
                  singularSeriesS (A * B * n.toNat)))).card : ℝ) <
            Real.sqrt (m : ℝ) * Real.exp (-η * Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) := by
  obtain ⟨N0, C_mom, hN0_ge, hCmom4, hmom⟩ := shifted_box_moment_bound_AB
  let C : ℝ := max (10 ^ 12 : ℝ) C_mom
  have hC1 : 1 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hCmom_le : C_mom ≤ C := le_max_right _ _
  let ω₀ : ℝ := 1 / (2 + δ)
  have hω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity
  have hω₀_lt : ω₀ < 1 / 2 := by dsimp [ω₀]; rw [div_lt_iff₀ (by linarith)]; linarith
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
  have hev_ω0 := exp_linear_beats_const_exp hω₀_lt_ω (by norm_num : (0 : ℝ) < 4)
  have hev_const := exp_linear_beats_const_exp hω_pos (show (0 : ℝ) < 4 * (Real.log 4 + 2 * Real.log 2) by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Real.log 4 := Real.log_pos (by norm_num); positivity)
  have hev_γ := exp_linear_beats_const_exp hγ_lt_ω (by norm_num : (0 : ℝ) < 96)
  have hev_half := sqrt_mul_exp_half_lt_exp_half hη
  have hev_ϑ := exp_linear_beats_const_exp (α := γ) (β := 1) (K := 192) (by linarith) (by norm_num)
  have hev_ω0_1 := exp_linear_beats_const_exp (α := ω₀) (β := 1) (K := 24) (by linarith) (by norm_num)
  have hev_m0 := exp_linear_beats_const_exp (α := 0) (β := 1) (K := 4 * (60 + 4 * Real.log 2 + 1)) (by norm_num)
    (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  have hev_N0 : ∀ᶠ T : ℝ in atTop, Real.log (2 * N0) ≤ Real.exp T := by
    filter_upwards [eventually_ge_atTop (max 1 (Real.log (max 1 (Real.log (2 * N0)))))] with T hT
    have h1 : Real.log (max 1 (Real.log (2 * N0))) ≤ T := (le_max_right _ _).trans hT
    exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp h1)
  have hev_all := hsave.and (hdepth.and (hev_ω0.and (hev_const.and (hev_γ.and (hev_half.and
    (hev_ϑ.and (hev_ω0_1.and (hev_m0.and (hev_N0.and (eventually_ge_atTop (max 16 (Real.log (16 * Real.log 2)))))))))))))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_all
  let lam0 : ℝ := max ((2 : ℝ) ^ 10) (Real.exp (max 1 T₀))
  refine ⟨η, lam0, hη, le_max_left _ _, ?_⟩
  intro N a d m hN3 hd hwin hfloor ϑ σ A B hA hB hAB hA_le hB_le a₀ b₀ sgn hab hba hsgn_abs
  let lam : ℝ := Real.log (m : ℝ)
  let T : ℝ := Real.log lam
  have hlam_ge : (2 : ℝ) ^ 10 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hfloor)
  have hlam_pos : 0 < lam := by linarith
  have hT_ge : max 1 T₀ ≤ T := (Real.le_log_iff_exp_le hlam_pos).mpr
    ((le_max_right _ _).trans ((le_max_left _ _).trans hfloor))
  have hT_T0 : T₀ ≤ T := (le_max_right _ _).trans hT_ge
  obtain ⟨hsaveT, hdepthT, hω0T, hconstT, hγT, hhalfT, hϑT, hω01T, hm0T, hN0T, hT16⟩ := hT₀ T hT_T0
  have hT_log16 : Real.log (16 * Real.log 2) ≤ T := (le_max_right _ _).trans hT16
  have hm2 : 2 ≤ m := by
    by_contra hm; have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [lam] at hlam_ge <;> norm_num at hlam_ge
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hexpT : Real.exp T = lam := Real.exp_log hlam_pos
  have hm_le_2N : (m : ℝ) ≤ 2 * N := by
    have h0 := hwin 0 (Finset.mem_range.mpr (by omega))
    have h1 := hwin (m - 1) (Finset.mem_range.mpr (by omega))
    have hdiff : |(d : ℝ)| * ((m - 1 : ℕ) : ℝ) ≤ N := by
      have heq : (((a + d * ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) - ((a + d * ((0 : ℕ) : ℤ) : ℤ) : ℝ)) =
          (d : ℝ) * ((m - 1 : ℕ) : ℝ) := by push_cast; ring
      have habs : |(d : ℝ) * ((m - 1 : ℕ) : ℝ)| ≤ N := by rw [← heq, abs_le]; constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2]
      rwa [abs_mul, abs_of_nonneg (a := ((m - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)] at habs
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ N := by nlinarith only [hdiff, hd1, Nat.cast_nonneg (α := ℝ) (m - 1)]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ m by omega)
    linarith only [hm1_le, hm1_cast, hN3]
  have hN_ge_N0 : N0 ≤ N := by
    have h2N : 2 * N0 ≤ (m : ℝ) := by
      have hlogm : Real.log (2 * N0) ≤ Real.log (m : ℝ) := by rwa [hexpT] at hN0T
      exact (Real.log_le_log_iff (by linarith only [hN0_ge]) hm_pos).mp hlogm
    linarith only [h2N, hm_le_2N]
  have hϑ_pos : 0 < ϑ := Real.exp_pos _
  have hϑ1 : ϑ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [Real.rpow_nonneg hlam_pos.le γ])
  have hlamg : lam ^ γ = Real.exp (γ * T) := by rw [Real.rpow_def_of_pos hlam_pos]; dsimp [T]; ring_nf
  have h192g : 192 * lam ^ γ ≤ lam := by rw [hlamg, ← hexpT]; simpa using hϑT
  have h16log2 : 16 * Real.log 2 ≤ lam := by
    rw [← hexpT]; exact (Real.log_le_iff_le_exp (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).mp hT_log16
  have hNpos : 0 < N := by linarith only [hN3]
  have hlog2N : lam ≤ Real.log 2 + Real.log N := by
    have h := Real.log_le_log hm_pos hm_le_2N
    rwa [Real.log_mul (by norm_num) hNpos.ne'] at h
  have hϑ_lb : N ^ (-1 / 10 : ℝ) ≤ ϑ := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_le : -(1 / 10 : ℝ) * Real.log N ≤ -2 * lam ^ γ := by linarith only [h192g, h16log2, hlog2N, hlog2_pos, hlam_pos]
    calc N ^ (-1 / 10 : ℝ) = Real.exp (-(1 / 10 : ℝ) * Real.log N) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf
      _ ≤ Real.exp (-2 * lam ^ γ) := Real.exp_le_exp.mpr hexp_le
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
    have ha : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith only [ha, hb]
  have hAB_exp : (A : ℝ) * (B : ℝ) ≤ Real.exp (2 * lam ^ γ) := by
    calc (A : ℝ) * (B : ℝ) ≤ Real.exp (lam ^ γ) * Real.exp (lam ^ γ) :=
          mul_le_mul hA_le hB_le hB'.le (Real.exp_nonneg _)
      _ = Real.exp (2 * lam ^ γ) := by rw [← Real.exp_add]; ring_nf
  have hlogAB : Real.log ((A : ℝ) * (B : ℝ)) ≤ 2 * lam ^ γ := by
    have h := Real.log_le_log (by positivity) hAB_exp; rwa [Real.log_exp] at h
  have hAB_le_N150 : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp : 2 * lam ^ γ ≤ (1 / 50 : ℝ) * Real.log N := by linarith only [h192g, h16log2, hlog2N, hlog2_pos, hlam_pos]
    calc (A : ℝ) * (B : ℝ) ≤ Real.exp (2 * lam ^ γ) := hAB_exp
      _ ≤ Real.exp ((1 / 50 : ℝ) * Real.log N) := Real.exp_le_exp.mpr hexp
      _ = N ^ (1 / 50 : ℝ) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf
  set L : ℝ := Real.log (3 * N)
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith only [hN3])).mpr (by linarith only [hN3, Real.exp_one_lt_d9])
  have hL_pos : 0 < L := by linarith only [hL1]
  have hlogL_le : Real.log L ≤ Real.exp (ω₀ * T) := by
    have hfl : (1 + Real.log L) ^ (2 + δ) ≤ lam := (le_max_right _ _).trans hfloor
    have hnn : 0 ≤ 1 + Real.log L := by linarith only [Real.log_nonneg hL1]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (2 + δ)) hfl hω₀_pos.le
    rw [← Real.rpow_mul hnn, show (2 + δ) * ω₀ = 1 by dsimp [ω₀]; field_simp [(show 2 + δ ≠ 0 by linarith only [hδ])],
      Real.rpow_one] at hpow
    have hlam_w : lam ^ ω₀ = Real.exp (ω₀ * T) := by rw [Real.rpow_def_of_pos hlam_pos]; dsimp [T]; ring_nf
    linarith only [hpow, hlam_w]
  have hlog2ϑ : Real.log (2 / ϑ) = Real.log 2 + 2 * lam ^ γ := by
    rw [Real.log_div (by norm_num) hϑ_pos.ne']; dsimp [ϑ]; rw [Real.log_exp]; ring
  have hLϑ_ge : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  have hm_big : (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * L ^ 6 < (m : ℝ) := by
    have hlog_lhs : Real.log ((10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * L ^ 6) < lam := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow ((10 ^ 6 : ℝ)) 4, Real.log_pow ((A : ℝ) * (B : ℝ)) 16,
        Real.log_pow (1 / ϑ) 4, Real.log_pow (Real.log (2 / ϑ)) 4, Real.log_pow L 6,
        Real.log_div one_ne_zero hϑ_pos.ne', Real.log_one, zero_sub]
      push_cast
      have hlog106 : 4 * Real.log ((10 ^ 6 : ℝ)) ≤ 60 := by
        have h1 : (10 ^ 6 : ℝ) ≤ Real.exp 15 := by
          have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h15 : (2.71 : ℝ) ^ (15 : ℕ) ≤ Real.exp 15 := by
            simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he 15
          linarith only [h15, show (10 ^ 6 : ℝ) ≤ (2.71 : ℝ) ^ (15 : ℕ) by norm_num]
        have h2 := Real.log_le_log (by norm_num) h1; rw [Real.log_exp] at h2; linarith only [h2]
      have hlog_log : Real.log (Real.log (2 / ϑ)) ≤ Real.log (2 / ϑ) := by
        linarith only [Real.log_le_sub_one_of_pos (by linarith only [hLϑ_ge] : 0 < Real.log (2 / ϑ))]
      have hlogϑ : -Real.log ϑ = 2 * lam ^ γ := by dsimp [ϑ]; rw [Real.log_exp]; ring
      have hc1 : 60 + 4 * Real.log 2 < lam / 4 := by
        have : 4 * (60 + 4 * Real.log 2 + 1) ≤ lam := by rw [← hexpT]; simpa using hm0T
        linarith only [this]
      have hc2 : 48 * lam ^ γ ≤ lam / 4 := by linarith only [h192g]
      have hc3 : 6 * Real.log L ≤ lam / 4 := by
        have : 24 * Real.exp (ω₀ * T) ≤ lam := by rw [← hexpT]; simpa using hω01T
        linarith only [this, hlogL_le]
      rw [hlogϑ]
      have h4ll : 4 * Real.log (Real.log (2 / ϑ)) ≤ 4 * Real.log 2 + 8 * lam ^ γ := by
        linarith only [hlog_log, hlog2ϑ]
      have h16ab : 16 * Real.log ((A : ℝ) * (B : ℝ)) ≤ 32 * lam ^ γ := by
        linarith only [hlogAB]
      have hsum_le : 4 * Real.log ((10 ^ 6 : ℝ)) + 16 * Real.log ((A : ℝ) * (B : ℝ)) +
          4 * (2 * lam ^ γ) + 4 * Real.log (Real.log (2 / ϑ)) + 6 * Real.log L ≤
          (60 + 4 * Real.log 2) + 48 * lam ^ γ + 6 * Real.log L := by
        have h1 := add_le_add (add_le_add (add_le_add hlog106 h16ab) (le_refl (4 * (2 * lam ^ γ)))) h4ll
        have h2 := add_le_add h1 (le_refl (6 * Real.log L))
        exact h2.trans_eq (by ring)
      have hsum_lt : (60 + 4 * Real.log 2) + 48 * lam ^ γ + 6 * Real.log L < lam := by
        linarith only [hc1, hc2, hc3, hlam_pos]
      exact hsum_le.trans_lt hsum_lt
    exact (Real.log_lt_log_iff (by positivity) hm_pos).mp hlog_lhs
  let F_scale : ℝ := 4 * ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2
  have hF_ge1 : 1 ≤ F_scale := by
    dsimp [F_scale]; rw [one_le_div (pow_pos hϑ_pos 2)]
    have h1 : (1 / 4 : ℝ) ≤ (Real.log (2 / ϑ)) ^ 2 := by nlinarith only [hLϑ_ge]
    have h2 : ϑ ^ 2 ≤ 1 := by nlinarith only [hϑ_pos, hϑ1]
    have h3 : (1 : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 8 := one_le_pow₀ hAB1
    nlinarith only [h1, h2, h3]
  let L_eff : ℝ := L * F_scale
  have hLeff1 : 1 ≤ L_eff := one_le_mul_of_one_le_of_one_le hL1 hF_ge1
  have hLeff_loc : Real.log L_eff ≤ Real.exp (ω * T) := by
    have hlog_eq : Real.log L_eff = Real.log L + Real.log 4 + 8 * Real.log ((A : ℝ) * (B : ℝ)) +
        2 * Real.log (Real.log (2 / ϑ)) + 4 * lam ^ γ := by
      dsimp [L_eff, F_scale]
      rw [Real.log_mul hL_pos.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      have hlt : Real.log ϑ = -2 * lam ^ γ := by dsimp [ϑ]; rw [Real.log_exp]
      rw [hlt]; ring
    have hlog_log : Real.log (Real.log (2 / ϑ)) ≤ Real.log 2 + 2 * lam ^ γ := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hLϑ_ge] : 0 < Real.log (2 / ϑ))
      linarith only [this, hlog2ϑ]
    have h1 : Real.log L ≤ Real.exp (ω * T) / 4 := by linarith only [hlogL_le, hω0T]
    have h2 : Real.log 4 + 2 * Real.log 2 ≤ Real.exp (ω * T) / 4 := by
      have : 4 * (Real.log 4 + 2 * Real.log 2) ≤ Real.exp (ω * T) := by simpa using hconstT
      linarith only [this]
    have h3 : 24 * lam ^ γ ≤ Real.exp (ω * T) / 4 := by rw [hlamg]; linarith only [hγT]
    rw [hlog_eq]; linarith only [h1, h2, h3, hlog_log, hlogAB, Real.exp_pos (ω * T)]
  have hroot : Real.sqrt (lam * T) = Real.exp (T / 2) * Real.sqrt T := by
    rw [Real.sqrt_mul hlam_pos.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlam_pos]; congr 2; dsimp [T]; ring
  let Asave : ℝ := η * Real.exp (T / 2) * Real.sqrt T
  have hA0 : 0 ≤ Asave := by dsimp [Asave]; positivity
  obtain ⟨hJpos, hcost, hspan⟩ := hdepthT L_eff hLeff1 hLeff_loc
  let J : ℕ := ⌊κ * T⌋₊
  let v : ℝ := (4 * η / κ) * Real.exp (T / 2) / Real.sqrt T
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hnum_at := hsaveT L_eff hLeff1 hLeff_loc
  dsimp only at hnum_at
  have hv_eq : (4 * η / κ) * (Real.exp (T / 2) / Real.sqrt T) = v := by dsimp [v]; ring
  rw [hv_eq] at hnum_at
  have hbound := sign_class_bound_box_AB (a₀ := a₀) (b₀ := b₀) hA hB hN3 hd hm_pos hC1 (by linarith) hCmom_le
    hϑ_pos hF_ge1 rfl hLeff1 hA0 hv0 hJpos hexpT hhalfT hcost hspan hnum_at hwin
    (fun Bset hB2 hBp j hj => hmom hA hB hAB hAB_le_N150 hN_ge_N0 hϑ_lb hϑ1 hsgn_abs hab hba hd hm_big hB2 hBp j hj)
    (fun Bset hB_s x h t hh ht =>
      shifted_box_line_bound_AB hA hB hN3 hϑ_pos hϑ1 hB_s
        (fun x' h' t' B₁ hh' ht' hB1 hBp1 =>
          hmom hA hB hAB hAB_le_N150 hN_ge_N0 hϑ_lb hϑ1 hsgn_abs hab hba hh' ht' hB1 hBp1 1 le_rfl)
        x h t hh (by omega))
  have hA_eq : -Asave = -η * Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))) := by
    change -Asave = -η * Real.sqrt (lam * T); rw [hroot]; dsimp [Asave]; ring
  rwa [hA_eq] at hbound

end

end KcTwoCoeff
