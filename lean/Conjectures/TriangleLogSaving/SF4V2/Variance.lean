import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SF3
import Conjectures.TriangleLogSaving.SF4V2.SqfreeVar

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real MeasureTheory

noncomputable section

/-- Combined `sf4_abel_L2_transfer` + `sf4_centerSum_step_decomp` + `|w| > M_w` tail bound. -/
private lemma sf4_abel_step_L2_bound {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ → ℝ) (α B X₀ u₀ v_step M_w V_step V_rem : ℝ),
      1 ≤ B → (∀ n, |b n| ≤ B) → |α| ≤ B →
      0 < u₀ → 4 * u₀ ≤ X₀ → 0 < v_step → 1 ≤ M_w → u₀ * M_w ≤ X₀ / 6 →
      0 ≤ V_step → 0 ≤ V_rem →
      (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum b α (t + v_step) - sf4CenterSum b α t) ^ 2) ≤ V_step →
      (∀ r : ℝ, 0 ≤ r → r ≤ v_step →
        (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
          (sf4CenterSum b α (t + r) - sf4CenterSum b α t) ^ 2) ≤ V_rem) →
      let S : ℝ → ℂ := fun y =>
        ∑' n : ℕ, (b (n + 1) : ℂ) * sf4F Φ ((X₀ / y - ((n + 1 : ℕ) : ℝ)) / (u₀ / y ^ 2))
      IntegrableOn (fun y : ℝ => ‖S y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖S y‖ ^ 2) ≤
        C * ((Real.pi / X₀) * (2 * (u₀ / v_step) ^ 2 * V_step + 2 * V_rem +
              (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) +
             B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) := by
  obtain ⟨C0, hC0, htr⟩ := sf4_abel_L2_transfer hΦ hsupp
  refine ⟨C0, hC0, ?_⟩
  intro b α B X₀ u₀ v_step M_w V_step V_rem hB hb hα hu₀ hX₀ hv hMw huMw hVs_nn hVr_nn hVs hVr S
  have hB0 : 0 ≤ B := by linarith
  have hX₀pos : 0 < X₀ := by linarith
  obtain ⟨hS_int, hw_int_univ, hS_le⟩ := htr b α B X₀ u₀ hB hb hα hu₀ hX₀
  refine ⟨hS_int, ?_⟩
  have hw_int : Integrable (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22 *
      ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
        if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) :=
    MeasureTheory.integrableOn_univ.mp hw_int_univ
  let Ktop : ℝ := 2 * (u₀ / v_step) ^ 2 * V_step + 2 * V_rem +
    (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18
  have hKtop_nn : 0 ≤ Ktop := by unfold Ktop; positivity
  have hpt_w : ∀ w : ℝ,
      (1 : ℝ) / (1 + |w|) ^ 22 *
        (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) ≤
        Ktop * (1 / (1 + |w|) ^ 2) := by
    intro w
    have h1w_ge1 : 1 ≤ 1 + |w| := by linarith [abs_nonneg w]
    by_cases hw : |w| ≤ M_w
    · have huw : u₀ * |w| ≤ X₀ / 6 := (mul_le_mul_of_nonneg_left hw hu₀.le).trans huMw
      obtain ⟨hr0, hr_le, hdecomp⟩ := sf4_centerSum_step_decomp hB0 hb hα hX₀pos hu₀ hv huw
      let k : ℕ := ⌊u₀ * |w| / v_step⌋₊
      have hk_le : (k : ℝ) ≤ (u₀ / v_step) * |w| := by
        unfold k
        exact (Nat.floor_le (by positivity)).trans_eq (by ring)
      have hk_sq : (k : ℝ) ^ 2 ≤ (u₀ / v_step) ^ 2 * (1 + |w|) ^ 2 := by
        have h1 : (k : ℝ) ≤ (u₀ / v_step) * (1 + |w|) := hk_le.trans (by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
        rwa [mul_pow] at h2
      have hV_step_term : (1 : ℝ) / (1 + |w|) ^ 22 * (2 * (k : ℝ) ^ 2 * V_step) ≤
          2 * (u₀ / v_step) ^ 2 * V_step * (1 / (1 + |w|) ^ 2) := by
        have hden : (1 + |w|) ^ 2 ≤ (1 + |w|) ^ 20 := pow_le_pow_right₀ h1w_ge1 (by norm_num)
        calc (1 : ℝ) / (1 + |w|) ^ 22 * (2 * (k : ℝ) ^ 2 * V_step)
            ≤ (1 : ℝ) / (1 + |w|) ^ 22 * (2 * ((u₀ / v_step) ^ 2 * (1 + |w|) ^ 2) * V_step) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq (by norm_num)) hVs_nn) (by positivity)
          _ = 2 * (u₀ / v_step) ^ 2 * V_step * (1 / (1 + |w|) ^ 20) := by
              have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ 2 * (u₀ / v_step) ^ 2 * V_step * (1 / (1 + |w|) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) hden) (by positivity)
      have hV_rem_term : (1 : ℝ) / (1 + |w|) ^ 22 * (2 * V_rem) ≤
          2 * V_rem * (1 / (1 + |w|) ^ 2) := by
        have hden : (1 + |w|) ^ 2 ≤ (1 + |w|) ^ 22 := pow_le_pow_right₀ h1w_ge1 (by norm_num)
        calc (1 : ℝ) / (1 + |w|) ^ 22 * (2 * V_rem)
            = 2 * V_rem * (1 / (1 + |w|) ^ 22) := by ring
          _ ≤ 2 * V_rem * (1 / (1 + |w|) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) hden) (by positivity)
      have hinner : (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) ≤
          2 * (k : ℝ) ^ 2 * V_step + 2 * V_rem :=
        hdecomp.trans (add_le_add (mul_le_mul_of_nonneg_left hVs (by positivity))
          (mul_le_mul_of_nonneg_left (hVr _ hr0 hr_le) (by norm_num)))
      calc (1 : ℝ) / (1 + |w|) ^ 22 * _
          ≤ (1 : ℝ) / (1 + |w|) ^ 22 * (2 * (k : ℝ) ^ 2 * V_step + 2 * V_rem) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (1 : ℝ) / (1 + |w|) ^ 22 * (2 * (k : ℝ) ^ 2 * V_step) +
            (1 : ℝ) / (1 + |w|) ^ 22 * (2 * V_rem) := by ring
        _ ≤ 2 * (u₀ / v_step) ^ 2 * V_step * (1 / (1 + |w|) ^ 2) + 2 * V_rem * (1 / (1 + |w|) ^ 2) :=
            by exact add_le_add hV_step_term hV_rem_term
        _ ≤ Ktop * (1 / (1 + |w|) ^ 2) := by
            unfold Ktop
            have hnn : 0 ≤ (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18 * (1 / (1 + |w|) ^ 2) := by positivity
            linarith [show (2 * (u₀ / v_step) ^ 2 * V_step + 2 * V_rem +
                (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) * (1 / (1 + |w|) ^ 2) =
                2 * (u₀ / v_step) ^ 2 * V_step * (1 / (1 + |w|) ^ 2) + 2 * V_rem * (1 / (1 + |w|) ^ 2) +
                (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18 * (1 / (1 + |w|) ^ 2) by ring]
    · push Not at hw
      -- Trivial pointwise bound on `x ∈ [(2/3) X₀, X₀]`!
      have hpt_x : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          (if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) ≤
            (2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2 := by
        intro x hx
        split_ifs with hlt
        · positivity
        · push Not at hlt
          have hsub := sf4CenterSum_sub_abs_le hB0 hb hα (s := x) (t := x - u₀ * w) (by linarith [hx.1]) hlt
          have hdiff : |(x - u₀ * w) - x| = u₀ * |w| := by
            rw [show (x - u₀ * w) - x = -(u₀ * w) by ring, abs_neg, abs_mul, abs_of_pos hu₀]
          rw [hdiff] at hsub
          have h1 : 2 * B * (u₀ * |w| + 1) ≤ (2 * B * (u₀ + 1)) * (1 + |w|) := by nlinarith [abs_nonneg w]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
          rwa [sq_abs, mul_pow] at hsq
      have hx_int : IntegrableOn (fun x => if x - u₀ * w < 0 then 0 else
          (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) (Set.Icc ((2 / 3 : ℝ) * X₀) X₀) := by
        have hm : Measurable (fun x => if x - u₀ * w < 0 then 0 else
            (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) :=
          Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const) measurable_const
            ((((sf4CenterSum_measurable b α).comp (measurable_id.sub measurable_const)).sub
              (sf4CenterSum_measurable b α)).pow_const 2)
        refine (integrableOn_const (C := (2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
          hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
        exact hpt_x x hx
      have hvol : (MeasureTheory.volume (Set.Icc ((2 / 3 : ℝ) * X₀) X₀)).toReal = (1 / 3 : ℝ) * X₀ := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      have hIx : (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) ≤
          (1 / 3 : ℝ) * X₀ * ((2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2) := by
        calc _ ≤ ∫ _x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀, (2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2 :=
              MeasureTheory.setIntegral_mono_on hx_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
                measurableSet_Icc hpt_x
          _ = (1 / 3 : ℝ) * X₀ * ((2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
      have hM18 : M_w ^ 18 ≤ (1 + |w|) ^ 18 := pow_le_pow_left₀ (by linarith) (by linarith) 18
      calc (1 : ℝ) / (1 + |w|) ^ 22 * _
          ≤ (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / 3 : ℝ) * X₀ * ((2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2)) :=
            mul_le_mul_of_nonneg_left hIx (by positivity)
        _ = (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / (1 + |w|) ^ 18 * (1 / (1 + |w|) ^ 2) := by
            have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18 * (1 / (1 + |w|) ^ 2) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hM18) (by positivity)
        _ ≤ Ktop * (1 / (1 + |w|) ^ 2) := by
            unfold Ktop
            have hnn : 0 ≤ (2 * (u₀ / v_step) ^ 2 * V_step + 2 * V_rem) * (1 / (1 + |w|) ^ 2) := by positivity
            linarith [show (2 * (u₀ / v_step) ^ 2 * V_step + 2 * V_rem +
                (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) * (1 / (1 + |w|) ^ 2) =
                (2 * (u₀ / v_step) ^ 2 * V_step + 2 * V_rem) * (1 / (1 + |w|) ^ 2) +
                (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18 * (1 / (1 + |w|) ^ 2) by ring]
  have hw_le : (∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
      ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
        if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) ≤
      Real.pi * Ktop := by
    calc _ ≤ ∫ w : ℝ, Ktop * (1 / (1 + |w|) ^ 2) :=
          integral_mono hw_int ((sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1.const_mul Ktop) hpt_w
      _ = Ktop * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 2 := integral_const_mul _ _
      _ ≤ Ktop * Real.pi := mul_le_mul_of_nonneg_left (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2 hKtop_nn
      _ = Real.pi * Ktop := mul_comm _ _
  refine hS_le.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC0.le)
  calc (1 / X₀) * _ ≤ (1 / X₀) * (Real.pi * Ktop) := mul_le_mul_of_nonneg_left hw_le (by positivity)
    _ = (Real.pi / X₀) * Ktop := by ring

/-- Helper: identity relating `sf4CenterSum b_h α_h (t + v) - sf4CenterSum b_h α_h t` to the SF3 residual `D(t)`. -/
private lemma sf4_head_centerSum_sub_eq (R_cut : ℕ) (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    let b : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
    let α : ℝ := 6 / Real.pi ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2
    sf4CenterSum b α (t + v) - sf4CenterSum b α t =
      ((∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + v⌋₊, (sf4Mu n) ^ 2) - 6 * v / Real.pi ^ 2) -
      ∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r *
        ((⌊(t + v) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - v / (r : ℝ) ^ 2) := by
  intro b α
  rw [sf4CenterSum_sub_eq_Ioc ht hv]
  dsimp only [b, α]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hinner : (∑ r ∈ Finset.Icc 1 R_cut, ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + v⌋₊,
      if r ^ 2 ∣ n then sf4Mu r else 0) =
      ∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r * ((⌊(t + v) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ)) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr0 : 0 < r ^ 2 := pow_pos (Finset.mem_Icc.mp hr).1 2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcnt := sf3_count_dvd_Ioc t v ht hv hr0
    push_cast at hcnt
    rw [hcnt]
  rw [hinner]
  have hsub_sum : (∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r *
        ((⌊(t + v) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - v / (r : ℝ) ^ 2)) =
      (∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r * ((⌊(t + v) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ))) -
      (∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2) * v := by
    have h1 : ∀ r ∈ Finset.Icc 1 R_cut,
        sf4Mu r * ((⌊(t + v) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - v / (r : ℝ) ^ 2) =
        sf4Mu r * ((⌊(t + v) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ)) -
        (sf4Mu r / (r : ℝ) ^ 2) * v := fun r _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsub_sum]
  ring

/-- Helper: SF3 step-variance bound `V_step ≤ (3/2) ε₃ X₀ √h` on `[X₀/2, (3/2) X₀]`. -/
private lemma sf4_head_V_step_le {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    {c₃ d₃ ε₃ h_sf3 h Y : ℝ} (hc₃ : 0 < c₃) (hd₃ : 1 ≤ d₃)
    (hd₃_2da : 2 * (d : ℝ) / (a : ℝ) ≤ d₃) (hd₃_ad : (a : ℝ) / (d : ℝ) ≤ d₃)
    (hh_sf3 : h_sf3 ≤ h) (hh1 : 1 ≤ h) (hY_lo : h ^ (5 / 2 : ℝ) ≤ Y) (hY_hi : Y ≤ h ^ (9 / 2 : ℝ))
    (hSF3 : ∀ h' Y' : ℝ, h_sf3 ≤ h' → h' ^ (5 / 2 : ℝ) / d₃ ≤ Y' → Y' ≤ d₃ * h' ^ (9 / 2 : ℝ) →
      let u := c₃ * h'
      let R := h' ^ (51 / 50 : ℝ)
      let B := h' ^ (27 / 20 : ℝ)
      let D := fun x =>
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2) - 6 * u / Real.pi ^ 2 -
        (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, (ArithmeticFunction.moebius r : ℝ) *
          ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2))
      let I := Set.Icc Y' (2 * Y')
      |∫ x in I,
        (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, (ArithmeticFunction.moebius r : ℝ) *
          ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)) *
        ((∑ r ∈ Finset.Icc 1 ⌊Real.sqrt B⌋₊, (ArithmeticFunction.moebius r : ℝ) *
          ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)) -
         (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, (ArithmeticFunction.moebius r : ℝ) *
          ((⌊(x + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)))| +
      ∫ x in I, ((D x) ^ 2 + (D (x - u)) ^ 2) ≤ ε₃ * Y' * Real.sqrt h')
    {B : ℝ} (hB1 : 1 ≤ B)
    (hb_bd : ∀ n : ℕ, |(sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 ⌊h ^ (51 / 100 : ℝ)⌋₊, if r ^ 2 ∣ n then sf4Mu r else 0| ≤ B)
    (hα_bd : |6 / Real.pi ^ 2 - ∑ r ∈ Finset.Icc 1 ⌊h ^ (51 / 100 : ℝ)⌋₊, sf4Mu r / (r : ℝ) ^ 2| ≤ B) :
    let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
    let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
    let α_h : ℝ := 6 / Real.pi ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2
    let X₀ : ℝ := (a : ℝ) * Y / (d : ℝ)
    (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
      (sf4CenterSum b_h α_h (t + c₃ * h) - sf4CenterSum b_h α_h t) ^ 2) ≤
      (3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h := by
  intro R_cut b_h α_h X₀
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith only [hh1]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hX₀pos : 0 < X₀ := by unfold X₀; positivity
  have hvpos : 0 < c₃ * h := by positivity
  have hRcut_eq : R_cut = ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊ := by
    unfold R_cut; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh0.le]; norm_num
  let Dfn : ℝ → ℝ := fun t => sf4CenterSum b_h α_h (t + c₃ * h) - sf4CenterSum b_h α_h t
  have hD_int : ∀ L0 R0 : ℝ, 0 ≤ L0 → L0 ≤ R0 → IntegrableOn (fun t => (Dfn t) ^ 2) (Set.Icc L0 R0) := by
    intro L0 R0 hL0 _
    have hm : Measurable (fun t => (Dfn t) ^ 2) :=
      (((sf4CenterSum_measurable b_h α_h).comp (measurable_id.add_const (c₃ * h))).sub
        (sf4CenterSum_measurable b_h α_h)).pow_const 2
    refine (integrableOn_const (C := (2 * B * (c₃ * h + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsub := sf4CenterSum_sub_abs_le (by linarith only [hB1]) hb_bd hα_bd (s := t) (t := t + c₃ * h)
      (by linarith only [hL0, ht.1]) (by linarith only [hL0, ht.1, hvpos])
    have hdiff : |(t + c₃ * h) - t| = c₃ * h := by rw [add_sub_cancel_left, abs_of_pos hvpos]
    rw [hdiff] at hsub
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rwa [sq_abs] at hsq
  have hSF3_one : ∀ Z' : ℝ, h ^ (5 / 2 : ℝ) / d₃ ≤ Z' → Z' ≤ d₃ * h ^ (9 / 2 : ℝ) →
      (∫ t in Set.Icc Z' (2 * Z'), (Dfn t) ^ 2) ≤ ε₃ * Z' * Real.sqrt h := by
    intro Z' hZ'_lo hZ'_hi
    have hZ'0 : 0 < Z' := lt_of_lt_of_le (by positivity) hZ'_lo
    have hcall := hSF3 h Z' hh_sf3 hZ'_lo hZ'_hi
    have hD_eq : ∀ t ∈ Set.Icc Z' (2 * Z'),
        Dfn t = (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + c₃ * h⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2) -
          6 * (c₃ * h) / Real.pi ^ 2 -
          ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
            ((⌊(t + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2) := by
      intro t ht
      unfold Dfn
      rw [sf4_head_centerSum_sub_eq R_cut t (c₃ * h) (by linarith only [hZ'0, ht.1]) hvpos.le, hRcut_eq]
      rfl
    have hD_le_pair : (∫ t in Set.Icc Z' (2 * Z'), (Dfn t) ^ 2) ≤
        ∫ t in Set.Icc Z' (2 * Z'),
          (((∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + c₃ * h⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2) -
            6 * (c₃ * h) / Real.pi ^ 2 -
            ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
              ((⌊(t + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2)) ^ 2 +
           ((∑ n ∈ Finset.Ioc ⌊t - c₃ * h⌋₊ ⌊t - c₃ * h + c₃ * h⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2) -
            6 * (c₃ * h) / Real.pi ^ 2 -
            ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
              ((⌊(t - c₃ * h + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊(t - c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2)) ^ 2) := by
      let Dorig : ℝ → ℝ := fun t =>
        (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + c₃ * h⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2) -
        6 * (c₃ * h) / Real.pi ^ 2 -
        ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
          ((⌊(t + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2)
      have hDorig_int : IntegrableOn (fun t => (Dorig t) ^ 2) (Set.Icc Z' (2 * Z')) := by
        refine (hD_int Z' (2 * Z') hZ'0.le (by linarith only [hZ'0])).congr_fun (fun t ht => ?_) measurableSet_Icc
        dsimp only; rw [hD_eq t ht]
      have hDshift_int : IntegrableOn (fun t => (Dorig (t - c₃ * h)) ^ 2) (Set.Icc Z' (2 * Z')) := by
        have hm1 : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t + c₃ * h⌋₊, (sf4Mu n) ^ 2) :=
          (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
            (Nat.measurable_floor.comp (measurable_id.add_const _))
        have hm2 : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) :=
          (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
            Nat.measurable_floor
        have hDorig_meas : Measurable Dorig := by
          have heq : Dorig = fun t => ((∑ n ∈ Finset.Ioc 0 ⌊t + c₃ * h⌋₊, (sf4Mu n) ^ 2) -
              (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2)) - 6 * (c₃ * h) / Real.pi ^ 2 -
              ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, sf4Mu r *
                ((⌊(t + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2) := by
            ext t; unfold Dorig sf4Mu
            have hfl : ⌊t⌋₊ ≤ ⌊t + c₃ * h⌋₊ := Nat.floor_mono (by linarith only [hvpos])
            have hsum := Finset.sum_Ioc_consecutive (fun n => (ArithmeticFunction.moebius n : ℝ) ^ 2)
              (Nat.zero_le ⌊t⌋₊) hfl
            linarith only [hsum]
          rw [heq]
          exact ((hm1.sub hm2).sub measurable_const).sub (sf4_SF2_sum_measurable (h ^ (51 / 50 : ℝ)) (c₃ * h))
        refine (integrableOn_const (C := (c₃ * h + 1 + 6 * (c₃ * h) / Real.pi ^ 2 + (⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊ : ℝ)) ^ 2)
          (hs := measure_Icc_lt_top.ne)).mono' ((hDorig_meas.comp (measurable_id.sub_const _)).pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hbd : ∀ s : ℝ, |Dorig s| ≤ c₃ * h + 1 + 6 * (c₃ * h) / Real.pi ^ 2 + (⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊ : ℝ) := by
          intro s
          have hQ : |∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + c₃ * h⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2| ≤ c₃ * h + 1 := by
            rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            calc _ ≤ ∑ _n ∈ Finset.Ioc ⌊s⌋₊ ⌊s + c₃ * h⌋₊, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
                  have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2
                  rwa [sq_abs, one_pow] at this)
              _ = ((Finset.Ioc ⌊s⌋₊ ⌊s + c₃ * h⌋₊).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ c₃ * h + 1 := by
                  have hfl : ⌊s⌋₊ ≤ ⌊s + c₃ * h⌋₊ := Nat.floor_mono (by linarith only [hvpos])
                  rw [Nat.card_Ioc, Nat.cast_sub hfl]
                  by_cases hs : 0 ≤ s + c₃ * h
                  · linarith only [Nat.floor_le hs, Nat.lt_floor_add_one s]
                  · push Not at hs
                    rw [Nat.floor_of_nonpos hs.le, Nat.floor_of_nonpos (by linarith only [hs, hvpos])]
                    simp; positivity
          have hS := sf4_SF2_sum_abs_le (h ^ (51 / 50 : ℝ)) (c₃ * h) s
          have habs_m : |6 * (c₃ * h) / Real.pi ^ 2| = 6 * (c₃ * h) / Real.pi ^ 2 := abs_of_nonneg (by positivity)
          exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hQ habs_m.le)) hS)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbd (t - c₃ * h)) 2
        rwa [sq_abs] at hsq
      have hDpair_int : IntegrableOn (fun t => (Dorig t) ^ 2 + (Dorig (t - c₃ * h)) ^ 2) (Set.Icc Z' (2 * Z')) :=
        hDorig_int.add hDshift_int
      refine MeasureTheory.setIntegral_mono_on (hD_int Z' (2 * Z') hZ'0.le (by linarith only [hZ'0]))
        hDpair_int measurableSet_Icc (fun t ht => ?_)
      rw [hD_eq t ht]
      linarith only [sq_nonneg (Dorig (t - c₃ * h))]
    linarith only [hD_le_pair, hcall, abs_nonneg (∫ x in Set.Icc Z' (2 * Z'),
      (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
        ((⌊(x + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2)) *
      ((∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (27 / 20 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
        ((⌊(x + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2)) -
       (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, (ArithmeticFunction.moebius r : ℝ) *
        ((⌊(x + c₃ * h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - c₃ * h / (r : ℝ) ^ 2))))]
  have hX2_lo : h ^ (5 / 2 : ℝ) / d₃ ≤ X₀ / 2 := by
    unfold X₀
    calc h ^ (5 / 2 : ℝ) / d₃ ≤ h ^ (5 / 2 : ℝ) / (2 * (d : ℝ) / (a : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd₃_2da
      _ = (a : ℝ) * h ^ (5 / 2 : ℝ) / (d : ℝ) / 2 := by field_simp [ha0.ne', hd0.ne']
      _ ≤ (a : ℝ) * Y / (d : ℝ) / 2 := by gcongr
  have hX2_hi : X₀ / 2 ≤ d₃ * h ^ (9 / 2 : ℝ) := by
    unfold X₀
    calc (a : ℝ) * Y / (d : ℝ) / 2 ≤ (a : ℝ) * Y / (d : ℝ) := by linarith only [show 0 ≤ (a : ℝ) * Y / (d : ℝ) by positivity]
      _ = ((a : ℝ) / (d : ℝ)) * Y := by ring
      _ ≤ d₃ * h ^ (9 / 2 : ℝ) := mul_le_mul hd₃_ad hY_hi hY0.le (by linarith only [hd₃])
  have hX_lo : h ^ (5 / 2 : ℝ) / d₃ ≤ X₀ := hX2_lo.trans (by linarith only [hX₀pos])
  have hX_hi : X₀ ≤ d₃ * h ^ (9 / 2 : ℝ) := by
    unfold X₀
    calc (a : ℝ) * Y / (d : ℝ) = ((a : ℝ) / (d : ℝ)) * Y := by ring
      _ ≤ d₃ * h ^ (9 / 2 : ℝ) := mul_le_mul hd₃_ad hY_hi hY0.le (by linarith only [hd₃])
  have h1 := hSF3_one (X₀ / 2) hX2_lo hX2_hi
  have h2 := hSF3_one X₀ hX_lo hX_hi
  rw [show 2 * (X₀ / 2) = X₀ by ring] at h1
  have hsplit : (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (Dfn t) ^ 2) ≤
      (∫ t in Set.Icc (X₀ / 2) X₀, (Dfn t) ^ 2) + (∫ t in Set.Icc X₀ (2 * X₀), (Dfn t) ^ 2) := by
    have hsub1 : (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (Dfn t) ^ 2) ≤
        ∫ t in Set.Icc (X₀ / 2) (2 * X₀), (Dfn t) ^ 2 :=
      MeasureTheory.setIntegral_mono_set (hD_int (X₀ / 2) (2 * X₀) (by linarith only [hX₀pos]) (by linarith only [hX₀pos]))
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos])))
    have hadj : (∫ t in Set.Icc (X₀ / 2) (2 * X₀), (Dfn t) ^ 2) =
        (∫ t in Set.Icc (X₀ / 2) X₀, (Dfn t) ^ 2) + (∫ t in Set.Icc X₀ (2 * X₀), (Dfn t) ^ 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith only [hX₀pos]),
        ← intervalIntegral.integral_of_le (by linarith only [hX₀pos]),
        ← intervalIntegral.integral_of_le (by linarith only [hX₀pos])]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hX₀pos])).mpr
          (hD_int (X₀ / 2) X₀ (by linarith only [hX₀pos]) (by linarith only [hX₀pos])))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hX₀pos])).mpr
          (hD_int X₀ (2 * X₀) (by linarith only [hX₀pos]) (by linarith only [hX₀pos])))).symm
    linarith only [hsub1, hadj]
  linarith only [hsplit, h1, h2]

/-- Helper: remainder-step variance bound `V_rem` on `[X₀/2, (3/2) X₀]` for `0 ≤ r ≤ v_step`. -/
private lemma sf4_head_V_rem_le {C_sq Z₀ C_sf2 h X₀ v_step : ℝ}
    (hCsq : 0 < C_sq) (hCsf2 : 0 < C_sf2)
    (hsq : ∀ Z u : ℝ, Z₀ ≤ Z → 0 ≤ u → u ≤ Z ^ (41 / 100 : ℝ) →
      ∫ x in Set.Icc (Z / 2) (2 * Z),
        ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2 ≤
        C_sq * Z * (Real.sqrt u + Z ^ (1 / 100 : ℝ)))
    (hsf2 : ∀ R u x Δ : ℝ, 1 ≤ R → 0 ≤ u → 0 ≤ Δ →
      ∫ y in Set.Icc x (x + Δ),
        (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, sf4Mu r *
          ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)) ^ 2 ≤
        C_sf2 * (Δ + R ^ 2) * (Real.sqrt u + 1))
    (hh1 : 1 ≤ h) (hX₀pos : 0 < X₀) (hX₀_ge_Z₀ : Z₀ ≤ X₀)
    (hv_le_X41 : v_step ≤ X₀ ^ (41 / 100 : ℝ)) (hR2_le_X₀ : (h ^ (51 / 50 : ℝ)) ^ 2 ≤ X₀) :
    let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
    let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
    let α_h : ℝ := 6 / Real.pi ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2
    ∀ r : ℝ, 0 ≤ r → r ≤ v_step →
      (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t) ^ 2) ≤
        2 * C_sq * X₀ * (Real.sqrt v_step + X₀ ^ (1 / 100 : ℝ)) +
        5 * C_sf2 * X₀ * (Real.sqrt v_step + 1) := by
  intro R_cut b_h α_h r hr0 hr_le
  have hh0 : 0 < h := by linarith only [hh1]
  have hRcut_eq : R_cut = ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊ := by
    unfold R_cut; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh0.le]; norm_num
  let fQ : ℝ → ℝ := fun t => (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2
  let fS : ℝ → ℝ := fun t => ∑ r' ∈ Finset.Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊,
    sf4Mu r' * ((⌊(t + r) / (r' : ℝ) ^ 2⌋ : ℝ) - (⌊t / (r' : ℝ) ^ 2⌋ : ℝ) - r / (r' : ℝ) ^ 2)
  have hpt : ∀ t ∈ Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
      (sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t) ^ 2 ≤ 2 * (fQ t) ^ 2 + 2 * (fS t) ^ 2 := by
    intro t ht
    have heq' : sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t = fQ t - fS t := by
      have heq := sf4_head_centerSum_sub_eq R_cut t r (by linarith only [ht.1, hX₀pos]) hr0
      simpa only [fQ, fS, b_h, α_h, ← hRcut_eq] using heq
    rw [heq']
    nlinarith only [sq_nonneg (fQ t + fS t)]
  have hfQ_int : IntegrableOn (fun t => (fQ t) ^ 2) (Set.Icc (X₀ / 2) (2 * X₀)) := by
    have hm1 : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t + r⌋₊, (sf4Mu n) ^ 2) :=
      (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
        (Nat.measurable_floor.comp (measurable_id.add_const r))
    have hm2 : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) :=
      (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
        Nat.measurable_floor
    have heq : fQ = fun t => (∑ n ∈ Finset.Ioc 0 ⌊t + r⌋₊, (sf4Mu n) ^ 2) -
        (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2 := by
      ext t; unfold fQ
      have hfl : ⌊t⌋₊ ≤ ⌊t + r⌋₊ := Nat.floor_mono (by linarith only [hr0])
      have hsum := Finset.sum_Ioc_consecutive (fun n => (sf4Mu n) ^ 2) (Nat.zero_le ⌊t⌋₊) hfl
      linarith only [hsum]
    have hm_fQ : Measurable fQ := by rw [heq]; exact (hm1.sub hm2).sub measurable_const
    refine (integrableOn_const (C := (r + 1 + 6 * r / Real.pi ^ 2) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (hm_fQ.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hQ_le : |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2| ≤ r + 1 := by
      rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      calc _ ≤ ∑ _n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
            have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2; rwa [sq_abs, one_pow] at this)
        _ = ((Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ r + 1 := by
            have hfl : ⌊t⌋₊ ≤ ⌊t + r⌋₊ := Nat.floor_mono (by linarith only [hr0])
            rw [Nat.card_Ioc, Nat.cast_sub hfl]
            linarith only [Nat.floor_le (by linarith only [ht.1, hX₀pos, hr0] : 0 ≤ t + r), Nat.lt_floor_add_one t]
    have habs_m : |6 * r / Real.pi ^ 2| = 6 * r / Real.pi ^ 2 := abs_of_nonneg (by positivity)
    have habs : |fQ t| ≤ r + 1 + 6 * r / Real.pi ^ 2 :=
      (abs_sub _ _).trans (add_le_add hQ_le habs_m.le)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  have hfS_int : IntegrableOn (fun t => (fS t) ^ 2) (Set.Icc (X₀ / 2) (2 * X₀)) := by
    refine (integrableOn_const (C := (⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊ : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      ((sf4_SF2_sum_measurable (h ^ (51 / 50 : ℝ)) r).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (sf4_SF2_sum_abs_le (h ^ (51 / 50 : ℝ)) r t) 2
    rwa [sq_abs] at hsq
  have hlhs_int : IntegrableOn (fun t => (sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t) ^ 2)
      (Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀)) := by
    have hm : Measurable (fun t => (sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t) ^ 2) :=
      (((sf4CenterSum_measurable b_h α_h).comp (measurable_id.add_const r)).sub
        (sf4CenterSum_measurable b_h α_h)).pow_const 2
    refine (((hfQ_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos]))).const_mul 2).add
      ((hfS_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos]))).const_mul 2)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact hpt t ht
  have hsub_Icc : Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀) ⊆ Set.Icc (X₀ / 2) (2 * X₀) :=
    Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos])
  have hQ_bd : (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (fQ t) ^ 2) ≤
      C_sq * X₀ * (Real.sqrt v_step + X₀ ^ (1 / 100 : ℝ)) := by
    have h1 := MeasureTheory.setIntegral_mono_set hfQ_int
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub_Icc)
    have h2 := hsq X₀ r hX₀_ge_Z₀ hr0 (hr_le.trans hv_le_X41)
    have hsr : Real.sqrt r ≤ Real.sqrt v_step := Real.sqrt_le_sqrt hr_le
    calc _ ≤ ∫ t in Set.Icc (X₀ / 2) (2 * X₀), (fQ t) ^ 2 := h1
      _ ≤ C_sq * X₀ * (Real.sqrt r + X₀ ^ (1 / 100 : ℝ)) := h2
      _ ≤ C_sq * X₀ * (Real.sqrt v_step + X₀ ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsr le_rfl) (by positivity)
  have hS_bd : (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (fS t) ^ 2) ≤
      (5 / 2 : ℝ) * C_sf2 * X₀ * (Real.sqrt v_step + 1) := by
    have h1 := MeasureTheory.setIntegral_mono_set hfS_int
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub_Icc)
    have h2 := hsf2 (h ^ (51 / 50 : ℝ)) r (X₀ / 2) ((3 / 2 : ℝ) * X₀)
      (Real.one_le_rpow hh1 (by norm_num)) hr0 (by positivity)
    rw [show X₀ / 2 + (3 / 2 : ℝ) * X₀ = 2 * X₀ by ring] at h2
    have hsr : Real.sqrt r ≤ Real.sqrt v_step := Real.sqrt_le_sqrt hr_le
    calc _ ≤ ∫ t in Set.Icc (X₀ / 2) (2 * X₀), (fS t) ^ 2 := h1
      _ ≤ C_sf2 * ((3 / 2 : ℝ) * X₀ + (h ^ (51 / 50 : ℝ)) ^ 2) * (Real.sqrt r + 1) := h2
      _ ≤ C_sf2 * ((3 / 2 : ℝ) * X₀ + X₀) * (Real.sqrt v_step + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hR2_le_X₀]) hCsf2.le)
            (add_le_add hsr le_rfl) (by positivity) (by positivity)
      _ = (5 / 2 : ℝ) * C_sf2 * X₀ * (Real.sqrt v_step + 1) := by ring
  have hQS_int : IntegrableOn (fun t => 2 * (fQ t) ^ 2 + 2 * (fS t) ^ 2) (Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀)) :=
    ((hfQ_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos]))).const_mul 2).add
      ((hfS_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos]))).const_mul 2)
  calc (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
          (sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t) ^ 2)
      ≤ ∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (2 * (fQ t) ^ 2 + 2 * (fS t) ^ 2) :=
        MeasureTheory.setIntegral_mono_on hlhs_int hQS_int measurableSet_Icc hpt
    _ = 2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (fQ t) ^ 2) +
        2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (fS t) ^ 2) := by
        rw [MeasureTheory.integral_add
          ((hfQ_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos]))).const_mul 2)
          ((hfS_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos]))).const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * C_sq * X₀ * (Real.sqrt v_step + X₀ ^ (1 / 100 : ℝ)) +
        5 * C_sf2 * X₀ * (Real.sqrt v_step + 1) := by linarith only [hQ_bd, hS_bd]

/-- Helper: algebraic combination of the 5 terms in `sf4_head_residual_L2` into `≤ ε * √h`. -/
private lemma sf4_head_combine_5 {a d G : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hG1 : 1 ≤ G)
    {ε C_ab C_sq C_sf2 K_aux h Y : ℝ}
    (hε : 0 < ε) (hCab : 0 < C_ab) (hCsq : 0 < C_sq) (hCsf2 : 0 < C_sf2) (hKaux_pos : 0 < K_aux)
    (hK1 : 16 * C_ab * Real.pi * C_sq * (a : ℝ) ^ (1 / 100 : ℝ) ≤ K_aux)
    (hK2 : 40 * C_ab * Real.pi * C_sf2 ≤ K_aux)
    (hK3 : 64 * C_ab * Real.pi * ((a : ℝ) + 1) ^ 2 ≤ K_aux)
    (hK4 : 64 * C_ab * ((a : ℝ) + 1) ^ 2 ≤ K_aux)
    (hG_small : C_ab * Real.pi * 2 * (2 * C_sq + 5 * C_sf2) * Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ))) ≤ ε / 4)
    (hh1 : 1 ≤ h) (hhKaux_1 : (16 * K_aux / ε) ^ (4 : ℕ) + 1 ≤ h)
    (hY_lo : h ^ (5 / 2 : ℝ) ≤ Y) (hY_hi : Y ≤ h ^ (9 / 2 : ℝ)) :
    let X₀ : ℝ := (a : ℝ) * Y / (d : ℝ)
    let u₀ : ℝ := (a : ℝ) * h / (d : ℝ)
    let v_step : ℝ := ((a : ℝ) / ((d : ℝ) * (G : ℝ))) * h
    let M_w : ℝ := Real.sqrt h
    let B : ℝ := (⌊h ^ (51 / 100 : ℝ)⌋₊ : ℝ) + 2
    let ε₃ : ℝ := ε / (4 * (3 * C_ab * Real.pi * (G : ℝ) ^ 2 + 1))
    let V_rem : ℝ := 2 * C_sq * X₀ * (Real.sqrt v_step + X₀ ^ (1 / 100 : ℝ)) +
      5 * C_sf2 * X₀ * (Real.sqrt v_step + 1)
    C_ab * ((Real.pi / X₀) * (2 * (u₀ / v_step) ^ 2 * ((3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h) + 2 * V_rem +
      (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) + B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) ≤
      ε * Real.sqrt h := by
  intro X₀ u₀ v_step M_w B ε₃ V_rem
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hG0 : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hh0 : 0 < h := by linarith only [hh1]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hX₀pos : 0 < X₀ := by unfold X₀; positivity
  have hu₀pos : 0 < u₀ := by unfold u₀; positivity
  have hB1 : 1 ≤ B := by unfold B; linarith only [Nat.cast_nonneg (α := ℝ) ⌊h ^ (51 / 100 : ℝ)⌋₊]
  have huv : u₀ / v_step = (G : ℝ) := by unfold u₀ v_step; field_simp [ha0.ne', hd0.ne', hh0.ne', hG0.ne']
  rw [huv]
  have hp1 : C_ab * (Real.pi / X₀) * (2 * (G : ℝ) ^ 2 * ((3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h)) ≤ (ε / 4) * Real.sqrt h := by
    have heq : C_ab * (Real.pi / X₀) * (2 * (G : ℝ) ^ 2 * ((3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h)) =
        (3 * C_ab * Real.pi * (G : ℝ) ^ 2 * ε₃) * Real.sqrt h := by field_simp [hX₀pos.ne']
    rw [heq]
    have hcoef : 3 * C_ab * Real.pi * (G : ℝ) ^ 2 * ε₃ ≤ ε / 4 := by
      unfold ε₃
      have hden : 0 < 3 * C_ab * Real.pi * (G : ℝ) ^ 2 + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [hε, hden]
    exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg h)
  have hp2 : C_ab * (Real.pi / X₀) * (2 * ((2 * C_sq + 5 * C_sf2) * X₀ * Real.sqrt v_step)) ≤ (ε / 4) * Real.sqrt h := by
    have hsqrt_v : Real.sqrt v_step = Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ))) * Real.sqrt h := by
      unfold v_step; exact Real.sqrt_mul (by positivity) h
    have heq : C_ab * (Real.pi / X₀) * (2 * ((2 * C_sq + 5 * C_sf2) * X₀ * Real.sqrt v_step)) =
        (C_ab * Real.pi * 2 * (2 * C_sq + 5 * C_sf2) * Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ)))) * Real.sqrt h := by
      rw [hsqrt_v]; field_simp [hX₀pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hG_small (Real.sqrt_nonneg h)
  have hK_small : K_aux ≤ (ε / 16) * h ^ (1 / 4 : ℝ) := by
    have h1 : (16 * K_aux / ε) ^ (4 : ℕ) ≤ h := by linarith only [hhKaux_1]
    have h2 : 16 * K_aux / ε ≤ h ^ (1 / 4 : ℝ) := by
      calc 16 * K_aux / ε = ((16 * K_aux / ε) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ h ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 := (div_le_iff₀ hε).mp h2
    linarith only [h3]
  have hh14_le_sqrt : h ^ (1 / 4 : ℝ) ≤ Real.sqrt h := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have hp3 : C_ab * (Real.pi / X₀) * (2 * (2 * C_sq * X₀ * X₀ ^ (1 / 100 : ℝ) + 5 * C_sf2 * X₀ * 1)) ≤ (ε / 8) * Real.sqrt h := by
    have hX100 : X₀ ^ (1 / 100 : ℝ) ≤ (a : ℝ) ^ (1 / 100 : ℝ) * h ^ (1 / 4 : ℝ) := by
      have hX_hi : X₀ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) := by
        unfold X₀
        calc (a : ℝ) * Y / (d : ℝ) ≤ (a : ℝ) * Y := div_le_self (by positivity) (by exact_mod_cast hd)
          _ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) := mul_le_mul_of_nonneg_left hY_hi ha0.le
      calc X₀ ^ (1 / 100 : ℝ) ≤ ((a : ℝ) * h ^ (9 / 2 : ℝ)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow hX₀pos.le hX_hi (by norm_num)
        _ = (a : ℝ) ^ (1 / 100 : ℝ) * (h ^ (9 / 2 : ℝ)) ^ (1 / 100 : ℝ) := Real.mul_rpow ha0.le (by positivity)
        _ = (a : ℝ) ^ (1 / 100 : ℝ) * h ^ (9 / 200 : ℝ) := by rw [← Real.rpow_mul hh0.le]; norm_num
        _ ≤ (a : ℝ) ^ (1 / 100 : ℝ) * h ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity)
    have hterm1 : C_ab * (Real.pi / X₀) * (4 * C_sq * X₀ * X₀ ^ (1 / 100 : ℝ)) ≤ (ε / 16) * Real.sqrt h := by
      have heq : C_ab * (Real.pi / X₀) * (4 * C_sq * X₀ * X₀ ^ (1 / 100 : ℝ)) =
          4 * C_ab * Real.pi * C_sq * X₀ ^ (1 / 100 : ℝ) := by field_simp [hX₀pos.ne']
      rw [heq]
      have hprod : h ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) = Real.sqrt h := by
        rw [← Real.rpow_add hh0, Real.sqrt_eq_rpow]; norm_num
      calc 4 * C_ab * Real.pi * C_sq * X₀ ^ (1 / 100 : ℝ)
          ≤ 4 * C_ab * Real.pi * C_sq * ((a : ℝ) ^ (1 / 100 : ℝ) * h ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hX100 (by positivity)
        _ ≤ K_aux * h ^ (1 / 4 : ℝ) := by
            have hle : 4 * C_ab * Real.pi * C_sq * (a : ℝ) ^ (1 / 100 : ℝ) ≤ K_aux := by
              have hnn : 0 ≤ C_ab * Real.pi * C_sq * (a : ℝ) ^ (1 / 100 : ℝ) := by positivity
              linarith only [hK1, hnn]
            exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hle (by positivity))
        _ ≤ ((ε / 16) * h ^ (1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hK_small (by positivity)
        _ = (ε / 16) * Real.sqrt h := by rw [mul_assoc, hprod]
    have hterm2 : C_ab * (Real.pi / X₀) * (10 * C_sf2 * X₀) ≤ (ε / 16) * Real.sqrt h := by
      have heq : C_ab * (Real.pi / X₀) * (10 * C_sf2 * X₀) = 10 * C_ab * Real.pi * C_sf2 := by
        field_simp [hX₀pos.ne']
      rw [heq]
      have h1 : 10 * C_ab * Real.pi * C_sf2 ≤ K_aux := by
        have hnn : 0 ≤ C_ab * Real.pi * C_sf2 := by positivity
        linarith only [hK2, hnn]
      exact h1.trans (hK_small.trans (mul_le_mul_of_nonneg_left hh14_le_sqrt (by positivity)))
    linarith only [hterm1, hterm2,
      show C_ab * (Real.pi / X₀) * (2 * (2 * C_sq * X₀ * X₀ ^ (1 / 100 : ℝ) + 5 * C_sf2 * X₀ * 1)) =
        C_ab * (Real.pi / X₀) * (4 * C_sq * X₀ * X₀ ^ (1 / 100 : ℝ)) +
        C_ab * (Real.pi / X₀) * (10 * C_sf2 * X₀) by ring]
  have hB_le : B ≤ 3 * h := by
    unfold B
    have h1 : (⌊h ^ (51 / 100 : ℝ)⌋₊ : ℝ) ≤ h ^ (51 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h2 : h ^ (51 / 100 : ℝ) ≤ h := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (51 / 100 : ℝ) ≤ 1)
    linarith only [h1, h2, hh1]
  have hu0_le : u₀ ≤ (a : ℝ) * h := div_le_self (by positivity) (by exact_mod_cast hd)
  have hp4 : C_ab * (Real.pi / X₀) * ((1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) ≤ (ε / 8) * Real.sqrt h := by
    have hMw18 : M_w ^ 18 = h ^ (9 : ℕ) := by
      unfold M_w; rw [show (18 : ℕ) = 2 * 9 by norm_num, pow_mul, Real.sq_sqrt hh0.le]
    have hnum : (2 * B * (u₀ + 1)) ^ 2 ≤ 36 * ((a : ℝ) + 1) ^ 2 * h ^ (4 : ℕ) := by
      have h1 : 2 * B * (u₀ + 1) ≤ (6 * ((a : ℝ) + 1)) * h ^ (2 : ℕ) := by
        have h2 : u₀ + 1 ≤ ((a : ℝ) + 1) * h := by nlinarith only [hu0_le, hh1]
        calc 2 * B * (u₀ + 1) ≤ 2 * (3 * h) * (((a : ℝ) + 1) * h) :=
              mul_le_mul (by linarith only [hB_le]) h2 (by positivity) (by positivity)
          _ = 6 * ((a : ℝ) + 1) * h ^ (2 : ℕ) := by ring
      calc (2 * B * (u₀ + 1)) ^ 2 ≤ (6 * ((a : ℝ) + 1) * h ^ (2 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 36 * ((a : ℝ) + 1) ^ 2 * h ^ (4 : ℕ) := by ring
    have heq : C_ab * (Real.pi / X₀) * ((1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) =
        (1 / 3 : ℝ) * C_ab * Real.pi * ((2 * B * (u₀ + 1)) ^ 2 / h ^ (9 : ℕ)) := by
      rw [hMw18]; field_simp [hX₀pos.ne', (pow_pos hh0 9).ne']
    rw [heq]
    have hpow49 : h ^ (4 : ℕ) / h ^ (9 : ℕ) ≤ 1 :=
      div_le_one_of_le₀ (pow_le_pow_right₀ hh1 (by norm_num)) (by positivity)
    calc (1 / 3 : ℝ) * C_ab * Real.pi * ((2 * B * (u₀ + 1)) ^ 2 / h ^ (9 : ℕ))
        ≤ (1 / 3 : ℝ) * C_ab * Real.pi * (36 * ((a : ℝ) + 1) ^ 2 * (h ^ (4 : ℕ) / h ^ (9 : ℕ))) := by
          have hq : (2 * B * (u₀ + 1)) ^ 2 / h ^ (9 : ℕ) ≤ 36 * ((a : ℝ) + 1) ^ 2 * (h ^ (4 : ℕ) / h ^ (9 : ℕ)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum (by positivity)
          exact mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ 12 * C_ab * Real.pi * ((a : ℝ) + 1) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hpow49 (show 0 ≤ 12 * C_ab * Real.pi * ((a : ℝ) + 1) ^ 2 by positivity)
          linarith only [h1, show (1 / 3 : ℝ) * C_ab * Real.pi * (36 * ((a : ℝ) + 1) ^ 2 * (h ^ (4 : ℕ) / h ^ (9 : ℕ))) =
            12 * C_ab * Real.pi * ((a : ℝ) + 1) ^ 2 * (h ^ (4 : ℕ) / h ^ (9 : ℕ)) by ring]
      _ ≤ K_aux := by
          have hnn : 0 ≤ C_ab * Real.pi * ((a : ℝ) + 1) ^ 2 := by positivity
          linarith only [hK3, hnn]
      _ ≤ (ε / 16) * Real.sqrt h := hK_small.trans (mul_le_mul_of_nonneg_left hh14_le_sqrt (by positivity))
      _ ≤ (ε / 8) * Real.sqrt h := by nlinarith only [hε, Real.sqrt_nonneg h]
  have hp5 : C_ab * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) ≤ (ε / 8) * Real.sqrt h := by
    have hX_hi : X₀ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) :=
      (div_le_self (by positivity) (by exact_mod_cast hd)).trans (mul_le_mul_of_nonneg_left hY_hi ha0.le)
    have hXu : X₀ + u₀ ≤ 2 * (a : ℝ) * h ^ (9 / 2 : ℝ) := by
      have hu_hi : u₀ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) :=
        hu0_le.trans (mul_le_mul_of_nonneg_left (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (1 : ℝ) ≤ 9 / 2)) ha0.le)
      linarith only [hX_hi, hu_hi]
    have huX : u₀ / X₀ ≤ h ^ (-(3 / 2 : ℝ)) := by
      have heq : u₀ / X₀ = h / Y := by unfold u₀ X₀; field_simp [ha0.ne', hd0.ne', hY0.ne']
      rw [heq, div_le_iff₀ hY0]
      calc h = h ^ (-(3 / 2 : ℝ)) * h ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_add hh0]; norm_num
        _ ≤ h ^ (-(3 / 2 : ℝ)) * Y := mul_le_mul_of_nonneg_left hY_lo (by positivity)
    have hB2 : B ^ 2 ≤ 9 * h ^ (2 : ℕ) := by
      calc B ^ 2 ≤ (3 * h) ^ 2 := pow_le_pow_left₀ (by linarith only [hB1]) hB_le 2
        _ = 9 * h ^ (2 : ℕ) := by ring
    have hXu2 : (X₀ + u₀) ^ 2 ≤ 4 * (a : ℝ) ^ 2 * h ^ (9 : ℕ) := by
      calc (X₀ + u₀) ^ 2 ≤ (2 * (a : ℝ) * h ^ (9 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hXu 2
        _ = 4 * (a : ℝ) ^ 2 * (h ^ (9 / 2 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 4 * (a : ℝ) ^ 2 * h ^ (9 : ℕ) := by
            rw [← Real.rpow_natCast (h ^ (9 / 2 : ℝ)) 2, ← Real.rpow_mul hh0.le, ← Real.rpow_natCast h 9]; norm_num
    have huX24 : (u₀ / X₀) ^ 24 ≤ (h ^ (36 : ℕ))⁻¹ := by
      calc (u₀ / X₀) ^ 24 ≤ (h ^ (-(3 / 2 : ℝ))) ^ (24 : ℕ) := pow_le_pow_left₀ (by positivity) huX 24
        _ = h ^ (-(36 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
        _ = (h ^ (36 : ℕ))⁻¹ := by rw [Real.rpow_neg hh0.le, ← Real.rpow_natCast h 36]; norm_num
    have hpow_le : h ^ (2 : ℕ) * h ^ (9 : ℕ) * (h ^ (36 : ℕ))⁻¹ ≤ 1 := by
      rw [← pow_add, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (pow_le_pow_right₀ hh1 (by norm_num)) (by positivity)
    calc C_ab * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24)
        ≤ C_ab * ((9 * h ^ (2 : ℕ)) * (4 * (a : ℝ) ^ 2 * h ^ (9 : ℕ)) * (h ^ (36 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hB2 hXu2 (sq_nonneg _) (by positivity))
            huX24 (by positivity) (by positivity)) hCab.le
      _ = 36 * C_ab * (a : ℝ) ^ 2 * (h ^ (2 : ℕ) * h ^ (9 : ℕ) * (h ^ (36 : ℕ))⁻¹) := by ring
      _ ≤ 36 * C_ab * (a : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 36 * C_ab * (a : ℝ) ^ 2 by positivity)
          linarith only [h1]
      _ ≤ K_aux := by
          have ha_sq : (a : ℝ) ^ 2 ≤ ((a : ℝ) + 1) ^ 2 := by nlinarith only [ha0]
          have hnn : 0 ≤ C_ab * ((a : ℝ) + 1) ^ 2 := by positivity
          nlinarith only [hK4, ha_sq, hnn, hCab]
      _ ≤ (ε / 16) * Real.sqrt h := hK_small.trans (mul_le_mul_of_nonneg_left hh14_le_sqrt (by positivity))
      _ ≤ (ε / 8) * Real.sqrt h := by nlinarith only [hε, Real.sqrt_nonneg h]
  have halg : C_ab * ((Real.pi / X₀) * (2 * (G : ℝ) ^ 2 * ((3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h) + 2 * V_rem +
        (1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) + B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) =
      C_ab * (Real.pi / X₀) * (2 * (G : ℝ) ^ 2 * ((3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h)) +
      C_ab * (Real.pi / X₀) * (2 * ((2 * C_sq + 5 * C_sf2) * X₀ * Real.sqrt v_step)) +
      C_ab * (Real.pi / X₀) * (2 * (2 * C_sq * X₀ * X₀ ^ (1 / 100 : ℝ) + 5 * C_sf2 * X₀ * 1)) +
      C_ab * (Real.pi / X₀) * ((1 / 3 : ℝ) * X₀ * (2 * B * (u₀ + 1)) ^ 2 / M_w ^ 18) +
      C_ab * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) := by unfold V_rem; ring
  rw [halg]
  have hsum : (ε / 4) * Real.sqrt h + (ε / 4) * Real.sqrt h + (ε / 8) * Real.sqrt h +
      (ε / 8) * Real.sqrt h + (ε / 8) * Real.sqrt h ≤ ε * Real.sqrt h := by
    have hnn : 0 ≤ ε * Real.sqrt h := by positivity
    linarith only [hnn, show (ε / 4) * Real.sqrt h + (ε / 4) * Real.sqrt h + (ε / 8) * Real.sqrt h +
      (ε / 8) * Real.sqrt h + (ε / 8) * Real.sqrt h = (7 / 8 : ℝ) * (ε * Real.sqrt h) by ring]
  linarith only [hp1, hp2, hp3, hp4, hp5, hsum]

/-- Head residual `L²` bound: for fixed `a ≥ 1, d ≥ 1, ε > 0`, the residual at level `R_cut = ⌊h^(51/100)⌋₊`
    is `≤ ε * √h` for all sufficiently large `h` and all `Y ∈ [h^(5/2), h^(9/2)]`. -/
lemma sf4_head_residual_L2 {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h Y : ℝ, h₀ ≤ h → h ^ (5 / 2 : ℝ) ≤ Y → Y ≤ h ^ (9 / 2 : ℝ) →
      let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
      let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
      IntegrableOn (fun y : ℝ => ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2)
        (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2),
        ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) ≤
        ε * Real.sqrt h := by
  obtain ⟨C_ab, hCab, hab⟩ := sf4_abel_step_L2_bound hΦ hsupp
  obtain ⟨C_sq, Z₀, hCsq, hZ₀, hsq⟩ := sf4_sqfree_var_all_u
  obtain ⟨C_sf2, hCsf2, hsf2⟩ := sf4_SF2_all_u
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- Choose grid refinement `G : ℕ` (abstracted!) so that the fractional remainder main term is `≤ (ε / 4) * √h`!
  obtain ⟨G, hG1, hG_small⟩ : ∃ G : ℕ, 1 ≤ G ∧
      C_ab * Real.pi * 2 * (2 * C_sq + 5 * C_sf2) * Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ))) ≤ ε / 4 := by
    let C_rem : ℝ := C_ab * Real.pi * 2 * (2 * C_sq + 5 * C_sf2)
    have hCrem : 0 < C_rem := by unfold C_rem; positivity
    let G : ℕ := ⌈(4 * C_rem / ε) ^ 2 * ((a : ℝ) / (d : ℝ))⌉₊ + 1
    have hG1 : 1 ≤ G := by unfold G; omega
    refine ⟨G, hG1, ?_⟩
    have h1 : (4 * C_rem / ε) ^ 2 * ((a : ℝ) / (d : ℝ)) ≤ (G : ℝ) := by
      unfold G; push_cast; linarith only [Nat.le_ceil ((4 * C_rem / ε) ^ 2 * ((a : ℝ) / (d : ℝ)))]
    have h2 : (a : ℝ) / ((d : ℝ) * (G : ℝ)) ≤ (ε / (4 * C_rem)) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : (a : ℝ) / (d : ℝ) ≤ (G : ℝ) / (4 * C_rem / ε) ^ 2 :=
        (le_div_iff₀ (show 0 < (4 * C_rem / ε) ^ 2 by positivity)).mpr (by simpa only [mul_comm] using h1)
      calc (a : ℝ) = (d : ℝ) * ((a : ℝ) / (d : ℝ)) := by field_simp [hd0.ne']
        _ ≤ (d : ℝ) * ((G : ℝ) / (4 * C_rem / ε) ^ 2) := mul_le_mul_of_nonneg_left h3 hd0.le
        _ = (ε / (4 * C_rem)) ^ 2 * ((d : ℝ) * (G : ℝ)) := by field_simp [hCrem.ne', hε.ne']
    have h3 : Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ))) ≤ ε / (4 * C_rem) := by
      calc Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ)))
          ≤ Real.sqrt ((ε / (4 * C_rem)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = ε / (4 * C_rem) := Real.sqrt_sq (by positivity)
    calc C_rem * Real.sqrt ((a : ℝ) / ((d : ℝ) * (G : ℝ)))
        ≤ C_rem * (ε / (4 * C_rem)) := mul_le_mul_of_nonneg_left h3 hCrem.le
      _ = ε / 4 := by field_simp [hCrem.ne']
  -- Call `Conjectures.TriangleLogSaving.SF3` with abstracted `d₃` and `c₃ = a / (d * G)`!
  let c₃ : ℝ := (a : ℝ) / ((d : ℝ) * (G : ℝ))
  have hc₃ : 0 < c₃ := by unfold c₃; positivity
  obtain ⟨d₃, hd₃, hd₃_2da, hd₃_ad⟩ : ∃ d₃ : ℝ, 1 ≤ d₃ ∧ 2 * (d : ℝ) / (a : ℝ) ≤ d₃ ∧ (a : ℝ) / (d : ℝ) ≤ d₃ :=
    ⟨max 1 (max (2 * (d : ℝ) / (a : ℝ)) ((a : ℝ) / (d : ℝ))),
      le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  let ε₃ : ℝ := ε / (4 * (3 * C_ab * Real.pi * (G : ℝ) ^ 2 + 1))
  have hε₃ : 0 < ε₃ := by unfold ε₃; positivity
  obtain ⟨h_sf3, hh_sf3_2, hSF3⟩ := Conjectures.TriangleLogSaving.SF3 c₃ d₃ ε₃ hc₃ hd₃ hε₃
  -- Threshold `h₀` (abstracted!) large enough for all auxiliary conditions and lower-order terms!
  obtain ⟨K_aux, hKaux_pos, hK1, hK2, hK3, hK4⟩ : ∃ K_aux : ℝ, 0 < K_aux ∧
      16 * C_ab * Real.pi * C_sq * (a : ℝ) ^ (1 / 100 : ℝ) ≤ K_aux ∧
      40 * C_ab * Real.pi * C_sf2 ≤ K_aux ∧
      64 * C_ab * Real.pi * ((a : ℝ) + 1) ^ 2 ≤ K_aux ∧
      64 * C_ab * ((a : ℝ) + 1) ^ 2 ≤ K_aux :=
    ⟨max (16 * C_ab * Real.pi * C_sq * (a : ℝ) ^ (1 / 100 : ℝ))
      (max (40 * C_ab * Real.pi * C_sf2) (max (64 * C_ab * Real.pi * ((a : ℝ) + 1) ^ 2)
        (64 * C_ab * ((a : ℝ) + 1) ^ 2))),
      lt_of_lt_of_le (by positivity) (le_max_left _ _),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨h₀, hh₀_2, hh₀_sf3, hh₀_100, hh₀_Z₀, hh₀_da3, hh₀_a40, hh₀_Kaux⟩ : ∃ h₀ : ℝ,
      2 ≤ h₀ ∧ h_sf3 ≤ h₀ ∧ 100 ≤ h₀ ∧ Z₀ * (d : ℝ) / (a : ℝ) ≤ h₀ ∧
      ((d : ℝ) / (a : ℝ)) ^ (3 : ℕ) ≤ h₀ ∧ (a : ℝ) ^ (40 : ℕ) + 1 ≤ h₀ ∧
      (16 * K_aux / ε) ^ (4 : ℕ) + 1 ≤ h₀ :=
    ⟨max (max h_sf3 100) (max (max (Z₀ * (d : ℝ) / (a : ℝ)) (((d : ℝ) / (a : ℝ)) ^ (3 : ℕ)))
      (max ((a : ℝ) ^ (40 : ℕ) + 1) ((16 * K_aux / ε) ^ (4 : ℕ) + 1))),
      le_trans hh_sf3_2 ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨h₀, hh₀_2, ?_⟩
  intro h Y hh hY_lo hY_hi R_cut b_h
  have hh_sf3 : h_sf3 ≤ h := hh₀_sf3.trans hh
  have hh100 : 100 ≤ h := hh₀_100.trans hh
  have hhZ₀_d : Z₀ * (d : ℝ) / (a : ℝ) ≤ h := hh₀_Z₀.trans hh
  have hhda3 : ((d : ℝ) / (a : ℝ)) ^ (3 : ℕ) ≤ h := hh₀_da3.trans hh
  have hha40_1 : (a : ℝ) ^ (40 : ℕ) + 1 ≤ h := hh₀_a40.trans hh
  have hhKaux_1 : (16 * K_aux / ε) ^ (4 : ℕ) + 1 ≤ h := hh₀_Kaux.trans hh
  clear hh
  have hh1 : 1 ≤ h := by linarith only [hh100]
  have hh0 : 0 < h := by linarith only [hh1]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  -- Rewrite `sf4K Φ a h Y y (d * (n + 1))` into the `sf4_abel_step_L2_bound` form!
  let X₀ : ℝ := (a : ℝ) * Y / (d : ℝ)
  let u₀ : ℝ := (a : ℝ) * h / (d : ℝ)
  let v_step : ℝ := c₃ * h
  let M_w : ℝ := Real.sqrt h
  let α_h : ℝ := 6 / Real.pi ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2
  let B : ℝ := (R_cut : ℝ) + 2
  have hX₀pos : 0 < X₀ := by unfold X₀; positivity
  have hu₀pos : 0 < u₀ := by unfold u₀; positivity
  have hvpos : 0 < v_step := by unfold v_step; positivity
  have hB1 : 1 ≤ B := by unfold B; linarith only [Nat.cast_nonneg (α := ℝ) R_cut]
  have hMw1 : 1 ≤ M_w := by unfold M_w; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh1
  have hS_eq : ∀ y : ℝ, (∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) =
      ∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4F Φ ((X₀ / y - ((n + 1 : ℕ) : ℝ)) / (u₀ / y ^ 2)) := by
    intro y; refine tsum_congr (fun n => ?_)
    unfold sf4K sf4H X₀ u₀
    refine congrArg ((b_h (n + 1) : ℂ) * ·) (congrArg (sf4F Φ) ?_)
    push_cast
    by_cases hy : y = 0
    · simp [hy]
    · field_simp [hy, hd0.ne']
  simp_rw [hS_eq]
  -- Check pointwise bounds `|b_h n| ≤ B`, `|α_h| ≤ B`
  have hb_bd : ∀ n : ℕ, |b_h n| ≤ B := fun n => by
    unfold b_h B
    have h1 : |(sf4Mu n) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2
      rwa [sq_abs, one_pow] at hsq
    have h2 : |∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0| ≤ (R_cut : ℝ) := by
      calc |∑ r ∈ Finset.Icc 1 R_cut, _|
          ≤ ∑ r ∈ Finset.Icc 1 R_cut, |if r ^ 2 ∣ n then sf4Mu r else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 R_cut, (1 : ℝ) := Finset.sum_le_sum (fun r _ => by
            split_ifs; exact sf4Mu_abs_le_one r; simp)
        _ = (R_cut : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have : R_cut + 1 - 1 = R_cut := by omega
            rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have hα_bd : |α_h| ≤ B := by
    unfold α_h B
    have h1 : |6 / Real.pi ^ 2| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
    have h2 : |∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2| ≤ (R_cut : ℝ) := by
      calc |∑ r ∈ Finset.Icc 1 R_cut, sf4Mu r / (r : ℝ) ^ 2|
          ≤ ∑ r ∈ Finset.Icc 1 R_cut, |sf4Mu r / (r : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 R_cut, (1 : ℝ) := Finset.sum_le_sum (fun r hr => by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
              nlinarith
            rw [abs_div, abs_of_nonneg (sq_nonneg (r : ℝ))]
            exact div_le_one_of_le₀ ((sf4Mu_abs_le_one r).trans hr1) (sq_nonneg _))
        _ = (R_cut : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have : R_cut + 1 - 1 = R_cut := by omega
            rw [this]
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  -- Check `4 * u₀ ≤ X₀` and `u₀ * M_w ≤ X₀ / 6`!
  have hY_ge_6 : 6 * h * Real.sqrt h ≤ Y := by
    have h1 : 6 * h * Real.sqrt h = 6 * h ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_assoc,
        show h * h ^ (1 / 2 : ℝ) = h ^ (1 : ℝ) * h ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hh0]; norm_num
    rw [h1]
    calc 6 * h ^ (3 / 2 : ℝ) ≤ h * h ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hh100]) (by positivity)
      _ = h ^ (5 / 2 : ℝ) := by
          rw [show h * h ^ (3 / 2 : ℝ) = h ^ (1 : ℝ) * h ^ (3 / 2 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hh0]; norm_num
      _ ≤ Y := hY_lo
  have h4uX : 4 * u₀ ≤ X₀ := by
    unfold u₀ X₀
    have h4hY : 4 * h ≤ Y := by nlinarith only [hY_ge_6, hMw1, hh0, show M_w = Real.sqrt h from rfl]
    calc 4 * ((a : ℝ) * h / (d : ℝ)) = (a : ℝ) * (4 * h) / (d : ℝ) := by ring
      _ ≤ (a : ℝ) * Y / (d : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4hY ha0.le) hd0.le
  have huMw : u₀ * M_w ≤ X₀ / 6 := by
    unfold u₀ X₀ M_w
    calc (a : ℝ) * h / (d : ℝ) * Real.sqrt h = (a : ℝ) * (6 * h * Real.sqrt h) / (d : ℝ) / 6 := by ring
      _ ≤ (a : ℝ) * Y / (d : ℝ) / 6 := by gcongr
  -- Check `R_cut = ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊`!
  -- Bound `V_step` via `sf4_head_V_step_le`!
  have hV_step : (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
      (sf4CenterSum b_h α_h (t + v_step) - sf4CenterSum b_h α_h t) ^ 2) ≤
      (3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h :=
    sf4_head_V_step_le ha hd hc₃ hd₃ hd₃_2da hd₃_ad hh_sf3 hh1 hY_lo hY_hi hSF3 hB1 hb_bd hα_bd
  -- Bound `V_rem` for ALL `0 ≤ r ≤ v_step` via `sf4_head_V_rem_le`!
  have hX₀_ge_Z₀ : Z₀ ≤ X₀ := by
    have h2 : h ≤ Y := by
      have hpow : h ^ (1 : ℝ) ≤ h ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
      rw [Real.rpow_one] at hpow; linarith only [hpow, hY_lo]
    unfold X₀
    calc Z₀ = (a : ℝ) * (Z₀ * (d : ℝ) / (a : ℝ)) / (d : ℝ) := by field_simp [ha0.ne', hd0.ne']
      _ ≤ (a : ℝ) * Y / (d : ℝ) := by gcongr; linarith only [hhZ₀_d, h2]
  have hv_le_X41 : v_step ≤ X₀ ^ (41 / 100 : ℝ) := by
    have ha40 : (a : ℝ) ^ (40 : ℕ) ≤ h := by linarith only [hha40_1]
    have ha_h40 : (a : ℝ) ^ (59 / 100 : ℝ) ≤ h ^ (1 / 40 : ℝ) := by
      calc (a : ℝ) ^ (59 / 100 : ℝ) ≤ (a : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by norm_num)
        _ = ((a : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) := by
            rw [Real.rpow_one, ← Real.rpow_natCast (a : ℝ) 40, ← Real.rpow_mul ha0.le]; norm_num
        _ ≤ h ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (by positivity) ha40 (by norm_num)
    have hv_u0 : v_step ≤ u₀ := by
      unfold v_step c₃ u₀
      have hGge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
      rw [show (a : ℝ) / ((d : ℝ) * (G : ℝ)) * h = ((a : ℝ) * h / (d : ℝ)) / (G : ℝ) by ring]
      exact div_le_self (by positivity) hGge1
    refine hv_u0.trans ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hX_lo' : ((a : ℝ) / (d : ℝ)) * h ^ (5 / 2 : ℝ) ≤ X₀ := by
      unfold X₀; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hY_lo (by positivity)
    have hX41_lo : ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (41 / 40 : ℝ) ≤ X₀ ^ (41 / 100 : ℝ) := by
      calc ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (41 / 40 : ℝ)
          = ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * (h ^ (5 / 2 : ℝ)) ^ (41 / 100 : ℝ) := by
            rw [← Real.rpow_mul hh0.le]; norm_num
        _ = (((a : ℝ) / (d : ℝ)) * h ^ (5 / 2 : ℝ)) ^ (41 / 100 : ℝ) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ X₀ ^ (41 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hX_lo' (by norm_num)
    have had_le_a : ((a : ℝ) / (d : ℝ)) ^ (59 / 100 : ℝ) ≤ (a : ℝ) ^ (59 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (div_le_self ha0.le hd1) (by norm_num)
    calc u₀ = ((a : ℝ) / (d : ℝ)) * h := by unfold u₀; ring
      _ = ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * ((a : ℝ) / (d : ℝ)) ^ (59 / 100 : ℝ) * h := by
          rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (1 / 40 : ℝ) * h := by
          gcongr; exact had_le_a.trans ha_h40
      _ = ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (41 / 40 : ℝ) := by
          rw [mul_assoc, show h ^ (1 / 40 : ℝ) * h = h ^ (1 / 40 : ℝ) * h ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hh0]; norm_num
      _ ≤ X₀ ^ (41 / 100 : ℝ) := hX41_lo
  have hR2_le_X₀ : (h ^ (51 / 50 : ℝ)) ^ 2 ≤ X₀ := by
    have hda : (d : ℝ) / (a : ℝ) ≤ h ^ (1 / 3 : ℝ) := by
      calc (d : ℝ) / (a : ℝ) = (((d : ℝ) / (a : ℝ)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ h ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hhda3 (by norm_num)
    have hpow : (h ^ (51 / 50 : ℝ)) ^ (2 : ℕ) * h ^ (1 / 3 : ℝ) ≤ h ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (h ^ (51 / 50 : ℝ)) 2, ← Real.rpow_mul hh0.le, ← Real.rpow_add hh0]
      exact Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
    unfold X₀
    rw [le_div_iff₀ hd0]
    have h1 : (h ^ (51 / 50 : ℝ)) ^ 2 * ((d : ℝ) / (a : ℝ)) ≤ Y :=
      (mul_le_mul_of_nonneg_left hda (sq_nonneg _)).trans (hpow.trans hY_lo)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : (a : ℝ) * ((h ^ (51 / 50 : ℝ)) ^ 2 * ((d : ℝ) / (a : ℝ))) = (h ^ (51 / 50 : ℝ)) ^ 2 * (d : ℝ) := by
      field_simp [ha0.ne']
    linarith only [h2, h3]
  let V_rem : ℝ := 2 * C_sq * X₀ * (Real.sqrt v_step + X₀ ^ (1 / 100 : ℝ)) +
    5 * C_sf2 * X₀ * (Real.sqrt v_step + 1)
  have hVrem_nn : 0 ≤ V_rem := by unfold V_rem; positivity
  have hV_rem_bd : ∀ r : ℝ, 0 ≤ r → r ≤ v_step →
      (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum b_h α_h (t + r) - sf4CenterSum b_h α_h t) ^ 2) ≤ V_rem :=
    sf4_head_V_rem_le hCsq hCsf2 hsq hsf2 hh1 hX₀pos hX₀_ge_Z₀ hv_le_X41 hR2_le_X₀
  -- Apply `sf4_abel_step_L2_bound` and `sf4_head_combine_5`!
  obtain ⟨hInt, hBd⟩ := hab b_h α_h B X₀ u₀ v_step M_w ((3 / 2 : ℝ) * ε₃ * X₀ * Real.sqrt h) V_rem
    hB1 hb_bd hα_bd hu₀pos h4uX hvpos hMw1 huMw (by positivity) hVrem_nn hV_step hV_rem_bd
  refine ⟨hInt, hBd.trans ?_⟩
  exact sf4_head_combine_5 ha hd hG1 hε hCab hCsq hCsf2 hKaux_pos hK1 hK2 hK3 hK4 hG_small hh1 hhKaux_1 hY_lo hY_hi

/-- Tail Range I `L²` bound: for `1 ≤ d ≤ a * h^(7/8)`,
    `∫_1^{3/2} ‖∑' n, (μ(n+1))^2 * k(d*(n+1))‖^2 dy ≤ C * √(a * h / d)`,
    with `C` independent of `a, d, h, Y` and `h₀` depending only on `a`. -/
lemma sf4_tail_range1_L2 {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a → ∃ h₀ : ℝ, 2 ≤ h₀ ∧
      ∀ h Y : ℝ, h₀ ≤ h → h ^ (5 / 2 : ℝ) ≤ Y → Y ≤ h ^ (9 / 2 : ℝ) →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (a : ℝ) * h ^ (7 / 8 : ℝ) →
        IntegrableOn (fun y : ℝ => ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
        (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) ≤ C * Real.sqrt ((a : ℝ) * h / (d : ℝ)) := by
  obtain ⟨C_ab, hCab, hab⟩ := sf4_abel_step_L2_bound hΦ hsupp
  obtain ⟨C_sq, Z₀, hCsq, hZ₀, hsq⟩ := sf4_sqfree_var_all_u
  let C_tot : ℝ := C_ab * (Real.pi * (8 * C_sq + 1) + 1)
  refine ⟨C_tot, by unfold C_tot; positivity, ?_⟩
  intro a ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  let h₀ : ℝ := max (max Z₀ 100) (max ((a : ℝ) ^ (40 : ℕ) + 1) (16 * ((a : ℝ) + 1) ^ 2 + 1))
  refine ⟨h₀, le_trans (by norm_num : (2 : ℝ) ≤ 100) ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro h Y hh hY_lo hY_hi d hd hd_hi
  have hhZ₀ : Z₀ ≤ h := (le_max_left _ _).trans ((le_max_left _ _).trans hh)
  have hh100 : 100 ≤ h := (le_max_right _ _).trans ((le_max_left _ _).trans hh)
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let X₀ : ℝ := (a : ℝ) * Y / (d : ℝ)
  let u₀ : ℝ := (a : ℝ) * h / (d : ℝ)
  let M_w : ℝ := Real.sqrt h
  have hX₀pos : 0 < X₀ := by unfold X₀; positivity
  have hu₀pos : 0 < u₀ := by unfold u₀; positivity
  have hMw1 : 1 ≤ M_w := by unfold M_w; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh1
  have hS_eq : ∀ y : ℝ, (∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) =
      ∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4F Φ ((X₀ / y - ((n + 1 : ℕ) : ℝ)) / (u₀ / y ^ 2)) := by
    intro y; refine tsum_congr (fun n => ?_)
    unfold sf4K sf4H X₀ u₀
    refine congrArg ((((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * ·) (congrArg (sf4F Φ) ?_)
    push_cast
    by_cases hy : y = 0
    · simp [hy]
    · field_simp [hy, hd0.ne']
  simp_rw [hS_eq]
  have hb_bd : ∀ n : ℕ, |(sf4Mu n) ^ 2| ≤ 1 := fun n => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2
    rwa [sq_abs, one_pow] at hsq
  have hα_bd : |6 / Real.pi ^ 2| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
  have hY_ge_6 : 6 * h * Real.sqrt h ≤ Y := by
    have h1 : 6 * h * Real.sqrt h = 6 * h ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_assoc,
        show h * h ^ (1 / 2 : ℝ) = h ^ (1 : ℝ) * h ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hh0]; norm_num
    rw [h1]
    calc 6 * h ^ (3 / 2 : ℝ) ≤ h * h ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hh100]) (by positivity)
      _ = h ^ (5 / 2 : ℝ) := by
          rw [show h * h ^ (3 / 2 : ℝ) = h ^ (1 : ℝ) * h ^ (3 / 2 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hh0]; norm_num
      _ ≤ Y := hY_lo
  have h4uX : 4 * u₀ ≤ X₀ := by
    unfold u₀ X₀
    have h4hY : 4 * h ≤ Y := by nlinarith only [hY_ge_6, hMw1, hh0, show M_w = Real.sqrt h from rfl]
    calc 4 * ((a : ℝ) * h / (d : ℝ)) = (a : ℝ) * (4 * h) / (d : ℝ) := by ring
      _ ≤ (a : ℝ) * Y / (d : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4hY ha0.le) hd0.le
  have huMw : u₀ * M_w ≤ X₀ / 6 := by
    unfold u₀ X₀ M_w
    calc (a : ℝ) * h / (d : ℝ) * Real.sqrt h = (a : ℝ) * (6 * h * Real.sqrt h) / (d : ℝ) / 6 := by ring
      _ ≤ (a : ℝ) * Y / (d : ℝ) / 6 := by gcongr
  -- Check `Z₀ ≤ X₀`, `u₀ ≤ X₀ ^ (41 / 100)`, `X₀ ^ (1 / 100) ≤ √u₀`!
  have hX₀_ge_Z₀ : Z₀ ≤ X₀ := by
    unfold X₀
    calc Z₀ ≤ h := hhZ₀
      _ ≤ h ^ (13 / 8 : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (1 : ℝ) ≤ 13 / 8)
      _ = (a : ℝ) * h ^ (5 / 2 : ℝ) / ((a : ℝ) * h ^ (7 / 8 : ℝ)) := by
          have hsub : h ^ (5 / 2 : ℝ) / h ^ (7 / 8 : ℝ) = h ^ (13 / 8 : ℝ) := by
            rw [← Real.rpow_sub hh0]; norm_num
          rw [mul_div_mul_left _ _ ha0.ne', hsub]
      _ ≤ (a : ℝ) * Y / (d : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY_lo ha0.le) hd0 hd_hi
  have hu₀_ge_h18 : h ^ (1 / 8 : ℝ) ≤ u₀ := by
    unfold u₀
    calc h ^ (1 / 8 : ℝ) = (a : ℝ) * h / ((a : ℝ) * h ^ (7 / 8 : ℝ)) := by
          have : h / h ^ (7 / 8 : ℝ) = h ^ (1 / 8 : ℝ) := by
            rw [show h / h ^ (7 / 8 : ℝ) = h ^ (1 : ℝ) / h ^ (7 / 8 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hh0]; norm_num
          rw [mul_div_mul_left _ _ ha0.ne', this]
      _ ≤ (a : ℝ) * h / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd0 hd_hi
  have hsqrt_u₀_ge : h ^ (1 / 16 : ℝ) ≤ Real.sqrt u₀ := by
    rw [Real.sqrt_eq_rpow]
    calc h ^ (1 / 16 : ℝ) = (h ^ (1 / 8 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hh0.le]; norm_num
      _ ≤ u₀ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hu₀_ge_h18 (by norm_num)
  have hsqrt_u₀_ge1 : 1 ≤ Real.sqrt u₀ := (Real.one_le_rpow hh1 (by norm_num)).trans hsqrt_u₀_ge
  have ha40 : (a : ℝ) ^ (40 : ℕ) ≤ h := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
    linarith
  have hu₀_le_X41 : u₀ ≤ X₀ ^ (41 / 100 : ℝ) := by
    have ha_h40 : (a : ℝ) ^ (59 / 100 : ℝ) ≤ h ^ (1 / 40 : ℝ) := by
      calc (a : ℝ) ^ (59 / 100 : ℝ) ≤ (a : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
        _ = ((a : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) := by
            rw [Real.rpow_one, ← Real.rpow_natCast (a : ℝ) 40, ← Real.rpow_mul ha0.le]; norm_num
        _ ≤ h ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (by positivity) ha40 (by norm_num)
    have hX_lo' : ((a : ℝ) / (d : ℝ)) * h ^ (5 / 2 : ℝ) ≤ X₀ := by
      unfold X₀; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hY_lo (by positivity)
    have hX41_lo : ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (41 / 40 : ℝ) ≤ X₀ ^ (41 / 100 : ℝ) := by
      calc ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (41 / 40 : ℝ)
          = ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * (h ^ (5 / 2 : ℝ)) ^ (41 / 100 : ℝ) := by
            rw [← Real.rpow_mul hh0.le]; norm_num
        _ = (((a : ℝ) / (d : ℝ)) * h ^ (5 / 2 : ℝ)) ^ (41 / 100 : ℝ) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ X₀ ^ (41 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hX_lo' (by norm_num)
    have had_le_a : ((a : ℝ) / (d : ℝ)) ^ (59 / 100 : ℝ) ≤ (a : ℝ) ^ (59 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (div_le_self ha0.le hd1) (by norm_num)
    calc u₀ = ((a : ℝ) / (d : ℝ)) * h := by unfold u₀; ring
      _ = ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * ((a : ℝ) / (d : ℝ)) ^ (59 / 100 : ℝ) * h := by
          rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (1 / 40 : ℝ) * h := by
          gcongr; exact had_le_a.trans ha_h40
      _ = ((a : ℝ) / (d : ℝ)) ^ (41 / 100 : ℝ) * h ^ (41 / 40 : ℝ) := by
          rw [mul_assoc, show h ^ (1 / 40 : ℝ) * h = h ^ (1 / 40 : ℝ) * h ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hh0]; norm_num
      _ ≤ X₀ ^ (41 / 100 : ℝ) := hX41_lo
  have hX100_le_su : X₀ ^ (1 / 100 : ℝ) ≤ Real.sqrt u₀ := by
    have hX_hi : X₀ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) :=
      (div_le_self (by positivity) hd1).trans (mul_le_mul_of_nonneg_left hY_hi ha0.le)
    have ha100 : (a : ℝ) ^ (1 / 100 : ℝ) ≤ h ^ (1 / 4000 : ℝ) := by
      calc (a : ℝ) ^ (1 / 100 : ℝ) = ((a : ℝ) ^ (40 : ℕ)) ^ (1 / 4000 : ℝ) := by
            rw [← Real.rpow_natCast (a : ℝ) 40, ← Real.rpow_mul ha0.le]; norm_num
        _ ≤ h ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) ha40 (by norm_num)
    calc X₀ ^ (1 / 100 : ℝ) ≤ ((a : ℝ) * h ^ (9 / 2 : ℝ)) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow hX₀pos.le hX_hi (by norm_num)
      _ = (a : ℝ) ^ (1 / 100 : ℝ) * (h ^ (9 / 2 : ℝ)) ^ (1 / 100 : ℝ) := Real.mul_rpow ha0.le (by positivity)
      _ = (a : ℝ) ^ (1 / 100 : ℝ) * h ^ (9 / 200 : ℝ) := by rw [← Real.rpow_mul hh0.le]; norm_num
      _ ≤ h ^ (1 / 4000 : ℝ) * h ^ (9 / 200 : ℝ) := mul_le_mul_of_nonneg_right ha100 (by positivity)
      _ = h ^ (181 / 4000 : ℝ) := by rw [← Real.rpow_add hh0]; norm_num
      _ ≤ h ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
      _ ≤ Real.sqrt u₀ := hsqrt_u₀_ge
  -- Bound `∫_{X₀/2}^{(3/2) X₀} (A(t + r) - A(t))^2 dt ≤ 2 * C_sq * X₀ * √u₀` for ALL `0 ≤ r ≤ u₀`!
  have hVr_bd : ∀ r : ℝ, 0 ≤ r → r ≤ u₀ →
      (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) (t + r) -
         sf4CenterSum (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) t) ^ 2) ≤
        2 * C_sq * X₀ * Real.sqrt u₀ := by
    intro r hr0 hr_le
    have hcongr : (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) (t + r) -
         sf4CenterSum (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) t) ^ 2) =
        ∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
          ((∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2) ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      rw [sf4CenterSum_sub_eq_Ioc (by linarith [ht.1]) hr0]; ring_nf
    rw [hcongr]
    have hint_big : IntegrableOn (fun t => ((∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2) ^ 2)
        (Set.Icc (X₀ / 2) (2 * X₀)) := by
      have hm1 : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t + r⌋₊, (sf4Mu n) ^ 2) :=
        (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
          (Nat.measurable_floor.comp (measurable_id.add_const r))
      have hm2 : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) :=
        (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
          Nat.measurable_floor
      have heq : (fun t : ℝ => (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2) =
          fun t => (∑ n ∈ Finset.Ioc 0 ⌊t + r⌋₊, (sf4Mu n) ^ 2) -
            (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2 := by
        ext t
        have hfl : ⌊t⌋₊ ≤ ⌊t + r⌋₊ := Nat.floor_mono (by linarith only [hr0])
        have hsum := Finset.sum_Ioc_consecutive (fun n => (sf4Mu n) ^ 2) (Nat.zero_le ⌊t⌋₊) hfl
        linarith only [hsum]
      have hm_lhs : Measurable (fun t : ℝ => (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2) := by
        rw [heq]; exact (hm1.sub hm2).sub measurable_const
      refine (integrableOn_const (C := (r + 1 + 6 * r / Real.pi ^ 2) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (hm_lhs.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hQ : |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2| ≤ r + 1 := by
        rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        calc _ ≤ ∑ _n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
              have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2; rwa [sq_abs, one_pow] at this)
          _ = ((Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ r + 1 := by
              have hfl : ⌊t⌋₊ ≤ ⌊t + r⌋₊ := Nat.floor_mono (by linarith only [hr0])
              rw [Nat.card_Ioc, Nat.cast_sub hfl]
              linarith only [Nat.floor_le (by linarith only [ht.1, hX₀pos, hr0] : 0 ≤ t + r), Nat.lt_floor_add_one t]
      have habs_m : |6 * r / Real.pi ^ 2| = 6 * r / Real.pi ^ 2 := abs_of_nonneg (by positivity)
      have habs := (abs_sub _ _).trans (add_le_add hQ habs_m.le)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    calc _ ≤ ∫ t in Set.Icc (X₀ / 2) (2 * X₀),
            ((∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + r⌋₊, (sf4Mu n) ^ 2) - 6 * r / Real.pi ^ 2) ^ 2 :=
          MeasureTheory.setIntegral_mono_set hint_big
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (Filter.Eventually.of_forall (Set.Icc_subset_Icc le_rfl (by linarith only [hX₀pos])))
      _ ≤ C_sq * X₀ * (Real.sqrt r + X₀ ^ (1 / 100 : ℝ)) := hsq X₀ r hX₀_ge_Z₀ hr0 (hr_le.trans hu₀_le_X41)
      _ ≤ C_sq * X₀ * (Real.sqrt u₀ + Real.sqrt u₀) :=
          mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hr_le) hX100_le_su) (by positivity)
      _ = 2 * C_sq * X₀ * Real.sqrt u₀ := by ring
  -- Apply `sf4_abel_step_L2_bound` with `v_step = u₀`!
  obtain ⟨hInt, hBd⟩ := hab (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) 1 X₀ u₀ u₀ M_w
    (2 * C_sq * X₀ * Real.sqrt u₀) (2 * C_sq * X₀ * Real.sqrt u₀)
    le_rfl hb_bd hα_bd hu₀pos h4uX hu₀pos hMw1 huMw (by positivity) (by positivity)
    (hVr_bd u₀ hu₀pos.le le_rfl) hVr_bd
  refine ⟨hInt, hBd.trans ?_⟩
  simp only [div_self hu₀pos.ne', one_pow, mul_one, one_mul]
  have ha16 : 16 * ((a : ℝ) + 1) ^ 2 ≤ h := by
    have h' := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
    linarith only [h']
  have htail_le : (1 / 3 : ℝ) * (2 * (u₀ + 1)) ^ 2 / M_w ^ 18 ≤ Real.sqrt u₀ := by
    have hMw18 : M_w ^ 18 = h ^ (9 : ℕ) := by
      unfold M_w; rw [show (18 : ℕ) = 2 * 9 by norm_num, pow_mul, Real.sq_sqrt hh0.le]
    have hu_le : u₀ + 1 ≤ ((a : ℝ) + 1) * h := by
      have h1 : u₀ ≤ (a : ℝ) * h := div_le_self (by positivity) hd1
      nlinarith only [h1, hh1]
    have hsq : (2 * (u₀ + 1)) ^ 2 ≤ 4 * ((a : ℝ) + 1) ^ 2 * h ^ (2 : ℕ) := by
      calc (2 * (u₀ + 1)) ^ 2 ≤ (2 * (((a : ℝ) + 1) * h)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hu_le]) 2
        _ = 4 * ((a : ℝ) + 1) ^ 2 * h ^ (2 : ℕ) := by ring
    rw [hMw18]
    have hpow : h ^ (3 : ℕ) ≤ h ^ (9 : ℕ) := pow_le_pow_right₀ hh1 (by norm_num)
    calc (1 / 3 : ℝ) * (2 * (u₀ + 1)) ^ 2 / h ^ (9 : ℕ)
        ≤ (1 / 3 : ℝ) * (4 * ((a : ℝ) + 1) ^ 2 * h ^ (2 : ℕ)) / h ^ (9 : ℕ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
      _ ≤ (h * h ^ (2 : ℕ)) / h ^ (9 : ℕ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith only [ha16, sq_nonneg h, hh0]
      _ = h ^ (3 : ℕ) / h ^ (9 : ℕ) := by ring
      _ ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
      _ ≤ Real.sqrt u₀ := hsqrt_u₀_ge1
  have hbd_le : (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24 ≤ Real.sqrt u₀ := by
    have hX_hi : X₀ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) :=
      (div_le_self (by positivity) hd1).trans (mul_le_mul_of_nonneg_left hY_hi ha0.le)
    have hXu : X₀ + u₀ ≤ 2 * (a : ℝ) * h ^ (9 / 2 : ℝ) := by
      have hu_hi : u₀ ≤ (a : ℝ) * h ^ (9 / 2 : ℝ) :=
        (div_le_self (by positivity) hd1).trans (mul_le_mul_of_nonneg_left (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (1 : ℝ) ≤ 9 / 2)) ha0.le)
      linarith only [hX_hi, hu_hi]
    have huX : u₀ / X₀ ≤ h ^ (-(3 / 2 : ℝ)) := by
      have heq : u₀ / X₀ = h / Y := by unfold u₀ X₀; field_simp [ha0.ne', hd0.ne', hY0.ne']
      rw [heq, div_le_iff₀ hY0]
      calc h = h ^ (-(3 / 2 : ℝ)) * h ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hh0]; norm_num
        _ ≤ h ^ (-(3 / 2 : ℝ)) * Y := mul_le_mul_of_nonneg_left hY_lo (by positivity)
    have hXu2 : (X₀ + u₀) ^ 2 ≤ 4 * (a : ℝ) ^ 2 * h ^ (9 : ℕ) := by
      calc (X₀ + u₀) ^ 2 ≤ (2 * (a : ℝ) * h ^ (9 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hXu 2
        _ = 4 * (a : ℝ) ^ 2 * (h ^ (9 / 2 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 4 * (a : ℝ) ^ 2 * h ^ (9 : ℕ) := by
            rw [← Real.rpow_natCast (h ^ (9 / 2 : ℝ)) 2, ← Real.rpow_mul hh0.le, ← Real.rpow_natCast h 9]; norm_num
    have huX24 : (u₀ / X₀) ^ 24 ≤ (h ^ (36 : ℕ))⁻¹ := by
      calc (u₀ / X₀) ^ 24 ≤ (h ^ (-(3 / 2 : ℝ))) ^ (24 : ℕ) := pow_le_pow_left₀ (by positivity) huX 24
        _ = h ^ (-(36 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
        _ = (h ^ (36 : ℕ))⁻¹ := by rw [Real.rpow_neg hh0.le, ← Real.rpow_natCast h 36]; norm_num
    calc (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24
        ≤ (4 * (a : ℝ) ^ 2 * h ^ (9 : ℕ)) * (h ^ (36 : ℕ))⁻¹ :=
          mul_le_mul hXu2 huX24 (by positivity) (by positivity)
      _ ≤ (h * h ^ (9 : ℕ)) * (h ^ (36 : ℕ))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h4a : 4 * (a : ℝ) ^ 2 ≤ h := by nlinarith only [ha16, ha0]
          exact mul_le_mul_of_nonneg_right h4a (by positivity)
      _ = h ^ (10 : ℕ) / h ^ (36 : ℕ) := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := div_le_one_of_le₀ (pow_le_pow_right₀ hh1 (by norm_num)) (by positivity)
      _ ≤ Real.sqrt u₀ := hsqrt_u₀_ge1
  have hmain_rew : (Real.pi / X₀) * (2 * (2 * C_sq * X₀ * Real.sqrt u₀) + 2 * (2 * C_sq * X₀ * Real.sqrt u₀) +
      (1 / 3 : ℝ) * X₀ * (2 * (u₀ + 1)) ^ 2 / M_w ^ 18) =
      Real.pi * (8 * C_sq * Real.sqrt u₀ + (1 / 3 : ℝ) * (2 * (u₀ + 1)) ^ 2 / M_w ^ 18) := by
    calc (Real.pi / X₀) * (2 * (2 * C_sq * X₀ * Real.sqrt u₀) + 2 * (2 * C_sq * X₀ * Real.sqrt u₀) +
            (1 / 3 : ℝ) * X₀ * (2 * (u₀ + 1)) ^ 2 / M_w ^ 18)
        = Real.pi * (8 * C_sq * Real.sqrt u₀ * (X₀ / X₀) + (1 / 3 : ℝ) * (2 * (u₀ + 1)) ^ 2 / M_w ^ 18 * (X₀ / X₀)) := by ring
      _ = Real.pi * (8 * C_sq * Real.sqrt u₀ + (1 / 3 : ℝ) * (2 * (u₀ + 1)) ^ 2 / M_w ^ 18) := by
          rw [div_self hX₀pos.ne', mul_one, mul_one]
  rw [hmain_rew]
  unfold C_tot u₀
  have h1 : Real.pi * (8 * C_sq * Real.sqrt ((a : ℝ) * h / (d : ℝ)) +
      (1 / 3 : ℝ) * (2 * ((a : ℝ) * h / (d : ℝ) + 1)) ^ 2 / M_w ^ 18) ≤
      Real.pi * (8 * C_sq + 1) * Real.sqrt ((a : ℝ) * h / (d : ℝ)) := by
    nlinarith only [htail_le, Real.pi_pos]
  nlinarith only [h1, hbd_le, hCab]

/-- Tail Range II `L²` bound: for `a * h^(7/8) < d ≤ 2 * a * h`, pointwise decay of `sf4F` gives
    `‖∑' n, (μ(n+1))^2 * k(d*(n+1))‖ ≤ C * h^(1/8)`, hence `L²` integral `≤ C' * h^(1/4)`. -/
lemma sf4_tail_range2_L2 {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a → ∀ h Y : ℝ, 2 ≤ h → h ^ (5 / 2 : ℝ) ≤ Y →
      ∀ d : ℕ, (a : ℝ) * h ^ (7 / 8 : ℝ) < (d : ℝ) → (d : ℝ) ≤ 2 * (a : ℝ) * h →
        IntegrableOn (fun y : ℝ => ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
        (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
          sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) ≤ C * h ^ (1 / 4 : ℝ) := by
  obtain ⟨C2, hC2, hb2⟩ := sf4F_decay hΦ hsupp 2
  refine ⟨(64 * C2) ^ 2, by positivity, ?_⟩
  intro a ha h Y hh hY_lo d hd_lo _hd_hi
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hd0 : (0 : ℝ) < (d : ℝ) := lt_trans (by positivity) hd_lo
  -- Step 1: for any `x : ℝ`, `s > 0`, `∑' k : ℤ, 1 / (1 + |x - k| / s)^2 ≤ 16 * (1 + s)`!
  have hint_sum_le : ∀ (x s : ℝ), 0 < s →
      Summable (fun k : ℤ => (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2) ∧
      (∑' k : ℤ, (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2) ≤ 16 * (1 + s) := by
    intro x s hs
    have hsum := sf4_summable_int_inv_pow (x := x / s) (s := 1 / s) (by positivity) (m := 2) le_rfl
    have hsum' : Summable (fun k : ℤ => (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2) := by
      refine hsum.congr (fun k => ?_)
      have : |x / s - (1 / s) * (k : ℝ)| = |x - (k : ℝ)| / s := by
        rw [show x / s - (1 / s) * (k : ℝ) = (x - (k : ℝ)) / s by ring, abs_div, abs_of_pos hs]
      rw [this]
    refine ⟨hsum', ?_⟩
    -- Shift by `m₀ = round x` and compare `k = m₀ ± m` with telescoping `∑_{m=0}^∞ 1 / (1 + m / (2 s))^2`!
    let m₀ : ℤ := round x
    let t : ℝ := 1 / (2 * s)
    have ht0 : 0 < t := by unfold t; positivity
    have hnat_sum : Summable (fun m : ℕ => (1 : ℝ) / (1 + t * (m : ℝ)) ^ 2) := by
      have hz := sf4_summable_int_inv_pow (x := 0) (s := t) ht0 (m := 2) le_rfl
      refine (hz.comp_injective (show Function.Injective (fun m : ℕ => (m : ℤ)) from Nat.cast_injective)).congr (fun m => ?_)
      simp only [Function.comp_apply, Int.cast_natCast, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
    have hnat_le : (∑' m : ℕ, (1 : ℝ) / (1 + t * (m : ℝ)) ^ 2) ≤ 4 * (1 + 1 / t) := by
      refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun K => ?_)
      cases K with
      | zero => simp; positivity
      | succ K =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, div_one]
          have htele : ∀ n : ℕ, (∑ m ∈ Finset.range n, (1 : ℝ) / (1 + t * ((m + 1 : ℕ) : ℝ)) ^ 2) ≤
              (1 / t) * (1 - 1 / (1 + t * (n : ℝ))) := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
                rw [Finset.sum_range_succ]
                have hst : (1 : ℝ) / (1 + t * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
                    (1 / t) * (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n + 1 : ℕ) : ℝ))) := by
                  have h1 : (1 / t) * (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n + 1 : ℕ) : ℝ))) =
                      1 / ((1 + t * (n : ℝ)) * (1 + t * ((n + 1 : ℕ) : ℝ))) := by
                    push_cast; field_simp [ht0.ne']; ring
                  rw [h1]
                  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (by push_cast; nlinarith [show 0 ≤ t * (n : ℝ) by positivity])
                linarith
          have h1 := htele K
          have hnn : 0 ≤ 1 / (1 + t * (K : ℝ)) := by positivity
          have h2 : (1 / t) * (1 - 1 / (1 + t * (K : ℝ))) ≤ 1 / t :=
            mul_le_of_le_one_right (by positivity) (by linarith only [hnn])
          linarith only [h1, h2, show (0 : ℝ) < 1 / t by positivity]
    -- Split `ℤ` via `k ↦ k + m₀`, then split `k ≥ 0` and `k < 0`!
    have hshift : (∑' k : ℤ, (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2) =
        ∑' j : ℤ, (1 : ℝ) / (1 + |x - ((m₀ + j : ℤ) : ℝ)| / s) ^ 2 := by
      have heq := Equiv.tsum_eq (Equiv.addLeft m₀) (fun k : ℤ => (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2)
      exact heq.symm
    rw [hshift]
    have hshift_sum : Summable (fun j : ℤ => (1 : ℝ) / (1 + |x - ((m₀ + j : ℤ) : ℝ)| / s) ^ 2) :=
      ((Equiv.addLeft m₀).summable_iff (f := fun k : ℤ => (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2)).mpr hsum'
    have hpos_sum : Summable (fun m : ℕ => (1 : ℝ) / (1 + |x - ((m₀ + (m : ℤ) : ℤ) : ℝ)| / s) ^ 2) :=
      hshift_sum.comp_injective (show Function.Injective (fun m : ℕ => (m : ℤ)) from Nat.cast_injective)
    have hpos_le : (∑' m : ℕ, (1 : ℝ) / (1 + |x - ((m₀ + (m : ℤ) : ℤ) : ℝ)| / s) ^ 2) ≤
        ∑' m : ℕ, (1 : ℝ) / (1 + t * (m : ℝ)) ^ 2 := by
      refine hpos_sum.tsum_le_tsum (fun m => ?_) hnat_sum
      cases m with
      | zero =>
          have hnn : 0 ≤ |x - (m₀ : ℝ)| / s := by positivity
          simp only [add_zero, Nat.cast_zero, mul_zero, one_pow, div_one]
          exact div_le_one_of_le₀ (by nlinarith only [hnn]) (by positivity)
      | succ m =>
          have hdist : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ |x - ((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| := by
            have hr := abs_sub_round x
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            have htri : ((m + 1 : ℕ) : ℝ) - |x - (m₀ : ℝ)| ≤ |x - ((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| := by
              have h1 : ((m + 1 : ℕ) : ℝ) = |((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (m₀ : ℝ)| := by
                push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
              have h2 : |((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (m₀ : ℝ)| ≤
                  |((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) - x| + |x - (m₀ : ℝ)| := abs_sub_le _ _ _
              rw [abs_sub_comm _ x] at h2; linarith
            linarith
          have ht_le : t * ((m + 1 : ℕ) : ℝ) ≤ |x - ((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| / s := by
            unfold t
            calc 1 / (2 * s) * ((m + 1 : ℕ) : ℝ) = ((1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / s := by ring
              _ ≤ |x - ((m₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| / s := div_le_div_of_nonneg_right hdist hs.le
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hneg_le : (∑' m : ℕ, (1 : ℝ) / (1 + |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| / s) ^ 2) ≤
        ∑' m : ℕ, (1 : ℝ) / (1 + t * (m : ℝ)) ^ 2 := by
      have hneg_sum : Summable (fun m : ℕ => (1 : ℝ) / (1 + |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| / s) ^ 2) :=
        hshift_sum.comp_injective (fun a b h => by omega)
      refine hneg_sum.tsum_le_tsum (fun m => ?_) hnat_sum
      have hdist : (1 / 2 : ℝ) * (m : ℝ) ≤ |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| := by
        have hr := abs_sub_round x
        have htri : ((m + 1 : ℕ) : ℝ) - |x - (m₀ : ℝ)| ≤ |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| := by
          have h1 : ((m + 1 : ℕ) : ℝ) = |(m₀ : ℝ) - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| := by
            push_cast; rw [show (m₀ : ℝ) - ((m₀ : ℝ) + -((m : ℝ) + 1)) = (m : ℝ) + 1 by ring, abs_of_pos (by positivity)]
          have h2 : |(m₀ : ℝ) - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| ≤
              |(m₀ : ℝ) - x| + |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| := abs_sub_le _ _ _
          rw [abs_sub_comm (m₀ : ℝ) x] at h2; linarith
        push_cast at htri ⊢; linarith
      have ht_le : t * (m : ℝ) ≤ |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| / s := by
        unfold t
        calc 1 / (2 * s) * (m : ℝ) = ((1 / 2 : ℝ) * (m : ℝ)) / s := by ring
          _ ≤ |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| / s := div_le_div_of_nonneg_right hdist hs.le
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have h1t : 1 / t = 2 * s := by unfold t; field_simp [hs.ne']
    have hsplit_eq : (∑' j : ℤ, (1 : ℝ) / (1 + |x - ((m₀ + j : ℤ) : ℝ)| / s) ^ 2) =
        (∑' m : ℕ, (1 : ℝ) / (1 + |x - ((m₀ + (m : ℤ) : ℤ) : ℝ)| / s) ^ 2) +
        (∑' m : ℕ, (1 : ℝ) / (1 + |x - ((m₀ + (-(m + 1 : ℤ) : ℤ) : ℤ) : ℝ)| / s) ^ 2) := by
      have h1 := tsum_of_nat_of_neg_add_one (f := fun j : ℤ => (1 : ℝ) / (1 + |x - ((m₀ + j : ℤ) : ℝ)| / s) ^ 2)
        hpos_sum
        (hshift_sum.comp_injective (show Function.Injective (fun m : ℕ => -((m : ℤ) + 1)) from fun m₁ m₂ h => by
          dsimp only at h; omega))
      exact h1
    rw [hsplit_eq]
    linarith [hpos_le, hneg_le, hnat_le, h1t]
  -- Step 2: pointwise bound on `y ∈ [1, 3/2]`!
  have hpt : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ≤
        64 * C2 * h ^ (1 / 8 : ℝ) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
    let x : ℝ := (a : ℝ) * Y / y / (d : ℝ)
    let s : ℝ := sf4H a h y / (d : ℝ)
    have hs0 : 0 < s := div_pos hHy0 hd0
    have hs_le : s ≤ h ^ (1 / 8 : ℝ) := by
      unfold s sf4H
      have hHy_le : (a : ℝ) * h / y ^ 2 ≤ (a : ℝ) * h := div_le_self (by positivity) (by nlinarith [hy.1])
      calc (a : ℝ) * h / y ^ 2 / (d : ℝ) ≤ (a : ℝ) * h / (d : ℝ) := div_le_div_of_nonneg_right hHy_le hd0.le
        _ ≤ (a : ℝ) * h / ((a : ℝ) * h ^ (7 / 8 : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lo.le
        _ = h ^ (1 / 8 : ℝ) := by
            rw [mul_div_mul_left _ _ ha0.ne',
              show h / h ^ (7 / 8 : ℝ) = h ^ (1 : ℝ) / h ^ (7 / 8 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hh0]; norm_num
    obtain ⟨hsum_int, hle_int⟩ := hint_sum_le x s hs0
    have hterm : ∀ n : ℕ, ‖(((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ≤
        C2 * (1 / (1 + |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s) ^ 2) := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hmu1 : (sf4Mu (n + 1)) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one (n + 1)) 2
        rwa [sq_abs, one_pow] at this
      have harg : |((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y| =
          |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s := by
        unfold x s
        rw [abs_div, abs_of_pos hHy0, Int.cast_natCast, Nat.cast_mul]
        have heq : (a : ℝ) * Y / y - (d : ℝ) * ((n + 1 : ℕ) : ℝ) =
            (d : ℝ) * ((a : ℝ) * Y / y / (d : ℝ) - ((n + 1 : ℕ) : ℝ)) := by field_simp [hd0.ne']
        rw [heq, abs_mul, abs_of_pos hd0]
        field_simp [hd0.ne', hHy0.ne']
      calc (sf4Mu (n + 1)) ^ 2 * ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖
          ≤ 1 * ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ := mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)
        _ = ‖sf4F Φ (((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y)‖ := one_mul _
        _ ≤ C2 / (1 + |((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y|) ^ 2 := hb2 _
        _ = C2 * (1 / (1 + |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s) ^ 2) := by rw [harg]; ring
    have hnat_s : Summable (fun n : ℕ => (1 : ℝ) / (1 + |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s) ^ 2) :=
      hsum_int.comp_injective (fun a b h => by omega)
    have hsum_term : Summable (fun n : ℕ => ‖(((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hnat_s.mul_left C2)
    have hnat_le_int : (∑' n : ℕ, (1 : ℝ) / (1 + |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s) ^ 2) ≤
        ∑' k : ℤ, (1 : ℝ) / (1 + |x - (k : ℝ)| / s) ^ 2 :=
      tsum_comp_le_tsum_of_inj hsum_int (fun _ => by positivity) (fun a b h => by omega)
    have h1_le_h18 : (1 : ℝ) ≤ h ^ (1 / 8 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    calc ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖
        ≤ ∑' n : ℕ, ‖(((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ :=
          norm_tsum_le_tsum_norm hsum_term
      _ ≤ ∑' n : ℕ, C2 * (1 / (1 + |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s) ^ 2) :=
          hsum_term.tsum_le_tsum hterm (hnat_s.mul_left C2)
      _ = C2 * ∑' n : ℕ, (1 : ℝ) / (1 + |x - (((n + 1 : ℕ) : ℤ) : ℝ)| / s) ^ 2 := tsum_mul_left
      _ ≤ C2 * (16 * (1 + s)) := mul_le_mul_of_nonneg_left (hnat_le_int.trans hle_int) hC2.le
      _ ≤ C2 * (16 * (2 * h ^ (1 / 8 : ℝ))) := by gcongr; linarith
      _ ≤ 64 * C2 * h ^ (1 / 8 : ℝ) := by
          have : 0 ≤ C2 * h ^ (1 / 8 : ℝ) := by positivity
          linarith
  have hmeas : Measurable (fun y : ℝ => ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
      sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) := by
    refine (Measurable.norm (Measurable.tsum (fun n => ?_))).pow_const 2
    exact measurable_const.mul ((sf4F_continuous hΦ hsupp).measurable.comp
      (((measurable_const.div measurable_id).sub measurable_const).div
        (measurable_const.div (measurable_id.pow_const 2))))
  have hpt_sq : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2 ≤
        (64 * C2) ^ 2 * h ^ (1 / 4 : ℝ) := by
    intro y hy
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt y hy) 2
    rw [mul_pow, ← Real.rpow_natCast (h ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hh0.le] at hsq
    simpa only [show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num] using hsq
  have hint : IntegrableOn (fun y : ℝ => ‖∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
      sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) := by
    refine (integrableOn_const (C := (64 * C2) ^ 2 * h ^ (1 / 4 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_sq y hy
  refine ⟨hint, ?_⟩
  have hvol : (MeasureTheory.volume (Set.Icc (1 : ℝ) (3 / 2))).toReal = 1 / 2 := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), _)
      ≤ ∫ _y in Set.Icc (1 : ℝ) (3 / 2), (64 * C2) ^ 2 * h ^ (1 / 4 : ℝ) :=
        MeasureTheory.setIntegral_mono_on hint (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc hpt_sq
    _ = (1 / 2 : ℝ) * ((64 * C2) ^ 2 * h ^ (1 / 4 : ℝ)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
    _ ≤ (64 * C2) ^ 2 * h ^ (1 / 4 : ℝ) := by
        have : 0 ≤ (64 * C2) ^ 2 * h ^ (1 / 4 : ℝ) := by positivity
        linarith

end
end Conjectures.TriangleLogSaving.SF4V2
