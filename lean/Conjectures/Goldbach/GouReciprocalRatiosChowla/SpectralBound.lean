import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.PairIntegral

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-! ### Part 1: The combined spectral kernel `psiKernel`, its vanishing integral, and bounds -/

/-- Combined smoothing and oscillatory kernel `Ψ_τ(x)` appearing in the Ratios IBP step. -/
def psiKernel (W : ℝ → ℝ) (m : ℕ) (ρ η X h τ x : ℝ) : ℂ :=
  (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
  (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m *
  oscKernel W η X h x τ

lemma psiKernel_continuous {r m : ℕ} {δ ρ η X h : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hX : 0 < X) (hh : 0 < h) (τ : ℝ) :
    Continuous (psiKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) m ρ η X h τ) := by
  let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hW_cont : Continuous W := smoothBump_continuous r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)
  have hc1 : Continuous (fun x : ℝ =>
      (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m) :=
    (differentiable_sincC.continuous.comp (continuous_const.mul
      (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul
        continuous_const)))).pow m
  have hc2 : Continuous (fun x : ℝ =>
      (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m) :=
    (differentiable_sincC.continuous.comp (continuous_const.mul
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)))).pow m
  have hc3 : Continuous (fun x : ℝ => oscKernel W η X h x τ) := by
    unfold oscKernel
    refine continuous_const.mul ?_
    let A : ℝ → ℂ := fun u => (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ))
    have hlog_cont : Continuous (fun u : ℝ => Real.log (1 + h / X * Real.exp (-u))) :=
      (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).log
        fun u => ne_of_gt (by change 0 < 1 + h / X * Real.exp (-u); positivity)
    have hA_cont : Continuous A :=
      (Complex.continuous_ofReal.comp hW_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hF_cont : Continuous (fun p : ℝ × ℝ =>
        A p.2 * shiftPow (h / X) ((1 / 2 + η : ℂ) - (p.1 : ℂ) * Complex.I) p.2) := by
      unfold shiftPow
      exact (hA_cont.comp continuous_snd).mul (Complex.continuous_exp.comp
        ((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp (hlog_cont.comp continuous_snd))))
    let B : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ =>
      Real.exp (|1 + 2 * η|) * (1 + 2 * (h / X)) ^ (|1 / 2 + η| + 1))
    have hB_int : Integrable B volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine continuous_of_dominated
      (bound := fun u : ℝ => Set.indicator (Set.Icc (-1 / 4 : ℝ) 1)
        (fun _ => Real.exp (|1 + 2 * η|) * Real.exp (|1 / 2 + η| * Real.log (1 + 2 * (h / X)))) u)
      (fun x => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun u => ?_)
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun u => by
        unfold shiftPow
        exact continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)))
    by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      dsimp [A, shiftPow]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_exp]
      have hWb := smoothBump_bounds (r + 1) hρW 0 (Real.log 2) u
      have hW1 : |W u| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
      have hre1 : (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)).re = (1 + 2 * η) * u := by simp
      have hre2 : (((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
          (Real.log (1 + h / X * Real.exp (-u)) : ℂ)).re =
          (1 / 2 + η) * Real.log (1 + h / X * Real.exp (-u)) := by simp
      rw [hre1, hre2]
      have h1 : Real.exp ((1 + 2 * η) * u) ≤ Real.exp |1 + 2 * η| := by
        refine Real.exp_le_exp.mpr ?_
        have habs_u : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        calc
          (1 + 2 * η) * u ≤ |(1 + 2 * η) * u| := le_abs_self _
          _ = |1 + 2 * η| * |u| := abs_mul _ _
          _ ≤ |1 + 2 * η| * 1 := mul_le_mul_of_nonneg_left habs_u (abs_nonneg _)
          _ = |1 + 2 * η| := mul_one _
      have hlog_nn : 0 ≤ Real.log (1 + h / X * Real.exp (-u)) :=
        Real.log_nonneg (by linarith [show 0 ≤ h / X * Real.exp (-u) by positivity])
      have hexp_u : Real.exp (-u) ≤ 2 := by
        have h2 : Real.exp (-u) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr (by linarith [hu.1])
        have h3 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have := Real.exp_one_lt_d9
          have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ 2 ^ 4 := by
            rw [← Real.exp_nat_mul]
            have : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
            rw [this]; linarith
          exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
        linarith
      have hlog_le : Real.log (1 + h / X * Real.exp (-u)) ≤ Real.log (1 + 2 * (h / X)) :=
        Real.log_le_log (by positivity) (by nlinarith [show 0 < h / X by positivity])
      have h2 : Real.exp ((1 / 2 + η) * Real.log (1 + h / X * Real.exp (-u))) ≤
          Real.exp (|1 / 2 + η| * Real.log (1 + 2 * (h / X))) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          (1 / 2 + η) * Real.log (1 + h / X * Real.exp (-u))
            ≤ |1 / 2 + η| * Real.log (1 + h / X * Real.exp (-u)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hlog_nn
          _ ≤ |1 / 2 + η| * Real.log (1 + 2 * (h / X)) :=
              mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
      calc
        |W u| * Real.exp ((1 + 2 * η) * u) *
            Real.exp ((1 / 2 + η) * Real.log (1 + h / X * Real.exp (-u)))
          ≤ 1 * Real.exp |1 + 2 * η| * Real.exp (|1 / 2 + η| * Real.log (1 + 2 * (h / X))) :=
            mul_le_mul (mul_le_mul hW1 h1 (Real.exp_nonneg _) zero_le_one) h2
              (Real.exp_nonneg _) (by positivity)
        _ = Real.exp |1 + 2 * η| * Real.exp (|1 / 2 + η| * Real.log (1 + 2 * (h / X))) := by ring
    · rw [Set.indicator_of_notMem hu]; simp [hsuppW u hu]
  exact (hc1.mul hc2).mul hc3

lemma norm_psiKernel_le {r m : ℕ} {δ η X h : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (τ x : ℝ) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    ‖psiKernel W m ρ η X h τ x‖ ≤ 320 * X ^ (1 + 2 * η) := by
  intro ρ W
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [hmρ, abs_of_pos (by linarith)]
      have h1 : 1 / (24 * X) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  unfold psiKernel
  rw [norm_mul, norm_mul]
  have h1 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
    have := norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (x + τ)
    simpa using this.trans hexp_le
  have h2 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
    have harg : (1 / 2 + η : ℂ) - (x : ℂ) * Complex.I =
        ((1 / 2 + η : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (-x)).trans hexp_le
  have h3 := norm_oscKernel_le (r := r) hδ hδ4 hη hηu hX1 (by linarith : 0 < h) x τ
  have hhX : 1 + h / X ≤ 2 := by
    have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
    linarith
  have h3' : ‖oscKernel W η X h x τ‖ ≤ 80 * X ^ (1 + 2 * η) := by
    calc
      ‖oscKernel W η X h x τ‖ ≤ 40 * (1 + h / X) * X ^ (1 + 2 * η) := h3
      _ ≤ 40 * 2 * X ^ (1 + 2 * η) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 80 * X ^ (1 + 2 * η) := by ring
  calc
    ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ *
        ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ *
        ‖oscKernel W η X h x τ‖
      ≤ 2 * 2 * (80 * X ^ (1 + 2 * η)) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) h3' (norm_nonneg _) (by norm_num)
    _ = 320 * X ^ (1 + 2 * η) := by ring

lemma norm_psiKernel_le_div {r m : ℕ} {δ η X h : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    ‖psiKernel W m ρ η X h τ x‖ ≤ 160 * X ^ (1 + 2 * η) * (2 / (ρ * |x|)) ^ m := by
  intro ρ W
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [hmρ, abs_of_pos (by linarith)]
      have h1 : 1 / (24 * X) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  have hexp1_le : Real.exp (ρ * |1 / 2 + η|) ≤ 2 := by
    have hle : ρ * |1 / 2 + η| ≤ (m : ℝ) * ρ * |1 / 2 + η| := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hnn : 0 ≤ ρ * |1 / 2 + η| := by positivity
      nlinarith
    exact (Real.exp_le_exp.mpr hle).trans hexp_le
  unfold psiKernel
  rw [norm_mul, norm_mul]
  have h1 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
    have := norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (x + τ)
    simpa using this.trans hexp_le
  have h2 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ ≤
      (2 / (ρ * |x|)) ^ m := by
    have harg : (1 / 2 + η : ℂ) - (x : ℂ) * Complex.I =
        ((1 / 2 + η : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    have hd := norm_sincC_pow_vertical_le_div (m := m) hρ (1 / 2 + η) (neg_ne_zero.mpr hx)
    rw [abs_neg] at hd
    have hbase : Real.exp (ρ * |1 / 2 + η|) / (ρ * |x|) ≤ 2 / (ρ * |x|) :=
      div_le_div_of_nonneg_right hexp1_le (by positivity)
    exact hd.trans (pow_le_pow_left₀ (by positivity) hbase m)
  have h3 := norm_oscKernel_le (r := r) hδ hδ4 hη hηu hX1 (by linarith : 0 < h) x τ
  have hhX : 1 + h / X ≤ 2 := by
    have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
    linarith
  have h3' : ‖oscKernel W η X h x τ‖ ≤ 80 * X ^ (1 + 2 * η) := by
    calc
      ‖oscKernel W η X h x τ‖ ≤ 40 * (1 + h / X) * X ^ (1 + 2 * η) := h3
      _ ≤ 40 * 2 * X ^ (1 + 2 * η) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 80 * X ^ (1 + 2 * η) := by ring
  calc
    ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ *
        ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ *
        ‖oscKernel W η X h x τ‖
      ≤ 2 * (2 / (ρ * |x|)) ^ m * (80 * X ^ (1 + 2 * η)) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) h3' (norm_nonneg _) (by positivity)
    _ = 160 * X ^ (1 + 2 * η) * (2 / (ρ * |x|)) ^ m := by ring

lemma psiKernel_integrable_x {r m : ℕ} {δ η X h : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (τ : ℝ) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    Integrable (psiKernel W m ρ η X h τ) volume := by
  intro ρ W
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [hmρ, abs_of_pos (by linarith)]
      have h1 : 1 / (24 * X) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  have hdom : Integrable (fun x : ℝ =>
      (160 * X ^ (1 + 2 * η)) *
        ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖) volume := by
    have h1 := (integrable_sincC_pow_vertical hm hρ (1 / 2 + η)).comp_neg.norm.const_mul (160 * X ^ (1 + 2 * η))
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    congr 4; push_cast; ring
  refine hdom.mono' (psiKernel_continuous hδ hδ4 hXpos (by linarith) τ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  unfold psiKernel
  rw [norm_mul, norm_mul]
  have h1 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
    have := norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (x + τ)
    simpa using this.trans hexp_le
  have h3 := norm_oscKernel_le (r := r) hδ hδ4 hη hηu hX1 (by linarith : 0 < h) x τ
  have hhX : 1 + h / X ≤ 2 := by
    have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
    linarith
  have h3' : ‖oscKernel W η X h x τ‖ ≤ 80 * X ^ (1 + 2 * η) := by
    calc
      ‖oscKernel W η X h x τ‖ ≤ 40 * (1 + h / X) * X ^ (1 + 2 * η) := h3
      _ ≤ 40 * 2 * X ^ (1 + 2 * η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 80 * X ^ (1 + 2 * η) := by ring
  calc
    ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ *
        ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ *
        ‖oscKernel W η X h x τ‖
      = (‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ *
          ‖oscKernel W η X h x τ‖) *
          ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ := by ring
    _ ≤ (2 * (80 * X ^ (1 + 2 * η))) *
          ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h3' (norm_nonneg _) (by norm_num)) (norm_nonneg _)
    _ = 160 * X ^ (1 + 2 * η) *
          ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖ := by ring

/-- Exact vanishing of `∫_{ℝ} Ψ_τ(x) dx = 0`, cancelling the Ratios main term `D(2η+iτ)`! -/
lemma psiKernel_integral_eq_zero {r m : ℕ} {δ η X h : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (τ : ℝ) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    ∫ x : ℝ, psiKernel W m ρ η X h τ x = 0 := by
  intro ρ W
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hW_cont : Continuous W := smoothBump_continuous r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [hmρ, abs_of_pos (by linarith)]
      have h1 : 1 / (24 * X) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  -- Expand `psiKernel` and pull `(X : ℂ) ^ ((1+2η) + τ*I)` out
  let G : ℝ → ℝ → ℂ := fun x u =>
    (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
    (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m *
    ((W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
      shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u)
  have hrew : ∀ x : ℝ, psiKernel W m ρ η X h τ x =
      ((X : ℂ) ^ ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I)) * ∫ u : ℝ, G x u := by
    intro x
    unfold psiKernel oscKernel
    have hmul_eq : (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m *
        ((X : ℂ) ^ ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) *
          ∫ u : ℝ, (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
            shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u) =
        ((X : ℂ) ^ ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I)) *
          (((sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
            (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m) *
          ∫ u : ℝ, (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
            shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u) := by ring
    rw [hmul_eq, ← integral_const_mul]
  simp_rw [hrew]
  rw [integral_const_mul]
  suffices h0 : ∫ x : ℝ, ∫ u : ℝ, G x u = 0 by rw [h0, mul_zero]
  have hG_int : Integrable (fun p : ℝ × ℝ => G p.1 p.2) (volume.prod volume) := by
    have hlog_cont : Continuous (fun u : ℝ => Real.log (1 + h / X * Real.exp (-u))) :=
      (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).log
        fun u => ne_of_gt (by change 0 < 1 + h / X * Real.exp (-u); positivity)
    have hG_cont : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
      dsimp [G, shiftPow]
      refine (((differentiable_sincC.continuous.comp (continuous_const.mul
        (continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_fst.add continuous_const)).mul continuous_const)))).pow m).mul
        ((differentiable_sincC.continuous.comp (continuous_const.mul
          (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))).pow m)).mul
        (((Complex.continuous_ofReal.comp (hW_cont.comp continuous_snd)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).mul
          (Complex.continuous_exp.comp
            ((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).mul
              (Complex.continuous_ofReal.comp (hlog_cont.comp continuous_snd)))))
    have hfx : Integrable (fun x : ℝ =>
        2 * ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I))) ^ m‖) volume := by
      have h1 := (integrable_sincC_pow_vertical hm hρ (1 / 2 + η)).comp_neg.norm.const_mul 2
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; congr 4; push_cast; ring
    have hfu : Integrable (Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => (40 : ℝ))) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine (hfx.mul_prod hfu).mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    by_cases hu : p.2 ∈ Set.Icc (-1 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      dsimp [G]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have h1 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((p.1 + τ : ℝ) : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
        have := norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (p.1 + τ)
        simpa using this.trans hexp_le
      have hWb := smoothBump_bounds (r + 1) hρW 0 (Real.log 2) p.2
      have hW1 : |W p.2| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
      have hre : (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (p.2 : ℂ)).re = (1 + 2 * η) * p.2 := by simp
      rw [hre]
      have hexp2 : Real.exp ((1 + 2 * η) * p.2) ≤ 10 := by
        have harg : (1 + 2 * η) * p.2 ≤ 2 := by nlinarith [hu.1, hu.2]
        have h2 : Real.exp 2 ≤ 10 := by
          have := Real.exp_one_lt_d9
          have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [heq]; nlinarith [Real.exp_pos 1]
        exact (Real.exp_le_exp.mpr harg).trans h2
      have hsp := norm_shiftPow_le (α := h / X) (s := (1 / 2 + η : ℂ) - (p.1 : ℂ) * Complex.I)
        (by positivity) (by simp; linarith) hu.1
      have hsp4 : 1 + 2 * (h / X) ≤ 4 := by
        have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
        linarith
      have hprod_u : |W p.2| * Real.exp ((1 + 2 * η) * p.2) *
          ‖shiftPow (h / X) ((1 / 2 + η : ℂ) - (p.1 : ℂ) * Complex.I) p.2‖ ≤ 40 := by
        calc
          _ ≤ 1 * 10 * 4 :=
            mul_le_mul (mul_le_mul hW1 hexp2 (Real.exp_nonneg _) zero_le_one)
              (hsp.trans hsp4) (norm_nonneg _) (by norm_num)
          _ = 40 := by norm_num
      have hnn2 : 0 ≤ ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (p.1 : ℂ) * Complex.I))) ^ m‖ := norm_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hnn2) hprod_u (by positivity) (by positivity)
    · rw [Set.indicator_of_notMem hu]
      simp [G, hsuppW p.2 hu]
  rw [MeasureTheory.integral_integral_swap hG_int]
  have hinner : ∀ u : ℝ, ∫ x : ℝ, G x u = 0 := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
    · let d : ℝ := Real.log (1 + h / X * Real.exp (-u))
      have hfactor : ∀ x : ℝ, G x u =
          ((W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
            Complex.exp ((1 / 2 + η : ℂ) * (d : ℂ))) *
          ((sincC ((ρ : ℂ) * (((1 / 2 + η : ℝ) : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
            (sincC ((ρ : ℂ) * (((1 / 2 + η : ℝ) : ℂ) - (x : ℂ) * Complex.I))) ^ m *
            Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ)))) := by
        intro x
        dsimp [G, shiftPow, d]
        have hexp_s : Complex.exp (((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
            (Real.log (1 + h / X * Real.exp (-u)) : ℂ)) =
            Complex.exp ((1 / 2 + η : ℂ) * (Real.log (1 + h / X * Real.exp (-u)) : ℂ)) *
            Complex.exp (-((x : ℂ) * Complex.I * (Real.log (1 + h / X * Real.exp (-u)) : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp_s]
        push_cast; ring
      simp_rw [hfactor]
      rw [integral_const_mul]
      have hd : 2 * (m : ℝ) * ρ < d := by
        have h2mρ : 2 * (m : ℝ) * ρ = 1 / (12 * X) := by
          rw [mul_assoc, hmρ]; field_simp [hXpos.ne']; ring
        rw [h2mρ]
        let a : ℝ := h / X * Real.exp (-u)
        have ha_pos : 0 < a := by dsimp [a]; positivity
        have he_ge : (1 / 3 : ℝ) ≤ Real.exp (-u) := by
          have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
          have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
          linarith
        have ha_ge : 1 / (3 * X) ≤ a := by
          dsimp [a]
          have h1 : 1 / X ≤ h / X := div_le_div_of_nonneg_right hh hXpos.le
          calc
            1 / (3 * X) = (1 / X) * (1 / 3) := by ring
            _ ≤ (h / X) * Real.exp (-u) := mul_le_mul h1 he_ge (by norm_num) (by positivity)
        have ha_le : a ≤ 1 := by
          dsimp [a]
          have he_le : Real.exp (-u) ≤ 2 := by
            have h1 : Real.exp (-u) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr (by linarith [hu.1])
            have h2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
              have := Real.exp_one_lt_d9
              have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ 2 ^ 4 := by
                rw [← Real.exp_nat_mul]
                have : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
                rw [this]; linarith
              exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
            linarith
          have hhx : h / X ≤ 1 / 24 := by rw [div_le_div_iff₀ hXpos (by norm_num)]; linarith
          nlinarith
        have hlog_ge : a / 2 ≤ d := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + a)
          have h2 : a / 2 ≤ 1 - (1 + a)⁻¹ := by
            have h1a : 0 < 1 + a := by linarith
            rw [show 1 - (1 + a)⁻¹ = a / (1 + a) by field_simp [h1a.ne']; ring]
            exact div_le_div_of_nonneg_left ha_pos.le h1a (by linarith)
          exact h2.trans h1
        have hhalf : 1 / (3 * X) / 2 = 1 / (6 * X) := by ring
        have hstep : 1 / (12 * X) < 1 / (6 * X) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      rw [sincC_parseval_zero hm hρ (1 / 2 + η) τ d hd, mul_zero]
    · simp [G, hsuppW u hu]
  simp_rw [hinner, integral_zero]

private lemma hasDerivAt_comp_add_const {g : ℝ → ℂ} {x τ : ℝ}
    (hg : DifferentiableAt ℝ g (x + τ)) :
    HasDerivAt (fun y : ℝ => g (y + τ)) (deriv g (x + τ)) x := by
  have h1 : HasDerivAt (fun y : ℝ => g (y + τ)) ((1 : ℝ) • deriv g (x + τ)) x :=
    hg.hasDerivAt.scomp x ((hasDerivAt_id x).add_const τ)
  rwa [one_smul] at h1

private lemma hasDerivAt_comp_neg_c {g : ℝ → ℂ} {x : ℝ}
    (hg : DifferentiableAt ℝ g (-x)) :
    HasDerivAt (fun y : ℝ => g (-y)) (-(deriv g (-x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => g (-y)) ((-1 : ℝ) • deriv g (-x)) x :=
    hg.hasDerivAt.scomp x (hasDerivAt_neg x)
  rwa [neg_one_smul] at h1

private lemma hasDerivAt_triple_mul_bound {f₁ f₂ f₃ : ℝ → ℂ} {x M₁ M₂ M₃ D₁ D₂ D₃ : ℝ}
    (hd₁ : DifferentiableAt ℝ f₁ x) (hd₂ : DifferentiableAt ℝ f₂ x) (hd₃ : DifferentiableAt ℝ f₃ x)
    (hf₁ : ‖f₁ x‖ ≤ M₁) (hf₂ : ‖f₂ x‖ ≤ M₂) (hf₃ : ‖f₃ x‖ ≤ M₃)
    (hD₁ : ‖deriv f₁ x‖ ≤ D₁) (hD₂ : ‖deriv f₂ x‖ ≤ D₂) (hD₃ : ‖deriv f₃ x‖ ≤ D₃)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂) :
    DifferentiableAt ℝ (fun y => f₁ y * f₂ y * f₃ y) x ∧
    ‖deriv (fun y => f₁ y * f₂ y * f₃ y) x‖ ≤ D₁ * M₂ * M₃ + M₁ * D₂ * M₃ + M₁ * M₂ * D₃ := by
  have hp : HasDerivAt (fun y => f₁ y * f₂ y * f₃ y)
      ((deriv f₁ x * f₂ x + f₁ x * deriv f₂ x) * f₃ x + (f₁ x * f₂ x) * deriv f₃ x) x :=
    (hd₁.hasDerivAt.mul hd₂.hasDerivAt).mul hd₃.hasDerivAt
  refine ⟨hp.differentiableAt, ?_⟩
  rw [hp.deriv]
  have hrew : (deriv f₁ x * f₂ x + f₁ x * deriv f₂ x) * f₃ x + (f₁ x * f₂ x) * deriv f₃ x =
      (deriv f₁ x * f₂ x * f₃ x + f₁ x * deriv f₂ x * f₃ x) + f₁ x * f₂ x * deriv f₃ x := by ring
  rw [hrew]
  have ht1 : ‖deriv f₁ x * f₂ x * f₃ x‖ ≤ D₁ * M₂ * M₃ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hD₁ hf₂ (norm_nonneg _) hD₁0) hf₃ (norm_nonneg _) (mul_nonneg hD₁0 hM₂)
  have ht2 : ‖f₁ x * deriv f₂ x * f₃ x‖ ≤ M₁ * D₂ * M₃ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hf₁ hD₂ (norm_nonneg _) hM₁) hf₃ (norm_nonneg _) (mul_nonneg hM₁ hD₂0)
  have ht3 : ‖f₁ x * f₂ x * deriv f₃ x‖ ≤ M₁ * M₂ * D₃ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hf₁ hf₂ (norm_nonneg _) hM₁) hD₃ (norm_nonneg _) (mul_nonneg hM₁ hM₂)
  linarith [norm_add_le (deriv f₁ x * f₂ x * f₃ x + f₁ x * deriv f₂ x * f₃ x) (f₁ x * f₂ x * deriv f₃ x),
    norm_add_le (deriv f₁ x * f₂ x * f₃ x) (f₁ x * deriv f₂ x * f₃ x)]

lemma hasDerivAt_and_norm_deriv_psiKernel_x {r m : ℕ} {δ η X h : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (τ x : ℝ) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    DifferentiableAt ℝ (psiKernel W m ρ η X h τ) x ∧
    ‖deriv (psiKernel W m ρ η X h τ) x‖ ≤ 800 * (1 + h) * X ^ (2 * η) := by
  intro ρ W
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [hmρ, abs_of_pos (by linarith)]
      have h1 : 1 / (24 * X) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  let f₁ : ℝ → ℂ := fun y => (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + ((y + τ : ℝ) : ℂ) * Complex.I))) ^ m
  let f₂ : ℝ → ℂ := fun y => (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) - (y : ℂ) * Complex.I))) ^ m
  let f₃ : ℝ → ℂ := fun y => oscKernel W η X h y τ
  let g : ℝ → ℂ := fun u => (sincC ((ρ : ℂ) * (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I))) ^ m
  have hdg : ∀ u : ℝ, DifferentiableAt ℝ g u ∧ ‖deriv g u‖ ≤ 1 / (12 * X) := by
    intro u
    have hd := hasDerivAt_sincC_pow_vertical m ρ (1 / 2 + η) u
    refine ⟨hd.differentiableAt, ?_⟩
    have hbd := norm_deriv_sincC_pow_vertical_le_exp (by omega : 1 ≤ m) hρ (1 / 2 + η) u
    calc
      ‖deriv g u‖ ≤ (m : ℝ) * ρ * Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) := hbd
      _ ≤ (m : ℝ) * ρ * 2 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (1 / (24 * X)) * 2 := by rw [hmρ]
      _ = 1 / (12 * X) := by ring
  have hf₁_eq : f₁ = fun y => g (y + τ) := by funext y; dsimp [f₁, g]; push_cast; rfl
  have hf₂_eq : f₂ = fun y => g (-y) := by funext y; dsimp [f₂, g]; congr 4; push_cast; ring
  have hd₁ : HasDerivAt f₁ (deriv g (x + τ)) x := by
    rw [hf₁_eq]; exact hasDerivAt_comp_add_const (hdg (x + τ)).1
  have hd₂ : HasDerivAt f₂ (-(deriv g (-x))) x := by
    rw [hf₂_eq]; exact hasDerivAt_comp_neg_c (hdg (-x)).1
  have hd₃_pair := hasDerivAt_and_norm_deriv_oscKernel_x (r := r) hδ hδ4 hη hηu hX1 (by linarith : 0 < h) x τ
  have hf₁_le : ‖f₁ x‖ ≤ 2 := by
    rw [hf₁_eq]; exact (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (x + τ)).trans hexp_le
  have hf₂_le : ‖f₂ x‖ ≤ 2 := by
    rw [hf₂_eq]; exact (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) (-x)).trans hexp_le
  have hhX : 1 + h / X ≤ 2 := by
    have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
    linarith
  have hf₃_le : ‖f₃ x‖ ≤ 80 * X ^ (1 + 2 * η) := by
    have h1 := norm_oscKernel_le (r := r) hδ hδ4 hη hηu hX1 (by linarith : 0 < h) x τ
    calc
      ‖f₃ x‖ ≤ 40 * (1 + h / X) * X ^ (1 + 2 * η) := h1
      _ ≤ 40 * 2 * X ^ (1 + 2 * η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 80 * X ^ (1 + 2 * η) := by ring
  have hdf₃_le : ‖deriv f₃ x‖ ≤ 160 * h * X ^ (2 * η) := by
    have hXsplit : X ^ (1 + 2 * η) = X * X ^ (2 * η) := by
      rw [Real.rpow_add hXpos, Real.rpow_one]
    calc
      ‖deriv f₃ x‖ ≤ 80 * (h / X) * (1 + h / X) * X ^ (1 + 2 * η) := hd₃_pair.2
      _ ≤ 80 * (h / X) * 2 * X ^ (1 + 2 * η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhX (by positivity)) (by positivity)
      _ = 160 * h * X ^ (2 * η) := by rw [hXsplit]; field_simp [hXpos.ne']; ring
  have hcomb := hasDerivAt_triple_mul_bound (D₁ := 1 / (12 * X)) (D₂ := 1 / (12 * X))
    hd₁.differentiableAt hd₂.differentiableAt hd₃_pair.1
    hf₁_le hf₂_le hf₃_le
    (by rw [hd₁.deriv]; exact (hdg (x + τ)).2)
    (by rw [hd₂.deriv, norm_neg]; exact (hdg (-x)).2)
    hdf₃_le (by norm_num) (by norm_num) (by positivity) (by positivity)
  have hpsi_eq : psiKernel W m ρ η X h τ = fun y => f₁ y * f₂ y * f₃ y := rfl
  rw [hpsi_eq]
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  have hXsplit : X ^ (1 + 2 * η) / X = X ^ (2 * η) := by
    rw [Real.rpow_add hXpos, Real.rpow_one, mul_div_cancel_left₀ _ hXpos.ne']
  have hnum : 1 / (12 * X) * 2 * (80 * X ^ (1 + 2 * η)) +
      2 * (1 / (12 * X)) * (80 * X ^ (1 + 2 * η)) +
      2 * 2 * (160 * h * X ^ (2 * η)) =
      (80 / 3) * (X ^ (1 + 2 * η) / X) + 640 * h * X ^ (2 * η) := by ring
  rw [hnum, hXsplit]
  nlinarith [Real.rpow_pos_of_pos hXpos (2 * η)]

lemma psiKernel_tail_integral_le {r m : ℕ} {δ η X h U : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (hU : 2 ≤ U) (τ : ℝ) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    ∫ x in {x : ℝ | U ≤ |x|}, ‖psiKernel W m ρ η X h τ x‖ ≤
      320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) := by
  intro ρ W
  have hXpos : 0 < X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hUpos : 0 < U := by linarith
  have hint_psi : IntegrableOn (fun x : ℝ => ‖psiKernel W m ρ η X h τ x‖) {x : ℝ | U ≤ |x|} :=
    (psiKernel_integrable_x hm hδ hδ4 hη hηu hh hX τ).norm.integrableOn
  have hpow_int_pos : IntegrableOn (fun x : ℝ => x ^ (-(m : ℝ))) (Set.Ici U) := by
    have hlt : -(m : ℝ) < -1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact (integrableOn_Ioi_rpow_of_lt hlt hUpos).congr_set_ae Ioi_ae_eq_Ici.symm
  have hpow_int : IntegrableOn (fun x : ℝ => |x| ^ (-(m : ℝ))) {x : ℝ | U ≤ |x|} := by
    have hset : {x : ℝ | U ≤ |x|} = Set.Iic (-U) ∪ Set.Ici U := by
      ext x; simp [le_abs]
      constructor
      · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
      · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
    rw [hset]
    have hp1 : IntegrableOn (fun x : ℝ => |x| ^ (-(m : ℝ))) (Set.Ici U) := by
      refine hpow_int_pos.congr_fun (fun x hx => ?_) measurableSet_Ici
      rw [abs_of_nonneg (by linarith [Set.mem_Ici.mp hx])]
    have hp2 : IntegrableOn (fun x : ℝ => |x| ^ (-(m : ℝ))) (Set.Iic (-U)) := by
      rw [← integrable_indicator_iff measurableSet_Iic]
      rw [← integrable_indicator_iff measurableSet_Ici] at hp1
      have hneg := hp1.comp_neg
      refine hneg.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Set.Iic (-U)
      · have hx' : -x ∈ Set.Ici U := by simp at hx ⊢; linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', abs_neg]
      · have hx' : -x ∉ Set.Ici U := by simp at hx ⊢; linarith
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    exact hp2.union hp1
  have hpt : ∀ x ∈ {x : ℝ | U ≤ |x|},
      ‖psiKernel W m ρ η X h τ x‖ ≤
        (160 * X ^ (1 + 2 * η) * (2 / ρ) ^ m) * |x| ^ (-(m : ℝ)) := by
    intro x hx
    have habs : U ≤ |x| := hx
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; linarith
    have h1 := norm_psiKernel_le_div (r := r) hm hδ hδ4 hη hηu hh hX τ hx_ne
    have hdiv : (2 / (ρ * |x|)) ^ m = (2 / ρ) ^ m * |x| ^ (-(m : ℝ)) := by
      rw [show 2 / (ρ * |x|) = (2 / ρ) * |x|⁻¹ by ring, mul_pow,
        Real.rpow_neg (abs_nonneg x), Real.rpow_natCast, inv_pow]
    have h1' : ‖psiKernel W m ρ η X h τ x‖ ≤ 160 * X ^ (1 + 2 * η) * (2 / (ρ * |x|)) ^ m := h1
    rw [hdiv, ← mul_assoc] at h1'
    exact h1'
  have hle1 : ∫ x in {x : ℝ | U ≤ |x|}, ‖psiKernel W m ρ η X h τ x‖ ≤
      (160 * X ^ (1 + 2 * η) * (2 / ρ) ^ m) * ∫ x in {x : ℝ | U ≤ |x|}, |x| ^ (-(m : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_psi (hpow_int.const_mul _)
      (measurableSet_le measurable_const continuous_abs.measurable) hpt
  have htail : ∫ x in {x : ℝ | U ≤ |x|}, |x| ^ (-(m : ℝ)) ≤ 2 * U ^ (1 - (m : ℝ)) := by
    have hset : {x : ℝ | U ≤ |x|} = Set.Iic (-U) ∪ Set.Ici U := by
      ext x; simp [le_abs]
      constructor
      · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
      · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
    have hdisj : Disjoint (Set.Iic (-U)) (Set.Ici U) := by
      rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; linarith
    have hp1 : IntegrableOn (fun x : ℝ => |x| ^ (-(m : ℝ))) (Set.Ici U) :=
      hpow_int.mono_set (by rw [hset]; exact Set.subset_union_right)
    have hp2 : IntegrableOn (fun x : ℝ => |x| ^ (-(m : ℝ))) (Set.Iic (-U)) :=
      hpow_int.mono_set (by rw [hset]; exact Set.subset_union_left)
    have hneg_eq : ∫ x in Set.Iic (-U), |x| ^ (-(m : ℝ)) = ∫ x in Set.Ici U, |x| ^ (-(m : ℝ)) := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self (Set.indicator (Set.Iic (-U)) (fun x : ℝ => |x| ^ (-(m : ℝ))))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : U ≤ x
      · have hx1 : -x ∈ Set.Iic (-U) := by simp; linarith
        have hx2 : x ∈ Set.Ici U := hx
        rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, abs_neg]
      · have hx1 : -x ∉ Set.Iic (-U) := by simp; linarith
        have hx2 : x ∉ Set.Ici U := hx
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
    rw [hset, setIntegral_union hdisj measurableSet_Ici hp2 hp1, hneg_eq, ← two_mul]
    have hpos_eq : ∫ x in Set.Ici U, |x| ^ (-(m : ℝ)) = ∫ x in Set.Ioi U, x ^ (-(m : ℝ)) := by
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hx])]
    rw [hpos_eq, integral_Ioi_rpow_of_lt (by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith) hUpos]
    have hden : 1 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have heq : -U ^ (-(m : ℝ) + 1) / (-(m : ℝ) + 1) = U ^ (1 - (m : ℝ)) / ((m : ℝ) - 1) := by
      have hne : (m : ℝ) - 1 ≠ 0 := by linarith
      have hne' : -(m : ℝ) + 1 ≠ 0 := by linarith
      rw [show -(m : ℝ) + 1 = 1 - (m : ℝ) by ring, show (1 - (m : ℝ)) = -((m : ℝ) - 1) by ring]
      field_simp [hne]
    rw [heq]
    have hdiv : U ^ (1 - (m : ℝ)) / ((m : ℝ) - 1) ≤ U ^ (1 - (m : ℝ)) :=
      div_le_self (by positivity) hden
    linarith
  calc
    ∫ x in {x : ℝ | U ≤ |x|}, ‖psiKernel W m ρ η X h τ x‖
      ≤ (160 * X ^ (1 + 2 * η) * (2 / ρ) ^ m) * (2 * U ^ (1 - (m : ℝ))) :=
        hle1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) := by ring

/-! ### Part 2: Integration by parts against the square-twisted reciprocal Ratios hypothesis -/

lemma cpow_twist_split {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x τ : ℝ) :
    ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
      ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) =
    ((k : ℂ) ^ (-2 * Complex.I * (τ : ℂ))) *
      (((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  have hlne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlpos.ne'
  have hdivne : ((l : ℂ) / (k : ℂ)) ≠ 0 := div_ne_zero hlne hkne
  have hlog_k : Complex.log (k : ℂ) = (Real.log (k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hkpos.le]
  have hlog_l : Complex.log (l : ℂ) = (Real.log (l : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hlpos.le]
  have hlog_div : Complex.log ((l : ℂ) / (k : ℂ)) = (Real.log ((l : ℝ) / (k : ℝ)) : ℂ) := by
    have heq : (l : ℂ) / (k : ℂ) = (((l : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.ofReal_log (by positivity)]
  rw [Complex.cpow_def_of_ne_zero hkne, Complex.cpow_def_of_ne_zero hlne,
    Complex.cpow_def_of_ne_zero hkne, Complex.cpow_def_of_ne_zero hdivne,
    ← Complex.exp_add, ← Complex.exp_add, hlog_k, hlog_l, hlog_div,
    Real.log_div hlpos.ne' hkpos.ne']
  congr 1; push_cast; ring

lemma ratios_ibp_on_pos_interval {η ω ε C_R U₀ U A B δ_z M₀ M₁ : ℝ} {k l : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hωu : ω ≤ 1 / 2) (hε : 0 < ε) (hCR : 0 < C_R)
    (hU₀ : 2 ≤ U₀) (hU₀U : U₀ ≤ U) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hδz : 0 < δ_z)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ_z ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (a b : ℂ) (ha : a.re = η) (hb : b.re = η)
    (hRat : ∀ y ∈ Set.Icc U₀ U,
      ‖(∫ x in (0 : ℝ)..y,
          ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
            (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
              riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))) -
        (if k = l then (y : ℂ) * (riemannZeta (1 + (a + b)) / riemannZeta (2 + 2 * (a + b))) else 0)‖ ≤
        C_R * y ^ (1 - ω + ε) * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B)
    {Ψ : ℝ → ℂ} (hΨ_diff : ∀ x : ℝ, DifferentiableAt ℝ Ψ x)
    (_hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁)
    (hM₀ : ∀ x : ℝ, ‖Ψ x‖ ≤ M₀) (hM₁ : ∀ x : ℝ, ‖deriv Ψ x‖ ≤ M₁) :
    let f : ℝ → ℂ := fun x =>
      ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
        (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
          riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))
    let Dval : ℂ := riemannZeta (1 + (a + b)) / riemannZeta (2 + 2 * (a + b))
    ‖(∫ x in U₀..U, f x * Ψ x) - (if k = l then Dval * ∫ x in U₀..U, Ψ x else 0)‖ ≤
      C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B *
        (2 * U ^ (1 - ω + ε) * M₀ + U ^ (2 - ω + ε) * M₁) := by
  intro f Dval
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hdivne : ((l : ℂ) / (k : ℂ)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hlpos.ne') (Complex.ofReal_ne_zero.mpr hkpos.ne')
  have hUpos : 0 < U := by linarith
  have hU₀pos : 0 < U₀ := by linarith
  -- Continuity of `f` on `ℝ` via zero-freeness of `ζ` on `Re z = 1/2 + η`
  have hdiff_iz : DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
    differentiableOn_invZeta fun z hz hne => hzero z hz.le hne
  have hopen : IsOpen {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hiz_line : ∀ c : ℂ, c.re = η → ∀ sgn : ℝ,
      Continuous (fun x : ℝ => (riemannZeta (1 / 2 + c + ((sgn * x : ℝ) : ℂ) * Complex.I))⁻¹) := by
    intro c hc sgn
    have heq : (fun x : ℝ => (riemannZeta (1 / 2 + c + ((sgn * x : ℝ) : ℂ) * Complex.I))⁻¹) =
        fun x : ℝ => invZeta (1 / 2 + c + ((sgn * x : ℝ) : ℂ) * Complex.I) := by
      funext x
      have hne1 : (1 / 2 + c + ((sgn * x : ℝ) : ℂ) * Complex.I) ≠ 1 := by
        intro h; have hre := congrArg Complex.re h; simp [hc] at hre; linarith
      exact (invZeta_of_ne_one hne1).symm
    rw [heq, continuous_iff_continuousAt]
    intro x
    have hmem : (1 / 2 + c + ((sgn * x : ℝ) : ℂ) * Complex.I) ∈ {s : ℂ | 1 / 2 + η - δ_z < s.re} := by
      change 1 / 2 + η - δ_z < (1 / 2 + c + ((sgn * x : ℝ) : ℂ) * Complex.I).re
      simp [hc]; linarith
    exact ContinuousAt.comp (g := invZeta)
      (f := fun y : ℝ => 1 / 2 + c + ((sgn * y : ℝ) : ℂ) * Complex.I)
      (hdiff_iz.differentiableAt (hopen.mem_nhds hmem)).continuousAt
      (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).continuousAt
  have hf_cont : Continuous f := by
    have hpow : Continuous (fun x : ℝ => ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ))) := by
      have heq : (fun x : ℝ => ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ))) =
          fun x : ℝ => Complex.exp (Complex.log ((l : ℂ) / (k : ℂ)) * (2 * Complex.I * (x : ℂ))) := by
        funext x; exact Complex.cpow_def_of_ne_zero hdivne _
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
    have hc1 : Continuous (fun x : ℝ => (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I))⁻¹) := by
      simpa using hiz_line a ha 1
    have hc2 : Continuous (fun x : ℝ => (riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))⁻¹) := by
      simpa using hiz_line b hb (-1)
    have hfeq : f = fun x : ℝ => ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ)) *
        ((riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I))⁻¹ *
          (riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))⁻¹) := by
      funext x; dsimp [f]; rw [div_eq_mul_inv, mul_inv]
    rw [hfeq]
    exact hpow.mul (hc1.mul hc2)
  let c : ℂ := if k = l then Dval else 0
  let u : ℝ → ℂ := fun y => (∫ x in (0 : ℝ)..y, f x) - (y : ℂ) * c
  let u' : ℝ → ℂ := fun y => f y - c
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (u' y) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, f x) (f y) y :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hf_cont.continuousAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const c
    exact h1.sub h2
  have hu'_int : IntervalIntegrable u' volume U₀ U :=
    (hf_cont.sub continuous_const).intervalIntegrable U₀ U
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun x => (hΨ_diff x).continuousAt
  have hdΨ_int : IntervalIntegrable (deriv Ψ) volume U₀ U := by
    have hconst : IntervalIntegrable (fun _ : ℝ => M₁) volume U₀ U := intervalIntegrable_const
    exact hconst.mono_fun' (aestronglyMeasurable_deriv Ψ volume).restrict
      (Filter.Eventually.of_forall fun x => hM₁ x)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (u' := u') (v := Ψ) (v' := deriv Ψ) (a := U₀) (b := U)
    (fun x _ => hu_deriv x) (fun x _ => (hΨ_diff x).hasDerivAt) hu'_int hdΨ_int
  have hlhs_eq : ∫ x in U₀..U, u' x * Ψ x =
      (∫ x in U₀..U, f x * Ψ x) - (if k = l then Dval * ∫ x in U₀..U, Ψ x else 0) := by
    have hsub : (fun x : ℝ => u' x * Ψ x) = fun x => f x * Ψ x - c * Ψ x := by
      funext x; dsimp [u']; ring
    have hint_fΨ : IntervalIntegrable (fun x : ℝ => f x * Ψ x) volume U₀ U :=
      (hf_cont.mul hΨ_cont).intervalIntegrable U₀ U
    have hint_cΨ : IntervalIntegrable (fun x : ℝ => c * Ψ x) volume U₀ U :=
      (continuous_const.mul hΨ_cont).intervalIntegrable U₀ U
    rw [hsub, intervalIntegral.integral_sub hint_fΨ hint_cΨ, intervalIntegral.integral_const_mul]
    congr 1
    dsimp [c]; split_ifs <;> simp
  have hrew : (∫ x in U₀..U, f x * Ψ x) - (if k = l then Dval * ∫ x in U₀..U, Ψ x else 0) =
      u U * Ψ U - u U₀ * Ψ U₀ - ∫ x in U₀..U, u x * deriv Ψ x := by
    rw [← hlhs_eq]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact eq_sub_iff_add_eq.mp hibp)
  rw [hrew]
  -- Uniform bound on `‖u y‖` for `y ∈ [U₀, U]`
  let E_c : ℝ := C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B
  have hEc_nn : 0 ≤ E_c := by dsimp [E_c]; positivity
  have hexp_nn : 0 ≤ 1 - ω + ε := by linarith
  have hu_bd : ∀ y ∈ Set.Icc U₀ U, ‖u y‖ ≤ E_c * U ^ (1 - ω + ε) := by
    intro y hy
    have h1 := hRat y hy
    have h1' : ‖u y‖ ≤ C_R * y ^ (1 - ω + ε) * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B := by
      dsimp [u, c]; split_ifs at h1 ⊢ <;> simpa [f, Dval] using h1
    have hyU : y ^ (1 - ω + ε) ≤ U ^ (1 - ω + ε) :=
      Real.rpow_le_rpow (by linarith [hy.1]) hy.2 hexp_nn
    calc
      ‖u y‖ ≤ E_c * y ^ (1 - ω + ε) := by dsimp [E_c]; linarith
      _ ≤ E_c * U ^ (1 - ω + ε) := mul_le_mul_of_nonneg_left hyU hEc_nn
  have hb1 : ‖u U * Ψ U‖ ≤ E_c * U ^ (1 - ω + ε) * M₀ := by
    rw [norm_mul]
    exact mul_le_mul (hu_bd U ⟨hU₀U, le_rfl⟩) (hM₀ U) (norm_nonneg _) (by positivity)
  have hb2 : ‖u U₀ * Ψ U₀‖ ≤ E_c * U ^ (1 - ω + ε) * M₀ := by
    rw [norm_mul]
    exact mul_le_mul (hu_bd U₀ ⟨le_rfl, hU₀U⟩) (hM₀ U₀) (norm_nonneg _) (by positivity)
  have hb3 : ‖∫ x in U₀..U, u x * deriv Ψ x‖ ≤ E_c * U ^ (2 - ω + ε) * M₁ := by
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := U₀) (b := U) (C := E_c * U ^ (1 - ω + ε) * M₁)
      (f := fun x => u x * deriv Ψ x) fun x hx => by
        rw [Set.uIoc_of_le hU₀U] at hx
        rw [norm_mul]
        exact mul_le_mul (hu_bd x ⟨hx.1.le, hx.2⟩) (hM₁ x) (norm_nonneg _) (by positivity)
    have hlen : |U - U₀| ≤ U := by rw [abs_of_nonneg (by linarith)]; linarith
    have hU2 : U ^ (1 - ω + ε) * U = U ^ (2 - ω + ε) := by
      conv_rhs => rw [show (2 - ω + ε : ℝ) = (1 - ω + ε) + 1 by ring,
        Real.rpow_add hUpos, Real.rpow_one]
    calc
      ‖∫ x in U₀..U, u x * deriv Ψ x‖
        ≤ (E_c * U ^ (1 - ω + ε) * M₁) * |U - U₀| := hbd_int
      _ ≤ (E_c * U ^ (1 - ω + ε) * M₁) * U := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = E_c * (U ^ (1 - ω + ε) * U) * M₁ := by ring
      _ = E_c * U ^ (2 - ω + ε) * M₁ := by rw [hU2]
  have htri : ‖u U * Ψ U - u U₀ * Ψ U₀ - ∫ x in U₀..U, u x * deriv Ψ x‖ ≤
      ‖u U * Ψ U‖ + ‖u U₀ * Ψ U₀‖ + ‖∫ x in U₀..U, u x * deriv Ψ x‖ := by
    linarith [norm_sub_le (u U * Ψ U - u U₀ * Ψ U₀) (∫ x in U₀..U, u x * deriv Ψ x),
      norm_sub_le (u U * Ψ U) (u U₀ * Ψ U₀)]
  calc
    ‖u U * Ψ U - u U₀ * Ψ U₀ - ∫ x in U₀..U, u x * deriv Ψ x‖
      ≤ E_c * U ^ (1 - ω + ε) * M₀ + E_c * U ^ (1 - ω + ε) * M₀ + E_c * U ^ (2 - ω + ε) * M₁ := by
        linarith
    _ = E_c * (2 * U ^ (1 - ω + ε) * M₀ + U ^ (2 - ω + ε) * M₁) := by ring

lemma ratios_main_region_tau_bound {r m k l : ℕ}
    {η ω θ ν A B ε C_R δ_z δ X h U₀ U τ : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hωu : ω ≤ 1 / 2) (hε : 0 < ε) (hCR : 0 < C_R)
    (hθ : 0 < θ) (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδz : 0 < δ_z)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ_z ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hRat_all : ∀ V : ℝ, 2 ≤ V →
      ∀ a b : ℂ, a.re = η → b.re = η → |a.im| ≤ V ^ θ → |b.im| ≤ V ^ θ →
      ∀ k' l' : ℕ, 1 ≤ k' → 1 ≤ l' → (k' : ℝ) ≤ V ^ ν → (l' : ℝ) ≤ V ^ ν →
        ‖(∫ x in (0 : ℝ)..V,
            ((l' : ℂ) / (k' : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
              (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
                riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))) -
          (if k' = l' then (V : ℂ) * (riemannZeta (1 + (a + b)) / riemannZeta (2 + 2 * (a + b))) else 0)‖ ≤
          C_R * V ^ (1 - ω + ε) * ((k' : ℝ) * (l' : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (hU₀ : 2 ≤ U₀) (hU₀U : U₀ ≤ U)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkU : (k : ℝ) ≤ U₀ ^ ν) (hlU : (l : ℝ) ≤ U₀ ^ ν)
    (hτU : |τ| ≤ U₀ ^ θ) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    let F : ℝ → ℂ := fun x =>
      invZeta ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) *
      invZeta ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
      ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
      ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
      psiKernel W m ρ η X h τ x
    ‖(∫ x in U₀..U, F x) + (∫ x in (-U)..(-U₀), F x)‖ ≤
      2 * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |τ|) ^ B *
        (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) +
      2 * (1 + 1 / (2 * η)) *
        (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := by
  intro ρ W F
  have hXpos : 0 < X := by linarith
  have hU₀pos : 0 < U₀ := by linarith
  have hUpos : 0 < U := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let Ψ : ℝ → ℂ := psiKernel W m ρ η X h τ
  let a₁ : ℂ := (η : ℂ) + (τ : ℂ) * Complex.I
  let b₁ : ℂ := (η : ℂ)
  have ha₁ : a₁.re = η := by simp [a₁]
  have hb₁ : b₁.re = η := by simp [b₁]
  have hab_eq : a₁ + b₁ = (2 * η : ℂ) + (τ : ℂ) * Complex.I := by dsimp [a₁, b₁]; ring
  have hba_eq : b₁ + a₁ = a₁ + b₁ := add_comm _ _
  let Dval : ℂ := riemannZeta (1 + (a₁ + b₁)) / riemannZeta (2 + 2 * (a₁ + b₁))
  let f₁ : ℝ → ℂ := fun x =>
    ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
      (riemannZeta (1 / 2 + a₁ + (x : ℂ) * Complex.I) *
        riemannZeta (1 / 2 + b₁ + ((-x : ℝ) : ℂ) * Complex.I))
  let f₂ : ℝ → ℂ := fun x =>
    ((k : ℂ) / (l : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
      (riemannZeta (1 / 2 + b₁ + (x : ℂ) * Complex.I) *
        riemannZeta (1 / 2 + a₁ + ((-x : ℝ) : ℂ) * Complex.I))
  let ph : ℂ := (k : ℂ) ^ (-2 * Complex.I * (τ : ℂ))
  have hph_norm : ‖ph‖ = 1 := by
    dsimp [ph]
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < k)]
    have hre : (-2 * Complex.I * (τ : ℂ)).re = 0 := by simp
    rw [hre, Real.rpow_zero]
  have hF_pos : ∀ x : ℝ, F x = ph * (f₁ x * Ψ x) := by
    intro x
    dsimp [F, ph, f₁, Ψ, a₁, b₁]
    have hs1 : ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) ≠ 1 := by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    have hs2 : ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) ≠ 1 := by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    have ha_arg : (1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I =
        1 / 2 + ((η : ℂ) + (τ : ℂ) * Complex.I) + (x : ℂ) * Complex.I := by push_cast; ring
    have hb_arg : (1 / 2 + η : ℂ) - (x : ℂ) * Complex.I =
        1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [invZeta_of_ne_one hs1, invZeta_of_ne_one hs2, ha_arg, hb_arg]
    have htw := cpow_twist_split hk hl x τ
    calc
      (riemannZeta (1 / 2 + ((η : ℂ) + (τ : ℂ) * Complex.I) + (x : ℂ) * Complex.I))⁻¹ *
          (riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))⁻¹ *
          (k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ)) *
          (l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ)) * Ψ x
        = ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ)) *
            (l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
            ((riemannZeta (1 / 2 + ((η : ℂ) + (τ : ℂ) * Complex.I) + (x : ℂ) * Complex.I))⁻¹ *
              (riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))⁻¹ * Ψ x) := by ring
      _ = ((k : ℂ) ^ (-2 * Complex.I * (τ : ℂ)) *
            (((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ)))) *
            ((riemannZeta (1 / 2 + ((η : ℂ) + (τ : ℂ) * Complex.I) + (x : ℂ) * Complex.I))⁻¹ *
              (riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))⁻¹ * Ψ x) := by rw [htw]
      _ = ((k : ℂ) ^ (-2 * Complex.I * (τ : ℂ))) *
            ((((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
              (riemannZeta (1 / 2 + ((η : ℂ) + (τ : ℂ) * Complex.I) + (x : ℂ) * Complex.I) *
                riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) * Ψ x) := by
          rw [div_eq_mul_inv (a := ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * (x : ℂ))), mul_inv]; ring
  have hF_neg : ∀ y : ℝ, F (-y) = ph * (f₂ y * Ψ (-y)) := by
    intro y
    rw [hF_pos (-y)]
    congr 1
    dsimp [f₁, f₂]
    have htw_neg : ((l : ℂ) / (k : ℂ)) ^ (2 * Complex.I * ((-y : ℝ) : ℂ)) =
        ((k : ℂ) / (l : ℂ)) ^ (2 * Complex.I * (y : ℂ)) := by
      have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
      have hne1 : ((l : ℂ) / (k : ℂ)) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr hlpos.ne') (Complex.ofReal_ne_zero.mpr hkpos.ne')
      have hne2 : ((k : ℂ) / (l : ℂ)) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr hkpos.ne') (Complex.ofReal_ne_zero.mpr hlpos.ne')
      rw [Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2]
      have h1 : (l : ℂ) / (k : ℂ) = (((l : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (k : ℂ) / (l : ℂ) = (((k : ℝ) / (l : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
        Real.log_div hlpos.ne' hkpos.ne', Real.log_div hkpos.ne' hlpos.ne']
      congr 1; push_cast; ring
    have hneg_neg : -(-y : ℝ) = y := neg_neg y
    rw [htw_neg, hneg_neg, mul_comm (riemannZeta (1 / 2 + a₁ + ((-y : ℝ) : ℂ) * Complex.I))]
  have hI_pos : ∫ x in U₀..U, F x = ph * ∫ x in U₀..U, f₁ x * Ψ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => hF_pos x
  have hI_neg : ∫ x in (-U)..(-U₀), F x = ph * ∫ y in U₀..U, f₂ y * Ψ (-y) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := F) (a := U₀) (b := U)
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => hF_neg y
  -- Apply `ratios_ibp_on_pos_interval` on `[U₀, U]` for `(f₁, Ψ)` and `(f₂, Ψ ∘ neg)`
  have hbd_pos := ratios_ibp_on_pos_interval hη hηu hωu hε hCR hU₀ hU₀U hk hl hA hB hδz hzero
    a₁ b₁ ha₁ hb₁
    (fun y hy => hRat_all y (by linarith [hy.1]) a₁ b₁ ha₁ hb₁
      (by simp [a₁]; exact hτU.trans (Real.rpow_le_rpow hU₀pos.le hy.1 hθ.le))
      (by simp [b₁]; exact Real.rpow_nonneg (by linarith [hy.1]) θ)
      k l hk hl
      (hkU.trans (Real.rpow_le_rpow hU₀pos.le hy.1 hν.le))
      (hlU.trans (Real.rpow_le_rpow hU₀pos.le hy.1 hν.le)))
    (fun x => (hasDerivAt_and_norm_deriv_psiKernel_x (r := r) hm hδ hδ4 hη hηu hh hX τ x).1)
    (by positivity : 0 ≤ 320 * X ^ (1 + 2 * η))
    (by positivity : 0 ≤ 800 * (1 + h) * X ^ (2 * η))
    (fun x => norm_psiKernel_le (r := r) hm hδ hδ4 hη hηu hh hX τ x)
    (fun x => (hasDerivAt_and_norm_deriv_psiKernel_x (r := r) hm hδ hδ4 hη hηu hh hX τ x).2)
  have hΨ_neg_hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Ψ (-t)) (-(deriv Ψ (-y))) y := by
    intro y
    have h1 : HasDerivAt Ψ (deriv Ψ (-y)) (-y) :=
      (hasDerivAt_and_norm_deriv_psiKernel_x (r := r) hm hδ hδ4 hη hηu hh hX τ (-y)).1.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => Ψ (-t)) ((-1 : ℝ) • deriv Ψ (-y)) y :=
      h1.scomp y (hasDerivAt_neg y)
    rwa [neg_one_smul] at hcomp
  have hbd_neg := ratios_ibp_on_pos_interval hη hηu hωu hε hCR hU₀ hU₀U hl hk hA hB hδz hzero
    b₁ a₁ hb₁ ha₁
    (fun y hy => hRat_all y (by linarith [hy.1]) b₁ a₁ hb₁ ha₁
      (by simp [b₁]; exact Real.rpow_nonneg (by linarith [hy.1]) θ)
      (by simp [a₁]; exact hτU.trans (Real.rpow_le_rpow hU₀pos.le hy.1 hθ.le))
      l k hl hk
      (hlU.trans (Real.rpow_le_rpow hU₀pos.le hy.1 hν.le))
      (hkU.trans (Real.rpow_le_rpow hU₀pos.le hy.1 hν.le)))
    (Ψ := fun y => Ψ (-y))
    (fun y => (hΨ_neg_hd y).differentiableAt)
    (by positivity : 0 ≤ 320 * X ^ (1 + 2 * η))
    (by positivity : 0 ≤ 800 * (1 + h) * X ^ (2 * η))
    (fun y => norm_psiKernel_le (r := r) hm hδ hδ4 hη hηu hh hX τ (-y))
    (fun y => by
      rw [(hΨ_neg_hd y).deriv, norm_neg]
      exact (hasDerivAt_and_norm_deriv_psiKernel_x (r := r) hm hδ hδ4 hη hηu hh hX τ (-y)).2)
  -- Simplify `|a₁.im| + |b₁.im| = |τ|` and `l * k = k * l`, `l = k ↔ k = l`, `b₁ + a₁ = a₁ + b₁`
  have him1 : 1 + |a₁.im| + |b₁.im| = 1 + |τ| := by simp [a₁, b₁]
  have him2 : 1 + |b₁.im| + |a₁.im| = 1 + |τ| := by simp [a₁, b₁]
  rw [him1] at hbd_pos
  rw [him2, mul_comm (l : ℝ) (k : ℝ), hba_eq] at hbd_neg
  have hkl_iff : (l = k) ↔ (k = l) := eq_comm
  simp only [hkl_iff] at hbd_neg
  -- Bound the combined `Dval` main term using `psiKernel_integral_eq_zero`!
  have hmain_sum : (∫ x in U₀..U, Ψ x) + (∫ y in U₀..U, Ψ (-y)) =
      -(∫ x in (-U₀)..U₀, Ψ x) - (∫ x in {x : ℝ | U ≤ |x|}, Ψ x) := by
    have hcomp_psi : ∫ y in U₀..U, Ψ (-y) = ∫ x in (-U)..(-U₀), Ψ x :=
      intervalIntegral.integral_comp_neg (f := Ψ) (a := U₀) (b := U)
    rw [hcomp_psi]
    have hΨ_cont : Continuous Ψ := psiKernel_continuous hδ hδ4 hXpos (by linarith) τ
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hΨ_cont.intervalIntegrable (-U) (-U₀)) (hΨ_cont.intervalIntegrable (-U₀) U₀)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hΨ_cont.intervalIntegrable (-U) U₀) (hΨ_cont.intervalIntegrable U₀ U)
    have hfull_U : ∫ x in (-U)..U, Ψ x =
        (∫ x in (-U)..(-U₀), Ψ x) + (∫ x in (-U₀)..U₀, Ψ x) + (∫ x in U₀..U, Ψ x) := by
      rw [← hsplit2, ← hsplit1]
    have hΨ_int : Integrable Ψ volume := psiKernel_integrable_x (r := r) hm hδ hδ4 hη hηu hh hX τ
    have hset_compl : ({x : ℝ | U ≤ |x|} : Set ℝ)ᶜ = Set.Ioo (-U) U := by
      ext x; simp [abs_lt]
    have hadd_compl := integral_add_compl (s := {x : ℝ | U ≤ |x|})
      (measurableSet_le measurable_const continuous_abs.measurable) hΨ_int
    rw [psiKernel_integral_eq_zero (r := r) hm hδ hδ4 hη hηu hh hX τ, hset_compl,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -U ≤ U), hfull_U] at hadd_compl
    linear_combination hadd_compl
  have hmain_bd : ‖(if k = l then Dval * ((∫ x in U₀..U, Ψ x) + (∫ y in U₀..U, Ψ (-y))) else 0)‖ ≤
      2 * (1 + 1 / (2 * η)) *
        (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := by
    split_ifs with hkl
    · rw [hmain_sum, norm_mul]
      have hD_le : ‖Dval‖ ≤ 2 * (1 + 1 / (2 * η)) := by
        dsimp [Dval]; rw [hab_eq]
        have hD := norm_D_le hη τ
        have h1 : (2 * η : ℂ) = ((2 * η : ℝ) : ℂ) := by push_cast; rfl
        rw [h1]
        exact hD
      have hsmall : ‖∫ x in (-U₀)..U₀, Ψ x‖ ≤ 640 * U₀ * X ^ (1 + 2 * η) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -U₀) (b := U₀)
          (C := 320 * X ^ (1 + 2 * η)) (f := Ψ) fun x _ =>
            norm_psiKernel_le (r := r) hm hδ hδ4 hη hηu hh hX τ x
        have hlen : |U₀ - (-U₀)| = 2 * U₀ := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
        rw [hlen] at h1; linarith
      have htail : ‖∫ x in {x : ℝ | U ≤ |x|}, Ψ x‖ ≤
          320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) :=
        (norm_integral_le_integral_norm _).trans
          (psiKernel_tail_integral_le (r := r) hm hδ hδ4 hη hηu hh hX (by linarith) τ)
      have htri : ‖-(∫ x in (-U₀)..U₀, Ψ x) - (∫ x in {x : ℝ | U ≤ |x|}, Ψ x)‖ ≤
          640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) := by
        have h1 := norm_sub_le (-(∫ x in (-U₀)..U₀, Ψ x)) (∫ x in {x : ℝ | U ≤ |x|}, Ψ x)
        rw [norm_neg] at h1; linarith
      exact mul_le_mul hD_le htri (norm_nonneg _) (by positivity)
    · rw [norm_zero]; positivity
  -- Assemble the full sum on `[U₀, U] ∪ [-U, -U₀]`
  rw [hI_pos, hI_neg, ← mul_add, norm_mul, hph_norm, one_mul]
  let E₁ : ℂ := (∫ x in U₀..U, f₁ x * Ψ x) - (if k = l then Dval * ∫ x in U₀..U, Ψ x else 0)
  let E₂ : ℂ := (∫ y in U₀..U, f₂ y * Ψ (-y)) - (if k = l then Dval * ∫ y in U₀..U, Ψ (-y) else 0)
  let M : ℂ := if k = l then Dval * ((∫ x in U₀..U, Ψ x) + (∫ y in U₀..U, Ψ (-y))) else 0
  have hdecomp : (∫ x in U₀..U, f₁ x * Ψ x) + (∫ y in U₀..U, f₂ y * Ψ (-y)) = E₁ + E₂ + M := by
    dsimp [E₁, E₂, M]; split_ifs <;> ring
  rw [hdecomp]
  have htri : ‖E₁ + E₂ + M‖ ≤ ‖E₁‖ + ‖E₂‖ + ‖M‖ := by
    linarith [norm_add_le (E₁ + E₂) M, norm_add_le E₁ E₂]
  have hE1_bd : ‖E₁‖ ≤ C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |τ|) ^ B *
      (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) := by
    have hEq : 2 * U ^ (1 - ω + ε) * (320 * X ^ (1 + 2 * η)) +
        U ^ (2 - ω + ε) * (800 * (1 + h) * X ^ (2 * η)) =
        640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η) := by ring
    dsimp [E₁]; rwa [hEq] at hbd_pos
  have hE2_bd : ‖E₂‖ ≤ C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |τ|) ^ B *
      (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) := by
    have hEq : 2 * U ^ (1 - ω + ε) * (320 * X ^ (1 + 2 * η)) +
        U ^ (2 - ω + ε) * (800 * (1 + h) * X ^ (2 * η)) =
        640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η) := by ring
    dsimp [E₂]; rwa [hEq] at hbd_neg
  linarith

end

end GouChowla
