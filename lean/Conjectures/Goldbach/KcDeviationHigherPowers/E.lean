import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.D


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ rep_arc

lemma rep_arc_VS_periodic (X : ℕ) (θ : ℝ) : VS X (θ + 1) = VS X θ := by
  unfold VS
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, show (n : ℝ) * θ + (n : ℝ) = (n : ℝ) * θ + ((n : ℤ) : ℝ) by push_cast; rfl, e_periodic]

lemma rep_arc_integral_VS_sq_subinterval {X : ℕ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (ha : -(1 / 2 : ℝ) ≤ a₀) (hb : b₀ ≤ 1 / 2) :
    ∫ θ in a₀..b₀, ‖VS X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hcont : Continuous (fun θ : ℝ => ‖VS X θ‖ ^ 2) := (ts_fourier_continuous_VS X).norm.pow 2
  have hmono := intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2))
  have hper : Function.Periodic (fun θ : ℝ => ‖VS X θ‖ ^ 2) 1 := fun θ => by
    dsimp only; rw [rep_arc_VS_periodic]
  have hsh : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), ‖VS X θ‖ ^ 2 = ∫ θ in (0 : ℝ)..1, ‖VS X θ‖ ^ 2 := by
    have h1 := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h2, zero_add] at h1
    exact h1
  exact (hmono.trans_eq hsh).trans (ts_fourier_integral_VS_sq_le X)

lemma rep_arc_norm_e_sub_one (θ : ℝ) : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : (((‖e θ - 1‖ ^ 2 : ℝ)) : ℂ) = (((4 * Real.sin (Real.pi * θ) ^ 2 : ℝ)) : ℂ) := by
    rw [ts_main_four_sin_sq, Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, ← e_neg]
    have h2 := ts_main_e_neg_mul θ
    linear_combination h2
  have h3 : ‖e θ - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    rw [mul_pow, sq_abs]; exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h3

lemma rep_arc_norm_VS_le_inv_sin (X : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    ‖VS X θ‖ ≤ 1 / |Real.sin (Real.pi * θ)| := by
  have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hs
  have h1 := congrArg norm (ts_main_VS_mul X θ)
  rw [norm_mul, rep_arc_norm_e_sub_one] at h1
  have h2 : ‖e (((X : ℝ) + 1) * θ) - e θ‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_e, norm_e]; norm_num
  rw [le_div_iff₀ hpos]
  nlinarith only [h1, h2]

lemma rep_arc_two_abs_le_sin {θ : ℝ} (hθ_half : |θ| ≤ 1 / 2) :
    2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
  have harg_le : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hθ_half]
  have habs_sin : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith only [Real.pi_pos, abs_of_nonneg hge ▸ harg_le]))]
    · have hθneg : 0 < -θ := neg_pos.mpr hlt
      rw [abs_of_neg hlt, show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by linarith only [Real.pi_pos, abs_of_neg hlt ▸ harg_le]))]
  rw [habs_sin]
  have hconc := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |θ|) harg_le
  have h2 : (2 / Real.pi) * (Real.pi * |θ|) = 2 * |θ| := by field_simp [Real.pi_ne_zero]
  rwa [h2] at hconc

/-- Sharp decay: for 0 < |θ| <= 1/2, |VS X θ| <= 1/(2|θ|). -/
lemma rep_arc_norm_VS_le_inv_two_abs (X : ℕ) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ_half : |θ| ≤ 1 / 2) :
    ‖VS X θ‖ ≤ 1 / (2 * |θ|) := by
  have hs := rep_arc_two_abs_le_sin hθ_half
  have hsne : Real.sin (Real.pi * θ) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hs; linarith only [hs, hθ0]
  exact (rep_arc_norm_VS_le_inv_sin X θ hsne).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hs)

/-- AM-GM Cauchy-Schwarz over a double finite sum of interval integrals with an outer weight. -/
lemma rep_arc_cs {N q : ℕ} {w a₀ b₀ A B : ℝ} (hw : 0 ≤ w) (hab : a₀ ≤ b₀)
    (hApos : 0 < A) (hBpos : 0 < B)
    (M E : ℕ → ℕ → ℝ → ℝ)
    (hM_cont : ∀ i j, Continuous (M i j)) (hE_cont : ∀ i j, Continuous (E i j))
    (hMA : w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M i j θ) ^ 2 ≤ A)
    (hEB : w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E i j θ) ^ 2 ≤ B) :
    w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, M i j θ * E i j θ ≤
      Real.sqrt (A * B) := by
  set t : ℝ := Real.sqrt (B / A)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
  have hpt : ∀ i j θ, M i j θ * E i j θ ≤ (t / 2) * (M i j θ) ^ 2 + (1 / (2 * t)) * (E i j θ) ^ 2 :=
    fun i j θ => by
    have hsq : 0 ≤ (t * M i j θ - E i j θ) ^ 2 := sq_nonneg _
    have hmul : 2 * t * (M i j θ * E i j θ) ≤ t ^ 2 * (M i j θ) ^ 2 + (E i j θ) ^ 2 := by nlinarith only [hsq]
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * t by positivity)
    have hL : 2 * t * (M i j θ * E i j θ) / (2 * t) = M i j θ * E i j θ := by field_simp [ht_pos.ne']
    have hR : (t ^ 2 * (M i j θ) ^ 2 + (E i j θ) ^ 2) / (2 * t) =
        (t / 2) * (M i j θ) ^ 2 + (1 / (2 * t)) * (E i j θ) ^ 2 := by field_simp [ht_pos.ne']
    rwa [hL, hR] at hdiv
  have hterm : ∀ i j,
      (∫ θ in a₀..b₀, M i j θ * E i j θ) ≤
      (t / 2) * (∫ θ in a₀..b₀, (M i j θ) ^ 2) + (1 / (2 * t)) * (∫ θ in a₀..b₀, (E i j θ) ^ 2) := by
    intro i j
    have hm := intervalIntegral.integral_mono_on hab
      (((hM_cont i j).mul (hE_cont i j)).intervalIntegrable (μ := volume) a₀ b₀)
      ((((hM_cont i j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (t / 2) |>.add
        ((((hE_cont i j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (1 / (2 * t))))
      (fun θ _ => hpt i j θ)
    rw [intervalIntegral.integral_add ((((hM_cont i j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (t / 2))
      ((((hE_cont i j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (1 / (2 * t))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have hsum : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, M i j θ * E i j θ ≤
      (t / 2) * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M i j θ) ^ 2) +
      (1 / (2 * t)) * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E i j θ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hterm i j
  have hcomb : w * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, M i j θ * E i j θ) ≤
      (t / 2) * A + (1 / (2 * t)) * B := by
    have h1 := mul_le_mul_of_nonneg_left hsum hw
    have h2 : w * ((t / 2) * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M i j θ) ^ 2) +
      (1 / (2 * t)) * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E i j θ) ^ 2)) =
        (t / 2) * (w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M i j θ) ^ 2) +
        (1 / (2 * t)) * (w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E i j θ) ^ 2) := by
      ring
    rw [h2] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left hMA (by positivity))
      (mul_le_mul_of_nonneg_left hEB (by positivity)))
  have heq_rt : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt (A * B) := by
    have htsq : t ^ 2 = B / A := Real.sq_sqrt (div_pos hBpos hApos).le
    have h1 : t * A = Real.sqrt (A * B) := by
      have hsq : (t * A) ^ 2 = A * B := by rw [mul_pow, htsq]; field_simp [hApos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ t * A), hsq]
    have h2 : B / t = Real.sqrt (A * B) := by
      have hsq : (B / t) ^ 2 = A * B := by rw [div_pow, htsq]; field_simp [hApos.ne', hBpos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B / t), hsq]
    have h3 : (t / 2) * A + (1 / (2 * t)) * B = (t * A + B / t) / 2 := by field_simp [ht_pos.ne']
    rw [h3, h1, h2]; ring
  exact hcomb.trans_eq heq_rt

/-- r times the sum of the squared comb coefficients is at most 144 (log X)^2. -/
lemma rep_arc_coef_bound {X q r c : ℕ} (hX : 3 ≤ X) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hqX : q ≤ X)
    (hrX : r ≤ X) (hcop_cr : Nat.Coprime c r) :
    (r : ℝ) * ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 ≤ 144 * (Real.log (X : ℝ)) ^ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  by_cases hcop_qr : Nat.Coprime q r
  · by_cases hμr : ArithmeticFunction.moebius r = 0
    · rw [comb_coef_sq_sum_coprime hq1 hr1 hcop_qr hcop_cr, hμr]; simp; positivity
    · have hsq_r : Squarefree r := by
        by_contra hns; exact hμr (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
      have hμr_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_apply_of_squarefree hsq_r
        rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have htot_r_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have htot_r_ge1 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hsum_q_le : ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) ≤
          12 * Real.log (X : ℝ) := by
        calc ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ => by positivity)
              have huq := (Nat.mem_divisors.mp hu).1
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos huq hq1, (Nat.le_of_dvd hq1 huq).trans hqX⟩
          _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le (by omega)
      have hr_phi_le : (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤ 12 * Real.log (X : ℝ) := by
        calc (r : ℝ) / (Nat.totient r : ℝ) ^ 2
            ≤ (r : ℝ) / (Nat.totient r : ℝ) :=
              div_le_div_of_nonneg_left hrpos.le htot_r_pos (by nlinarith only [htot_r_ge1, htot_r_pos])
          _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) :=
              squarefree_div_totient_eq_sum hsq_r
          _ ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
              have hdr := (Nat.mem_divisors.mp hd).1
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdr hr1, (Nat.le_of_dvd hr1 hdr).trans hrX⟩
          _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le (by omega)
      rw [comb_coef_sq_sum_coprime hq1 hr1 hcop_qr hcop_cr, hμr_sq]
      have hS0 : 0 ≤ ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have heq : (r : ℝ) * (1 / (Nat.totient r : ℝ) ^ 2 *
          ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)) =
          ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) *
          ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by ring
      rw [heq]
      have hrp0 : 0 ≤ (r : ℝ) / (Nat.totient r : ℝ) ^ 2 := by positivity
      calc ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) *
            ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
          ≤ (12 * Real.log (X : ℝ)) * (12 * Real.log (X : ℝ)) :=
            mul_le_mul hr_phi_le hsum_q_le hS0 (by positivity)
        _ = 144 * (Real.log (X : ℝ)) ^ 2 := by ring
  · have h0 : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcop_cr hcop_qr j]; simp
    rw [h0, mul_zero]; positivity

/-- Pointwise split of the arc integrand after the change of variable beta = c/r + q theta. -/
lemma rep_arc_split {X a q c r : ℕ} {v₁ v₂ : ℝ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hv_le : v₁ ≤ v₂) :
    ∫ β in v₁..v₂, ‖GS X a q β - MS X a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤
      (∑ j ∈ Finset.range q, ∫ θ in ((v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ))..((v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ)),
        ‖PS X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) - ((combCoef q r c j : ℝ) : ℂ) * VS X θ‖ ^ 2) +
      2 * (∑ j ∈ Finset.range q, ∫ θ in ((v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ))..((v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ)),
        ‖((combCoef q r c j : ℝ) : ℂ) * VS X θ‖ *
        ‖PS X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) - ((combCoef q r c j : ℝ) : ℂ) * VS X θ‖) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  set a₀ : ℝ := (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ)
  set b₀ : ℝ := (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ)
  have hab : a₀ ≤ b₀ := div_le_div_of_nonneg_right (by linarith) hqpos.le
  let Mf (j : ℕ) (θ : ℝ) : ℂ := ((combCoef q r c j : ℝ) : ℂ) * VS X θ
  let Ef (j : ℕ) (θ : ℝ) : ℂ := PS X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) - Mf j θ
  have hMf_cont : ∀ j, Continuous (fun θ => ‖Mf j θ‖) := fun j =>
    (continuous_const.mul (ts_fourier_continuous_VS X)).norm
  have hEf_cont : ∀ j, Continuous (fun θ => ‖Ef j θ‖) := fun j =>
    (((ts_coeff_continuous_PS X).comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (ts_fourier_continuous_VS X))).norm
  have hch : ∫ β in v₁..v₂, ‖GS X a q β - MS X a q c r (β - (c : ℝ) / (r : ℝ))‖ =
      (q : ℝ) * ∫ θ in a₀..b₀, ‖GS X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - MS X a q c r ((q : ℝ) * θ)‖ := by
    have hc1 := intervalIntegral.integral_comp_add_left
      (f := fun y : ℝ => ‖GS X a q y - MS X a q c r (y - (c : ℝ) / (r : ℝ))‖)
      (d := (c : ℝ) / (r : ℝ)) (a := v₁ - (c : ℝ) / (r : ℝ)) (b := v₂ - (c : ℝ) / (r : ℝ))
    simp only [add_sub_cancel] at hc1
    have hc2 := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => ‖GS X a q ((c : ℝ) / (r : ℝ) + y) - MS X a q c r y‖)
      (a := a₀) (b := b₀) (c := (q : ℝ)) (hqpos.ne')
    have hqa : (q : ℝ) * a₀ = v₁ - (c : ℝ) / (r : ℝ) := by dsimp only [a₀]; field_simp [hqpos.ne']
    have hqb : (q : ℝ) * b₀ = v₂ - (c : ℝ) / (r : ℝ) := by dsimp only [b₀]; field_simp [hqpos.ne']
    rw [hqa, hqb, smul_eq_mul] at hc2
    rw [← hc1, show (∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
      ‖GS X a q ((c : ℝ) / (r : ℝ) + y) - MS X a q c r ((c : ℝ) / (r : ℝ) + y - (c : ℝ) / (r : ℝ))‖) =
      ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
      ‖GS X a q ((c : ℝ) / (r : ℝ) + y) - MS X a q c r y‖ by
      refine intervalIntegral.integral_congr fun y _ => by simp only [add_sub_cancel_left]]
    have h1 : (q : ℝ) * ((q : ℝ)⁻¹ * ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
        ‖GS X a q ((c : ℝ) / (r : ℝ) + y) - MS X a q c r y‖) =
        ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
        ‖GS X a q ((c : ℝ) / (r : ℝ) + y) - MS X a q c r y‖ := by field_simp [hqpos.ne']
    rw [← hc2] at h1; exact h1.symm
  have hpt_sub : ∀ θ : ℝ,
      (q : ℝ) * ‖GS X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - MS X a q c r ((q : ℝ) * θ)‖ ≤
      (∑ j ∈ Finset.range q, ‖Ef j θ‖ ^ 2) + 2 * (∑ j ∈ Finset.range q, ‖Mf j θ‖ * ‖Ef j θ‖) := by
    intro θ
    unfold GS MS
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_one_div_cancel hqpos.ne', one_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have harg : ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ + (j : ℝ)) / (q : ℝ) =
        (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ := by
      push_cast; field_simp [hqpos.ne', hrpos.ne']; ring
    have harg2 : (q : ℝ) * θ / (q : ℝ) = θ := by field_simp [hqpos.ne']
    rw [harg, harg2,
      show PS X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) ^ 2 *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) -
        ((combCoef q r c j ^ 2 : ℝ) : ℂ) * VS X θ ^ 2 *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) =
        (Ef j θ ^ 2 + 2 * Mf j θ * Ef j θ) *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) by
      dsimp only [Ef, Mf]; push_cast; ring]
    rw [norm_mul, norm_e, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
  have hGdiff_cont : Continuous (fun θ : ℝ =>
      (q : ℝ) * ‖GS X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - MS X a q c r ((q : ℝ) * θ)‖) :=
    continuous_const.mul ((((ts_fourier_continuous_GS X a q).comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub
      ((ts_fourier_continuous_MS X a q c r).comp (continuous_const.mul continuous_id))).norm)
  rw [hch, ← intervalIntegral.integral_const_mul]
  have hE2_int : ∀ j ∈ Finset.range q, IntervalIntegrable (fun θ => ‖Ef j θ‖ ^ 2) volume a₀ b₀ :=
    fun j _ => ((hEf_cont j).pow 2).intervalIntegrable a₀ b₀
  have hME_int : ∀ j ∈ Finset.range q, IntervalIntegrable (fun θ => ‖Mf j θ‖ * ‖Ef j θ‖) volume a₀ b₀ :=
    fun j _ => ((hMf_cont j).mul (hEf_cont j)).intervalIntegrable a₀ b₀
  have hm := intervalIntegral.integral_mono_on hab (hGdiff_cont.intervalIntegrable a₀ b₀)
    ((intervalIntegrable_sum_finset _ _ _ _ hE2_int).add ((intervalIntegrable_sum_finset _ _ _ _ hME_int).const_mul 2))
    (fun θ _ => hpt_sub θ)
  rw [intervalIntegral.integral_add (intervalIntegrable_sum_finset _ _ _ _ hE2_int)
    ((intervalIntegrable_sum_finset _ _ _ _ hME_int).const_mul 2),
    intervalIntegral.integral_const_mul (2 : ℝ),
    intervalIntegral_sum_finset _ _ _ _ hE2_int,
    intervalIntegral_sum_finset _ _ _ _ hME_int] at hm
  exact hm

/-- The hypotheses of rep_comb_L2 hold for every Delta in [1/(qH), 1/2]. -/
lemma rep_arc_comb_hyp {X q r H : ℕ} {Δ : ℝ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hH : 400 ≤ H)
    (hX1 : 1 ≤ X) (hcond : (2000 * (q : ℝ) * (H : ℝ)) * (Real.log (H : ℝ)) ^ 2 ≤ (X : ℝ))
    (hΔ : 1 / ((q : ℝ) * (H : ℝ)) ≤ Δ) :
    3000 * (1 / (2 * Δ)) *
        (Real.log (2 + (1 / (2 * Δ)) ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)))) ^ 2 ≤ (X : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hqH : 0 < (q : ℝ) * (H : ℝ) := by positivity
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hlogH : 1 ≤ Real.log (H : ℝ) := by
    have h1 : Real.exp 1 ≤ (H : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have h2000 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith only [hlogH]
    nlinarith only [hcond, this, hqH]
  set h : ℝ := 1 / (2 * Δ)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ (q : ℝ) * (H : ℝ) / 2 := by
    dsimp only [h]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hqH] at hΔ
    linarith only [hΔ]
  have hfrac : h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)) ≤ (H : ℝ) / 8000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : h ^ 2 ≤ ((q : ℝ) * (H : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le 2
    have h2 : ((q : ℝ) * (H : ℝ) / 2) ^ 2 * 8000 ≤ (H : ℝ) * ((q : ℝ) * (r : ℝ) * (X : ℝ)) := by
      have h3 : (q : ℝ) * (H : ℝ) * 2000 ≤ (X : ℝ) * (r : ℝ) := by nlinarith only [h2000, hr1R, hXpos]
      have h4 : 0 ≤ (q : ℝ) * (H : ℝ) := hqH.le
      nlinarith only [h3, h4]
    nlinarith only [h1, h2]
  have hlog_le : Real.log (2 + h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ))) ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by positivity) (by linarith only [hfrac, hHR])
  have hlog_nn : 0 ≤ Real.log (2 + h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ))) :=
    Real.log_nonneg (by have : 0 ≤ h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)) := by positivity
                        linarith only [this])
  have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
  have hLH0 : 0 ≤ (Real.log (H : ℝ)) ^ 2 := sq_nonneg _
  calc 3000 * h * (Real.log (2 + h ^ 2 / ((q : ℝ) * (r : ℝ) * (X : ℝ)))) ^ 2
      ≤ 3000 * ((q : ℝ) * (H : ℝ) / 2) * (Real.log (H : ℝ)) ^ 2 := by
        apply mul_le_mul (by linarith only [hh_le]) hsq (sq_nonneg _) (by positivity)
    _ ≤ (X : ℝ) := by nlinarith only [hcond, hLH0, hqH]

/-- Error on one Farey arc of level Q' = floor (sqrt H / 4), averaged over the end point:
the analogue of the library's single_arc_error_bound (FareyErrorSup.lean) for GS and MS.
Proof route (see PLAN.md): clone single_arc_error_bound and single_arc_piece2_bound. On the arc,
GS - MS is (1/q) times the sum over j of PS^2 - (combCoef VS)^2 at the comb points, and
|P^2 - c^2 V^2| <= |P - c V|^2 + 2 |c V| |P - c V|. Use rep_comb_L2 with
Delta = max (max |a0| |b0|) (1/(q H)) (so h = 1/(2 Delta) <= q H/2 and its log hypothesis follows
from 2000 q H (log H)^2 <= X). For the cross term use |VS(theta)| <= 1/(2 |theta|) (sharp sums
only have 1/theta decay; this is enough). -/
theorem rep_arc_bound : ∃ C : ℝ, 0 < C ∧ ∀ (X a q H c r : ℕ) (L R v₁ v₂ : ℝ),
    100000 ≤ X → 2 ≤ q → 400 ≤ H → (2000 * (q : ℝ) * (H : ℝ)) * (Real.log (H : ℝ)) ^ 2 ≤ (X : ℝ) →
    1 ≤ r → r ≤ ⌊Real.sqrt (H : ℝ) / 4⌋₊ → Nat.Coprime c r →
    (c : ℝ) / (r : ℝ) - L ≤ 1 / ((r : ℝ) * (⌊Real.sqrt (H : ℝ) / 4⌋₊ : ℝ)) →
    R - (c : ℝ) / (r : ℝ) ≤ 1 / ((r : ℝ) * (⌊Real.sqrt (H : ℝ) / 4⌋₊ : ℝ)) →
    v₁ ≤ v₂ → L ≤ v₁ → v₂ ≤ R → v₂ - v₁ ≤ 1 / (H : ℝ) →
    2 * (H : ℝ) * ((1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ β in v₁..v₂, ‖GS (X + i) a q β - MS (X + i) a q c r (β - (c : ℝ) / (r : ℝ))‖) ≤
      C * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_G, hCG_pos, hCG⟩ := rep_comb_L2
  refine ⟨10 * C_G + 100 * Real.sqrt C_G, by positivity, ?_⟩
  intro X a q H c r L R v₁ v₂ hX hq2 hH hcond hr1 hrQ hcop_cr hL_lo hR_hi hv_le hvL hvR hv_len
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊ with hQdef
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXR : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogH : 1 ≤ Real.log (H : ℝ) := by
    have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h1 : Real.exp 1 ≤ (H : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have h2000R : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith only [hlogH]
    have hqH : 0 < (q : ℝ) * (H : ℝ) := by positivity
    nlinarith only [hcond, this, hqH]
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ_ge5 : 5 ≤ Q := by
    dsimp only [Q]; exact Nat.le_floor (by push_cast; linarith)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQ_ge_fifth : Real.sqrt (H : ℝ) / 5 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (H : ℝ) / 4)
    linarith
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hrQR : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
  have hrQ_le_H : (r : ℝ) * (Q : ℝ) ≤ (H : ℝ) := by nlinarith only [hrQR, hQpos, hQsq_le, hHpos]
  have hqr64 : 64 * (q * r) ≤ X := by
    have h1 : (r : ℝ) ≤ (H : ℝ) := by nlinarith only [hrQ_le_H, hQpos, hrpos, hQ_ge5, show (5 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_ge5]
    have h2 : ((64 * (q * r) : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast; nlinarith only [h1, h2000R, hqpos]
    exact_mod_cast h2
  have hqX : q ≤ X := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    have : ((q : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : (q : ℝ) ≤ (q : ℝ) * (H : ℝ) := le_mul_of_one_le_right hqpos.le hH1
      linarith only [h1, h2000R, hqpos, hHpos]
    exact_mod_cast this
  have hrX : r ≤ X := by
    have : ((r : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : (r : ℝ) ≤ (H : ℝ) := by nlinarith only [hrQ_le_H, hQpos, hrpos, show (5 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_ge5]
      nlinarith only [h2000R, hqpos, hHpos, h1, show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1]
    exact_mod_cast this
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  -- the theta window
  set a₀ : ℝ := (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ) with ha₀def
  set b₀ : ℝ := (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ) with hb₀def
  have hab : a₀ ≤ b₀ := div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hlen_ab : b₀ - a₀ ≤ 1 / ((q : ℝ) * (H : ℝ)) := by
    dsimp only [a₀, b₀]
    rw [show (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ) - (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ) = (v₂ - v₁) / (q : ℝ) by ring,
      div_le_iff₀ hqpos]
    have h1 : 1 / ((q : ℝ) * (H : ℝ)) * (q : ℝ) = 1 / (H : ℝ) := by field_simp [hqpos.ne', hHpos.ne']
    linarith
  set Δ_arc : ℝ := 1 / ((q : ℝ) * (r : ℝ) * (Q : ℝ)) with hΔarc_def
  have hΔarc_pos : 0 < Δ_arc := by positivity
  have ha_ge : -Δ_arc ≤ a₀ := by
    dsimp only [a₀, Δ_arc]
    rw [← neg_div, div_le_div_iff₀ (by positivity) hqpos]
    have h1 : (c : ℝ) / (r : ℝ) - v₁ ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) by positivity)
    have h3 : 1 / ((r : ℝ) * (Q : ℝ)) * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) = (q : ℝ) := by field_simp [hrpos.ne', hQpos.ne']
    nlinarith only [h2, h3]
  have hb_le : b₀ ≤ Δ_arc := by
    dsimp only [b₀, Δ_arc]
    rw [div_le_div_iff₀ hqpos (by positivity)]
    have h1 : v₂ - (c : ℝ) / (r : ℝ) ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) by positivity)
    have h3 : 1 / ((r : ℝ) * (Q : ℝ)) * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) = (q : ℝ) := by field_simp [hrpos.ne', hQpos.ne']
    nlinarith only [h2, h3]
  have hΔarc_le : Δ_arc ≤ 1 / 10 := by
    dsimp only [Δ_arc]
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hQR : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
    have hqQ : (10 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by nlinarith only [hqR, hQR]
    have hqrQ : (10 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) := by nlinarith only [hqQ, hrR]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hqrQ
  have hΔarc_ge : 1 / ((q : ℝ) * (H : ℝ)) ≤ Δ_arc := by
    dsimp only [Δ_arc]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith only [hrQ_le_H, hqpos]
  -- averaging data
  set N : ℕ := X / 8 with hNdef
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set w : ℝ := 1 / ((X / 8 : ℕ) : ℝ) with hwdef
  have hw_nn : 0 ≤ w := by positivity
  have hwN : w * (N : ℝ) = 1 := one_div_mul_cancel hNpos.ne'
  let Mf (i j : ℕ) (θ : ℝ) : ℂ := ((combCoef q r c j : ℝ) : ℂ) * VS (X + i) θ
  let Ef (i j : ℕ) (θ : ℝ) : ℂ :=
    PS (X + i) (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) - ((combCoef q r c j : ℝ) : ℂ) * VS (X + i) θ
  have hMf_cont : ∀ i j, Continuous (fun θ => ‖Mf i j θ‖) := fun i j =>
    (continuous_const.mul (ts_fourier_continuous_VS (X + i))).norm
  have hEf_cont : ∀ i j, Continuous (fun θ => ‖Ef i j θ‖) := fun i j =>
    (((ts_coeff_continuous_PS (X + i)).comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (ts_fourier_continuous_VS (X + i)))).norm
  set EE : ℝ := w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef i j θ‖ ^ 2 with hEEdef
  set ME : ℝ := w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf i j θ‖ * ‖Ef i j θ‖
    with hMEdef
  have hsplit : (1 / ((X / 8 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (X / 8),
      ∫ β in v₁..v₂, ‖GS (X + i) a q β - MS (X + i) a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤ EE + 2 * ME := by
    have h1 : ∀ i ∈ Finset.range N,
        ∫ β in v₁..v₂, ‖GS (X + i) a q β - MS (X + i) a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤
        (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef i j θ‖ ^ 2) +
        2 * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf i j θ‖ * ‖Ef i j θ‖) := fun i _ =>
      rep_arc_split hq1 hr1 hv_le
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hw_nn
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have h3 : w * ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef i j θ‖ ^ 2) +
        2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf i j θ‖ * ‖Ef i j θ‖) =
        EE + 2 * ME := by dsimp only [EE, ME]; ring
    rw [h3] at h2
    exact h2
  -- E bound from rep_comb_L2
  have hE_bound : ∀ Δ : ℝ, 1 / ((q : ℝ) * (H : ℝ)) ≤ Δ → Δ ≤ 1 / 2 → -Δ ≤ a₀ → b₀ ≤ Δ →
      EE ≤ C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro Δ hΔlo hΔhi hΔa hΔb
    have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
    have hh1 : 1 ≤ 1 / (2 * Δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hΔhi]
    have hcomb := hCG X q r c Δ hX hq1 hr1 hcop_cr hqr64 hΔpos hh1
      (rep_arc_comb_hyp hq1 hr1 hH (by omega) hcond hΔlo)
    refine le_trans ?_ hcomb
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact intervalIntegral.integral_mono_interval hΔa hab hΔb
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (((hEf_cont i j).pow 2).intervalIntegrable (μ := volume) (-Δ) Δ)
  -- Piece III
  have hPiece3 : 2 * (H : ℝ) * EE ≤ 10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hE := hE_bound Δ_arc hΔarc_ge (by linarith only [hΔarc_le]) ha_ge hb_le
    have hcancel : C_G * (q : ℝ) * (r : ℝ) * Δ_arc * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
        C_G * ((X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
      dsimp only [Δ_arc]; field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    rw [hcancel] at hE
    have hHQ : (H : ℝ) / (Q : ℝ) ≤ 5 * Real.sqrt (H : ℝ) := by
      rw [div_le_iff₀ hQpos]
      have h1 : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      nlinarith only [hQ_ge_fifth, h1, Real.sqrt_nonneg (H : ℝ)]
    have hnn : 0 ≤ 2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    calc 2 * (H : ℝ) * EE
        ≤ 2 * (H : ℝ) * (C_G * ((X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((H : ℝ) / (Q : ℝ)) := by ring
      _ ≤ (2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * (5 * Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hHQ hnn
      _ = 10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  -- Piece II
  set Kc : ℝ := ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 with hKcdef
  have hKc_nn : 0 ≤ Kc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKc_r : (r : ℝ) * Kc ≤ 144 * (Real.log (X : ℝ)) ^ 2 :=
    rep_arc_coef_bound (by omega) hq1 hr1 hqX hrX hcop_cr
  have hKc_le : Kc ≤ 144 * (Real.log (X : ℝ)) ^ 2 / (r : ℝ) := by
    rw [le_div_iff₀ hrpos]; linarith only [hKc_r]
  have hMM : ∀ V : ℝ, 0 ≤ V → (∀ i ∈ Finset.range N, ∫ θ in a₀..b₀, ‖VS (X + i) θ‖ ^ 2 ≤ V) →
      w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf i j θ‖ ^ 2 ≤
        (144 * (Real.log (X : ℝ)) ^ 2 / (r : ℝ)) * V := by
    intro V hV hVi
    have heq : ∀ i, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf i j θ‖ ^ 2 =
        Kc * ∫ θ in a₀..b₀, ‖VS (X + i) θ‖ ^ 2 := by
      intro i
      rw [hKcdef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ θ, ‖Mf i j θ‖ ^ 2 = (combCoef q r c j) ^ 2 * ‖VS (X + i) θ‖ ^ 2 := fun θ => by
        dsimp only [Mf]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [h1, intervalIntegral.integral_const_mul]
    simp_rw [heq]
    have h2 : ∑ i ∈ Finset.range N, Kc * ∫ θ in a₀..b₀, ‖VS (X + i) θ‖ ^ 2 ≤
        ∑ _i ∈ Finset.range N, Kc * V :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hVi i hi) hKc_nn
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hw_nn
    rw [← mul_assoc, hwN, one_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hKc_le hV)
  have hCS : ∀ A B : ℝ, 0 < A → 0 < B →
      w * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf i j θ‖ ^ 2 ≤ A →
      EE ≤ B → 16 * (H : ℝ) ^ 2 * (A * B) ≤ (100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) *
        (Real.log (X : ℝ)) ^ 2) ^ 2 →
      4 * (H : ℝ) * ME ≤ 100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro A B hA hB hMA hEB hprod
    have hcs := rep_arc_cs (N := N) (q := q) hw_nn hab hA hB (fun i j θ => ‖Mf i j θ‖)
      (fun i j θ => ‖Ef i j θ‖) hMf_cont hEf_cont hMA hEB
    calc 4 * (H : ℝ) * ME ≤ 4 * (H : ℝ) * Real.sqrt (A * B) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Real.sqrt ((4 * (H : ℝ)) ^ 2 * (A * B)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt ((100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hprod])
      _ = 100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
          Real.sqrt_sq (by positivity)
  have hRHS : (100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
      10000 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCG_pos.le, Real.sq_sqrt hHpos.le]; ring
  have hL4 : 0 ≤ C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by positivity
  set θ_mid : ℝ := (a₀ + b₀) / 2 with hθmid_def
  have hPiece2 : 4 * (H : ℝ) * ME ≤
      100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    by_cases hreg : |θ_mid| ≤ 1 / ((q : ℝ) * (H : ℝ))
    · set Δ₁ : ℝ := 3 / (2 * (q : ℝ) * (H : ℝ))
      have ha1 : -Δ₁ ≤ a₀ := by
        have h1 := (abs_le.mp hreg).1
        dsimp only [θ_mid, Δ₁] at h1 ⊢
        have h3 : (3 : ℝ) / (2 * (q : ℝ) * (H : ℝ)) = 1 / ((q : ℝ) * (H : ℝ)) + (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
        linarith only [h1, h3, hlen_ab]
      have hb1 : b₀ ≤ Δ₁ := by
        have h1 := (abs_le.mp hreg).2
        dsimp only [θ_mid, Δ₁] at h1 ⊢
        have h3 : (3 : ℝ) / (2 * (q : ℝ) * (H : ℝ)) = 1 / ((q : ℝ) * (H : ℝ)) + (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
        linarith only [h1, h3, hlen_ab]
      have hΔ₁_lo : 1 / ((q : ℝ) * (H : ℝ)) ≤ Δ₁ := by
        dsimp only [Δ₁]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqpos, hHpos]
      have hΔ₁_hi : Δ₁ ≤ 1 / 2 := by
        dsimp only [Δ₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        nlinarith only [hqR, hHR]
      have hEB := hE_bound Δ₁ hΔ₁_lo hΔ₁_hi ha1 hb1
      have hMA := hMM (2 * (X : ℝ)) (by positivity) (fun i hi => by
        have hiN := Finset.mem_range.mp hi
        refine (rep_arc_integral_VS_sq_subinterval hab (by linarith only [ha_ge, hΔarc_le])
          (by linarith only [hb_le, hΔarc_le])).trans ?_
        have : ((X + i : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
          have : X + i ≤ 2 * X := by dsimp only [N] at hiN; omega
          exact_mod_cast this
        exact this)
      refine hCS _ _ (by positivity) (by positivity) hMA hEB ?_
      rw [hRHS]
      have hLHS : 16 * (H : ℝ) ^ 2 * ((144 * (Real.log (X : ℝ)) ^ 2 / (r : ℝ)) * (2 * (X : ℝ)) *
          (C_G * (q : ℝ) * (r : ℝ) * Δ₁ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) =
          6912 * (C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4) := by
        dsimp only [Δ₁]; field_simp [hqpos.ne', hHpos.ne', hrpos.ne']; ring
      rw [hLHS]; linarith only [hL4]
    · push Not at hreg
      have hmid_pos : 0 < |θ_mid| := lt_trans (by positivity) hreg
      have hmid_le : |θ_mid| ≤ Δ_arc := abs_le.mpr ⟨by dsimp [θ_mid]; linarith only [ha_ge, hb_le, hab],
        by dsimp [θ_mid]; linarith only [ha_ge, hb_le, hab]⟩
      set m : ℝ := |θ_mid| with hmdef
      set Δ₂ : ℝ := (3 / 2 : ℝ) * m
      have hθ_bounds : ∀ θ ∈ Set.Icc a₀ b₀, m / 2 ≤ |θ| ∧ |θ| ≤ Δ₂ := by
        intro θ hθ
        have hdiff : |θ - θ_mid| ≤ 1 / (2 * (q : ℝ) * (H : ℝ)) := by
          rw [abs_le]; dsimp only [θ_mid]
          have hhalf : 1 / (2 * (q : ℝ) * (H : ℝ)) = (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
          constructor <;> linarith only [hθ.1, hθ.2, hlen_ab, hhalf]
        have hdiff_lt : |θ - θ_mid| ≤ m / 2 := by
          have hhalf : 1 / (2 * (q : ℝ) * (H : ℝ)) = (1 / ((q : ℝ) * (H : ℝ))) / 2 := by ring
          linarith only [hdiff, hreg, hhalf]
        constructor
        · have := abs_sub_abs_le_abs_sub θ_mid θ
          rw [abs_sub_comm] at this; linarith only [this, hdiff_lt]
        · have := abs_sub_abs_le_abs_sub θ θ_mid
          dsimp only [Δ₂]; linarith only [this, hdiff_lt]
      have ha2 : -Δ₂ ≤ a₀ := (abs_le.mp (hθ_bounds a₀ ⟨le_rfl, hab⟩).2).1
      have hb2 : b₀ ≤ Δ₂ := (abs_le.mp (hθ_bounds b₀ ⟨hab, le_rfl⟩).2).2
      have hΔ₂_lo : 1 / ((q : ℝ) * (H : ℝ)) ≤ Δ₂ := by dsimp only [Δ₂]; linarith only [hreg, hmid_pos]
      have hΔ₂_hi : Δ₂ ≤ 1 / 2 := by dsimp only [Δ₂]; linarith only [hmid_le, hΔarc_le]
      have hEB := hE_bound Δ₂ hΔ₂_lo hΔ₂_hi ha2 hb2
      have hV : ∀ i ∈ Finset.range N, ∫ θ in a₀..b₀, ‖VS (X + i) θ‖ ^ 2 ≤
          (1 / ((q : ℝ) * (H : ℝ))) * (1 / m ^ 2) := by
        intro i _
        have hpt : ∀ θ ∈ Set.Icc a₀ b₀, ‖VS (X + i) θ‖ ^ 2 ≤ 1 / m ^ 2 := by
          intro θ hθ
          have hlo := (hθ_bounds θ hθ).1
          have hθ_half : |θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hθ.1, ha_ge, hΔarc_le],
            by linarith only [hθ.2, hb_le, hΔarc_le]⟩
          have hθ0 : 0 < |θ| := by linarith only [hlo, hmid_pos]
          have h1 := rep_arc_norm_VS_le_inv_two_abs (X + i) hθ0 hθ_half
          have h2 : 1 / (2 * |θ|) ≤ 1 / m :=
            div_le_div_of_nonneg_left zero_le_one hmid_pos (by linarith only [hlo])
          have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
          rw [div_pow, one_pow] at h3
          exact h3
        calc ∫ θ in a₀..b₀, ‖VS (X + i) θ‖ ^ 2
            ≤ ∫ _θ in a₀..b₀, (1 / m ^ 2) :=
              intervalIntegral.integral_mono_on hab
                (((ts_fourier_continuous_VS (X + i)).norm.pow 2).intervalIntegrable (μ := volume) a₀ b₀)
                (intervalIntegrable_const (μ := volume)) hpt
          _ = (b₀ - a₀) * (1 / m ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (1 / ((q : ℝ) * (H : ℝ))) * (1 / m ^ 2) :=
              mul_le_mul_of_nonneg_right hlen_ab (by positivity)
      have hMA := hMM _ (by positivity) hV
      refine hCS _ _ (by positivity) (by positivity) hMA hEB ?_
      rw [hRHS]
      have hLHS : 16 * (H : ℝ) ^ 2 * ((144 * (Real.log (X : ℝ)) ^ 2 / (r : ℝ)) *
          ((1 / ((q : ℝ) * (H : ℝ))) * (1 / m ^ 2)) *
          (C_G * (q : ℝ) * (r : ℝ) * Δ₂ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) =
          3456 * (C_G * (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 4) * (1 / m) := by
        dsimp only [Δ₂]; field_simp [hqpos.ne', hHpos.ne', hrpos.ne', hmid_pos.ne']; ring
      rw [hLHS]
      have hinv : 1 / m ≤ (X : ℝ) := by
        rw [div_le_iff₀ hmid_pos]
        have := (div_lt_iff₀ (show (0 : ℝ) < (q : ℝ) * (H : ℝ) by positivity)).mp hreg
        nlinarith only [this, h2000R, hmid_pos, hqpos, hHpos]
      have hnn : 0 ≤ 3456 * (C_G * (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 4) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hinv hnn
      nlinarith only [h1, hL4]
  have hmul := mul_le_mul_of_nonneg_left hsplit (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
  have hfin : 2 * (H : ℝ) * (EE + 2 * ME) = 2 * (H : ℝ) * EE + 4 * (H : ℝ) * ME := by ring
  rw [hfin] at hmul
  have hgoal : (10 * C_G + 100 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
      10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 +
      100 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  rw [hgoal]
  linarith only [hmul, hPiece3, hPiece2]

-- @@ rep_supq

/-- Interval integrability of the pointwise error norm at one end point. -/
theorem rep_supq_int (Y a q Q : ℕ) (x y : ℝ) :
    IntervalIntegrable (fun β : ℝ => ‖GS Y a q β - GMS Y a q Q β‖) volume x y := by
  obtain ⟨B₁, _, hB₁⟩ := ts_fourier_norm_GMS_le_const Y a q Q
  obtain ⟨B₂, _, hB₂⟩ := ts_fourier_norm_GS_le_const Y a q
  exact (intervalIntegrable_const (c := B₂ + B₁)).mono_fun'
    (((ts_fourier_continuous_GS Y a q).measurable.sub (ts_fourier_measurable_GMS Y a q Q)).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun β => by
      dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hB₂ β) (hB₁ β)))

/-- Periodicity of the pointwise error norm. -/
theorem rep_supq_per (Y a q Q : ℕ) (hq : 1 ≤ q) :
    Function.Periodic (fun β : ℝ => ‖GS Y a q β - GMS Y a q Q β‖) 1 := fun β => by
  dsimp only; rw [ts_fourier_GS_periodic Y a q hq, ts_fourier_GMS_periodic]

/-- The smoothed error at one end point is at most 2 H times the integral of the error norm over a
window of length 1 / H, after an integer shift of the centre. -/
theorem rep_supq_HS_le (Y a q H Q : ℕ) (hq : 1 ≤ q) (hH : 1 ≤ H) (α α₀ : ℝ) (k : ℤ)
    (hk : α = α₀ + (k : ℝ)) :
    ‖HS Y a q H Q α‖ ≤
      2 * (H : ℝ) * ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))),
        ‖GS Y a q β - GMS Y a q Q β‖ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  obtain ⟨B₁, _, hB₁⟩ := ts_fourier_norm_GMS_le_const Y a q Q
  obtain ⟨B₂, _, hB₂⟩ := ts_fourier_norm_GS_le_const Y a q
  have hD_per := rep_supq_per Y a q Q hq
  unfold HS
  have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun η => ((phiHat H η : ℝ) : ℂ) * (GMS Y a q Q (α - η) - GS Y a q (α - η))) hlo_le_hi
  have hpt : ∀ η : ℝ, ‖((phiHat H η : ℝ) : ℂ) * (GMS Y a q Q (α - η) - GS Y a q (α - η))‖ ≤
      2 * (H : ℝ) * ‖GS Y a q (α₀ - η) - GMS Y a q Q (α₀ - η)‖ := fun η => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η), norm_sub_rev]
    have hsh : α - η = (α₀ - η) + (k : ℝ) * 1 := by rw [hk]; ring
    have hper_eq := (hD_per.int_mul k) (α₀ - η)
    rw [hsh]
    rw [hper_eq]
    exact mul_le_mul_of_nonneg_right (phiHat_le H η) (norm_nonneg _)
  have hintL : IntervalIntegrable (fun η : ℝ => ‖((phiHat H η : ℝ) : ℂ) * (GMS Y a q Q (α - η) - GS Y a q (α - η))‖)
      volume (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
    (intervalIntegrable_const (c := 2 * (H : ℝ) * (B₁ + B₂))).mono_fun'
      (((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).mul
        (((ts_fourier_measurable_GMS Y a q Q).sub (ts_fourier_continuous_GS Y a q).measurable).comp
          (measurable_const.sub measurable_id))).norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (phiHat_nonneg H η)]
        exact mul_le_mul (phiHat_le H η) ((norm_sub_le _ _).trans (add_le_add (hB₁ _) (hB₂ _)))
          (norm_nonneg _) (by positivity))
  have hintR : IntervalIntegrable (fun η : ℝ => ‖GS Y a q (α₀ - η) - GMS Y a q Q (α₀ - η)‖)
      volume (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
    (intervalIntegrable_const (c := B₂ + B₁)).mono_fun'
      ((((ts_fourier_continuous_GS Y a q).measurable.sub (ts_fourier_measurable_GMS Y a q Q)).comp
        (measurable_const.sub measurable_id)).norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hB₂ _) (hB₁ _)))
  have hmono := intervalIntegral.integral_mono_on hlo_le_hi hintL (hintR.const_mul (2 * (H : ℝ)))
    (fun η _ => hpt η)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hch := intervalIntegral.integral_comp_sub_left
    (f := fun β : ℝ => ‖GS Y a q β - GMS Y a q Q β‖) (d := α₀)
    (a := -1 / (2 * (H : ℝ))) (b := 1 / (2 * (H : ℝ)))
  have h1 : α₀ - -1 / (2 * (H : ℝ)) = α₀ + 1 / (2 * (H : ℝ)) := by ring
  rw [h1] at hch
  rw [hch] at hmono
  exact hni.trans hmono

/-- Generic Farey splitting: a subinterval of the base period of length at most 1 / H meets at most
two arcs of level Q (when 16 Q^2 is at most H), so an arcwise bound E gives the bound 2 E. -/
theorem rep_supq_sub {Q H : ℕ} {D : ℝ → ℝ} {E : ℝ} (hQ1 : 1 ≤ Q) (hHpos : (0 : ℝ) < (H : ℝ))
    (hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16) (hE_arc_nn : 0 ≤ E)
    (hint_diff : ∀ x y : ℝ, IntervalIntegrable D volume x y)
    (harc : ∀ t ∈ fareyArcs Q, ∀ v₁ v₂ : ℝ, v₁ ≤ v₂ → t.2.2.1 ≤ v₁ → v₂ ≤ t.2.2.2 →
      v₂ - v₁ ≤ 1 / (H : ℝ) → 2 * (H : ℝ) * ∫ β in v₁..v₂, D β ≤ E)
    (u₁ u₂ : ℝ) (hu1 : -(1 / ((Q : ℝ) + 1)) ≤ u₁) (hle : u₁ ≤ u₂)
    (hu2 : u₂ ≤ 1 - 1 / ((Q : ℝ) + 1)) (hlen : u₂ - u₁ ≤ 1 / (H : ℝ)) :
    2 * (H : ℝ) * ∫ β in u₁..u₂, D β ≤ 2 * E := by
  have hp := fareyArcs_props hQ1
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hpart : ∫ β in u₁..u₂, D β =
      ((fareyArcs Q).map fun t =>
        ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum := by
    have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (x₀ y₀ : ℝ),
        L ≠ [] → (∀ t, L.head? = some t → t.2.2.1 = x₀) → (∀ t, L.getLast? = some t → t.2.2.2 = y₀) →
        L.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) →
        ∫ β in (min (max x₀ u₁) u₂)..(min (max y₀ u₁) u₂), D β =
        (L.map fun t => ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum := by
      intro L
      induction L with
      | nil => intro _ _ hne; exact absurd rfl hne
      | cons t rest ih =>
        intro x₀ y₀ _ hhead hlast hch
        have hx₀ : t.2.2.1 = x₀ := hhead t rfl
        cases rest with
        | nil =>
          have hy₀ : t.2.2.2 = y₀ := hlast t rfl
          simp [hx₀, hy₀]
        | cons t' rest' =>
          have hrel := List.isChain_cons_cons.mp hch
          have hrec := ih t.2.2.2 y₀ (List.cons_ne_nil _ _) (fun w hw => by simp at hw; subst hw; exact hrel.1.symm)
            (fun w hw => hlast w (by rwa [List.getLast?_cons_cons])) hrel.2
          rw [List.map_cons, List.sum_cons, ← hrec, ← hx₀]
          exact (intervalIntegral.integral_add_adjacent_intervals (hint_diff _ _) (hint_diff _ _)).symm
    have hres := haux (fareyArcs Q) (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1))
      hp.nonempty hp.head_left hp.last_right hp.chain
    rwa [max_eq_right hu1, min_eq_left hle, max_eq_left (hle.trans hu2), min_eq_right hu2] at hres
  have hfilt_eq :
      ((fareyArcs Q).map fun t =>
        ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum =
      (((fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))).map fun t =>
        ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
        (L.map fun t => ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum =
        ((L.filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t ts ih =>
        intro hord
        have hts := ih (fun w hw => hord w (List.mem_cons_of_mem _ hw))
        have ht_le := hord t List.mem_cons_self
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂
        · rw [decide_eq_true hact, if_pos rfl, List.map_cons, List.sum_cons, hts]
        · rw [decide_eq_false hact, if_neg Bool.false_ne_true, hts]
          have heq_end : min (max t.2.2.1 u₁) u₂ = min (max t.2.2.2 u₁) u₂ := by
            by_cases h1 : u₁ < t.2.2.2
            · have h2 : u₂ ≤ t.2.2.1 := by by_contra hlt; exact hact ⟨h1, not_le.mp hlt⟩
              rw [max_eq_left (hle.trans h2), min_eq_right h2, max_eq_left (hle.trans (h2.trans ht_le)),
                min_eq_right (h2.trans ht_le)]
            · push_neg at h1
              rw [max_eq_right (ht_le.trans h1), max_eq_right h1]
          rw [heq_end, intervalIntegral.integral_same, zero_add]
    exact haux (fareyArcs Q) fun t ht => by
      have hv := hp.valid t ht
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
  have hpw_disj : (fareyArcs Q).Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
        L.IsChain (fun a b => a.2.2.2 = b.2.2.1) → L.Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hord hc
        cases xs with
        | nil => simp
        | cons y rest =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun w hw => hord w (List.mem_cons_of_mem _ hw)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hpw⟩
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hrel.1.le
          · exact (hrel.1.le.trans (hord y (List.mem_cons_of_mem _ List.mem_cons_self))).trans
              ((List.pairwise_cons.mp hpw).1 z hzr)
    exact haux (fareyArcs Q) (fun t ht => by
      have hv := hp.valid t ht
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]) hp.chain
  set active := (fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))
  have hact_pw : active.Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := hpw_disj.sublist (List.filter_sublist)
  have hact_len : active.length ≤ 2 := by
    cases hL : active with
    | nil => simp
    | cons a l1 =>
      cases l1 with
      | nil => simp
      | cons b l2 =>
        cases l2 with
        | nil => simp
        | cons c l3 =>
          exfalso
          rw [hL] at hact_pw
          have ha_mem : a ∈ active := by rw [hL]; simp
          have hb_mem : b ∈ active := by rw [hL]; simp
          have hc_mem : c ∈ active := by rw [hL]; simp
          have ha_act : u₁ < a.2.2.2 ∧ a.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp ha_mem).2
          have hc_act : u₁ < c.2.2.2 ∧ c.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp hc_mem).2
          have hab_le : a.2.2.2 ≤ b.2.2.1 := (List.pairwise_cons.mp hact_pw).1 b (by simp)
          have hbc_le : b.2.2.2 ≤ c.2.2.1 :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hact_pw).2).1 c (by simp)
          have hbv := hp.valid b (List.mem_filter.mp hb_mem).1
          have hb_width : 1 / ((b.2.1 : ℝ) * (Q : ℝ)) ≤ b.2.2.2 - b.2.2.1 := by
            have h1 := hbv.2.2.2.2.1; have h2 := hbv.2.2.2.2.2.2.1
            have h3 : 1 / (2 * (b.2.1 : ℝ) * (Q : ℝ)) + 1 / (2 * (b.2.1 : ℝ) * (Q : ℝ)) =
                1 / ((b.2.1 : ℝ) * (Q : ℝ)) := by ring
            linarith
          have hinv_ge : 16 / (H : ℝ) ≤ 1 / ((b.2.1 : ℝ) * (Q : ℝ)) := by
            have hbr : (b.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hbv.2.1
            have hbr_pos : (0 : ℝ) < (b.2.1 : ℝ) := by exact_mod_cast hbv.1
            rw [div_le_div_iff₀ hHpos (by positivity)]
            nlinarith only [hbr, hQsq_le, hQpos, hbr_pos]
          linarith only [ha_act.1, hc_act.2, hab_le, hbc_le, hb_width, hinv_ge, hlen,
            show 16 / (H : ℝ) = 16 * (1 / (H : ℝ)) by ring, show (0 : ℝ) < 1 / (H : ℝ) by positivity]
  have hterm_le : ∀ t ∈ active,
      2 * (H : ℝ) * (∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β) ≤ E := by
    intro t ht
    have htf := List.mem_filter.mp ht
    have htv := hp.valid t htf.1
    have hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂ := of_decide_eq_true htf.2
    set v₁ : ℝ := min (max t.2.2.1 u₁) u₂
    set v₂ : ℝ := min (max t.2.2.2 u₁) u₂
    have hv1_eq : v₁ = max t.2.2.1 u₁ := min_eq_left (max_le hact.2.le hle)
    have hv2_eq : v₂ = min t.2.2.2 u₂ := by dsimp only [v₂]; rw [max_eq_left hact.1.le]
    have hv_le : v₁ ≤ v₂ := by
      rw [hv1_eq, hv2_eq]; exact le_min (max_le (by
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
          positivity
        linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]) hact.1.le) (max_le hact.2.le hle)
    have hvL : t.2.2.1 ≤ v₁ := by rw [hv1_eq]; exact le_max_left _ _
    have hvR : v₂ ≤ t.2.2.2 := by rw [hv2_eq]; exact min_le_left _ _
    have hv_len : v₂ - v₁ ≤ 1 / (H : ℝ) := by
      have h1 : u₁ ≤ v₁ := by rw [hv1_eq]; exact le_max_right _ _
      have h2 : v₂ ≤ u₂ := by rw [hv2_eq]; exact min_le_right _ _
      linarith
    exact harc t htf.1 v₁ v₂ hv_le hvL hvR hv_len
  rw [hpart, hfilt_eq]
  have hmul_sum : 2 * (H : ℝ) * (active.map fun t =>
      ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum =
      (active.map fun t =>
        2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum := by
    clear hact_len hterm_le hact_pw
    induction active with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
  rw [hmul_sum]
  have hsum_le : (active.map fun t =>
      2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum ≤
      (active.length : ℝ) * E := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L,
        2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β ≤ E) →
        (L.map fun t =>
          2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), D β).sum ≤
        (L.length : ℝ) * E := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t ts ih =>
        intro hle'
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hle' t List.mem_cons_self
        have h2 := ih fun w hw => hle' w (List.mem_cons_of_mem _ hw)
        linarith
    exact haux active hterm_le
  have hlenR : (active.length : ℝ) ≤ 2 := by exact_mod_cast hact_len
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hlenR hE_arc_nn)

/-- Generic wrap step: a window of length 1 / H centred in the base period splits into at most two
pieces inside the base period (using 1-periodicity), each bounded by the subinterval bound. -/
theorem rep_supq_wrap {Q H : ℕ} {D : ℝ → ℝ} {E : ℝ} (hHpos : (0 : ℝ) < (H : ℝ))
    (h1H_lt1 : 1 / (H : ℝ) < 1) (hE_arc_nn : 0 ≤ E)
    (hint_diff : ∀ x y : ℝ, IntervalIntegrable D volume x y)
    (hD_per : Function.Periodic D 1)
    (hsub_bd : ∀ u₁ u₂ : ℝ, -(1 / ((Q : ℝ) + 1)) ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 - 1 / ((Q : ℝ) + 1) →
      u₂ - u₁ ≤ 1 / (H : ℝ) → 2 * (H : ℝ) * ∫ β in u₁..u₂, D β ≤ 2 * E)
    (α₀ : ℝ) (hα₀_lo : -(1 / ((Q : ℝ) + 1)) ≤ α₀) (hα₀_hi : α₀ < 1 - 1 / ((Q : ℝ) + 1)) :
    2 * (H : ℝ) * ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), D β ≤ 4 * E := by
  set L₀ : ℝ := -(1 / ((Q : ℝ) + 1))
  set R₀ : ℝ := 1 - 1 / ((Q : ℝ) + 1)
  have h12H_pos : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
  have h12H_lt1 : 1 / (2 * (H : ℝ)) < 1 := by
    have h2 : 1 / (2 * (H : ℝ)) = (1 / (H : ℝ)) / 2 := by ring
    linarith
  have h12H_le : 1 / (2 * (H : ℝ)) ≤ 1 / (H : ℝ) := by
    have h2 : 1 / (2 * (H : ℝ)) = (1 / (H : ℝ)) / 2 := by ring
    have : (0 : ℝ) < 1 / (H : ℝ) := by positivity
    linarith
  have hlen_full : (α₀ + 1 / (2 * (H : ℝ))) - (α₀ - 1 / (2 * (H : ℝ))) = 1 / (H : ℝ) := by ring
  have hLR : L₀ + 1 = R₀ := by dsimp only [L₀, R₀]; ring
  by_cases hleft : α₀ - 1 / (2 * (H : ℝ)) < L₀
  · have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hint_diff (α₀ - 1 / (2 * (H : ℝ))) L₀) (hint_diff L₀ (α₀ + 1 / (2 * (H : ℝ))))).symm
    rw [hsp, mul_add]
    have hsh1 : ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..L₀, D β =
        ∫ β in (α₀ - 1 / (2 * (H : ℝ)) + 1)..R₀, D β := by
      have hc := intervalIntegral.integral_comp_add_right
        (f := D) (d := (1 : ℝ)) (a := α₀ - 1 / (2 * (H : ℝ))) (b := L₀)
      have hfn : ∀ β : ℝ, D (β + 1) = D β := hD_per
      simp_rw [hfn] at hc
      rwa [hLR] at hc
    rw [hsh1]
    have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ)) + 1) R₀
      (by linarith) (by linarith) le_rfl (by linarith)
    have hb2 := hsub_bd L₀ (α₀ + 1 / (2 * (H : ℝ)))
      le_rfl (by linarith) (by linarith) (by linarith)
    linarith [hb1, hb2]
  · push_neg at hleft
    by_cases hright : R₀ < α₀ + 1 / (2 * (H : ℝ))
    · have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hint_diff (α₀ - 1 / (2 * (H : ℝ))) R₀) (hint_diff R₀ (α₀ + 1 / (2 * (H : ℝ))))).symm
      rw [hsp, mul_add]
      have hsh2 : ∫ β in R₀..(α₀ + 1 / (2 * (H : ℝ))), D β =
          ∫ β in L₀..(α₀ + 1 / (2 * (H : ℝ)) - 1), D β := by
        have hc := intervalIntegral.integral_comp_add_right
          (f := D) (d := (1 : ℝ)) (a := L₀) (b := α₀ + 1 / (2 * (H : ℝ)) - 1)
        have hfn : ∀ β : ℝ, D (β + 1) = D β := hD_per
        simp_rw [hfn] at hc
        rw [hLR, sub_add_cancel] at hc
        exact hc.symm
      rw [hsh2]
      have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ))) R₀ hleft (by linarith) le_rfl (by linarith)
      have hb2 := hsub_bd L₀ (α₀ + 1 / (2 * (H : ℝ)) - 1) le_rfl (by linarith)
        (by linarith) (by linarith)
      linarith [hb1, hb2]
    · push_neg at hright
      have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ))) (α₀ + 1 / (2 * (H : ℝ))) hleft (by linarith)
        hright hlen_full.le
      linarith [hb1, hE_arc_nn]

/-- Sup bound for the averaged smoothed error at the Farey level floor (sqrt H / 4):
the analogue of SingleN2sMain.norm_Herr_sup_le (FareyErrorSup.lean). Proof route: clone
norm_Herr_sup_le. |HSA| <= average of |HS (X + i)|, and |HS| <= 2 H times the integral of
|GMS - GS| over a window of length 1/H; by periodicity move the window into the base period,
split it along fareyArcs (at most 2 arcs meet it), and apply rep_arc_bound on each piece. -/
theorem rep_sup_level : ∃ C : ℝ, 0 < C ∧ ∀ (X a q H : ℕ) (α : ℝ),
    100000 ≤ X → 2 ≤ q → 400 ≤ H → (2000 * (q : ℝ) * (H : ℝ)) * (Real.log (H : ℝ)) ^ 2 ≤ (X : ℝ) →
    ‖HSA X a q H ⌊Real.sqrt (H : ℝ) / 4⌋₊ α‖ ≤
      C * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_a, hCa_pos, hCa⟩ := rep_arc_bound
  refine ⟨4 * C_a, by positivity, ?_⟩
  intro X a q H α hX hq2 hH h2000
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊ with hQdef
  have hq1 : 1 ≤ q := by omega
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ5 : 5 ≤ Q := Nat.le_floor (by push_cast; linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have h1H_lt1 : 1 / (H : ℝ) < 1 := by
    rw [div_lt_one hHpos]
    have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  set N : ℝ := ((X / 8 : ℕ) : ℝ) with hNdef
  have hN : 0 ≤ N := by positivity
  set E : ℝ := C_a * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 with hEdef
  have hE : 0 ≤ E := by positivity
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ, D = fun β => (1 / N) * ∑ i ∈ Finset.range (X / 8),
      ‖GS (X + i) a q β - GMS (X + i) a q Q β‖ := ⟨_, rfl⟩
  have hDint : ∀ x y : ℝ, IntervalIntegrable D volume x y := fun x y => by
    have h := (IntervalIntegrable.sum (Finset.range (X / 8))
      (fun i _ => rep_supq_int (X + i) a q Q x y)).const_mul (1 / N)
    refine h.congr (fun β _ => ?_)
    rw [hDdef]
    simp only [Finset.sum_apply]
  have hDper : Function.Periodic D 1 := fun β => by
    rw [hDdef]
    exact congrArg (fun s => (1 / N) * s) (Finset.sum_congr rfl fun i _ => rep_supq_per (X + i) a q Q hq1 β)
  have harc : ∀ t ∈ fareyArcs Q, ∀ v₁ v₂ : ℝ, v₁ ≤ v₂ → t.2.2.1 ≤ v₁ → v₂ ≤ t.2.2.2 →
      v₂ - v₁ ≤ 1 / (H : ℝ) → 2 * (H : ℝ) * ∫ β in v₁..v₂, D β ≤ E := by
    intro t ht v₁ v₂ hv_le hvL hvR hv_len
    have htv := (fareyArcs_props hQ1).valid t ht
    have heq : ∫ β in v₁..v₂, D β = (1 / N) * ∑ i ∈ Finset.range (X / 8),
        ∫ β in v₁..v₂, ‖GS (X + i) a q β - MS (X + i) a q t.1 t.2.1 (β - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
      have hcongr : ∫ β in v₁..v₂, D β = ∫ β in v₁..v₂, (1 / N) * ∑ i ∈ Finset.range (X / 8),
          ‖GS (X + i) a q β - MS (X + i) a q t.1 t.2.1 (β - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ β ∂volume, β ≠ t.2.2.2 := by rw [ae_iff]; simp
        filter_upwards [hne] with β hne' hβ
        rw [Set.uIoc_of_le hv_le] at hβ
        have hmem : β ∈ Set.Ico t.2.2.1 t.2.2.2 :=
          ⟨hvL.trans hβ.1.le, lt_of_le_of_ne (hβ.2.trans hvR) hne'⟩
        have hbig : β ∈ Set.Ico (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1)) :=
          ⟨htv.2.2.2.2.2.2.2.2.1.trans hmem.1, lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2⟩
        rw [hDdef]
        refine congrArg (fun s => (1 / N) * s) (Finset.sum_congr rfl fun i _ => ?_)
        rw [ts_fourier_GMS_eq_base_of_mem hbig.1 hbig.2, ts_fourier_GMSbase_eq_on_arc hQ1 ht hmem]
      rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      intro i _
      exact ((ts_fourier_continuous_GS (X + i) a q).sub
        ((ts_fourier_continuous_MS (X + i) a q t.1 t.2.1).comp
          (continuous_id.sub continuous_const))).norm.intervalIntegrable _ _
    rw [heq]
    exact hCa X a q H t.1 t.2.1 t.2.2.1 t.2.2.2 v₁ v₂ hX hq2 hH h2000 htv.1 htv.2.1 htv.2.2.2.1
      htv.2.2.2.2.2.1 htv.2.2.2.2.2.2.2.1 hv_le hvL hvR hv_len
  have hsub := rep_supq_sub hQ1 hHpos hQsq_le hE hDint harc
  set k : ℤ := ⌊α + 1 / ((Q : ℝ) + 1)⌋ with hkdef
  set α₀ : ℝ := α - (k : ℝ) with hα₀def
  have hα₀_lo : -(1 / ((Q : ℝ) + 1)) ≤ α₀ := by
    rw [hα₀def, hkdef]; linarith [Int.floor_le (α + 1 / ((Q : ℝ) + 1))]
  have hα₀_hi : α₀ < 1 - 1 / ((Q : ℝ) + 1) := by
    rw [hα₀def, hkdef]; linarith [Int.lt_floor_add_one (α + 1 / ((Q : ℝ) + 1))]
  have hwin := rep_supq_wrap hHpos h1H_lt1 hE hDint hDper hsub α₀ hα₀_lo hα₀_hi
  have hHSA : ‖HSA X a q H Q α‖ ≤ (1 / N) * ∑ i ∈ Finset.range (X / 8), ‖HS (X + i) a q H Q α‖ := by
    unfold HSA
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hstep : (1 / N) * ∑ i ∈ Finset.range (X / 8), ‖HS (X + i) a q H Q α‖ ≤
      (1 / N) * ∑ i ∈ Finset.range (X / 8), 2 * (H : ℝ) *
        ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), ‖GS (X + i) a q β - GMS (X + i) a q Q β‖ := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact rep_supq_HS_le (X + i) a q H Q hq1 hH1 α α₀ k (by rw [hα₀def]; ring)
  have hDeq : (1 / N) * ∑ i ∈ Finset.range (X / 8), 2 * (H : ℝ) *
        ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), ‖GS (X + i) a q β - GMS (X + i) a q Q β‖ =
      2 * (H : ℝ) * ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), D β := by
    rw [hDdef]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun i _ => rep_supq_int (X + i) a q Q _ _), ← Finset.mul_sum]
    ring
  calc ‖HSA X a q H Q α‖ ≤ 2 * (H : ℝ) * ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), D β := by
        rw [← hDeq]; exact hHSA.trans hstep
    _ ≤ 4 * E := hwin
    _ = 4 * C_a * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by rw [hEdef]; ring

end KcHP
end
