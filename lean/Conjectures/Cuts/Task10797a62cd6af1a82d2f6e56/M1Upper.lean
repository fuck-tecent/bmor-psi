import Mathlib
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Main
import Conjectures.Cuts.Task4ebebaabe61f88e59ca9776b

section
namespace Bmor10797aBudget

theorem lower_le_upper {φ c s L u D t extra p : ℝ} (hφ : 4 ≤ φ) (hc : 15 ≤ c) (hs : 0 < s)
    (hL : 0 ≤ L) (hLmax : L ≤ 29) (hu : 9 ≤ u) (hD : 0 ≤ D)
    (ht : t ≤ 7) (hp : 0 < p) (hp4 : p ≤ 4) (hδmax : c / s ≤ 1) :
    let δ := c / s
    let lead := (1 / p) * (u ^ 2 / 2 + D * u)
    let lo := lead - 0.4257 * u + 1.9119 * D + 11.049
    let hi := lead - 0.425 * u + 1.913 * D + 11.052
    (φ - 1) / φ * ((1 + δ ^ 2 / 8) * lo + extra / s) +
      (1 / φ) * L ^ 2 / (8 * p) + (1 / φ) * t * L / s + c / φ ≤
    (φ - 1) / φ * ((1 + 0.55 * δ) * hi + extra / s) +
      (1 / φ) * (1 + 1.1 * δ) * (L + 2 * δ) ^ 2 / (8 * p) + (c / φ) * (1 + 1.2 * δ) := by
  intro δ lead lo hi
  have hφp : 0 < φ := by linarith only [hφ]
  have hd : 0 ≤ δ := div_nonneg (by linarith only [hc]) hs.le
  have hu0 : 0 ≤ u := by linarith only [hu]
  have hbase : u ^ 2 / 8 ≤ lead := by
    have hnum : 0 ≤ u ^ 2 / 2 := by positivity
    have hinv : (1 / 4 : ℝ) ≤ 1 / p := one_div_le_one_div_of_le hp hp4
    calc u ^ 2 / 8 = (1 / 4 : ℝ) * (u ^ 2 / 2) := by ring
         _ ≤ 1 / p * (u ^ 2 / 2) := mul_le_mul_of_nonneg_right hinv hnum
         _ ≤ lead := by dsimp [lead]; gcongr; exact le_add_of_nonneg_right (mul_nonneg hD hu0)
  have hhi : 0 ≤ hi := by
    dsimp [hi]
    nlinarith only [hbase, mul_nonneg hu0 (sub_nonneg.mpr hu), hD, hu0]
  have hcmp : lo ≤ hi := by dsimp [lo, hi]; linarith only [hu0, hD]
  have hδsq : 1 + δ ^ 2 / 8 ≤ 1 + 0.55 * δ := by
    change δ ≤ 1 at hδmax
    nlinarith only [hd, mul_nonneg hd (sub_nonneg.mpr hδmax)]
  have hnp : (φ - 1) / φ * ((1 + δ ^ 2 / 8) * lo + extra / s) ≤ (φ - 1) / φ * ((1 + 0.55 * δ) * hi + extra / s) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith only [hφ]) hφp.le)
    apply add_le_add_left
    exact (mul_le_mul_of_nonneg_left hcmp (by positivity)).trans (mul_le_mul_of_nonneg_right hδsq hhi)
  have hquad : L ^ 2 ≤ (1 + 1.1 * δ) * (L + 2 * δ) ^ 2 := by
    calc L ^ 2 ≤ (L + 2 * δ) ^ 2 := pow_le_pow_left₀ hL (by linarith only [hd]) 2
         _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hd])
  have hpri : (1 / φ) * L ^ 2 / (8 * p) ≤ (1 / φ) * (1 + 1.1 * δ) * (L + 2 * δ) ^ 2 / (8 * p) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc (1 / φ)]
    exact mul_le_mul_of_nonneg_left hquad (by positivity)
  have tL : t * L ≤ 203 := (mul_le_mul_of_nonneg_right ht hL).trans (by linarith only [hLmax])
  have enough : t * L ≤ 1.2 * c ^ 2 := by nlinarith only [tL, hc, sq_nonneg (c - 15)]
  have hrest : (1 / φ) * t * L / s + c / φ ≤ (c / φ) * (1 + 1.2 * δ) := by
    dsimp [δ]
    field_simp [hφp.ne', hs.ne']
    nlinarith only [enough]
  linarith only [hnp, hpri, hrest]

end Bmor10797aBudget
end

section
namespace Bmor10797aLower

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma zeroSum_bound_10000 {q : ℕ} (hq2 : 2 ≤ q) {U : ℝ} (hU : 10000 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.047 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hdiv_10k : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 10000 := fun a ha =>
    div_le_div_of_nonneg_left ha (by norm_num) hU
  have hlog_div1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (q : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (q : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((q : ℝ) * 2) = Real.log (q : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hp12 : zeroSumPart12 q U =
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
    unfold zeroSumPart12 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2]
  have hp3 : zeroSumPart3 q U =
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
    unfold zeroSumPart3
    rw [hlog_div2]
  have hpart3_div : (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U ≤
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 / 10000) * Real.log U := by
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith
    have hb : 0 ≤ 0.35 * Real.log U := by linarith
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 * Real.log U) / 10000 :=
          (add_le_add (hdiv_10k _ ha) (hdiv_10k _ hb))
      _ = _ := by ring
  have hpi_alg :
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K)) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) =
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) +
        (1 / Real.pi) * (-(K - 1.5) * Real.log U) +
        (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
        (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) := by
    ring
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U ≤ -0.4257 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by linarith
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000 ≤ -0.4257 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000) * Real.log U := by ring
      _ ≤ -0.4257 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ) ≤ 1.9119 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) ≤ 1.9119 := by linarith
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.9119 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 10000) ≤ 11.047 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (0.693147 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by nlinarith only [hl2_lo]
    have hKmul : K * Real.log 2 ≤ 2.8380 * 0.693148 := by nlinarith only [hK_lo, hK_hi, hl2_lo, hl2_hi]
    have hneg_val : 3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K) ≤ -8.213 := by
      linarith only [hl2_lo, hl2_hi, hK_lo, hK_hi, hl2_sq, hKmul]
    have hdiv_pi : (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) ≤
        -8.213 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.213) := mul_le_mul_of_nonneg_left hneg_val (by positivity)
        _ ≤ (1 / 3.1416) * (-8.213) := by nlinarith only [hinv_pi_lo]
        _ = -8.213 / 3.1416 := by ring
    linarith only [hdiv_pi, hl2_hi]
  linarith only [hp12, hp3, hpart3_div, hpi_alg, hlinU, hlinD, hconst_bnd]

private lemma primitiveCharacter_smooth_bound_10000 (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    (χq : DirichletCharacter ℂ q) (hχq : χq.IsPrimitive) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10k : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hU36 : 36 ≤ 2 / δ := by linarith only [hU10k]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact zero_re_eq_half hGRH χq hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU36]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 le_rfl χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU36]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail_qm := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hnq_le : nUpper q T ≤ nUpper (qmaxNat d) T := by
    unfold nUpper
    have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
    have hTpos : 0 < T := by positivity
    have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
        Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) :=
      Real.log_le_log (by positivity) (by gcongr)
    gcongr
  have hztail : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 :=
    (show U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 by gcongr).trans hztail_qm
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 hU36
  have hzb := zeroSum_bound_10000 hq2 hU10k
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U +
      (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049) := by
    have h1 : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h2 : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by
      gcongr
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
        ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith only [h1, h2]
      _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hzb]
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ (0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ))) +
          Real.sqrt y * (1 + δ ^ 2 / 8) *
            ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
              0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) := by
        have h2 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) +
            0.01 + 5 * (Real.log x + 2 * δ)) := by
          linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
        linarith only [h2, hzero_le]
    _ = _ := by ring

private lemma nonprincipal_smooth_bound_10000 (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10k : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        (((1 / Real.pi) * Real.log (2 / δ) + 1.9119) * Real.log (χ.conductor : ℝ) +
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049)) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith
    nlinarith
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith)
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim := primitiveCharacter_smooth_bound_10000 hGRH hq2 hqm hqm2 hqm_le_d χq hχq hx hd_lt hδ_lo hδ18 hU10k hy_lo hy_hi
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  have htri : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  have hring :
      (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
        0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049 =
      ((1 / Real.pi) * Real.log (2 / δ) + 1.9119) * Real.log (q : ℝ) +
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049) := by ring
  rw [hring] at hprim
  linarith only [htri, h1, hprim]

theorem lower_of_conductor (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x c D_hi : ℝ} (hx : 360000000000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hc_lo : 15 ≤ c) (hc_hi : c ≤ 120) (hD_nn : 0 ≤ D_hi)
    (hD_avg : ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ ((d.totient : ℝ) - 1) * D_hi) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) -
      0.4257 * Real.log (2 / δ) + 1.9119 * D_hi + 11.049
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x +
      c / φ
    x / φ - psiAP x d a ≤ Real.sqrt x * err_lo := by
  have : NeZero d := ⟨by omega⟩
  intro δ p123 extra φ err_lo
  have hx340 : 340000 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (600000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr; linarith only [hc_lo]
  have hδ_ub : δ ≤ 120 / 600000 := by
    dsimp [δ]
    calc c / Real.sqrt x ≤ 120 / Real.sqrt x := by gcongr
      _ ≤ 120 / 600000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  have hδ18 : δ ≤ 1 / 18 := hδ_ub.trans (by norm_num)
  have hU10k : 10000 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ_ub]
  have hsw_lo := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).1
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp (-δ) := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := hy_def.symm.le
  have hyh : y ≤ x * Real.exp δ := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (-δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_le : Real.sqrt y ≤ Real.sqrt x := by
    rw [hsy_sq]
    exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    classical
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hsub : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℕ) + 1 = d.totient := by omega
    have hsubR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) + 1 = φ := by
      dsimp [φ]; exact_mod_cast hsub
    linarith only [hsubR]
  let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
  let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    classical
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : S_princ - φ * S_ap =
      -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; dsimp [S_princ]; ring
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10k])
  have hcoeff_nn : 0 ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.9119) := by
    positivity
  let K0 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) *
    ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049) + extra
  let K1 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.9119)
  have ho : S_princ - φ * S_ap ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
    rw [hdiff_eq]
    calc -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re
        ≤ |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
            ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| :=
          neg_le_abs _
      _ ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
            ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            (K1 * Real.log (χ.conductor : ℝ) + K0) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
          rw [norm_mul]
          have h1 : ‖χ (a : ZMod d)⁻¹‖ *
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
          have h2 := nonprincipal_smooth_bound_10000 hGRH hd χ hχ1 hx340 hd_lt hδ_lo hδ18 hU10k hyl hyh
          exact h1.trans (h2.trans_eq (by dsimp [K0, K1]; ring))
      _ = K1 * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            Real.log (χ.conductor : ℝ)) + (φ - 1) * K0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcards]
      _ ≤ K1 * ((φ - 1) * D_hi) + (φ - 1) * K0 :=
          (add_le_add (mul_le_mul_of_nonneg_left hD_avg hcoeff_nn) le_rfl)
      _ = (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
          dsimp [K0, K1, p123]; ring
  have hp123_nn : 0 ≤ p123 := by
    dsimp [p123]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d4.le.trans (by norm_num)
    have hinv4 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4
    have hquad : (Real.log (2 / δ)) ^ 2 / 8 ≤
        (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) := by
      have h1 : (Real.log (2 / δ)) ^ 2 / 2 ≤ (Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ) := by
        linarith only [mul_nonneg hD_nn hlogU_nn]
      calc (Real.log (2 / δ)) ^ 2 / 8 = (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) := by ring
        _ ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) :=
            mul_le_mul hinv4 h1 (by positivity) (by positivity)
    have hsq : 0 ≤ (Real.log (2 / δ) - 1.7028) ^ 2 := sq_nonneg _
    nlinarith only [hquad, hsq, hD_nn]
  have hnonp_le : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by
    have hfac_nn : 0 ≤ (1 + δ ^ 2 / 8) * p123 := mul_nonneg (by positivity) hp123_nn
    calc Real.sqrt y * (1 + δ ^ 2 / 8) * p123 = Real.sqrt y * ((1 + δ ^ 2 / 8) * p123) := by ring
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * p123) := mul_le_mul_of_nonneg_right hsy_le hfac_nn
      _ = Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by ring
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have heq : y * Real.exp (-δ) = x * Real.exp (-2 * δ) := by
      rw [hy_def, mul_assoc, ← Real.exp_add]; ring_nf
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    rw [heq]; nlinarith only [h1, hδ0, hδ18, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).1
  have hyexp_x : y * Real.exp δ = x := by
    rw [hy_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog_ey : Real.log (Real.exp δ * y) = Real.log x := by rw [mul_comm, hyexp_x]
  conv at hprinc => lhs; rw [hyexp_x, hlog_ey]
  have hsinh1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]; exact sinh_div_sq_ge_one (by positivity)
  have hmain_lo : y ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
    le_mul_of_one_le_right hy_pos.le hsinh1
  have hx_sub_y : x - y ≤ Real.sqrt x * c := by
    have h1 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    calc x - y = x * (1 - Real.exp (-δ)) := by rw [hy_def]; ring
      _ ≤ x * δ := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c := by field_simp [hsx_pos.ne']
  have hcard_le : (d.primeFactors.card : ℝ) * Real.log x ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x :=
    mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega))
      (Real.log_nonneg (by linarith only [hx]))
  have hsw' : S_ap ≤ psiAP x d a := by
    simpa only [S_ap, ← hy_def] using hsw_lo
  have hnonp_mul : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
    mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
  have h1 : x - φ * psiAP x d a ≤
      Real.sqrt x * c +
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (d : ℝ) / Real.log 2) * Real.log x +
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) := by
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    linarith only [hmul_phi, ho, hnonp_mul, hprinc, hmain_lo, hx_sub_y, hcard_le]
  have halg : Real.sqrt x * err_lo * φ =
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) +
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (d : ℝ) / Real.log 2) * Real.log x +
      Real.sqrt x * c := by
    dsimp [err_lo]; field_simp [hφpos.ne', hsx_pos.ne']
  have hsub_eq : x / φ - psiAP x d a = (x - φ * psiAP x d a) / φ := by
    field_simp [hφpos.ne']
  rw [hsub_eq, div_le_iff₀ hφpos]
  linarith only [h1, halg]

end Bmor10797aLower
end

noncomputable section
namespace Bmor10797aUpper

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp

private lemma zeroSum_bound_10000 {q : ℕ} (hq2 : 2 ≤ q) {U : ℝ} (hU : 10000 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.050 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith only [hU]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU])
  have hdiv_10000 : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 10000 := fun a ha =>
    div_le_div_of_nonneg_left ha (by norm_num) hU
  have hlog_div1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (q : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (q : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((q : ℝ) * 2) = Real.log (q : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hp12 : zeroSumPart12 q U =
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
    unfold zeroSumPart12 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2]
  have hp3 : zeroSumPart3 q U =
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
    unfold zeroSumPart3
    rw [hlog_div2]
  have hpart3_div : (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U ≤
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 / 10000) * Real.log U := by
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith only [hDq_nn]
    have hb : 0 ≤ 0.35 * Real.log U := by linarith only [hlogU_nn]
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 * Real.log U) / 10000 :=
          (add_le_add (hdiv_10000 _ ha) (hdiv_10000 _ hb))
      _ = _ := by ring
  have hpi_alg :
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K)) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) =
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) +
        (1 / Real.pi) * (-(K - 1.5) * Real.log U) +
        (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
        (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) := by
    ring
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U ≤ -0.425 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by change 2.8377 ≤ K at hK_lo; linarith only [hK_lo]
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith only [hK15]) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000 ≤ -0.425 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith only [h1, this]
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000) * Real.log U := by ring
      _ ≤ -0.425 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ) ≤ 1.913 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith only [hl2_lo]
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) ≤ 1.913 := by
      linarith only [h1]
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.913 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 10000) ≤ 11.050 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (0.693147 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by nlinarith only [hl2_lo]
    have hKmul : K * Real.log 2 ≤ 2.8380 * 0.693148 := by nlinarith only [hK_lo, hK_hi, hl2_lo, hl2_hi]
    have hneg_val : 3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K) ≤ -8.213 := by
      linarith only [hl2_lo, hl2_hi, hK_lo, hK_hi, hl2_sq, hKmul]
    have hdiv_pi : (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) ≤
        -8.213 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.213) := mul_le_mul_of_nonneg_left hneg_val (by positivity)
        _ ≤ (1 / 3.1416) * (-8.213) := by nlinarith only [hinv_pi_lo]
        _ = -8.213 / 3.1416 := by ring
    linarith only [hdiv_pi, hl2_hi]
  linarith only [hp12, hp3, hpart3_div, hpi_alg, hlinU, hlinD, hconst_bnd]

private lemma nonprincipal_smooth_bound_q (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10000 : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (χ.conductor : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (χ.conductor : ℝ) + 11.052) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith only [this, hy2])
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact zero_re_eq_half hGRH χq hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU10000]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 le_rfl χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU10000]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail_qm := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hztail_q : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 := by
    have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
    have hTpos : 0 < T := by positivity
    have hqt : nUpper q T ≤ nUpper (qmaxNat d) T := by
      unfold nUpper
      have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr
    have hle : U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 := by gcongr
    exact hle.trans hztail_qm
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 (by linarith only [hU10000])
  have hzb := zeroSum_bound_10000 hq2 hU10000
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052) := by
    have h12_le : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h3_le : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by gcongr
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
        ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith only [h12_le, h3_le]
      _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hzb]
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (q : ℝ) + 11.052) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  have hprim : ‖S_prim‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (q : ℝ) + 11.052) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 + 5 * (Real.log x + 2 * δ)) := by
    have h2 : ‖S_prim + Zs‖ ≤
        0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ)) := by
      linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
    have htri : ‖S_prim‖ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := by
      calc ‖S_prim‖ = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
        _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    linarith only [htri, h2, hzero_le]
  have htri2 : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  linarith only [htri2, h1, hprim]

private def qmaxNat1 (m : ℕ) : ℕ := if m ≤ 2 then 1 else qmaxNat m

private lemma card_nonprincipal (m : ℕ) [NeZero m] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1)).card = m.totient - 1 := by
  classical
  have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ m => χ ≠ 1) (s := Finset.univ)
  have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => ¬ χ ≠ 1)) = {1} := by ext χ; simp
  rw [heq1, Finset.card_singleton] at hc1
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ m)).card = m.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hpos : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  omega

private lemma conductor_le_qmaxNat1_of_ne_one {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (hψ : ψ ≠ 1) :
    ψ.conductor ≤ qmaxNat1 m := by
  by_cases hm : m ≤ 2
  · have hm_tot : m.totient = 1 := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> decide
    have hcard := card_nonprincipal m
    rw [hm_tot] at hcard
    have hmem : ψ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩
    have hpos : 0 < (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1)).card :=
      Finset.card_pos.mpr ⟨ψ, hmem⟩
    omega
  · unfold qmaxNat1
    simp [hm]
    exact conductor_le_qmaxNat (by omega) ψ

private lemma sum_log_cond_le_of_two_divisors {d m₁ m₂ : ℕ} [NeZero d]
    (hd : 3 ≤ d) (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂)
    (hm₁ : m₁ ∣ d) (hm₂ : m₂ ∣ d) (hcop : Nat.Coprime m₁ m₂) :
    (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 ∧
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), Real.log (χ.conductor : ℝ) ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
      ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
  classical
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)
  let S₁ := Finset.univ.filter (fun ψ : DirichletCharacter ℂ m₁ => ψ ≠ 1)
  let S₂ := Finset.univ.filter (fun ψ : DirichletCharacter ℂ m₂ => ψ ≠ 1)
  let A₁ := S₁.image (DirichletCharacter.changeLevel hm₁)
  let A₂ := S₂.image (DirichletCharacter.changeLevel hm₂)
  have hA₁_sub : A₁ ⊆ S := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact (Finset.mem_filter.mp hψ).2 ((DirichletCharacter.changeLevel_eq_one_iff hm₁).mp heq)
  have hA₂_sub : A₂ ⊆ S := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact (Finset.mem_filter.mp hψ).2 ((DirichletCharacter.changeLevel_eq_one_iff hm₂).mp heq)
  have hdisj : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr fun χ hχ₁ hχ₂ => ?_
    rcases Finset.mem_image.mp hχ₁ with ⟨ψ₁, _, h1⟩
    rcases Finset.mem_image.mp hχ₂ with ⟨ψ₂, _, h2⟩
    have hdvd₁ : χ.conductor ∣ m₁ := by
      rw [← h1, ψ₁.conductor_changeLevel hm₁]
      exact ψ₁.conductor_dvd_level
    have hdvd₂ : χ.conductor ∣ m₂ := by
      rw [← h2, ψ₂.conductor_changeLevel hm₂]
      exact ψ₂.conductor_dvd_level
    have hdvd_gcd : χ.conductor ∣ Nat.gcd m₁ m₂ := Nat.dvd_gcd hdvd₁ hdvd₂
    rw [hcop.gcd_eq_one] at hdvd_gcd
    have hc1 : χ.conductor = 1 := Nat.dvd_one.mp hdvd_gcd
    have hχ1 : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1
    exact (Finset.mem_filter.mp (hA₁_sub hχ₁)).2 hχ1
  have hcard_S : S.card = d.totient - 1 := card_nonprincipal d
  have hcard_A₁ : A₁.card = m₁.totient - 1 := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₁)]
    exact card_nonprincipal m₁
  have hcard_A₂ : A₂.card = m₂.totient - 1 := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₂)]
    exact card_nonprincipal m₂
  have hunion_sub : A₁ ∪ A₂ ⊆ S := Finset.union_subset hA₁_sub hA₂_sub
  have hcard_union : (A₁ ∪ A₂).card = (m₁.totient - 1) + (m₂.totient - 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_A₁, hcard_A₂]
  have hle_card : (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 := by
    rw [← hcard_union, ← hcard_S]
    exact Finset.card_le_card hunion_sub
  have hcard_sdiff : (S \ (A₁ ∪ A₂)).card = d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) := by
    have hsum := Finset.card_sdiff_add_card_eq_card hunion_sub
    omega
  have hsum_A₁ : ∑ χ ∈ A₁, Real.log (χ.conductor : ℝ) ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) := by
    calc ∑ χ ∈ A₁, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A₁, Real.log (qmaxNat1 m₁ : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
          rw [ψ.conductor_changeLevel hm₁]
          have hqpos : (0 : ℝ) < (ψ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero
          have hqle : (ψ.conductor : ℝ) ≤ (qmaxNat1 m₁ : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat1_of_ne_one ψ (Finset.mem_filter.mp hψ).2
          exact Real.log_le_log hqpos hqle
      _ = ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_A₁]
  have hsum_A₂ : ∑ χ ∈ A₂, Real.log (χ.conductor : ℝ) ≤
      ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) := by
    calc ∑ χ ∈ A₂, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A₂, Real.log (qmaxNat1 m₂ : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
          rw [ψ.conductor_changeLevel hm₂]
          have hqpos : (0 : ℝ) < (ψ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero
          have hqle : (ψ.conductor : ℝ) ≤ (qmaxNat1 m₂ : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat1_of_ne_one ψ (Finset.mem_filter.mp hψ).2
          exact Real.log_le_log hqpos hqle
      _ = ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_A₂]
  have hsum_rem : ∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ) ≤
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
    calc ∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ S \ (A₁ ∪ A₂), Real.log (qmaxNat d : ℝ) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have hqpos : (0 : ℝ) < (χ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hqle : (χ.conductor : ℝ) ≤ (qmaxNat d : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat hd χ
          exact Real.log_le_log hqpos hqle
      _ = ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
  have hsplit : ∑ χ ∈ S, Real.log (χ.conductor : ℝ) =
      (∑ χ ∈ A₁, Real.log (χ.conductor : ℝ)) + (∑ χ ∈ A₂, Real.log (χ.conductor : ℝ)) +
      (∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ)) := by
    rw [← Finset.sum_union hdisj, add_comm, Finset.sum_sdiff hunion_sub]
  refine ⟨hle_card, ?_⟩
  linarith only [hsplit, hsum_A₁, hsum_A₂, hsum_rem]

private lemma part2_norm_error_hi_gen (hGRH : GRHHyp) {d a m₁ m₂ : ℕ}
    (hd : 3 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d)
    (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂) (hm₁ : m₁ ∣ d) (hm₂ : m₂ ∣ d) (hcop : Nat.Coprime m₁ m₂)
    {cNat : ℕ} (hc_lo : 15 ≤ cNat) (hc_hi : cNat ≤ 120)
    {x : ℝ} (hx : 360000000000 ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let c : ℝ := (cNat : ℝ)
    let δ : ℝ := c / Real.sqrt x
    let avgL : ℝ :=
      (((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
       ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
       ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ)) /
      (φ - 1)
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + avgL * Real.log (2 / δ)) -
      0.425 * Real.log (2 / δ) + 1.913 * avgL + 11.052
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let err_hi : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    psiAP x d a ≤ x / φ + Real.sqrt x * err_hi := by
  have : NeZero d := ⟨by omega⟩
  intro φ c δ avgL p123 extra err_hi
  have hx340 : (340000 : ℝ) ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (600000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hφm1_pos : 0 < φ - 1 := by linarith only [hφ2]
  have hc_ge15 : (15 : ℝ) ≤ c := by dsimp [c]; exact_mod_cast hc_lo
  have hc_le120 : c ≤ 120 := by dsimp [c]; exact_mod_cast hc_hi
  have hd_lt : (d : ℝ) < Real.sqrt x := by
    have hd105R : (d : ℝ) ≤ 105 := by exact_mod_cast hd105
    linarith only [hd105R, hsx_ge]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr; linarith only [hc_ge15]
  have hδ18 : δ ≤ 1 / 18 := by
    dsimp [δ]
    rw [div_le_iff₀ hsx_pos]
    linarith only [hc_le120, hsx_ge]
  have hU10000 : 10000 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    have h1 : δ ≤ 120 / 600000 := by
      dsimp [δ]
      calc c / Real.sqrt x ≤ 120 / Real.sqrt x := by gcongr
        _ ≤ 120 / 600000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  have hsw_hi := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp δ := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    have h1 := card_nonprincipal d
    have h2 : 1 ≤ d.totient := by have := totient_ge_two_of_three_le hd; omega
    have h3 : ((d.totient - 1 : ℕ) : ℝ) = φ - 1 := by dsimp [φ]; rw [Nat.cast_sub h2]; simp
    rw [h1, h3]
  have horth := smooth_orthogonality (d := d) ha y δ
  let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
  let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : |φ * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  have hsum_cond := (sum_log_cond_le_of_two_divisors hd hm₁_pos hm₂_pos hm₁ hm₂ hcop).2
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10000])
  have hcoeff_nn : 0 ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.913) := by
    have : 0 ≤ (1 / Real.pi) * Real.log (2 / δ) + 1.913 := by positivity
    positivity
  have ho_raw : |φ * S_ap - S_princ| ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
    rw [hdiff_eq]
    let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)
    let C0 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) + 11.052) + extra
    let C1 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.913)
    have hbound_S :
        ∑ χ ∈ S, ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
        ∑ χ ∈ S, (C0 + C1 * Real.log (χ.conductor : ℝ)) := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      rw [norm_mul]
      have h1 := mul_le_of_le_one_left
        (norm_nonneg (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)))
        (χ.norm_le_one (a : ZMod d)⁻¹)
      have h2 := nonprincipal_smooth_bound_q hGRH hd χ hχ1 hx340 hd_lt hδ_lo hδ18 hU10000 hyl hyh
      have h3 : Real.sqrt y * (1 + δ ^ 2 / 8) *
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (χ.conductor : ℝ) * Real.log (2 / δ)) -
            0.425 * Real.log (2 / δ) + 1.913 * Real.log (χ.conductor : ℝ) + 11.052) + extra =
          C0 + C1 * Real.log (χ.conductor : ℝ) := by
        dsimp [C0, C1, extra]; ring
      exact (h1.trans h2).trans h3.le
    have hsum_eval :
        ∑ χ ∈ S, (C0 + C1 * Real.log (χ.conductor : ℝ)) ≤
        (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcards, ← Finset.mul_sum]
      have hmul : C1 * (∑ χ ∈ S, Real.log (χ.conductor : ℝ)) ≤ C1 * ((φ - 1) * avgL) := by
        have havg : (φ - 1) * avgL =
            ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
            ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
            ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
          dsimp [avgL]; field_simp [hφm1_pos.ne']
        rw [havg]
        exact mul_le_mul_of_nonneg_left hsum_cond hcoeff_nn
      have halg : (φ - 1) * C0 + C1 * ((φ - 1) * avgL) =
          (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        dsimp [C0, C1, p123]; ring
      linarith only [hmul, halg]
    have hnorm_sum := norm_sum_le S (fun χ => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
    exact (Complex.abs_re_le_norm _).trans (hnorm_sum.trans (hbound_S.trans hsum_eval))
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp_x, hsqrt_x2, hlog_x2]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_11 : Real.exp δ ≤ 1 + 1.1 * δ := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have hsq : δ ^ 2 ≤ 0.1 * δ := by nlinarith only [hδ0, hδ18]
    linarith only [he1, hsq]
  have hexp_half_55 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
    have he1 : Real.exp (δ / 2) - 1 ≤ δ / 2 + (δ / 2) ^ 2 :=
      exp_sub_one_le_of_nonneg_le_half (by positivity) (by linarith only [hδ18])
    have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
        1 + δ / 2 + (3 / 8 : ℝ) * δ ^ 2 + (1 / 16 : ℝ) * δ ^ 3 + (1 / 32 : ℝ) * δ ^ 4 := by ring
    have hsq1 : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hsq : δ ^ 2 ≤ (1 / 18 : ℝ) * δ := by nlinarith only [hδ0, hδ18]
    have hcb1 : δ ^ 3 ≤ 1 / 5832 := by nlinarith only [hsq1, hδ0, hδ18]
    have hcb : δ ^ 3 ≤ (1 / 324 : ℝ) * δ := by nlinarith only [hsq1, hδ0]
    have hq4 : δ ^ 4 ≤ (1 / 5832 : ℝ) * δ := by nlinarith only [hcb1, hδ0]
    rw [hexp_alg] at hprod
    linarith only [hprod, hsq, hcb, hq4, hδ0]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤ Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hsw' : psiAP x d a ≤ S_ap := by simpa only [← hy_def] using hsw_hi
  have hp123_nn : 0 ≤ p123 := by
    have havg_nn : 0 ≤ avgL := by
      dsimp [avgL]
      apply div_nonneg _ hφm1_pos.le
      have hqm1 : 1 ≤ qmaxNat1 m₁ := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
      have hqm2 : 1 ≤ qmaxNat1 m₂ := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
      have hqmd : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
      have hl1 : 0 ≤ Real.log (qmaxNat1 m₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hqm1)
      have hl2 : 0 ≤ Real.log (qmaxNat1 m₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hqm2)
      have hld : 0 ≤ Real.log (qmaxNat d : ℝ) := Real.log_nonneg (by exact_mod_cast hqmd)
      positivity
    have hpi_hi : Real.pi ≤ 4 := by linarith only [Real.pi_lt_d4]
    have h1 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
    have hquad : 0 ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) + 11.052 := by
      have hlu2 : (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) ≥ (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith only [hlu2, sq_nonneg (Real.log (2 / δ) - 1.7)]
    have havg_t : 0 ≤ (1 / Real.pi) * (avgL * Real.log (2 / δ)) + 1.913 * avgL := by positivity
    dsimp [p123]; linarith only [hquad, havg_t]
  have h1 : φ * psiAP x d a - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) +
      Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) := by
    have hmul_sy : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + 0.55 * δ) * p123 := by
      rw [hsy_sq]
      calc Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123
          = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * p123 := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) * p123 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_half_55 hsx_pos.le) hp123_nn
    have hprinc_ub : Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) := by
      gcongr
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    have ho_le : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
        (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) := by
      gcongr
    linarith only [hmul_phi, ho, ho_le, hprinc, hprinc_ub, hsh_hi]
  have halg : Real.sqrt x * (φ * err_hi) =
      (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) +
      Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    dsimp [err_hi]; field_simp [hφpos.ne', hsx_pos.ne']
  have hdiv_eq : x / φ + Real.sqrt x * err_hi = (x + φ * (Real.sqrt x * err_hi)) / φ := by
    field_simp [hφpos.ne']
  rw [hdiv_eq]
  refine (le_div_iff₀' hφpos).mpr ?_
  calc φ * psiAP x d a = (φ * psiAP x d a - x) + x := by ring
    _ ≤ Real.sqrt x * (φ * err_hi) + x := add_le_add (by linarith only [h1, halg]) le_rfl
    _ = x + φ * (Real.sqrt x * err_hi) := by ring

end Bmor10797aUpper
end

section
namespace Bmor10797aUpper
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private def checkMod (sqA lB d c m1 m2 : ℕ) : Bool :=
  let ph := fastPhi d
  let ph1 := fastPhi m1
  let ph2 := fastPhi m2
  if decide (3 ≤ d ∧ d ≤ 105 ∧ 4 ≤ ph ∧ 15 ≤ c ∧ c ≤ 120 ∧ 1 ≤ m1 ∧ m1 ≤ 105 ∧ 1 ≤ m2 ∧ m2 ≤ 105 ∧
      m1 ∣ d ∧ m2 ∣ d ∧ Nat.Coprime m1 m2 ∧ (ph1 - 1) + (ph2 - 1) ≤ ph - 1 ∧
      0 < sqA ∧ 0 < lB) then
    let cQ : ℚ := (c : ℕ)
    let phQ : ℚ := (ph : ℕ)
    let sqAQ : ℚ := (sqA : ℕ)
    let lBQ : ℚ := ((lB : ℕ) : ℚ) / 1000000
    let piLo : ℚ := 3141592 / 1000000
    let l2Lo : ℚ := 693147 / 1000000
    let l2Hi : ℚ := 693148 / 1000000
    let c1 : ℚ := (ph1 - 1 : ℕ)
    let c2 : ℚ := (ph2 - 1 : ℕ)
    let crem : ℚ := (ph - 1 - (ph1 - 1) - (ph2 - 1) : ℕ)
    let avgL : ℚ :=
      (c1 * (((logHi (qmaxNat1 m1) : ℕ) : ℚ) / 1000000) +
       c2 * (((logHi (qmaxNat1 m2) : ℕ) : ℚ) / 1000000) +
       crem * (((logHi (qmaxNat d) : ℕ) : ℚ) / 1000000)) / (phQ - 1)
    let dHi : ℚ := cQ / sqAQ
    let LUHi : ℚ := lBQ / 2 + l2Hi - (((logLo c : ℕ) : ℚ) / 1000000)
    let p123Hi : ℚ := (1 / piLo) * (LUHi * LUHi / 2 + avgL * LUHi) -
        (425 / 1000 : ℚ) * LUHi + (1913 / 1000 : ℚ) * avgL + (11052 / 1000 : ℚ)
    let extraHi : ℚ := (3 / 2 : ℚ) * ((262 / 100 : ℚ) * (((logHi (qmaxNat d) : ℕ) : ℚ) / 1000000) +
        (1178 / 100 : ℚ)) + (12 / 1000 : ℚ) +
        (5 + (((logHi d : ℕ) : ℚ) / 1000000) / l2Lo) * (lBQ + 2 * dHi)
    let errHi : ℚ := ((phQ - 1) / phQ) * ((1 + (55 / 100 : ℚ) * dHi) * p123Hi + extraHi / sqAQ) +
        (1 / phQ) * (1 + (11 / 10 : ℚ) * dHi) * (lBQ + 2 * dHi) ^ 2 / (8 * piLo) +
        (cQ / phQ) * (1 + (12 / 10 : ℚ) * dHi)
    let rhsLo : ℚ := sqAQ / (840 * lBQ)
    decide (9 ≤ LUHi ∧ errHi ≤ rhsLo)
  else false

private lemma logLo_10000_ge : 9000000 ≤ logLo 10000 := by decide +kernel

end Bmor10797aUpper
end

noncomputable section
namespace Bmor10797aUpper
open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma checkMod_sound (hGRH : GRHHyp) {sqA lB B d cNat m1 m2 a : ℕ}
    (hchk : checkMod sqA lB d cNat m1 m2 = true) (ha : Nat.Coprime a d)
    {x : ℝ} (hx12 : 360000000000 ≤ x)
    (hsqA : (sqA : ℝ) ≤ Real.sqrt x) (hxB : x ≤ (B : ℝ)) (hB1 : 1 ≤ B)
    (hlB : logHi B ≤ lB) (hcap : lB ≤ 29000000) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ x / ((840 : ℝ) * Real.log x) := by
  unfold checkMod at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  rcases decide_eq_true_eq.mp hcond with
    ⟨hd3, hd105, hph4_n, hc_lo_n, hc_hi_n, hm1_1, hm1_105, hm2_1, hm2_105, hm1_dvd, hm2_dvd, hcop, _, hsqA_pos_n, hlB_pos_n⟩
  rcases decide_eq_true_eq.mp hchk with ⟨hLU9_q, herr_q⟩
  have hph_eq : fastPhi d = d.totient := fastPhi_eq_totient (by omega) (by omega)
  have hph1_eq : fastPhi m1 = m1.totient := fastPhi_eq_totient hm1_1 (by omega)
  have hph2_eq : fastPhi m2 = m2.totient := fastPhi_eq_totient hm2_1 (by omega)
  have hmain := part2_norm_error_hi_gen hGRH hd3 hd105 ha hm1_1 hm2_1 hm1_dvd hm2_dvd hcop hc_lo_n hc_hi_n hx12
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set c : ℝ := (cNat : ℝ)
  set δ : ℝ := c / Real.sqrt x
  set avgL : ℝ :=
    (((m1.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m1 : ℝ) +
     ((m2.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m2 : ℝ) +
     ((d.totient - 1 - (m1.totient - 1) - (m2.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ)) /
    (φ - 1)
  set p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + avgL * Real.log (2 / δ)) -
    0.425 * Real.log (2 / δ) + 1.913 * avgL + 11.052
  set extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
    5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
  set err_hi : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) +
    (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
    (c / φ) * (1 + 1.2 * δ)
  have hx0 : 0 < x := by linarith only [hx12]
  have hsx_ge : (600000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx12])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hsqA_pos : (0 : ℝ) < (sqA : ℝ) := by exact_mod_cast hsqA_pos_n
  have hlB_pos : (0 : ℝ) < (lB : ℝ) / 1000000 := by
    have : (0 : ℝ) < (lB : ℝ) := by exact_mod_cast hlB_pos_n
    positivity
  have hφ4 : (4 : ℝ) ≤ φ := by dsimp [φ]; rw [← hph_eq]; exact_mod_cast hph4_n
  have hφpos : 0 < φ := by linarith only [hφ4]
  have hφm1_pos : 0 < φ - 1 := by linarith only [hφ4]
  have hc_ge15 : (15 : ℝ) ≤ c := by dsimp [c]; exact_mod_cast hc_lo_n
  have hc_le120 : c ≤ 120 := by dsimp [c]; exact_mod_cast hc_hi_n
  have hc_pos : 0 < c := by linarith only [hc_ge15]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hpi_lo : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have hpi_hi : Real.pi ≤ (4 : ℝ) := by linarith only [Real.pi_lt_d4]
  have hinv_pi_le : 1 / Real.pi ≤ 1 / (3.141592 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx12])
  have hlogx_le : Real.log x ≤ (lB : ℝ) / 1000000 := by
    have h1 : Real.log x ≤ Real.log (B : ℝ) := Real.log_le_log hx0 hxB
    have h2 := (logLo_le_log_le_logHi hB1).2
    have h3 : (logHi B : ℝ) ≤ (lB : ℝ) := by exact_mod_cast hlB
    linarith only [h1, h2, h3]
  have hδ_le : δ ≤ c / (sqA : ℝ) := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left hc_pos.le hsqA_pos hsqA
  have hqm1_ge1 : 1 ≤ qmaxNat1 m1 := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
  have hqm2_ge1 : 1 ≤ qmaxNat1 m2 := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
  have hqmd_ge1 : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
  set avgLHi : ℝ :=
    (((m1.totient - 1 : ℕ) : ℝ) * ((logHi (qmaxNat1 m1) : ℝ) / 1000000) +
     ((m2.totient - 1 : ℕ) : ℝ) * ((logHi (qmaxNat1 m2) : ℝ) / 1000000) +
     ((d.totient - 1 - (m1.totient - 1) - (m2.totient - 1) : ℕ) : ℝ) *
       ((logHi (qmaxNat d) : ℝ) / 1000000)) / (φ - 1)
  have havgL_nn : 0 ≤ avgL := by
    dsimp [avgL]
    apply div_nonneg _ hφm1_pos.le
    have hl1 : 0 ≤ Real.log (qmaxNat1 m1 : ℝ) := Real.log_nonneg (by exact_mod_cast hqm1_ge1)
    have hl2 : 0 ≤ Real.log (qmaxNat1 m2 : ℝ) := Real.log_nonneg (by exact_mod_cast hqm2_ge1)
    have hld : 0 ≤ Real.log (qmaxNat d : ℝ) := Real.log_nonneg (by exact_mod_cast hqmd_ge1)
    positivity
  have havgL_le : avgL ≤ avgLHi := by
    dsimp [avgL, avgLHi]
    apply div_le_div_of_nonneg_right _ hφm1_pos.le
    have h1 := (logLo_le_log_le_logHi hqm1_ge1).2
    have h2 := (logLo_le_log_le_logHi hqm2_ge1).2
    have h3 := (logLo_le_log_le_logHi hqmd_ge1).2
    gcongr
  have havgLHi_nn : 0 ≤ avgLHi := havgL_nn.trans havgL_le
  set lBR : ℝ := (lB : ℝ) / 1000000
  set dHiR : ℝ := c / (sqA : ℝ)
  set LUHiR : ℝ := lBR / 2 + 0.693148 - (logLo cNat : ℝ) / 1000000
  have hLU_eq : Real.log (2 / δ) = Real.log x / 2 + Real.log 2 - Real.log c := by
    have h2d : 2 / δ = (2 * Real.sqrt x) / c := by
      dsimp [δ]; field_simp [hsx_pos.ne', hc_pos.ne']
    rw [h2d, Real.log_div (by positivity) hc_pos.ne', Real.log_mul (by norm_num) hsx_pos.ne', Real.log_sqrt hx0.le]
    ring
  have hLU_le : Real.log (2 / δ) ≤ LUHiR := by
    rw [hLU_eq]
    have hlogc_ge : (logLo cNat : ℝ) / 1000000 ≤ Real.log c := by
      dsimp [c]; exact (logLo_le_log_le_logHi (by omega)).1
    dsimp [LUHiR]
    linarith only [hlogx_le, hl2_hi, hlogc_ge]
  have hLU_ge9 : (9 : ℝ) ≤ Real.log (2 / δ) := by
    have hU10000 : (10000 : ℝ) ≤ 2 / δ := by
      have h1 : δ ≤ 120 / 600000 := by
        dsimp [δ]
        calc c / Real.sqrt x ≤ 120 / Real.sqrt x := by gcongr
          _ ≤ 120 / 600000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
      rw [le_div_iff₀ hδ0]; linarith only [h1]
    have h1 := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).1
    have h2 : (9000000 : ℝ) ≤ (logLo 10000 : ℝ) := by exact_mod_cast logLo_10000_ge
    have h3 : Real.log (10000 : ℝ) ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) hU10000
    linarith only [h1, h2, h3]
  set p123HiR : ℝ := (1 / 3.141592) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) -
      0.425 * LUHiR + 1.913 * avgLHi + 11.052
  have hp123_le : p123 ≤ p123HiR := by
    have hdiff_LU : (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) ≤
        (1 / Real.pi) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR := by
      have hsub : ((1 / Real.pi) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR) -
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ)) =
          (LUHiR - Real.log (2 / δ)) * ((1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) - 0.425) := by ring
      have hfac1 : 0 ≤ LUHiR - Real.log (2 / δ) := by linarith only [hLU_le]
      have hpi_inv : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
      have hsum18 : (18 : ℝ) ≤ Real.log (2 / δ) + LUHiR := by linarith only [hLU_ge9, hLU_le]
      have hfac2 : 0 ≤ (1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) - 0.425 := by
        have : (1 / 4 : ℝ) * (18 / 2) ≤ (1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) :=
          mul_le_mul hpi_inv (by linarith only [hsum18]) (by norm_num) (by positivity)
        linarith only [this]
      have := mul_nonneg hfac1 hfac2
      linarith only [this, hsub]
    have hprod_le : avgL * Real.log (2 / δ) ≤ avgLHi * LUHiR :=
      mul_le_mul havgL_le hLU_le (by linarith only [hLU_ge9]) havgLHi_nn
    have hquad_nn : 0 ≤ LUHiR * LUHiR / 2 + avgLHi * LUHiR := by
      have : 0 ≤ LUHiR := by linarith only [hLU_ge9, hLU_le]
      positivity
    have hpi_step : (1 / Real.pi) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) ≤
        (1 / 3.141592) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) :=
      mul_le_mul_of_nonneg_right hinv_pi_le hquad_nn
    have hprod_pi : (1 / Real.pi) * (avgL * Real.log (2 / δ)) ≤ (1 / Real.pi) * (avgLHi * LUHiR) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    dsimp [p123, p123HiR]
    linarith only [hdiff_LU, hprod_pi, hpi_step, havgL_le]
  have hp123Hi_nn : 0 ≤ p123HiR := by
    have h1 : (0 : ℝ) ≤ LUHiR := by linarith only [hLU_ge9, hLU_le]
    have h2 : (1 / 3.141592 : ℝ) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR + 11.052 ≥ 0 := by
      nlinarith only [sq_nonneg (LUHiR - 1.4)]
    have h3 : 0 ≤ (1 / 3.141592 : ℝ) * (avgLHi * LUHiR) + 1.913 * avgLHi := by positivity
    dsimp [p123HiR]; linarith only [h2, h3]
  set extraHiR : ℝ := (3 / 2 : ℝ) * (2.62 * ((logHi (qmaxNat d) : ℝ) / 1000000) + 11.78) + 0.012 +
      (5 + ((logHi d : ℝ) / 1000000) / 0.693147) * (lBR + 2 * dHiR)
  have hextra_le : extra ≤ extraHiR := by
    have h1 := (logLo_le_log_le_logHi hqmd_ge1).2
    have h2 := (logLo_le_log_le_logHi (by omega : 1 ≤ d)).2
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hdiv_l2 : Real.log (d : ℝ) / Real.log 2 ≤ ((logHi d : ℝ) / 1000000) / 0.693147 := by
      calc Real.log (d : ℝ) / Real.log 2 ≤ ((logHi d : ℝ) / 1000000) / Real.log 2 := by gcongr
        _ ≤ ((logHi d : ℝ) / 1000000) / 0.693147 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2_lo
    have harg_le : Real.log x + 2 * δ ≤ lBR + 2 * dHiR := by linarith only [hlogx_le, hδ_le]
    have harg_nn : 0 ≤ Real.log x + 2 * δ := by positivity
    have hprod : (5 + Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) ≤
        (5 + ((logHi d : ℝ) / 1000000) / 0.693147) * (lBR + 2 * dHiR) :=
      mul_le_mul (by linarith only [hdiv_l2]) harg_le harg_nn (by positivity)
    have hdist : 5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) =
        (5 + Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by ring
    dsimp [extra, extraHiR]
    linarith only [h1, hprod, hdist]
  have hextraHi_nn : 0 ≤ extraHiR := by
    dsimp [extraHiR, lBR, dHiR]; positivity
  set errHiR : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * dHiR) * p123HiR + extraHiR / (sqA : ℝ)) +
      (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 / (8 * 3.141592) +
      (c / φ) * (1 + 1.2 * dHiR)
  have herr_le : err_hi ≤ errHiR := by
    have ht1a : (1 + 0.55 * δ) * p123 ≤ (1 + 0.55 * dHiR) * p123HiR := by
      have h1 : 1 + 0.55 * δ ≤ 1 + 0.55 * dHiR := by linarith only [hδ_le]
      have h2 : (1 + 0.55 * δ) * p123 ≤ (1 + 0.55 * δ) * p123HiR :=
        mul_le_mul_of_nonneg_left hp123_le (by positivity)
      have h3 : (1 + 0.55 * δ) * p123HiR ≤ (1 + 0.55 * dHiR) * p123HiR :=
        mul_le_mul_of_nonneg_right h1 hp123Hi_nn
      linarith only [h2, h3]
    have ht1b : extra / Real.sqrt x ≤ extraHiR / (sqA : ℝ) := by
      calc extra / Real.sqrt x ≤ extraHiR / Real.sqrt x := by gcongr
        _ ≤ extraHiR / (sqA : ℝ) := div_le_div_of_nonneg_left hextraHi_nn hsqA_pos hsqA
    have ht1 : ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) ≤
        ((φ - 1) / φ) * ((1 + 0.55 * dHiR) * p123HiR + extraHiR / (sqA : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [ht1a, ht1b]) (by positivity)
    have ht2 : (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) ≤
        (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 / (8 * 3.141592) := by
      have hsq : (Real.log x + 2 * δ) ^ 2 ≤ (lBR + 2 * dHiR) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogx_le, hδ_le]) 2
      have hnum : (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 ≤
          (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 := by
        have h1 : (1 / φ) * (1 + 1.1 * δ) ≤ (1 / φ) * (1 + 1.1 * dHiR) := by gcongr
        exact mul_le_mul h1 hsq (by positivity) (by positivity)
      calc (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi)
          ≤ ((1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2) / (8 * 3.141592) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
    have ht3 : (c / φ) * (1 + 1.2 * δ) ≤ (c / φ) * (1 + 1.2 * dHiR) := by gcongr
    dsimp [err_hi, errHiR]
    linarith only [ht1, ht2, ht3]
  have herr_qR : errHiR ≤ (sqA : ℝ) / ((840 : ℝ) * lBR) := by
    have hcast : ((_ : ℚ) : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.mpr herr_q
    rw [hph_eq, hph1_eq, hph2_eq] at hcast
    push_cast at hcast
    convert hcast using 1
    dsimp [errHiR, p123HiR, extraHiR, LUHiR, avgLHi, dHiR, lBR, c, φ]; ring
  have hrhs_le : (sqA : ℝ) / ((840 : ℝ) * lBR) ≤ Real.sqrt x / ((840 : ℝ) * Real.log x) := by
    calc (sqA : ℝ) / ((840 : ℝ) * lBR)
        ≤ Real.sqrt x / ((840 : ℝ) * lBR) := div_le_div_of_nonneg_right hsqA (by positivity)
      _ ≤ Real.sqrt x / ((840 : ℝ) * Real.log x) :=
        div_le_div_of_nonneg_left hsx_pos.le (by positivity) (by linarith only [hlogx_le])
  have hmul : Real.sqrt x * err_hi ≤ x / ((840 : ℝ) * Real.log x) := by
    calc Real.sqrt x * err_hi
        ≤ Real.sqrt x * (Real.sqrt x / ((840 : ℝ) * Real.log x)) :=
          mul_le_mul_of_nonneg_left (herr_le.trans (herr_qR.trans hrhs_le)) hsx_pos.le
      _ = (Real.sqrt x * Real.sqrt x) / ((840 : ℝ) * Real.log x) := by ring
      _ = x / ((840 : ℝ) * Real.log x) := by rw [Real.mul_self_sqrt hx0.le]
  have hdlt : (d : ℝ) < Real.sqrt x := by
    have hdR : (d : ℝ) ≤ 105 := by exact_mod_cast hd105
    linarith only [hdR, hsx_ge]
  have hDavg : ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ (φ - 1) * avgL := by
    intro _
    have h := (sum_log_cond_le_of_two_divisors hd3 hm1_1 hm2_1 hm1_dvd hm2_dvd hcop).2
    dsimp only [avgL]
    convert h using 1
    field_simp [hφm1_pos.ne']
  have hlow := Bmor10797aLower.lower_of_conductor hGRH hd3 ha hx12 hdlt hc_ge15 hc_le120 havgL_nn hDavg
  have hLcap : Real.log x ≤ 29 := by
    have hlR : (lB : ℝ) ≤ 29000000 := by exact_mod_cast hcap
    apply hlogx_le.trans
    change (lB : ℝ) / 1000000 ≤ 29
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hlR])
  have hquot : Real.log (d : ℝ) / Real.log 2 ≤ 7 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    have hd128 : (d : ℝ) ≤ (2 : ℝ) ^ 7 := by exact_mod_cast (show d ≤ 2 ^ 7 by omega)
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < d by omega)) hd128
    rw [Real.log_pow] at hl
    exact hl
  have hδmax : c / Real.sqrt x ≤ 1 := by
    apply (div_le_iff₀ hsx_pos).mpr
    linarith only [hc_le120, hsx_ge]
  have he := Bmor10797aBudget.lower_le_upper (extra := extra) hφ4 hc_ge15 hsx_pos hlogx_pos.le hLcap
    hLU_ge9 havgL_nn hquot Real.pi_pos hpi_hi hδmax
  have scaled := mul_le_mul_of_nonneg_left he hsx_pos.le
  change _ ≤ Real.sqrt x * err_hi at scaled
  have hboth := (hlow.trans scaled).trans hmul
  exact abs_le.mpr ⟨by linarith only [hboth], by linarith only [hmain, hmul]⟩

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
      h2.exp
    have h4 := h1.mul h3
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hu0 : 0 ≤ u := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith only [hu, hk0]
      rw [(hderiv u).deriv]
      have hfac : (k : ℝ) - u / 2 ≤ 0 := by linarith only [hu]
      have hpow : 0 ≤ u ^ (k - 1) := pow_nonneg hu0 _
      have hexp : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfac hpow) hexp
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma logLo_37e12_ge : 28939340 ≤ logLo 3700000000000 := by decide +kernel
private lemma logHi_37e12_le : logHi 3700000000000 ≤ 28939390 := by decide +kernel
private lemma logHi_105_le : logHi 105 ≤ 4653969 := by decide +kernel

private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d) (hn : 3700000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (3700000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 3700000000000) (by norm_num)
  have hlogx0_lo : (28.93 : ℝ) ≤ Real.log x0 := by
    have h1 : (28939340 : ℝ) ≤ (logLo 3700000000000 : ℝ) := by exact_mod_cast logLo_37e12_ge
    have h2 : (logLo 3700000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1, h2]
  have hlogx0_hi : Real.log x0 ≤ (28.94 : ℝ) := by
    have h1 : (logHi 3700000000000 : ℝ) ≤ 28939390 := by exact_mod_cast logHi_37e12_le
    have h2 : Real.log x0 ≤ (logHi 3700000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.654 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (105 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd105)
    have h2 := (logLo_le_log_le_logHi (n := 105) (by norm_num)).2
    have h3 : (logHi 105 : ℝ) ≤ 4653969 := by exact_mod_cast logHi_105_le
    linarith only [h1, h2, h3]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsqx0 : (1923538 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 28.94 / 1923538 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 28.94 / Real.sqrt x0 := by gcongr
      _ ≤ 28.94 / 1923538 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 28.94 ^ 2 / 1923538 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 28.94 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 28.94 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 28.94 ^ 2 / 1923538 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 28.94 ^ 3 / 1923538 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 28.94 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 28.94 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 28.94 ^ 3 / 1923538 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (28.94 ^ 3 / 1923538) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (28.94 ^ 3 / 1923538) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (28.94 ^ 3 / 1923538) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.654 * (28.94 ^ 2 / 1923538) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.654 * (28.94 ^ 2 / 1923538) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.654 * (28.94 ^ 2 / 1923538)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.654 * (28.94 ^ 2 / 1923538)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (28.94 ^ 2 / 1923538) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.654 * (28.94 / 1923538) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.654 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 840 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (840 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((840 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((840 : ℝ) * Real.log x) =
        x * (840 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

end Bmor10797aUpper
end

section
namespace Bmor10797aUpper
open Conjectures.Goldbach.GmUnsmoothPsiApAux
private def bTable : List (ℕ × ℕ × ℕ) := [
  (903000000000, 950263, 27529023), (910000000000, 953939, 27536744), (922000000000, 960208, 27549846), (925000000000, 961769, 27553094), (940000000000, 969535, 27569181), (945000000000, 972111, 27574486), (955000000000, 977241, 27585011), (960000000000, 979795, 27590234), (970000000000, 984885, 27600596), (978000000000, 988938, 27608810), (985000000000, 992471, 27615942), (993000000000, 996493, 27624032), (995000000000, 997496, 27626043), (1000000000000, 1000000, 27631054), (1001000000000, 1000499, 27632055), (1005000000000, 1002496, 27636043), (1012000000000, 1005982, 27642984), (1014000000000, 1006975, 27644959), (1015000000000, 1007472, 27645945), (1016000000000, 1007968, 27646929), (1017000000000, 1008464, 27647913), (1018000000000, 1008959, 27648895), (1021000000000, 1010445, 27651838), (1026000000000, 1012916, 27656723), (1030000000000, 1014889, 27660614), (1033000000000, 1016366, 27663523), (1034000000000, 1016857, 27664490), (1039000000000, 1019313, 27669315), (1043000000000, 1021273, 27673158), (1045000000000, 1022252, 27675072), (1053000000000, 1026157, 27682698), (1060000000000, 1029563, 27689324), (1061000000000, 1030048, 27690267), (1064000000000, 1031503, 27693091), (1067000000000, 1032956, 27695907), (1068000000000, 1033440, 27696843), (1070000000000, 1034408, 27698715), (1081000000000, 1039711, 27708943), (1085000000000, 1041633, 27712636), (1088000000000, 1043072, 27715397), (1100000000000, 1048808, 27726369), (1104000000000, 1050714, 27729998), (1109000000000, 1053090, 27734517), (1113000000000, 1054988, 27738117), (1120000000000, 1058300, 27744387), (1126000000000, 1061131, 27749730), (1136000000000, 1065833, 27758571), (1140000000000, 1067707, 27762086), (1151000000000, 1072846, 27771689), (1165000000000, 1079351, 27783779), (1171000000000, 1082127, 27788916), (1180000000000, 1086278, 27796572), (1186000000000, 1089036, 27801645), (1190000000000, 1090871, 27805012), (1210000000000, 1100000, 27821678), (1250000000000, 1118033, 27854201), (1300000000000, 1140175, 27893421), (1380000000000, 1174734, 27953141), (1480000000000, 1216552, 28023099), (1650000000000, 1284523, 28131832), (1900000000000, 1378404, 28272910), (2300000000000, 1516575, 28463968), (3700000000000, 1923538, 28939390)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bTable_ok :
    (bTable.all fun p => decide (p.2.1 * p.2.1 ≤ p.1 ∧ logHi p.1 ≤ p.2.2 ∧ p.2.2 ≤ 29000000)) = true := by
  decide +kernel

private def bInfo (x : ℕ) : Option (ℕ × ℕ) :=
  (bTable.find? (fun p => p.1 == x)).map Prod.snd

private lemma bInfo_sound {x sq l : ℕ} (h : bInfo x = some (sq, l)) :
    sq * sq ≤ x ∧ logHi x ≤ l ∧ l ≤ 29000000 := by
  unfold bInfo at h
  cases hf : bTable.find? (fun p => p.1 == x) with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp1 : (p.1 == x) = true := List.find?_some (p := fun y : ℕ × ℕ × ℕ => y.1 == x) hf
    have hpx : p.1 = x := beq_iff_eq.mp hp1
    have hall := List.all_eq_true.mp bTable_ok p hmem
    simp only [decide_eq_true_eq] at hall
    rw [← hpx]
    rw [h] at hall
    exact hall

private def checkSlabsRec (d m1 m2 : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | cur, [] => cur == 3700000000000
  | cur, (B, c) :: rest =>
    match bInfo cur, bInfo B with
    | some (sqA, _), some (_, lB) =>
      decide (360000000000 ≤ cur ∧ cur ≤ B ∧ 1 ≤ B) &&
      checkMod sqA lB d c m1 m2 &&
      checkSlabsRec d m1 m2 B rest
    | _, _ => false

end Bmor10797aUpper
end

noncomputable section
namespace Bmor10797aUpper
open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma checkSlabsRec_sound (hGRH : GRHHyp) {d m1 m2 a : ℕ} (hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (ha : Nat.Coprime a d) :
    ∀ (slabs : List (ℕ × ℕ)) (cur n : ℕ),
      checkSlabsRec d m1 m2 cur slabs = true → cur ≤ n → n ≤ 3700000000000 →
      |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ))
  | [], cur, n, hchk, _, _ => by
    simp only [checkSlabsRec, beq_iff_eq] at hchk
    have hn : 3700000000000 ≤ n := by omega
    exact tail_bound_of_grh hGRH hd3 hd105 ha hn
  | (B, c) :: rest, cur, n, hchk, hcur, htop => by
    unfold checkSlabsRec at hchk
    cases h1 : bInfo cur with
    | none => simp [h1] at hchk
    | some p1 =>
      cases h2 : bInfo B with
      | none => simp [h1, h2] at hchk
      | some p2 =>
        simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨hA, hcurB, hB1⟩, hmod⟩, hrest⟩
        by_cases hnB : n ≤ B
        · obtain ⟨hsq1, _, _⟩ := bInfo_sound h1
          obtain ⟨_, hlB, hcap⟩ := bInfo_sound h2
          have hx12 : (360000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hA.trans hcur)
          have hsqA : ((p1.1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
            apply Real.le_sqrt_of_sq_le
            have hle : p1.1 * p1.1 ≤ n := hsq1.trans hcur
            have hleR : ((p1.1 : ℕ) : ℝ) * ((p1.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
            linarith only [hleR]
          exact checkMod_sound hGRH hmod ha hx12 hsqA (by exact_mod_cast hnB) hB1 hlB hcap
        · have hBn : B ≤ n := by omega
          exact checkSlabsRec_sound hGRH hd3 hd105 ha rest B n hrest hBn htop

end Bmor10797aUpper
end

section
namespace Bmor10797aUpper

structure UpperEntry where
  d : ℕ
  m1 : ℕ
  m2 : ℕ
  tail : ℕ
  slabs : List (ℕ × ℕ)

private def upperEntries : List UpperEntry := [
  ⟨68, 4, 17, 985000000000, [(1000000000000, 108), (1100000000000, 111), (1900000000000, 88), (3700000000000, 15)]⟩,
  ⟨69, 3, 23, 978000000000, [(985000000000, 116), (1030000000000, 116), (1300000000000, 104), (3700000000000, 55)]⟩,
  ⟨70, 5, 7, 903000000000, [(910000000000, 76), (955000000000, 77), (1250000000000, 67), (3700000000000, 26)]⟩,
  ⟨71, 1, 1, 1104000000000, [(1120000000000, 120), (1210000000000, 117), (1900000000000, 112), (3700000000000, 15)]⟩,
  ⟨72, 8, 9, 1061000000000, [(1070000000000, 79), (1120000000000, 76), (1480000000000, 74), (3700000000000, 21)]⟩,
  ⟨73, 1, 1, 1109000000000, [(1120000000000, 119), (1190000000000, 119), (1650000000000, 111), (3700000000000, 28)]⟩,
  ⟨74, 1, 1, 1005000000000, [(1015000000000, 113), (1085000000000, 117), (1480000000000, 84), (3700000000000, 23)]⟩,
  ⟨75, 3, 25, 1012000000000, [(1030000000000, 120), (1140000000000, 116), (1900000000000, 86), (3700000000000, 15)]⟩,
  ⟨76, 4, 19, 995000000000, [(1000000000000, 110), (1045000000000, 119), (1300000000000, 95), (3700000000000, 54)]⟩,
  ⟨77, 7, 11, 1001000000000, [(1015000000000, 119), (1100000000000, 118), (1650000000000, 101), (3700000000000, 16)]⟩,
  ⟨78, 3, 13, 922000000000, [(925000000000, 75), (940000000000, 73), (1045000000000, 77), (1900000000000, 62), (3700000000000, 15)]⟩,
  ⟨79, 1, 1, 1126000000000, [(1140000000000, 119), (1210000000000, 116), (1650000000000, 107), (3700000000000, 31)]⟩,
  ⟨80, 5, 16, 1064000000000, [(1070000000000, 106), (1100000000000, 101), (1300000000000, 99), (3700000000000, 97)]⟩,
  ⟨81, 1, 27, 1067000000000, [(1085000000000, 120), (1190000000000, 117), (1900000000000, 97), (3700000000000, 15)]⟩,
  ⟨82, 1, 1, 1016000000000, [(1030000000000, 118), (1120000000000, 117), (1650000000000, 84), (3700000000000, 15)]⟩,
  ⟨83, 1, 1, 1136000000000, [(1140000000000, 118), (1165000000000, 118), (1300000000000, 114), (2300000000000, 99), (3700000000000, 15)]⟩,
  ⟨84, 4, 21, 1088000000000, [(1100000000000, 82), (1165000000000, 76), (1650000000000, 73), (3700000000000, 15)]⟩,
  ⟨85, 5, 17, 1017000000000, [(1030000000000, 119), (1120000000000, 120), (1650000000000, 98), (3700000000000, 18)]⟩,
  ⟨86, 1, 1, 1021000000000, [(1030000000000, 118), (1085000000000, 117), (1480000000000, 112), (3700000000000, 28)]⟩,
  ⟨87, 3, 29, 1014000000000, [(1030000000000, 120), (1120000000000, 117), (1900000000000, 119), (3700000000000, 15)]⟩,
  ⟨88, 8, 11, 1043000000000, [(1060000000000, 120), (1165000000000, 117), (1900000000000, 90), (3700000000000, 15)]⟩,
  ⟨89, 1, 1, 1151000000000, [(1165000000000, 120), (1250000000000, 119), (1900000000000, 116), (3700000000000, 16)]⟩,
  ⟨90, 5, 9, 960000000000, [(970000000000, 79), (1030000000000, 77), (1480000000000, 74), (3700000000000, 15)]⟩,
  ⟨91, 7, 13, 1034000000000, [(1045000000000, 120), (1100000000000, 117), (1480000000000, 114), (3700000000000, 39)]⟩,
  ⟨92, 4, 23, 1018000000000, [(1030000000000, 118), (1100000000000, 115), (1650000000000, 115), (3700000000000, 15)]⟩,
  ⟨93, 3, 31, 1026000000000, [(1045000000000, 120), (1165000000000, 119), (2300000000000, 120), (3700000000000, 15)]⟩,
  ⟨94, 1, 1, 1033000000000, [(1045000000000, 119), (1120000000000, 118), (1650000000000, 106), (3700000000000, 16)]⟩,
  ⟨95, 5, 19, 1039000000000, [(1045000000000, 118), (1085000000000, 119), (1380000000000, 120), (3700000000000, 63)]⟩,
  ⟨96, 3, 32, 1113000000000, [(1120000000000, 105), (1165000000000, 105), (1480000000000, 101), (3700000000000, 37)]⟩,
  ⟨97, 1, 1, 1171000000000, [(1190000000000, 120), (1300000000000, 119), (1900000000000, 96), (3700000000000, 17)]⟩,
  ⟨98, 1, 7, 993000000000, [(1000000000000, 115), (1045000000000, 115), (1380000000000, 117), (3700000000000, 38)]⟩,
  ⟨99, 9, 11, 1060000000000, [(1070000000000, 118), (1140000000000, 119), (1650000000000, 115), (3700000000000, 21)]⟩,
  ⟨100, 4, 25, 1053000000000, [(1070000000000, 119), (1165000000000, 112), (1900000000000, 100), (3700000000000, 15)]⟩,
  ⟨101, 1, 1, 1180000000000, [(1190000000000, 120), (1250000000000, 119), (1650000000000, 115), (3700000000000, 42)]⟩,
  ⟨102, 3, 17, 945000000000, [(955000000000, 107), (1015000000000, 103), (1480000000000, 104), (3700000000000, 15)]⟩,
  ⟨103, 1, 1, 1186000000000, [(1190000000000, 118), (1210000000000, 117), (1300000000000, 113), (1900000000000, 104), (3700000000000, 19)]⟩,
  ⟨104, 8, 13, 1068000000000, [(1085000000000, 120), (1190000000000, 118), (1900000000000, 95), (3700000000000, 15)]⟩,
  ⟨105, 3, 35, 1081000000000, [(1100000000000, 120), (1210000000000, 117), (1900000000000, 89), (3700000000000, 15)]⟩
]

def upperTail (d : ℕ) : ℕ :=
  (upperEntries.find? (fun e => e.d == d)).elim 3700000000000 UpperEntry.tail

private def checkUpperRange (lo count : ℕ) : Bool :=
  (List.range count).all fun i =>
    let d := i + lo
    match upperEntries.find? (fun e => e.d == d) with
    | none => false
    | some e => decide (e.d = d) && checkSlabsRec e.d e.m1 e.m2 e.tail e.slabs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def ok68_77 : PLift (checkUpperRange 68 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def ok78_87 : PLift (checkUpperRange 78 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def ok88_97 : PLift (checkUpperRange 88 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def ok98_105 : PLift (checkUpperRange 98 8 = true) := ⟨by decide +kernel⟩

private lemma allUpperOk_true : checkUpperRange 68 38 = true := by
  unfold checkUpperRange
  rw [List.all_eq_true]
  intro i hi
  have hi38 : i < 38 := List.mem_range.mp hi
  by_cases h1 : i < 10
  · exact List.all_eq_true.mp ok68_77.down i (List.mem_range.mpr h1)
  · by_cases h2 : i < 20
    · have := List.all_eq_true.mp ok78_87.down (i - 10) (List.mem_range.mpr (by omega))
      rwa [show i - 10 + 78 = i + 68 by omega] at this
    · by_cases h3 : i < 30
      · have := List.all_eq_true.mp ok88_97.down (i - 20) (List.mem_range.mpr (by omega))
        rwa [show i - 20 + 88 = i + 68 by omega] at this
      · have := List.all_eq_true.mp ok98_105.down (i - 30) (List.mem_range.mpr (by omega))
        rwa [show i - 30 + 98 = i + 68 by omega] at this

end Bmor10797aUpper
end

noncomputable section
namespace Bmor10797aUpper
open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem low_band (q a n : ℕ) (lo : 68 ≤ q) (hi : q ≤ 105) (ha_lt : a < q) (ha : a.Coprime q)
    (hlo : 8000000000 ≤ n) (hhi : n ≤ 10000000000) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ)) :=
  Conjectures.Cuts.Task4ebebaabe61f88e59ca9776b q a n (by omega) hi (by omega) ha_lt ha hlo hhi

theorem beyond (q a n : ℕ) (lo : 68 ≤ q) (hi : q ≤ 105) (ha : a.Coprime q)
    (hn : upperTail q ≤ n) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ)) := by
  rw [show (∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) q a from
    sum_range_modEq_eq_psiAP n q a]
  by_cases top : 3700000000000 ≤ n
  · exact tail_bound_of_grh LFunction_ne_zero_of_half_lt_re (by omega) hi ha top
  have hlt : n ≤ 3700000000000 := by omega
  have hall := List.all_eq_true.mp (by simpa [checkUpperRange] using allUpperOk_true) (q - 68) (List.mem_range.mpr (by omega))
  rw [show q - 68 + 68 = q by omega] at hall
  cases hfind : upperEntries.find? (fun e => e.d == q) with
  | none =>
    simp [hfind] at hall
  | some e =>
    simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hall
    have htail_eq : upperTail q = e.tail := by simp [upperTail, hfind]
    rw [htail_eq] at hn
    rcases hall with ⟨hed, hslabs⟩
    subst hed
    exact checkSlabsRec_sound LFunction_ne_zero_of_half_lt_re (by omega) hi ha e.slabs e.tail n hslabs hn hlt

end Bmor10797aUpper
end
