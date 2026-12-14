import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorOsc1D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology

noncomputable section

/-! ### Section 1: 1-step `w`-IBP + uniform `z`-kernel bound on a monotone `w`-strip -/

set_option maxHeartbeats 400000 in
/-- Helper: 1-step `w`-IBP + `osc_z_kernel_bound` on a `w`-strip where `|Psi'| ≥ μ` has constant sign. -/
private lemma osc_2d_hyperbola_strip
    {w1 w2 z1 z2 W Z cP μ β M0 Mw Mz Mwz : ℝ}
    (hw12 : w1 ≤ w2) (hz12 : z1 ≤ z2) (_hW : 0 < W) (hZ : 0 < Z)
    (hz1 : Z / 4 ≤ z1) (hz2 : z2 ≤ 4 * Z)
    (hcP : 0 < cP) (hμ : 0 < μ) (hlam : 1 ≤ cP / Z)
    (hM0 : 0 ≤ M0) (hMw : 0 ≤ Mw) (hMz : 0 ≤ Mz) (hMwz : 0 ≤ Mwz)
    (hw_len : w2 - w1 ≤ 32 * W)
    {Psi Psi' Psi'' : ℝ → ℝ}
    (hP : ∀ w ∈ Set.Icc w1 w2, HasDerivAt Psi (Psi' w) w)
    (hP' : ∀ w ∈ Set.Icc w1 w2, HasDerivAt Psi' (Psi'' w) w)
    (hP''c : ContinuousOn Psi'' (Set.Icc w1 w2))
    (hP_lo : ∀ w ∈ Set.Icc w1 w2, cP ≤ Psi w)
    (hP''_nn : ∀ w ∈ Set.Icc w1 w2, 0 ≤ Psi'' w)
    (hside : (∀ w ∈ Set.Icc w1 w2, μ ≤ Psi' w) ∨ (∀ w ∈ Set.Icc w1 w2, μ ≤ -Psi' w))
    {B Bw Bz Bwz : ℝ → ℝ → ℂ}
    (hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2))
    (hBw_cont : ContinuousOn (Function.uncurry Bw) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2))
    (hBw : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun x => B x z) (Bw w z) w)
    (hBz : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => B w y) (Bz w z) z)
    (hBwz : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => Bw w y) (Bwz w z) z)
    (hBz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Bz w y) (Set.Icc z1 z2))
    (hBwz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Bwz w y) (Set.Icc z1 z2))
    (hB_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖B w z‖ ≤ M0)
    (hBw_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bw w z‖ ≤ Mw)
    (hBz_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bz w z‖ ≤ Mz)
    (hBwz_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bwz w z‖ ≤ Mwz) :
    ‖∫ z in z1..z2, ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      (Z / μ) * (600 * (Z / Real.sqrt (cP / Z))) *
        (15 * (M0 + Mz * Z) + 160 * W * (Mw + Mwz * Z)) := by
  have hz_pos : ∀ z ∈ Set.Icc z1 z2, 0 < z := fun z hz => by linarith only [hz.1, hz1, hZ]
  have hz_hi : ∀ z ∈ Set.Icc z1 z2, z ≤ 4 * Z := fun z hz => hz.2.trans hz2
  have hP'_abs : ∀ w ∈ Set.Icc w1 w2, μ ≤ |Psi' w| := fun w hw => by
    rcases hside with h1 | h1
    · exact (h1 w hw).trans (le_abs_self _)
    · exact (h1 w hw).trans (neg_le_abs _)
  have hP'_ne : ∀ w ∈ Set.Icc w1 w2, Psi' w ≠ 0 := fun w hw hz => by
    have := hP'_abs w hw; rw [hz, abs_zero] at this; linarith only [this, hμ]
  have hP'C : ∀ w ∈ Set.Icc w1 w2, (Psi' w : ℂ) ≠ 0 := fun w hw => Complex.ofReal_ne_zero.mpr (hP'_ne w hw)
  have hPc : ContinuousOn Psi (Set.Icc w1 w2) := fun w hw => (hP w hw).continuousAt.continuousWithinAt
  have hP'c : ContinuousOn Psi' (Set.Icc w1 w2) := fun w hw => (hP' w hw).continuousAt.continuousWithinAt
  let Dz : ℝ := 600 * (Z / Real.sqrt (cP / Z))
  have hDz_nn : 0 ≤ Dz := by dsimp [Dz]; positivity
  have hz_mul_bd : ∀ (w : ℝ), w ∈ Set.Icc w1 w2 →
      ∀ (g g' : ℝ → ℂ) (G0 G1 : ℝ), 0 ≤ G0 → 0 ≤ G1 →
        (∀ z ∈ Set.Icc z1 z2, HasDerivAt g (g' z) z) →
        ContinuousOn g' (Set.Icc z1 z2) →
        (∀ z ∈ Set.Icc z1 z2, ‖g z‖ ≤ G0) →
        (∀ z ∈ Set.Icc z1 z2, ‖g' z‖ ≤ G1) →
        ‖∫ z in z1..z2, ((z : ℂ) * g z) * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
          5 * Z * Dz * (G0 + G1 * Z) := by
    intro w hw g g' G0 G1 hG0 hG1 hg hg'c hg0 hg1
    have hgc : ContinuousOn g (Set.Icc z1 z2) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y : ℝ => (y : ℂ) * g y) (g z + (z : ℂ) * g' z) z := fun z hz => by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := z)).mul (hg z hz)
      exact h1.congr_deriv (by simp)
    have hdc : ContinuousOn (fun z : ℝ => g z + (z : ℂ) * g' z) (Set.Icc z1 z2) :=
      hgc.fun_add (Complex.continuous_ofReal.continuousOn.fun_mul hg'c)
    have hb0 : ∀ z ∈ Set.Icc z1 z2, ‖(z : ℂ) * g z‖ ≤ 4 * Z * G0 := fun z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hz_pos z hz)]
      exact mul_le_mul (hz_hi z hz) (hg0 z hz) (norm_nonneg _) (by positivity)
    have hb1 : ∀ z ∈ Set.Icc z1 z2, ‖g z + (z : ℂ) * g' z‖ ≤ G0 + 4 * Z * G1 := fun z hz => by
      have h1 := norm_add_le (g z) ((z : ℂ) * g' z)
      have h2 : ‖(z : ℂ) * g' z‖ ≤ 4 * Z * G1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hz_pos z hz)]
        exact mul_le_mul (hz_hi z hz) (hg1 z hz) (norm_nonneg _) (by positivity)
      linarith only [h1, h2, hg0 z hz]
    have hosc := osc_z_kernel_bound (β := β) hz12 hZ hz1 hz2 hcP (hP_lo w hw) hlam
      (by positivity) (by positivity) hd hdc hb0 hb1
    have hG_simp : 4 * Z * G0 + (G0 + 4 * Z * G1) * Z ≤ 5 * Z * (G0 + G1 * Z) := by
      have hnn : 0 ≤ Z ^ 2 * G1 := mul_nonneg (sq_nonneg Z) hG1
      linarith only [hnn,
        show 4 * Z * G0 + (G0 + 4 * Z * G1) * Z = 5 * Z * G0 + 4 * (Z ^ 2 * G1) by ring,
        show 5 * Z * (G0 + G1 * Z) = 5 * Z * G0 + 5 * (Z ^ 2 * G1) by ring]
    calc ‖∫ z in z1..z2, ((z : ℂ) * g z) * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖
        ≤ Dz * (4 * Z * G0 + (G0 + 4 * Z * G1) * Z) := hosc
      _ ≤ Dz * (5 * Z * (G0 + G1 * Z)) := mul_le_mul_of_nonneg_left hG_simp hDz_nn
      _ = 5 * Z * Dz * (G0 + G1 * Z) := by ring
  let K1 : ℝ → ℝ → ℂ := fun w z =>
    (Complex.I * (Psi' w : ℂ))⁻¹ * ((z : ℂ) * Bw w z) *
      Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)
  let K2 : ℝ → ℝ → ℂ := fun w z =>
    (Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2) * ((z : ℂ) * B w z) *
      Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)
  have h_ibp_w : ∀ z ∈ Set.Icc z1 z2,
      ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
        ((Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) -
         (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) -
        (∫ w in w1..w2, K1 w z) + (∫ w in w1..w2, K2 w z) := by
    intro z hz
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hz_pos z hz).ne'
    let u : ℝ → ℂ := fun w => ((z : ℂ) * B w z) / (Complex.I * (Psi' w : ℂ))
    let u' : ℝ → ℂ := fun w =>
      (Complex.I * (Psi' w : ℂ))⁻¹ * ((z : ℂ) * Bw w z) -
      (Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2) * ((z : ℂ) * B w z)
    let v : ℝ → ℂ := fun w => Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)
    let v' : ℝ → ℂ := fun w => Complex.I * ((Psi' w : ℂ) / (z : ℂ)) * v w
    have hu : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt u (u' w) w := fun w hw => by
      rw [Set.uIcc_of_le hw12] at hw
      have hPw := hP'C w hw
      have hd_num : HasDerivAt (fun x => (z : ℂ) * B x z) ((z : ℂ) * Bw w z) w :=
        (hBw w hw z hz).const_mul (z : ℂ)
      have hd_den : HasDerivAt (fun x => Complex.I * (Psi' x : ℂ)) (Complex.I * (Psi'' w : ℂ)) w :=
        (hP' w hw).ofReal_comp.const_mul Complex.I
      exact (hd_num.div hd_den (mul_ne_zero Complex.I_ne_zero hPw)).congr_deriv (by
        dsimp only [u']; field_simp [Complex.I_ne_zero, hPw])
    have hv : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt v (v' w) w := fun w hw => by
      rw [Set.uIcc_of_le hw12] at hw
      have h1 : HasDerivAt (fun x => ((Psi x / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)
          (((Psi' w / z : ℝ) : ℂ) * Complex.I) w :=
        (((hP w hw).div_const z).sub_const (β * z ^ 2)).ofReal_comp.mul_const Complex.I
      exact h1.cexp.congr_deriv (by dsimp only [v', v]; push_cast; ring)
    have hBc_z : ContinuousOn (fun w => B w z) (Set.Icc w1 w2) :=
      hB_cont.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hz⟩
    have hBwc_z : ContinuousOn (fun w => Bw w z) (Set.Icc w1 w2) :=
      hBw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hz⟩
    have hvc : ContinuousOn v (Set.Icc w1 w2) := by
      have harg : ContinuousOn (fun w => Psi w / z - β * z ^ 2) (Set.Icc w1 w2) :=
        (hPc.div_const z).fun_sub continuousOn_const
      exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).fun_mul continuousOn_const)
    have hne1 : ∀ w ∈ Set.Icc w1 w2, Complex.I * (Psi' w : ℂ) ≠ 0 :=
      fun w hw => mul_ne_zero Complex.I_ne_zero (hP'C w hw)
    have hne2 : ∀ w ∈ Set.Icc w1 w2, Complex.I * (Psi' w : ℂ) ^ 2 ≠ 0 :=
      fun w hw => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (hP'C w hw))
    have hP'Cc : ContinuousOn (fun w => (Psi' w : ℂ)) (Set.Icc w1 w2) := Complex.continuous_ofReal.comp_continuousOn hP'c
    have hP''Cc : ContinuousOn (fun w => (Psi'' w : ℂ)) (Set.Icc w1 w2) := Complex.continuous_ofReal.comp_continuousOn hP''c
    have hK1z_c : ContinuousOn (fun w => (Complex.I * (Psi' w : ℂ))⁻¹ * ((z : ℂ) * Bw w z)) (Set.Icc w1 w2) := by
      fun_prop (disch := assumption)
    have hK2z_c : ContinuousOn (fun w => (Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2) * ((z : ℂ) * B w z)) (Set.Icc w1 w2) := by
      fun_prop (disch := assumption)
    have hu1_int : IntervalIntegrable (fun w => K1 w z) volume w1 w2 := (hK1z_c.fun_mul hvc).intervalIntegrable_of_Icc hw12
    have hu2_int : IntervalIntegrable (fun w => K2 w z) volume w1 w2 := (hK2z_c.fun_mul hvc).intervalIntegrable_of_Icc hw12
    have hu'_int : IntervalIntegrable u' volume w1 w2 := (hK1z_c.fun_sub hK2z_c).intervalIntegrable_of_Icc hw12
    have hv'_int : IntervalIntegrable v' volume w1 w2 := by
      have hv'c : ContinuousOn v' (Set.Icc w1 w2) := by dsimp [v']; fun_prop (disch := assumption)
      exact hv'c.intervalIntegrable_of_Icc hw12
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hlhs : ∫ w in w1..w2, u w * v' w = ∫ w in w1..w2, B w z * v w := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hw12] at hw
      dsimp only [u, v']; field_simp [Complex.I_ne_zero, hzC, hP'C w hw]
    rw [hlhs] at hibp
    have hrhs_split : ∫ w in w1..w2, u' w * v w = (∫ w in w1..w2, K1 w z) - (∫ w in w1..w2, K2 w z) := by
      rw [← intervalIntegral.integral_sub hu1_int hu2_int]
      refine intervalIntegral.integral_congr fun w _ => by dsimp only [u', K1, K2, v]; ring
    rw [hibp, hrhs_split]
    have hb1 : u w1 * v w1 = (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) * v w1 := by
      dsimp only [u]; field_simp [Complex.I_ne_zero, hP'C w1 (Set.left_mem_Icc.mpr hw12)]
    have hb2 : u w2 * v w2 = (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) * v w2 := by
      dsimp only [u]; field_simp [Complex.I_ne_zero, hP'C w2 (Set.right_mem_Icc.mpr hw12)]
    rw [hb1, hb2]; ring
  let S : Set (ℝ × ℝ) := Set.Icc w1 w2 ×ˢ Set.Icc z1 z2
  have hPc_S : ContinuousOn (fun p : ℝ × ℝ => Psi p.1) S := hPc.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hP'c_S : ContinuousOn (fun p : ℝ × ℝ => (Psi' p.1 : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (hP'c.comp continuous_fst.continuousOn fun _ hp => hp.1)
  have hP''c_S : ContinuousOn (fun p : ℝ × ℝ => (Psi'' p.1 : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (hP''c.comp continuous_fst.continuousOn fun _ hp => hp.1)
  have hz_ne_S : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => (hz_pos p.2 hp.2).ne'
  have hne1_S : ∀ p ∈ S, Complex.I * (Psi' p.1 : ℂ) ≠ 0 := fun p hp => mul_ne_zero Complex.I_ne_zero (hP'C p.1 hp.1)
  have hne2_S : ∀ p ∈ S, Complex.I * (Psi' p.1 : ℂ) ^ 2 ≠ 0 :=
    fun p hp => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (hP'C p.1 hp.1))
  have hexp_c : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (((Psi p.1 / p.2 - β * p.2 ^ 2 : ℝ) : ℂ) * Complex.I)) S := by
    have harg : ContinuousOn (fun p : ℝ × ℝ => Psi p.1 / p.2 - β * p.2 ^ 2) S :=
      (hPc_S.div continuous_snd.continuousOn hz_ne_S).fun_sub (continuous_const.mul (continuous_snd.pow 2)).continuousOn
    exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).fun_mul continuousOn_const)
  have hK1c : ContinuousOn (Function.uncurry K1) S := by
    have hinv : ContinuousOn (fun p : ℝ × ℝ => (Complex.I * (Psi' p.1 : ℂ))⁻¹) S :=
      (continuousOn_const.mul hP'c_S).inv₀ hne1_S
    exact (hinv.mul ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul hBw_cont)).mul hexp_c
  have hK2c : ContinuousOn (Function.uncurry K2) S := by
    have hrat_r : ContinuousOn (fun p : ℝ × ℝ => Psi'' p.1 / Psi' p.1 ^ 2) S :=
      (hP''c.comp continuous_fst.continuousOn (fun p (hp : p ∈ S) => hp.1)).div
        ((hP'c.comp continuous_fst.continuousOn (fun p (hp : p ∈ S) => hp.1)).pow 2)
        (fun p hp => pow_ne_zero 2 (hP'_ne p.1 hp.1))
    have hrat : ContinuousOn (fun p : ℝ × ℝ => (Psi'' p.1 : ℂ) / (Complex.I * (Psi' p.1 : ℂ) ^ 2)) S := by
      have hmul : ContinuousOn (fun p : ℝ × ℝ => (-Complex.I) * ((Psi'' p.1 / Psi' p.1 ^ 2 : ℝ) : ℂ)) S :=
        continuousOn_const.fun_mul (Complex.continuous_ofReal.comp_continuousOn hrat_r)
      refine hmul.congr fun p hp => ?_
      have h1 : (Psi' p.1 : ℂ) ≠ 0 := hP'C p.1 hp.1
      push_cast
      field_simp [Complex.I_ne_zero, h1]
      rw [Complex.I_sq]; ring
    exact (hrat.fun_mul ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.fun_mul hB_cont)).fun_mul hexp_c
  have hB_int : ∀ w ∈ Set.Icc w1 w2, IntervalIntegrable
      (fun z => (Complex.I * (Psi' w : ℂ))⁻¹ * ((z : ℂ) * B w z) *
        Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) volume z1 z2 := by
    intro w hw
    have hBwc : ContinuousOn (fun z => B w z) (Set.Icc z1 z2) :=
      hB_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hw, hz⟩
    have hz_ne : ∀ z ∈ Set.Icc z1 z2, z ≠ 0 := fun z hz => (hz_pos z hz).ne'
    have harg : ContinuousOn (fun z : ℝ => Psi w / z - β * z ^ 2) (Set.Icc z1 z2) :=
      (continuousOn_const.div continuous_id.continuousOn hz_ne).fun_sub (continuous_const.mul (continuous_pow 2)).continuousOn
    exact ((continuousOn_const.fun_mul (Complex.continuous_ofReal.continuousOn.fun_mul hBwc)).fun_mul
      (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).fun_mul continuousOn_const))).intervalIntegrable_of_Icc hz12
  have hI1_int : IntervalIntegrable (fun z => ∫ w in w1..w2, K1 w z) volume z1 z2 :=
    (continuousOn_intervalIntegral_right hw12 hK1c).intervalIntegrable_of_Icc hz12
  have hI2_int : IntervalIntegrable (fun z => ∫ w in w1..w2, K2 w z) volume z1 z2 :=
    (continuousOn_intervalIntegral_right hw12 hK2c).intervalIntegrable_of_Icc hz12
  have hrewrite : ∫ z in z1..z2, ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
      ((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) -
       (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))) -
      (∫ w in w1..w2, ∫ z in z1..z2, K1 w z) +
      (∫ w in w1..w2, ∫ z in z1..z2, K2 w z) := by
    have hcongr : ∫ z in z1..z2, ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
        ∫ z in z1..z2,
          (((Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
              Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) -
            (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
              Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) -
           (∫ w in w1..w2, K1 w z) + (∫ w in w1..w2, K2 w z)) := by
      refine intervalIntegral.integral_congr fun z hz => by rw [Set.uIcc_of_le hz12] at hz; exact h_ibp_w z hz
    have hB1 := hB_int w1 (Set.left_mem_Icc.mpr hw12)
    have hB2 := hB_int w2 (Set.right_mem_Icc.mpr hw12)
    rw [hcongr, intervalIntegral.integral_add ((hB2.sub hB1).sub hI1_int) hI2_int,
      intervalIntegral.integral_sub (hB2.sub hB1) hI1_int, intervalIntegral.integral_sub hB2 hB1,
      intervalIntegral_swap_of_continuousOn hw12 hz12 hK1c,
      intervalIntegral_swap_of_continuousOn hw12 hz12 hK2c]
  rw [hrewrite]
  have hbd_B : ∀ w ∈ Set.Icc w1 w2,
      ‖∫ z in z1..z2, (Complex.I * (Psi' w : ℂ))⁻¹ * ((z : ℂ) * B w z) *
          Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
        (Z / μ) * Dz * (5 * (M0 + Mz * Z)) := by
    intro w hw
    have hfac : ∫ z in z1..z2, (Complex.I * (Psi' w : ℂ))⁻¹ * ((z : ℂ) * B w z) *
          Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
        (Complex.I * (Psi' w : ℂ))⁻¹ * ∫ z in z1..z2, ((z : ℂ) * B w z) *
          Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun z _ => by ring
    rw [hfac, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hinv : |Psi' w|⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ (hP'_abs w hw)
    have hv := hz_mul_bd w hw (fun z => B w z) (fun z => Bz w z) M0 Mz hM0 hMz
      (fun z hz => hBz w hw z hz) (hBz_c w hw) (fun z hz => hB_bd w hw z hz) (fun z hz => hBz_bd w hw z hz)
    exact (mul_le_mul hinv hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hB1_bd := hbd_B w1 (Set.left_mem_Icc.mpr hw12)
  have hB2_bd := hbd_B w2 (Set.right_mem_Icc.mpr hw12)
  have hK1_bd : ‖∫ w in w1..w2, ∫ z in z1..z2, K1 w z‖ ≤
      (Z / μ) * Dz * (160 * W * (Mw + Mwz * Z)) := by
    have hpt : ∀ w ∈ Set.Icc w1 w2,
        ‖∫ z in z1..z2, K1 w z‖ ≤ μ⁻¹ * (5 * Z * Dz * (Mw + Mwz * Z)) := by
      intro w hw
      have hfac : ∫ z in z1..z2, K1 w z = (Complex.I * (Psi' w : ℂ))⁻¹ *
          ∫ z in z1..z2, ((z : ℂ) * Bw w z) * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun z _ => by dsimp only [K1]; ring
      rw [hfac, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hinv : |Psi' w|⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ (hP'_abs w hw)
      have hv := hz_mul_bd w hw (fun z => Bw w z) (fun z => Bwz w z) Mw Mwz hMw hMwz
        (fun z hz => hBwz w hw z hz) (hBwz_c w hw) (fun z hz => hBw_bd w hw z hz) (fun z hz => hBwz_bd w hw z hz)
      exact mul_le_mul hinv hv (norm_nonneg _) (by positivity)
    calc ‖∫ w in w1..w2, ∫ z in z1..z2, K1 w z‖
        ≤ ∫ w in w1..w2, ‖∫ z in z1..z2, K1 w z‖ := intervalIntegral.norm_integral_le_integral_norm hw12
      _ ≤ ∫ _w in w1..w2, μ⁻¹ * (5 * Z * Dz * (Mw + Mwz * Z)) :=
          intervalIntegral.integral_mono_on hw12
            ((continuousOn_intervalIntegral_left hz12 hK1c).norm.intervalIntegrable_of_Icc hw12)
            intervalIntegrable_const hpt
      _ = (w2 - w1) * (μ⁻¹ * (5 * Z * Dz * (Mw + Mwz * Z))) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (32 * W) * (μ⁻¹ * (5 * Z * Dz * (Mw + Mwz * Z))) :=
          mul_le_mul_of_nonneg_right hw_len (by positivity)
      _ = (Z / μ) * Dz * (160 * W * (Mw + Mwz * Z)) := by ring
  have hK2_bd : ‖∫ w in w1..w2, ∫ z in z1..z2, K2 w z‖ ≤
      (Z / μ) * Dz * (5 * (M0 + Mz * Z)) := by
    have hpt : ∀ w ∈ Set.Icc w1 w2,
        ‖∫ z in z1..z2, K2 w z‖ ≤ (Psi'' w / Psi' w ^ 2) * (5 * Z * Dz * (M0 + Mz * Z)) := by
      intro w hw
      have hfac : ∫ z in z1..z2, K2 w z = ((Psi'' w : ℂ) / (Complex.I * (Psi' w : ℂ) ^ 2)) *
          ∫ z in z1..z2, ((z : ℂ) * B w z) * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun z _ => by dsimp only [K2]; ring
      rw [hfac, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hP''_nn w hw), sq_abs]
      exact mul_le_mul_of_nonneg_left
        (hz_mul_bd w hw (fun z => B w z) (fun z => Bz w z) M0 Mz hM0 hMz
          (fun z hz => hBz w hw z hz) (hBz_c w hw) (fun z hz => hB_bd w hw z hz) (fun z hz => hBz_bd w hw z hz))
        (div_nonneg (hP''_nn w hw) (sq_nonneg _))
    have hftc : ∫ w in w1..w2, Psi'' w / Psi' w ^ 2 ≤ μ⁻¹ := by
      have hd : ∀ w ∈ Set.uIcc w1 w2, HasDerivAt (fun x => -(Psi' x)⁻¹) (Psi'' w / Psi' w ^ 2) w := fun w hw => by
        rw [Set.uIcc_of_le hw12] at hw
        exact ((hP' w hw).inv (hP'_ne w hw)).neg.congr_deriv (by simp [div_eq_mul_inv])
      have hi : IntervalIntegrable (fun w => Psi'' w / Psi' w ^ 2) volume w1 w2 :=
        (hP''c.div (hP'c.pow 2) fun w hw => pow_ne_zero 2 (hP'_ne w hw)).intervalIntegrable_of_Icc hw12
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      rcases hside with hpos | hneg
      · have hp1 : μ ≤ Psi' w1 := hpos w1 (Set.left_mem_Icc.mpr hw12)
        have hp2 : 0 < Psi' w2 := lt_of_lt_of_le hμ (hpos w2 (Set.right_mem_Icc.mpr hw12))
        have hi1 : (Psi' w1)⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ hp1
        have hi2 : 0 ≤ (Psi' w2)⁻¹ := inv_nonneg.mpr hp2.le
        linarith only [hi1, hi2]
      · have hn2 : μ ≤ -Psi' w2 := hneg w2 (Set.right_mem_Icc.mpr hw12)
        have hn1 : 0 < -Psi' w1 := lt_of_lt_of_le hμ (hneg w1 (Set.left_mem_Icc.mpr hw12))
        have hi2 : (-Psi' w2)⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ hn2
        have hi1 : 0 ≤ (-Psi' w1)⁻¹ := inv_nonneg.mpr hn1.le
        rw [inv_neg] at hi1 hi2
        linarith only [hi1, hi2]
    have hrhs_c : ContinuousOn (fun w => (Psi'' w / Psi' w ^ 2) * (5 * Z * Dz * (M0 + Mz * Z))) (Set.Icc w1 w2) :=
      (hP''c.div (hP'c.pow 2) fun w hw => pow_ne_zero 2 (hP'_ne w hw)).fun_mul continuousOn_const
    calc ‖∫ w in w1..w2, ∫ z in z1..z2, K2 w z‖
        ≤ ∫ w in w1..w2, ‖∫ z in z1..z2, K2 w z‖ := intervalIntegral.norm_integral_le_integral_norm hw12
      _ ≤ ∫ w in w1..w2, (Psi'' w / Psi' w ^ 2) * (5 * Z * Dz * (M0 + Mz * Z)) :=
          intervalIntegral.integral_mono_on hw12
            ((continuousOn_intervalIntegral_left hz12 hK2c).norm.intervalIntegrable_of_Icc hw12)
            (hrhs_c.intervalIntegrable_of_Icc hw12) hpt
      _ = (∫ w in w1..w2, Psi'' w / Psi' w ^ 2) * (5 * Z * Dz * (M0 + Mz * Z)) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ μ⁻¹ * (5 * Z * Dz * (M0 + Mz * Z)) := mul_le_mul_of_nonneg_right hftc (by positivity)
      _ = (Z / μ) * Dz * (5 * (M0 + Mz * Z)) := by ring
  have htri :
      ‖((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) -
        (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))) -
        (∫ w in w1..w2, ∫ z in z1..z2, K1 w z) +
        (∫ w in w1..w2, ∫ z in z1..z2, K2 w z)‖ ≤
      ‖∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ +
      ‖∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ +
      ‖∫ w in w1..w2, ∫ z in z1..z2, K1 w z‖ +
      ‖∫ w in w1..w2, ∫ z in z1..z2, K2 w z‖ := by
    have h1 := norm_add_le
      (((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) -
        (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))) -
        (∫ w in w1..w2, ∫ z in z1..z2, K1 w z))
      (∫ w in w1..w2, ∫ z in z1..z2, K2 w z)
    have h2 := norm_sub_le
      ((∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) -
       (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)))
      (∫ w in w1..w2, ∫ z in z1..z2, K1 w z)
    have h3 := norm_sub_le
      (∫ z in z1..z2, (Complex.I * (Psi' w2 : ℂ))⁻¹ * ((z : ℂ) * B w2 z) *
            Complex.exp (((Psi w2 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))
      (∫ z in z1..z2, (Complex.I * (Psi' w1 : ℂ))⁻¹ * ((z : ℂ) * B w1 z) *
            Complex.exp (((Psi w1 / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))
    linarith only [h1, h2, h3]
  have hsum : (Z / μ) * Dz * (5 * (M0 + Mz * Z)) + (Z / μ) * Dz * (5 * (M0 + Mz * Z)) +
      (Z / μ) * Dz * (160 * W * (Mw + Mwz * Z)) + (Z / μ) * Dz * (5 * (M0 + Mz * Z)) =
      (Z / μ) * Dz * (15 * (M0 + Mz * Z) + 160 * W * (Mw + Mwz * Z)) := by ring
  linarith only [htri, hB1_bd, hB2_bd, hK1_bd, hK2_bd, hsum]

/-! ### Section 2: Full 2D bound in `(w, z)` coordinates -/

set_option maxHeartbeats 400000 in
/-- Full 2D oscillatory bound for `∫_{z1}^{z2} ∫_{w1}^{w2} B(w,z) exp(i((γ/w - αw)/z - βz²)) dw dz`
whenever `α < 0` and `γ / (W * Z) ≥ 16`. -/
theorem osc_2d_hyperbola_wz_bound
    {w1 w2 z1 z2 W Z γ α β M0 : ℝ}
    (hw12 : w1 ≤ w2) (hz12 : z1 ≤ z2) (hW : 0 < W) (hZ : 0 < Z)
    (hw1 : W / 16 ≤ w1) (hw2 : w2 ≤ 16 * W)
    (hz1 : Z / 4 ≤ z1) (hz2 : z2 ≤ 4 * Z)
    (hγ : 0 < γ) (hα : α < 0) (hX : 16 ≤ γ / (W * Z)) (hM0 : 0 ≤ M0)
    {B Bw Bz Bwz : ℝ → ℝ → ℂ}
    (hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2))
    (hBw_cont : ContinuousOn (Function.uncurry Bw) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2))
    (hBw : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun x => B x z) (Bw w z) w)
    (hBz : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => B w y) (Bz w z) z)
    (hBwz : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => Bw w y) (Bwz w z) z)
    (hBz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Bz w y) (Set.Icc z1 z2))
    (hBwz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Bwz w y) (Set.Icc z1 z2))
    (hB_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖B w z‖ ≤ M0)
    (hBw_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bw w z‖ ≤ M0 / W)
    (hBz_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bz w z‖ ≤ M0 / Z)
    (hBwz_bd : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bwz w z‖ ≤ M0 / (W * Z)) :
    ‖∫ z in z1..z2, ∫ w in w1..w2, B w z * Complex.exp ((((γ / w - α * w) / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      (2 * 10 ^ 10 : ℝ) * (W * Z / (γ / (W * Z))) * M0 := by
  let X : ℝ := γ / (W * Z)
  have hX_pos : 0 < X := by dsimp [X]; positivity
  let cP : ℝ := X * Z / 16
  have hcP : 0 < cP := by dsimp [cP]; positivity
  have hlam : 1 ≤ cP / Z := by
    have : cP / Z = X / 16 := by dsimp [cP]; field_simp [hZ.ne']
    rw [this]; dsimp [X]; linarith only [hX]
  let mP : ℝ := X * Z / (2048 * W ^ 2)
  have hmP : 0 < mP := by dsimp [mP]; positivity
  let dw : ℝ := W / Real.sqrt X
  have hdw : 0 < dw := by dsimp [dw]; positivity
  let w0 : ℝ := Real.sqrt (γ / (-α))
  have hw0_pos : 0 < w0 := Real.sqrt_pos.mpr (div_pos hγ (neg_pos.mpr hα))
  have hw0_sq : w0 ^ 2 = γ / (-α) := Real.sq_sqrt (div_pos hγ (neg_pos.mpr hα)).le
  let Psi : ℝ → ℝ := fun w => γ / w - α * w
  let Psi' : ℝ → ℝ := fun w => -γ / w ^ 2 - α
  let Psi'' : ℝ → ℝ := fun w => 2 * γ / w ^ 3
  have hw_pos : ∀ w ∈ Set.Icc w1 w2, 0 < w := fun w hw => by linarith only [hw.1, hw1, hW]
  have hP : ∀ w ∈ Set.Icc w1 w2, HasDerivAt Psi (Psi' w) w := fun w hw => by
    have hwp := (hw_pos w hw).ne'
    have h1 : HasDerivAt (fun x : ℝ => γ / x) (-γ / w ^ 2) w :=
      ((hasDerivAt_const w γ).div (hasDerivAt_id' w) hwp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => α * x) α w := by simpa using (hasDerivAt_id' w).const_mul α
    exact h1.sub h2
  have hP' : ∀ w ∈ Set.Icc w1 w2, HasDerivAt Psi' (Psi'' w) w := fun w hw => by
    have hwp := (hw_pos w hw).ne'
    have h1 : HasDerivAt (fun x : ℝ => -γ / x ^ 2) (2 * γ / w ^ 3) w :=
      ((hasDerivAt_const w (-γ)).div (hasDerivAt_pow 2 w) (pow_ne_zero 2 hwp)).congr_deriv
        (by field_simp [hwp]; ring)
    exact h1.sub_const α
  have hP''c : ContinuousOn Psi'' (Set.Icc w1 w2) :=
    continuousOn_const.div (continuous_pow 3).continuousOn fun w hw => pow_ne_zero 3 (hw_pos w hw).ne'
  have hP_lo : ∀ w ∈ Set.Icc w1 w2, cP ≤ Psi w := fun w hw => by
    have h1 : cP ≤ γ / w := by
      have heq : cP = γ / (16 * W) := by dsimp [cP, X]; field_simp [hW.ne', hZ.ne']
      rw [heq]; exact div_le_div_of_nonneg_left hγ.le (hw_pos w hw) (hw.2.trans hw2)
    have h2 : 0 ≤ -α * w := mul_nonneg (by linarith only [hα]) (hw_pos w hw).le
    dsimp [Psi]; linarith only [h1, h2]
  have hP''_ge : ∀ w ∈ Set.Icc w1 w2, mP ≤ Psi'' w := fun w hw => by
    have hwp := hw_pos w hw
    have hcube : w ^ 3 ≤ (16 * W) ^ 3 := pow_le_pow_left₀ hwp.le (hw.2.trans hw2) 3
    have h1 : 2 * γ / (16 * W) ^ 3 ≤ 2 * γ / w ^ 3 := div_le_div_of_nonneg_left (by positivity) (pow_pos hwp 3) hcube
    have h2 : 2 * γ / (16 * W) ^ 3 = mP := by dsimp [mP, X]; field_simp [hW.ne', hZ.ne']; ring
    dsimp [Psi'']; linarith only [h1, h2]
  let μ : ℝ := X * Z / (8192 * W ^ 2) * dw
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hZ_div_μ : Z / μ = 8192 * (W / Real.sqrt X) := by
    dsimp [μ, dw]; field_simp [hX_pos.ne', hZ.ne', hW.ne', (Real.sqrt_pos.mpr hX_pos).ne']
    rw [Real.sq_sqrt hX_pos.le]
  have hDz_eq : 600 * (Z / Real.sqrt (cP / Z)) = 2400 * (Z / Real.sqrt X) := by
    have h1 : cP / Z = X / 16 := by dsimp [cP]; field_simp [hZ.ne']
    rw [h1, Real.sqrt_div hX_pos.le, show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [(Real.sqrt_pos.mpr hX_pos).ne']; ring
  have hstrip_rhs : (Z / μ) * (600 * (Z / Real.sqrt (cP / Z))) *
      (15 * (M0 + (M0 / Z) * Z) + 160 * W * (M0 / W + (M0 / (W * Z)) * Z)) =
      (8192 * 2400 * 350 : ℝ) * (W * Z / X) * M0 := by
    rw [hZ_div_μ, hDz_eq]
    have h1 : M0 / Z * Z = M0 := div_mul_cancel₀ _ hZ.ne'
    have h2 : M0 / W + M0 / (W * Z) * Z = 2 * M0 / W := by field_simp [hW.ne', hZ.ne']; ring
    have h3 : 160 * W * (2 * M0 / W) = 320 * M0 := by field_simp [hW.ne']; ring
    rw [h1, h2, h3]
    field_simp [(Real.sqrt_pos.mpr hX_pos).ne', hX_pos.ne']
    rw [Real.sq_sqrt hX_pos.le]; ring
  have hstrip_apply : ∀ u v : ℝ, w1 ≤ u → u ≤ v → v ≤ w2 →
      ((∀ w ∈ Set.Icc u v, μ ≤ Psi' w) ∨ (∀ w ∈ Set.Icc u v, μ ≤ -Psi' w)) →
      ‖∫ z in z1..z2, ∫ w in u..v, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
        (8192 * 2400 * 350 : ℝ) * (W * Z / X) * M0 := by
    intro u v hu huv hv hside
    have hsub : Set.Icc u v ⊆ Set.Icc w1 w2 := Set.Icc_subset_Icc hu hv
    have hsubS : Set.Icc u v ×ˢ Set.Icc z1 z2 ⊆ Set.Icc w1 w2 ×ˢ Set.Icc z1 z2 :=
      Set.prod_mono hsub Subset.rfl
    have hres := osc_2d_hyperbola_strip (β := β) huv hz12 hW hZ hz1 hz2 hcP hμ hlam hM0 (by positivity) (by positivity)
      (by positivity) (by linarith only [hu, hv, hw1, hw2, hW])
      (fun w hw => hP w (hsub hw)) (fun w hw => hP' w (hsub hw)) (hP''c.mono hsub)
      (fun w hw => hP_lo w (hsub hw)) (fun w hw => le_trans hmP.le (hP''_ge w (hsub hw))) hside
      (hB_cont.mono hsubS) (hBw_cont.mono hsubS)
      (fun w hw z hz => hBw w (hsub hw) z hz) (fun w hw z hz => hBz w (hsub hw) z hz)
      (fun w hw z hz => hBwz w (hsub hw) z hz) (fun w hw => hBz_c w (hsub hw))
      (fun w hw => hBwz_c w (hsub hw)) (fun w hw z hz => hB_bd w (hsub hw) z hz)
      (fun w hw z hz => hBw_bd w (hsub hw) z hz) (fun w hw z hz => hBz_bd w (hsub hw) z hz)
      (fun w hw z hz => hBwz_bd w (hsub hw) z hz)
    rwa [hstrip_rhs] at hres
  by_cases hw0_big : 32 * W < w0
  · have hside : ∀ w ∈ Set.Icc w1 w2, μ ≤ -Psi' w := fun w hw => by
      have hwp := hw_pos w hw
      have hw_hi : w ≤ 16 * W := hw.2.trans hw2
      have h1 : -α = γ / w0 ^ 2 := by rw [hw0_sq]; field_simp [hγ.ne', (by linarith only [hα] : -α ≠ 0)]
      have hsq_rat : 4 * w ^ 2 ≤ w0 ^ 2 := by nlinarith only [hw_hi, hw0_big, hwp, hW]
      have h2 : γ / w0 ^ 2 ≤ (1 / 4) * (γ / w ^ 2) := by
        have h := div_le_div_of_nonneg_left hγ.le (by positivity : 0 < 4 * w ^ 2) hsq_rat
        linarith only [h, show γ / (4 * w ^ 2) = (1 / 4) * (γ / w ^ 2) by field_simp [hwp.ne']]
      have h3 : (3 / 4) * (γ / (16 * W) ^ 2) ≤ (3 / 4) * (γ / w ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hγ.le (pow_pos hwp 2) (pow_le_pow_left₀ hwp.le hw_hi 2)) (by norm_num)
      have h4 : μ ≤ (3 / 4) * (γ / (16 * W) ^ 2) := by
        have hsqX : 1 ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) hX_pos.le]; dsimp [X]; linarith only [hX]
        have heq1 : μ = (γ / (16 * W) ^ 2) / (32 * Real.sqrt X) := by
          dsimp [μ, dw, X]; field_simp [hW.ne', hZ.ne', (Real.sqrt_pos.mpr hX_pos).ne']; ring
        rw [heq1]
        have h5 : (γ / (16 * W) ^ 2) / (32 * Real.sqrt X) ≤ (γ / (16 * W) ^ 2) / 32 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hsqX])
        linarith only [h5, show 0 ≤ γ / (16 * W) ^ 2 by positivity]
      have h5 : -Psi' w = γ / w ^ 2 - γ / w0 ^ 2 := by
        dsimp [Psi']; rw [neg_sub, neg_div, sub_neg_eq_add, add_comm,
          show α = -(γ / w0 ^ 2) by linarith only [h1], ← sub_eq_add_neg]
      linarith only [h2, h3, h4, h5]
    have hres := hstrip_apply w1 w2 le_rfl hw12 le_rfl (Or.inr hside)
    have hnn : 0 ≤ (W * Z / X) * M0 := by positivity
    dsimp only [Psi, X] at hres hnn ⊢
    linarith only [hres, hnn]
  · push Not at hw0_big
    let wa : ℝ := max w1 (min w2 (w0 - dw))
    let wb : ℝ := max w1 (min w2 (w0 + dw))
    have hwa_ge : w1 ≤ wa := le_max_left _ _
    have hwb_le : wb ≤ w2 := max_le hw12 (min_le_left _ _)
    have hwab : wa ≤ wb := max_le_max_left w1 (min_le_min_left w2 (by linarith only [hdw]))
    have hwa_le : wa ≤ w2 := hwab.trans hwb_le
    have hwb_ge : w1 ≤ wb := hwa_ge.trans hwab
    have hmid_len : wb - wa ≤ 2 * dw := by
      by_cases h1 : w2 ≤ w0 - dw
      · have hwa : wa = w2 := by dsimp [wa]; rw [min_eq_left h1, max_eq_right hw12]
        have hwb : wb = w2 := by dsimp [wb]; rw [min_eq_left (by linarith only [h1, hdw]), max_eq_right hw12]
        rw [hwa, hwb, sub_self]; linarith only [hdw]
      · by_cases h2 : w0 + dw ≤ w1
        · have hwa : wa = w1 := by dsimp [wa]; rw [min_eq_right (by linarith only [h2, hw12, hdw]), max_eq_left (by linarith only [h2, hdw])]
          have hwb : wb = w1 := by dsimp [wb]; rw [min_eq_right (by linarith only [h2, hw12]), max_eq_left h2]
          rw [hwa, hwb, sub_self]; linarith only [hdw]
        · push Not at h1 h2
          have ha_ge : w0 - dw ≤ wa := le_trans (le_min h1.le le_rfl) (le_max_right _ _)
          have hb_le : wb ≤ w0 + dw := max_le h2.le (min_le_right _ _)
          linarith only [ha_ge, hb_le]
    let S : Set (ℝ × ℝ) := Set.Icc w1 w2 ×ˢ Set.Icc z1 z2
    have hPc : ContinuousOn Psi (Set.Icc w1 w2) := fun w hw => (hP w hw).continuousAt.continuousWithinAt
    have hPc_S : ContinuousOn (fun p : ℝ × ℝ => Psi p.1) S := hPc.comp continuous_fst.continuousOn fun _ hp => hp.1
    have hz_ne_S : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => (by linarith only [hp.2.1, hz1, hZ] : p.2 ≠ 0)
    have hGc : ContinuousOn (Function.uncurry (fun w z =>
        B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))) S := by
      have harg : ContinuousOn (fun p : ℝ × ℝ => Psi p.1 / p.2 - β * p.2 ^ 2) S :=
        (hPc_S.div continuous_snd.continuousOn hz_ne_S).fun_sub (continuous_const.mul (continuous_snd.pow 2)).continuousOn
      exact hB_cont.fun_mul (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).fun_mul continuousOn_const))
    have hsplit_inner : ∀ z ∈ Set.Icc z1 z2,
        ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
          (∫ w in w1..wa, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
          (∫ w in wa..wb, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
          (∫ w in wb..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) := by
      intro z hz
      have hgz : ContinuousOn (fun w => B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) (Set.Icc w1 w2) := by
        have hBz : ContinuousOn (fun w => B w z) (Set.Icc w1 w2) :=
          hB_cont.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hz⟩
        have harg : ContinuousOn (fun w => Psi w / z - β * z ^ 2) (Set.Icc w1 w2) :=
          (hPc.div_const z).sub continuousOn_const
        exact hBz.mul (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).mul continuousOn_const))
      have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hgz.mono (Set.Icc_subset_Icc le_rfl hwa_le)).intervalIntegrable_of_Icc hwa_ge)
        ((hgz.mono (Set.Icc_subset_Icc hwa_ge hwb_le)).intervalIntegrable_of_Icc hwab)
      have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hgz.mono (Set.Icc_subset_Icc le_rfl hwb_le)).intervalIntegrable_of_Icc hwb_ge)
        ((hgz.mono (Set.Icc_subset_Icc hwb_ge le_rfl)).intervalIntegrable_of_Icc hwb_le)
      rw [← h123, ← h12]
    have hsplit_outer :
        ∫ z in z1..z2, ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
          (∫ z in z1..z2, ∫ w in w1..wa, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
          (∫ z in z1..z2, ∫ w in wa..wb, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
          (∫ z in z1..z2, ∫ w in wb..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) := by
      have hcongr : ∫ z in z1..z2, ∫ w in w1..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) =
          ∫ z in z1..z2, ((∫ w in w1..wa, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
            (∫ w in wa..wb, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
            (∫ w in wb..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))) :=
        intervalIntegral.integral_congr fun z hz => by rw [Set.uIcc_of_le hz12] at hz; exact hsplit_inner z hz
      have hi1 := (continuousOn_intervalIntegral_right hwa_ge (hGc.mono (Set.prod_mono (Set.Icc_subset_Icc le_rfl hwa_le) Subset.rfl))).intervalIntegrable_of_Icc (μ := volume) hz12
      have hi2 := (continuousOn_intervalIntegral_right hwab (hGc.mono (Set.prod_mono (Set.Icc_subset_Icc hwa_ge hwb_le) Subset.rfl))).intervalIntegrable_of_Icc (μ := volume) hz12
      have hi3 := (continuousOn_intervalIntegral_right hwb_le (hGc.mono (Set.prod_mono (Set.Icc_subset_Icc hwb_ge le_rfl) Subset.rfl))).intervalIntegrable_of_Icc (μ := volume) hz12
      rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    have hbd_L : ‖∫ z in z1..z2, ∫ w in w1..wa, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
        (8192 * 2400 * 350 : ℝ) * (W * Z / X) * M0 := by
      by_cases h1 : w0 - dw ≤ w1
      · have hwa_eq : wa = w1 := by dsimp [wa]; rw [min_eq_right (h1.trans hw12), max_eq_left h1]
        rw [hwa_eq]; simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero, norm_zero]; positivity
      · push Not at h1
        have hwa_le_w0 : wa ≤ w0 - dw := max_le h1.le (min_le_right _ _)
        refine hstrip_apply w1 wa le_rfl hwa_ge hwa_le (Or.inr fun w hw => ?_)
        have hwp := hw_pos w ⟨hw.1, hw.2.trans hwa_le⟩
        have hw_hi : w ≤ 16 * W := (hw.2.trans hwa_le).trans hw2
        have h1' : -α = γ / w0 ^ 2 := by rw [hw0_sq]; field_simp [hγ.ne', (by linarith only [hα] : -α ≠ 0)]
        have hfactor : -Psi' w = γ * (w + w0) * (w0 - w) / (w ^ 2 * w0 ^ 2) := by
          dsimp [Psi']; rw [neg_sub, neg_div, sub_neg_eq_add, add_comm,
            show α = -(γ / w0 ^ 2) by linarith only [h1'], ← sub_eq_add_neg]
          field_simp [hwp.ne', hw0_pos.ne']; ring
        rw [hfactor]
        have hfrac : X * Z / (8192 * W ^ 2) ≤ γ * (w + w0) / (w ^ 2 * w0 ^ 2) := by
          have ha1 : 1 / (w ^ 2 * w0) ≤ (w + w0) / (w ^ 2 * w0 ^ 2) := by
            rw [div_le_div_iff₀ (mul_pos (pow_pos hwp 2) hw0_pos) (mul_pos (pow_pos hwp 2) (pow_pos hw0_pos 2))]
            have h1 : 0 ≤ w ^ 3 * w0 := by positivity
            linarith only [h1, show (w + w0) * (w ^ 2 * w0) = w ^ 3 * w0 + w ^ 2 * w0 ^ 2 by ring]
          have ha2 : w ^ 2 * w0 ≤ (16 * W) ^ 2 * (32 * W) :=
            mul_le_mul (pow_le_pow_left₀ hwp.le hw_hi 2) hw0_big hw0_pos.le (by positivity)
          have ha3 : γ / ((16 * W) ^ 2 * (32 * W)) ≤ γ / (w ^ 2 * w0) :=
            div_le_div_of_nonneg_left hγ.le (mul_pos (pow_pos hwp 2) hw0_pos) ha2
          have ha4 : X * Z / (8192 * W ^ 2) = γ / ((16 * W) ^ 2 * (32 * W)) := by
            dsimp [X]; field_simp [hW.ne', hZ.ne']; ring
          have ha5 : γ / (w ^ 2 * w0) ≤ γ * (w + w0) / (w ^ 2 * w0 ^ 2) := by
            have := mul_le_mul_of_nonneg_left ha1 hγ.le
            linarith only [this, show γ * (1 / (w ^ 2 * w0)) = γ / (w ^ 2 * w0) by ring,
              show γ * ((w + w0) / (w ^ 2 * w0 ^ 2)) = γ * (w + w0) / (w ^ 2 * w0 ^ 2) by ring]
          linarith only [ha3, ha4, ha5]
        have hdw_le : dw ≤ w0 - w := by linarith only [hw.2, hwa_le_w0]
        have hmul := mul_le_mul hfrac hdw_le hdw.le (by positivity)
        dsimp [μ]
        linarith only [hmul, show γ * (w + w0) / (w ^ 2 * w0 ^ 2) * (w0 - w) = γ * (w + w0) * (w0 - w) / (w ^ 2 * w0 ^ 2) by ring]
    have hbd_R : ‖∫ z in z1..z2, ∫ w in wb..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
        (8192 * 2400 * 350 : ℝ) * (W * Z / X) * M0 := by
      by_cases h2 : w2 ≤ w0 + dw
      · have hwb_eq : wb = w2 := by dsimp [wb]; rw [min_eq_left h2, max_eq_right hw12]
        rw [hwb_eq]; simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero, norm_zero]; positivity
      · push Not at h2
        have hwb_ge_w0 : w0 + dw ≤ wb := le_trans (le_min h2.le le_rfl) (le_max_right _ _)
        refine hstrip_apply wb w2 hwb_ge hwb_le le_rfl (Or.inl fun w hw => ?_)
        have hwp := hw_pos w ⟨hwb_ge.trans hw.1, hw.2⟩
        have hw_hi : w ≤ 16 * W := hw.2.trans hw2
        have hw_ge_w0 : w0 ≤ w := by linarith only [hw.1, hwb_ge_w0, hdw]
        have h1' : -α = γ / w0 ^ 2 := by rw [hw0_sq]; field_simp [hγ.ne', (by linarith only [hα] : -α ≠ 0)]
        have hfactor : Psi' w = γ * (w + w0) * (w - w0) / (w ^ 2 * w0 ^ 2) := by
          dsimp [Psi']; rw [sub_eq_add_neg, h1']; field_simp [hwp.ne', hw0_pos.ne']; ring
        rw [hfactor]
        have hfrac : X * Z / (8192 * W ^ 2) ≤ γ * (w + w0) / (w ^ 2 * w0 ^ 2) := by
          have ha1 : 1 / w ^ 3 ≤ (w + w0) / (w ^ 2 * w0 ^ 2) := by
            rw [div_le_div_iff₀ (pow_pos hwp 3) (mul_pos (pow_pos hwp 2) (pow_pos hw0_pos 2))]
            have hsq : w0 ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hw0_pos.le hw_ge_w0 2
            have h1 : w ^ 2 * w0 ^ 2 ≤ w ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg w)
            have h2 : 0 ≤ w0 * w ^ 3 := by positivity
            linarith only [h1, h2, show (w + w0) * w ^ 3 = w ^ 2 * w ^ 2 + w0 * w ^ 3 by ring]
          have ha2 : γ / (16 * W) ^ 3 ≤ γ / w ^ 3 :=
            div_le_div_of_nonneg_left hγ.le (pow_pos hwp 3) (pow_le_pow_left₀ hwp.le hw_hi 3)
          have ha3 : X * Z / (8192 * W ^ 2) ≤ γ / (16 * W) ^ 3 := by
            have heq : γ / (16 * W) ^ 3 = X * Z / (4096 * W ^ 2) := by dsimp [X]; field_simp [hW.ne', hZ.ne']; ring
            rw [heq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hW])
          have ha4 : γ / w ^ 3 ≤ γ * (w + w0) / (w ^ 2 * w0 ^ 2) := by
            have := mul_le_mul_of_nonneg_left ha1 hγ.le
            linarith only [this, show γ * (1 / w ^ 3) = γ / w ^ 3 by ring,
              show γ * ((w + w0) / (w ^ 2 * w0 ^ 2)) = γ * (w + w0) / (w ^ 2 * w0 ^ 2) by ring]
          linarith only [ha2, ha3, ha4]
        have hdw_le : dw ≤ w - w0 := by linarith only [hw.1, hwb_ge_w0]
        have hmul := mul_le_mul hfrac hdw_le hdw.le (by positivity)
        dsimp [μ]
        linarith only [hmul, show γ * (w + w0) / (w ^ 2 * w0 ^ 2) * (w - w0) = γ * (w + w0) * (w - w0) / (w ^ 2 * w0 ^ 2) by ring]
    have hbd_M : ‖∫ z in z1..z2, ∫ w in wa..wb, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
        (9600 : ℝ) * (W * Z / X) * M0 := by
      have hGc_mid : ContinuousOn (Function.uncurry (fun w z =>
          B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))) (Set.Icc wa wb ×ˢ Set.Icc z1 z2) :=
        hGc.mono (Set.prod_mono (Set.Icc_subset_Icc hwa_ge hwb_le) Subset.rfl)
      rw [intervalIntegral_swap_of_continuousOn hwab hz12 hGc_mid]
      have hpt : ∀ w ∈ Set.Icc wa wb,
          ‖∫ z in z1..z2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
            4800 * (Z / Real.sqrt X) * M0 := by
        intro w hw
        have hwm : w ∈ Set.Icc w1 w2 := ⟨hwa_ge.trans hw.1, hw.2.trans hwb_le⟩
        have hosc := osc_z_kernel_bound (β := β) hz12 hZ hz1 hz2 hcP (hP_lo w hwm) hlam hM0 (by positivity)
          (fun z hz => hBz w hwm z hz) (hBz_c w hwm) (fun z hz => hB_bd w hwm z hz) (fun z hz => hBz_bd w hwm z hz)
        rw [hDz_eq, div_mul_cancel₀ _ hZ.ne'] at hosc
        linarith only [hosc, show 2400 * (Z / Real.sqrt X) * (M0 + M0) = 4800 * (Z / Real.sqrt X) * M0 by ring]
      calc ‖∫ w in wa..wb, ∫ z in z1..z2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖
          ≤ ∫ w in wa..wb, ‖∫ z in z1..z2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hwab
        _ ≤ ∫ _w in wa..wb, 4800 * (Z / Real.sqrt X) * M0 :=
            intervalIntegral.integral_mono_on hwab
              ((continuousOn_intervalIntegral_left hz12 hGc_mid).norm.intervalIntegrable_of_Icc hwab)
              intervalIntegrable_const hpt
        _ = (wb - wa) * (4800 * (Z / Real.sqrt X) * M0) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (2 * dw) * (4800 * (Z / Real.sqrt X) * M0) := mul_le_mul_of_nonneg_right hmid_len (by positivity)
        _ = 9600 * (W * Z / X) * M0 := by
            dsimp [dw]
            field_simp [(Real.sqrt_pos.mpr hX_pos).ne', hX_pos.ne']
            rw [Real.sq_sqrt hX_pos.le]; ring
    rw [hsplit_outer]
    have htri1 := norm_add_le
      ((∫ z in z1..z2, ∫ w in w1..wa, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)) +
       (∫ z in z1..z2, ∫ w in wa..wb, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)))
      (∫ z in z1..z2, ∫ w in wb..w2, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))
    have htri2 := norm_add_le
      (∫ z in z1..z2, ∫ w in w1..wa, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))
      (∫ z in z1..z2, ∫ w in wa..wb, B w z * Complex.exp (((Psi w / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I))
    have hnn : 0 ≤ (W * Z / X) * M0 := by positivity
    dsimp only [Psi, X] at htri1 htri2 hbd_L hbd_M hbd_R hnn ⊢
    linarith only [htri1, htri2, hbd_L, hbd_M, hbd_R, hnn]

/-! ### Section 3: `(x, q) = (w z, z²)` change-of-variables wrapper -/

private lemma integral_comp_sq_complex {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz12 : z1 ≤ z2)
    {J : ℝ → ℂ} (hJc : ContinuousOn J (Set.Icc (z1 ^ 2) (z2 ^ 2))) :
    ∫ q in (z1 ^ 2)..(z2 ^ 2), J q = ∫ z in z1..z2, (2 * z) • J (z ^ 2) := by
  have hreal : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc (z1 ^ 2) (z2 ^ 2)) →
      ∫ q in (z1 ^ 2)..(z2 ^ 2), g q = ∫ z in z1..z2, (2 * z) * g (z ^ 2) := by
    intro g hgc
    have hsub : (fun z : ℝ => z ^ 2) '' Set.uIcc z1 z2 ⊆ Set.Icc (z1 ^ 2) (z2 ^ 2) := by
      rw [Set.uIcc_of_le hz12]; rintro _ ⟨z, hz, rfl⟩
      exact ⟨pow_le_pow_left₀ hz1 hz.1 2, pow_le_pow_left₀ (hz1.trans hz.1) hz.2 2⟩
    have h := intervalIntegral.integral_comp_mul_deriv' (f := fun z : ℝ => z ^ 2) (f' := fun z : ℝ => 2 * z)
      (g := g) (a := z1) (b := z2) (fun z _ => by simpa using hasDerivAt_pow 2 z)
      (by fun_prop : ContinuousOn (fun z : ℝ => 2 * z) (Set.uIcc z1 z2)) (hgc.mono hsub)
    simpa [mul_comm] using h.symm
  have hJ_int : IntervalIntegrable J volume (z1 ^ 2) (z2 ^ 2) :=
    hJc.intervalIntegrable_of_Icc (pow_le_pow_left₀ hz1 hz12 2)
  have hJ2_c : ContinuousOn (fun z : ℝ => (2 * z) • J (z ^ 2)) (Set.Icc z1 z2) := by
    have hcomp : ContinuousOn (fun z : ℝ => J (z ^ 2)) (Set.Icc z1 z2) :=
      hJc.comp (continuous_pow 2).continuousOn fun z hz =>
        ⟨pow_le_pow_left₀ hz1 hz.1 2, pow_le_pow_left₀ (hz1.trans hz.1) hz.2 2⟩
    exact (continuous_const.mul continuous_id).continuousOn.smul hcomp
  have hJ2_int : IntervalIntegrable (fun z : ℝ => (2 * z) • J (z ^ 2)) volume z1 z2 :=
    hJ2_c.intervalIntegrable_of_Icc hz12
  apply Complex.ext
  · change Complex.reCLM (∫ q in (z1 ^ 2)..(z2 ^ 2), J q) = Complex.reCLM (∫ z in z1..z2, (2 * z) • J (z ^ 2))
    rw [← Complex.reCLM.intervalIntegral_comp_comm hJ_int, ← Complex.reCLM.intervalIntegral_comp_comm hJ2_int]
    simpa using hreal (fun q => (J q).re) (Complex.continuous_re.comp_continuousOn hJc)
  · change Complex.imCLM (∫ q in (z1 ^ 2)..(z2 ^ 2), J q) = Complex.imCLM (∫ z in z1..z2, (2 * z) • J (z ^ 2))
    rw [← Complex.imCLM.intervalIntegral_comp_comm hJ_int, ← Complex.imCLM.intervalIntegral_comp_comm hJ2_int]
    simpa using hreal (fun q => (J q).im) (Complex.continuous_im.comp_continuousOn hJc)

/-- Full 2D oscillatory bound in original `(x, q)` variables for
`∫_{q1}^{q2} ∫_{x1}^{x2} (1/q) * F(x, q) * exp(i(γ/x - α x/q - β q)) dx dq` when `α < 0`, `γ ≥ 0`. -/
theorem osc_2d_hyperbola_xq_bound
    {x1 x2 q1 q2 M Q γ α β M0 : ℝ}
    (hx12 : x1 ≤ x2) (hq12 : q1 ≤ q2) (hM : 0 < M) (hQ : 0 < Q)
    (hx1 : M / 4 ≤ x1) (hx2 : x2 ≤ 4 * M) (hq1 : Q / 4 ≤ q1) (hq2 : q2 ≤ 4 * Q)
    (hγ : 0 ≤ γ) (hα : α < 0) (hM0 : 0 ≤ M0)
    {F Fx Fq Fxx Fxq : ℝ → ℝ → ℂ}
    (hsupp : ∀ x q : ℝ, (x ∉ Set.Icc x1 x2 ∨ q ∉ Set.Icc q1 q2) → F x q = 0)
    (hF_cont : Continuous (Function.uncurry F))
    (hFx_cont : Continuous (Function.uncurry Fx))
    (hFq_cont : Continuous (Function.uncurry Fq))
    (hFxx_cont : Continuous (Function.uncurry Fxx))
    (hFxq_cont : Continuous (Function.uncurry Fxq))
    (hFx : ∀ x q : ℝ, HasDerivAt (fun t => F t q) (Fx x q) x)
    (hFq : ∀ x q : ℝ, HasDerivAt (fun s => F x s) (Fq x q) q)
    (hFxx : ∀ x q : ℝ, HasDerivAt (fun t => Fx t q) (Fxx x q) x)
    (hFxq : ∀ x q : ℝ, HasDerivAt (fun s => Fx x s) (Fxq x q) q)
    (hF_bd : ∀ x q : ℝ, ‖F x q‖ ≤ M0)
    (hFx_bd : ∀ x q : ℝ, ‖Fx x q‖ ≤ M0 / M)
    (hFq_bd : ∀ x q : ℝ, ‖Fq x q‖ ≤ M0 / Q)
    (hFxx_bd : ∀ x q : ℝ, ‖Fxx x q‖ ≤ M0 / M ^ 2)
    (hFxq_bd : ∀ x q : ℝ, ‖Fxq x q‖ ≤ M0 / (M * Q)) :
    ‖∫ q in q1..q2, ∫ x in x1..x2,
      ((q⁻¹ : ℝ) : ℂ) * F x q * Complex.exp (((γ / x - α * x / q - β * q : ℝ) : ℂ) * Complex.I)‖ ≤
      (10 ^ 13 : ℝ) * (M / (1 + γ / M)) * M0 := by
  have hx_pos : ∀ x ∈ Set.Icc x1 x2, 0 < x := fun x hx => by linarith only [hx.1, hx1, hM]
  have hq_pos : ∀ q ∈ Set.Icc q1 q2, 0 < q := fun q hq => by linarith only [hq.1, hq1, hQ]
  have hq1_pos : 0 < q1 := by linarith only [hq1, hQ]
  have hq2_pos : 0 < q2 := lt_of_lt_of_le hq1_pos hq12
  let K : ℝ → ℝ → ℂ := fun x q =>
    ((q⁻¹ : ℝ) : ℂ) * F x q * Complex.exp (((γ / x - α * x / q - β * q : ℝ) : ℂ) * Complex.I)
  have hKc : ContinuousOn (Function.uncurry K) (Set.Icc x1 x2 ×ˢ Set.Icc q1 q2) := by
    let S : Set (ℝ × ℝ) := Set.Icc x1 x2 ×ˢ Set.Icc q1 q2
    have hne1 : ∀ p ∈ S, p.1 ≠ 0 := fun p hp => (hx_pos p.1 hp.1).ne'
    have hne2 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => (hq_pos p.2 hp.2).ne'
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ((p.2⁻¹ : ℝ) : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn (continuous_snd.continuousOn.inv₀ hne2)
    have harg : ContinuousOn (fun p : ℝ × ℝ => γ / p.1 - α * p.1 / p.2 - β * p.2) S :=
      ((continuousOn_const.div continuous_fst.continuousOn hne1).fun_sub
        ((continuous_const.mul continuous_fst).continuousOn.div continuous_snd.continuousOn hne2)).fun_sub
        (continuous_const.mul continuous_snd).continuousOn
    exact (h1.fun_mul hF_cont.continuousOn).fun_mul
      (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).fun_mul continuousOn_const))
  by_cases hX_small : γ / M < 16
  · have hpt : ∀ q ∈ Set.Icc q1 q2,
        ‖∫ x in x1..x2, K x q‖ ≤ (4 / Q) * (4 * M * M0) := by
      intro q hq
      have hqp := hq_pos q hq
      have hc : ContinuousOn (fun x => K x q) (Set.Icc x1 x2) := by
        have hFq : ContinuousOn (fun x => F x q) (Set.Icc x1 x2) :=
          (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        have harg : ContinuousOn (fun x => γ / x - α * x / q - β * q) (Set.Icc x1 x2) :=
          ((continuousOn_const.div continuous_id.continuousOn fun x hx => (hx_pos x hx).ne').sub
            ((continuous_const.mul continuous_id).div_const q).continuousOn).sub continuousOn_const
        exact (continuousOn_const.mul hFq).mul
          (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).mul continuousOn_const))
      calc ‖∫ x in x1..x2, K x q‖
          ≤ ∫ x in x1..x2, ‖K x q‖ := intervalIntegral.norm_integral_le_integral_norm hx12
        _ ≤ ∫ _x in x1..x2, (4 / Q) * M0 := by
            refine intervalIntegral.integral_mono_on hx12 (hc.norm.intervalIntegrable_of_Icc hx12)
              intervalIntegrable_const fun x _ => ?_
            dsimp [K]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqp),
              Complex.norm_exp_ofReal_mul_I, mul_one]
            have hqi : q⁻¹ ≤ 4 / Q := by
              rw [show (4 : ℝ) / Q = (Q / 4)⁻¹ by field_simp [hQ.ne']]
              exact inv_anti₀ (by positivity) (hq1.trans hq.1)
            exact mul_le_mul hqi (hF_bd x q) (norm_nonneg _) (by positivity)
        _ = (x2 - x1) * ((4 / Q) * M0) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (4 * M) * ((4 / Q) * M0) := mul_le_mul_of_nonneg_right (by linarith only [hx1, hx2, hM]) (by positivity)
        _ = (4 / Q) * (4 * M * M0) := by ring
    calc ‖∫ q in q1..q2, ∫ x in x1..x2, K x q‖
        ≤ ∫ q in q1..q2, ‖∫ x in x1..x2, K x q‖ := intervalIntegral.norm_integral_le_integral_norm hq12
      _ ≤ ∫ _q in q1..q2, (4 / Q) * (4 * M * M0) :=
          intervalIntegral.integral_mono_on hq12
            ((continuousOn_intervalIntegral_right hx12 hKc).norm.intervalIntegrable_of_Icc hq12)
            intervalIntegrable_const hpt
      _ = (q2 - q1) * ((4 / Q) * (4 * M * M0)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (4 * Q) * ((4 / Q) * (4 * M * M0)) := mul_le_mul_of_nonneg_right (by linarith only [hq1, hq2, hQ]) (by positivity)
      _ = 64 * M * M0 := by field_simp [hQ.ne']; ring
      _ ≤ (10 ^ 13 : ℝ) * (M / (1 + γ / M)) * M0 := by
          have hden : 1 + γ / M ≤ 17 := by linarith only [hX_small]
          have h1 : M / 17 ≤ M / (1 + γ / M) := div_le_div_of_nonneg_left hM.le (by positivity) hden
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 13)) hM0
          have hnn : 0 ≤ M * M0 := by positivity
          linarith only [h2, hnn, show (10 ^ 13 : ℝ) * (M / 17) * M0 = ((10 ^ 13 : ℝ) / 17) * (M * M0) by ring]
  · push Not at hX_small
    have hγ_pos : 0 < γ := by
      by_contra h; push Not at h
      have h0 : γ = 0 := le_antisymm h hγ
      rw [h0, zero_div] at hX_small; linarith only [hX_small]
    let Z : ℝ := Real.sqrt Q
    let W : ℝ := M / Z
    have hZ : 0 < Z := Real.sqrt_pos.mpr hQ
    have hW : 0 < W := div_pos hM hZ
    have hWZ : W * Z = M := div_mul_cancel₀ M hZ.ne'
    let z1 : ℝ := Real.sqrt q1
    let z2 : ℝ := Real.sqrt q2
    have hz1_pos : 0 < z1 := Real.sqrt_pos.mpr hq1_pos
    have hz2_pos : 0 < z2 := Real.sqrt_pos.mpr hq2_pos
    have hz12 : z1 ≤ z2 := Real.sqrt_le_sqrt hq12
    have hz_lo_half : Z / 2 ≤ z1 := by
      have h1 : Real.sqrt (Q / 4) = Z / 2 := by
        rw [Real.sqrt_div hQ.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact h1.symm.trans_le (Real.sqrt_le_sqrt hq1)
    have hz_hi_two : z2 ≤ 2 * Z := by
      have h1 : Real.sqrt (4 * Q) = 2 * Z := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact (Real.sqrt_le_sqrt hq2).trans_eq h1
    have hz1 : Z / 4 ≤ z1 := by linarith only [hz_lo_half, hZ]
    have hz2 : z2 ≤ 4 * Z := by linarith only [hz_hi_two, hZ]
    let w1 : ℝ := x1 / z2
    let w2 : ℝ := x2 / z1
    have hw12 : w1 ≤ w2 := by
      have h1 : x1 / z2 ≤ x2 / z2 := div_le_div_of_nonneg_right hx12 hz2_pos.le
      have h2 : x2 / z2 ≤ x2 / z1 := div_le_div_of_nonneg_left (by linarith only [hx1, hx12, hM]) hz1_pos hz12
      exact h1.trans h2
    have hw1 : W / 16 ≤ w1 := by
      dsimp [w1, W]
      have h1 : (M / 4) / (2 * Z) ≤ x1 / z2 :=
        div_le_div₀ (by linarith only [hx1, hM]) hx1 hz2_pos hz_hi_two
      have h2 : (M / 4) / (2 * Z) = M / Z / 8 := by field_simp [hZ.ne']; ring
      linarith only [h1, h2, hW]
    have hw2 : w2 ≤ 16 * W := by
      dsimp [w2, W]
      have h1 : x2 / z1 ≤ (4 * M) / (Z / 2) :=
        div_le_div₀ (by positivity) hx2 (by positivity) hz_lo_half
      have h2 : (4 * M) / (Z / 2) = 8 * (M / Z) := by field_simp [hZ.ne']; ring
      linarith only [h1, h2, hW]
    let B : ℝ → ℝ → ℂ := fun w z => 2 * F (w * z) (z ^ 2)
    have hcov :
        (∫ q in q1..q2, ∫ x in x1..x2, K x q) =
        ∫ z in z1..z2, ∫ w in w1..w2,
          B w z * Complex.exp ((((γ / w - α * w) / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I) := by
      let J : ℝ → ℂ := fun q => ∫ x in x1..x2, K x q
      have hJc : ContinuousOn J (Set.Icc q1 q2) := continuousOn_intervalIntegral_right hx12 hKc
      have hq1_sq : z1 ^ 2 = q1 := Real.sq_sqrt hq1_pos.le
      have hq2_sq : z2 ^ 2 = q2 := Real.sq_sqrt hq2_pos.le
      have hsub_q : ∫ q in q1..q2, J q = ∫ z in z1..z2, (2 * z) • J (z ^ 2) := by
        rw [← hq1_sq, ← hq2_sq]
        exact integral_comp_sq_complex hz1_pos.le hz12 (by rwa [hq1_sq, hq2_sq])
      rw [hsub_q]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hz12] at hz
      have hzp : 0 < z := lt_of_lt_of_le hz1_pos hz.1
      dsimp only [J]
      have hmul_x : ∫ x in x1..x2, K x (z ^ 2) =
          z • ∫ w in (x1 / z)..(x2 / z), K (z * w) (z ^ 2) := by
        have h := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => K x (z ^ 2))
          (a := x1 / z) (b := x2 / z) hzp.ne'
        rw [mul_div_cancel₀ _ hzp.ne', mul_div_cancel₀ _ hzp.ne'] at h
        have h2 := congrArg (z • ·) h.symm
        rwa [smul_smul, mul_inv_cancel₀ hzp.ne', one_smul] at h2
      rw [hmul_x, smul_smul, ← intervalIntegral.integral_smul]
      have hw1_le : w1 ≤ x1 / z := div_le_div_of_nonneg_left (by linarith only [hx1, hM]) hzp hz.2
      have hw2_ge : x2 / z ≤ w2 := div_le_div_of_nonneg_left (by linarith only [hx1, hx12, hM]) hz1_pos hz.1
      have hx12_div : x1 / z ≤ x2 / z := div_le_div_of_nonneg_right hx12 hzp.le
      let g : ℝ → ℂ := fun w => B w z * Complex.exp ((((γ / w - α * w) / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)
      have hg_eq : ∀ w ∈ Set.Icc w1 w2, (2 * z * z) • K (z * w) (z ^ 2) = g w := by
        intro w hw
        have hwp : 0 < w := by linarith only [hw.1, hw1, hW]
        dsimp only [g, B, K]
        rw [Complex.real_smul]
        have hcoef : (((2 * z * z : ℝ) : ℂ) * (((z ^ 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ) := by
          rw [← Complex.ofReal_mul]; norm_cast; field_simp [hzp.ne']
        have harg : γ / (z * w) - α * (z * w) / z ^ 2 - β * z ^ 2 = (γ / w - α * w) / z - β * z ^ 2 := by
          field_simp [hzp.ne', hwp.ne']
        rw [harg, mul_comm z w, ← mul_assoc, ← mul_assoc, hcoef]
      have hcongr1 : ∫ w in (x1 / z)..(x2 / z), (2 * z * z) • K (z * w) (z ^ 2) =
          ∫ w in (x1 / z)..(x2 / z), g w :=
        intervalIntegral.integral_congr fun w hw => by
          rw [Set.uIcc_of_le hx12_div] at hw
          exact hg_eq w ⟨hw1_le.trans hw.1, hw.2.trans hw2_ge⟩
      rw [hcongr1]
      have hgc : ContinuousOn g (Set.Icc w1 w2) := by
        have hne : ∀ w ∈ Set.Icc w1 w2, w ≠ 0 := fun w hw => (by linarith only [hw.1, hw1, hW] : w ≠ 0)
        have harg : ContinuousOn (fun w : ℝ => (γ / w - α * w) / z - β * z ^ 2) (Set.Icc w1 w2) :=
          (((continuousOn_const.div continuous_id.continuousOn hne).fun_sub
            (continuous_const.mul continuous_id).continuousOn).div_const z).fun_sub continuousOn_const
        have hBc : ContinuousOn (fun w : ℝ => B w z) (Set.Icc w1 w2) :=
          continuousOn_const.fun_mul ((hF_cont.comp ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn)
        exact hBc.fun_mul (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn harg).fun_mul continuousOn_const))
      have hleft_zero : ∫ w in w1..(x1 / z), g w = 0 := by
        rw [intervalIntegral.integral_of_le hw1_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
        have hlt : w * z < x1 := (lt_div_iff₀ hzp).mp hw.2
        have hnot : w * z ∉ Set.Icc x1 x2 := fun hc => not_lt_of_ge hc.1 hlt
        simp [g, B, hsupp (w * z) (z ^ 2) (Or.inl hnot)]
      have hright_zero : ∫ w in (x2 / z)..w2, g w = 0 := by
        rw [intervalIntegral.integral_of_le hw2_ge]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
        have hgt : x2 < w * z := (div_lt_iff₀ hzp).mp hw.1
        have hnot : w * z ∉ Set.Icc x1 x2 := fun hc => not_lt_of_ge hc.2 hgt
        simp [g, B, hsupp (w * z) (z ^ 2) (Or.inl hnot)]
      have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hgc.mono (Set.Icc_subset_Icc le_rfl (hx12_div.trans hw2_ge))).intervalIntegrable_of_Icc hw1_le)
        ((hgc.mono (Set.Icc_subset_Icc hw1_le hw2_ge)).intervalIntegrable_of_Icc hx12_div)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hgc.mono (Set.Icc_subset_Icc le_rfl hw2_ge)).intervalIntegrable_of_Icc (hw1_le.trans hx12_div))
        ((hgc.mono (Set.Icc_subset_Icc (hw1_le.trans hx12_div) le_rfl)).intervalIntegrable_of_Icc hw2_ge)
      rw [hleft_zero, zero_add] at ha1
      rw [← ha1, hright_zero, add_zero] at ha2
      exact ha2
    change ‖∫ q in q1..q2, ∫ x in x1..x2, K x q‖ ≤ _
    rw [hcov]
    let Bw : ℝ → ℝ → ℂ := fun w z => 2 * (z : ℂ) * Fx (w * z) (z ^ 2)
    let Bz : ℝ → ℝ → ℂ := fun w z => 2 * (w : ℂ) * Fx (w * z) (z ^ 2) + 4 * (z : ℂ) * Fq (w * z) (z ^ 2)
    let Bwz : ℝ → ℝ → ℂ := fun w z =>
      2 * Fx (w * z) (z ^ 2) + 2 * (w : ℂ) * (z : ℂ) * Fxx (w * z) (z ^ 2) + 4 * (z : ℂ) ^ 2 * Fxq (w * z) (z ^ 2)
    have hBw_d : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun x => B x z) (Bw w z) w := fun w _ z _ => by
      have h1 : HasDerivAt (fun x : ℝ => x * z) z w := by simpa using (hasDerivAt_id' w).mul_const z
      have h2 := ((hFx (w * z) (z ^ 2)).scomp w h1).const_mul (2 : ℂ)
      simpa only [Function.comp_def, Complex.real_smul, Bw, ← mul_assoc] using h2
    have hBz_d : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => B w y) (Bz w z) z := fun w _ z _ => by
      have hp : HasDerivAt (fun y : ℝ => w * y) w z := by simpa using (hasDerivAt_id' z).const_mul w
      have hq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have hcomp := (hasDerivAt_comp_pair hFx_cont hFx hFq hp hq).const_mul (2 : ℂ)
      exact hcomp.congr_deriv (by dsimp [Bz]; push_cast; ring)
    have hBwz_d : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, HasDerivAt (fun y => Bw w y) (Bwz w z) z := fun w _ z _ => by
      have hp : HasDerivAt (fun y : ℝ => w * y) w z := by simpa using (hasDerivAt_id' z).const_mul w
      have hq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have hcomp := hasDerivAt_comp_pair hFxx_cont hFxx hFxq hp hq
      have hlin : HasDerivAt (fun y : ℝ => (2 : ℂ) * (y : ℂ)) (2 : ℂ) z := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (2 : ℂ)
      exact (hlin.mul hcomp).congr_deriv (by dsimp [Bwz]; push_cast; ring)
    have hB_c : ContinuousOn (Function.uncurry B) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
      (continuous_const.mul (hF_cont.comp ((continuous_fst.mul continuous_snd).prodMk (continuous_snd.pow 2)))).continuousOn
    have hBw_c : ContinuousOn (Function.uncurry Bw) (Set.Icc w1 w2 ×ˢ Set.Icc z1 z2) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (hFx_cont.comp ((continuous_fst.mul continuous_snd).prodMk (continuous_snd.pow 2)))).continuousOn
    have hBz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Bz w y) (Set.Icc z1 z2) := fun w _ =>
      ((continuous_const.mul (hFx_cont.comp ((continuous_const.mul continuous_id).prodMk (continuous_id.pow 2)))).add
        ((continuous_const.mul Complex.continuous_ofReal).mul
          (hFq_cont.comp ((continuous_const.mul continuous_id).prodMk (continuous_id.pow 2))))).continuousOn
    have hBwz_c : ∀ w ∈ Set.Icc w1 w2, ContinuousOn (fun y => Bwz w y) (Set.Icc z1 z2) := fun w _ =>
      (((continuous_const.mul (hFx_cont.comp ((continuous_const.mul continuous_id).prodMk (continuous_id.pow 2)))).add
        ((continuous_const.mul Complex.continuous_ofReal).mul
          (hFxx_cont.comp ((continuous_const.mul continuous_id).prodMk (continuous_id.pow 2))))).add
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul
          (hFxq_cont.comp ((continuous_const.mul continuous_id).prodMk (continuous_id.pow 2))))).continuousOn
    have hB_b : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖B w z‖ ≤ 200 * M0 := fun w _ z _ => by
      dsimp [B]; rw [norm_mul, Complex.norm_ofNat]
      have h1 := hF_bd (w * z) (z ^ 2); linarith only [h1, hM0]
    have hBw_b : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bw w z‖ ≤ (200 * M0) / W := fun w _ z hz => by
      have hzp : 0 < z := lt_of_lt_of_le hz1_pos hz.1
      dsimp [Bw]; rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzp]
      have h1 : 2 * z * ‖Fx (w * z) (z ^ 2)‖ ≤ 2 * (4 * Z) * (M0 / M) :=
        mul_le_mul (by linarith only [hz.2, hz2]) (hFx_bd _ _) (norm_nonneg _) (by positivity)
      have h2 : 2 * (4 * Z) * (M0 / M) = 8 * M0 / W := by rw [← hWZ]; field_simp [hW.ne', hZ.ne']; ring
      have h3 : 8 * M0 / W ≤ 200 * M0 / W := div_le_div_of_nonneg_right (by linarith only [hM0]) hW.le
      linarith only [h1, h2, h3]
    have hBz_b : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bz w z‖ ≤ (200 * M0) / Z := fun w hw z hz => by
      have hwp : 0 < w := by linarith only [hw.1, hw1, hW]
      have hzp : 0 < z := lt_of_lt_of_le hz1_pos hz.1
      dsimp [Bz]
      have htri := norm_add_le (2 * (w : ℂ) * Fx (w * z) (z ^ 2)) (4 * (z : ℂ) * Fq (w * z) (z ^ 2))
      have ht1 : ‖2 * (w : ℂ) * Fx (w * z) (z ^ 2)‖ ≤ 32 * M0 / Z := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwp]
        have h1 : 2 * w * ‖Fx (w * z) (z ^ 2)‖ ≤ 2 * (16 * W) * (M0 / M) :=
          mul_le_mul (by linarith only [hw.2, hw2]) (hFx_bd _ _) (norm_nonneg _) (by positivity)
        have h2 : 2 * (16 * W) * (M0 / M) = 32 * M0 / Z := by rw [← hWZ]; field_simp [hW.ne', hZ.ne']; ring
        linarith only [h1, h2]
      have ht2 : ‖4 * (z : ℂ) * Fq (w * z) (z ^ 2)‖ ≤ 16 * M0 / Z := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzp]
        have h1 : 4 * z * ‖Fq (w * z) (z ^ 2)‖ ≤ 4 * (4 * Z) * (M0 / Q) :=
          mul_le_mul (by linarith only [hz.2, hz2]) (hFq_bd _ _) (norm_nonneg _) (by positivity)
        have h2 : 4 * (4 * Z) * (M0 / Q) = 16 * M0 / Z := by
          have hZ2 : Z ^ 2 = Q := Real.sq_sqrt hQ.le
          rw [← hZ2]; field_simp [hZ.ne']; ring
        linarith only [h1, h2]
      have hnn : 0 ≤ M0 / Z := by positivity
      linarith only [htri, ht1, ht2, hnn,
        show 32 * M0 / Z = 32 * (M0 / Z) by ring,
        show 16 * M0 / Z = 16 * (M0 / Z) by ring,
        show 200 * M0 / Z = 200 * (M0 / Z) by ring]
    have hBwz_b : ∀ w ∈ Set.Icc w1 w2, ∀ z ∈ Set.Icc z1 z2, ‖Bwz w z‖ ≤ (200 * M0) / (W * Z) := fun w hw z hz => by
      have hwp : 0 < w := by linarith only [hw.1, hw1, hW]
      have hzp : 0 < z := lt_of_lt_of_le hz1_pos hz.1
      dsimp [Bwz]
      have htri1 := norm_add_le
        (2 * Fx (w * z) (z ^ 2) + 2 * (w : ℂ) * (z : ℂ) * Fxx (w * z) (z ^ 2))
        (4 * (z : ℂ) ^ 2 * Fxq (w * z) (z ^ 2))
      have htri2 := norm_add_le (2 * Fx (w * z) (z ^ 2)) (2 * (w : ℂ) * (z : ℂ) * Fxx (w * z) (z ^ 2))
      have ht1 : ‖2 * Fx (w * z) (z ^ 2)‖ ≤ 2 * M0 / M := by
        rw [norm_mul, Complex.norm_ofNat]; have h1 := hFx_bd (w * z) (z ^ 2); linarith only [h1, show 2 * (M0 / M) = 2 * M0 / M by ring]
      have ht2 : ‖2 * (w : ℂ) * (z : ℂ) * Fxx (w * z) (z ^ 2)‖ ≤ 128 * M0 / M := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hwp, abs_of_pos hzp]
        have h1 : 2 * w * z ≤ 128 * M := by
          have := mul_le_mul (hw.2.trans hw2) (hz.2.trans hz2) hzp.le (by positivity)
          rw [show 16 * W * (4 * Z) = 64 * (W * Z) by ring, hWZ] at this
          linarith only [this]
        have h2 := mul_le_mul h1 (hFxx_bd (w * z) (z ^ 2)) (norm_nonneg _) (by positivity)
        have h3 : 128 * M * (M0 / M ^ 2) = 128 * M0 / M := by field_simp [hM.ne']
        linarith only [h2, h3]
      have ht3 : ‖4 * (z : ℂ) ^ 2 * Fxq (w * z) (z ^ 2)‖ ≤ 64 * M0 / M := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzp]
        have h1 : 4 * z ^ 2 ≤ 64 * Q := by
          have := pow_le_pow_left₀ hzp.le (hz.2.trans hz2) 2
          have hZ2 : Z ^ 2 = Q := Real.sq_sqrt hQ.le
          rw [mul_pow, hZ2] at this; linarith only [this]
        have h2 := mul_le_mul h1 (hFxq_bd (w * z) (z ^ 2)) (norm_nonneg _) (by positivity)
        have h3 : 64 * Q * (M0 / (M * Q)) = 64 * M0 / M := by field_simp [hM.ne', hQ.ne']
        linarith only [h2, h3]
      rw [hWZ]
      have hnn : 0 ≤ M0 / M := by positivity
      linarith only [htri1, htri2, ht1, ht2, ht3, hnn,
        show 2 * M0 / M = 2 * (M0 / M) by ring,
        show 128 * M0 / M = 128 * (M0 / M) by ring,
        show 64 * M0 / M = 64 * (M0 / M) by ring,
        show 200 * M0 / M = 200 * (M0 / M) by ring]
    have hX_wz : 16 ≤ γ / (W * Z) := by rw [hWZ]; exact hX_small
    have hres := osc_2d_hyperbola_wz_bound (β := β) hw12 hz12 hW hZ hw1 hw2 hz1 hz2 hγ_pos hα hX_wz (by positivity : 0 ≤ 200 * M0)
      hB_c hBw_c hBw_d hBz_d hBwz_d hBz_c hBwz_c hB_b hBw_b hBz_b hBwz_b
    rw [hWZ] at hres
    have hden : 1 + γ / M ≤ 2 * (γ / M) := by linarith only [hX_small]
    have hrat : M / (γ / M) ≤ 2 * (M / (1 + γ / M)) := by
      have h1 : M / (2 * (γ / M)) ≤ M / (1 + γ / M) := div_le_div_of_nonneg_left hM.le (by positivity) hden
      have h2 : M / (2 * (γ / M)) = (1 / 2) * (M / (γ / M)) := by field_simp [hM.ne', hγ_pos.ne']
      linarith only [h1, h2]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : ℝ) ≤ (2 * 10 ^ 10 : ℝ) * 200)) hM0
    have hnn : 0 ≤ (M / (1 + γ / M)) * M0 := by positivity
    linarith only [hres, h1, hnn,
      show (2 * 10 ^ 10 : ℝ) * (M / (γ / M)) * (200 * M0) = (2 * 10 ^ 10 : ℝ) * 200 * (M / (γ / M)) * M0 by ring,
      show (2 * 10 ^ 10 : ℝ) * 200 * (2 * (M / (1 + γ / M))) * M0 = (8 * 10 ^ 12 : ℝ) * ((M / (1 + γ / M)) * M0) by ring,
      show (10 ^ 13 : ℝ) * (M / (1 + γ / M)) * M0 = (10 ^ 13 : ℝ) * ((M / (1 + γ / M)) * M0) by ring]

end

end HeathBrown1979
