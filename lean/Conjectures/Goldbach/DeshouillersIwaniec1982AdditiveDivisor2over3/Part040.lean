import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part039
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23

section
namespace DiAdditiveResearch
open Complex MeasureTheory Set Erdos287.BesselSeries
noncomputable section

theorem sum_weighted_bessel_coeff {z d : ℂ} (hz : -(1/2:ℝ) ≤ z.re)
    {A : ℝ} (hA : 0 ≤ A) (f : ℕ → ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ ((n:ℝ)^2+1)*A) :
    ‖∑' n : ℕ, term d z n * f n‖ ≤ A * Real.exp (8*‖d‖) := by
  obtain ⟨hS,hb⟩ := bessel_quadratic_coeff hz d
  have hbase := hS.mul_left A
  have hdom (n : ℕ) : ‖term d z n * f n‖ ≤ A*(((n:ℝ)^2+1)*‖term d z n‖) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf n) (norm_nonneg _)).trans_eq (by ring)
  have hC := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hbase
  calc _ ≤ ∑' n : ℕ, ‖term d z n*f n‖ := norm_tsum_le_tsum_norm hC
       _ ≤ ∑' n : ℕ, A*(((n:ℝ)^2+1)*‖term d z n‖) := hC.tsum_le_tsum hdom hbase
       _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb hA



theorem summed_bessel_oscillation (d : ℂ) (v r : ℝ) (w w' w'' : ℝ → ℂ) {W : ℝ}
    (hw : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w' (w'' t) t) (hc : ContinuousOn w'' (Icc (1:ℝ) 8))
    (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W ∧ ‖w' t‖ ≤ W ∧ ‖w'' t‖ ≤ W)
    (ha : w 1 = 0 ∧ w' 1 = 0) (hb : w 8 = 0 ∧ w' 8 = 0) :
    let S := ∑' n : ℕ, term d ((r:ℂ)*Complex.I) n * powerOscIntegral w n v r
    (r ≠ 0 → ‖S‖ ≤ (7168*W/Real.sqrt |r|)*Real.exp (8*‖d‖)) ∧
    (0 < |v|+|r| → (2*|r| ≤ |v| ∨ 16*|v| ≤ |r|) →
      ‖S‖ ≤ (291312*W/(|v|+|r|)^2)*Real.exp (8*‖d‖)) := by
  have hpos : 0 ≤ W := (norm_nonneg _).trans (hW 1 (by constructor <;> norm_num)).1
  have hz : -(1/2:ℝ) ≤ ((r:ℂ)*Complex.I).re := by norm_num
  have hc' (n : ℕ) := bessel_coefficient_oscillation n v r w w' w'' hw hw' hc hW ha hb
  constructor
  · intro hr
    apply sum_weighted_bessel_coeff hz (by positivity)
    intro n
    exact ((hc' n).1 hr).trans_eq (by ring)
  · intro hf hsep
    apply sum_weighted_bessel_coeff hz (by positivity)
    intro n
    exact ((hc' n).2 hf hsep).trans_eq (by ring)

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open MeasureTheory Set Complex Erdos287.BesselSeries
noncomputable section

set_option maxHeartbeats 1000000 in
def branchSum (τ v r : ℝ) (w : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, term (((4*τ:ℝ):ℂ)^2) ((r:ℂ)*Complex.I) n * powerOscIntegral w n v r

set_option maxHeartbeats 1000000 in
theorem rescale_term (τ t : ℝ) (z : ℂ) (n : ℕ) :
    term ((((τ*t:ℝ):ℂ)/2)^2) z n =
      term (((4*τ:ℝ):ℂ)^2) z n * (seriesPower (2*n) t:ℂ) := by
  have hp : (seriesPower (2*n) t:ℂ) = (((t:ℂ)/8)^2)^n := by
    unfold seriesPower
    push_cast <;> rw [pow_mul]
  have h : (((τ*t:ℝ):ℂ)/2)^2 = (((4*τ:ℝ):ℂ)^2)*((t:ℂ)/8)^2 := by push_cast; ring
  unfold term
  rw [h,mul_pow,hp]
  ring

set_option maxHeartbeats 1000000 in
theorem integrate_bessel_branch (τ v r : ℝ) (w : ℝ → ℂ) {W : ℝ}
    (hw : ContinuousOn w (Icc (1:ℝ) 8)) (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W) :
    (∫ t in (1:ℝ)..8, w t*Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*Complex.I)*
      (∑' n : ℕ, term ((((τ*t:ℝ):ℂ)/2)^2) ((r:ℂ)*Complex.I) n)) = branchSum τ v r w := by
  let c (n : ℕ) := term (((4*τ:ℝ):ℂ)^2) ((r:ℂ)*Complex.I) n
  let E (t : ℝ) := Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*Complex.I)
  let F (n : ℕ) (t : ℝ) := c n*((w t*(seriesPower (2*n) t:ℂ))*E t)
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 1 (by norm_num))
  have hE : ContinuousOn E (Icc (1:ℝ) 8) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have h0 : t ≠ 0 := by linarith [ht.1]
    dsimp [E]; fun_prop (disch := assumption)
  have hf (n : ℕ) : IntegrableOn (F n) (Ioc (1:ℝ) 8) := by
    have hpc : Continuous (fun t : ℝ => (seriesPower (2*n) t:ℂ)) := by
      dsimp [seriesPower]; fun_prop
    exact ((continuousOn_const.mul ((hw.mul hpc.continuousOn).mul hE)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmaj (n : ℕ) : (∫ t in Ioc (1:ℝ) 8, ‖F n t‖) ≤ (7*W)*‖c n‖ := by
    calc _ ≤ ∫ _ in Ioc (1:ℝ) 8, ‖c n‖*W := by
              apply setIntegral_mono_on (hf n).norm (integrable_const _) measurableSet_Ioc
              intro t ht
              have ht' : t ∈ Icc (1:ℝ) 8 := ⟨ht.1.le,ht.2⟩
              have hP : ‖(seriesPower (2*n) t:ℂ)‖ ≤ 1 := by
                simpa only [Complex.norm_real,Real.norm_eq_abs] using (seriesPower_bounds (2*n) ht').1
              change ‖c n*((w t*(seriesPower (2*n) t:ℂ))*E t)‖ ≤ _
              simp only [norm_mul,E,Complex.norm_exp_ofReal_mul_I,mul_one]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              exact (mul_le_mul (hW t ht') hP (norm_nonneg _) hW0).trans_eq (mul_one W)
         _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul]; ring
  have hs : Summable (fun n => ‖c n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_term_le_exponential (z:=(r:ℂ)*Complex.I) (by norm_num) (((4*τ:ℝ):ℂ)^2))
    (Real.summable_pow_div_factorial _)
  have hsum := Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg (F n t))
    hmaj (hs.mul_left (7*W))
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 8)]
  calc _ = ∫ t in Ioc (1:ℝ) 8, ∑' n, F n t := by
            apply integral_congr_ae
            apply Filter.Eventually.of_forall
            intro t
            change w t * E t * (∑' n : ℕ, term ((((τ*t:ℝ):ℂ)/2)^2) ((r:ℂ)*Complex.I) n) = ∑' n : ℕ, F n t
            rw [← tsum_mul_left]
            apply tsum_congr
            intro n
            rw [rescale_term]
            dsimp [F,c,E]; ring
       _ = ∑' n, ∫ t in Ioc (1:ℝ) 8, F n t := (integral_tsum_of_summable_integral_norm hf hsum).symm
       _ = _ := by
            unfold branchSum
            apply tsum_congr
            intro n
            unfold F powerOscIntegral
            rw [integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 8)]

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open Complex Erdos287.BesselConnection Erdos287.BesselTransform Erdos287.BesselSeries
noncomputable section

/-- With x=s^6, the balanced positive-frequency blocks of (20) have
8τ < 1/4 for sufficiently large x. Here H is the dyadic h-frequency;
H ≤ M₁M₃/s⁴ and K M₃² ≤ 8 x H. -/
theorem balanced_physical_argument_small {s M₁ M₃ H K t : ℝ}
    (hs : 192*Real.pi < s) (h1 : 0 < M₁) (h3 : 0 < M₃)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hcut : s^4*H ≤ M₁*M₃)
    (hbal : K*M₃^2 ≤ 8*s^6*H)
    (ht : t ≤ 16*Real.pi*Real.sqrt (H*K)/M₁) : t < 1/4 := by
  have hs0 : 0 < s := by linarith [Real.pi_pos]
  let z := Real.sqrt (H*K)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = H*K := Real.sq_sqrt (mul_nonneg hH hK)
  have hm := mul_le_mul_of_nonneg_left hbal hH
  have hh2 : (z*M₃)^2 ≤ (3*s^3*H)^2 := by
    rw [mul_pow, hz2]
    nlinarith only [hm,sq_nonneg (s^3*H)]
  have hh : z*M₃ ≤ 3*s^3*H := (sq_le_sq₀ (mul_nonneg hz h3.le) (by positivity)).mp hh2
  have hsz : s*z ≤ 3*M₁ := by
    by_contra! hbad
    have hmul := mul_le_mul_of_nonneg_left hh hs0.le
    have hcut3 := mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ)≤3)
    nlinarith only [hmul,hcut3,mul_pos (sub_pos.mpr hbad) h3]
  have hzle : z ≤ 3*M₁/s := (le_div_iff₀ hs0).2 (by linarith only [hsz])
  calc t ≤ 16*Real.pi*z/M₁ := ht
       _ ≤ 16*Real.pi*(3*M₁/s)/M₁ := by gcongr
       _ = 48*Real.pi/s := by field_simp [h1.ne',hs0.ne'] <;> ring
       _ < 1/4 := (div_lt_iff₀ hs0).2 (by linarith only [hs])

/-- Exact two-series expansion for the physical K-kernel, valid on the
whole support of each sufficiently large balanced block. -/
theorem balanced_K_series {s M₁ M₃ H K t y : ℝ}
    (hs : 192*Real.pi < s) (h1 : 0 < M₁) (h3 : 0 < M₃)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hcut : s^4*H ≤ M₁*M₃)
    (hbal : K*M₃^2 ≤ 8*s^6*H)
    (ht0 : 0 < t) (ht : t ≤ 16*Real.pi*Real.sqrt (H*K)/M₁) (hy : y ≠ 0) :
    let ν := (y:ℂ)*Complex.I
    let u := (t:ℂ)/2
    Erdos287.BesselTransform.K ν t =
      Complex.Gamma ν/2 * u^(-ν) * (∑' n : ℕ, term (u^2) (-ν) n) +
      Complex.Gamma (-ν)/2 * u^ν * (∑' n : ℕ, term (u^2) ν n) := by
  let ν := (y:ℂ)*Complex.I
  have hstrip : ν ∈ orderStrip := by norm_num [ν,orderStrip]
  have hm : -(1/2 : ℝ) ≤ (-ν).re := by norm_num [ν]
  dsimp only
  rw [tsum_term_eq_one_add_remainder hm,tsum_term_eq_one_add_remainder hstrip.1.le]
  exact K_eq_gamma_expansion hstrip (sin_pi_imag_ne_zero hy) ht0
    (balanced_physical_argument_small hs h1 h3 hH hK hcut hbal ht)

end
end DiAdditiveResearch
end
