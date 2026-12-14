import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part038
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10

section
namespace DiAdditiveResearch
open Set Complex MeasureTheory
noncomputable section

/-- Derivatives of the normalized power contributed by series coefficient n.
The argument t/8 stays within [0,1] on the normalized physical support. -/
def seriesPower (k : ℕ) (t : ℝ) : ℝ := (t/8)^k
def seriesPowerD (k : ℕ) (t : ℝ) : ℝ := (k:ℝ)/8 * (t/8)^(k-1)
def seriesPowerDD (k : ℕ) (t : ℝ) : ℝ := (k:ℝ)/8 * ((k-1:ℕ):ℝ)/8 * (t/8)^(k-2)

theorem seriesPower_derivs (k : ℕ) (t : ℝ) :
    HasDerivAt (seriesPower k) (seriesPowerD k t) t ∧
    HasDerivAt (seriesPowerD k) (seriesPowerDD k t) t := by
  have h : HasDerivAt (fun t : ℝ => t/8) (1/8) t := (hasDerivAt_id t).div_const 8
  constructor
  · apply (h.pow k).congr_deriv
    dsimp [seriesPowerD]
    ring
  · apply ((h.pow (k-1)).const_mul ((k:ℝ)/8)).congr_deriv
    dsimp [seriesPowerDD]
    rw [show k-1-1 = k-2 by omega]
    ring

theorem seriesPower_bounds (k : ℕ) {t : ℝ} (ht : t ∈ Icc (1:ℝ) 8) :
    |seriesPower k t| ≤ 1 ∧ |seriesPowerD k t| ≤ k ∧ |seriesPowerDD k t| ≤ (k:ℝ)^2 := by
  have hp0 : 0 ≤ t/8 := by linarith [ht.1]
  have hp1 : t/8 ≤ 1 := by linarith [ht.2]
  have hpow (m : ℕ) : 0 ≤ (t/8)^m := pow_nonneg hp0 m
  have hu (m : ℕ) : (t/8)^m ≤ 1 := pow_le_one₀ hp0 hp1
  have hkm : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hkn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hkn' : 0 ≤ ((k-1:ℕ):ℝ) := Nat.cast_nonneg _
  simp only [seriesPower,seriesPowerD,seriesPowerDD,abs_of_nonneg (hpow _),
    abs_of_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)/8) (hpow _)),
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ (k:ℝ)/8*((k-1:ℕ):ℝ)/8) (hpow _))]
  refine ⟨hu _,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (hu (k-1)) (by positivity : 0 ≤ (k:ℝ)/8)
    linarith
  · have hh := mul_le_mul_of_nonneg_left (hu (k-2)) (by positivity : 0 ≤ (k:ℝ)/8*((k-1:ℕ):ℝ)/8)
    have hm := mul_le_mul_of_nonneg_left hkm hkn
    nlinarith only [hh,hm,sq_nonneg (k:ℝ)]

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open MeasureTheory Set Complex
noncomputable section

set_option maxHeartbeats 900000 in
def powerOscIntegral (w : ℝ → ℂ) (n : ℕ) (v r : ℝ) : ℂ :=
  ∫ t in (1:ℝ)..8, (w t*(seriesPower (2*n) t:ℂ))*Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*I)

set_option maxHeartbeats 900000 in
theorem bessel_coefficient_oscillation (n : ℕ) (v r : ℝ) (w w' w'' : ℝ → ℂ) {W : ℝ}
    (hw : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w' (w'' t) t) (hc : ContinuousOn w'' (Icc (1:ℝ) 8))
    (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W ∧ ‖w' t‖ ≤ W ∧ ‖w'' t‖ ≤ W)
    (ha : w 1 = 0 ∧ w' 1 = 0) (hb : w 8 = 0 ∧ w' 8 = 0) :
    (r ≠ 0 → ‖powerOscIntegral w n v r‖ ≤ 7168*((n:ℝ)^2+1)*W/Real.sqrt |r|) ∧
    (0 < |v|+|r| → (2*|r| ≤ |v| ∨ 16*|v| ≤ |r|) →
      ‖powerOscIntegral w n v r‖ ≤ 291312*((n:ℝ)^2+1)*W/(|v|+|r|)^2) := by
  let k := 2*n
  let P (t : ℝ) : ℂ := (seriesPower k t:ℂ)
  let D (t : ℝ) : ℂ := (seriesPowerD k t:ℂ)
  let G (t : ℝ) : ℂ := (seriesPowerDD k t:ℂ)
  let U (t : ℝ) := w t*P t
  let U1 (t : ℝ) := w' t*P t + w t*D t
  let U2 (t : ℝ) := (w'' t*P t + w' t*D t) + (w' t*D t + w t*G t)
  have pd (t : ℝ) : HasDerivAt P (D t) t := (seriesPower_derivs k t).1.ofReal_comp
  have dd (t : ℝ) : HasDerivAt D (G t) t := (seriesPower_derivs k t).2.ofReal_comp
  have ud (t : ℝ) (ht : t ∈ Icc (1:ℝ) 8) : HasDerivAt U (U1 t) t := (hw t ht).mul (pd t)
  have ud' (t : ℝ) (ht : t ∈ Icc (1:ℝ) 8) : HasDerivAt U1 (U2 t) t :=
    ((hw' t ht).mul (pd t)).add ((hw t ht).mul (dd t))
  have pc : Continuous P := continuous_iff_continuousAt.mpr (fun t => (pd t).continuousAt)
  have dc : Continuous D := continuous_iff_continuousAt.mpr (fun t => (dd t).continuousAt)
  have gc : Continuous G := by dsimp [G,seriesPowerDD]; fun_prop
  have wc : ContinuousOn w (Icc (1:ℝ) 8) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have wc' : ContinuousOn w' (Icc (1:ℝ) 8) := fun t ht => (hw' t ht).continuousAt.continuousWithinAt
  have u2c : ContinuousOn U2 (Icc (1:ℝ) 8) :=
    ((hc.mul pc.continuousOn).add (wc'.mul dc.continuousOn)).add
      ((wc'.mul dc.continuousOn).add (wc.mul gc.continuousOn))
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 1 (by constructor <;> norm_num)).1
  let C := 16*((n:ℝ)^2+1)*W
  have hnum : 1+2*(k:ℝ)+(k:ℝ)^2 ≤ 16*((n:ℝ)^2+1) := by
    dsimp [k]; push_cast; nlinarith [sq_nonneg ((n:ℝ)-1)]
  have ub (t : ℝ) (ht : t ∈ Icc (1:ℝ) 8) : ‖U t‖ ≤ C ∧ ‖U1 t‖ ≤ C ∧ ‖U2 t‖ ≤ C := by
    have hP : ‖P t‖ ≤ 1 ∧ ‖D t‖ ≤ (k:ℝ) ∧ ‖G t‖ ≤ (k:ℝ)^2 := by
      simpa only [P,D,G,Complex.norm_real,Real.norm_eq_abs] using seriesPower_bounds k ht
    obtain ⟨pw,dw,gw⟩ := hP
    obtain ⟨w0,w1,w2⟩ := hW t ht
    have bound (z p : ℂ) (Z : ℝ) (hz : ‖z‖ ≤ W) (hp : ‖p‖ ≤ Z) : ‖z*p‖ ≤ W*Z := by
      rw [norm_mul]; exact mul_le_mul hz hp (norm_nonneg _) hW0
    have hm := mul_le_mul_of_nonneg_right hnum hW0
    have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have h1 := mul_nonneg hW0 hk0
    have h2 := mul_nonneg hW0 (sq_nonneg (k:ℝ))
    dsimp only [U,U1,U2,C]
    refine ⟨?_,?_,?_⟩
    · nlinarith only [hm,h1,h2,bound _ _ _ w0 pw]
    · nlinarith only [norm_add_le (w' t*P t) (w t*D t),bound _ _ _ w1 pw,bound _ _ _ w0 dw,hm,h1,h2]
    · have htri := (norm_add_le (w'' t*P t+w' t*D t) (w' t*D t+w t*G t)).trans
          (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      nlinarith only [htri,bound _ _ _ w2 pw,bound _ _ _ w1 dw,bound _ _ _ w0 gw,hm]
  have za : U 1 = 0 ∧ U1 1 = 0 := by simp [U,U1,ha.1,ha.2]
  have zb : U 8 = 0 ∧ U1 8 = 0 := by simp [U,U1,hb.1,hb.2]
  constructor
  · intro hr
    have h := weighted_log_linear (a:=1) (b:=8) (by norm_num) (by norm_num) (by norm_num) v r hr U U1 ud
      (fun t ht => (ud' t ht).continuousAt.continuousWithinAt) (W:=0) (D:=C)
      (by rw [zb.1,norm_zero]) (fun t ht => (ub t ht).2.1)
    exact h.trans_eq (by dsimp [C]; ring)
  · intro hfreq hsep
    have h := nonresonant_weighted_log_linear (a:=1) (b:=8) (by norm_num) (by norm_num) (by norm_num)
      hfreq hsep U U1 U2 ud ud' u2c ub za.1 zb.1 za.2 zb.2
    exact h.trans_eq (by dsimp [C]; ring)

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open Complex Erdos287.BesselSeries Erdos287.BesselTransform
noncomputable section

/-- The two derivatives of the compact Bessel test cost a quadratic
polynomial in the series index; the series is still uniformly summable. -/
theorem bessel_quadratic_coeff {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) (w : ℂ) :
    Summable (fun n : ℕ => ((n:ℝ)^2+1)*‖term w z n‖) ∧
    (∑' n : ℕ, ((n:ℝ)^2+1)*‖term w z n‖) ≤ Real.exp (8*‖w‖) := by
  have hp (n : ℕ) : (n:ℝ)^2+1 ≤ (4:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      calc ((n:ℝ)+1)^2+1 ≤ ((n:ℝ)^2+1)*4 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
           _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)
  have hb (n : ℕ) : ((n:ℝ)^2+1)*‖term w z n‖ ≤ (8*‖w‖)^n/(n.factorial:ℝ) := by
    calc _ ≤ (4:ℝ)^n*((2*‖w‖)^n/(n.factorial:ℝ)) :=
              mul_le_mul (hp n) (norm_term_le_exponential hz w n) (norm_nonneg _) (by positivity)
         _ = _ := by rw [← mul_div_assoc,← mul_pow]; congr 2 <;> ring
  have hs := Real.summable_pow_div_factorial (8*‖w‖)
  have hpos (n : ℕ) : 0 ≤ ((n:ℝ)^2+1)*‖term w z n‖ := by positivity
  have ht := Summable.of_nonneg_of_le hpos hb hs
  refine ⟨ht,(ht.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

/-- Exact square of the Gamma/sinh factor in the imaginary-order K-Bessel
expansion, and its high-frequency exponential bound. -/
theorem imaginary_gamma_sinh_prefactor {y : ℝ} (hy : 1 ≤ y) :
    (Real.pi/Real.sinh (Real.pi*y)/‖Complex.Gamma (1+(y:ℂ)*Complex.I)‖)^2 =
      Real.pi/(y*Real.sinh (Real.pi*y)) ∧
    Real.pi/(y*Real.sinh (Real.pi*y)) ≤ 4*Real.pi*Real.exp (-(Real.pi*y))/y := by
  have hy0 : 0 < y := by linarith
  have hx : 1 ≤ Real.pi*y := by nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr hy) Real.pi_pos.le]
  have hsp : 0 < Real.sinh (Real.pi*y) := Real.sinh_pos_iff.mpr (by positivity)
  have hg := norm_Gamma_one_add_imag_sq hy0.ne'
  constructor
  · rw [div_pow,div_pow,hg]
    field_simp [hy0.ne',hsp.ne',Real.pi_ne_zero] <;> ring
  · let x := Real.pi*y
    have hprod : Real.exp (-x)*Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have hupper : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [x]; linarith)
    have hlower : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x,(show 1 ≤ x from hx)]
    have hh : Real.exp x ≤ 4*Real.sinh x := by rw [Real.sinh_eq]; linarith
    have h1 : 1 ≤ 4*Real.exp (-x)*Real.sinh x := by
      have := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-x)).le
      nlinarith only [this,hprod]
    change Real.pi/(y*Real.sinh x) ≤ 4*Real.pi*Real.exp (-x)/y
    rw [div_le_div_iff₀ (mul_pos hy0 hsp) hy0]
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg Real.pi_pos.le hy0.le)
    nlinarith only [hm]

end
end DiAdditiveResearch
end
