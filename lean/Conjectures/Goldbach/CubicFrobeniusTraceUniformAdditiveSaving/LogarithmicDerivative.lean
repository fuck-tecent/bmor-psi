import Mathlib
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAnalytic

/- The analytic disc estimate adapts the community proof in
   AlpogeRoutePostGrhPrimitiveMixedProjection.Proof. -/

/- Perron.Contour -/
section

open Filter Topology MeasureTheory Complex OAI.LargePrimeGaps
noncomputable section
namespace CubicTrace.RieszShift

private lemma cLine {F : ℂ → ℂ} {a b : ℝ}
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ F s)
    {σ : ℝ} (hσ : a ≤ σ) (hσ' : σ ≤ b) :
    Continuous (fun y : ℝ => F ((σ : ℂ) + y * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h : Continuous (fun y : ℝ => (σ : ℂ) + y * I) := by fun_prop
  exact (hf ((σ : ℂ) + t * I) (by simpa using hσ) (by simpa using hσ')).continuousAt.comp
    (f := fun y : ℝ => (σ : ℂ) + y * I) (x := t) h.continuousAt

theorem contour_shift {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ F s)
    (hbound : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * decayMajorant s.im) :
    (∫ y : ℝ, F ((b : ℂ) + y * I)) = ∫ y : ℝ, F ((a : ℂ) + y * I) := by
  let V (σ T : ℝ) := ∫ y : ℝ in -T..T, F ((σ : ℂ) + y * I)
  let H (t : ℝ) := ∫ x : ℝ in a..b, F ((x : ℂ) + t * I)
  have hv (σ : ℝ) (hσ : a ≤ σ) (hσ' : σ ≤ b) :
      Tendsto (V σ) atTop (𝓝 (∫ y : ℝ, F ((σ : ℂ) + y * I))) := by
    have hi : Integrable (fun y : ℝ => F ((σ : ℂ) + y * I)) := by
      apply integrable_of_decay_bound (M := C) (cLine hf hσ hσ')
      intro t
      simpa using hbound ((σ : ℂ) + t * I) (by simpa using hσ) (by simpa using hσ')
    exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hdec : Tendsto decayMajorant atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop :=
      tendsto_atTop_mono (fun t => le_trans (le_abs_self t)
        (le_add_of_nonneg_left zero_le_one)) tendsto_id
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).comp htop
  have hh (t : ℝ) : ‖H t‖ ≤ C * decayMajorant t * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hab] at hx
    simpa using hbound ((x : ℂ) + t * I) (by simpa using hx.1.le) (by simpa using hx.2)
  have hzero : Tendsto (fun T : ℝ => C * decayMajorant T * |b - a|) atTop (𝓝 0) := by
    simpa using (hdec.const_mul C).mul_const |b - a|
  have hh₁ : Tendsto H atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun t => norm_nonneg (H t)) hh hzero)
  have hh₂ : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun t => norm_nonneg (H (-t))) (fun t => ?_) hzero)
    simpa only [decayMajorant, abs_neg] using hh (-t)
  have heq (T : ℝ) : H (-T) - H T + I • V b T - I • V a T = 0 := by
    let z := (a : ℂ) + ((-T : ℝ) : ℂ) * I
    let w := (b : ℂ) + (T : ℂ) * I
    have hz : z.re = a := by simp [z]
    have hw : w.re = b := by simp [w]
    have hd : DifferentiableOn ℂ F (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
      intro s hs
      have hx := (Complex.mem_reProdIm.mp hs).1
      rw [hz, hw, Set.uIcc_of_le hab] at hx
      exact (hf s hx.1 hx.2).differentiableWithinAt
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hd
    rw [hz, hw, show z.im = -T by simp [z], show w.im = T by simp [w]] at h
    exact h
  have ht := (((hh₂.sub hh₁).add ((hv b hab le_rfl).const_smul I)).sub
    ((hv a le_rfl hab).const_smul I))
  have hlim := tendsto_nhds_unique ht
    (show Tendsto (fun T : ℝ => H (-T) - H T + I • V b T - I • V a T) atTop (𝓝 0) by
      simp_rw [heq]
      exact tendsto_const_nhds)
  simp only [sub_self, zero_add, smul_eq_mul, sub_eq_zero] at hlim
  exact mul_left_cancel₀ Complex.I_ne_zero hlim

private lemma riesz_decay {u : ℂ} {C : ℝ} (hc : 0 ≤ C) {s : ℂ}
    (hs : 47 / 48 ≤ s.re) (hu : ‖u‖ ≤ C * (|s.im| + 2) ^ (1 / 2 : ℝ)) :
    ‖u / (s * (s + 1))‖ ≤ 16 * C * decayMajorant s.im := by
  have h₁ : |s.im| + 2 ≤ 4 * ‖s‖ := by
    linarith only [hs, Complex.abs_im_le_norm s, Complex.re_le_norm s]
  have h₂ : |s.im| + 2 ≤ 4 * ‖s + 1‖ := by
    have hu := Complex.abs_im_le_norm (s + 1)
    have hv := Complex.re_le_norm (s + 1)
    simp only [add_im, one_im, add_zero, add_re, one_re] at hu hv
    linarith only [hu, hv, hs]
  have h₃ : (|s.im| + 2) ^ (2 : ℕ) ≤ 16 * ‖s‖ * ‖s + 1‖ := by
    rw [sq]
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  have ht : 0 < |s.im| + 2 := by positivity
  have hn : 0 < ‖s‖ * ‖s + 1‖ :=
    mul_pos (by linarith only [h₁, ht]) (by linarith only [h₂, ht])
  rw [norm_div, norm_mul, div_le_iff₀ hn]
  calc
    _ ≤ C * (|s.im| + 2) ^ (1 / 2 : ℝ) := hu
    _ = C * (|s.im| + 2) ^ (-(3 / 2 : ℝ)) * (|s.im| + 2) ^ (2 : ℕ) := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht]
      norm_num
    _ ≤ C * decayMajorant s.im * (16 * ‖s‖ * ‖s + 1‖) := by
      have hdec : (|s.im| + 2) ^ (-(3 / 2 : ℝ)) ≤ decayMajorant s.im :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hn0 : 0 ≤ decayMajorant s.im := by unfold decayMajorant; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdec hc) h₃ (by positivity) (by positivity)
    _ = _ := by ring

private def rIntegrand (x : ℝ) (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((1 / x : ℝ) : ℂ) ^ (-s) * (G s / (s * (s + 1)))

private lemma rIntegrand_bound {x C : ℝ} {G : ℂ → ℂ} (hx : 0 < x) (hc : 0 ≤ C)
    {s : ℂ} (hs : 47 / 48 ≤ s.re)
    (hG : ‖G s‖ ≤ C * (|s.im| + 2) ^ (1 / 2 : ℝ)) :
    ‖rIntegrand x G s‖ ≤ (x ^ s.re * (16*C)) * decayMajorant s.im := by
  rw [rIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx),
    one_div, Real.inv_rpow hx.le, Complex.neg_re, Real.rpow_neg hx.le, inv_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (riesz_decay hc hs hG) (by positivity)

private lemma rIntegrand_diff {x : ℝ} {G : ℂ → ℂ} (hx : 0 < x)
    {s : ℂ} (hs : 47 / 48 ≤ s.re) (hG : DifferentiableAt ℂ G s) :
    DifferentiableAt ℂ (rIntegrand x G) s := by
  have hn : s * (s + 1) ≠ 0 := by
    apply mul_ne_zero
    · rintro rfl; norm_num at hs
    · intro he
      have hi := congrArg Complex.re he
      simp only [add_re, one_re, zero_re] at hi
      linarith only [hi, hs]
  have hx' : ((1 / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_pos.2 hx).ne'
  have h₁ : DifferentiableAt ℂ (fun s : ℂ => ((1 / x : ℝ) : ℂ) ^ (-s)) s :=
    differentiableAt_id.neg.const_cpow (.inl hx')
  have h₂ : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  exact h₁.mul (hG.div h₂ hn)

def shiftConstant : ℝ := 16 * (1 / (2 * Real.pi)) * (|∫ t, decayMajorant t| + 1)

lemma shiftConstant_pos : 0 < shiftConstant := by unfold shiftConstant; positivity

theorem weighted_bound (c : ℕ → ℂ) (G : ℂ → ℂ)
    (hsum : LSeriesSummable c ((2 : ℝ) : ℂ))
    (hag : ∀ s : ℂ, 1 < s.re → G s = LSeries c s)
    (hd : ∀ s : ℂ, 47 / 48 ≤ s.re → s.re ≤ 2 → DifferentiableAt ℂ G s)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ s : ℂ, 47 / 48 ≤ s.re → s.re ≤ 2 →
      ‖G s‖ ≤ C * (|s.im| + 2) ^ (1 / 2 : ℝ)) {x : ℝ} (hx : 1 ≤ x) :
    ‖weightedPrefix c x‖ ≤ shiftConstant * C * x ^ (95 / 48 : ℝ) := by
  let a : ℝ := 47 / 48
  have ha : a ≤ 2 := by norm_num [a]
  have hx0 := zero_lt_one.trans_le hx
  have hf (s : ℂ) (hs : a ≤ s.re) (hs' : s.re ≤ 2) :
      DifferentiableAt ℂ (rIntegrand x G) s := rIntegrand_diff hx0 hs (hd s hs hs')
  have hu (s : ℂ) (hs : a ≤ s.re) (hs' : s.re ≤ 2) :
      ‖rIntegrand x G s‖ ≤ (x ^ (2 : ℝ) * (16 * C)) * decayMajorant s.im := by
    have hn : 0 ≤ decayMajorant s.im := by unfold decayMajorant; positivity
    exact (rIntegrand_bound hx0 hc hs (hb s hs hs')).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx hs') (by positivity)) hn)
  have hv (t : ℝ) :
      ‖rIntegrand x G ((a : ℂ) + t * I)‖ ≤ (x ^ a * (16 * C)) * decayMajorant t := by
    have hre : ((a : ℂ) + t * I).re = a := by simp
    simpa only [hre, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
      rIntegrand_bound hx0 hc (show 47/48 ≤ ((a : ℂ) + t * I).re from hre.ge)
        (hb _ hre.ge (hre.le.trans ha))
  have hline : rieszSum c x =
      (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, rIntegrand x G ((a : ℂ) + y * I) := by
    rw [← contour_shift ha hf hu, ← rieszSum_mellinInv (by norm_num : (1 : ℝ) ≤ 2) hx0 c hsum]
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [rIntegrand, smul_eq_mul, hag _ (by norm_num : 1 < (((2 : ℝ) : ℂ) + (t : ℂ) * I).re)]
  have hJ : (∫ t, decayMajorant t) ≤ |∫ t, decayMajorant t| + 1 :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hi := (integral_norm_le_of_decay_bound (cLine hf le_rfl ha) hv).trans
    (mul_le_mul_of_nonneg_left hJ (by positivity))
  have hvb := (norm_integral_le_integral_norm _).trans hi
  rw [weightedPrefix_eq_mul_rieszSum _ hx0, hline, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  calc
    _ ≤ x * (1 / (2 * Real.pi) *
          (x ^ a * (16 * C) * (|∫ t, decayMajorant t| + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvb (by positivity)) hx0.le
    _ = _ := by
      rw [show (95 / 48 : ℝ) = a + 1 by norm_num [a], Real.rpow_add hx0, Real.rpow_one]
      unfold shiftConstant
      ring

end CubicTrace.RieszShift
end

end

/- LogDeriv.LogDeriv -/
section

open CMGold NumberField Complex Metric Filter Topology

noncomputable section

namespace CubicTrace

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ} {D : ℝ}

def qLD (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : ℂ :=
  -deriv (qLFunction ξ) s / qLFunction ξ s

theorem qLD_analytic (hD : 1 ≤ D) (hb : DirBound ξ (1 / 16) D)
    (hz : ∀ s : ℂ, 23 / 24 < s.re → qLFunction ξ s ≠ 0) :
    AnalyticOnNhd ℂ (qLD ξ) {s : ℂ | 23 / 24 < s.re} := by
  intro s hs
  change 23 / 24 < s.re at hs
  have ha := qLFunction_analyticAt (by norm_num) (by norm_num) hD hb
    (s := s) (by linarith only [hs])
  exact ha.deriv.neg.div ha (hz s hs)

theorem qLD_eq_LSeries (hξ : ∀ I, ‖ξ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    qLD ξ s = LSeries (qPrimeCoeff ξ) s := by
  have he : qLFunction ξ =ᶠ[𝓝 s] LSeries (qDirCoeff ξ) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact qLFunction_eq_LSeries hξ hz
  rw [qLD, he.deriv_eq, he.eq_of_nhds, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ hs]

private lemma qLD_anchor (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ), (∀ I, ‖ξ I‖ ≤ 1) →
      ∀ c : ℂ, c.re = 2 → 1 ≤ ‖qLFunction ξ c‖ * B := by
  let v := fun n : ℕ => (qRepCount K n : ℂ)
  let S := ∑' n : ℕ, ‖LSeries.term v 2 n‖
  have hS : 0 ≤ S := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨S + 1, by linarith only [hS], ?_⟩
  intro χ hχ c hc
  have hc1 : 1 < c.re := by rw [hc]; norm_num
  have hsum := LSeriesSummable_qMuCoeff hχ hc1
  have hB : ‖LSeries (qMuCoeff χ) c‖ ≤ S := by
    apply (norm_tsum_le_tsum_norm hsum.norm).trans
    refine hsum.norm.tsum_le_tsum (fun n => ?_)
      (LSeriesSummable_qRepCount K (s := 2) (by norm_num)).norm
    apply (LSeries.norm_term_le_of_re_le_re (qMuCoeff χ) (s := 2)
      (show (2 : ℂ).re ≤ c.re by rw [hc]; norm_num) n).trans
    apply LSeries.norm_term_le
    simpa only [v, Complex.norm_natCast] using norm_qMuCoeff_le hχ n
  have he : LSeries (qMuCoeff χ) c * qLFunction χ c = 1 := by
    rw [qLFunction_eq_LSeries hχ hc1,
      ← LSeries_convolution' hsum (LSeriesSummable_qDirCoeff hχ hc1),
      qMuCoeff_conv_qDirCoeff, LSeries_delta]
    rfl
  calc
    1 = ‖qLFunction χ c‖ * ‖LSeries (qMuCoeff χ) c‖ := by
      rw [mul_comm, ← norm_mul, he, norm_one]
    _ ≤ ‖qLFunction χ c‖ * (S + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB]) (norm_nonneg _)

private lemma qLD_growth (hD : 1 ≤ D) (hb : DirBound ξ (1 / 16) D)
    {s : ℂ} (hs : 23 / 24 < s.re) : ‖qLFunction ξ s‖ ≤ ‖s‖ * (48 * D) := by
  rw [qLFunction, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (qTail_norm_le (by norm_num) (by norm_num) hD hb zero_lt_one
    (s := s) (by linarith only [hs])).trans
  rw [Real.one_rpow, mul_one, div_le_iff₀ (by linarith only [hs])]
  nlinarith only [hD, hs]

/- Borel–Carathéodory on the translated disk, using the primitive construction
   of AlpogeRoutePostGrhPrimitiveMixedProjection.Proof with new radii. -/
private lemma qLD_disk {f : ℂ → ℂ} {M : ℝ} (hp : 0 < M)
    (hd : DifferentiableOn ℂ f (ball 0 (25 / 24)))
    (hn : ∀ w ∈ ball (0 : ℂ) (25 / 24), f w ≠ 0)
    (hu : ∀ w ∈ ball (0 : ℂ) (25 / 24), ‖f w‖ ≤ ‖f 0‖ * Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ 49 / 48) : ‖logDeriv f z‖ ≤ 19008 * M := by
  let U := ball (0 : ℂ) (25 / 24)
  have hz0 : 0 ∈ U := mem_ball_self (by norm_num)
  have hf : DifferentiableOn ℂ (logDeriv f) U := (hd.deriv isOpen_ball).div hd hn
  obtain ⟨g, hg0, hg⟩ := hf.isExactOn_ball.with_val_at (0 : ℂ) 0
  have dg : DifferentiableOn ℂ g U :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have de : DifferentiableOn ℂ (fun w => Complex.exp (g w)) U :=
    fun w hw => (hg w hw).cexp.differentiableAt.differentiableWithinAt
  have he : Set.EqOn (logDeriv f) (logDeriv (fun w => Complex.exp (g w))) U := by
    intro w hw
    rw [logDeriv_apply (fun v => Complex.exp (g v)), (hg w hw).cexp.deriv]
    field_simp
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hd de isOpen_ball
    (convex_ball _ _).isPreconnected (fun w _ => Complex.exp_ne_zero (g w)) hn).mp he
  have hcenter : f 0 = c := by simpa [hg0] using hc hz0
  have re_le : Set.MapsTo g U {u | u.re ≤ M} := by
    intro w hw
    apply Real.exp_le_exp.mp
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn 0 hz0))).mp
    rw [← Complex.norm_exp, ← norm_mul,
      ← show f w = f 0 * Complex.exp (g w) by simpa [hcenter] using hc hw]
    exact hu w hw
  have inner (w : ℂ) (hw : w ∈ closedBall z (1 / 96)) : ‖w‖ ≤ 33 / 32 := by
    rw [mem_closedBall, dist_eq_norm] at hw
    linarith only [hz, hw, norm_le_norm_sub_add w z]
  have inc : closedBall z (1 / 96) ⊆ U :=
    fun w hw => mem_ball_zero_iff.mpr (by linarith only [inner w hw])
  have hS (w : ℂ) (hw : w ∈ sphere z (1 / 96)) : ‖g w‖ ≤ 198 * M := by
    have hw' := sphere_subset_closedBall hw
    have hle := inner w hw'
    refine (Complex.borelCaratheodory_zero hp dg re_le (by norm_num) (inc hw') hg0).trans ?_
    apply (div_le_iff₀ (by linarith only [hle])).mpr
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hle)]
  have hzU : z ∈ U := mem_ball_zero_iff.mpr (by linarith only [hz])
  rw [← (hg z hzU).deriv]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 96) (dg.diffContOnCl_ball inc) hS).trans ?_
  linarith only

private lemma qLD_exp {x T : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T) :
    x * T ≤ Real.exp (2 * (x * Real.sqrt T)) := by
  have hx0 := zero_le_one.trans hx
  have hy : x * Real.sqrt T ≤ Real.exp (x * Real.sqrt T) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  rw [two_mul, Real.exp_add]
  calc
    x * T ≤ x ^ 2 * T :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hx]) hT
    _ = x * Real.sqrt T * (x * Real.sqrt T) := by
      rw [← sq, mul_pow, Real.sq_sqrt hT]
    _ ≤ _ := mul_self_le_mul_self (mul_nonneg hx0 (Real.sqrt_nonneg _)) hy

theorem qLD_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ I, ‖ξ I‖ ≤ 1) → 1 ≤ D → DirBound ξ (1 / 16) D →
      (∀ s : ℂ, 23 / 24 < s.re → qLFunction ξ s ≠ 0) → ∀ s : ℂ,
      47 / 48 ≤ s.re → s.re ≤ 2 →
      ‖qLD ξ s‖ ≤ C * D * (|s.im| + 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, hlow⟩ := qLD_anchor K
  refine ⟨19008 * 192 * B, by linarith only [hB], ?_⟩
  intro χ D hχ hD hb hz s h₁ h₂
  let c : ℂ := 2 + (s.im : ℂ) * Complex.I
  let T := |s.im| + 2
  let g : ℂ → ℂ := fun w => w + c
  let M := 2 * (96 * B * D * Real.sqrt T)
  have hT : 2 ≤ T := le_add_of_nonneg_left (abs_nonneg _)
  have hM : 0 < M := by unfold M; positivity
  have hc : c.re = 2 := by simp [c]
  have hc' : c.im = s.im := by simp [c]
  have hn : ‖c‖ ≤ T := by
    apply (norm_le_abs_re_add_abs_im c).trans
    rw [hc, hc', abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_of_eq (add_comm _ _)
  have hw : ∀ w ∈ ball (0 : ℂ) (25 / 24), 23 / 24 < (g w).re := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    simp only [g, add_re, hc]
    linarith only [hw, (abs_le.mp (abs_re_le_norm w)).1]
  have hg (w : ℂ) : HasDerivAt g 1 w := (hasDerivAt_id' w).add_const c
  have diff (w : ℂ) (hm : w ∈ ball (0 : ℂ) (25 / 24)) :
      DifferentiableAt ℂ (qLFunction χ) (g w) :=
    qLFunction_differentiableAt (by norm_num) (by norm_num) hD hb
      (by linarith only [hw w hm])
  have hdiff : DifferentiableOn ℂ (qLFunction χ ∘ g) (ball 0 (25 / 24)) :=
    fun w hm => ((diff w hm).comp w (hg w).differentiableAt).differentiableWithinAt
  have hu (w : ℂ) (hm : w ∈ ball (0 : ℂ) (25 / 24)) :
      ‖(qLFunction χ ∘ g) w‖ ≤ ‖(qLFunction χ ∘ g) 0‖ * Real.exp M := by
    have hnw : ‖g w‖ ≤ 2 * T := by
      apply (norm_add_le w c).trans
      linarith only [mem_ball_zero_iff.mp hm, hn, hT]
    have hprod : 1 ≤ 96 * B * D := by
      nlinarith only [hD, hB, mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)]
    have hD0 := zero_le_one.trans hD
    have hT0 := le_trans (by norm_num : (0 : ℝ) ≤ 2) hT
    simp only [Function.comp_apply, show g 0 = c by simp [g]]
    calc
      ‖qLFunction χ (g w)‖ ≤ ‖g w‖ * (48 * D) := qLD_growth hD hb (hw w hm)
      _ ≤ 2 * T * (48 * D) := mul_le_mul_of_nonneg_right hnw (by positivity)
      _ ≤ (‖qLFunction χ c‖ * B) * (2 * T * (48 * D)) :=
        le_mul_of_one_le_left (by positivity) (hlow χ hχ c hc)
      _ = ‖qLFunction χ c‖ * (96 * B * D * T) := by ring
      _ ≤ ‖qLFunction χ c‖ * Real.exp M :=
        mul_le_mul_of_nonneg_left (qLD_exp hprod hT0) (norm_nonneg _)
  have hrad : ‖s - c‖ ≤ 49 / 48 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re, sub_im, hc, hc', sub_self, abs_zero, add_zero]
    exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have hs : s - c ∈ ball (0 : ℂ) (25 / 24) :=
    mem_ball_zero_iff.mpr (by linarith only [hrad])
  have hres := qLD_disk hM hdiff (fun w hm => hz _ (hw w hm)) hu hrad
  rw [logDeriv_comp (diff _ hs) (hg _).differentiableAt, (hg _).deriv, mul_one,
    show g (s - c) = s from sub_add_cancel _ _] at hres
  rw [qLD, neg_div, norm_neg, ← logDeriv_apply, ← Real.sqrt_eq_rpow]
  apply hres.trans
  unfold M T
  exact le_of_eq (by ring)

end CubicTrace

end

end

/- Perron.Perron -/
section

open NumberField CMGold OAI.LargePrimeGaps Finset
noncomputable section
namespace CubicTrace

private lemma unsmooth_power {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (c : ℕ → ℂ) (hb : ∀ n : ℕ, ‖c n‖ ≤ B * Real.log n)
    (hw : ∀ x : ℝ, 1 ≤ x → ‖weightedPrefix c x‖ ≤ A * D * x ^ (95 / 48 : ℝ))
    {X : ℕ} (hX : 1 ≤ X) :
    ‖∑ n ∈ Icc 1 X, c n‖ ≤
      (5 * A + 768 * B + 1) * D * (X : ℝ) ^ (1 - 1 / 192 : ℝ) := by
  let x := (X : ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hD0 := zero_lt_one.trans_le hD
  let h := x ^ (95 / 96 : ℝ)
  have hh : 1 ≤ h := Real.one_le_rpow hx (by norm_num)
  have hh0 := zero_lt_one.trans_le hh
  have hle : h ≤ x := by
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (95 / 96 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hu : x + h ≤ 2*x := by linarith only [hle]
  have htwo (b : ℝ) (hb' : 0 ≤ b) :
      (x + h)^b ≤ 2^b * x^b := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le]
    exact Real.rpow_le_rpow (by positivity) hu hb'
  have w₂ : ‖weightedPrefix c (x + h)‖ ≤ A * D * (4 * x ^ (95 / 48 : ℝ)) := by
    refine (hw _ (hx.trans (le_add_of_nonneg_right hh0.le))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (htwo _ (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (95 / 48 : ℝ) ≤ 2)).trans_eq (by norm_num)
  have hterm₁ :
      (‖weightedPrefix c (x + h)‖ + ‖weightedPrefix c x‖) / h ≤
        5 * A * D * x ^ (1 - 1 / 192 : ℝ) := by
    calc
      _ ≤ (A * D * (4 * x ^ (95 / 48 : ℝ)) + A * D * x ^ (95 / 48 : ℝ)) / h :=
        div_le_div_of_nonneg_right (add_le_add w₂ (hw x hx)) hh0.le
      _ = 5 * A * D * x ^ (95 / 96 : ℝ) := by
        rw [div_eq_iff hh0.ne']
        unfold h
        rw [show (95 / 48 : ℝ) = 95 / 96 + 95 / 96 by norm_num, Real.rpow_add hx0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
        (by positivity)
  let L := B * (384 * x ^ (1 / 192 : ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  have htail : ∀ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖c n‖ ≤ L := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
    have hn' : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by positivity)).mp hn₂
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn₁
    refine (hb n).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have htwo' : (2 : ℝ) ^ (1 / 192 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 192 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    calc
      _ ≤ Real.log (x+h) := Real.log_le_log (by positivity) hn'
      _ ≤ (x+h) ^ (1 / 192 : ℝ) / (1 / 192 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (2 * x ^ (1 / 192 : ℝ)) / (1 / 192 : ℝ) :=
        div_le_div_of_nonneg_right ((htwo _ (by norm_num)).trans
          (mul_le_mul_of_nonneg_right htwo' (by positivity))) (by norm_num)
      _ = _ := by ring
  have hterm₂ : (h + 1)*L ≤ 768 * B * D * x ^ (1 - 1 / 192 : ℝ) := by
    calc
      _ ≤ (2*h)*L := mul_le_mul_of_nonneg_right (by linarith only [hh]) hL
      _ = 768 * B * x ^ (1 - 1 / 192 : ℝ) := by
        unfold h L
        rw [show (1 - 1 / 192 : ℝ) = 95 / 96 + 1 / 192 by norm_num, Real.rpow_add hx0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hD)
        (by positivity)
  have ht := OAI.LargePrimeGaps.prefix_unsmoothing hx0.le hh0 hL c 0 htail
  have hf : ⌊x⌋₊ = X := Nat.floor_natCast _
  simp only [zero_mul, zero_div, sub_zero, norm_zero, add_zero, hf] at ht
  rw [show Icc 1 X = Ioc 0 X from Icc_succ_left_eq_Ioc _ _]
  refine ht.trans ((add_le_add hterm₁ hterm₂).trans ?_)
  change _ ≤ (5 * A + 768 * B + 1) * D * x ^ (1 - 1 / 192 : ℝ)
  have hp : 0 ≤ D * x ^ (1 - 1 / 192 : ℝ) := by positivity
  linarith only [hp]

theorem qPrime_power (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ I, ‖ξ I‖ ≤ 1) → 1 ≤ D → DirBound ξ (1/16) D →
      (∀ s : ℂ, 23/24 < s.re → qLFunction ξ s ≠ 0) → ∀ X : ℕ, 1 ≤ X →
      ‖∑ n ∈ Icc 1 X, qPrimeCoeff ξ n‖ ≤ C * D * (X : ℝ) ^ (1 - 1/192 : ℝ) := by
  obtain ⟨B, hB, hb⟩ := qLD_bound K
  let A := RieszShift.shiftConstant * B
  have hA : 0 ≤ A := mul_nonneg RieszShift.shiftConstant_pos.le (zero_le_one.trans hB)
  refine ⟨5 * A + 768 * (deg K : ℝ) + 1, le_add_of_nonneg_left (by positivity),
    fun ξ D hξ hD hdir hz X hX => ?_⟩
  apply unsmooth_power hA (Nat.cast_nonneg (deg K)) hD (qPrimeCoeff ξ) (norm_qPrimeCoeff_le hξ) _ hX
  intro x hx
  have hd (s : ℂ) (hs : 47/48 ≤ s.re) (_ : s.re ≤ 2) :
      DifferentiableAt ℂ (qLD ξ) s :=
    (qLD_analytic hD hdir hz s (show 23/24 < s.re by linarith only [hs])).differentiableAt
  rw [show A * D = RieszShift.shiftConstant * (B * D) from mul_assoc _ _ _]
  exact RieszShift.weighted_bound _ (qLD ξ) (LSeriesSummable_qPrimeCoeff hξ (by norm_num))
    (fun _ hs => qLD_eq_LSeries hξ hs) hd (by positivity) (hb ξ hξ hD hdir hz) hx

end CubicTrace
end

end
