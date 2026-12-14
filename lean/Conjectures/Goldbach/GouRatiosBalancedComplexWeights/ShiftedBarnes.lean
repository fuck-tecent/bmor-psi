import Mathlib
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.ShiftedParity
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.ShiftedSmoothed
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PrimitiveApprox

open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouBarnesKernel GouBarnesAssembly GouMellinMoment GouErrorIntegration
open GouMainContours GouSmoothedBounds GouMellinSelector GouLaplaceDecay GouAveraging
open GouDoubleMellin GouMellinUniform GouWeightedDecay GouSelectorTransform

namespace GouComplexWeights
noncomputable section

def integrandR (r : ℝ) (x : ℝ) (q : ℕ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ z * GouEulerKernel.D q z * GouSelectorTransform.M (z - (r : ℂ))

def lineR (r : ℝ) (x a : ℝ) (q : ℕ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, integrandR r x q ((a : ℂ) + (y : ℂ) * I)

private def barnesF1 (α : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-α) * (1 + (x : ℂ)) ^ (-(1 - α))
private def barnesF2 (z β : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (z - β) * (1 + (x : ℂ)) ^ (-(1 - β))

private theorem barnesF1_hasMellin {α s : ℂ} (hs0 : 0 < (s - α).re) (hs1 : (s - α).re < (1 - α).re) :
    HasMellin (barnesF1 α) s
      (Complex.Gamma (s - α) * Complex.Gamma (1 - s) / Complex.Gamma (1 - α)) := by
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • barnesF1 α x)
      (GouBetaIoi.integrand (s - α) (1 - α)) (Ioi 0) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
    simp only [barnesF1, GouBetaIoi.integrand, smul_eq_mul]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hx0]
    congr 2
    ring
  have hint := (GouBetaIoi.beta_integrable hs0 hs1).congr_fun heq.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi heq, GouBetaIoi.beta_eq_gamma hs0 hs1]
  congr 2
  ring

private theorem barnesF2_hasMellin {z β s : ℂ} (hs0 : 0 < (s + z - β).re)
    (hs1 : (s + z - β).re < (1 - β).re) :
    HasMellin (barnesF2 z β) s
      (Complex.Gamma (s + z - β) * Complex.Gamma (1 - (s + z)) / Complex.Gamma (1 - β)) := by
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • barnesF2 z β x)
      (GouBetaIoi.integrand (s + z - β) (1 - β)) (Ioi 0) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
    simp only [barnesF2, GouBetaIoi.integrand, smul_eq_mul]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hx0]
    congr 2
    ring
  have hint := (GouBetaIoi.beta_integrable hs0 hs1).congr_fun heq.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi heq, GouBetaIoi.beta_eq_gamma hs0 hs1]
  congr 2
  ring

private theorem barnesF2_continuous {x : ℝ} (hx : 0 < x) (z β : ℂ) :
    ContinuousAt (barnesF2 z β) x := by
  have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (z - β)) x :=
    (continuousAt_cpow_const (a := (x : ℂ)) (b := z - β) (Or.inl hx)).comp
      Complex.continuous_ofReal.continuousAt
  have h2 : ContinuousAt (fun y : ℝ => (1 + (y : ℂ)) ^ (-(1 - β))) x :=
    (continuousAt_cpow_const (a := 1 + (x : ℂ)) (b := -(1 - β))
      (Or.inl (by simp; linarith))).comp (f := fun y : ℝ => 1 + (y : ℂ))
      (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
  exact h1.mul h2

set_option maxHeartbeats 1000000 in
theorem first_lemma_W {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) {z α β : ℂ}
    (hz : z.re = 2 * η) (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2)
    (hβ0 : 0 ≤ β.re) (hβ1 : β.re ≤ 1 / 2) (him : α.im + β.im = 0) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ,
      Complex.Gamma (point η y - α) * Complex.Gamma (1 + z - point η y - β) *
        Complex.Gamma (1 - point η y) * Complex.Gamma (point η y - z)) =
      betaFactor α β * Complex.Gamma (1 + z - (α + β)) * Complex.Gamma (1 - z) := by
  let σ : ℝ := 1 / 2 + η
  have hGα : Complex.Gamma (1 - α) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hGβ : Complex.Gamma (1 - β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hG2 : Complex.Gamma (2 - α - β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have htR (y : ℝ) : ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z - β).re = σ - β.re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, hz, σ]
    ring
  have ht2R (y : ℝ) : (1 - ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z)).re = 1 - σ := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, hz, σ]
    ring
  have hV : VerticalIntegrable (mellin (barnesF2 z β)) (1 - σ) := by
    obtain ⟨K1, hK1, hG1⟩ := gamma_strip_upper hη (show η ≤ 1 / 2 + η by linarith) (by linarith)
    obtain ⟨K2, hK2, hG2u⟩ := gamma_strip_upper (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (1 / 4 : ℝ) ≤ 1 by norm_num) (by norm_num)
    let C : ℝ := K1 * K2 * (1 + |β.im|) * Real.exp (Real.pi / 2 * |β.im|) / ‖Complex.Gamma (1 - β)‖
    have hbase := ((GouGammaPairIntegrable.poly_exp_integrable Real.pi_pos).comp_add_right z.im).const_mul C
    apply hbase.mono' ?_ ?_
    · have hfn : (fun y : ℝ => mellin (barnesF2 z β) (((1 - σ : ℝ) : ℂ) + (y : ℂ) * I)) =
          (fun y : ℝ => Complex.Gamma ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z - β) *
            Complex.Gamma (1 - ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z)) / Complex.Gamma (1 - β)) := by
        funext y
        exact (barnesF2_hasMellin (by rw [htR]; dsimp [σ]; linarith)
          (by rw [htR]; simp only [Complex.sub_re, Complex.one_re]; dsimp [σ]; linarith)).2
      rw [hfn]
      apply Continuous.aestronglyMeasurable
      apply Continuous.div_const
      apply Continuous.mul
      · apply continuous_iff_continuousAt.mpr; intro y
        exact (GouGammaUniform.gamma_continuousAt (by rw [htR]; dsimp [σ]; linarith)).comp (by fun_prop)
      · apply continuous_iff_continuousAt.mpr; intro y
        exact (GouGammaUniform.gamma_continuousAt (by rw [ht2R]; dsimp [σ]; linarith)).comp (by fun_prop)
    · exact Eventually.of_forall fun y => by
        rw [(barnesF2_hasMellin (by rw [htR]; dsimp [σ]; linarith)
          (by rw [htR]; simp only [Complex.sub_re, Complex.one_re]; dsimp [σ]; linarith)).2]
        rw [norm_div, norm_mul]
        have h1 := hG1 ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z - β)
          (by rw [htR]; dsimp [σ]; linarith) (by rw [htR]; dsimp [σ]; linarith)
        have h2 := hG2u (1 - ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z))
          (by rw [ht2R]; dsimp [σ]; linarith) (by rw [ht2R]; dsimp [σ]; linarith)
        have him1 : ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z - β).im = (y + z.im) - β.im := by
          simp
        have him2 : |(1 - ((((1 - σ : ℝ) : ℂ) + (y : ℂ) * I) + z)).im| = |y + z.im| := by
          simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
            Complex.mul_I_im, Complex.ofReal_re, zero_add, zero_sub, abs_neg]
        rw [him1] at h1
        rw [him2] at h2
        have hpoly : 1 + |y + z.im - β.im| ≤ (1 + |β.im|) * (1 + |y + z.im|) := by
          nlinarith [abs_sub (y + z.im) β.im, abs_nonneg (y + z.im), abs_nonneg β.im]
        have htri : |y + z.im| - |β.im| ≤ |y + z.im - β.im| := by
          have hh := abs_add_le (y + z.im - β.im) β.im
          have he : y + z.im - β.im + β.im = y + z.im := by ring
          rw [he] at hh; linarith
        have hexp : Real.exp (-(Real.pi / 2) * |y + z.im - β.im|) *
            Real.exp (-(Real.pi / 2) * |y + z.im|) ≤
            Real.exp (Real.pi / 2 * |β.im|) * Real.exp (-Real.pi * |y + z.im|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [Real.pi_pos]
        have hden_pos : 0 < ‖Complex.Gamma (1 - β)‖ := norm_pos_iff.mpr hGβ
        calc
          _ ≤ (K1 * (1 + |y + z.im - β.im|) * Real.exp (-(Real.pi / 2) * |y + z.im - β.im|)) *
              (K2 * (1 + |y + z.im|) * Real.exp (-(Real.pi / 2) * |y + z.im|)) /
              ‖Complex.Gamma (1 - β)‖ :=
            div_le_div_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hden_pos.le
          _ = K1 * K2 * (1 + |y + z.im - β.im|) * (1 + |y + z.im|) *
              (Real.exp (-(Real.pi / 2) * |y + z.im - β.im|) *
                Real.exp (-(Real.pi / 2) * |y + z.im|)) / ‖Complex.Gamma (1 - β)‖ := by ring
          _ ≤ K1 * K2 * ((1 + |β.im|) * (1 + |y + z.im|)) * (1 + |y + z.im|) *
              (Real.exp (Real.pi / 2 * |β.im|) * Real.exp (-Real.pi * |y + z.im|)) /
              ‖Complex.Gamma (1 - β)‖ := by gcongr
          _ = C * ((1 + |y + z.im|) ^ 2 * Real.exp (-Real.pi * |y + z.im|)) := by
            dsimp [C]; ring
  have hm := GouMellinPairing.pairing σ (barnesF1 α) (barnesF2 z β)
    (barnesF1_hasMellin (by simp [σ]; linarith) (by simp [σ]; linarith)).1
    (barnesF2_hasMellin (by simp [σ, hz]; linarith) (by simp [σ, hz]; linarith)).1
    hV (fun x hx => barnesF2_continuous hx z β)
  have hL (y : ℝ) : mellin (barnesF1 α) ((σ : ℂ) + (y : ℂ) * I) *
      mellin (barnesF2 z β) (1 - ((σ : ℂ) + (y : ℂ) * I)) =
      (Complex.Gamma (point η y - α) * Complex.Gamma (1 + z - point η y - β) *
        Complex.Gamma (1 - point η y) * Complex.Gamma (point η y - z)) /
        (Complex.Gamma (1 - α) * Complex.Gamma (1 - β)) := by
    have hpt : (σ : ℂ) + (y : ℂ) * I = point η y := by simp [σ, point]
    rw [hpt,
      (barnesF1_hasMellin (by simp [point]; linarith) (by simp [point]; linarith)).2,
      (barnesF2_hasMellin (by simp [point, hz]; linarith) (by simp [point, hz]; linarith)).2]
    rw [show 1 - point η y + z - β = 1 + z - point η y - β by ring,
      show 1 - (1 - point η y + z) = point η y - z by ring]
    ring
  simp_rw [hL, integral_div] at hm
  have hR : (∫ x : ℝ in Ioi 0, barnesF1 α x * barnesF2 z β x) =
      Complex.Gamma (1 + z - (α + β)) * Complex.Gamma (1 - z) / Complex.Gamma (2 - α - β) := by
    have he : EqOn (fun x : ℝ => barnesF1 α x * barnesF2 z β x)
        (GouBetaIoi.integrand (1 + z - (α + β)) (2 - α - β)) (Ioi 0) := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
      have hx1 : (1 + (x : ℂ)) ≠ 0 := by
        intro h; have hh := congrArg Complex.re h; simp at hh; linarith [mem_Ioi.mp hx]
      simp only [barnesF1, barnesF2, GouBetaIoi.integrand]
      calc
        (x : ℂ) ^ (-α) * (1 + (x : ℂ)) ^ (-(1 - α)) * ((x : ℂ) ^ (z - β) * (1 + (x : ℂ)) ^ (-(1 - β)))
            = ((x : ℂ) ^ (-α) * (x : ℂ) ^ (z - β)) *
              ((1 + (x : ℂ)) ^ (-(1 - α)) * (1 + (x : ℂ)) ^ (-(1 - β))) := by ring
        _ = (x : ℂ) ^ (-α + (z - β)) * (1 + (x : ℂ)) ^ (-(1 - α) + -(1 - β)) := by
            rw [← Complex.cpow_add _ _ hx0, ← Complex.cpow_add _ _ hx1]
        _ = (x : ℂ) ^ (1 + z - (α + β) - 1) * (1 + (x : ℂ)) ^ (-(2 - α - β)) := by
            congr 2 <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioi he,
      GouBetaIoi.beta_eq_gamma (by simp [hz]; linarith) (by simp [hz]; linarith),
      show 2 - α - β - (1 + z - (α + β)) = 1 - z by ring]
  have hfin := hm.trans hR
  unfold betaFactor
  have hmul := congrArg (fun w : ℂ => w * (Complex.Gamma (1 - α) * Complex.Gamma (1 - β))) hfin
  field_simp [hGα, hGβ, hG2] at hmul ⊢
  linear_combination hmul

theorem weighted_mellin_barnes_W {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) {z α β : ℂ}
    (hz : z.re = 2 * η) (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2)
    (hβ0 : 0 ≤ β.re) (hβ1 : β.re ≤ 1 / 2) (him : α.im + β.im = 0) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ,
      doubleMellin (point η y - α) (1 + z - point η y - β) *
        Complex.Gamma (1 - point η y) * Complex.Gamma (point η y - z) / Complex.Gamma (1 - z)) =
      betaFactor α β * GouSelectorTransform.M (z - (α + β)) := by
  have hG1 : Complex.Gamma (1 - z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hz]; linarith)
  have hsum_re : -1 < (z - (α + β)).re := by simp [hz]; linarith
  have he (y : ℝ) :
      doubleMellin (point η y - α) (1 + z - point η y - β) *
        Complex.Gamma (1 - point η y) * Complex.Gamma (point η y - z) / Complex.Gamma (1 - z) =
      (Complex.Gamma (point η y - α) * Complex.Gamma (1 + z - point η y - β) *
        Complex.Gamma (1 - point η y) * Complex.Gamma (point η y - z)) *
        (mixing (1 + z - (α + β)) / Complex.Gamma (1 - z)) := by
    rw [doubleMellin_eq_mixing (by simp [point]; linarith) (by simp [point, hz]; linarith)]
    rw [show (point η y - α) + (1 + z - point η y - β) = 1 + z - (α + β) by ring]
    ring
  simp_rw [he]
  rw [integral_mul_const, ← mul_assoc, first_lemma_W hη hη1 hz hα0 hα1 hβ0 hβ1 him,
    GouSelectorTransform.M_eq hsum_re, show (1 : ℂ) + (z - (α + β)) = 1 + z - (α + β) by ring]
  field_simp [hG1]

def weightedW (N : ℝ) (q : ℕ) (η : ℝ) (α β : ℂ) (p : ℝ × ℝ) : ℂ :=
  (N : ℂ) ^ (point η p.1 + point η p.2 - α - β) *
    doubleMellin (point η p.1 - α) (point η p.2 - β) *
    core q (point η p.1) (point η p.2)

theorem doubleMellin_shifted_continuous {η : ℝ} (hη : 0 < η) {α β : ℂ}
    (hα1 : α.re ≤ 1 / 2) (hβ1 : β.re ≤ 1 / 2) :
    Continuous (fun p : ℝ × ℝ => doubleMellin (point η p.1 - α) (point η p.2 - β)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hs1 (y : ℝ) : 0 < (point η y - α).re := by simp [point]; linarith
  have hs2 (y : ℝ) : 0 < (point η y - β).re := by simp [point]; linarith
  have hst : 0 < ((point η p.1 - α) + (point η p.2 - β)).re := by
    rw [Complex.add_re]; linarith [hs1 p.1, hs2 p.2]
  have h1 : Continuous (fun p : ℝ × ℝ => point η p.1 - α) := by unfold point; fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ => point η p.2 - β) := by unfold point; fun_prop
  have he : (fun p : ℝ × ℝ => doubleMellin (point η p.1 - α) (point η p.2 - β)) =
      (fun p => Complex.Gamma (point η p.1 - α) * Complex.Gamma (point η p.2 - β) *
        (GouSelectorTransform.M ((point η p.1 - α) + (point η p.2 - β) - 1) /
          Complex.Gamma ((point η p.1 - α) + (point η p.2 - β)))) :=
    funext fun p => doubleMellin_eq_M (hs1 p.1) (hs2 p.2)
  rw [he]
  exact ((GouGammaUniform.gamma_continuousAt (hs1 p.1)).comp
      (f := fun p : ℝ × ℝ => point η p.1 - α) h1.continuousAt).mul
    ((GouGammaUniform.gamma_continuousAt (hs2 p.2)).comp
      (f := fun p : ℝ × ℝ => point η p.2 - β) h2.continuousAt) |>.mul
    (((GouSelectorTransform.M_analytic (by rw [Complex.sub_re, Complex.one_re]; linarith)).continuousAt.comp
      (f := fun p : ℝ × ℝ => (point η p.1 - α) + (point η p.2 - β) - 1)
      ((h1.add h2).sub continuous_const).continuousAt).div
      ((GouGammaUniform.gamma_continuousAt hst).comp
        (f := fun p : ℝ × ℝ => (point η p.1 - α) + (point η p.2 - β)) (h1.add h2).continuousAt)
      (Complex.Gamma_ne_zero_of_re_pos hst))

theorem core_decay_W {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ‖doubleMellin (s - α) (t - β) * core q s t‖ ≤
        C * xiWeight α.im * (q : ℝ) ^ ε * Real.exp (-(|s.im| + |t.im|)) := by
  obtain ⟨A, hA, hM⟩ := doubleMellin_shifted_decay hη hη1
  obtain ⟨B0, hB0, hX0⟩ := GouKernelUniform.X_bound 0 (by norm_num)
  obtain ⟨B1, hB1, hX1⟩ := GouKernelUniform.X_bound 1 le_rfl
  let B : ℝ := (B0 ^ 2 + B1 ^ 2) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨C, hC, hK⟩ := GouKernelUniform.kernel_bound hη hη1 hε
  obtain ⟨J, hJ, hD⟩ := GouExpEnvelope.pair_decay 6 (c := Real.pi / 3) (b := 1)
    (by linarith [Real.pi_gt_three])
  refine ⟨A * B * C * J, by positivity, ?_⟩
  intro q hq s t α β hs ht hα0 hα1 hβ0 hβ1 him
  have hx : ‖(GouMainAnalytic.X q 0 s * GouMainAnalytic.X q 0 t -
      GouMainAnalytic.X q 1 s * GouMainAnalytic.X q 1 t) / 2‖ ≤
      B * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 := by
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ (‖GouMainAnalytic.X q 0 s‖ * ‖GouMainAnalytic.X q 0 t‖ +
            ‖GouMainAnalytic.X q 1 s‖ * ‖GouMainAnalytic.X q 1 t‖) / 2 := by
        gcongr; exact (norm_sub_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ((B0 * (1 + |s.im|) ^ 2) * (B0 * (1 + |t.im|) ^ 2) +
            (B1 * (1 + |s.im|) ^ 2) * (B1 * (1 + |t.im|) ^ 2)) / 2 := by
        gcongr
        · exact hX0 q hq s (by linarith) (by linarith)
        · exact hX0 q hq t (by linarith) (by linarith)
        · exact hX1 q hq s (by linarith) (by linarith)
        · exact hX1 q hq t (by linarith) (by linarith)
      _ = _ := by dsimp [B]; ring
  have hk : ‖GouReflectedKernel.kernel q s t‖ ≤
      C * (q : ℝ) ^ ε * ((1 + |s.im|) * (1 + |t.im|)) ^ 3 :=
    (hK q hq s t hs ht).trans (by gcongr; exact height_product s t)
  have hxi := xiWeight_pos α.im
  rw [core, norm_mul, norm_mul]
  calc
    _ ≤ (A * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) *
          Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) *
        ((B * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2) *
          (C * (q : ℝ) ^ ε * ((1 + |s.im|) * (1 + |t.im|)) ^ 3)) := by
      gcongr
      exact hM s t α β hs ht hα0 hα1 hβ0 hβ1 him
    _ = A * B * C * xiWeight α.im * (q : ℝ) ^ ε *
        ((1 + |s.im|) ^ 6 * (1 + |t.im|) ^ 6 * Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) := by
        ring
    _ ≤ A * B * C * xiWeight α.im * (q : ℝ) ^ ε * (J * Real.exp (-(|s.im| + |t.im|))) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by ring

theorem weightedW_integrable {N η : ℝ} (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (q : ℕ) [NeZero q] {α β : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2)
    (hβ0 : 0 ≤ β.re) (hβ1 : β.re ≤ 1 / 2) (him : α.im + β.im = 0) :
    Integrable (weightedW N q η α β) := by
  obtain ⟨C, hC, hbd⟩ := core_decay_W hη hη1 (show (0 : ℝ) < 1 by norm_num)
  have hxi := xiWeight_pos α.im
  have hh := (GouExpEnvelope.pair_integrable (show (0 : ℝ) < 1 by norm_num)).const_mul
    (N ^ (1 + 2 * η - α.re - β.re) * (C * xiWeight α.im * (q : ℝ)))
  apply hh.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hp : Continuous (fun p : ℝ × ℝ => (N : ℂ) ^ (point η p.1 + point η p.2 - α - β)) := by
      apply Continuous.cpow continuous_const (by unfold point; fun_prop)
      intro _; exact Or.inl hN
    exact (hp.mul (doubleMellin_shifted_continuous hη hα1 hβ1)).mul (core_continuous q hη hη1)
  · exact Eventually.of_forall fun p => by
      have hn : ‖(N : ℂ) ^ (point η p.1 + point η p.2 - α - β)‖ = N ^ (1 + 2 * η - α.re - β.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN]
        congr 1
        simp only [Complex.sub_re, Complex.add_re, point_re]
        ring
      have hb := hbd q (NeZero.pos q) (point η p.1) (point η p.2) α β
        (point_re _ _) (point_re _ _) hα0 hα1 hβ0 hβ1 him
      simp only [point_im, Real.rpow_one] at hb
      unfold weightedW
      rw [mul_assoc, norm_mul, hn]
      simpa only [neg_one_mul, mul_assoc] using mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hN.le _)

theorem weightedW_eq_lineR (q : ℕ) [NeZero q] {N η : ℝ} (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    {α β : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2)
    (hβ0 : 0 ≤ β.re) (hβ1 : β.re ≤ 1 / 2) (him : α.im + β.im = 0) :
    (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 * (∫ p : ℝ × ℝ, weightedW N q η α β p) =
      betaFactor α β * (N : ℂ) ^ (1 - α - β) * lineR (α.re + β.re) (N / (q : ℝ)) (2 * η) q := by
  have hαβ : α + β = (((α.re + β.re : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp [him]
  have htrans (w u : ℝ) :
      weightedW N q η α β (shear (w, u)) =
        (N : ℂ) ^ (1 - α - β) * ((N / (q : ℝ) : ℝ) : ℂ) ^ (zline η w) *
          GouEulerKernel.D q (zline η w) *
          (doubleMellin (point η u - α) (1 + zline η w - point η u - β) *
            Complex.Gamma (1 - point η u) * Complex.Gamma (point η u - zline η w) /
            Complex.Gamma (1 - zline η w)) := by
    have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have ht : point η (-u + w) = 1 + zline η w - point η u := by
      unfold point zline; push_cast; ring
    have hz : point η u + point η (-u + w) - 1 = zline η w := by rw [ht]; ring
    have hst : point η u + point η (-u + w) - α - β = (1 - α - β) + zline η w := by
      rw [ht]; ring
    change (N : ℂ) ^ (point η u + point η (-u + w) - α - β) *
      doubleMellin (point η u - α) (point η (-u + w) - β) *
      core q (point η u) (point η (-u + w)) = _
    rw [core_eq q hη hη1 _ _ (point_re _ _) (point_re _ _), hz, hst, ht]
    rw [Complex.cpow_add _ _ (by exact_mod_cast hN.ne'),
      Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hN.le hq.le,
      Complex.ofReal_natCast, Complex.cpow_neg]
    rw [show 1 - (1 + zline η w - point η u) = point η u - zline η w by ring]
    ring
  have hinner (w : ℝ) :
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) * (∫ u : ℝ, weightedW N q η α β (shear (w, u))) =
        betaFactor α β * (N : ℂ) ^ (1 - α - β) * integrandR (α.re + β.re) (N / (q : ℝ)) q (zline η w) := by
    have hz : (zline η w).re = 2 * η := by simp [zline]
    have hh := weighted_mellin_barnes_W hη hη1 hz hα0 hα1 hβ0 hβ1 him
    simp_rw [htrans w]
    rw [integral_const_mul, mul_left_comm, hh, integrandR, ← hαβ]
    ring
  have hint := weightedW_integrable hN hη hη1 q hα0 hα1 hβ0 hβ1 him
  have hi := shear_preserving.integrable_comp_of_integrable hint
  have he := shear_preserving.integral_comp shear.measurableEmbedding (weightedW N q η α β)
  rw [← he]
  change Integrable (fun p : ℝ × ℝ => weightedW N q η α β (shear p)) (volume.prod volume) at hi
  change (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 *
    (∫ p : ℝ × ℝ, weightedW N q η α β (shear p) ∂(volume.prod volume)) = _
  rw [integral_prod _ hi, pow_two, mul_assoc, ← integral_const_mul]
  simp_rw [hinner]
  rw [integral_const_mul]
  unfold lineR zline
  ring

def T_W {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (α : ℂ) (N η : ℝ) (p : ℝ × ℝ) (y : ℝ) : ℂ :=
  twistIntegrandW χ α (scaled N (freq p)) (point η y)

theorem T_W_continuous (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {α : ℂ} (hα1 : α.re ≤ 1 / 2) {N η : ℝ} (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    Continuous (fun x : (ℝ × ℝ) × ℝ => T_W χ α N η x.1 x.2) := by
  unfold T_W twistIntegrandW gammaKernelW gammaKernel
  have hld : Continuous (fun x : (ℝ × ℝ) × ℝ => logDeriv χ.LFunction (point η x.2)) :=
    (GouMellinLaplace.logderiv_continuous hGRH q χ hη hη1).comp continuous_snd
  have hpoint : Continuous (fun x : (ℝ × ℝ) × ℝ => point η x.2 - α) := by unfold point; fun_prop
  have hG : Continuous (fun x : (ℝ × ℝ) × ℝ => Complex.Gamma (point η x.2 - α)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (GouGammaUniform.gamma_continuousAt (by simp [point]; linarith)).comp hpoint.continuousAt
  have hz : Continuous (fun x : (ℝ × ℝ) × ℝ => scaled N (freq x.1)) := by
    unfold scaled rate freq; fun_prop
  exact hld.neg.mul (hG.mul (hz.cpow hpoint.neg (fun x => Or.inl (by rw [scaled_re hN]; positivity))))

theorem T_W_bound (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ α : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 →
      ∀ N : ℝ, 0 < N → ∀ p : ℝ × ℝ, |freq p| ≤ 2 * Real.pi → ∀ y : ℝ,
        ‖T_W χ α N η p y‖ ≤
          K * (q : ℝ) * N ^ (1 / 2 + η - α.re) *
            ((1 + |α.im|) * Real.exp (Real.pi / 3 * |α.im|)) * Real.exp (-|y|) := by
  obtain ⟨A, hA, hG⟩ := gamma_strip_upper hη (show η ≤ 1 / 2 + η by linarith) (by linarith)
  obtain ⟨B, hB, hP⟩ := GouExpEnvelope.polynomial_decay 2 (c := Real.pi / 3) (b := 1)
    (by linarith [Real.pi_gt_three])
  let C := GouLogDerivBound.ldC η
  have hC : 0 < C := GouLogDerivBound.ldC_pos hη
  refine ⟨2 * C * A * B, by positivity, ?_⟩
  intro q _ χ hp α hα0 hα1 N hN p hfreq y
  let s := point η y
  let u := s - α
  have hs : s.re = 1 / 2 + η := point_re _ _
  have hi : s.im = y := point_im _ _
  have hur : u.re = 1 / 2 + η - α.re := by simp [u, hs]
  have hui : u.im = y - α.im := by simp [u, hi]
  have hn : 1 / 4 ≤ ‖s - 1‖ := by
    have hh := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re, hs, abs_of_neg (by linarith)] at hh
    linarith
  have hld : ‖logDeriv χ.LFunction s‖ ≤ 2 * C * (q : ℝ) * (1 + |y|) := by
    have hh := GouLogDerivBound.logDeriv_strip χ hp (hGRH q χ) hη (by rw [hs]) (by linarith) hn
    rw [hi] at hh
    have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hl := Real.log_le_sub_one_of_pos (show 0 < (q : ℝ) * (2 + |y|) by positivity)
    have hlog : Real.log ((q : ℝ) * (2 + |y|)) ≤ 2 * (q : ℝ) * (1 + |y|) := by
      nlinarith [mul_nonneg hq.le (abs_nonneg y)]
    exact hh.trans ((mul_le_mul_of_nonneg_left hlog hC.le).trans_eq (by ring))
  have hga := hG u (by rw [hur]; linarith) (by rw [hur]; linarith)
  rw [hui] at hga
  have hr := rate_power_bound hfreq u (by rw [hur]; linarith)
  rw [hui] at hr
  have hp1 : 1 + |y - α.im| ≤ (1 + |α.im|) * (1 + |y|) := by
    nlinarith [abs_sub y α.im, abs_nonneg y, abs_nonneg α.im]
  have htri : |y| - |α.im| ≤ |y - α.im| := by
    have hh := abs_add_le (y - α.im) α.im
    have he : y - α.im + α.im = y := by ring
    rw [he] at hh; linarith
  have hexp : Real.exp (-(Real.pi / 2) * |y - α.im|) * Real.exp (Real.pi / 6 * |y - α.im|) ≤
      Real.exp (Real.pi / 3 * |α.im|) * Real.exp (-(Real.pi / 3) * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  change ‖-logDeriv χ.LFunction s * (Complex.Gamma u * (scaled N (freq p)) ^ (-u))‖ ≤ _
  rw [GouMellinLaplace.scaled_power hN, norm_mul, norm_neg, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hN, hur]
  calc
    _ ≤ (2 * C * (q : ℝ) * (1 + |y|)) *
        ((A * (1 + |y - α.im|) * Real.exp (-(Real.pi / 2) * |y - α.im|)) *
          (N ^ (1 / 2 + η - α.re) * Real.exp (Real.pi / 6 * |y - α.im|))) := by gcongr
    _ = 2 * C * A * (q : ℝ) * N ^ (1 / 2 + η - α.re) * (1 + |y|) * (1 + |y - α.im|) *
        (Real.exp (-(Real.pi / 2) * |y - α.im|) * Real.exp (Real.pi / 6 * |y - α.im|)) := by ring
    _ ≤ 2 * C * A * (q : ℝ) * N ^ (1 / 2 + η - α.re) * (1 + |y|) * ((1 + |α.im|) * (1 + |y|)) *
        (Real.exp (Real.pi / 3 * |α.im|) * Real.exp (-(Real.pi / 3) * |y|)) := by gcongr
    _ = 2 * C * A * (q : ℝ) * N ^ (1 / 2 + η - α.re) *
        ((1 + |α.im|) * Real.exp (Real.pi / 3 * |α.im|)) *
        ((1 + |y|) ^ 2 * Real.exp (-(Real.pi / 3) * |y|)) := by ring
    _ ≤ 2 * C * A * (q : ℝ) * N ^ (1 / 2 + η - α.re) *
        ((1 + |α.im|) * Real.exp (Real.pi / 3 * |α.im|)) * (B * Real.exp (-|y|)) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hP |y| (abs_nonneg y)) (by positivity)
    _ = _ := by ring

def momentW (q : ℕ) [NeZero q] (N η : ℝ) (α β : ℂ) (k : ℝ × ℝ) : ℂ :=
  (N : ℂ) ^ (point η k.1 + point η k.2 - α - β) *
    doubleMellin (point η k.1 - α) (point η k.2 - β) *
    GouLogDerivative.logRatioSum q (point η k.1) (point η k.2)

set_option maxHeartbeats 1200000 in
theorem average_pairsW_eq_momentW (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 1 < q)
    {N η : ℝ} (hN : 32 ≤ N) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    {α β : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2) (hβ0 : 0 ≤ β.re) (hβ1 : β.re ≤ 1 / 2) :
    Integrable (momentW q N η α β) ∧
    average (fun p => pairsW q α β (scaled N (freq p))) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 * ∫ k : ℝ × ℝ, momentW q N η α β k := by
  have hN0 : 0 < N := by linarith
  let indiv : ∀ χ : DirichletCharacter ℂ q, (ℝ × ℝ) → ℂ := fun χ k =>
    (N : ℂ) ^ (point η k.1 + point η k.2 - α - β) *
      doubleMellin (point η k.1 - α) (point η k.2 - β) *
      logDeriv χ.LFunction (point η k.1) * logDeriv χ⁻¹.LFunction (point η k.2)
  let prodInt : ∀ χ : DirichletCharacter ℂ q, (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun χ p k =>
    phase p * T_W χ α N η p k.1 * T_W χ⁻¹ β N η p k.2
  have hprod_int (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
      Integrable (Function.uncurry (prodInt χ)) (box.prod volume) := by
    obtain ⟨K, hK, hb⟩ := T_W_bound hGRH hη hη1
    let C1 := K * (q : ℝ) * N ^ (1 / 2 + η - α.re) * ((1 + |α.im|) * Real.exp (Real.pi / 3 * |α.im|))
    let C2 := K * (q : ℝ) * N ^ (1 / 2 + η - β.re) * ((1 + |β.im|) * Real.exp (Real.pi / 3 * |β.im|))
    have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
    have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
    have hg : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (C1 * C2) * Real.exp (-(|x.2.1| + |x.2.2|)))
        (box.prod volume) :=
      (integrable_const (C1 * C2)).mul_prod
        (by simpa only [neg_one_mul] using GouExpEnvelope.pair_integrable (by norm_num : (0 : ℝ) < 1))
    apply hg.mono' ?_ ?_
    · have hc := T_W_continuous hGRH q χ hα1 hN0 hη hη1
      have hi := T_W_continuous hGRH q χ⁻¹ hβ1 hN0 hη hη1
      have hphase : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => phase x.1) := by unfold phase freq; fun_prop
      have hm : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1, x.2.1)) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hn : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1, x.2.2)) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hcc := Continuous.comp hc hm
      have hii := Continuous.comp hi hn
      have hc' : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => T_W χ α N η x.1 x.2.1) := by
        simpa only [Function.comp_def] using hcc
      have hi' : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => T_W χ⁻¹ β N η x.1 x.2.2) := by
        simpa only [Function.comp_def] using hii
      exact ((hphase.mul hc').mul hi').aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae freq_bound_ae] with x hx
      rcases x with ⟨p, k⟩
      change ‖phase p * T_W χ α N η p k.1 * T_W χ⁻¹ β N η p k.2‖ ≤ _
      dsimp only
      rw [norm_mul, norm_mul, phase_norm, one_mul]
      calc
        _ ≤ (C1 * Real.exp (-|k.1|)) * (C2 * Real.exp (-|k.2|)) :=
          mul_le_mul (hb q χ hp α hα0 hα1 N hN0 p hx k.1)
            (hb q χ⁻¹ hp.inv β hβ0 hβ1 N hN0 p hx k.2) (norm_nonneg _) (by positivity)
        _ = (C1 * C2) * Real.exp (-(|k.1| + |k.2|)) := by
          rw [show Real.exp (-(|k.1| + |k.2|)) = Real.exp (-|k.1|) * Real.exp (-|k.2|) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
  have hinner (χ : DirichletCharacter ℂ q) (k : ℝ × ℝ) :
      Complex.exp 20 / 4 * (∫ p, prodInt χ p k ∂box) = indiv χ k := by
    let s := point η k.1
    let t := point η k.2
    have hsa : 0 < (s - α).re := by simp [s, point]; linarith
    have htb : 0 < (t - β).re := by simp [t, point]; linarith
    change _ = (N : ℂ) ^ (s + t - α - β) * doubleMellin (s - α) (t - β) *
      logDeriv χ.LFunction s * logDeriv χ⁻¹.LFunction t
    rw [doubleMellin_eq_mixing hsa htb]
    unfold mixing
    simp only [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      have hr : rate (freq p) ≠ 0 := by
        intro he; have hh := rate_re (freq p); rw [he] at hh; norm_num at hh
      have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      change Complex.exp 20 / 4 * (phase p *
        (-logDeriv χ.LFunction s * (Complex.Gamma (s - α) * (scaled N (freq p)) ^ (-(s - α)))) *
        (-logDeriv χ⁻¹.LFunction t * (Complex.Gamma (t - β) * (scaled N (freq p)) ^ (-(t - β))))) = _
      dsimp only
      rw [GouMellinLaplace.scaled_power hN0, GouMellinLaplace.scaled_power hN0,
        show s + t - α - β = (s - α) + (t - β) by ring, Complex.cpow_add _ _ hnc,
        show -((s - α) + (t - β)) = -(s - α) + -(t - β) by ring, Complex.cpow_add _ _ hr]
      unfold phase
      ring
  have hindiv_int (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) : Integrable (indiv χ) :=
    (((hprod_int χ hp).integral_prod_right).const_mul (Complex.exp 20 / 4)).congr
      (Eventually.of_forall (hinner χ))
  have hmom_sum (k : ℝ × ℝ) : momentW q N η α β k =
      ∑ χ ∈ GouParityRecovery.prim q, χ (-1) * indiv χ k := by
    unfold momentW GouLogDerivative.logRatioSum indiv logDeriv
    simp only [Pi.div_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  have hmom_int : Integrable (momentW q N η α β) := by
    change Integrable (fun k => momentW q N η α β k)
    simp_rw [hmom_sum]
    exact integrable_finsetSum _ fun χ hχ => (hindiv_int χ (Finset.mem_filter.mp hχ).2).const_mul _
  refine ⟨hmom_int, ?_⟩
  have havg_indiv (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
      average (fun p => smoothedTwistW χ α (scaled N (freq p)) *
          smoothedTwistW χ⁻¹ β (scaled N (freq p))) =
        (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 * ∫ k : ℝ × ℝ, indiv χ k := by
    have hprod_eq (p : ℝ × ℝ) :
        smoothedTwistW χ α (scaled N (freq p)) * smoothedTwistW χ⁻¹ β (scaled N (freq p)) =
          (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 *
            ∫ k : ℝ × ℝ, T_W χ α N η p k.1 * T_W χ⁻¹ β N η p k.2 := by
      have hz : 0 < (scaled N (freq p)).re := by rw [scaled_re hN0]; positivity
      have h1 := (smoothedTwistW_line χ hp (hGRH q χ) hη (by linarith) hα0 hα1 hz).2
      have h2 := (smoothedTwistW_line χ⁻¹ hp.inv (hGRH q χ⁻¹) hη (by linarith) hβ0 hβ1 hz).2
      simp only [if_neg (GouRatioBounds.primitive_nontrivial hq hp),
        if_neg (GouRatioBounds.primitive_nontrivial hq hp.inv), sub_zero] at h1 h2
      rw [h1, h2, Complex.real_smul, Complex.real_smul]
      have hpm := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (T_W χ α N η p) (T_W χ⁻¹ β N η p)
      change _ = (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 *
        ∫ k : ℝ × ℝ, T_W χ α N η p k.1 * T_W χ⁻¹ β N η p k.2 ∂(volume.prod volume)
      rw [hpm]
      change _ = (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 *
        ((∫ y : ℝ, twistIntegrandW χ α (scaled N (freq p)) (vertical (1 / 2 + η) y)) *
          (∫ y : ℝ, twistIntegrandW χ⁻¹ β (scaled N (freq p)) (vertical (1 / 2 + η) y)))
      ring
    unfold GouAveraging.average
    simp_rw [hprod_eq]
    have he (p : ℝ × ℝ) :
        phase p * ((((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 *
          ∫ k : ℝ × ℝ, T_W χ α N η p k.1 * T_W χ⁻¹ β N η p k.2) =
        (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 * ∫ k : ℝ × ℝ, prodInt χ p k := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun k => by dsimp [prodInt]; ring
    simp_rw [he]
    rw [integral_const_mul, mul_left_comm, integral_integral_swap (hprod_int χ hp),
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall (hinner χ))
  have hci (χ : DirichletCharacter ℂ q) :
      Integrable (fun p => phase p * (χ (-1) * smoothedTwistW χ α (scaled N (freq p)) *
        smoothedTwistW χ⁻¹ β (scaled N (freq p)))) box := by
    apply continuous_box_integrable
    have hf : Continuous freq := by unfold freq; fun_prop
    exact (show Continuous phase by unfold phase freq; fun_prop).mul
      (((continuous_smoothedW q χ hα0 hN).comp hf |>.const_mul _).mul
        ((continuous_smoothedW q χ⁻¹ hβ0 hN).comp hf))
  unfold GouAveraging.average
  simp_rw [pairsW_eq, Finset.mul_sum]
  rw [integral_finsetSum _ (fun χ _ => hci χ), Finset.mul_sum]
  simp_rw [hmom_sum]
  rw [integral_finsetSum (GouParityRecovery.prim q)
    (fun χ hχ => (hindiv_int χ (Finset.mem_filter.mp hχ).2).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [integral_const_mul]
  have he : (∫ p, phase p * (χ (-1) * smoothedTwistW χ α (scaled N (freq p)) *
        smoothedTwistW χ⁻¹ β (scaled N (freq p))) ∂box) =
      χ (-1) * (∫ p, phase p * (smoothedTwistW χ α (scaled N (freq p)) *
        smoothedTwistW χ⁻¹ β (scaled N (freq p))) ∂box) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  rw [he, mul_left_comm]
  have hh := havg_indiv χ (Finset.mem_filter.mp hχ).2
  unfold GouAveraging.average at hh
  rw [hh]
  ring

theorem uniform_difference_W (hGRH : GouRatioBounds.GRH) {ω : ℝ} (hω : ω ≤ 1 / 2)
    (hRC : GouRatiosInput.RC ω) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ N : ℝ, 32 ≤ N →
        ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
          ‖average (fun p => pairsW q α β (scaled N (freq p))) -
              betaFactor α β * (N : ℂ) ^ (1 - α - β) * (GouConductorProjection.count q : ℂ) *
                lineR (α.re + β.re) (N / (q : ℝ)) (2 * η) q‖ ≤
            C * xiWeight α.im * N ^ (1 + 2 * η) * (q : ℝ) ^ (1 - ω + 105 * η + ε) := by
  obtain ⟨a, ha, hb⟩ := integrated_RC_W hGRH hω hRC
  refine ⟨min a (1 / 16), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro η hη hηa ε hε
  have hη1 : η ≤ 1 / 16 := (hηa.trans_le (min_le_right _ _)).le
  obtain ⟨A, hA, hR⟩ := hb η hη (hηa.trans_le (min_le_left _ _)) ε hε
  obtain ⟨B, hB, hD⟩ := integrated_delta_W hη hη1 hε
  refine ⟨A + B, by positivity, ?_⟩
  intro q _ hq N hN α β hα0 hα1 hβ0 hβ1 him
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hxi := xiWeight_pos α.im
  obtain ⟨hmom_int, havg⟩ := average_pairsW_eq_momentW hGRH q (by omega) hN hη hη1 hα0 hα1 hβ0 hβ1
  have hline := weightedW_eq_lineR q hN0 hη hη1 hα0 hα1 hβ0 hβ1 him
  have he : betaFactor α β * (N : ℂ) ^ (1 - α - β) * (GouConductorProjection.count q : ℂ) *
      lineR (α.re + β.re) (N / (q : ℝ)) (2 * η) q =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 *
        ((GouConductorProjection.count q : ℂ) * ∫ p : ℝ × ℝ, weightedW N q η α β p) := by
    linear_combination -(GouConductorProjection.count q : ℂ) * hline
  have hw_int : Integrable (fun p => (GouConductorProjection.count q : ℂ) * weightedW N q η α β p) :=
    (weightedW_integrable hN0 hη hη1 q hα0 hα1 hβ0 hβ1 him).const_mul _
  have hdelta_int : Integrable (deltaW q η α β) := by
    obtain ⟨C0, _, hb0⟩ := weighted_delta_bound_W hη hη1 (show (0 : ℝ) < 1 by norm_num)
    apply ((GouExpEnvelope.pair_integrable (show (0 : ℝ) < 1 by norm_num)).const_mul
      (C0 * xiWeight α.im * (q : ℝ))).mono'
    · have hX (e : ℕ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
          Continuous (fun p => GouMainAnalytic.X q e (point η (f p))) := by
        apply continuous_iff_continuousAt.mpr; intro p
        exact (GouMainAnalytic.X_diff q e (NeZero.pos q) _ (by rw [point_re]; linarith)
          (by rw [point_re]; linarith)).continuousAt.comp (by unfold point; fun_prop)
      unfold deltaW deltaMain sumX
      exact (doubleMellin_shifted_continuous hη hα1 hβ1).mul
        ((((hX 0 Prod.fst continuous_fst).mul (hX 0 Prod.snd continuous_snd)).add
          ((hX 1 Prod.fst continuous_fst).mul (hX 1 Prod.snd continuous_snd))).const_mul _ |>.mul
          (kernel_continuous q hη hη1)) |>.aestronglyMeasurable
    · exact Eventually.of_forall fun p => by
        simpa only [deltaW, point_im, Real.rpow_one, neg_one_mul] using
          hb0 q (point η p.1) (point η p.2) α β (point_re _ _) (point_re _ _) hα0 hα1 hβ0 hβ1 him
  have herror_int : Integrable (errorW q η α β) := by
    have h1 := (average_pairsW_eq_momentW hGRH q (by omega) (show (32 : ℝ) ≤ 32 by norm_num)
      hη hη1 hα0 hα1 hβ0 hβ1).1
    have hpow_ne : ((32 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hmul_int : Integrable (fun p : ℝ × ℝ =>
        ((32 : ℝ) : ℂ) ^ (-(point η p.1 + point η p.2 - α - β)) * momentW q 32 η α β p) := by
      have hnorm_c : ∀ p : ℝ × ℝ, ‖((32 : ℝ) : ℂ) ^ (-(point η p.1 + point η p.2 - α - β))‖ =
          (32 : ℝ) ^ (-(1 + 2 * η - α.re - β.re)) := fun p => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        congr 1; simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, point_re]; ring
      apply (h1.norm.const_mul ((32 : ℝ) ^ (-(1 + 2 * η - α.re - β.re)))).mono'
      · have hc : Continuous (fun p : ℝ × ℝ => ((32 : ℝ) : ℂ) ^ (-(point η p.1 + point η p.2 - α - β))) := by
          apply Continuous.cpow continuous_const (by unfold point; fun_prop)
          intro _; exact Or.inl (by norm_num)
        exact hc.aestronglyMeasurable.mul h1.aestronglyMeasurable
      · exact Eventually.of_forall fun p => by rw [norm_mul, hnorm_c]
    have h1_int : Integrable (momentW q 1 η α β) := by
      apply hmul_int.congr
      exact Eventually.of_forall fun p => by
        dsimp only
        unfold momentW
        rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hpow_ne, neg_add_cancel,
          Complex.cpow_zero, Complex.ofReal_one, Complex.one_cpow, one_mul]
    have hh := h1_int.sub (((weightedW_integrable (N := 1) (by norm_num) hη hη1 q hα0 hα1 hβ0 hβ1 him).const_mul (GouConductorProjection.count q : ℂ)).add hdelta_int)
    apply hh.congr
    exact Eventually.of_forall fun p => by
      dsimp only [Pi.sub_apply, Pi.add_apply]
      unfold errorW momentW weightedW deltaW
      rw [parity_decomposition]
      norm_num only [Complex.ofReal_one, Complex.one_cpow, one_mul]
      ring
  have hdiff : ‖(∫ p : ℝ × ℝ, momentW q N η α β p) -
      (GouConductorProjection.count q : ℂ) * (∫ p : ℝ × ℝ, weightedW N q η α β p)‖ ≤
      N ^ (1 + 2 * η) * ((∫ p : ℝ × ℝ, ‖errorW q η α β p‖) + (∫ p : ℝ × ℝ, ‖deltaW q η α β p‖)) := by
    rw [← integral_const_mul, ← integral_sub hmom_int hw_int]
    calc
      _ ≤ ∫ p : ℝ × ℝ, ‖momentW q N η α β p -
            (GouConductorProjection.count q : ℂ) * weightedW N q η α β p‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, N ^ (1 + 2 * η) * (‖errorW q η α β p‖ + ‖deltaW q η α β p‖) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((herror_int.norm.add hdelta_int.norm).const_mul _)
        exact Eventually.of_forall fun p => by
          have heq : momentW q N η α β p -
              (GouConductorProjection.count q : ℂ) * weightedW N q η α β p =
              (N : ℂ) ^ (point η p.1 + point η p.2 - α - β) * (errorW q η α β p + deltaW q η α β p) := by
            unfold momentW weightedW errorW deltaW
            rw [parity_decomposition]
            ring
          dsimp only [Pi.add_apply]
          rw [heq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
          have hre : (point η p.1 + point η p.2 - α - β).re = 1 + 2 * η - α.re - β.re := by
            simp only [Complex.sub_re, Complex.add_re, point_re]; ring
          rw [hre]
          have hpow : N ^ (1 + 2 * η - α.re - β.re) ≤ N ^ (1 + 2 * η) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          exact mul_le_mul hpow (norm_add_le _ _) (norm_nonneg _) (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [integral_const_mul, integral_add herror_int.norm hdelta_int.norm]
  have hd : (∫ p : ℝ × ℝ, ‖deltaW q η α β p‖) ≤
      B * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε) :=
    (hD q α β hα0 hα1 hβ0 hβ1 him).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith))
        (by positivity))
  rw [havg, he, ← mul_sub, norm_mul]
  calc
    _ ≤ 1 * ‖(∫ p : ℝ × ℝ, momentW q N η α β p) -
          (GouConductorProjection.count q : ℂ) * (∫ p : ℝ × ℝ, weightedW N q η α β p)‖ :=
      mul_le_mul_of_nonneg_right GouPrimitiveApprox.constant_bound (norm_nonneg _)
    _ ≤ N ^ (1 + 2 * η) * ((∫ p : ℝ × ℝ, ‖errorW q η α β p‖) + (∫ p : ℝ × ℝ, ‖deltaW q η α β p‖)) := by
      simpa only [one_mul] using hdiff
    _ ≤ N ^ (1 + 2 * η) * (A * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε) +
          B * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε)) := by
      gcongr
      exact hR q hq α β hα0 hα1 hβ0 hβ1 him
    _ = _ := by ring

end
end GouComplexWeights
