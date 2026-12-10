import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget.ReflectedShift1

namespace SmallCondParityReflected

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

/-! ### Section 6: 2D integrability, 1D vertical Cauchy shift, and main assembly -/

lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (-a * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) (0 : ℝ)).congr_fun
      (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Iic (0 : ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp : Integrable (fun y : ℝ => (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => Real.exp (-a * |t|)) (-y)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (.of_forall fun y => ?_)
    by_cases hy : y < 0
    · have hy1 : y ∈ Iio (0 : ℝ) := hy
      have hy2 : -y ∈ Ioi (0 : ℝ) := neg_pos.mpr hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
    · have hy1 : y ∉ Iio (0 : ℝ) := hy
      have hy2 : -y ∉ Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  simpa [compl_Ioi] using hpos.union hneg

lemma integrable_exp_prod_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-a * |p.1|) * Real.exp (-b * |p.1 + p.2|)) := by
  let g : ℝ × ℝ → ℝ := fun p => Real.exp (-a * |p.1|) * Real.exp (-b * |p.1 + p.2|)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_snd).abs))
  have hint_a : Integrable (fun u : ℝ => Real.exp (-a * |u|)) := integrable_exp_neg_abs ha
  have hint_b : Integrable (fun w : ℝ => Real.exp (-b * |w|)) := integrable_exp_neg_abs hb
  have hinner_int : ∀ u : ℝ, Integrable (fun v : ℝ => g (u, v)) :=
    fun u => (hint_b.comp_add_left u).const_mul (Real.exp (-a * |u|))
  have hinner_norm : ∀ u : ℝ, (∫ v : ℝ, ‖g (u, v)‖) =
      Real.exp (-a * |u|) * (∫ w : ℝ, Real.exp (-b * |w|)) := by
    intro u
    have heq : (fun v : ℝ => ‖g (u, v)‖) = fun v : ℝ => g (u, v) := by
      funext v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [heq]
    change (∫ v : ℝ, Real.exp (-a * |u|) * Real.exp (-b * |u + v|)) = _
    rw [integral_const_mul, integral_add_left_eq_self (fun w : ℝ => Real.exp (-b * |w|)) u]
  change Integrable g (volume.prod volume)
  rw [integrable_prod_iff hg_cont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hinner_int, ?_⟩
  simp_rw [hinner_norm]
  exact hint_a.mul_const _

lemma integrable_exp_prod_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-a * |p.2|) * Real.exp (-b * |p.1 + p.2|)) := by
  let g1 : ℝ × ℝ → ℝ := fun p => Real.exp (-a * |p.1|) * Real.exp (-b * |p.1 + p.2|)
  let g2 : ℝ × ℝ → ℝ := fun p => Real.exp (-a * |p.2|) * Real.exp (-b * |p.1 + p.2|)
  have h1 : Integrable g1 := integrable_exp_prod_left ha hb
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
    Measure.measurePreserving_swap
  have hcomp_eq : g2 = g1 ∘ Prod.swap := by
    funext p
    dsimp [g1, g2]
    rw [add_comm]
  rw [show (fun p : ℝ × ℝ => Real.exp (-a * |p.2|) * Real.exp (-b * |p.1 + p.2|)) = g2 from rfl,
    hcomp_eq]
  exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1

lemma poly_exp_absorb (x y : ℝ) :
    (1 + |x|) * (1 + |y|) * Real.exp (-Real.pi * |x|) * Real.exp (-(1 / 2) * |x + y|) ≤
      20 * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|)) := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hxy0 : 0 ≤ |x + y| := abs_nonneg (x + y)
  have hy_le : |y| ≤ |x| + |x + y| := by
    have h := abs_add_le (x + y) (-x)
    have heq : (x + y) + -x = y := by ring
    rw [heq, abs_neg] at h
    linarith
  have h1y : 1 + |y| ≤ (1 + |x|) * (1 + |x + y|) := by nlinarith
  have h1x : 1 + |x| ≤ 2 * Real.exp |x| := by
    have h1 := Real.add_one_le_exp |x|
    have h2 : 1 ≤ Real.exp |x| := Real.one_le_exp hx0
    linarith
  have h1x_sq : (1 + |x|) ^ 2 ≤ 4 * Real.exp (2 * |x|) := by
    calc (1 + |x|) ^ 2 ≤ (2 * Real.exp |x|) ^ 2 := pow_le_pow_left₀ (by positivity) h1x 2
      _ = 4 * (Real.exp |x|) ^ 2 := by ring
      _ = 4 * Real.exp (2 * |x|) := by rw [← Real.exp_nat_mul]; norm_num
  have h1xy : 1 + |x + y| ≤ 5 * Real.exp ((1 / 4) * |x + y|) := by
    have h1 := Real.add_one_le_exp ((1 / 4) * |x + y|)
    have h2 : 1 ≤ Real.exp ((1 / 4) * |x + y|) := Real.one_le_exp (by positivity)
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_x : Real.exp (2 * |x|) * Real.exp (-Real.pi * |x|) ≤ Real.exp (-|x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_xy : Real.exp ((1 / 4) * |x + y|) * Real.exp (-(1 / 2) * |x + y|) =
      Real.exp (-(1 / 4) * |x + y|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoly : (1 + |x|) * (1 + |y|) ≤ 20 * (Real.exp (2 * |x|) * Real.exp ((1 / 4) * |x + y|)) := by
    calc (1 + |x|) * (1 + |y|)
        ≤ (1 + |x|) * ((1 + |x|) * (1 + |x + y|)) :=
          mul_le_mul_of_nonneg_left h1y (by positivity)
      _ = (1 + |x|) ^ 2 * (1 + |x + y|) := by ring
      _ ≤ (4 * Real.exp (2 * |x|)) * (5 * Real.exp ((1 / 4) * |x + y|)) :=
          mul_le_mul h1x_sq h1xy (by positivity) (by positivity)
      _ = 20 * (Real.exp (2 * |x|) * Real.exp ((1 / 4) * |x + y|)) := by ring
  calc (1 + |x|) * (1 + |y|) * Real.exp (-Real.pi * |x|) * Real.exp (-(1 / 2) * |x + y|)
      ≤ (20 * (Real.exp (2 * |x|) * Real.exp ((1 / 4) * |x + y|))) *
          Real.exp (-Real.pi * |x|) * Real.exp (-(1 / 2) * |x + y|) := by gcongr
    _ = 20 * ((Real.exp (2 * |x|) * Real.exp (-Real.pi * |x|)) *
          (Real.exp ((1 / 4) * |x + y|) * Real.exp (-(1 / 2) * |x + y|))) := by ring
    _ ≤ 20 * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|)) := by
        rw [hexp_xy]
        gcongr

lemma exp_dom_le_left (x y : ℝ) :
    Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
      Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤
      2 * Real.exp (-(1 / 4) * |x|) := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hxy0 : 0 ≤ |x + y| := abs_nonneg (x + y)
  have h1 : Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) ≤ Real.exp (-(1 / 4) * |x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hx_tri : |x| ≤ |x + y| + |y| := by
    have h := abs_add_le (x + y) (-y)
    have heq : (x + y) + -y = x := by ring
    rw [heq, abs_neg] at h
    exact h
  have h2 : Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤ Real.exp (-(1 / 4) * |x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

lemma vertical_line_shift
    {U : Set ℂ} {f : ℂ → ℂ} {σ₀ σ₁ C α : ℝ}
    (hα : 0 < α)
    (hsubU : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ U)
    (hdiff : DifferentiableOn ℂ f U)
    (hbound : ∀ σ y : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-α * |y|)) :
    (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I) := by
  have hcont_line : ∀ σ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      Continuous (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hlo hhi
    exact hdiff.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y => hsubU _ (by simp [hlo]) (by simp [hhi]))
  have hint_line : ∀ σ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      Integrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hlo hhi
    exact ((integrable_exp_neg_abs hα).const_mul C).mono'
      (hcont_line σ hlo hhi).aestronglyMeasurable
      (Eventually.of_forall fun y => hbound σ y hlo hhi)
  have hint0 : Integrable (fun y : ℝ => f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    hint_line σ₀ (min_le_left _ _) (le_max_left _ _)
  have hint1 : Integrable (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) :=
    hint_line σ₁ (min_le_right _ _) (le_max_right _ _)
  let Hbot : ℕ → ℂ := fun n =>
    ∫ σ in σ₀..σ₁, f ((σ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I)
  let Htop : ℕ → ℂ := fun n =>
    ∫ σ in σ₀..σ₁, f ((σ : ℂ) + (((n : ℝ) : ℝ) : ℂ) * Complex.I)
  let V1 : ℕ → ℂ := fun n =>
    ∫ y in (-(n : ℝ))..(n : ℝ), f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
  let V0 : ℕ → ℂ := fun n =>
    ∫ y in (-(n : ℝ))..(n : ℝ), f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
  have hrect : ∀ n : ℕ, (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n = 0 := by
    intro n
    let z0 : ℂ := (σ₀ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I
    let w0 : ℂ := (σ₁ : ℂ) + (((n : ℝ) : ℝ) : ℂ) * Complex.I
    have hzre : z0.re = σ₀ := by simp [z0]
    have hzim : z0.im = -(n : ℝ) := by simp [z0]
    have hwre : w0.re = σ₁ := by simp [w0]
    have hwim : w0.im = (n : ℝ) := by simp [w0]
    have hsub : uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im ⊆ U := by
      rintro s ⟨hre, _⟩
      rw [hzre, hwre, Set.uIcc] at hre
      exact hsubU s hre.1 hre.2
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z0 w0 (hdiff.mono hsub)
    simpa [Hbot, Htop, V1, V0, hzre, hzim, hwre, hwim] using h0
  have hhoriz : ∀ c : ℝ, |c| = 1 →
      Tendsto (fun n : ℕ => ∫ σ in σ₀..σ₁, f ((σ : ℂ) + ((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))
        atTop (nhds 0) := by
    intro c hc
    refine squeeze_zero_norm
      (a := fun n : ℕ => (C * |σ₁ - σ₀|) * Real.exp (-α * (n : ℝ))) ?_ ?_
    · intro n
      have hb : ∀ σ ∈ Set.uIoc σ₀ σ₁,
          ‖f ((σ : ℂ) + ((c * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-α * (n : ℝ)) := by
        intro σ hσ
        have hmem := Set.uIoc_subset_uIcc hσ
        rw [Set.uIcc] at hmem
        have hstep := hbound σ (c * (n : ℝ)) hmem.1 hmem.2
        have hcn : |c * (n : ℝ)| = (n : ℝ) := by
          rw [abs_mul, hc, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        rwa [hcn] at hstep
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      simpa [mul_assoc, mul_left_comm, mul_comm] using hi
    · have hexp : Tendsto (fun n : ℕ => Real.exp (-α * (n : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -α < 0))
      simpa using hexp.const_mul (C * |σ₁ - σ₀|)
  have hHbot : Tendsto Hbot atTop (nhds 0) := by
    have h1 := hhoriz (-1) (by norm_num)
    simpa [Hbot] using h1
  have hHtop : Tendsto Htop atTop (nhds 0) := by
    have h1 := hhoriz 1 (by norm_num)
    simpa [Htop] using h1
  have hV1 : Tendsto V1 atTop (nhds (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint1
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hV0 : Tendsto V0 atTop (nhds (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint0
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hcomb :
      Tendsto (fun n : ℕ => (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n) atTop
        (nhds (Complex.I • (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)))) := by
    have h1 := ((hHbot.sub hHtop).add (hV1.const_smul Complex.I)).sub (hV0.const_smul Complex.I)
    simpa using h1
  have hzero :
      Tendsto (fun n : ℕ => (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n)
        atTop (nhds 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have heqI : Complex.I • (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I • (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  simp only [smul_eq_mul] at heqI
  exact (mul_left_cancel₀ Complex.I_ne_zero heqI).symm

noncomputable def Gfn (s t : ℂ) : ℂ :=
  let z := s + t - 1
  (Real.pi : ℂ) * Rfn s t * (riemannZeta z * riemannZeta (1 + z) / z) *
    ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
    mellin wFn (s + t + 1)

noncomputable def Kfn (N : ℕ) (s t : ℂ) : ℂ :=
  (N : ℂ) ^ (s + t - 1) * Sfn N (s + t - 1) * Gfn s t

def Strip : Set ℂ := {w : ℂ | 1 / 2 < w.re ∧ w.re < 5 / 8}

lemma differentiableAt_Rfn_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ (fun u : ℂ => Rfn u t) s := by
  have hs_pos : 0 < s.re := by linarith [hs.1]
  have ht_pos : 0 < t.re := by linarith [ht.1]
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hGt_ne : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht_pos
  have hst_ne : s + t ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [hs.1, ht.1])
  have dGs1 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u + 1 / 2)) s :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith [hs.1])).comp s
      (differentiableAt_id.add_const (1 / 2 : ℂ))
  have dGs : DifferentiableAt ℂ Complex.Gamma s := differentiableAt_Gamma_of_re_pos hs_pos
  change DifferentiableAt ℂ (fun u : ℂ =>
    Complex.Gamma (u + 1 / 2) * Complex.Gamma (t + 1 / 2) /
      (Complex.Gamma u * Complex.Gamma t * (u + t))) s
  refine (dGs1.mul (differentiableAt_const _)).div ?_
    (mul_ne_zero (mul_ne_zero hGs_ne hGt_ne) hst_ne)
  exact (dGs.mul (differentiableAt_const _)).mul (differentiableAt_id.add_const t)

lemma differentiableAt_zetaPair_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ
      (fun u : ℂ => riemannZeta (u + t - 1) * riemannZeta (1 + (u + t - 1)) / (u + t - 1)) s := by
  have hz_pos : 0 < (s + t - 1).re := by simp; linarith [hs.1, ht.1]
  have hz_ne0 : s + t - 1 ≠ 0 := Complex.ne_zero_of_re_pos hz_pos
  have hz_ne1 : s + t - 1 ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [hs.2, ht.2]
  have h1z_ne1 : 1 + (s + t - 1) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [hs.1, ht.1]
  have dz : DifferentiableAt ℂ (fun u : ℂ => u + t - 1) s :=
    (differentiableAt_id.add_const t).sub_const 1
  have dZ1 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + t - 1)) s :=
    (differentiableAt_riemannZeta hz_ne1).comp s dz
  have dZ2 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + (u + t - 1))) s :=
    (differentiableAt_riemannZeta h1z_ne1).comp s ((differentiableAt_const (1 : ℂ)).add dz)
  exact (dZ1.mul dZ2).div dz hz_ne0

lemma differentiableAt_sinSum_left {s t : ℂ} (hs : s ∈ Strip) :
    DifferentiableAt ℂ
      (fun u : ℂ => (Complex.sin ((Real.pi : ℂ) * u))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) s := by
  have hsin_s : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 :=
    sin_pi_mul_ne_zero (by linarith [hs.1]) (by linarith [hs.2])
  have h1 : DifferentiableAt ℂ (fun u : ℂ => Complex.sin ((Real.pi : ℂ) * u)) s :=
    (differentiableAt_id.const_mul (Real.pi : ℂ)).csin
  exact (h1.inv hsin_s).add (differentiableAt_const _)

lemma differentiableAt_mellin_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ (fun u : ℂ => mellin wFn (u + t + 1)) s :=
  (mellin_wFn_differentiableAt (by simp; linarith [hs.1, ht.1])).comp s
    ((differentiableAt_id.add_const t).add_const 1)

lemma differentiableAt_Gfn_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ (fun u : ℂ => Gfn u t) s := by
  have dR := differentiableAt_Rfn_left hs ht
  have dZ := differentiableAt_zetaPair_left hs ht
  have dSin := differentiableAt_sinSum_left (t := t) hs
  have dMel := differentiableAt_mellin_left hs ht
  have h1 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) * Rfn u t) s :=
    (differentiableAt_const (Real.pi : ℂ)).mul dR
  have h2 : DifferentiableAt ℂ (fun u : ℂ =>
      (Real.pi : ℂ) * Rfn u t *
        (riemannZeta (u + t - 1) * riemannZeta (1 + (u + t - 1)) / (u + t - 1))) s :=
    h1.mul dZ
  have h3 : DifferentiableAt ℂ (fun u : ℂ =>
      (Real.pi : ℂ) * Rfn u t *
        (riemannZeta (u + t - 1) * riemannZeta (1 + (u + t - 1)) / (u + t - 1)) *
        ((Complex.sin ((Real.pi : ℂ) * u))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹)) s :=
    h2.mul dSin
  exact h3.mul dMel

lemma differentiableOn_Kfn_left {N : ℕ} (hN : 2 ≤ N) {t : ℂ} (ht : t ∈ Strip) :
    DifferentiableOn ℂ (fun s => Kfn N s t) Strip := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  intro s hs
  have hz_pos : 0 < (s + t - 1).re := by simp; linarith [hs.1, ht.1]
  have dz : DifferentiableAt ℂ (fun u : ℂ => u + t - 1) s :=
    (differentiableAt_id.add_const t).sub_const 1
  have dN : DifferentiableAt ℂ (fun u : ℂ => (N : ℂ) ^ (u + t - 1)) s :=
    dz.const_cpow (Or.inl hN0)
  have dS : DifferentiableAt ℂ (fun u : ℂ => Sfn N (u + t - 1)) s :=
    ((differentiableOn_Sfn N).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_pos)).comp s dz
  have dG : DifferentiableAt ℂ (fun u : ℂ => Gfn u t) s := differentiableAt_Gfn_left hs ht
  change DifferentiableWithinAt ℂ (fun u : ℂ => (N : ℂ) ^ (u + t - 1) * Sfn N (u + t - 1) * Gfn u t) Strip s
  exact ((dN.mul dS).mul dG).differentiableWithinAt

lemma Kfn_symm (N : ℕ) (s t : ℂ) : Kfn N s t = Kfn N t s := by
  unfold Kfn Gfn Rfn
  have h1 : s + t = t + s := add_comm s t
  rw [h1]
  ring

lemma differentiableOn_Kfn_right {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : s ∈ Strip) :
    DifferentiableOn ℂ (fun t => Kfn N s t) Strip := by
  have heq : (fun t => Kfn N s t) = fun t => Kfn N t s := funext fun t => Kfn_symm N s t
  rw [heq]
  exact differentiableOn_Kfn_left hN hs

lemma continuous_Kfn_lines {N : ℕ} (hN : 2 ≤ N) {σ τ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 5 / 8) (hτ0 : 1 / 2 < τ) (hτ1 : τ < 5 / 8) :
    Continuous (fun p : ℝ × ℝ =>
      Kfn N ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let s : ℝ × ℝ → ℂ := fun p => (σ : ℂ) + (p.1 : ℂ) * Complex.I
  let t : ℝ × ℝ → ℂ := fun p => (τ : ℂ) + (p.2 : ℂ) * Complex.I
  let z : ℝ × ℝ → ℂ := fun p => s p + t p - 1
  have hs_cont : Continuous s :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have ht_cont : Continuous t :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hz_cont : Continuous z := (hs_cont.add ht_cont).sub continuous_const
  have hN_cont : Continuous (fun p => (N : ℂ) ^ (z p)) :=
    continuous_const.cpow hz_cont fun _ => Or.inl (by simp; omega)
  have hS_cont : Continuous (fun p => Sfn N (z p)) :=
    (differentiableOn_Sfn N).continuousOn.comp_continuous hz_cont fun p => by
      change 0 < (z p).re; simp [z, s, t]; linarith
  have hGs1 : Continuous (fun p => Complex.Gamma (s p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [s]; linarith)).continuousAt.comp
        (f := fun q => s q + 1 / 2) (hs_cont.add continuous_const).continuousAt
  have hGt1 : Continuous (fun p => Complex.Gamma (t p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [t]; linarith)).continuousAt.comp
        (f := fun q => t q + 1 / 2) (ht_cont.add continuous_const).continuousAt
  have hGs : Continuous (fun p => Complex.Gamma (s p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [s]; linarith)).continuousAt.comp
        (f := s) hs_cont.continuousAt
  have hGt : Continuous (fun p => Complex.Gamma (t p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [t]; linarith)).continuousAt.comp
        (f := t) ht_cont.continuousAt
  have hR_cont : Continuous (fun p => Rfn (s p) (t p)) := by
    unfold Rfn
    refine (hGs1.mul hGt1).div ((hGs.mul hGt).mul (hs_cont.add ht_cont)) fun p => ?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [s]; linarith)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [t]; linarith)
    · exact Complex.ne_zero_of_re_pos (by simp [s, t]; linarith)
  have hZ1 : Continuous (fun p => riemannZeta (z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp [z, s, t] at this; linarith).continuousAt.comp
        (f := z) hz_cont.continuousAt
  have hZ2 : Continuous (fun p => riemannZeta (1 + z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp [z, s, t] at this; linarith).continuousAt.comp
        (f := fun q => 1 + z q) (continuous_const.add hz_cont).continuousAt
  have hZ_cont : Continuous (fun p => riemannZeta (z p) * riemannZeta (1 + z p) / z p) :=
    (hZ1.mul hZ2).div hz_cont fun p => Complex.ne_zero_of_re_pos (by simp [z, s, t]; linarith)
  have hSin1 : Continuous (fun p => (Complex.sin ((Real.pi : ℂ) * s p))⁻¹) :=
    (Complex.continuous_sin.comp (continuous_const.mul hs_cont)).inv₀ fun p =>
      sin_pi_mul_ne_zero (by simp [s]; linarith) (by simp [s]; linarith)
  have hSin2 : Continuous (fun p => (Complex.sin ((Real.pi : ℂ) * t p))⁻¹) :=
    (Complex.continuous_sin.comp (continuous_const.mul ht_cont)).inv₀ fun p =>
      sin_pi_mul_ne_zero (by simp [t]; linarith) (by simp [t]; linarith)
  have hMel : Continuous (fun p => mellin wFn (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (mellin_wFn_differentiableAt (by simp [s, t]; linarith)).continuousAt.comp
        (f := fun q => s q + t q + 1) ((hs_cont.add ht_cont).add continuous_const).continuousAt
  have hG_cont : Continuous (fun p => Gfn (s p) (t p)) :=
    ((((continuous_const.mul hR_cont).mul hZ_cont).mul (hSin1.add hSin2)).mul hMel)
  exact (hN_cont.mul hS_cont).mul hG_cont

lemma norm_Kfn_le {N : ℕ} (hN : 2 ≤ N) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℂ,
      (1 + δ₀) / 2 ≤ s.re → s.re ≤ 9 / 16 →
      (1 + δ₀) / 2 ≤ t.re → t.re ≤ 9 / 16 →
      ‖Kfn N s t‖ ≤ M *
        (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|) +
          Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by
  let Cbase : ℝ := (N : ℝ) * CS N * Real.pi * betaConst ^ 2 *
    ((8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹)) * mellinConst
  have hCbase : 0 ≤ Cbase := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hcs := CS_nonneg N
    have hbc := betaConst_nonneg
    have hmc := mellinConst_nonneg
    dsimp [Cbase]
    positivity
  refine ⟨40 * Cbase, by positivity, ?_⟩
  intro s t hs0 hs1 ht0 ht1
  set z : ℂ := s + t - 1
  have hz_lo : δ₀ ≤ z.re := by simp [z]; linarith
  have hz_hi : z.re ≤ 1 / 8 := by simp [z]; linarith
  have hz_nn : 0 ≤ z.re := le_trans hδ0.le hz_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_bd : ‖(N : ℂ) ^ z‖ ≤ (N : ℝ) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hN_pos z
    simp only [Complex.ofReal_natCast] at h
    rw [h]
    calc (N : ℝ) ^ z.re ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hS_bd : ‖Sfn N z‖ ≤ CS N := norm_Sfn_le N hz_nn hz_hi
  have hR_bd : ‖Rfn s t‖ ≤ betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) :=
    norm_Rfn_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hZ_bd : ‖riemannZeta z * riemannZeta (1 + z) / z‖ ≤ (8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹) := by
    rw [mul_div_right_comm, norm_mul]
    exact mul_le_mul (norm_riemannZeta_div_le hδ0 hz_lo hz_hi)
      (norm_riemannZeta_one_add_le hδ0 hz_lo) (norm_nonneg _) (by positivity)
  have hSin_bd : ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤
      2 * Real.exp (-Real.pi * |s.im|) + 2 * Real.exp (-Real.pi * |t.im|) :=
    (norm_add_le _ _).trans (add_le_add
      (norm_inv_sin_strip_le (by linarith) hs1)
      (norm_inv_sin_strip_le (by linarith) ht1))
  have hMel_bd : ‖mellin wFn (s + t + 1)‖ ≤ mellinConst * Real.exp (-(1 / 2) * |s.im + t.im|) := by
    have him : (s + t + 1).im = s.im + t.im := by simp
    simpa [him] using norm_mellin_wFn_le (ζ := s + t + 1)
      (by simp; linarith) (by simp; linarith)
  have hK_norm : ‖Kfn N s t‖ =
      ‖(N : ℂ) ^ z‖ * ‖Sfn N z‖ * (Real.pi * ‖Rfn s t‖ *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
        ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
        ‖mellin wFn (s + t + 1)‖) := by
    unfold Kfn Gfn
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hterm1 := poly_exp_absorb s.im t.im
  have hterm2 : (1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |t.im|) *
      Real.exp (-(1 / 2) * |s.im + t.im|) ≤
      20 * (Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by
    have h := poly_exp_absorb t.im s.im
    rw [add_comm t.im s.im] at h
    linarith
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hcs_nn : 0 ≤ CS N := CS_nonneg N
  have hNcs_nn : 0 ≤ (N : ℝ) * CS N := mul_nonneg hN_pos.le hcs_nn
  have hbc_nn : 0 ≤ betaConst := betaConst_nonneg
  have hmc_nn : 0 ≤ mellinConst := mellinConst_nonneg
  rw [hK_norm]
  calc ‖(N : ℂ) ^ z‖ * ‖Sfn N z‖ * (Real.pi * ‖Rfn s t‖ *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
        ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
        ‖mellin wFn (s + t + 1)‖)
      ≤ (N : ℝ) * CS N * (Real.pi * (betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|)) *
          ((8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹)) *
          (2 * Real.exp (-Real.pi * |s.im|) + 2 * Real.exp (-Real.pi * |t.im|)) *
          (mellinConst * Real.exp (-(1 / 2) * |s.im + t.im|))) := by
        gcongr
    _ = 2 * Cbase *
          ((1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |s.im|) *
            Real.exp (-(1 / 2) * |s.im + t.im|) +
          (1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |t.im|) *
            Real.exp (-(1 / 2) * |s.im + t.im|)) := by
        dsimp [Cbase]; ring
    _ ≤ 2 * Cbase *
          (20 * (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) +
          20 * (Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|))) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = (40 * Cbase) *
          (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|) +
          Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by ring

noncomputable def lineFn (d x : ℝ) : ℂ :=
  (((1 + d) / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I

lemma main_invariance :
    ∀ (N : ℕ), 2 ≤ N → ∀ d : ℝ, 0 < d → d ≤ 1 / 8 →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => Kfn N (lineFn d p.1) (lineFn d p.2)) ∧
      (∫ p : ℝ × ℝ, Kfn N (lineFn d p.1) (lineFn d p.2)) =
        ∫ p : ℝ × ℝ, Kfn N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2) := by
  intro N hN d hd0 hd1
  let d₁ : ℝ := 1 / 96
  let δ₀ : ℝ := min d d₁
  have hδ0 : 0 < δ₀ := lt_min hd0 (by norm_num)
  have hδ1 : δ₀ ≤ 1 / 8 := (min_le_left d d₁).trans hd1
  let σ₀ : ℝ := (1 + d) / 2
  let σ₁ : ℝ := (1 + d₁) / 2
  have hmin_ge : (1 + δ₀) / 2 ≤ min σ₀ σ₁ :=
    le_min
      (div_le_div_of_nonneg_right (add_le_add le_rfl (min_le_left d d₁)) (by norm_num))
      (div_le_div_of_nonneg_right (add_le_add le_rfl (min_le_right d d₁)) (by norm_num))
  have hmax_le : max σ₀ σ₁ ≤ 9 / 16 := max_le (by dsimp [σ₀]; linarith) (by dsimp [σ₁, d₁]; norm_num)
  have hmin_gt : (1 / 2 : ℝ) < min σ₀ σ₁ := by linarith
  have hmax_lt : max σ₀ σ₁ < (5 / 8 : ℝ) := by linarith
  rcases norm_Kfn_le hN hδ0 hδ1 with ⟨M, hM0, hM⟩
  let H : ℝ → ℝ → ℝ × ℝ → ℂ := fun σ τ p =>
    Kfn N ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      M * (Real.exp (-|p.1|) * Real.exp (-(1 / 4) * |p.1 + p.2|) +
        Real.exp (-|p.2|) * Real.exp (-(1 / 4) * |p.1 + p.2|))) := by
    have h1 := integrable_exp_prod_left (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    have h2 := integrable_exp_prod_right (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    simpa [neg_one_mul] using (h1.add h2).const_mul M
  have hH_int : ∀ σ τ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      min σ₀ σ₁ ≤ τ → τ ≤ max σ₀ σ₁ → Integrable (H σ τ) := by
    intro σ τ hσ0 hσ1 hτ0 hτ1
    have hcont : Continuous (H σ τ) :=
      continuous_Kfn_lines hN
        (lt_of_lt_of_le hmin_gt hσ0) (lt_of_le_of_lt hσ1 hmax_lt)
        (lt_of_lt_of_le hmin_gt hτ0) (lt_of_le_of_lt hτ1 hmax_lt)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hb := hM ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge hσ0) (by simp; exact le_trans hσ1 hmax_le)
      (by simp; exact le_trans hmin_ge hτ0) (by simp; exact le_trans hτ1 hmax_le)
    simpa [H] using hb
  have hInt00 : Integrable (H σ₀ σ₀) :=
    hH_int σ₀ σ₀ (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
  have hInt10 : Integrable (H σ₁ σ₀) :=
    hH_int σ₁ σ₀ (min_le_right _ _) (le_max_right _ _) (min_le_left _ _) (le_max_left _ _)
  have hInt11 : Integrable (H σ₁ σ₁) :=
    hH_int σ₁ σ₁ (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
  have hsubStrip : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ Strip :=
    fun w hlo hhi => ⟨lt_of_lt_of_le hmin_gt hlo, lt_of_le_of_lt hhi hmax_lt⟩
  have hstep1 : ∀ y : ℝ, (∫ x : ℝ, H σ₀ σ₀ (x, y)) = ∫ x : ℝ, H σ₁ σ₀ (x, y) := by
    intro y
    have htStrip : ((σ₀ : ℂ) + (y : ℂ) * Complex.I) ∈ Strip :=
      hsubStrip _ (by simp) (by simp)
    change (∫ x : ℝ, Kfn N ((σ₀ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ x : ℝ, Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
    refine vertical_line_shift (f := fun s => Kfn N s ((σ₀ : ℂ) + (y : ℂ) * Complex.I))
      (C := 2 * M) (α := 1 / 4) (by norm_num)
      hsubStrip (differentiableOn_Kfn_left hN htStrip) ?_
    intro σ x hσ0 hσ1
    have hb := hM ((σ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge hσ0) (by simp; exact le_trans hσ1 hmax_le)
      (by simp; exact le_trans hmin_ge (min_le_left σ₀ σ₁))
      (by simp; exact le_trans (le_max_left σ₀ σ₁) hmax_le)
    have him1 : ((σ : ℂ) + (x : ℂ) * Complex.I).im = x := by simp
    have him2 : ((σ₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, him2] at hb
    calc ‖Kfn N ((σ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
            Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|)) := hb
      _ ≤ M * (2 * Real.exp (-(1 / 4) * |x|)) :=
          mul_le_mul_of_nonneg_left (exp_dom_le_left x y) hM0
      _ = 2 * M * Real.exp (-(1 / 4) * |x|) := by ring
  have hstep2 : ∀ x : ℝ, (∫ y : ℝ, H σ₁ σ₀ (x, y)) = ∫ y : ℝ, H σ₁ σ₁ (x, y) := by
    intro x
    have hsStrip : ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ∈ Strip :=
      hsubStrip _ (by simp) (by simp)
    change (∫ y : ℝ, Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
    refine vertical_line_shift (f := fun t => Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) t)
      (C := 2 * M) (α := 1 / 4) (by norm_num)
      hsubStrip (differentiableOn_Kfn_right hN hsStrip) ?_
    intro τ y hτ0 hτ1
    have hb := hM ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((τ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge (min_le_right σ₀ σ₁))
      (by simp; exact le_trans (le_max_right σ₀ σ₁) hmax_le)
      (by simp; exact le_trans hmin_ge hτ0) (by simp; exact le_trans hτ1 hmax_le)
    have him1 : ((σ₁ : ℂ) + (x : ℂ) * Complex.I).im = x := by simp
    have him2 : ((τ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, him2] at hb
    have hdom_r : Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
        Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤ 2 * Real.exp (-(1 / 4) * |y|) := by
      have h := exp_dom_le_left y x
      rw [add_comm y x] at h
      linarith
    calc ‖Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((τ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
            Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|)) := hb
      _ ≤ M * (2 * Real.exp (-(1 / 4) * |y|)) :=
          mul_le_mul_of_nonneg_left hdom_r hM0
      _ = 2 * M * Real.exp (-(1 / 4) * |y|) := by ring
  refine ⟨hInt00, ?_⟩
  change (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume)) =
    ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume)
  calc (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume))
      = ∫ x : ℝ, ∫ y : ℝ, H σ₀ σ₀ (x, y) := MeasureTheory.integral_prod (H σ₀ σ₀) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₀ σ₀ (x, y) :=
        MeasureTheory.integral_integral_swap (f := fun x y => H σ₀ σ₀ (x, y)) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₁ σ₀ (x, y) :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₀ (x, y) :=
        (MeasureTheory.integral_integral_swap (f := fun x y => H σ₁ σ₀ (x, y)) hInt10).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₁ (x, y) :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall hstep2)
    _ = ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume) :=
        (MeasureTheory.integral_prod (H σ₁ σ₁) hInt11).symm

end SmallCondParityReflected
