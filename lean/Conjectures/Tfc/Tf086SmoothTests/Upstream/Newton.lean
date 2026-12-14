import Conjectures.Tfc.Tf086SmoothTests.Upstream.Variation
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/Newton.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace DotSpherical

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Quantitative ground-state comparison for a positive reversible kernel.
The sharp row value and a product lower bound give a variance gap. -/
theorem ground_variance {k : X × X → ℝ} {b f : X → ℝ} {a lam : ℝ}
    (hkm : Measurable k) (hbm : Measurable b) (hfm : Measurable f)
    (hkn : ∀ z, 0 ≤ k z) (hs : ∀ x y, k (y,x) = k (x,y))
    (hb : ∀ x, 0 < b x) (hf : ∀ x, 0 ≤ f x)
    (hbLp : MemLp b 2 μ) (hfLp : MemLp f 2 μ)
    (hb1 : (∫ x, (b x)^2 ∂μ) = 1) (hf1 : (∫ x, (f x)^2 ∂μ) = 1)
    (hrowInt : ∀ x, Integrable (fun y => k (x,y)*b y) μ)
    (hrow : ∀ x, (∫ y, k (x,y)*b y ∂μ)=lam*b x)
    (hbound : ∀ᵐ z ∂(μ.prod μ), a*b z.1*b z.2 ≤ k z) :
    Integrable (fun z => k z*f z.1*f z.2) (μ.prod μ) ∧
    a*(1-(∫ x, b x*f x ∂μ)^2) ≤ lam-(∫ z, k z*f z.1*f z.2 ∂μ.prod μ) := by
  let P : X×X → ℝ := fun z => ((f z.1)^2/b z.1)*(k z*b z.2)
  let Q : X×X → ℝ := fun z => P z.swap
  let G : X×X → ℝ := fun z => k z*f z.1*f z.2
  let R : X×X → ℝ := fun z =>
    (f z.1)^2*(b z.2)^2+(b z.1)^2*(f z.2)^2-2*((b z.1*f z.1)*(b z.2*f z.2))
  have hPm : Measurable P := by dsimp only [P]; fun_prop
  have hGm : Measurable G := by dsimp only [G]; fun_prop
  have hPnn (x y : X) : 0 ≤ P (x,y) := by
    dsimp only [P]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (hb x).le) (mul_nonneg (hkn _) (hb y).le)
  have hPr (x : X) : (∫ y, P (x,y) ∂μ)=lam*(f x)^2 := by
    change (∫ y, ((f x)^2/b x)*(k (x,y)*b y) ∂μ)=_
    rw [integral_const_mul,hrow]
    field_simp [(hb x).ne']
  have hP : Integrable P (μ.prod μ) := by
    apply (integrable_prod_iff hPm.aestronglyMeasurable).2
    constructor
    · exact .of_forall fun x => (hrowInt x).const_mul ((f x)^2/b x)
    · apply (hfLp.integrable_sq.const_mul lam).congr
      exact .of_forall fun x => by
        simp only [Real.norm_eq_abs,abs_of_nonneg (hPnn x _),hPr]
  have hQ : Integrable Q (μ.prod μ) := hP.swap
  have hPi : (∫ z, P z ∂μ.prod μ)=lam := by
    rw [integral_prod P hP]
    simp_rw [hPr,integral_const_mul,hf1,mul_one]
  have hQi : (∫ z, Q z ∂μ.prod μ)=lam := (integral_prod_swap (μ := μ) (ν := μ) P).trans hPi
  have hpoint (z : X×X) :
      (P z+Q z)/2-G z =
        k z*b z.1*b z.2/2*(f z.1/b z.1-f z.2/b z.2)^2 := by
    rcases z with ⟨x,y⟩
    dsimp only [P,Q,G,Prod.swap_prod_mk]
    rw [hs]
    field_simp [(hb x).ne',(hb y).ne']
    ring
  have hRpoint (z : X×X) :
      R z = (b z.1)^2*(b z.2)^2*(f z.1/b z.1-f z.2/b z.2)^2 := by
    unfold R
    field_simp [(hb z.1).ne',(hb z.2).ne']
    ring
  have hG : Integrable G (μ.prod μ) := by
    apply ((hP.add hQ).div_const 2).mono_nonneg hGm.aestronglyMeasurable
    · exact .of_forall fun z => mul_nonneg (mul_nonneg (hkn z) (hf z.1)) (hf z.2)
    · exact .of_forall fun z => by
        change G z ≤ (P z+Q z)/2
        rw [← sub_nonneg,hpoint]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hkn z) (hb z.1).le)
          (hb z.2).le) (by norm_num)) (sq_nonneg _)
  have hBF := hbLp.integrable_mul hfLp
  have hA₁ := hfLp.integrable_sq.mul_prod hbLp.integrable_sq
  have hA₂ := hbLp.integrable_sq.mul_prod hfLp.integrable_sq
  have hC : Integrable (fun z : X×X => 2*((b z.1*f z.1)*(b z.2*f z.2))) (μ.prod μ) :=
    (hBF.mul_prod hBF).const_mul 2
  have hAs : Integrable (fun z : X×X => (f z.1)^2*(b z.2)^2+(b z.1)^2*(f z.2)^2) (μ.prod μ) := hA₁.add hA₂
  have hR : Integrable R (μ.prod μ) := hAs.sub hC
  have hRi : (∫ z, R z ∂μ.prod μ) = 2*(1-(∫ x, b x*f x ∂μ)^2) := by
    unfold R
    rw [integral_sub hAs hC,integral_add hA₁ hA₂,integral_const_mul,
      integral_prod_mul (μ := μ) (ν := μ) (fun x => (f x)^2) (fun x => (b x)^2),
      integral_prod_mul (μ := μ) (ν := μ) (fun x => (b x)^2) (fun x => (f x)^2),
      integral_prod_mul (μ := μ) (ν := μ) (fun x => b x*f x) (fun x => b x*f x),hf1,hb1]
    ring
  have hmon : ∀ᵐ z ∂μ.prod μ, (a/2)*R z ≤ (P z+Q z)/2-G z := by
    filter_upwards [hbound] with z hz
    rw [hRpoint,hpoint]
    have hm := mul_le_mul_of_nonneg_right hz
      (show 0 ≤ b z.1*b z.2/2*(f z.1/b z.1-f z.2/b z.2)^2 by
        exact mul_nonneg (div_nonneg (mul_nonneg (hb z.1).le (hb z.2).le)
          (by norm_num)) (sq_nonneg _))
    nlinarith only [hm]
  have hPQ : Integrable (fun z => (P z+Q z)/2) (μ.prod μ) := (hP.add hQ).div_const 2
  have hi := integral_mono_ae (hR.const_mul (a/2)) (hPQ.sub hG) hmon
  change (∫ z, (a/2)*R z ∂μ.prod μ) ≤
    (∫ z, (P z+Q z)/2-G z ∂μ.prod μ) at hi
  rw [integral_const_mul,hRi,integral_sub hPQ hG,
    integral_div,integral_add hP hQ,hPi,hQi] at hi
  exact ⟨hG,by nlinarith only [hi]⟩

/-- Geometry of the bubble conjugation before the arithmetic constant is
inserted. -/
theorem distance_weight_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) : ‖x-y‖ ≤ Real.sqrt (1+‖x‖^2)*Real.sqrt (1+‖y‖^2) := by
  have hx : 0 < 1+‖x‖^2 := by positivity
  have hy : 0 < 1+‖y‖^2 := by positivity
  have hs : 0 ≤ Real.sqrt (1+‖x‖^2)*Real.sqrt (1+‖y‖^2) := by positivity
  have hsub := norm_sub_sq_real x y
  have hinner := real_inner_le_norm (-x) y
  rw [inner_neg_left,norm_neg] at hinner
  have hsq : ‖x-y‖^2 ≤ (Real.sqrt (1+‖x‖^2)*Real.sqrt (1+‖y‖^2))^2 := by
    rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,hsub]
    nlinarith only [hinner,sq_nonneg (1-‖x‖*‖y‖)]
  exact le_of_sq_le_sq hsq hs

end
end DotSpherical
end

section
namespace ScoutNewtonPure
open MeasureTheory Set Filter
noncomputable section

theorem distance_bound (x y : X) :
    ‖x-y‖ ≤ Real.sqrt (1+‖x‖^2) * Real.sqrt (1+‖y‖^2) := by
  refine (norm_sub_le _ _).trans ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (‖x‖ * ‖y‖ - 1)]

theorem T_minor {x y : X} (h : x ≠ y) : (Real.pi/8)*b x*b y ≤ T x y := by
  have hπ := Real.pi_pos
  have hx : 0 < Real.sqrt (1+‖x‖^2) := by positivity
  have hy : 0 < Real.sqrt (1+‖y‖^2) := by positivity
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [T,σ,b_sqrt,b_sqrt]
  calc
    _ = (2/(4*Real.pi))/((1+‖x‖^2)*(1+‖y‖^2)*
        (Real.sqrt (1+‖x‖^2)*Real.sqrt (1+‖y‖^2))) := by
      have hx' := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
      have hy' := Real.sq_sqrt (show 0 ≤ 1+‖y‖^2 by positivity)
      field_simp
      rw [hx',hy']
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (distance_bound x y) (by positivity))

theorem T_minor_fiber (x : X) :
    ∀ᵐ y : X ∂volume, (Real.pi/8)*b x*b y ≤ T x y := by
  filter_upwards [volume.ae_ne x] with y hy
  exact T_minor hy.symm

theorem T_minor_ae :
    ∀ᵐ z : X × X ∂(volume.prod volume), (Real.pi/8)*b z.1*b z.2 ≤ T z.1 z.2 := by
  have h : ∀ᵐ z : X × X ∂(volume.prod volume), z.1 ≠ z.2 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact Eventually.of_forall (fun x => (volume.ae_ne x).mono fun y hy => hy.symm)
    · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl
  exact h.mono fun _ hz => T_minor hz

theorem T_measurable : Measurable (fun z : X × X => T z.1 z.2) := by
  unfold T
  fun_prop

theorem b_continuous : Continuous b := by
  simp_rw [show b = fun x : X => (2/Real.pi)/(Real.sqrt (1+‖x‖^2))^3 from funext b_sqrt]
  fun_prop (disch := intros; positivity)

theorem T_dominates_gap :
    ∀ᵐ z : X × X ∂(volume.prod volume), (1/3:ℝ)*b z.1*b z.2 ≤ T z.1 z.2 := by
  filter_upwards [T_minor_ae] with z hz
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (1/3:ℝ) ≤ Real.pi/8 by linarith [Real.pi_gt_three]) (b_pos z.1).le)
    (b_pos z.2).le) hz

end
end ScoutNewtonPure
end

section
open MeasureTheory Filter TF082

namespace DotSpherical

theorem newton_b_eq : ScoutNewtonPure.b = unitBubble := by
  funext x
  rw [ScoutNewtonPure.b_sqrt,unitBubble,unitProfile_eq]

theorem newton_unit_gap_measurable {f : X → ℝ}
    (hf : MemLp f 2 volume) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hA : (∫ x, (f x)^2) = 1) :
    Integrable (fun z : X×X => ScoutNewtonPure.T z.1 z.2*f z.1*f z.2)
      ((volume : Measure X).prod volume) ∧
    (∫ z : X×X, ScoutNewtonPure.T z.1 z.2*f z.1*f z.2 ∂((volume : Measure X).prod volume))
      ≤ 2/3-(Real.pi/16)*(∫ x, (f x-unitBubble x)^2) := by
  let b : X → ℝ := ScoutNewtonPure.b
  let P : Measure (X × X) := (volume : Measure X).prod volume
  have hbe : b=unitBubble := newton_b_eq
  have hB : MemLp b 2 volume := by rw [hbe]; exact unitBubble_mem
  have hB1 : (∫ x, (b x)^2) = 1 := by rw [hbe]; exact unitBubble_mass
  obtain ⟨hi,hg⟩ := ground_variance (μ := (volume : Measure X))
    ScoutNewtonPure.T_measurable ScoutNewtonPure.b_continuous.measurable hm
    (fun z => ScoutNewtonPure.T_nonneg z.1 z.2)
    (fun x y => ScoutNewtonPure.T_symm y x) ScoutNewtonPure.b_pos hn
    hB hf hB1 hA (fun x => (ScoutNewtonPure.eigen_row x).1)
    (fun x => (ScoutNewtonPure.eigen_row x).2) ScoutNewtonPure.T_minor_ae
  let I := ∫ x, b x*f x
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg (ScoutNewtonPure.b_pos x).le (hn x)
  have hmul : Integrable (fun x => b x*f x) := hB.integrable_mul hf
  have hsq : (∫ x, (f x-b x)^2) = 2-2*I := by
    have hp : Integrable (fun x => (f x)^2+(b x)^2) := hf.integrable_sq.add hB.integrable_sq
    calc
      _ = ∫ x, (f x)^2+(b x)^2-2*(b x*f x) := by
        apply integral_congr_ae
        exact .of_forall fun x => by ring
      _ = _ := by
        rw [integral_sub hp (hmul.const_mul 2),integral_add hf.integrable_sq hB.integrable_sq,
          integral_const_mul,hA,hB1]
        ring
  have hI1 : I ≤ 1 := by
    have h := integral_nonneg (μ := (volume : Measure X)) (fun x : X => sq_nonneg (f x-b x))
    rw [hsq] at h
    linarith only [h]
  have hcap : (∫ x, (f x-b x)^2) ≤ 2*(1-I^2) := by
    rw [hsq]
    nlinarith only [mul_nonneg hI0 (sub_nonneg.mpr hI1)]
  have hπ : 0 ≤ Real.pi/16 := by positivity
  have hg' : (Real.pi/8)*(1-I^2) ≤ 2/3-
      ∫ z : X×X, ScoutNewtonPure.T z.1 z.2*f z.1*f z.2 ∂P := hg
  refine ⟨hi,?_⟩
  rw [← hbe]
  nlinarith only [mul_le_mul_of_nonneg_left hcap hπ,hg']

end DotSpherical
end

end Tf086LocalProof
