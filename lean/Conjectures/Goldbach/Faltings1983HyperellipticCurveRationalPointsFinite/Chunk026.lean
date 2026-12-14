import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk025

-- FaltAffineFactorReciprocalScale
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [NormedField K]
noncomputable def reciprocalReferenceFactor (g : ℕ) (u v : K) : K[X] :=
  C (-u^(g+1))*X+C (v-1)
noncomputable def affineTestMixedFactor (g : ℕ) (a b u v : K) : K[X] :=
  C (-(1-a*u)*u^g)*X+C (v-b*u^(g+1)-(1-a*u))
theorem affine_test_factor_reciprocal_scale (g : ℕ) (a b x y u v : K)
    (hx : x*u=1) (hy : x^(g+1)*v=y) :
    affineTestFactor g a b x y =
      C (x^(g+1))*affineTestMixedFactor g a b u v := by
  have hcap : x^(g+1)*u^(g+1)=1 := by rw [←mul_pow,hx,one_pow]
  have hxg : x^(g+1)*u^g=x := by rw [pow_succ, mul_comm (x^g) x,mul_assoc,←mul_pow,hx,one_pow,mul_one]
  have hxu : x^(g+1)*u=x^g := by rw [pow_succ,mul_assoc,hx,mul_one]
  have hs : x^(g+1)*(-(1-a*u)*u^g)=-(x-a) := by
    calc
      _ = -(1-a*u)*(x^(g+1)*u^g) := by ring
      _ = -(x-a) := by
        rw [hxg]
        calc
          _ = -(x-a*(u*x)) := by ring
          _ = _ := by rw [mul_comm u x,hx,mul_one]
  have ht : x^(g+1)*(v-b*u^(g+1)-(1-a*u))=y-b-(x-a)*x^g := by
    calc
      _ = x^(g+1)*v-b*(x^(g+1)*u^(g+1))-(x^(g+1)-a*(x^(g+1)*u)) := by ring
      _ = _ := by rw [hy,hcap,hxu,pow_succ]; ring
  unfold affineTestFactor affineTestMixedFactor
  simp only [mul_add,←mul_assoc,←C_mul,hs,ht]
theorem reference_factor_reciprocal_scale (g : ℕ) (x y u v : K)
    (hx : x*u=1) (hy : x^(g+1)*v=y) :
    referenceFactor g x y=C (x^(g+1))*reciprocalReferenceFactor g u v := by
  change (C (-1)*X+C (y-x^(g+1)) : K[X]) = _
  exact (DotFaltIncidence.pencil_factors_reciprocal_chart g (0:K) 0 x y u v hx hy).2
end DotFaltReciprocity
end

-- FaltGoodReciprocalSupportFactorRatio
section
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem good_affine_factor_ratio_reciprocal
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (a b x y u v : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1)
    (hu : ‖u‖<1) (hv : ‖v‖<1) (hx : x*u=1) (hy : x^(g+1)*v=y) :
    IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g u v ∘ reversePowers g)
      ((affineTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
       (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1) := by
  have hxn : x≠0 := fun h => by simp [h] at hx
  have hs : ‖x^(g+1)‖≠0 := norm_ne_zero_iff.mpr (pow_ne_zero _ hxn)
  rw [affine_test_factor_reciprocal_scale g a b x y u v hx hy,
    reference_factor_reciprocal_scale g x y u v hx hy,
    gauss_const_mul_normed_field,gauss_const_mul_normed_field,
    affineTestMixedFactor,reciprocalReferenceFactor,
    nonarch_affine_test_on_reciprocal_unit hna g a b u v ha hb hu hv,
    reciprocal_reference_factor_gauss hna g u v hu hv,mul_one,div_self hs]
  exact nonarch_mixed_normalized_wedge_one hna g a b u v ha hb hu hv.le
theorem good_reciprocal_factor_ratio_reciprocal
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (a b x y u v : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1)
    (hu : ‖u‖<1) (hv : ‖v‖<1) (hx : x*u=1) (hy : x^(g+1)*v=y) :
    IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g u v)
      ((reciprocalTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
       (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1) := by
  have hxn : x≠0 := fun h => by simp [h] at hx
  have hs : ‖x^(g+1)‖≠0 := norm_ne_zero_iff.mpr (pow_ne_zero _ hxn)
  rw [reference_factor_reciprocal_scale g x y u v hx hy,reciprocalTestFactor,
    (pencil_factors_reciprocal_chart g a b x y u v hx hy).1,
    gauss_const_mul_normed_field,gauss_const_mul_normed_field,reciprocalReferenceFactor,
    reciprocal_reference_factor_gauss hna g u v hu hv,mul_one,mul_div_cancel_left₀ _ hs]
  exact nonarch_reciprocal_test_wedge hna g a b u v ha hb hu.le hv.le
end DotFaltIncidence
end

-- FaltGoodInfinityFactorRatio
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem good_affine_infinity_factor_wedge
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (a b : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1) :
    IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g (0:K) 0 ∘ reversePowers g)
      ((affineTestMixedFactor g a b 0 0).gaussNorm (normRingSeminorm K) 1 /
       (reciprocalReferenceFactor g (0:K) 0).gaussNorm (normRingSeminorm K) 1) := by
  have h0 : ‖(0:K)‖<1 := by simp
  rw [affineTestMixedFactor,reciprocalReferenceFactor,
    nonarch_affine_test_on_reciprocal_unit hna g a b 0 0 ha hb h0 h0,
    reciprocal_reference_factor_gauss hna g 0 0 h0 h0,div_one]
  exact nonarch_mixed_normalized_wedge_one hna g a b 0 0 ha hb h0 h0.le
theorem good_reciprocal_infinity_factor_wedge
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (a b : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1) :
    IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g (0:K) 0)
      ((C b-C a*X).gaussNorm (normRingSeminorm K) 1) := by
  have hα : (C b-C a*X : K[X])=C (-a)*X+C b := by rw [map_neg]; ring
  rw [hα,gauss_linear_eq_max_norm,norm_neg]
  have h := nonarch_wedge_max_of_power_ordinate hna g a b (0:K) (0:K) ha (by simp) hb (by simp)
  simpa only [zero_sub,norm_neg] using h
end DotFaltIncidence
end

-- FaltArchPencilLower
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem arch_affine_test_reciprocal_lower
    (g : ℕ) (a b u v : K)
    (h : ‖v‖ + ‖b‖*‖u‖^(g+1) + ‖a‖*‖u‖ ≤ 1/2) :
    1/2 ≤ (C (-(1-a*u)*u^g)*X+C (v-b*u^(g+1)-(1-a*u))).gaussNorm
      (normRingSeminorm K) 1 := by
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm]
  apply le_trans _ (le_max_right _ _)
  let e := v-b*u^(g+1)+a*u
  have he : ‖e‖ ≤ 1/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hb := norm_sub_le v (b*u^(g+1))
    rw [norm_mul,norm_pow] at hb
    linarith only [hb,h]
  have hrev := norm_sub_le ((1 : K)-e) (-e)
  rw [show (1:K)-e- -e=1 by ring,norm_one,norm_neg] at hrev
  rw [show v-b*u^(g+1)-(1-a*u)= -(1-e) by dsimp [e]; ring, norm_neg]
  linarith only [he,hrev]
theorem arch_reciprocal_reference_lower
    (g : ℕ) (c u v : K) (ε : ℝ)
    (he : 0<ε) (he1 : ε≤1) (hec : (1+‖c‖)*ε≤1/4)
    (h : v^2=u+c*u^(2*g+2)) :
    min (ε^(g+1)) (1/2) ≤
      (C (-u^(g+1))*X+C (v-1)).gaussNorm (normRingSeminorm K) 1 := by
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm,norm_neg,norm_pow]
  by_cases hu : ε ≤ ‖u‖
  · exact (min_le_left _ _).trans ((pow_le_pow_left₀ he.le hu _).trans (le_max_left _ _))
  · have hu' : ‖u‖ < ε := lt_of_not_ge hu
    have hp : ‖u‖^(2*g+2) ≤ ‖u‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg u) (hu'.le.trans he1)
        (by omega : 1≤2*g+2)
    have hv₂ : ‖v‖^2≤1/4 := by
      rw [←norm_pow, h]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_pow]
      calc
        _ ≤ (1+‖c‖)*‖u‖ := by nlinarith only [mul_le_mul_of_nonneg_left hp (norm_nonneg c)]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hu'.le (by positivity)).trans hec
    have hv : ‖v‖ ≤ 1/2 := by nlinarith only [hv₂,sq_nonneg (‖v‖-(1:ℝ)/2)]
    have hlow := norm_sub_le (v-1) v
    rw [show v-1-v=-(1:K) by ring,norm_neg,norm_one] at hlow
    exact (min_le_right _ _).trans ((show 1/2≤‖v-1‖ by linarith only [hv,hlow]).trans
      (le_max_right _ _))
end DotFaltIncidence
end

-- FaltArchReciprocalTestLower
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem arch_reciprocal_test_affine_lower
    (g : ℕ) (c a b x y : K) (δ : ℝ)
    (hδ : 0<δ) (hδ₁ : δ≤1) (hδc : 4*δ≤‖c‖)
    (hx : ‖x‖≤1) (ha : ‖a‖≤1/2) (hb : ‖b‖≤δ/2)
    (hy : y^2=x^(2*g+1)+c) :
    min (δ^g/2) (δ/2) ≤
      (C (-(x^g*(1-a*x)))*X+C (y-b*x^(g+1))).gaussNorm
        (normRingSeminorm K) 1 := by
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm,norm_neg]
  have hax : ‖a*x‖≤1/2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ha
  have ht := norm_sub_le ((1:K)-a*x) (-(a*x))
  rw [show (1:K)-a*x- -(a*x)=1 by ring,norm_one,norm_neg] at ht
  have hu : 1/2≤‖1-a*x‖ := by linarith only [ht,hax]
  by_cases hx' : δ≤‖x‖
  · apply (min_le_left _ _).trans
    apply le_trans _ (le_max_left _ _)
    rw [norm_mul,norm_pow]
    simpa only [div_eq_mul_inv,one_mul] using
      (mul_le_mul (pow_le_pow_left₀ hδ.le hx' g) hu (by norm_num) (pow_nonneg (norm_nonneg _) _))
  · have hxs : ‖x‖<δ := lt_of_not_ge hx'
    have hc := norm_sub_le (y^2) (x^(2*g+1))
    rw [show y^2-x^(2*g+1)=c by rw [hy]; ring,norm_pow,norm_pow] at hc
    have hp : ‖x‖^(2*g+1)≤‖x‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg x) hx (by omega : 1≤2*g+1)
    have hyδ : δ≤‖y‖ := by
      by_contra! hn
      have hyy := mul_le_of_le_one_right (norm_nonneg y) (hn.le.trans hδ₁)
      rw [←pow_two] at hyy
      linarith only [hδ,hδc,hc,hp,hxs,hn,hyy]
    have hb' : ‖b*x^(g+1)‖≤δ/2 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans hb
    have hyb := norm_add_le (y-b*x^(g+1)) (b*x^(g+1))
    rw [sub_add_cancel] at hyb
    exact (min_le_right _ _).trans ((show δ/2≤‖y-b*x^(g+1)‖ by
      linarith only [hb',hyb,hyδ]).trans (le_max_right _ _))
end DotFaltIncidence
end

-- FaltArchMixedGaussUpper
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem arch_affine_mixed_gauss_upper
    (g : ℕ) (a b u v : K) (hu : ‖u‖≤1)
    (h : ‖v‖ + ‖b‖*‖u‖^(g+1) + ‖a‖*‖u‖ ≤ 1/2) :
    (affineTestMixedFactor g a b u v).gaussNorm (normRingSeminorm K) 1≤3/2 := by
  rw [affineTestMixedFactor,gauss_linear_eq_max_norm]
  have h₁ := norm_sub_le (1:K) (a*u)
  rw [norm_one,norm_mul] at h₁
  have h₂ := norm_sub_le v (b*u^(g+1))
  rw [norm_mul,norm_pow] at h₂
  have hs : ‖1-a*u‖≤3/2 := by
    linarith only [h,h₁,norm_nonneg v,mul_nonneg (norm_nonneg b) (pow_nonneg (norm_nonneg u) (g+1))]
  apply max_le
  · rw [norm_mul,norm_neg,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans hs
  · have h₃ := norm_sub_le (v-b*u^(g+1)) (1-a*u)
    linarith only [h,h₁,h₂,h₃]
theorem curve_ordinate_norm_le_of_small_abscissa
    (g : ℕ) (c x y : K) (hx : ‖x‖≤1)
    (hcurve : y^2=x^(2*g+1)+c) :
    ‖y‖≤1+‖c‖ := by
  have hh := norm_add_le (x^(2*g+1)) c
  rw [←hcurve,norm_pow,norm_pow] at hh
  have hp := pow_le_one₀ (norm_nonneg x) hx (n:=2*g+1)
  by_contra! ht
  have hm : ‖y‖≤‖y‖^2 := by
    have h1 : 1≤‖y‖ := by linarith only [ht,norm_nonneg c]
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
  linarith only [hh,hp,hm,ht]
theorem arch_reciprocal_mixed_gauss_upper
    (g : ℕ) (c a b x y : K) (hx : ‖x‖≤1) (ha : ‖a‖≤1/2) (hb : ‖b‖≤1/2)
    (hcurve : y^2=x^(2*g+1)+c) :
    (reciprocalTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1≤2+‖c‖ := by
  rw [reciprocalTestFactor,gauss_linear_eq_max_norm]
  have h₁ := norm_sub_le (1:K) (a*x)
  rw [norm_one,norm_mul] at h₁
  have ha₁ := (mul_le_of_le_one_right (norm_nonneg a) hx).trans ha
  have hb₁ : ‖b*x^(g+1)‖≤1/2 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans hb
  have h₂ := norm_sub_le y (b*x^(g+1))
  have hy := curve_ordinate_norm_le_of_small_abscissa g c x y hx hcurve
  apply max_le
  · rw [norm_neg,norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans ?_
    linarith only [h₁,ha₁,norm_nonneg c]
  · linarith only [h₂,hy,hb₁]
end DotFaltIncidence
end

-- FaltArchReferenceGaussBounds
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem arch_reference_affine_bounds (g : ℕ) (c x y : K)
    (hx : ‖x‖≤1) (hy : y^2=x^(2*g+1)+c) :
    1≤(referenceFactor g x y).gaussNorm (normRingSeminorm K) 1 ∧
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1≤2+‖c‖ := by
  rw [referenceFactor,gauss_linear_eq_max_norm,norm_neg,norm_one]
  have hb := norm_sub_le y (x^(g+1))
  rw [norm_pow] at hb
  exact ⟨le_max_left _ _,max_le (by have := norm_nonneg c; linarith)
    (by linarith only [hb,pow_le_one₀ (norm_nonneg x) hx (n:=g+1),
      curve_ordinate_norm_le_of_small_abscissa g c x y hx hy])⟩
theorem arch_reference_reciprocal_bounds (g : ℕ) (c u v : K) (ε : ℝ)
    (hu : ‖u‖≤1) (he : 0<ε) (he₁ : ε≤1) (hec : (1+‖c‖)*ε≤1/4)
    (hv : v^2=u+c*u^(2*g+2)) :
    min (ε^(g+1)) (1/2) ≤ (reciprocalReferenceFactor g u v).gaussNorm (normRingSeminorm K) 1 ∧
      (reciprocalReferenceFactor g u v).gaussNorm (normRingSeminorm K) 1≤2+‖c‖ := by
  refine ⟨arch_reciprocal_reference_lower g c u v ε he he₁ hec hv,?_⟩
  rw [reciprocalReferenceFactor,gauss_linear_eq_max_norm,norm_neg,norm_pow]
  have hpow : ‖u‖^(2*g+2)≤1 := pow_le_one₀ (norm_nonneg _) hu
  have hy2 := norm_add_le u (c*u^(2*g+2))
  rw [←hv,norm_pow,norm_mul,norm_pow] at hy2
  have hcp := mul_le_of_le_one_right (norm_nonneg c) hpow
  have hy : ‖v‖≤1+‖c‖ := by
    by_contra! h
    have h₁ : 1≤‖v‖ := by linarith only [h,norm_nonneg c]
    have h₂ : ‖v‖≤‖v‖^2 := by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right h₁ (norm_nonneg v)
    linarith only [h₂,h,hy2,hu,hcp]
  apply max_le
  · exact (pow_le_one₀ (norm_nonneg _) hu).trans (by have := norm_nonneg c; linarith)
  · have hh := norm_sub_le v (1:K)
    rw [norm_one] at hh
    linarith only [hy,hh]
end DotFaltIncidence
end

-- FaltLocalPencilMeasures
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [NormedField K]
noncomputable def unitGaussMeasure
    (hna : IsNonarchimedean (norm : K → ℝ)) : K[X] →* ℝ where
  toFun p := p.gaussNorm (NormedField.toAbsoluteValue K) 1
  map_one' := by
    change (1 : K[X]).gaussNorm (NormedField.toAbsoluteValue K) 1 = 1
    rw [←C_1, gaussNorm_C]
    exact norm_one
  map_mul' p q := gaussNorm_mul (v := NormedField.toAbsoluteValue K) hna zero_lt_one p q
noncomputable def archMahlerMeasure : ℂ[X] →* ℝ where
  toFun := Polynomial.mahlerMeasure
  map_one' := by simpa only [C_1, norm_one] using (mahlerMeasure_const (1:ℂ))
  map_mul' := mahlerMeasure_mul
end DotFaltReciprocity
end

-- FaltExactGoodDivisorProduct
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltActualTensorJet
theorem gauss_measure_apply {K : Type*} [NormedField K]
    (hna : IsNonarchimedean (norm : K → ℝ)) (P : K[X]) :
    unitGaussMeasure hna P=P.gaussNorm (normRingSeminorm K) 1 := by rfl
theorem gauss_neg_unchanged {K : Type*} [NormedField K]
    (P : K[X]) : (-P).gaussNorm (normRingSeminorm K) 1=P.gaussNorm (normRingSeminorm K) 1 := by
  rw [show (-P : K[X])=C (-1)*P by simp,gauss_const_mul_normed_field,norm_neg,norm_one,one_mul]
theorem normed_wedge_max_unique {K ι : Type*} [NormedField K] {P Q : ι → K} {D E : ℝ}
    (hD : IsNormedWedgeMax P Q D) (hE : IsNormedWedgeMax P Q E) : D=E := by
  obtain ⟨i,j,hi⟩ := hD.2
  obtain ⟨s,t,hs⟩ := hE.2
  exact le_antisymm (hi ▸ hE.1 i j) (hs ▸ hD.1 s t)
theorem local_good_projective_product
    {K I : Type*} [NormedField K] (hna : IsNonarchimedean (norm : K → ℝ))
    (s : Multiset I) (test ref : I → K[X]) (δ : I → ℝ) (scale Dt Dr : K[X])
    (v : K)
    (hFactor : ∀ x∈s, (test x).gaussNorm (normRingSeminorm K) 1 =
      δ x*(ref x).gaussNorm (normRingSeminorm K) 1)
    (heid : scale*Dt*(s.map ref).prod=Dr*(s.map test).prod)
    (href : ((s.map ref).prod).gaussNorm (normRingSeminorm K) 1≠0)
    (hs : scale.gaussNorm (normRingSeminorm K) 1=1)
    (ht : Dt.gaussNorm (normRingSeminorm K) 1=‖v‖)
    (hr : Dr.gaussNorm (normRingSeminorm K) 1=1) :
    (s.map δ).prod=‖v‖ := by
  have hmain := DotFaltGraphHomogenize.pencil_determinant_measure_of_reciprocity
    (unitGaussMeasure hna) s test ref δ
    (by simpa only [gauss_measure_apply] using hFactor) scale Dt Dr heid
    (by simpa only [gauss_measure_apply] using href)
  rw [gauss_measure_apply,gauss_measure_apply,gauss_measure_apply,hs,ht,hr,one_mul,one_mul] at hmain
  exact hmain.symm
end DotFaltReciprocity
end

-- FaltLocalProjectiveGraphDistance
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
noncomputable def localProjectiveGraphDistance (g : ℕ) (x y z t : K) : ℝ :=
  let P := powOrdinate g x y
  let Q := powOrdinate g z t
  Finset.univ.sup' Finset.univ_nonempty (fun ij : WedgeCoords g × WedgeCoords g =>
    ‖P ij.1*Q ij.2-P ij.2*Q ij.1‖) /
      ((max 1 ‖x‖)^(g+1)*(max 1 ‖z‖)^(g+1))
theorem normed_wedge_max_reindex {ι : Type*} {P Q : ι → K} {D : ℝ}
    (h : IsNormedWedgeMax P Q D) {e : ι → ι} (he : Function.Surjective e) :
    IsNormedWedgeMax (P ∘ e) (Q ∘ e) D := by
  refine ⟨fun i j => h.1 (e i) (e j),?_⟩
  obtain ⟨i,j,hij⟩ := h.2
  obtain ⟨i',rfl⟩ := he i
  obtain ⟨j',rfl⟩ := he j
  exact ⟨i',j',hij⟩
theorem normed_wedge_max_swap {ι : Type*} {P Q : ι → K} {D : ℝ}
    (h : IsNormedWedgeMax P Q D) : IsNormedWedgeMax Q P D := by
  have he (i j : ι) : ‖Q i*P j-Q j*P i‖ = ‖P i*Q j-P j*Q i‖ := by
    rw [show Q i*P j-Q j*P i=-(P i*Q j-P j*Q i) by ring,norm_neg]
  refine ⟨fun i j => (he i j).trans_le (h.1 i j),?_⟩
  obtain ⟨i,j,hij⟩ := h.2
  exact ⟨i,j,(he i j).trans hij⟩
theorem local_graph_distance_of_wedge_max
    (g : ℕ) (x y z t : K) (D : ℝ)
    (hD : IsNormedWedgeMax (powOrdinate g x y) (powOrdinate g z t) D) :
    localProjectiveGraphDistance g x y z t =
      D/((max 1 ‖x‖)^(g+1)*(max 1 ‖z‖)^(g+1)) := by
  unfold localProjectiveGraphDistance
  let f : WedgeCoords g × WedgeCoords g → ℝ := fun ij =>
    ‖powOrdinate g x y ij.1*powOrdinate g z t ij.2-
      powOrdinate g x y ij.2*powOrdinate g z t ij.1‖
  have hs : Finset.univ.sup' Finset.univ_nonempty f=D := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun ij _ => hD.1 ij.1 ij.2)
    · obtain ⟨i,j,hij⟩ := hD.2
      rw [←hij]
      exact Finset.le_sup' (f:=f) (Finset.mem_univ (i,j))
  change Finset.univ.sup' Finset.univ_nonempty f / _ = _
  rw [hs]
end DotFaltActualTensorJet
end

-- FaltNormalizedLocalCurveTuple
section
namespace DotFaltActualTensorJet
open DotFaltIncidence
variable {K : Type*} [NormedField K]
noncomputable def projectiveChartScale (g : ℕ) (x : K) : K :=
  if ‖x‖≤1 then 1 else (x⁻¹)^(g+1)
noncomputable def normalizedLocalCurveTuple (g : ℕ) (x y : K) (i : WedgeCoords g) : K :=
  projectiveChartScale g x * powOrdinate g x y i
theorem projectiveChartScale_norm (g : ℕ) (x : K) :
    ‖projectiveChartScale g x‖=((max 1 ‖x‖)^(g+1))⁻¹ := by
  by_cases h : ‖x‖≤1
  · simp [projectiveChartScale,h]
  · rw [projectiveChartScale,if_neg h,max_eq_right (le_of_not_ge h),norm_pow,norm_inv,inv_pow]
theorem normalized_curve_tuple_reciprocal (g : ℕ) (x y : K) (hx : 1<‖x‖) :
    normalizedLocalCurveTuple g x y =
      powOrdinate g x⁻¹ ((x⁻¹)^(g+1)*y) ∘ reversePowers g := by
  have h0 : x≠0 := fun h => by simp [h] at hx; linarith
  funext i
  unfold normalizedLocalCurveTuple projectiveChartScale
  rw [if_neg (not_le_of_gt hx)]
  exact (projective_tuple_reciprocal_scale g x y x⁻¹ _ (mul_inv_cancel₀ h0) rfl i).symm
theorem normalized_local_wedge_max_is_graph_distance
    (g : ℕ) (x y z t : K) (D : ℝ)
    (h : IsNormedWedgeMax (normalizedLocalCurveTuple g x y) (normalizedLocalCurveTuple g z t) D) :
    localProjectiveGraphDistance g x y z t=D := by
  have hn := normed_wedge_max_scale (normalizedLocalCurveTuple g x y)
    (normalizedLocalCurveTuple g z t) D (projectiveChartScale g x)⁻¹ (projectiveChartScale g z)⁻¹ h
  have hs (a : K) : projectiveChartScale g a ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [projectiveChartScale_norm]
    positivity
  simp only [normalizedLocalCurveTuple,←mul_assoc,inv_mul_cancel₀ (hs x),inv_mul_cancel₀ (hs z),
    one_mul,norm_inv,projectiveChartScale_norm,inv_inv] at hn
  rw [local_graph_distance_of_wedge_max g x y z t _ hn]
  field_simp
  <;> ring
theorem affine_to_reciprocal_field_curve (g : ℕ) (c x y : K) (hx : x≠0)
    (h : y^2=x^(2*g+1)+c) :
    ((x⁻¹)^(g+1)*y)^2=x⁻¹+c*(x⁻¹)^(2*g+2) := by
  have hu : (x⁻¹*x)=1 := inv_mul_cancel₀ hx
  rw [mul_pow,←pow_mul,show (g+1)*2=2*g+2 by omega,h,mul_add]
  rw [show x⁻¹^(2*g+2)*x^(2*g+1)=x⁻¹ by
    rw [show 2*g+2=(2*g+1)+1 by omega,pow_succ',mul_assoc,←mul_pow,hu,one_pow,mul_one]]
  ring
end DotFaltActualTensorJet
end

-- FaltArchReferenceNormalizedUniform
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem arch_reference_normalized_uniform (g : ℕ) (c : K) :
    ∃ l u : ℝ, 0<l ∧ ∀ x y : K, y^2=x^(2*g+1)+c →
      l ≤ (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1) ∧
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1)≤u := by
  let ε := (4*(1+‖c‖))⁻¹
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε₁ : ε≤1 := by
    exact inv_le_one_of_one_le₀ (by have := norm_nonneg c; linarith)
  have hεc : (1+‖c‖)*ε≤1/4 := by
    have h0 : 1+‖c‖≠0 := by positivity
    have he : (1+‖c‖)*ε=1/4 := by dsimp [ε]; field_simp [h0]
    exact he.le
  let l := min (ε^(g+1)) (1/2)
  have hl : 0<l := lt_min (pow_pos hε _) (by norm_num)
  refine ⟨l,2+‖c‖,hl,?_⟩
  intro x y hxy
  by_cases hx : ‖x‖≤1
  · rw [max_eq_left hx,one_pow,div_one]
    obtain ⟨h₁,h₂⟩ := arch_reference_affine_bounds g c x y hx hxy
    exact ⟨(min_le_right _ _).trans ((by norm_num : (1:ℝ)/2≤1).trans h₁),h₂⟩
  · have hx' : 1<‖x‖ := lt_of_not_ge hx
    have hxn : x≠0 := fun h => by simp [h] at hx'; linarith
    let a := x⁻¹
    let b := (x⁻¹)^(g+1)*y
    have ha : ‖a‖≤1 := by rw [show a=x⁻¹ from rfl,norm_inv]; exact inv_le_one_of_one_le₀ hx'.le
    have hb : b^2=a+c*a^(2*g+2) := affine_to_reciprocal_field_curve g c x y hxn hxy
    have hxb : x^(g+1)*b=y := by
      dsimp [b]
      rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hxn,one_pow,one_mul]
    rw [reference_factor_reciprocal_scale g x y a b (mul_inv_cancel₀ hxn) hxb,
      gauss_const_mul_normed_field,norm_pow,max_eq_right hx'.le,mul_div_cancel_left₀ _
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hxn))]
    exact arch_reference_reciprocal_bounds g c a b ε ha hε hε₁ hεc hb
end DotFaltIncidence
end

-- FaltArchAffinePointRatioBox
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem arch_affine_actual_ratio_bounded_box (g : ℕ) (a b x y : K) (R l u : ℝ)
    (hR : 1≤R) (ha : ‖a‖≤R) (hb : ‖b‖≤R) (hx : ‖x‖≤R)
    (hl : 0<l) (hu : 0<u)
    (hlo : l ≤ (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1))
    (hhi : (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1)≤u) :
    let ratio := (affineTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1
    let δ := localProjectiveGraphDistance g a b x y
    ratio ≤ ((1+R^g)*R^(g+1)/l)*δ ∧
      δ ≤ (2*R^(g+1)*((g+1:ℕ)*R^(g+1))*(1+R^g)*u)*ratio := by
  intro ratio δ
  let T := powOrdinate g a b
  let U := powOrdinate g x y
  let F : WedgeCoords g × WedgeCoords g → ℝ := fun i => ‖T i.1*U i.2-T i.2*U i.1‖
  let D := Finset.univ.sup' Finset.univ_nonempty F
  have hD : IsNormedWedgeMax T U D := by
    refine ⟨fun i j => Finset.le_sup' (f:=F) (Finset.mem_univ (i,j)),?_⟩
    obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    exact ⟨i,j,hEq.symm⟩
  obtain ⟨hA,hB⟩ := arch_affine_gauss_comparable_to_wedge g a b x y R D hR ha hb hx hD
  let Ba := (max 1 ‖a‖)^(g+1)
  let Bx := (max 1 ‖x‖)^(g+1)
  let ref := (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1
  let t := (affineTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1
  have hAa : t≤(1+R^g)*D := hA
  have hBb : D≤(2*R^(g+1)*((g+1:ℕ)*R^(g+1))*(1+R^g))*t := hB
  have hBa : 1≤Ba := one_le_pow₀ (le_max_left _ _)
  have hBaR : Ba≤R^(g+1) := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hR ha) _
  have hBx : 0<Bx := by dsimp [Bx]; positivity
  have hLower : l*Bx≤ref := (le_div_iff₀ hBx).mp hlo
  have hUpper : ref≤u*Bx := (div_le_iff₀ hBx).mp hhi
  have hRef : 0<ref := (mul_pos hl hBx).trans_le hLower
  have hscale : 0<Ba*Bx := mul_pos (zero_lt_one.trans_le hBa) hBx
  have hδ : δ=D/(Ba*Bx) := local_graph_distance_of_wedge_max _ _ _ _ _ _ hD
  have hD0 : 0≤D := by
    obtain ⟨i,j,hij⟩ := hD.2
    exact hij ▸ norm_nonneg _
  have ht : 0≤t := gaussNorm_nonneg _ _ (by norm_num)
  change t/ref≤_ ∧ _
  rw [hδ]
  let C := 1+R^g
  let K₀ := 2*R^(g+1)*((g+1:ℕ)*R^(g+1))*(1+R^g)
  have Cpos : 0≤C := by dsimp [C]; positivity
  have Kpos : 0≤K₀ := by dsimp [K₀]; positivity
  constructor
  · calc
      t/ref ≤ t/(l*Bx) := div_le_div_of_nonneg_left ht (mul_pos hl hBx) hLower
      _ ≤ (C*D)/(l*Bx) := div_le_div_of_nonneg_right hAa (mul_nonneg hl.le hBx.le)
      _ = (C*Ba/l)*(D/(Ba*Bx)) := by field_simp [hl.ne',hBx.ne', (zero_lt_one.trans_le hBa).ne']
      _ ≤ (C*R^(g+1)/l)*(D/(Ba*Bx)) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBaR Cpos) hl.le)
          (div_nonneg hD0 hscale.le)
  · calc
      D/(Ba*Bx) ≤ D/Bx := div_le_div_of_nonneg_left hD0 hBx (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hBa hBx.le)
      _ ≤ (K₀*t)/Bx := div_le_div_of_nonneg_right hBb hBx.le
      _ = K₀*(ref/Bx)*(t/ref) := by field_simp [hBx.ne',hRef.ne']
      _ ≤ (K₀*u)*(t/ref) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhi Kpos) (div_nonneg ht hRef.le)
end DotFaltIncidence
end

-- FaltActualGoodPointRatioAllCharts
section
open Polynomial
namespace DotFaltIncidence
open DotFaltActualTensorJet DotFaltReciprocity
variable {K : Type*} [NormedField K]
noncomputable def actualLocalTestFactor (g : ℕ) (a b x y : K) : K[X] :=
  if ‖a‖≤1 then affineTestFactor g a b x y
  else reciprocalTestFactor g a⁻¹ ((a⁻¹)^(g+1)*b) x y
theorem affine_ordinate_is_in_unit_disk
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (c x y : K) (hc : ‖c‖≤1) (hx : ‖x‖≤1)
    (hxy : y^2=x^(2*g+1)+c) : ‖y‖≤1 := by
  have hs : ‖y‖^2≤1 := by
    rw [←norm_pow,hxy]
    exact (hna _ _).trans (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hc)
  nlinarith only [hs,norm_nonneg y,sq_nonneg (‖y‖-1)]
theorem actual_good_point_factor_ratio_eq_distance
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (c a b x y : K) (hc : ‖c‖=1)
    (hab : b^2=a^(2*g+1)+c) (hxy : y^2=x^(2*g+1)+c) :
    (actualLocalTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1 =
      localProjectiveGraphDistance g a b x y := by
  have hsmall (a b : K) (ha : ‖a‖≤1) :
      normalizedLocalCurveTuple g a b=powOrdinate g a b := by
    funext i
    simp [normalizedLocalCurveTuple,projectiveChartScale,ha]
  have hrec (x y : K) (h : 1<‖x‖) (hy : y^2=x^(2*g+1)+c) :
      ‖x⁻¹‖<1 ∧ ‖(x⁻¹)^(g+1)*y‖<1 ∧ x*x⁻¹=1 ∧
      x^(g+1)*((x⁻¹)^(g+1)*y)=y := by
    have h0 : x≠0 := fun hz => by simp [hz] at h; linarith
    have hu : ‖x⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    refine ⟨hu,reciprocal_reference_ordinate_lt_one hna g _ _ c hu hc.le
      (affine_to_reciprocal_field_curve g c x y h0 hy),mul_inv_cancel₀ h0,?_⟩
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ h0,one_pow,one_mul]
  have hrev : Function.Surjective (reversePowers g) := (reversePowers_involutive g).surjective
  symm
  apply normalized_local_wedge_max_is_graph_distance g a b x y
  by_cases ha : ‖a‖≤1
  · rw [actualLocalTestFactor,if_pos ha,hsmall a b ha]
    have hb := affine_ordinate_is_in_unit_disk hna g c a b hc.le ha hab
    by_cases hx : ‖x‖≤1
    · rw [hsmall x y hx]
      exact good_affine_factor_ratio_affine hna g a b x y ha hb hx
        (affine_ordinate_is_in_unit_disk hna g c x y hc.le hx hxy)
    · have hx' : 1<‖x‖ := lt_of_not_ge hx
      rw [normalized_curve_tuple_reciprocal g x y hx']
      obtain ⟨hu,hv,hxu,hyv⟩ := hrec x y hx' hxy
      exact good_affine_factor_ratio_reciprocal hna g a b x y _ _ ha hb hu hv hxu hyv
  · have ha' : 1<‖a‖ := lt_of_not_ge ha
    rw [actualLocalTestFactor,if_neg ha,normalized_curve_tuple_reciprocal g a b ha']
    obtain ⟨hu,hv,_,_⟩ := hrec a b ha' hab
    by_cases hx : ‖x‖≤1
    · rw [hsmall x y hx]
      exact normed_wedge_max_swap (good_reciprocal_factor_ratio_affine hna g c a⁻¹ _ x y
        hu hv.le hx (affine_ordinate_is_in_unit_disk hna g c x y hc.le hx hxy) hc hxy)
    · have hx' : 1<‖x‖ := lt_of_not_ge hx
      rw [normalized_curve_tuple_reciprocal g x y hx']
      obtain ⟨hu',hv',hxu,hyv⟩ := hrec x y hx' hxy
      exact normed_wedge_max_reindex (good_reciprocal_factor_ratio_reciprocal hna g a⁻¹ _ x y _ _
        hu.le hv.le hu' hv' hxu hyv) hrev
end DotFaltIncidence
end

-- FaltBadMixedChartLogError
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem bad_reciprocal_factor_ratio_affine_log_error
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (c a b x y : K) (hc0 : c≠0) (hc : ‖c‖≤1)
    (ha : ‖a‖<1) (hb : ‖b‖≤1) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hcurve : y^2=x^(2*g+1)+c) (D : ℝ)
    (hD : IsNormedWedgeMax (powOrdinate g x y) (powOrdinate g a b ∘ reversePowers g) D) :
    |Real.log ((reciprocalTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
       (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1) - Real.log D|≤
      |Real.log ‖c‖| := by
  have hD1 := normed_wedge_max_unique hD
    (nonarch_mixed_normalized_wedge_one hna g x y a b hx hy ha hb)
  obtain ⟨hlo,hup⟩ := reciprocal_pencil_mixed_nonarch_extension hna g c a b x y ha hb hx hc hcurve
  rw [referenceFactor,affine_reference_factor_gauss hna g x y hx hy,div_one,
    reciprocalTestFactor,gauss_linear_eq_max_norm,norm_neg,max_comm,hD1,Real.log_one,sub_zero]
  have h := log_abs_le_of_pos_bounds ‖c‖ 1 _ (norm_pos_iff.mpr hc0) hlo hup
  simpa only [Real.log_one,abs_zero,max_eq_left (abs_nonneg (Real.log ‖c‖))] using h
end DotFaltIncidence
end

-- FaltActualNonarchPointFactorAllCharts
section
open Polynomial
namespace DotFaltIncidence
open DotFaltActualTensorJet DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem actual_nonarch_point_factor_log_error
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (c a b x y : K) (hc : ‖c‖≤1) (hc₀ : c≠0)
    (hab : b^2=a^(2*g+1)+c) (hxy : y^2=x^(2*g+1)+c) :
    |Real.log ((actualLocalTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1) -
        Real.log (localProjectiveGraphDistance g a b x y)| ≤ |Real.log ‖c‖| := by
  have hsmall (a b : K) (ha : ‖a‖≤1) :
      normalizedLocalCurveTuple g a b=powOrdinate g a b := by
    funext i
    simp [normalizedLocalCurveTuple,projectiveChartScale,ha]
  have hrec (x y : K) (h : 1<‖x‖) (hy : y^2=x^(2*g+1)+c) :
      ‖x⁻¹‖<1 ∧ ‖(x⁻¹)^(g+1)*y‖<1 ∧ x*x⁻¹=1 ∧
      x^(g+1)*((x⁻¹)^(g+1)*y)=y := by
    have h0 : x≠0 := fun hz => by simp [hz] at h; linarith
    have hu : ‖x⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    refine ⟨hu,reciprocal_reference_ordinate_lt_one hna g _ _ c hu hc
      (affine_to_reciprocal_field_curve g c x y h0 hy),mul_inv_cancel₀ h0,?_⟩
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ h0,one_pow,one_mul]
  have hrev : Function.Surjective (reversePowers g) := (reversePowers_involutive g).surjective
  have hfinish (D : ℝ) (hD : IsNormedWedgeMax (normalizedLocalCurveTuple g a b)
      (normalizedLocalCurveTuple g x y) D) : localProjectiveGraphDistance g a b x y=D :=
    normalized_local_wedge_max_is_graph_distance _ _ _ _ _ _ hD
  by_cases ha : ‖a‖≤1
  · rw [actualLocalTestFactor,if_pos ha]
    have hb := affine_ordinate_is_in_unit_disk hna g c a b hc ha hab
    have heq : localProjectiveGraphDistance g a b x y =
        (affineTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
        (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1 := by
      apply hfinish
      rw [hsmall a b ha]
      by_cases hx : ‖x‖≤1
      · rw [hsmall x y hx]
        exact good_affine_factor_ratio_affine hna g a b x y ha hb hx
          (affine_ordinate_is_in_unit_disk hna g c x y hc hx hxy)
      · have hx' : 1<‖x‖ := lt_of_not_ge hx
        rw [normalized_curve_tuple_reciprocal g x y hx']
        obtain ⟨hu,hv,hxu,hyv⟩ := hrec x y hx' hxy
        exact good_affine_factor_ratio_reciprocal hna g a b x y _ _ ha hb hu hv hxu hyv
    rw [heq,sub_self,abs_zero]
    exact abs_nonneg _
  · have ha' : 1<‖a‖ := lt_of_not_ge ha
    rw [actualLocalTestFactor,if_neg ha]
    obtain ⟨hu,hv,_,_⟩ := hrec a b ha' hab
    by_cases hx : ‖x‖≤1
    · let P := powOrdinate g x y
      let Q := powOrdinate g a⁻¹ ((a⁻¹)^(g+1)*b) ∘ reversePowers g
      let D := Finset.univ.sup' Finset.univ_nonempty (fun ij : WedgeCoords g × WedgeCoords g =>
        ‖P ij.1*Q ij.2-P ij.2*Q ij.1‖)
      have hD : IsNormedWedgeMax P Q D := by
        refine ⟨fun i j => Finset.le_sup' (f:=fun ij : WedgeCoords g × WedgeCoords g =>
          ‖P ij.1*Q ij.2-P ij.2*Q ij.1‖) (Finset.mem_univ (i,j)),?_⟩
        obtain ⟨ij,_,hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun ij : WedgeCoords g × WedgeCoords g =>
          ‖P ij.1*Q ij.2-P ij.2*Q ij.1‖)
        exact ⟨ij.1,ij.2,hij.symm⟩
      have heq : localProjectiveGraphDistance g a b x y=D := by
        apply hfinish
        rw [hsmall x y hx,normalized_curve_tuple_reciprocal g a b ha']
        exact normed_wedge_max_swap hD
      rw [heq]
      exact bad_reciprocal_factor_ratio_affine_log_error hna g c a⁻¹ _ x y hc₀ hc hu hv.le hx
        (affine_ordinate_is_in_unit_disk hna g c x y hc hx hxy) hxy D hD
    · have hx' : 1<‖x‖ := lt_of_not_ge hx
      obtain ⟨hu',hv',hxu,hyv⟩ := hrec x y hx' hxy
      have heq : localProjectiveGraphDistance g a b x y =
          (reciprocalTestFactor g a⁻¹ ((a⁻¹)^(g+1)*b) x y).gaussNorm (normRingSeminorm K) 1 /
          (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1 := by
        apply hfinish
        rw [normalized_curve_tuple_reciprocal g a b ha',normalized_curve_tuple_reciprocal g x y hx']
        exact normed_wedge_max_reindex (good_reciprocal_factor_ratio_reciprocal hna g a⁻¹ _ x y _ _
          hu.le hv.le hu' hv' hxu hyv) hrev
      rw [heq,sub_self,abs_zero]
      exact abs_nonneg _
end DotFaltIncidence
end

-- FaltSelfReflectedWedgePowerOrdinate
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem power_ordinate_self_reflected_wedge (g : ℕ) (x y : K) :
    IsNormedWedgeMax (powOrdinate g x (-y)) (powOrdinate g x y)
      (‖(2:K)*y‖*(max 1 ‖x‖)^(g+1)) := by
  let R := max 1 ‖x‖
  have hR : 1≤R := le_max_left _ _
  have hpow (i : Fin (g+2)) : ‖x^i.val‖≤R^(g+1) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hR (by have := i.isLt; omega))
  refine ⟨?_,?_⟩
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [powOrdinate,mul_comm] <;> positivity
      | inr j =>
        change ‖x^i.val*y-(-y)*x^i.val‖≤_
        rw [show x^i.val*y-(-y)*x^i.val=2*y*x^i.val by ring,norm_mul]
        exact mul_le_mul_of_nonneg_left (hpow i) (norm_nonneg _)
    | inr i =>
      cases j with
      | inl j =>
        change ‖(-y)*x^j.val-x^j.val*y‖≤_
        rw [show (-y)*x^j.val-x^j.val*y=-(2*y*x^j.val) by ring,norm_neg,norm_mul]
        exact mul_le_mul_of_nonneg_left (hpow j) (norm_nonneg _)
      | inr j => simp [powOrdinate] <;> positivity
  · let j : WedgeCoords g := Sum.inr 0
    by_cases hx : ‖x‖≤1
    · let i : WedgeCoords g := Sum.inl ⟨0,by omega⟩
      refine ⟨i,j,?_⟩
      have hRi : R=1 := max_eq_left hx
      change ‖x^0*y-(-y)*x^0‖=‖(2:K)*y‖*R^(g+1)
      rw [hRi,one_pow,pow_zero,mul_one,one_mul]
      congr 1
      ring
    · let i : WedgeCoords g := Sum.inl ⟨g+1,by omega⟩
      refine ⟨i,j,?_⟩
      have hRi : R=‖x‖ := max_eq_right (le_of_not_ge hx)
      change ‖x^(g+1)*y-(-y)*x^(g+1)‖=‖(2:K)*y‖*R^(g+1)
      rw [show x^(g+1)*y-(-y)*x^(g+1)=2*y*x^(g+1) by ring,norm_mul,norm_pow,hRi]
end DotFaltActualTensorJet
end

-- FaltPadicWedgeScaling
section
namespace DotFaltActualTensorJet
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
noncomputable def padicProjectiveScale (g : ℕ) (x : ℚ_[p]) : ℚ_[p] :=
  if ‖x‖ ≤ 1 then 1 else (x⁻¹)^(g+1)
theorem padicProjectiveScale_norm (g : ℕ) (x : ℚ_[p]) :
    ‖padicProjectiveScale g x‖ = ((max 1 ‖x‖)^(g+1))⁻¹ := by
  by_cases h : ‖x‖ ≤ 1
  · simp [padicProjectiveScale,h]
  · rw [padicProjectiveScale,ite_eq_right h,max_eq_right (le_of_not_ge h),
      norm_pow,norm_inv,inv_pow]
theorem padicRothTuple_eq_scale (g : ℕ) (x y : ℚ_[p]) (a : WedgeCoords g) :
    padicRothTuple g x y a = padicProjectiveScale g x * powOrdinate g x y a := by
  by_cases h : ‖x‖ ≤ 1
  · simp [padicRothTuple,padicProjectiveScale,h]
  · have hx : x ≠ 0 := by rintro rfl; simp at h
    rw [padicRothTuple,padicProjectiveScale,ite_eq_right h,ite_eq_right h]
    cases a with
    | inr z => simp [powOrdinate,reversePowers,mul_comm]
    | inl k =>
      change (x⁻¹)^(Fin.rev k).val = (x⁻¹)^(g+1)*x^k.val
      rw [Fin.val_rev]
      have hk : k.val ≤ g+1 := by have := k.isLt; omega
      have hn : g+1 = ((g+2)-(k.val+1))+k.val := by omega
      have hprod : (x⁻¹)^k.val*x^k.val = 1 := by rw [← mul_pow,inv_mul_cancel₀ hx,one_pow]
      conv_rhs => rw [hn,pow_add,mul_assoc,hprod,mul_one]
theorem padicRothDistance_projective_formula (g : ℕ) (c : ℤ) (x y x' y' : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hxy' : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    let X := powOrdinate g x (-y)
    let Y := powOrdinate g x' y'
    let H := (max 1 ‖x‖)^(g+1)*(max 1 ‖x'‖)^(g+1)
    IsWedgeMax X Y (H*padicRothDistance g x y x' y') := by
  intro X Y H
  obtain ⟨hle,⟨a,b,heq⟩⟩ := padicRothDistance_isWedgeMax g c x y x' y' hxy hxy'
  have hH : 0 < H := mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
    (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  have hscale (a b : WedgeCoords g) :
      ‖padicRothTuple g x (-y) a * padicRothTuple g x' y' b -
        padicRothTuple g x (-y) b * padicRothTuple g x' y' a‖ =
      ‖X a*Y b-X b*Y a‖ / H := by
    simp only [padicRothTuple_eq_scale]
    rw [show (padicProjectiveScale g x * X a) * (padicProjectiveScale g x' * Y b) -
        (padicProjectiveScale g x * X b) * (padicProjectiveScale g x' * Y a) =
        (padicProjectiveScale g x * padicProjectiveScale g x') * (X a*Y b-X b*Y a) by ring]
    rw [norm_mul,norm_mul,padicProjectiveScale_norm,padicProjectiveScale_norm]
    dsimp [H]
    rw [div_eq_mul_inv,mul_inv]
    ac_rfl
  refine ⟨fun i j => ?_,⟨a,b,?_⟩⟩
  · have h := hle i j
    rw [hscale,div_le_iff₀ hH] at h
    simpa only [mul_comm (padicRothDistance g x y x' y') H] using h
  · rw [hscale,div_eq_iff hH.ne'] at heq
    simpa only [mul_comm (padicRothDistance g x y x' y') H] using heq
end DotFaltActualTensorJet
end

-- FaltSelfReflectedDistanceExact
section
namespace DotFaltActualTensorJet
open scoped Padic
theorem real_self_reflected_distance_exact (g : ℕ) (x y : ℝ) :
    realRothProjectiveDistance g x y x y=|(2:ℝ)*y|/realProjectiveScale g x := by
  let B := realProjectiveScale g x
  have hB : 0<B := realProjectiveScale_pos _ _
  have h := power_ordinate_self_reflected_wedge g x y
  change IsNormedWedgeMax (powOrdinate g x (-y)) (powOrdinate g x y) (‖(2:ℝ)*y‖*B) at h
  have hineq (i j : WedgeCoords g) : realReflectedMinor g x y x y (i,j)≤|(2:ℝ)*y|/B := by
    dsimp only [realReflectedMinor]
    change |_|/(B*B)≤|(2:ℝ)*y|/B
    rw [show |(2:ℝ)*y|/B=(|(2:ℝ)*y| * B)/(B*B) by field_simp [hB.ne']]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using h.1 i j) (mul_nonneg hB.le hB.le)
  apply le_antisymm
  · unfold realRothProjectiveDistance
    exact Finset.sup'_le _ _ (fun ij _ => hineq ij.1 ij.2)
  · obtain ⟨i,j,he⟩ := h.2
    have hhit : realReflectedMinor g x y x y (i,j)=|(2:ℝ)*y|/B := by
      unfold realReflectedMinor
      change |_|/(B*B)=_
      have hh := congrArg (fun t : ℝ => t/(B*B)) he
      rw [show |(2:ℝ)*y|/B=(|(2:ℝ)*y| * B)/(B*B) by field_simp [hB.ne']]
      simpa only [Real.norm_eq_abs] using hh
    rw [←hhit]
    exact Finset.le_sup' (f:=realReflectedMinor g x y x y) (Finset.mem_univ (i,j))
theorem padic_self_reflected_distance_exact (p : ℕ) [Fact (Nat.Prime p)]
    (g : ℕ) (c : ℤ) (x y : ℚ_[p]) (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) :
    padicRothDistance g x y x y=‖(2:ℚ_[p])*y‖/(max 1 ‖x‖)^(g+1) := by
  let B := (max 1 ‖x‖)^(g+1)
  have hB : 0<B := by dsimp [B]; positivity
  have hg := power_ordinate_self_reflected_wedge g x y
  have hd := padicRothDistance_projective_formula g c x y x y hxy hxy
  change IsNormedWedgeMax (powOrdinate g x (-y)) (powOrdinate g x y)
    ((B*B)*padicRothDistance g x y x y) at hd
  have he := DotFaltReciprocity.normed_wedge_max_unique hd hg
  change padicRothDistance g x y x y=‖(2:ℚ_[p])*y‖/B
  apply (eq_div_iff hB.ne').2
  apply mul_left_cancel₀ hB.ne'
  calc
    _ = (B*B)*padicRothDistance g x y x y := by ring
    _ = _ := he.trans (by ring)
end DotFaltActualTensorJet
end

-- FaltLocalGraphMatchesRoth
section
namespace DotFaltActualTensorJet
open scoped Padic
theorem local_real_graph_is_roth_distance (g : ℕ) (x y z t : ℝ) :
    localProjectiveGraphDistance g x (-y) z t=realRothProjectiveDistance g x y z t := by
  unfold realRothProjectiveDistance localProjectiveGraphDistance realReflectedMinor realProjectiveScale
  simp only [Real.norm_eq_abs]
  let B : ℝ := (max 1 |x|)^(g+1)*(max 1 |z|)^(g+1)
  have hB : 0<B := by dsimp [B]; positivity
  let F := fun (i : WedgeCoords g × WedgeCoords g) => |powOrdinate g x (-y) i.1*powOrdinate g z t i.2-
    powOrdinate g x (-y) i.2*powOrdinate g z t i.1|
  change (Finset.univ.sup' Finset.univ_nonempty F)/B =
    Finset.univ.sup' Finset.univ_nonempty (fun i => F i/B)
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    rw [he]
    exact Finset.le_sup' (f:=fun i => F i/B) hi
  · apply Finset.sup'_le _ _
    intro i hi
    exact div_le_div_of_nonneg_right (Finset.le_sup' (f:=F) hi) hB.le
theorem local_padic_graph_is_roth_distance (p : ℕ) [Fact (Nat.Prime p)]
    (g : ℕ) (c : ℤ) (x y z t : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hzt : t^2=z^(2*g+1)+(c:ℚ_[p])) :
    localProjectiveGraphDistance g x (-y) z t=padicRothDistance g x y z t := by
  have h := padicRothDistance_projective_formula g c x y z t hxy hzt
  rw [local_graph_distance_of_wedge_max _ _ _ _ _ _ h]
  exact mul_div_cancel_left₀ _ (by positivity)
end DotFaltActualTensorJet
end

-- FaltArchReciprocalPointRatioBox
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem arch_reciprocal_actual_ratio_same_chart
    (g : ℕ) (a b x y : K) (ha : 1<‖a‖) (hx : 1<‖x‖)
    (R l u : ℝ) (hR : 1≤R) (hB : ‖(a⁻¹)^(g+1)*b‖≤R) (hl : 0<l)
    (hlo : l ≤ (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1))
    (hhi : (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1)≤u) :
    let ratio := (reciprocalTestFactor g a⁻¹ ((a⁻¹)^(g+1)*b) x y).gaussNorm (normRingSeminorm K) 1 /
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1
    let δ := localProjectiveGraphDistance g a b x y
    ratio≤δ/l ∧ δ≤(2*R^(g+1)*((g+1:ℕ)*R^(g+1))*u)*ratio := by
  intro ratio δ
  let A := a⁻¹
  let B := (a⁻¹)^(g+1)*b
  let U := x⁻¹
  let V := (x⁻¹)^(g+1)*y
  let P := powOrdinate g A B
  let Q := powOrdinate g U V
  let F : WedgeCoords g × WedgeCoords g → ℝ := fun i => ‖P i.1*Q i.2-P i.2*Q i.1‖
  let D := Finset.univ.sup' Finset.univ_nonempty F
  have hD : IsNormedWedgeMax P Q D := by
    refine ⟨fun i j => Finset.le_sup' (f:=F) (Finset.mem_univ (i,j)),?_⟩
    obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    exact ⟨i,j,hEq.symm⟩
  have hδ : δ=D := by
    apply normalized_local_wedge_max_is_graph_distance g a b x y
    rw [normalized_curve_tuple_reciprocal g a b ha,normalized_curve_tuple_reciprocal g x y hx]
    exact normed_wedge_max_reindex hD (reversePowers_involutive g).surjective
  have hU : ‖U‖≤R := by dsimp [U]; rw [norm_inv]; exact (inv_le_one_of_one_le₀ hx.le).trans hR
  have hA : ‖A‖≤R := by dsimp [A]; rw [norm_inv]; exact (inv_le_one_of_one_le₀ ha.le).trans hR
  obtain ⟨h₁,h₂⟩ := bounded_arch_wedge_of_power_ordinate g A B U V R D hR hA hB hU hD
  have hx0 : x≠0 := fun h => by simp [h] at hx; linarith
  have huv : x^(g+1)*V=y := by
    dsimp [V]
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hx0,one_pow,one_mul]
  have hchart := (pencil_factors_reciprocal_chart g A B x y U V (mul_inv_cancel₀ hx0) huv).1
  let M := max ‖U-A‖ ‖V-B‖
  let C := (max 1 ‖x‖)^(g+1)
  let Ref := (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/C
  have hRef : 0<Ref := hl.trans_le hlo
  have hC : 0<C := by dsimp [C]; positivity
  have hRef0 : (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1≠0 := by
    intro h
    have hh : Ref=0 := by simp [Ref,h]
    linarith only [hRef,hh]
  have hratio : ratio=M/Ref := by
    dsimp only [ratio,Ref]
    unfold reciprocalTestFactor
    rw [hchart,gauss_const_mul_normed_field,norm_pow,gauss_linear_eq_max_norm,norm_sub_rev]
    change ‖x‖^(g+1)*M/(referenceFactor g x y).gaussNorm (normRingSeminorm K) 1=M/_
    dsimp [C]
    rw [max_eq_right hx.le]
    field_simp [hRef0, (zero_lt_one.trans hx).ne']
    <;> ring
  rw [hδ,hratio]
  have hM : 0≤M := (norm_nonneg _).trans (le_max_left _ _)
  have hK : (0:ℝ)≤2*R^(g+1)*((g+1:ℕ)*R^(g+1)) := by positivity
  constructor
  · exact (div_le_div_of_nonneg_left hM hl hlo).trans (div_le_div_of_nonneg_right h₁ hl.le)
  · calc
      D≤2*R^(g+1)*((g+1:ℕ)*R^(g+1))*M := h₂
      _ = (2*R^(g+1)*((g+1:ℕ)*R^(g+1))*Ref)*(M/Ref) := by field_simp [hRef.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hK) (div_nonneg hM hRef.le)
end DotFaltIncidence
end

-- FaltArchMixedCutoff
section
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem arch_reciprocal_ordinate_squared
    (g : ℕ) (c u v : K) (hu : ‖u‖≤1) (h : v^2=u+c*u^(2*g+2)) :
    ‖v‖^2≤(1+‖c‖)*‖u‖ := by
  have hp : ‖u‖^(2*g+2)≤‖u‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg u) hu (by omega : 1≤2*g+2)
  have hh := norm_add_le u (c*u^(2*g+2))
  rw [←h,norm_pow,norm_mul,norm_pow] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left hp (norm_nonneg c)]
theorem arch_affine_mixed_box_cutoff
    (g : ℕ) (c : K) (R : ℝ) (hR : 1≤R) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∀ a b u v : K,
      ‖a‖≤R → ‖b‖≤R → ‖u‖≤ε → v^2=u+c*u^(2*g+2) →
      ‖v‖+‖b‖*‖u‖^(g+1)+‖a‖*‖u‖≤1/2 ∧ ‖a*u‖≤1/2 := by
  let ε := min ((36*(1+‖c‖))⁻¹) ((6*R)⁻¹)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε₁ : ε≤1 := by
    exact (min_le_right _ _).trans
      (inv_le_one_of_one_le₀ (by linarith only [hR] : 1≤6*R))
  refine ⟨ε,hε,hε₁,?_⟩
  intro a b u v ha hb hu hvEq
  have hu1 : ‖u‖≤1 := hu.trans hε₁
  have hvc := arch_reciprocal_ordinate_squared g c u v hu1 hvEq
  have hl : 0<1+‖c‖ := by positivity
  have hh : (1+‖c‖)*‖u‖≤1/36 := by
    exact (mul_le_mul_of_nonneg_left (hu.trans (min_le_left _ _)) hl.le).trans_eq
      (by field_simp <;> ring)
  have hv : ‖v‖≤1/6 := by
    nlinarith only [hvc.trans hh,sq_nonneg (‖v‖-1/6)]
  have hRu : R*‖u‖≤1/6 := by
    exact (mul_le_mul_of_nonneg_left (hu.trans (min_le_right _ _)) (zero_le_one.trans hR)).trans_eq
      (by field_simp <;> ring)
  have hp : ‖u‖^(g+1)≤‖u‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega : 1≤g+1)
  have ha' := (mul_le_mul_of_nonneg_right ha (norm_nonneg u)).trans hRu
  have hb' := (mul_le_mul hb hp (pow_nonneg (norm_nonneg u) _) (zero_le_one.trans hR)).trans hRu
  exact ⟨by linarith only [hv,ha',hb'],by rw [norm_mul]; exact ha'.trans (by norm_num)⟩
end DotFaltIncidence
end

-- FaltRatioSeparatedBoxes
section
namespace DotFaltIncidence
theorem ratio_comparison_of_separated_boxes
    (t r δ a A b B d D : ℝ)
    (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ht₁ : a≤t) (ht₂ : t≤A) (hr₁ : b≤r) (hr₂ : r≤B)
    (hδ₁ : d≤δ) (hδ₂ : δ≤D) :
    t/r ≤ (A/(b*d))*δ ∧ δ ≤ (D*B/a)*(t/r) := by
  have hr : 0<r := hb.trans_le hr₁
  have hA : 0≤A := ha.le.trans (ht₁.trans ht₂)
  have hD : 0≤D := hd.le.trans (hδ₁.trans hδ₂)
  have hB : 0<B := hr.trans_le hr₂
  constructor
  · calc
      t/r ≤ t/b := div_le_div_of_nonneg_left (ha.le.trans ht₁) hb hr₁
      _ ≤ A/b := div_le_div_of_nonneg_right ht₂ hb.le
      _ = (A/(b*d))*d := by field_simp [hb.ne',hd.ne']
      _ ≤ (A/(b*d))*δ := mul_le_mul_of_nonneg_left hδ₁ (div_nonneg hA (mul_nonneg hb.le hd.le))
  · have hlow : a/B≤t/r := (div_le_div_of_nonneg_right ht₁ hB.le).trans
      (div_le_div_of_nonneg_left (ha.le.trans ht₁) hr hr₂)
    calc
      δ ≤ D := hδ₂
      _ = (D*B/a)*(a/B) := by field_simp [ha.ne',hB.ne']
      _ ≤ (D*B/a)*(t/r) := mul_le_mul_of_nonneg_left hlow (div_nonneg (mul_nonneg hD hB.le) ha.le)
end DotFaltIncidence
end

-- FaltArchAffineMixedPointRatio
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem power_ordinate_uniform_box (g : ℕ) (u v : K) (R : ℝ)
    (hR : 1≤R) (hu : ‖u‖≤R) (hv : ‖v‖≤R) :
    ∀ i,‖powOrdinate g u v i‖≤R^(g+1) := by
  intro i
  cases i with
  | inl k =>
    change ‖u^k.val‖≤_
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu _).trans
      (pow_le_pow_right₀ hR (by have := k.isLt; omega))
  | inr k =>
    exact hv.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR (by omega : 1≤g+1))
theorem arch_affine_test_separated_reciprocal_ratio
    (g : ℕ) (a b x y : K) (R l U₀ : ℝ) (hR : 1≤R)
    (ha : ‖a‖≤R) (hb : ‖b‖≤R) (hx : 1<‖x‖)
    (hgap : let u := x⁻¹; let v := (x⁻¹)^(g+1)*y
      ‖v‖+‖b‖*‖u‖^(g+1)+‖a‖*‖u‖≤1/2)
    (hprod : ‖a*x⁻¹‖≤1/2) (hl : 0<l)
    (hlo : l ≤ (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1))
    (hhi : (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1)≤U₀) :
    let ratio := (affineTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1
    let δ := localProjectiveGraphDistance g a b x y
    ratio ≤ ((3/2:ℝ)/(l*(1/(2*R^(g+1)))))*δ ∧
      δ ≤ (2*R^(g+1)*U₀/(1/2))*ratio := by
  intro ratio δ
  let u := x⁻¹
  let v := (x⁻¹)^(g+1)*y
  change ‖v‖+‖b‖*‖u‖^(g+1)+‖a‖*‖u‖≤1/2 at hgap
  have hx0 : x≠0 := fun h => by simp [h] at hx; linarith
  have hu : ‖u‖≤1 := by dsimp [u]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hx.le
  have hv : ‖v‖≤1 := by
    linarith only [hgap,mul_nonneg (norm_nonneg b) (pow_nonneg (norm_nonneg u) (g+1)),
      mul_nonneg (norm_nonneg a) (norm_nonneg u)]
  let P := powOrdinate g a b
  let Q := powOrdinate g u v ∘ reversePowers g
  let F : WedgeCoords g × WedgeCoords g → ℝ := fun i => ‖P i.1*Q i.2-P i.2*Q i.1‖
  let D := Finset.univ.sup' Finset.univ_nonempty F
  have hD : IsNormedWedgeMax P Q D := by
    refine ⟨fun i j => Finset.le_sup' (f:=F) (Finset.mem_univ (i,j)),?_⟩
    obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    exact ⟨i,j,hEq.symm⟩
  obtain ⟨h₁,h₂⟩ := mixed_arch_wedge_box g a b u v (R^(g+1)) 1 D hprod
    (power_ordinate_uniform_box g a b R hR ha hb)
    (by simpa only [one_pow] using power_ordinate_uniform_box g u v 1 le_rfl hu hv) hD
  let B := (max 1 ‖a‖)^(g+1)
  have hB : 0<B := by dsimp [B]; positivity
  have hδ : δ=D/B := by
    have hw := normed_wedge_max_scale P Q D (projectiveChartScale g a) 1 hD
    rw [norm_one,mul_one,projectiveChartScale_norm] at hw
    simp only [one_mul, ←div_eq_inv_mul] at hw
    apply normalized_local_wedge_max_is_graph_distance g a b x y
    rw [normalized_curve_tuple_reciprocal g x y hx]
    exact hw
  have hB1 : 1≤B := one_le_pow₀ (le_max_left _ _)
  have hBR : B≤R^(g+1) := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hR ha) _
  have hδ₁ : 1/(2*R^(g+1))≤δ := by
    rw [hδ]
    calc
      _ = (1/2)/(R^(g+1)) := by ring
      _ ≤ (1/2)/B := div_le_div_of_nonneg_left (by norm_num) hB hBR
      _ ≤ _ := div_le_div_of_nonneg_right h₁ hB.le
  have hδ₂ : δ≤2*R^(g+1) := by
    rw [hδ]
    exact (div_le_self (by linarith only [h₁]) hB1).trans (by simpa only [mul_one] using h₂)
  have hxb : x^(g+1)*v=y := by
    dsimp [v]
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hx0,one_pow,one_mul]
  let Ref := (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1/(max 1 ‖x‖)^(g+1)
  let T₀ := (affineTestMixedFactor g a b u v).gaussNorm (normRingSeminorm K) 1
  have hRef : 0<Ref := hl.trans_le hlo
  have hRef0 : (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1≠0 := by
    intro h
    have hh : Ref=0 := by simp [Ref,h]
    linarith only [hRef,hh]
  have hEq : ratio=T₀/Ref := by
    dsimp only [ratio,Ref]
    rw [affine_test_factor_reciprocal_scale g a b x y u v (mul_inv_cancel₀ hx0) hxb,
      gauss_const_mul_normed_field,norm_pow,max_eq_right hx.le]
    change ‖x‖^(g+1)*T₀/_=_
    field_simp [hRef0, (zero_lt_one.trans hx).ne']
    <;> ring
  rw [hEq]
  exact ratio_comparison_of_separated_boxes T₀ Ref δ _ _ _ _ _ _
    (by norm_num) hl (by positivity)
    (arch_affine_test_reciprocal_lower g a b u v hgap)
    (arch_affine_mixed_gauss_upper g a b u v hu hgap) hlo hhi hδ₁ hδ₂
end DotFaltIncidence
end
