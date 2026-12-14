import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk026

-- FaltArchReciprocalMixedPointRatio
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem arch_reciprocal_test_separated_affine_ratio
    (g : ℕ) (c a b x y : K) (η l U₀ : ℝ)
    (ha : 1<‖a‖) (hx : ‖x‖≤1)
    (hη : 0<η) (hη₁ : η≤1) (hc : 4*η≤‖c‖)
    (hu : ‖a⁻¹‖≤1/2) (hv : ‖(a⁻¹)^(g+1)*b‖≤η/2)
    (hcurve : y^2=x^(2*g+1)+c) (hl : 0<l)
    (hlo : l≤(referenceFactor g x y).gaussNorm (normRingSeminorm K) 1)
    (hhi : (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1≤U₀) :
    let ratio := (reciprocalTestFactor g a⁻¹ ((a⁻¹)^(g+1)*b) x y).gaussNorm (normRingSeminorm K) 1 /
      (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1
    let δ := localProjectiveGraphDistance g a b x y
    ratio ≤ ((2+‖c‖)/(l*(1/2)))*δ ∧
      δ ≤ (2*(1+‖c‖)^(g+1)*U₀/(min (η^g/2) (η/2)))*ratio := by
  intro ratio δ
  let u := a⁻¹
  let v := (a⁻¹)^(g+1)*b
  let P := powOrdinate g x y
  let Q := powOrdinate g u v ∘ reversePowers g
  let F : WedgeCoords g × WedgeCoords g → ℝ := fun i => ‖P i.1*Q i.2-P i.2*Q i.1‖
  let D := Finset.univ.sup' Finset.univ_nonempty F
  have hD : IsNormedWedgeMax P Q D := by
    refine ⟨fun i j => Finset.le_sup' (f:=F) (Finset.mem_univ (i,j)),?_⟩
    obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    exact ⟨i,j,hEq.symm⟩
  have hδ : δ=D := by
    apply normalized_local_wedge_max_is_graph_distance g a b x y
    rw [normalized_curve_tuple_reciprocal g a b ha]
    have hx' : normalizedLocalCurveTuple g x y=powOrdinate g x y := by
      funext i
      simp [normalizedLocalCurveTuple,projectiveChartScale,hx]
    rw [hx']
    exact normed_wedge_max_swap hD
  have hxu : ‖x*u‖≤1/2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hu
  have R1 : (1:ℝ)≤1+‖c‖ := by have := norm_nonneg c; linarith
  have hP := power_ordinate_uniform_box g x y (1+‖c‖) R1 (hx.trans R1)
    (curve_ordinate_norm_le_of_small_abscissa g c x y hx hcurve)
  have hv₀ : ‖v‖≤1/2 := hv.trans (by linarith only [hη₁])
  have hQ := power_ordinate_uniform_box g u v 1 le_rfl (hu.trans (by norm_num)) (hv₀.trans (by norm_num))
  obtain ⟨hDL,hDU⟩ := mixed_arch_wedge_box g x y u v _ 1 D hxu hP
    (by simpa only [one_pow] using hQ) hD
  rw [hδ]
  change _ / _≤_ ∧ _
  apply ratio_comparison_of_separated_boxes
  · exact lt_min (div_pos (pow_pos hη _) (by norm_num)) (div_pos hη (by norm_num))
  · exact hl
  · norm_num
  · exact arch_reciprocal_test_affine_lower g c u v x y η hη hη₁ hc hx hu hv hcurve
  · exact arch_reciprocal_mixed_gauss_upper g c u v x y hx hu hv₀ hcurve
  · exact hlo
  · exact hhi
  · exact hDL
  · simpa only [mul_one] using hDU
end DotFaltIncidence
end

-- FaltArchReciprocalTestCutoff
section
namespace DotFaltIncidence
open DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem arch_affine_ordinate_bounded
    (g : ℕ) (c x y : K) (T : ℝ) (hT : 1≤T) (hx : ‖x‖≤T)
    (h : y^2=x^(2*g+1)+c) : ‖y‖≤1+T^(2*g+1)+‖c‖ := by
  have hd := norm_add_le (x^(2*g+1)) c
  rw [←h,norm_pow,norm_pow] at hd
  have hp := pow_le_pow_left₀ (norm_nonneg x) hx (2*g+1)
  by_contra! hn
  have h1 : 1≤‖y‖ := by
    linarith only [hn,pow_nonneg (zero_le_one.trans hT) (2*g+1),norm_nonneg c]
  have hq : ‖y‖≤‖y‖^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
  linarith only [hd,hp,hn,hq]
theorem arch_reciprocal_test_cutoff (g : ℕ) (c : K) (hc : c≠0) :
    ∃ η T : ℝ, 0<η ∧ η≤1 ∧ 4*η≤‖c‖ ∧ 1≤T ∧
      ∀ a b : K, T<‖a‖ → b^2=a^(2*g+1)+c →
        ‖a⁻¹‖≤1/2 ∧ ‖(a⁻¹)^(g+1)*b‖≤η/2 := by
  let η := min 1 (‖c‖/4)
  have hη : 0<η := lt_min zero_lt_one (div_pos (norm_pos_iff.mpr hc) (by norm_num))
  have hη₁ : η≤1 := min_le_left _ _
  have hcη : 4*η≤‖c‖ := by have h := min_le_right (1:ℝ) (‖c‖/4); linarith only [h]
  let ε := min (1/2:ℝ) (η^2/(4*(1+‖c‖)))
  have he : 0<ε := by dsimp [ε]; positivity
  have he₁ : ε≤1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨η,ε⁻¹,hη,hη₁,hcη,by simpa using (inv_le_inv₀ zero_lt_one he).2 he₁,?_⟩
  intro a b ha hab
  have ha0' : 0<‖a‖ := (inv_pos.mpr he).trans ha
  have ha0 : a≠0 := norm_pos_iff.mp ha0'
  have hau : ‖a⁻¹‖≤ε := by
    rw [norm_inv]
    exact ((inv_le_inv₀ ha0' (inv_pos.mpr he)).2 ha.le).trans_eq (inv_inv _)
  have hu₁ : ‖a⁻¹‖≤1 := hau.trans he₁
  have hv := arch_reciprocal_ordinate_squared g c a⁻¹ ((a⁻¹)^(g+1)*b) hu₁
    (affine_to_reciprocal_field_curve g c a b ha0 hab)
  have hc1 : 0<1+‖c‖ := by positivity
  have huv : (1+‖c‖)*‖a⁻¹‖≤(η/2)^2 := by
    exact (mul_le_mul_of_nonneg_left (hau.trans (min_le_right _ _)) hc1.le).trans_eq
      (by field_simp [hc1.ne'] <;> ring)
  refine ⟨hau.trans (min_le_left _ _),?_⟩
  nlinarith only [hv.trans huv,sq_nonneg (‖(a⁻¹)^(g+1)*b‖-η/2),hη]
end DotFaltIncidence
end

-- FaltArchPointFactorRatioUniform
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
set_option maxHeartbeats 3000000 in
noncomputable def actualArchTestFactor (g : ℕ) (T : ℝ) (a b x y : K) : K[X] :=
  if ‖a‖≤T then affineTestFactor g a b x y
  else reciprocalTestFactor g a⁻¹ ((a⁻¹)^(g+1)*b) x y
set_option maxHeartbeats 3000000 in
theorem arch_point_factor_ratio_uniform
    (g : ℕ) (c : K) (hc : c≠0) :
    ∃ T C : ℝ, 1≤T ∧ 1≤C ∧ ∀ a b x y : K,
      b^2=a^(2*g+1)+c → y^2=x^(2*g+1)+c →
      let E := (actualArchTestFactor g T a b x y).gaussNorm (normRingSeminorm K) 1/
        (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1
      let δ := localProjectiveGraphDistance g a b x y
      E≤C*δ ∧ δ≤C*E := by
  obtain ⟨η,T,hη,hη₁,hcη,hT,hrec⟩ := arch_reciprocal_test_cutoff g c hc
  obtain ⟨l,U₁,hl,href⟩ := arch_reference_normalized_uniform g c
  let U₀ := max 1 U₁
  have hU₀ : 0<U₀ := zero_lt_one.trans_le (le_max_left _ _)
  let R₀ := 1+T^(2*g+1)+‖c‖+T
  have hR₀ : 1≤R₀ := by dsimp [R₀]; nlinarith only [hT,norm_nonneg c,pow_nonneg (zero_le_one.trans hT) (2*g+1)]
  have hTR : T≤R₀ := by dsimp [R₀]; nlinarith only [norm_nonneg c,pow_nonneg (zero_le_one.trans hT) (2*g+1)]
  obtain ⟨ε,hε,hε₁,hmix⟩ := arch_affine_mixed_box_cutoff g c R₀ hR₀
  let R := R₀+ε⁻¹
  have hRle : R₀≤R := le_add_of_nonneg_right (inv_nonneg.mpr hε.le)
  have hεR : ε⁻¹≤R := le_add_of_nonneg_left (zero_le_one.trans hR₀)
  have hR : 1≤R := hR₀.trans hRle
  let A₁ := (1+R^g)*R^(g+1)/l
  let B₁ := 2*R^(g+1)*((g+1:ℕ)*R^(g+1))*(1+R^g)*U₀
  let A₂ := (3/2:ℝ)/(l*(1/(2*R₀^(g+1))))
  let B₂ := 2*R₀^(g+1)*U₀/(1/2)
  let A₃ := 1/l
  let B₃ := 2*(g+1:ℕ)*U₀
  let A₄ := (2+‖c‖)/(l*(1/2))
  let B₄ := 2*(1+‖c‖)^(g+1)*U₀/(min (η^g/2) (η/2))
  let C := 1+A₁+B₁+A₂+B₂+A₃+B₃+A₄+B₄
  have pA₁ : 0≤A₁ := by dsimp [A₁]; positivity
  have pB₁ : 0≤B₁ := by dsimp [B₁]; positivity
  have pA₂ : 0≤A₂ := by dsimp [A₂]; positivity
  have pB₂ : 0≤B₂ := by dsimp [B₂]; positivity
  have pA₃ : 0≤A₃ := by dsimp [A₃]; positivity
  have pB₃ : 0≤B₃ := by dsimp [B₃]; positivity
  have pA₄ : 0≤A₄ := by dsimp [A₄]; positivity
  have pB₄ : 0≤B₄ := by
    dsimp [B₄]
    have hp : 0<min (η^g/2) (η/2) := lt_min (by positivity) (by positivity)
    exact div_nonneg (by positivity) hp.le
  have hC : 1≤C := by dsimp [C]; linarith only [pA₁,pB₁,pA₂,pB₂,pA₃,pB₃,pA₄,pB₄]
  have hmajor : A₁≤C ∧ B₁≤C ∧ A₂≤C ∧ B₂≤C ∧ A₃≤C ∧ B₃≤C ∧ A₄≤C ∧ B₄≤C := by
    dsimp [C]
    exact ⟨by linarith only [pB₁,pA₂,pB₂,pA₃,pB₃,pA₄,pB₄],
      by linarith only [pA₁,pA₂,pB₂,pA₃,pB₃,pA₄,pB₄],
      by linarith only [pA₁,pB₁,pB₂,pA₃,pB₃,pA₄,pB₄],
      by linarith only [pA₁,pB₁,pA₂,pA₃,pB₃,pA₄,pB₄],
      by linarith only [pA₁,pB₁,pA₂,pB₂,pB₃,pA₄,pB₄],
      by linarith only [pA₁,pB₁,pA₂,pB₂,pA₃,pA₄,pB₄],
      by linarith only [pA₁,pB₁,pA₂,pB₂,pA₃,pB₃,pB₄],
      by linarith only [pA₁,pB₁,pA₂,pB₂,pA₃,pB₃,pA₄]⟩
  obtain ⟨ha₁,hb₁,ha₂,hb₂,ha₃,hb₃,ha₄,hb₄⟩ := hmajor
  refine ⟨T,C,hT,hC,?_⟩
  intro a b x y hab hxy E₀ δ
  obtain ⟨hlo,hhi'⟩ := href x y hxy
  have hhi := hhi'.trans (show U₁≤U₀ from le_max_right _ _)
  have hδ : 0≤δ := by
    dsimp only [δ,localProjectiveGraphDistance]
    apply div_nonneg _ (by positivity)
    let F : WedgeCoords g × WedgeCoords g → ℝ := fun ij =>
      ‖powOrdinate g a b ij.1*powOrdinate g x y ij.2-
        powOrdinate g a b ij.2*powOrdinate g x y ij.1‖
    change 0≤Finset.univ.sup' Finset.univ_nonempty F
    exact (norm_nonneg _).trans (Finset.le_sup' (f:=F) (Finset.mem_univ (Sum.inr 0,Sum.inr 0)))
  have hr : 0≤E₀ := by
    dsimp only [E₀]
    apply div_nonneg (gaussNorm_nonneg _ _ (by norm_num))
    exact gaussNorm_nonneg _ _ (by norm_num)
  have main (A B : ℝ) (hA : A≤C) (hB : B≤C) (h : E₀≤A*δ ∧ δ≤B*E₀) :
      E₀≤C*δ ∧ δ≤C*E₀ :=
    ⟨h.1.trans (mul_le_mul_of_nonneg_right hA hδ),h.2.trans (mul_le_mul_of_nonneg_right hB hr)⟩
  by_cases ha : ‖a‖≤T
  · have hAa := ha.trans hTR
    have hBa : ‖b‖≤R₀ :=
      (arch_affine_ordinate_bounded g c a b T hT ha hab).trans
        (le_add_of_nonneg_right (zero_le_one.trans hT))
    by_cases hx : ‖x‖≤R
    · apply main A₁ B₁ ha₁ hb₁
      simpa only [A₁,B₁,E₀,δ,actualArchTestFactor,if_pos ha] using
        arch_affine_actual_ratio_bounded_box g a b x y R l U₀ hR
          (hAa.trans hRle) (hBa.trans hRle) hx hl hU₀ hlo hhi
    · have hxR : R<‖x‖ := lt_of_not_ge hx
      have hx1 : 1<‖x‖ := hR.trans_lt hxR
      have hx0 : x≠0 := fun h => by simp [h] at hx1; linarith
      have hu : ‖x⁻¹‖≤ε := by
        rw [norm_inv]
        exact ((inv_le_inv₀ (zero_lt_one.trans hx1) (inv_pos.mpr hε)).2 (hεR.trans hxR.le)).trans_eq (inv_inv _)
      obtain ⟨hgap,hprod⟩ := hmix a b x⁻¹ ((x⁻¹)^(g+1)*y) hAa hBa hu
        (affine_to_reciprocal_field_curve g c x y hx0 hxy)
      apply main A₂ B₂ ha₂ hb₂
      simpa only [A₂,B₂,E₀,δ,actualArchTestFactor,if_pos ha] using
        arch_affine_test_separated_reciprocal_ratio g a b x y R₀ l U₀ hR₀ hAa hBa hx1 hgap hprod hl hlo hhi
  · have haT : T<‖a‖ := lt_of_not_ge ha
    have ha1 : 1<‖a‖ := hT.trans_lt haT
    obtain ⟨hu,hv⟩ := hrec a b haT hab
    by_cases hx : ‖x‖≤1
    · rw [max_eq_left hx,one_pow,div_one] at hlo hhi
      apply main A₄ B₄ ha₄ hb₄
      simpa only [A₄,B₄,E₀,δ,actualArchTestFactor,if_neg ha] using
        arch_reciprocal_test_separated_affine_ratio g c a b x y η l U₀ ha1 hx hη hη₁ hcη hu hv hxy hl hlo hhi
    · have hx1 : 1<‖x‖ := lt_of_not_ge hx
      have hB : ‖a⁻¹^(g+1)*b‖≤1 := hv.trans (by linarith only [hη₁])
      apply main A₃ B₃ ha₃ hb₃
      simpa only [A₃,B₃,E₀,δ,actualArchTestFactor,if_neg ha,one_pow,mul_one,one_mul,one_div,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using
        arch_reciprocal_actual_ratio_same_chart g a b x y ha1 hx1 1 l U₀ le_rfl hB hl hlo hhi
end DotFaltIncidence
end

-- FaltLogDifferenceFromRatioBounds
section
namespace DotFaltIncidence
theorem log_difference_of_mutual_mul_bound
    (C E D : ℝ) (hC : 1≤C) (hD : 0<D)
    (h₁ : E≤C*D) (h₂ : D≤C*E) :
    0<E ∧ |Real.log E-Real.log D|≤Real.log C := by
  have hc : 0<C := zero_lt_one.trans_le hC
  have he : 0<E := by
    have hh := hD.trans_le h₂
    exact pos_of_mul_pos_right hh hc.le
  have hA := Real.log_le_log he h₁
  have hB := Real.log_le_log hD h₂
  rw [Real.log_mul hc.ne' hD.ne'] at hA
  rw [Real.log_mul hc.ne' he.ne'] at hB
  exact ⟨he,abs_le.mpr ⟨by linarith only [hB],by linarith only [hA]⟩⟩
theorem arch_actual_factor_log_error_uniform
    (g : ℕ) (c : ℂ) (hc : c≠0) :
    ∃ T E : ℝ, 1≤T ∧ 0≤E ∧ ∀ a b x y : ℂ,
      b^2=a^(2*g+1)+c → y^2=x^(2*g+1)+c →
      0<DotFaltActualTensorJet.localProjectiveGraphDistance g a b x y →
      |Real.log ((actualArchTestFactor g T a b x y).gaussNorm (normRingSeminorm ℂ) 1/
         (DotFaltReciprocity.referenceFactor g x y).gaussNorm (normRingSeminorm ℂ) 1) -
          Real.log (DotFaltActualTensorJet.localProjectiveGraphDistance g a b x y)|≤E := by
  obtain ⟨T,C,hT,hC,hcmp⟩ := arch_point_factor_ratio_uniform g c hc
  refine ⟨T,Real.log C,hT,Real.log_nonneg hC,?_⟩
  intro a b x y hQ hP hD
  obtain ⟨h₁,h₂⟩ := hcmp a b x y hQ hP
  exact (log_difference_of_mutual_mul_bound _ _ _ hC hD h₁ h₂).2
end DotFaltIncidence
end

-- FaltCappedLogViaMultiplicativeReciprocity
section
namespace DotFaltGraphHomogenize
theorem capped_section_log_of_multiplicative_reciprocity
    {I P : Type*} [CommMonoid P] (μ : P →* ℝ)
    (s : Multiset I) (test ref : I → P) (δ : I → ℝ) (E : ℝ)
    (ht : ∀ x∈s,0<μ (test x)) (hr : ∀ x∈s,0<μ (ref x))
    (hd : ∀ x∈s,0<δ x)
    (hE : ∀ x∈s,|Real.log (μ (test x)/μ (ref x))-Real.log (δ x)|≤E)
    (scale Dt Dr : P) (h R : ℝ) (hpos : 0<h) (hR : 0<R)
    (hS : 0<μ scale) (hDr : 0<μ Dr)
    (heval : μ Dt=h*R)
    (hrec : scale*Dt*(s.map ref).prod=Dr*(s.map test).prod) :
    |Real.log (s.map δ).prod-Real.log h-Real.log (μ scale)| ≤
      (s.card:ℝ)*E+|Real.log R|+|Real.log (μ Dr)| := by
  let p := fun x => μ (test x)
  let q := fun x => μ (ref x)
  apply capped_section_local_log_comparison s p q δ ht hr hd E hE _ h R _ hS hpos hR hDr
  have he := congrArg μ hrec
  simp only [map_mul,map_multiset_prod,Multiset.map_map,Function.comp_apply,heval] at he
  simpa only [p,q,mul_assoc] using he
end DotFaltGraphHomogenize
end

-- FaltMixedReciprocalRescale
section
namespace DotFaltIntegralJet
open PowerSeries DotFaltRothLeadingCoefficient
variable {R : Type*} [CommRing R]
noncomputable def nestedRescale (l r : R) :
    PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) :=
  (PowerSeries.rescale (PowerSeries.C l)).comp (PowerSeries.map (PowerSeries.rescale r))
theorem rescale_constant (q a : R) :
    PowerSeries.rescale q (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale]
  cases n <;> simp [PowerSeries.coeff_C]
theorem coeff_flatten_nestedRescale (l r : R) (P : PowerSeries (PowerSeries R)) (J : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff J (flattenTwo (nestedRescale l r P)) =
      l^(J 0)*r^(J 1)*MvPowerSeries.coeff J (flattenTwo P) := by
  rw [flattenTwo_coeff,flattenTwo_coeff,nestedRescale,RingHom.comp_apply,PowerSeries.coeff_rescale,
    ←map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,PowerSeries.coeff_rescale]
  ring
theorem nestedRescale_coord (d : ℕ) (l r : R) (z : Fin 4 → R) :
    (fun i => nestedRescale l r (leftVariables d (rightVariables d z) i)) =
      ![PowerSeries.map PowerSeries.C (PowerSeries.rescale l (jetX (z 0) (z 1))),
        PowerSeries.map PowerSeries.C (PowerSeries.rescale l (jetY d (z 0) (z 1))),
        PowerSeries.C (PowerSeries.rescale r (jetX (z 2) (z 3))),
        PowerSeries.C (PowerSeries.rescale r (jetY d (z 2) (z 3)))] := by
  funext i
  fin_cases i
  · change PowerSeries.rescale (PowerSeries.C l) (PowerSeries.map (PowerSeries.rescale r)
      (jetX (PowerSeries.C (z 0)) (PowerSeries.C (z 1)))) =
        PowerSeries.map PowerSeries.C (PowerSeries.rescale l (jetX (z 0) (z 1)))
    rw [map_jetX, rescale_constant, rescale_constant, ←map_jetX, PowerSeries.rescale_map]
  · change PowerSeries.rescale (PowerSeries.C l) (PowerSeries.map (PowerSeries.rescale r)
      (jetY d (PowerSeries.C (z 0)) (PowerSeries.C (z 1)))) =
        PowerSeries.map PowerSeries.C (PowerSeries.rescale l (jetY d (z 0) (z 1)))
    rw [map_jetY, rescale_constant, rescale_constant, ←map_jetY, PowerSeries.rescale_map]
  · change PowerSeries.rescale (PowerSeries.C l) (PowerSeries.map (PowerSeries.rescale r)
      (PowerSeries.C (jetX (z 2) (z 3)))) = PowerSeries.C (PowerSeries.rescale r (jetX (z 2) (z 3)))
    rw [PowerSeries.map_C,rescale_constant]
  · change PowerSeries.rescale (PowerSeries.C l) (PowerSeries.map (PowerSeries.rescale r)
      (PowerSeries.C (jetY d (z 2) (z 3)))) = PowerSeries.C (PowerSeries.rescale r (jetY d (z 2) (z 3)))
    rw [PowerSeries.map_C,rescale_constant]
end DotFaltIntegralJet
end

-- FaltScaledNestedAffine
section
namespace DotFaltIntegralJet
open PowerSeries DotFaltRothLeadingCoefficient
variable {R K : Type*} [CommRing R] [CommRing K]
theorem flattenTwo_map (f : R →+* K) (P : PowerSeries (PowerSeries R)) :
    MvPowerSeries.map f (flattenTwo P) =
      flattenTwo (PowerSeries.map (PowerSeries.map f) P) := by
  ext J
  rw [MvPowerSeries.coeff_map,flattenTwo_coeff,flattenTwo_coeff,PowerSeries.coeff_map,PowerSeries.coeff_map]
noncomputable def scaledNestedAffine (d : ℕ) (l r : R) (z : Fin 4 → R) :
    Fin 4 → PowerSeries (PowerSeries R) :=
  ![PowerSeries.map PowerSeries.C (PowerSeries.rescale l (jetX (z 0) (z 1))),
    PowerSeries.map PowerSeries.C (PowerSeries.rescale l (jetY d (z 0) (z 1))),
    PowerSeries.C (PowerSeries.rescale r (jetX (z 2) (z 3))),
    PowerSeries.C (PowerSeries.rescale r (jetY d (z 2) (z 3)))]
theorem nestedRescale_eval (d : ℕ) (l r : R) (z : Fin 4 → R) (P : FourPoly) :
    nestedRescale l r (evalFour (leftVariables d (rightVariables d z)) P) =
      evalFour (scaledNestedAffine d l r z) P := by
  have h := DFunLike.congr_fun (evalFour_comp (nestedRescale l r)
    (leftVariables d (rightVariables d z))) P
  change _ = evalFour (fun i => nestedRescale l r (leftVariables d (rightVariables d z) i)) _ at h
  exact h.trans (congrArg (fun a => evalFour a P) (nestedRescale_coord d l r z))
theorem scaledNestedAffine_coeff (d : ℕ) (l r : R) (z : Fin 4 → R) (P : FourPoly)
    (J : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff J (flattenTwo (evalFour (scaledNestedAffine d l r z) P)) =
      l^(J 0)*r^(J 1)*MvPowerSeries.coeff J (rawMixedSeries d z P) := by
  rw [←nestedRescale_eval,coeff_flatten_nestedRescale,flatten_eval_nested]
end DotFaltIntegralJet
end

-- FaltReciprocalBivariateLift
section
namespace DotFaltIntegralJet
open PowerSeries
variable {R K : Type*} [CommRing R] [CommRing K]
noncomputable def leftAffineLift : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  flattenTwo.comp (PowerSeries.map PowerSeries.C)
noncomputable def rightAffineLift : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  flattenTwo.comp PowerSeries.C
@[simp] theorem leftAffineLift_C (a : R) :
    leftAffineLift (PowerSeries.C a)=MvPowerSeries.C a := by
  change flattenTwo (PowerSeries.map PowerSeries.C (PowerSeries.C a))=_
  rw [PowerSeries.map_C]
  ext J
  rw [flattenTwo_coeff]
  by_cases hJ : J=0
  · simp [hJ,PowerSeries.coeff_C]
  · have h : J 0≠0 ∨ J 1≠0 := by
      by_contra h
      push_neg at h
      apply hJ
      ext i
      fin_cases i <;> simp [h.1,h.2]
    rcases h with h | h
    · simp [PowerSeries.coeff_C,MvPowerSeries.coeff_C,h,hJ]
    · by_cases h0 : J 0=0 <;> simp [PowerSeries.coeff_C,MvPowerSeries.coeff_C,h,h0,hJ]
@[simp] theorem rightAffineLift_C (a : R) :
    rightAffineLift (PowerSeries.C a)=MvPowerSeries.C a := by
  rw [←leftAffineLift_C]
  change flattenTwo (PowerSeries.C (PowerSeries.C a))=
    flattenTwo (PowerSeries.map PowerSeries.C (PowerSeries.C a))
  rw [PowerSeries.map_C]
theorem leftAffineLift_map (f : R →+* K) (P : PowerSeries R) :
    MvPowerSeries.map f (leftAffineLift P)=leftAffineLift (PowerSeries.map f P) := by
  change MvPowerSeries.map f (flattenTwo (PowerSeries.map PowerSeries.C P))=
    flattenTwo (PowerSeries.map PowerSeries.C (PowerSeries.map f P))
  rw [flattenTwo_map]
  congr 1
  ext n j
  simp only [PowerSeries.coeff_map,PowerSeries.map_C]
theorem rightAffineLift_map (f : R →+* K) (P : PowerSeries R) :
    MvPowerSeries.map f (rightAffineLift P)=rightAffineLift (PowerSeries.map f P) := by
  change MvPowerSeries.map f (flattenTwo (PowerSeries.C P))=
    flattenTwo (PowerSeries.C (PowerSeries.map f P))
  rw [flattenTwo_map, PowerSeries.map_C]
theorem leftAffineLift_const (P : PowerSeries R) :
    MvPowerSeries.constantCoeff (leftAffineLift P) = PowerSeries.constantCoeff P := by
  change MvPowerSeries.constantCoeff (flattenTwo (PowerSeries.map PowerSeries.C P))=_
  rw [flattenTwo_constant]
  have h := PowerSeries.coeff_map (PowerSeries.C (R:=R)) 0 P
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h,PowerSeries.constantCoeff_C]
theorem rightAffineLift_const (P : PowerSeries R) :
    MvPowerSeries.constantCoeff (rightAffineLift P) = PowerSeries.constantCoeff P := by
  change MvPowerSeries.constantCoeff (flattenTwo (PowerSeries.C P))=_
  rw [flattenTwo_constant,PowerSeries.constantCoeff_C]
end DotFaltIntegralJet
end

-- FaltReciprocalIntegralArc
section
namespace DotFaltIntegralJet
open PowerSeries DotFaltAuxiliarySection
variable {R : Type*} [CommRing R]
noncomputable def recipH (g : ℕ) (c u : R) : R :=
  1+c*u^(2*g+1)
noncomputable def recipArcA (g : ℕ) (c u : R) : PowerSeries R :=
  1+C (4*(recipH g c u)^(2*g+1))*X
noncomputable def recipArcAi (g : ℕ) (c u : R) : PowerSeries R :=
  invOfUnit (recipArcA g c u) 1
noncomputable def recipArcJ (g : ℕ) (c u : R) : PowerSeries R :=
  X*C ((recipH g c u)^(2*g))*secantSum (2*g+1) (recipArcA g c u) 1
noncomputable def recipArcQ (g : ℕ) (c u : R) : PowerSeries R :=
  (signedCatalanRoot : PowerSeries R).subst (recipArcJ g c u)
noncomputable def recipArcU (g : ℕ) (c u : R) : PowerSeries R :=
  C u*recipArcAi g c u
noncomputable def recipArcV (g : ℕ) (c u v : R) : PowerSeries R :=
  C v*recipArcQ g c u*(recipArcAi g c u)^(g+1)
theorem recipArcA_mul_inv (g : ℕ) (c u : R) :
    recipArcA g c u*recipArcAi g c u=1 :=
  mul_invOfUnit _ _ (by simp [recipArcA])
theorem recipArcQ_sq (g : ℕ) (c u : R) :
    (recipArcQ g c u)^2=1+4*recipArcJ g c u := by
  have h0 : (recipArcJ g c u).constantCoeff=0 := by simp [recipArcJ]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero h0
  unfold recipArcQ
  rw [← PowerSeries.subst_pow hs,signedCatalanRoot_sq,
    ← PowerSeries.coe_substAlgHom hs,map_add,map_mul,map_one,map_ofNat,
    PowerSeries.substAlgHom_X]
theorem recipArcU_constant (g : ℕ) (c u : R) :
    (recipArcU g c u).constantCoeff=u := by
  simp [recipArcU,recipArcAi,constantCoeff_invOfUnit]
theorem recipArcV_constant (g : ℕ) (c u v : R) :
    (recipArcV g c u v).constantCoeff=v := by
  have h0 : (recipArcJ g c u).constantCoeff=0 := by simp [recipArcJ]
  have h := constantCoeff_subst_of_constantCoeff_zero h0 (signedCatalanRoot : PowerSeries R)
  have hr : (signedCatalanRoot : PowerSeries R).constantCoeff=1 := by
    rw [←coeff_zero_eq_constantCoeff,coeff_signedCatalanRoot_zero]
  have hq : PowerSeries.constantCoeff (recipArcQ g c u)=1 := by
    unfold recipArcQ
    rw [PowerSeries.constantCoeff_eq,h,hr,map_one]
  simp only [recipArcV,map_mul,hq,constantCoeff_C,map_pow,recipArcAi,
    constantCoeff_invOfUnit,inv_one,Units.val_one,one_pow,mul_one]
theorem recipArc_identity (g : ℕ) (c u : R) :
    C (recipH g c u)*(1+4*recipArcJ g c u) =
      (recipArcA g c u)^(2*g+1)+C (c*u^(2*g+1)) := by
  let A := recipArcA g c u
  let h := recipH g c u
  let J := recipArcJ g c u
  have hA : A-1=C (4*h^(2*g+1))*X := by simp [A,recipArcA,h,add_sub_cancel_left]
  have hpow : (C h : PowerSeries R)*C (h^(2*g)) = C (h^(2*g+1)) := by
    rw [←map_mul,pow_succ']
  have hsec : secantSum (2*g+1) A 1*(A-1)=A^(2*g+1)-1 := by
    unfold secantSum
    rw [geom_sum₂_comm (1:PowerSeries R) A]
    simpa only [one_pow] using (Commute.all A (1:PowerSeries R)).geom_sum₂_mul (2*g+1)
  have hJ : C h*(4*J)=(A-1)*secantSum (2*g+1) A 1 := by
    rw [hA,map_mul,map_ofNat]
    change C h * (4*(X*C (h^(2*g))*secantSum (2*g+1) A 1)) = _
    rw [show C h * (4*(X*C (h^(2*g))*secantSum (2*g+1) A 1)) =
      4*((C h*C (h^(2*g)))*X)*secantSum (2*g+1) A 1 by ring,hpow]
    ring
  have hh : C h = 1+C (c*u^(2*g+1)) := by simp [h,recipH]
  change C h*(1+4*J)=A^(2*g+1)+C (c*u^(2*g+1))
  rw [mul_add,mul_one,hJ,mul_comm (A-1),hsec,hh]
  ring
theorem recipArc_curve (g : ℕ) (c u v : R) (h : v^2=u*recipH g c u) :
    (recipArcV g c u v)^2 =
      recipArcU g c u*(1+C c*(recipArcU g c u)^(2*g+1)) := by
  let A := recipArcA g c u
  let b := recipArcAi g c u
  let H := recipH g c u
  let J := recipArcJ g c u
  have hAb : A*b=1 := recipArcA_mul_inv g c u
  have hb : A^(2*g+1)*b^(2*g+1)=1 := by rw [←mul_pow,hAb,one_pow]
  have hV : (C v : PowerSeries R)^2=C u*C H := by rw [←map_pow,h,map_mul]
  change (C v*recipArcQ g c u*b^(g+1))^2 = (C u*b)*(1+C c*(C u*b)^(2*g+1))
  rw [mul_pow,mul_pow,recipArcQ_sq,hV,←pow_mul,show (g+1)*2 = 2*g+2 by omega]
  change C u*C H*(1+4*J)*b^(2*g+2)=_
  have hI : C H*(1+4*J)=A^(2*g+1)+C (c*u^(2*g+1)) := recipArc_identity g c u
  rw [mul_assoc (C u),hI,pow_succ b (2*g+1)]
  change C u*(A^(2*g+1)+C (c*u^(2*g+1)))*(b^(2*g+1)*b)=_
  rw [show C u*(A^(2*g+1)+C (c*u^(2*g+1)))*(b^(2*g+1)*b) =
    C u*b*(A^(2*g+1)*b^(2*g+1)+C (c*u^(2*g+1))*b^(2*g+1)) by ring,
    hb,map_mul,map_pow,mul_pow]
  ring
end DotFaltIntegralJet
end

-- FaltReciprocalRescaleScalar
section
namespace DotFaltIntegralJet
variable {K : Type*} [CommRing K]
theorem reciprocal_rescale_scalar (g : ℕ) (c u v x y : K)
    (hu : u*x=1) (hy : y^2=x^(2*g+1)+c)
    (hv : v^2=u*recipH g c u) :
    v^(4*g)*x^(2*g)=(recipH g c u)^(2*g) ∧
    v^(4*g)*y^2=x*(recipH g c u)^(2*g+1) := by
  let H := recipH g c u
  have hux : (v^2)*x=H := by
    rw [hv]
    change u*H*x=H
    rw [mul_right_comm,hu,one_mul]
  have hxy : y^2=x^(2*g+1)*H := by
    dsimp [H,recipH]
    rw [mul_add,mul_one,mul_left_comm (x^(2*g+1)) c,←mul_pow,
      mul_comm x u,hu,one_pow,mul_one,hy]
  have h₁ : v^(4*g)*x^(2*g)=H^(2*g) := by
    rw [show 4*g=2*(2*g) by omega,pow_mul,←mul_pow,hux]
  refine ⟨h₁,?_⟩
  rw [hxy,pow_succ' x (2*g),show v^(4*g)*(x*x^(2*g)*H)=
    x*(v^(4*g)*x^(2*g))*H by ring,h₁,mul_assoc, ←pow_succ] <;> rfl
end DotFaltIntegralJet
end

-- FaltGraphSaturationScalar
section
namespace DotFaltGraphSaturation
open Polynomial
variable {A : Type*} [CommRing A]
theorem adjoinRoot_scalar_regular_of_reduction (r : A)
    (hreg : ∀ a : A, r*a = 0 → a=0) (q : A[X])
    (hrq : ∀ h : Polynomial (A ⧸ Ideal.span ({r} : Set A)),
      q.map (Ideal.Quotient.mk (Ideal.span ({r} : Set A))) * h = 0 → h=0)
    (t : AdjoinRoot q) (ht : AdjoinRoot.of q r * t = 0) : t = 0 := by
  let I : Ideal A := Ideal.span ({r} : Set A)
  let f := Ideal.Quotient.mk I
  obtain ⟨T,rfl⟩ := (AdjoinRoot.mk_surjective (g:=q)) t
  have ht' : AdjoinRoot.mk q (C r*T) = 0 := by simpa only [map_mul,AdjoinRoot.mk_C] using ht
  obtain ⟨V,hV⟩ := AdjoinRoot.mk_eq_zero.mp ht'
  have hr : f r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r)
  have hred := congrArg (Polynomial.map f) hV
  have hred' : q.map f * V.map f = 0 := by
    simpa only [Polynomial.map_mul,Polynomial.map_C,hr,map_zero,zero_mul] using hred.symm
  have hv0 : V.map f = 0 := hrq _ hred'
  have hdvd : C r ∣ V := by
    apply (C_dvd_iff_dvd_coeff r V).mpr
    intro n
    have h := congrArg (fun F : Polynomial (A ⧸ I) => F.coeff n) hv0
    rw [coeff_map,coeff_zero] at h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨W,hW⟩ := hdvd
  have hCW : C r * (T-q*W) = 0 := by
    rw [mul_sub,hV,hW]
    ring
  have hT : T=q*W := by
    apply sub_eq_zero.mp
    ext n
    have h := congrArg (fun F : A[X] => F.coeff n) hCW
    rw [coeff_C_mul,coeff_zero] at h
    exact hreg _ h
  exact AdjoinRoot.mk_eq_zero.mpr ⟨W,hT⟩
end DotFaltGraphSaturation
end

-- FaltReciprocalScalarRegular
section
namespace DotFaltGraphSaturation
open Polynomial
variable {A : Type*} [CommRing A]
theorem reciprocal_poly_regular (c b : A) (d : ℕ) (hd : 1 < d)
    (hc : c = 0 ∨ IsUnit c)
    (v : A[X]) (hv : (X+C c*X^d-C b)*v=0) : v=0 := by
  rcases hc with rfl | ⟨u,rfl⟩
  · have h : (X-C b)*v=0 := by simpa using hv
    exact (monic_X_sub_C b).mul_right_eq_zero_iff.mp h
  · let q : A[X] := (X^d + (C (↑(u⁻¹):A)*X-C ((↑(u⁻¹):A)*b)))
    have htail : (C (↑(u⁻¹):A)*X-C ((↑(u⁻¹):A)*b) : A[X]).natDegree < d := by
      apply lt_of_le_of_lt (natDegree_sub_le _ _) _
      apply max_lt
      · exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt hd
      · rw [natDegree_C]
        omega
    have hq : q.Monic := monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast htail))
    have hmul : C (↑(u⁻¹):A)*(X+C (u:A)*X^d-C b) = q := by
      dsimp [q]
      rw [mul_sub,mul_add,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul,map_mul]
      ring
    have h : q*v=0 := by rw [←hmul,mul_assoc,hv,mul_zero]
    exact hq.mul_right_eq_zero_iff.mp h
theorem reciprocal_quot_scalar_regular (r c b : A) (d : ℕ) (hd : 1 < d)
    (hreg : ∀ a : A, r*a=0 → a=0)
    (hc : let f := Ideal.Quotient.mk (Ideal.span ({r} : Set A))
      f c = 0 ∨ IsUnit (f c))
    (u : AdjoinRoot (X+C c*X^d-C b))
    (hu : AdjoinRoot.of (X+C c*X^d-C b) r * u=0) : u=0 := by
  apply adjoinRoot_scalar_regular_of_reduction r hreg _ _ u hu
  intro v hv
  apply reciprocal_poly_regular _ _ _ hd hc v
  simpa only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_pow] using hv
end DotFaltGraphSaturation
end

-- FaltPadicFieldAway
section
open scoped Padic
namespace DotFaltGraphSaturation
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_field_away : IsLocalization.Away (p:ℤ_[p]) ℚ_[p] := by
  have hp : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_,⟨n,rfl⟩⟩
    exact isUnit_iff_ne_zero.mpr
      (pow_ne_zero n (PadicInt.coe_ne_zero.mpr hp))
  · intro x
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) x
    have hb : (b:ℤ_[p]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.prop
    let u := PadicInt.unitCoeff hb
    let n := (b:ℤ_[p]).valuation
    have hfac : (u:ℤ_[p])*(p:ℤ_[p])^n = b := (PadicInt.unitCoeff_spec hb).symm
    refine ⟨⟨a*(↑(u⁻¹):ℤ_[p]), ⟨(p:ℤ_[p])^n,⟨n,rfl⟩⟩⟩,?_⟩
    have hmul := congrArg (fun w : ℚ_[p] => w * algebraMap ℤ_[p] ℚ_[p] (↑(u⁻¹):ℤ_[p])) h
    rw [← hfac,map_mul] at hmul
    calc
      _ = (x * ((algebraMap ℤ_[p] ℚ_[p]) (u:ℤ_[p]) *
          (algebraMap ℤ_[p] ℚ_[p]) ((p:ℤ_[p])^n))) *
            (algebraMap ℤ_[p] ℚ_[p]) (↑(u⁻¹):ℤ_[p]) := by
        change x * (algebraMap ℤ_[p] ℚ_[p]) ((p:ℤ_[p])^n) = _
        rw [show (x * ((algebraMap ℤ_[p] ℚ_[p]) (u:ℤ_[p]) *
            (algebraMap ℤ_[p] ℚ_[p]) ((p:ℤ_[p])^n))) *
            (algebraMap ℤ_[p] ℚ_[p]) (↑(u⁻¹):ℤ_[p]) =
          (x * (algebraMap ℤ_[p] ℚ_[p]) ((p:ℤ_[p])^n)) *
            ((algebraMap ℤ_[p] ℚ_[p]) (u:ℤ_[p]) *
              (algebraMap ℤ_[p] ℚ_[p]) (↑(u⁻¹):ℤ_[p])) by ring,
          ← map_mul,Units.mul_inv,map_one,mul_one]
      _ = _ := hmul.trans (map_mul _ _ _).symm
  · intro a b h
    have he : a=b := Subtype.val_injective h
    exact ⟨1, by simp [he]⟩
noncomputable def rationalMapOfPadic {A : Type*} [CommRing A] (f : ℤ_[p] →+* A) :
    ℚ →+* Localization.Away (f (p:ℤ_[p])) := by
  letI := padic_field_away (p:=p)
  let e := (algebraMap A (Localization.Away (f (p:ℤ_[p])))).comp f
  have hunit : IsUnit (e (p:ℤ_[p])) :=
    IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (f (p:ℤ_[p]))) (f (p:ℤ_[p]))
  exact (IsLocalization.Away.lift (p:ℤ_[p]) hunit).comp (algebraMap ℚ ℚ_[p])
theorem regular_away_injective {A : Type*} [CommRing A] (r : A)
    (hr : ∀ x : A, r*x=0 → x=0) :
    Function.Injective (algebraMap A (Localization.Away r)) := by
  intro x y h
  obtain ⟨w,hw⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r) _).mp h
  obtain ⟨n,hn⟩ := w.prop
  change r^n = (w:A) at hn
  have hm : r^n*(x-y)=0 := by rw [mul_sub,hn,hw,sub_self]
  have hp : ∀ n : ℕ, r^n*(x-y)=0 → x-y=0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hg
      rw [pow_succ',mul_assoc] at hg
      exact ih (hr _ hg)
  exact sub_eq_zero.mp (hp _ hm)
end DotFaltGraphSaturation
end

-- FaltGraphSaturationRoot
section
namespace DotFaltGraphSaturation
open Polynomial
variable {A : Type*} [CommRing A]
theorem adjoinRoot_root_regular (q : A[X])
    (hreg : ∀ a : A, q.coeff 0*a=0 → a=0)
    (u : AdjoinRoot q) (hu : AdjoinRoot.root q*u=0) : u=0 := by
  obtain ⟨U,rfl⟩ := (AdjoinRoot.mk_surjective (g:=q)) u
  have h0 : AdjoinRoot.mk q (X*U) = 0 := by
    simpa only [map_mul,AdjoinRoot.mk_X] using hu
  obtain ⟨V,hV⟩ := AdjoinRoot.mk_eq_zero.mp h0
  have hv := congrArg (fun f : A[X] => f.coeff 0) hV
  have hv' : q.coeff 0 * V.coeff 0 = 0 := by
    simpa only [coeff_zero_eq_eval_zero,eval_mul,eval_X,zero_mul] using hv.symm
  obtain ⟨W,hW⟩ := (Polynomial.X_dvd_iff.mpr (hreg _ hv'))
  have hX : X*(U-q*W) = 0 := by rw [mul_sub,hV,hW]; ring
  have hUW := (monic_X (R:=A)).mul_right_eq_zero_iff.mp hX
  exact AdjoinRoot.mk_eq_zero.mpr ⟨W,sub_eq_zero.mp hUW⟩
end DotFaltGraphSaturation
end

-- FaltReciprocalOrdBase
section
open Polynomial
namespace DotFaltGraphSaturation
variable {R K : Type*} [CommRing R] [CommRing K]
abbrev OrdBase (R : Type*) [CommRing R] (m : ℕ) :=
  Polynomial (Trunc R m)
noncomputable def ordScalar (m : ℕ) : R →+* OrdBase R m :=
  C.comp (AdjoinRoot.of ((X:R[X])^m))
noncomputable def ordW (R : Type*) [CommRing R] (m : ℕ) : OrdBase R m :=
  C (AdjoinRoot.root ((X:R[X])^m))
theorem ordW_pow (R : Type*) [CommRing R] (m : ℕ) :
    ordW R m ^ m = 0 := by
  rw [ordW,←map_pow,trunc_root_pow,map_zero]
theorem ord_left_regular (m : ℕ) (b : OrdBase R m) (hb : (X:OrdBase R m)*b=0) :
    b=0 :=
  (monic_X (R:=Trunc R m)).mul_right_eq_zero_iff.mp hb
theorem ord_right_regular (m : ℕ) (b : OrdBase R m) (hb : (ordW R m-X)*b=0) :
    b=0 := by
  have h : ((X:OrdBase R m)-ordW R m)*b=0 := by
    rw [← neg_sub,neg_mul,hb,neg_zero]
  exact (monic_X_sub_C (AdjoinRoot.root ((X:R[X])^m))).mul_right_eq_zero_iff.mp h
theorem ord_scalar_regular (f : R →+* K) (hf : Function.Injective f) (r : R)
    (hr : IsUnit (f r)) (m : ℕ) (b : OrdBase R m)
    (hb : ordScalar m r*b=0) : b=0 := by
  let h := truncMap f m
  have hinj := Polynomial.map_injective h (truncMap_inj f hf m)
  have he := congrArg (Polynomial.map h) hb
  have hunit : IsUnit (C (h (AdjoinRoot.of ((X:R[X])^m) r))) := by
    have hu : IsUnit (AdjoinRoot.of ((X:K[X])^m) (f r)) := hr.map (AdjoinRoot.of _)
    have hh : h (AdjoinRoot.of ((X:R[X])^m) r) = AdjoinRoot.of ((X:K[X])^m) (f r) := by
      simp [h,truncMap]
    rw [hh]
    exact hu.map C
  have he' : C (h (AdjoinRoot.of ((X:R[X])^m) r)) * b.map h = 0 := by
    simpa only [ordScalar,RingHom.comp_apply,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_zero] using he
  obtain ⟨u,hu⟩ := hunit
  rw [←hu] at he'
  have hzero := congrArg (fun v : OrdBase K m => (↑(u⁻¹):OrdBase K m)*v) he'
  rw [←mul_assoc,Units.inv_mul,one_mul,mul_zero] at hzero
  apply hinj
  simpa only [Polynomial.map_zero] using hzero
end DotFaltGraphSaturation
end

-- FaltGraphClearPowers
section
namespace DotFaltGraphSaturation
open Polynomial
variable {R K : Type*} [CommRing R] [CommRing K]
def ClearsPowers (f : R →+* K) (r : R) : Prop :=
  ∀ b : K, ∃ n : ℕ, ∃ a : R, f r ^ n*b=f a
theorem clears_polynomial (f : R →+* K) (r : R) (h : ClearsPowers f r) :
    ClearsPowers (Polynomial.mapRingHom f) (C r) := by
  intro b
  simp only [coe_mapRingHom,Polynomial.map_C]
  induction b using Polynomial.induction_on' with
  | monomial i b =>
    obtain ⟨n,a,ha⟩ := h b
    refine ⟨n,monomial i a,?_⟩
    rw [←map_pow,C_mul_monomial,map_monomial,ha]
  | add a b ha hb =>
    obtain ⟨n,A,hA⟩ := ha
    obtain ⟨m,B,hB⟩ := hb
    refine ⟨n+m,(C r)^m*A+(C r)^n*B,?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C]
    calc
      _ = C (f r)^m*(C (f r)^n*a)+C (f r)^n*(C (f r)^m*b) := by rw [pow_add]; ring
      _ = _ := by rw [hA,hB]
theorem clears_adjoinRoot (f : R →+* K) (r : R) (h : ClearsPowers f r) (q : R[X]) :
    ClearsPowers (AdjoinRoot.map f q (q.map f) (dvd_refl _)) (AdjoinRoot.of q r) := by
  intro b
  obtain ⟨B,rfl⟩ := (AdjoinRoot.mk_surjective (g:=q.map f)) b
  obtain ⟨n,A,hA⟩ := clears_polynomial f r h B
  refine ⟨n,AdjoinRoot.mk q A,?_⟩
  have hB : (C (f r))^n*B=A.map f := by simpa only [coe_mapRingHom,Polynomial.map_C] using hA
  have h' := congrArg (AdjoinRoot.mk (q.map f)) hB
  simpa only [AdjoinRoot.map_of,adjoinRoot_map_mk,map_mul,map_pow,AdjoinRoot.mk_C] using h'
theorem adjoinRoot_map_inj_of_clears (f : R →+* K) (hf : Function.Injective f)
    (r : R) (h : ClearsPowers f r) (q : R[X])
    (hr : ∀ z : AdjoinRoot q, AdjoinRoot.of q r*z=0 → z=0) :
    Function.Injective (AdjoinRoot.map f q (q.map f) (dvd_refl _)) := by
  let F := AdjoinRoot.map f q (q.map f) (dvd_refl _)
  apply (injective_iff_map_eq_zero F).mpr
  intro z hz
  obtain ⟨Z,rfl⟩ := (AdjoinRoot.mk_surjective (g:=q)) z
  have hz' : AdjoinRoot.mk (q.map f) (Z.map f) = 0 := by
    simpa only [F,adjoinRoot_map_mk] using hz
  obtain ⟨B,hB⟩ := AdjoinRoot.mk_eq_zero.mp hz'
  obtain ⟨n,A,hA⟩ := clears_polynomial f r h B
  have hA' : (C (f r))^n*B = A.map f := by simpa only [coe_mapRingHom,Polynomial.map_C] using hA
  have hEq : (C r)^n*Z=q*A := by
    apply Polynomial.map_injective f hf
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C]
    rw [hB, mul_left_comm, hA']
  have hnil : (AdjoinRoot.of q r)^n * AdjoinRoot.mk q Z = 0 := by
    have he := congrArg (AdjoinRoot.mk q) hEq
    simpa only [map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_self,zero_mul] using he
  have cancel : ∀ a : ℕ, (AdjoinRoot.of q r)^a * AdjoinRoot.mk q Z = 0 →
      AdjoinRoot.mk q Z=0 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro ha
      rw [pow_succ',mul_assoc] at ha
      exact ih (hr _ ha)
  exact cancel n hnil
end DotFaltGraphSaturation
end

-- FaltPadicGraphClearBase
section
open scoped Padic
namespace DotFaltGraphSaturation
open Polynomial
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_clears_powers :
    ClearsPowers (algebraMap ℤ_[p] ℚ_[p]) (p:ℤ_[p]) := by
  letI := padic_field_away (p:=p)
  intro x
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (Submonoid.powers (p:ℤ_[p])) x
  obtain ⟨n,hn⟩ := b.prop
  change (p:ℤ_[p])^n = (b:ℤ_[p]) at hn
  refine ⟨n,a,?_⟩
  rw [←map_pow,hn,mul_comm]
  exact h
theorem padic_scalar_zero_or_unit_mod {A : Type*} [CommRing A] (f : ℤ_[p] →+* A)
    (c : ℤ_[p]) :
    let q := Ideal.Quotient.mk (Ideal.span ({f (p:ℤ_[p])} : Set A))
    q (f c)=0 ∨ IsUnit (q (f c)) := by
  let q := Ideal.Quotient.mk (Ideal.span ({f (p:ℤ_[p])} : Set A))
  change q (f c)=0 ∨ IsUnit (q (f c))
  by_cases hu : IsUnit c
  · exact Or.inr (hu.map (q.comp f))
  · have h : ‖c‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hu (PadicInt.isUnit_iff.mpr h))
    obtain ⟨x,hx⟩ := (PadicInt.norm_lt_one_iff_dvd c).mp h
    left
    have hz : q (f (p:ℤ_[p]))=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hx,map_mul,map_mul,hz,zero_mul]
end DotFaltGraphSaturation
end

-- FaltReciprocalOrdChange
section
namespace DotFaltGraphSaturation
open Polynomial
variable {R K : Type*} [CommRing R] [CommRing K]
private theorem clears_adjoinRoot_eq (f : R →+* K) (r : R) (h : ClearsPowers f r)
    (q : R[X]) (Q : K[X]) (hq : q.map f=Q) (hd : Q ∣ q.map f) :
    ClearsPowers (AdjoinRoot.map f q Q hd) (AdjoinRoot.of q r) := by
  subst Q
  exact clears_adjoinRoot f r h q
theorem clears_trunc (f : R →+* K) (r : R) (h : ClearsPowers f r) (m : ℕ) :
    ClearsPowers (truncMap f m) (AdjoinRoot.of ((X:R[X])^m) r) := by
  unfold truncMap
  exact clears_adjoinRoot_eq f r h _ _ (by simp) _
noncomputable def ordMap (f : R →+* K) (m : ℕ) : OrdBase R m →+* OrdBase K m :=
  Polynomial.mapRingHom (truncMap f m)
theorem ordMap_inj (f : R →+* K) (hf : Function.Injective f) (m : ℕ) :
    Function.Injective (ordMap f m) :=
  Polynomial.map_injective (truncMap f m) (truncMap_inj f hf m)
theorem ordMap_clears (f : R →+* K) (r : R) (h : ClearsPowers f r) (m : ℕ) :
    ClearsPowers (ordMap f m) (ordScalar m r) :=
  clears_polynomial _ _ (clears_trunc f r h m)
@[simp] theorem ordMap_X (f : R →+* K) (m : ℕ) :
    ordMap f m X = X := by simp [ordMap]
@[simp] theorem ordMap_W (f : R →+* K) (m : ℕ) :
    ordMap f m (ordW R m) = ordW K m := by simp [ordMap,ordW]
@[simp] theorem ordMap_scalar (f : R →+* K) (m : ℕ) (r : R) :
    ordMap f m (ordScalar m r) = ordScalar m (f r) := by
  simp [ordMap,ordScalar,truncMap]
end DotFaltGraphSaturation
end

-- FaltReciprocalIntegralModel
section
open Polynomial
open scoped Padic
namespace DotFaltGraphSaturation
noncomputable section
variable {p : ℕ} [Fact (Nat.Prime p)]
private def recipPoly {A : Type*} [CommRing A] (d : ℕ) (c v : A) : A[X] :=
  X+C c*X^d-C (v^2)
def recipQ1 (m d : ℕ) (c : ℤ_[p]) : (OrdBase ℤ_[p] m)[X] :=
  recipPoly d (ordScalar m c) X
def recipQ2 (m d : ℕ) (c : ℤ_[p]) : (AdjoinRoot (recipQ1 m d c))[X] :=
  let f := AdjoinRoot.of (recipQ1 m d c)
  recipPoly d (f (ordScalar m c)) (f (ordW ℤ_[p] m-X))
abbrev RecipModel (m d : ℕ) (c : ℤ_[p]) := AdjoinRoot (recipQ2 m d c)
def padicOrdChange (m : ℕ) : OrdBase ℤ_[p] m →+* OrdBase ℚ_[p] m :=
  ordMap (algebraMap ℤ_[p] ℚ_[p]) m
def recipFirstChange (m d : ℕ) (c : ℤ_[p]) :
    AdjoinRoot (recipQ1 m d c) →+* AdjoinRoot ((recipQ1 m d c).map (padicOrdChange m)) :=
  AdjoinRoot.map _ _ _ (dvd_refl _)
def recipBothChange (m d : ℕ) (c : ℤ_[p]) :
    RecipModel m d c →+* AdjoinRoot ((recipQ2 m d c).map (recipFirstChange m d c)) :=
  AdjoinRoot.map _ _ _ (dvd_refl _)
theorem recipFirst_p_regular (m d : ℕ) (hd : 1 < d) (c : ℤ_[p])
    (b : AdjoinRoot (recipQ1 m d c))
    (hb : AdjoinRoot.of (recipQ1 m d c) (ordScalar m (p:ℤ_[p]))*b=0) :
    b=0 := by
  have hp : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have he := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hr : IsUnit ((algebraMap ℤ_[p] ℚ_[p]) (p:ℤ_[p])) :=
    isUnit_iff_ne_zero.mpr (fun h => hp (he (h.trans (map_zero _).symm)))
  exact reciprocal_quot_scalar_regular _ _ _ d hd
    (ord_scalar_regular _ he _ hr m) (padic_scalar_zero_or_unit_mod (ordScalar m) c) b hb
theorem recipBoth_p_regular (m d : ℕ) (hd : 1 < d) (c : ℤ_[p])
    (b : RecipModel m d c)
    (hb : AdjoinRoot.of (recipQ2 m d c)
      (AdjoinRoot.of (recipQ1 m d c) (ordScalar m (p:ℤ_[p])))*b=0) :
    b=0 := by
  let f := (AdjoinRoot.of (recipQ1 m d c)).comp (ordScalar m)
  exact reciprocal_quot_scalar_regular _ _ _ d hd
    (recipFirst_p_regular m d hd c) (padic_scalar_zero_or_unit_mod f c) b hb
theorem recipBothChange_injective (m d : ℕ) (hd : 1 < d) (c : ℤ_[p]) :
    Function.Injective (recipBothChange m d c) := by
  have hbase : Function.Injective (padicOrdChange (p:=p) m) :=
    ordMap_inj _ (IsFractionRing.injective ℤ_[p] ℚ_[p]) m
  have hclear := ordMap_clears _ (p:ℤ_[p]) padic_clears_powers m
  have h1 : Function.Injective (recipFirstChange m d c) :=
    adjoinRoot_map_inj_of_clears _ hbase _ hclear _ (recipFirst_p_regular m d hd c)
  exact adjoinRoot_map_inj_of_clears _ h1 _
    (clears_adjoinRoot _ _ hclear _) _ (recipBoth_p_regular m d hd c)
end
end DotFaltGraphSaturation
end

-- FaltReciprocalRegularRational
section
open Polynomial
namespace DotFaltGraphSaturation
variable {A : Type*} [CommRing A]
noncomputable def reciprocalRelation (d : ℕ) (c v : A) : A[X] :=
  X+C c*X^d-C (v^2)
theorem reciprocal_relation_eq (d : ℕ) (c v : A) :
    let P := reciprocalRelation d c v
    let u := AdjoinRoot.root P
    AdjoinRoot.of P (v^2) = u + AdjoinRoot.of P c * u^d := by
  let P := reciprocalRelation d c v
  let u := AdjoinRoot.root P
  change AdjoinRoot.of P (v^2) = u + AdjoinRoot.of P c*u^d
  have h := AdjoinRoot.mk_self (f:=P)
  change AdjoinRoot.mk P (X+C c*X^d-C (v^2))=0 at h
  have he := sub_eq_zero.mp (show u+AdjoinRoot.of P c*u^d-AdjoinRoot.of P (v^2)=0 by
    simpa only [map_sub,map_add,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,u] using h)
  exact he.symm
theorem reciprocal_unitC_scalar_regular (d : ℕ) (hd : 1 < d) (c v r : A)
    (hc : IsUnit c) (hr : ∀ b : A, r*b=0 → b=0)
    (b : AdjoinRoot (reciprocalRelation d c v))
    (hb : AdjoinRoot.of (reciprocalRelation d c v) r*b=0) : b=0 :=
  reciprocal_quot_scalar_regular r c (v^2) d hd hr
    (Or.inr (hc.map (Ideal.Quotient.mk (Ideal.span ({r} : Set A))))) b hb
theorem reciprocal_root_regular_from_ordinate (d : ℕ) (hd : 0 < d) (c v : A)
    (hv : ∀ a : AdjoinRoot (reciprocalRelation d c v),
      AdjoinRoot.of (reciprocalRelation d c v) v*a=0 → a=0)
    (b : AdjoinRoot (reciprocalRelation d c v))
    (hb : AdjoinRoot.root (reciprocalRelation d c v)*b=0) : b=0 := by
  let P := reciprocalRelation d c v
  let f := AdjoinRoot.of P
  let u := AdjoinRoot.root P
  have he : f v * (f v*b)=0 := calc
    _ = f (v^2)*b := by rw [map_pow,pow_two,mul_assoc]
    _ = (u+f c*u^d)*b := congrArg (fun w => w*b) (reciprocal_relation_eq d c v)
    _ = (1+f c*u^(d-1))*(u*b) := by
      have hd' : d-1+1=d := by omega
      have hup : u^d = u^(d-1)*u :=
        (congrArg (fun n : ℕ => u^n) hd'.symm).trans (pow_succ u (d-1))
      have h' : (u + f c * u ^ d) * b = (u + f c * (u^(d-1)*u)) * b :=
        congrArg (fun z : AdjoinRoot P => (u+f c*z)*b) hup
      exact h'.trans (by ring)
    _ = 0 := by rw [hb,mul_zero]
  exact hv _ (hv _ he)
end DotFaltGraphSaturation
end

-- FaltReciprocalOverlapInjective
section
open Polynomial
namespace DotFaltGraphSaturation
variable {A : Type*} [CommRing A]
abbrev RecipPair (d : ℕ) (c v w : A) :=
  let F := AdjoinRoot.of (reciprocalRelation d c v)
  AdjoinRoot (reciprocalRelation d (F c) (F w))
noncomputable def recipPairU₁ (d : ℕ) (c v w : A) : RecipPair d c v w :=
  AdjoinRoot.of _ (AdjoinRoot.root (reciprocalRelation d c v))
noncomputable def recipPairU₂ (d : ℕ) (c v w : A) : RecipPair d c v w :=
  AdjoinRoot.root _
theorem recip_pair_overlap_regular (d : ℕ) (hd : 1 < d) (c v w : A)
    (hc : IsUnit c)
    (hv : ∀ z : A, v*z=0 → z=0) (hw : ∀ z : A, w*z=0 → z=0)
    (b : RecipPair d c v w)
    (hb : (recipPairU₁ d c v w*recipPairU₂ d c v w)*b=0) : b=0 := by
  let f := AdjoinRoot.of (reciprocalRelation d c v)
  have hv' := reciprocal_unitC_scalar_regular d hd c v v hc hv
  have hw' := reciprocal_unitC_scalar_regular d hd c v w hc hw
  have hu1 := reciprocal_root_regular_from_ordinate d (by omega) c v hv'
  have hu1' := reciprocal_unitC_scalar_regular d hd (f c) (f w)
    (AdjoinRoot.root (reciprocalRelation d c v)) (hc.map f) hu1
  have hw'' := reciprocal_unitC_scalar_regular d hd (f c) (f w) (f w) (hc.map f) hw'
  have hu2 := reciprocal_root_regular_from_ordinate d (by omega) (f c) (f w) hw''
  rw [mul_assoc] at hb
  exact hu2 b (hu1' _ hb)
theorem recip_pair_overlap_injective (d : ℕ) (hd : 1 < d) (c v w : A)
    (hc : IsUnit c) (hv : ∀ z : A, v*z=0 → z=0)
    (hw : ∀ z : A, w*z=0 → z=0) :
    Function.Injective (algebraMap (RecipPair d c v w)
      (Localization.Away (recipPairU₁ d c v w*recipPairU₂ d c v w))) :=
  regular_away_injective _ (recip_pair_overlap_regular d hd c v w hc hv hw)
end DotFaltGraphSaturation
end

-- FaltReciprocalAffineTransition
section
open Polynomial
open scoped Pointwise
namespace DotFaltGraphSaturation
variable {R : Type*} [CommRing R]
theorem weighted_two_graph_pow_dvd (w a b s n : R) (m : ℕ)
    (ha : w ∣ s*a) (hb : w ∣ s*b) (hn : n ∈ (Ideal.span ({a,b} : Set R))^m) :
    w^m ∣ s^m*n := by
  let I : Ideal R := Ideal.span ({a,b} : Set R)
  let J : Ideal R := Ideal.span ({s} : Set R)
  let W : Ideal R := Ideal.span ({w} : Set R)
  have hJW : J*I ≤ W := by
    dsimp [J,I,W]
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨z,hz,t,ht,rfl⟩
    have hz' : z = s := by simpa using hz
    rcases (show t = a ∨ t = b by simpa using ht) with rfl | rfl
    · change z * t ∈ Ideal.span ({w} : Set R)
      rwa [hz',Ideal.mem_span_singleton]
    · change z * t ∈ Ideal.span ({w} : Set R)
      rwa [hz',Ideal.mem_span_singleton]
  have hPow : (J*I)^m ≤ W^m := by gcongr
  have hmem : s^m*n ∈ J^m*I^m :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self s) m) hn
  have h := hPow (by simpa only [mul_pow] using hmem)
  change s^m*n ∈ (Ideal.span ({w} : Set R))^m at h
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
theorem inverse_unit_difference (u v : Rˣ) :
    (↑(v⁻¹):R)-(↑(u⁻¹):R) = -(↑(u⁻¹):R)*(↑(v⁻¹):R)*((v:R)-(u:R)) := by
  calc
    _ = -(↑(u⁻¹):R)*((↑(v⁻¹):R)*(v:R)) + (((↑(u⁻¹):R)*(u:R))*(↑(v⁻¹):R)) := by
      rw [Units.inv_mul,Units.inv_mul, mul_one,one_mul]
      ring
    _ = _ := by ring
theorem reciprocal_to_affine_curve (g : ℕ) (c v : R) (u : Rˣ)
    (hv : v^2=(u:R)+c*(u:R)^(2*g+2)) :
    (v*(↑(u⁻¹):R)^(g+1))^2 = (↑(u⁻¹):R)^(2*g+1)+c := by
  let x : R := ↑(u⁻¹)
  have hx : (u:R)*x=1 := Units.mul_inv u
  change (v*x^(g+1))^2 = x^(2*g+1)+c
  rw [mul_pow,←pow_mul,show (g+1)*2 = 2*g+2 by omega,hv,add_mul]
  have h1 : (u:R)*x^(2*g+2) = x^(2*g+1) := by
    rw [show 2*g+2=2*g+1+1 by omega,pow_succ',←mul_assoc,hx,one_mul]
  have h2 : (c*(u:R)^(2*g+2))*x^(2*g+2) = c := by
    rw [mul_assoc,←mul_pow,hx,one_pow,mul_one]
  rw [h1,h2]
end DotFaltGraphSaturation
end

-- FaltReciprocalArcMatches
section
namespace DotFaltIntegralJet
open PowerSeries DotFaltGraphSaturation DotFaltActualInfinityJet
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]
private theorem map_recipH (f : R →+* K) (g : ℕ) (c u : R) :
    f (recipH g c u)=recipH g (f c) (f u) := by simp [recipH]
theorem reciprocal_arc_matches (f : R →+* K) (g : ℕ) (c u v : R) (x y : K)
    (hu : f u*x=1) (hy : y^2=x^(2*g+1)+f c) (hyn : y ≠ 0)
    (hV : v^2=u*recipH g c u) (hv : f v=y*(f u)^(g+1)) :
    let lam := (f v)^(4*g)
    let Xr := PowerSeries.rescale lam (jetX x y)
    let Yr := PowerSeries.rescale lam (jetY (2*g+1) x y)
    let Um := (recipArcU g c u).map f
    let Vm := (recipArcV g c u v).map f
    Um*Xr=1 ∧ Vm=Yr*Um^(g+1) := by
  intro lam Xr Yr Um Vm
  have hVf : (f v)^2=f u*recipH g (f c) (f u) := by
    simpa only [map_pow,map_mul,map_recipH] using congrArg f hV
  have hsc := (reciprocal_rescale_scalar g (f c) (f u) (f v) x y hu hy hVf).2
  let Af := (recipArcA g c u).map f
  let Bf := (recipArcAi g c u).map f
  have hA : Xr=C x*Af := by
    change PowerSeries.rescale lam (jetX x y) = C x * PowerSeries.map f (recipArcA g c u)
    simp only [jetX,map_add,map_mul,map_one,PowerSeries.map_C,PowerSeries.map_X,recipArcA,
      map_ofNat,map_pow,map_recipH,PowerSeries.rescale_X,rescale_constant,mul_add,mul_one]
    have hcoef : (C (4*y^2) : PowerSeries K)*C lam =
        C x*C (4*recipH g (f c) (f u)^(2*g+1)) := by
      rw [←map_mul,←map_mul]
      congr 1
      change 4*y^2*((f v)^(4*g))=x*(4*recipH g (f c) (f u)^(2*g+1))
      calc
        _ = 4*((f v)^(4*g)*y^2) := by ring
        _ = _ := by rw [hsc]; ring
    simp only [map_mul,map_pow,map_ofNat] at hcoef
    rw [←mul_assoc,hcoef,mul_assoc]
  have hB : Um=C (f u)*Bf := by
    simp only [Um,recipArcU,map_mul,PowerSeries.map_C,Bf]
  have hAB : Af*Bf=1 := by
    simpa only [Af,Bf,map_mul,map_one] using congrArg (PowerSeries.map f) (recipArcA_mul_inv g c u)
  have hUx : Um*Xr=1 := by
    rw [hA,hB,show C (f u)*Bf*(C x*Af)=(C (f u)*C x)*(Af*Bf) by ring,
      ←map_mul,hu,map_one,hAB,one_mul]
  let t : (PowerSeries K)ˣ := ⟨Um,Xr,hUx,by rwa [mul_comm]⟩
  have hUV : Vm^2=Um+C (f c)*Um^(2*g+2) := by
    have h := congrArg (PowerSeries.map f) (recipArc_curve g c u v hV)
    simp only [map_pow,map_mul,map_add,map_one,PowerSeries.map_C] at h
    change Vm^2=Um*(1+C (f c)*Um^(2*g+1)) at h
    rw [h,pow_succ]
    ring
  have hYc : (Vm*Xr^(g+1))^2=Xr^(2*g+1)+C (f c) :=
    reciprocal_to_affine_curve g (C (f c)) Vm t hUV
  have hYr : Yr^2=Xr^(2*g+1)+C (f c) := by
    have h := congrArg (PowerSeries.rescale lam) (jet_curve (2*g+1) (f c) x y hy)
    simpa only [Yr,Xr,map_pow,map_add,rescale_constant] using h
  have resConst (P : PowerSeries K) : (PowerSeries.rescale lam P).constantCoeff=P.constantCoeff := by
    simp only [←coeff_zero_eq_constantCoeff, coeff_rescale,pow_zero,one_mul]
  have hcX : Xr.constantCoeff=x := (resConst _).trans (jetX_constant x y)
  have hcY : Yr.constantCoeff=y := (resConst _).trans (jetY_constant _ _ _)
  have hcV : Vm.constantCoeff=f v := by
    change (PowerSeries.map f (recipArcV g c u v)).constantCoeff = f v
    simp only [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map]
    rw [PowerSeries.coeff_zero_eq_constantCoeff,recipArcV_constant]
  have hcC : (Vm*Xr^(g+1)).constantCoeff=y := by
    rw [map_mul,map_pow,hcX,hcV,hv,mul_assoc,←mul_pow,hu,one_pow,mul_one]
  have hh := square_root_branch_unique (Vm*Xr^(g+1)) Yr y hyn hcC hcY (hYc.trans hYr.symm)
  have hpow : Xr^(g+1)*Um^(g+1)=1 := by rw [←mul_pow,mul_comm Xr, hUx,one_pow]
  refine ⟨hUx,?_⟩
  have h' := congrArg (fun q : PowerSeries K => q*Um^(g+1)) hh
  rw [mul_assoc,hpow,mul_one] at h'
  exact h'
end DotFaltIntegralJet
end

-- FaltReciprocalTorusFullOrder
section
open Polynomial
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {R : Type*} [CommRing R]
theorem reciprocal_secant_identity (g : ℕ) (c u v u' v' : R)
    (h : v^2=u+c*u^(2*g+2)) (h' : v'^2=u'+c*u'^(2*g+2)) :
    (1+c*secantSum (2*g+2) u u')*(u'-u) = (v'-v)*(v'+v) := by
  have hs : secantSum (2*g+2) u u'*(u'-u) = u'^(2*g+2)-u^(2*g+2) := by
    unfold secantSum
    exact (Commute.all u' u).geom_sum₂_mul (2*g+2)
  rw [add_mul,one_mul,mul_assoc,hs]
  linear_combination h-h'
theorem reciprocal_torus_full_dvd [Algebra ℚ R] {g A B : ℕ}
    (c : ℚ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator c v ∈ (affineAntidiagonalIdeal g c)^m)
    (u u' : Rˣ) (a a' : R)
    (h : a^2=(u:R)+algebraMap ℚ R c*(u:R)^(2*g+2))
    (h' : a'^2=(u':R)+algebraMap ℚ R c*(u':R)^(2*g+2)) :
    let x : R := ↑(u⁻¹)
    let z : R := ↑(u'⁻¹)
    let s := 1+algebraMap ℚ R c*secantSum (2*g+2) (u:R) (u':R)
    (a'+a)^m ∣ s^m * evalFour (![x,a*x^(g+1),z,a'*z^(g+1)] : Fin 4 → R) (freeColumnNumerator v) := by
  intro x z s
  let W := a'+a
  let Δ := (u':R)-(u:R)
  have hs : s*Δ=(a'-a)*W := reciprocal_secant_identity g _ _ _ _ _ h h'
  have hsd : W ∣ s*Δ := ⟨a'-a,hs.trans (mul_comm _ _)⟩
  have hdx : Δ ∣ z-x := ⟨-x*z,(inverse_unit_difference u u').trans (mul_comm _ _)⟩
  have hdiv (t : R) (ht : Δ ∣ t) : W ∣ s*t := by
    obtain ⟨a,ha⟩ := ht
    rw [ha,←mul_assoc]
    exact dvd_mul_of_dvd_left hsd _
  have hpow : Δ ∣ x^(g+1)-z^(g+1) := by
    apply hdx.trans
    have hh := Polynomial.sub_dvd_eval_sub x z ((Polynomial.X : R[X])^(g+1))
    simpa only [Polynomial.eval_pow,Polynomial.eval_X,←neg_sub z x,neg_dvd] using hh
  have hy : W ∣ s*(a'*z^(g+1)+a*x^(g+1)) := by
    rw [show a'*z^(g+1)+a*x^(g+1) = W*z^(g+1)+a*(x^(g+1)-z^(g+1)) by dsimp [W]; ring]
    rw [mul_add]
    apply dvd_add
    · exact ⟨s*z^(g+1),by ring⟩
    · rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (hdiv _ hpow) _
  have hmem := raw_auxiliary_graph_membership c v m hN
    (![x,a*x^(g+1),z,a'*z^(g+1)] : Fin 4 → R)
    (reciprocal_to_affine_curve g _ a u h) (reciprocal_to_affine_curve g _ a' u' h')
  exact weighted_two_graph_pow_dvd W (z-x) (a'*z^(g+1)+a*x^(g+1)) s _
    m (hdiv _ hdx) hy hmem
end DotFaltGraphSaturation
end
