import Mathlib
import Conjectures.Erdos.P1083.Part074

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.MBRecAux
noncomputable section
namespace DistinctDistances.TrackB.MBRec
noncomputable section
open scoped BigOperators Classical
local instance ddLocal894x1926z0part3 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
set_option maxHeartbeats 2400000 in
theorem all_zero_controlled_chart {e c D : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) [V.ideal.IsPrime] (hV : V.IsIrreducible) (hcodim : V.dimension + c = skewDim e)
    (g : Fin c → Poly (skewDim e)) (first : Fin c)
    (hg : ∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ D)
    (H0 : Poly (skewDim e)) (hH0 : H0 ∉ V.ideal) (hH0deg : H0.totalDegree ≤ D)
    (hregular : ∀ z ∈ V.points, MvPolynomial.eval z H0 ≠ 0 →
      V.IsSmoothAt z ∧ V.tangentSpace z = ⨅ i : Fin c, LinearMap.ker (differential (g i) z))
    (a b : Fin e) (hδ : normalPolynomial C (g first) a b ∉ V.ideal)
    (hresidual : ∀ l i j, (residualParameterPolynomial (normalPolynomial C (g first))
      (normalPolynomial C (g l)) a b i j).map (coordinateMap V) = 0)
    (hfirst : ∀ i j l, (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).map
      (coordinateMap V) = 0) : Nonempty (ControlledChart C V a 2 (2 * (D : ℝ))) := by
  letI : V.ideal.IsPrime := hV
  let W := normalPolynomial C (g first)
  let δ := W a b
  let H := H0 * δ
  have hH : H ∉ V.ideal := by
    intro hm
    rcases hV.mem_or_mem hm with h | h
    · exact hH0 h
    · exact hδ h
  have hδdiv : δ ∣ H := ⟨H0, by dsimp [H]; ring⟩
  have hH0div : H0 ∣ H := ⟨δ,rfl⟩
  have hHdeg : (H.totalDegree : ℝ) ≤ 2 * (D : ℝ) := by
    have hδdeg : δ.totalDegree ≤ D :=
      (normalPolynomial_degree_le C (g first) D (hg first).2 a b).trans (Nat.sub_le _ _)
    have hdeg := (MvPolynomial.totalDegree_mul H0 δ).trans (Nat.add_le_add hH0deg hδdeg)
    have hdeg' : H.totalDegree ≤ 2 * D := by simpa only [two_mul] using hdeg
    exact_mod_cast hdeg'
  let B : Fin e → Poly (skewDim e) := fun i => W i b
  let A : Fin e → Poly (skewDim e) := fun i => W a i
  let v := affineLineDirection V H δ B A
  let Γ := lineGraphVariety V H hH v
  have hBb : B b = 0 := normalPolynomial_self C (g first) b
  have hAb : A b = δ := rfl
  have hBa : B a = δ := rfl
  have hAa : A a = 0 := normalPolynomial_self C (g first) a
  have hvb : v b = Polynomial.X := affineLineDirection_root_coordinate V H δ hδdiv B A b hBb hAb
  have hva : v a = 1 := affineLineDirection_normalized V H δ hδdiv B A a hBa hAa
  have hgraph (i : Fin e) : Polynomial.C (principalCoordinateMap V H δ) * v i =
      Polynomial.C (principalCoordinateMap V H (B i)) + Polynomial.C (principalCoordinateMap V H (A i)) * v b := by
    rw [hvb]
    exact affineLineDirection_cleared V H δ hδdiv B A i
  have hnorm : ∀ w ∈ Γ.points, secondPoint w a = 1 :=
    lineGraphVariety_normalized V H hH v a hva
  have hcontain : ∀ w ∈ Γ.points, firstPoint w ∈ V.points := lineGraphVariety_point_containment V H hH v
  have hreg (z : Point (skewDim e)) (hz : z ∈ V.points) (hzH : MvPolynomial.aeval z H ≠ 0) :=
    hregular z hz (by simpa only [MvPolynomial.aeval_eq_eval] using eval_nonzero_of_dvd H0 H hH0div z hzH)
  have hres (z : Point (skewDim e)) (hz : z ∈ V.points) (l : Fin c) (i j : Fin e) :=
    residual_mapped_zero_at_point V W (normalPolynomial C (g l)) a b i j (hresidual l i j) z hz
  have hpoint_graph (w : Point (skewDim e + e)) (hw : w ∈ Γ.points) (i : Fin e) :
      MvPolynomial.aeval (firstPoint w) δ * secondPoint w i =
        MvPolynomial.aeval (firstPoint w) (B i) + MvPolynomial.aeval (firstPoint w) (A i) * secondPoint w b :=
    lineGraphVariety_graph_coordinate V H hH v δ (B i) (A i) b i (hgraph i) w hw
  have hsm (w : Point (skewDim e + e)) (hw : w ∈ rulingPoints Γ H) :=
    lineGraphVariety_smooth_tangent V hcodim H hH v b hvb g (fun i => (hg i).1) δ B A hgraph w hw.1
      (hreg (firstPoint w) (hcontain w hw.1) hw.2).1
      (hreg (firstPoint w) (hcontain w hw.1) hw.2).2
      (eval_nonzero_of_dvd δ H hδdiv (firstPoint w) hw.2)
  have hhorizontal : ∀ w ∈ rulingPoints Γ H, ∀ i j : Fin e,
      joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i j)) 0 ∈ Γ.tangentSpace w := by
    intro w hw i j
    let x := firstPoint w
    let u := secondPoint w
    have hx := hcontain w hw.1
    have hpivot := eval_nonzero_of_dvd δ H hδdiv x hw.2
    have hvalgraph (l : Fin e) : MvPolynomial.aeval x δ * u l =
        MvPolynomial.aeval x (W l b) + MvPolynomial.aeval x (W a l) * u b := hpoint_graph w hw.1 l
    have hugraph : u = directionGraph (fun k l => MvPolynomial.aeval x (W k l)) a b (u b) :=
      directionGraph_of_cleared_equations _ a b hpivot u hvalgraph
    have hconstraints (l : Fin c) : SkewChartConstraints
        (fun k m => MvPolynomial.aeval x (normalPolynomial C (g l) k m)) a u := by
      rw [hugraph]
      apply (directionGraph_constraints_iff (K := ℂ) _ _ a b hpivot (u b)).mpr
      intro k m
      rw [(hres x hx l k m).1, (hres x hx l k m).2, mul_zero, add_zero]
    have hk := normalized_kernel_tangent_of_constraints C V g x (hreg x hx hw.2).2 a u
      (hnorm w hw.1) hconstraints i j
    have hrelation (l : Fin e) : MvPolynomial.aeval x (W l b) +
        u b * MvPolynomial.aeval x (W a l) = MvPolynomial.aeval x δ * u l := by
      have h := hvalgraph l
      linear_combination -h
    exact line_horizontal_tangent_of_tests C V Γ g W a b w (hsm w hw).2.1 (hreg x hx hw.2).2
      hpivot hrelation i j hk (fun l => eval_parameter_zero_at_point V _ (hfirst i j l) x hx (u b))
  obtain ⟨z,hz,hzH⟩ := exists_principal_open_point V H hH
  have hc : 0 < c := by have := first.isLt; omega
  have hc1 : c = 1 := line_chart_codimension_one C V hV hcodim hc g (g first) z hz
    (hreg z hz hzH).1 (hreg z hz hzH).2 a b (eval_nonzero_of_dvd δ H hδdiv z hzH)
    (fun i j => (hres z hz first i j).1) (fun l i j => (hres z hz l i j).1)
    (fun l i j => (hres z hz l i j).2)
  have hprops : IsRulingIncidence C V Γ H a 1 2 := by
    apply rulingIncidence_of_horizontal_tangency C V Γ H a 1 2 hV
      (lineGraphVariety_irreducible V H hH v) hH (lineGraphVariety_section_nonzero V H hH v)
      (by decide) (by decide) (lineGraphVariety_dimension V H hH v b hvb) hnorm hcontain
    · intro x hx
      refine ⟨fun l => polynomialCoordinatePoint V H x hx.1
        (by simpa only [MvPolynomial.aeval_eq_eval] using hx.2) 0 (v l), ?_⟩
      exact lineGraphVariety_point V H hH v x hx.1 (by simpa only [MvPolynomial.aeval_eq_eval] using hx.2) 0
    · intro w hw
      exact ⟨(hsm w hw).1, (hreg (firstPoint w) (hcontain w hw.1) hw.2).1, (hsm w hw).2.2⟩
    · intro h
      omega
    · intro h x hx
      exact affine_line_graph_line_fiber V H hH δ hδdiv B A b hBb hAb x hx.1
        (by simpa only [MvPolynomial.aeval_eq_eval] using hx.2) (eval_nonzero_of_dvd δ H hδdiv x hx.2)
    · intro h
      rwa [← hc1]
    · exact hhorizontal
  refine ⟨
    { exceptional := H
      section_nonzero := hH
      section_degree := hHdeg
      size := 1
      size_bound := by decide
      incidences := fun _ => Γ
      fiber_dimensions := fun _ => 1
      properties := fun _ => hprops
      coverage := ?_ }⟩
  intro p hp ha hflat
  by_cases hcut : evaluationFlat C p ⊆ (V.cut H).points
  · exact Or.inl hcut
  have hpoint : ∃ x ∈ evaluationFlat C p, MvPolynomial.aeval x H ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hcut
    intro x hx
    exact (point_mem_cut_iff V H x).mpr ⟨hflat hx,hn x hx⟩
  obtain ⟨x,hx,hxH⟩ := hpoint
  let s := firstPoint p.rep a
  let u : Point e := s⁻¹ • firstPoint p.rep
  have hs : s ≠ 0 := ha
  have hua : u a = 1 := by change s⁻¹ * s = 1; exact inv_mul_cancel₀ hs
  have hu : u ≠ 0 := by intro h; have he := congrFun h a; rw [hua,Pi.zero_apply] at he; exact one_ne_zero he
  have hscale : firstPoint p.rep = s • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  have hcstr := contained_flat_normal_constraints C p V hflat x hx (g first) (hg first).1 u a hua s hscale
  have hpivot := eval_nonzero_of_dvd δ H hδdiv x hxH
  have hsolve (i : Fin e) : MvPolynomial.aeval x δ * u i =
      MvPolynomial.aeval x (B i) + MvPolynomial.aeval x (A i) * u b := by
    have he := hcstr i b
    linear_combination -he
  have hxΓ := affine_line_graph_solution_coverage V H hH δ hδdiv B A b hBb hAb x (hflat hx)
    (by simpa only [MvPolynomial.aeval_eq_eval] using hxH) hpivot u hsolve
  have hvec : graphVector C x (firstPoint p.rep) = p.rep := by
    change joinPoints (firstPoint p.rep) (pointOfCovector ((C.decode x).val (firstPoint p.rep))) = p.rep
    rw [show (C.decode x).val (firstPoint p.rep) = covectorOfPoint (secondPoint p.rep) from hx,
      point_covector_inverse, joinPoints_eta]
  have hvecu : s⁻¹ • p.rep = graphVector C x u := by
    rw [← hvec]
    change s⁻¹ • joinPoints (firstPoint p.rep) (pointOfCovector ((C.decode x).val (firstPoint p.rep))) =
      joinPoints u (pointOfCovector ((C.decode x).val u))
    dsimp [u]
    rw [map_smul, pointOfCovector_smul, joinPoints_smul]
  have hparam : graphParameter C x u hu = p := by
    rw [← p.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨s⁻¹,hvecu⟩
  refine Or.inr ⟨0, x,u,⟨hxΓ,?_⟩,hu,hparam⟩
  have hpx : firstPoint (joinPoints x u) = x := by ext i; simp [firstPoint,joinPoints]
  rw [hpx]
  exact hxH
theorem first_normal_polynomial_nonzero {e c : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible) (hcodim : V.dimension + c = skewDim e)
    (g : Fin c → Poly (skewDim e)) (first : Fin c) (H0 : Poly (skewDim e)) (hH0 : H0 ∉ V.ideal)
    (hregular : ∀ z ∈ V.points, MvPolynomial.eval z H0 ≠ 0 →
      V.IsSmoothAt z ∧ V.tangentSpace z = ⨅ i : Fin c, LinearMap.ker (differential (g i) z)) :
    ∃ i j, normalPolynomial C (g first) i j ∉ V.ideal := by
  obtain ⟨x,hx,hxH⟩ := exists_principal_open_point V H0 hH0
  obtain ⟨hsm,htan⟩ := hregular x hx (by simpa only [MvPolynomial.aeval_eq_eval] using hxH)
  let J : Point (skewDim e) →ₗ[ℂ] Point c := LinearMap.pi (fun i => differential (g i) x)
  have hker : LinearMap.ker J = V.tangentSpace x := by
    rw [htan]
    ext d
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, funext_iff]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker J
  rw [hker, hsm.2, V.localDimension_eq_dimension x hV hx] at hdim
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have htop : LinearMap.range J = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨d,hd⟩ := LinearMap.range_eq_top.mp htop (Pi.single first (1 : ℂ))
  have hrow : differential (g first) x d = 1 := by
    have h := congrFun hd first
    simpa [J] using h
  by_contra hn
  push_neg at hn
  let α := (differential (g first) x).comp C.decode.symm.toLinearMap
  have hα : α = 0 := by
    apply normalCoordinates_injective e
    funext i j
    have hz := hx _ (hn i j)
    rw [eval_normalPolynomial] at hz
    simpa only [normalCoordinates, LinearMap.zero_apply] using hz
  have hzero := LinearMap.congr_fun hα (C.decode d)
  change differential (g first) x (C.decode.symm (C.decode d)) = 0 at hzero
  rw [C.decode.symm_apply_apply, hrow] at hzero
  exact one_ne_zero hzero
theorem empty_controlled_chart {e D : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible)
    (f : Poly (skewDim e)) (hf : f ∈ V.ideal) (hfdeg : f.totalDegree ≤ D)
    (H0 : Poly (skewDim e)) (hH0 : H0 ∉ V.ideal) (hH0deg : H0.totalDegree ≤ D)
    (a i j : Fin e) (hproper : normalPolynomial C f i j ∉ V.ideal)
    (hrow : ∀ b, normalPolynomial C f a b ∈ V.ideal) :
    Nonempty (ControlledChart C V a 2 (2 * (D : ℝ))) := by
  let W := normalPolynomial C f
  let H := H0 * W i j
  have hH : H ∉ V.ideal := by
    intro hm
    rcases hV.mem_or_mem hm with h | h
    · exact hH0 h
    · exact hproper h
  have hdeg : (H.totalDegree : ℝ) ≤ 2 * (D : ℝ) := by
    have hW := (normalPolynomial_degree_le C f D hfdeg i j).trans (Nat.sub_le _ _)
    have hnat : H.totalDegree ≤ 2 * D := by
      have h := (MvPolynomial.totalDegree_mul H0 (W i j)).trans (Nat.add_le_add hH0deg hW)
      simpa only [two_mul] using h
    exact_mod_cast hnat
  refine ⟨
    { exceptional := H
      section_nonzero := hH
      section_degree := hdeg
      size := 0
      size_bound := by decide
      incidences := fun i => Fin.elim0 i
      fiber_dimensions := fun i => Fin.elim0 i
      properties := fun i => Fin.elim0 i
      coverage := ?_ }⟩
  intro p hp ha hflat
  refine Or.inl ?_
  intro x hx
  let s := firstPoint p.rep a
  let v : Point e := s⁻¹ • firstPoint p.rep
  have hs : s ≠ 0 := ha
  have hva : v a = 1 := by change s⁻¹ * s = 1; exact inv_mul_cancel₀ hs
  have hscale : firstPoint p.rep = s • v := by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  have hc := contained_flat_normal_constraints C p V hflat x hx f hf v a hva s hscale
  have hrowzero (b : Fin e) : MvPolynomial.aeval x (W a b) = 0 := (hflat hx) _ (hrow b)
  have hzero : MvPolynomial.aeval x (W i j) = 0 := by
    have h := hc i j
    change MvPolynomial.aeval x (W i j) =
      v i * MvPolynomial.aeval x (W a j) - v j * MvPolynomial.aeval x (W a i) at h
    rw [hrowzero j,hrowzero i,mul_zero,mul_zero,sub_self] at h
    exact h
  apply (point_mem_cut_iff V H x).mpr
  refine ⟨hflat hx,?_⟩
  simp only [H,map_mul,hzero,mul_zero]
def ControlledChart.mono {e : ℕ} {C : SkewCoordinates e} {V : AffineVariety (skewDim e)}
    {a : Fin e} {M N : ℕ} {L L' : ℝ} (F : ControlledChart C V a M L)
    (hMN : M ≤ N) (hN : 1 ≤ N) (hLL' : L ≤ L') : ControlledChart C V a N L' :=
  { exceptional := F.exceptional
    section_nonzero := F.section_nonzero
    section_degree := F.section_degree.trans hLL'
    size := F.size
    size_bound := F.size_bound.trans hMN
    incidences := F.incidences
    fiber_dimensions := F.fiber_dimensions
    properties := fun i => rulingIncidence_restrict_bound C V _ _ _ a _ M N (F.properties i)
      dvd_rfl F.section_nonzero hMN hN
    coverage := F.coverage }
def ControlledRulings.widen {e : ℕ} {C : SkewCoordinates e} {V : AffineVariety (skewDim e)}
    {M N : ℕ} {L L' : ℝ} (F : ControlledRulings C V M L)
    (hMN : M ≤ N) (hN : 1 ≤ N) (hLL' : L ≤ L') : ControlledRulings C V N L' :=
  { exceptional := F.exceptional
    section_nonzero := F.section_nonzero
    section_degree := F.section_degree.trans hLL'
    size := F.size
    size_bound := F.size_bound.trans hMN
    incidences := F.incidences
    charts := F.charts
    fiber_dimensions := F.fiber_dimensions
    properties := fun i => rulingIncidence_restrict_bound C V _ _ _ _ _ M N (F.properties i)
      dvd_rfl F.section_nonzero hMN hN
    parameter_irreducible := F.parameter_irreducible
    coverage := F.coverage }
theorem parameter_fraction_local_product {n D E J : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (F : ParameterFraction V D) (G : ParameterFraction V E) (T : ParameterFraction V J)
    (H : Poly n) (hH : H ∉ V.ideal)
    (hF : F.denominator ∣ H) (hG : G.denominator ∣ H) (hT : T.denominator ∣ H)
    (hproduct : G.value = F.value * T.value) :
    G.localPolynomial H = F.localPolynomial H * T.localPolynomial H := by
  apply Polynomial.map_injective (principalCarrierMap V H hH).toRingHom (principalCarrierMap_injective V H hH)
  rw [Polynomial.map_mul, G.map_localPolynomial H hH hG, F.map_localPolynomial H hH hF,
    T.map_localPolynomial H hH hT]
  exact hproduct
theorem parameter_fraction_divisible_root_relation {n D E J : ℕ}
    (V : AffineVariety n) [V.ideal.IsPrime]
    (F : ParameterFraction V D) (G : ParameterFraction V E) (T : ParameterFraction V J)
    (H : Poly n) (hH : H ∉ V.ideal)
    (hF : F.denominator ∣ H) (hG : G.denominator ∣ H) (hT : T.denominator ∣ H)
    (hproduct : G.value = F.value * T.value) :
    G.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot (F.localPolynomial H))).comp (principalCoordinateMap V H).toRingHom)
        (AdjoinRoot.root (F.localPolynomial H)) = 0 := by
  have hloc := parameter_fraction_local_product V F G T H hH hF hG hT hproduct
  have hroot := AdjoinRoot.eval₂_root (F.localPolynomial H)
  rw [← AdjoinRoot.algebraMap_eq] at hroot
  have hGroot : (G.localPolynomial H).eval₂
      (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot (F.localPolynomial H)))
      (AdjoinRoot.root (F.localPolynomial H)) = 0 := by
    rw [hloc, Polynomial.eval₂_mul, hroot, zero_mul]
  have hGroot' : G.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot (F.localPolynomial H))).comp (principalCoordinateMap V H).toRingHom)
        (AdjoinRoot.root (F.localPolynomial H)) *
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot (F.localPolynomial H))
        (Ring.inverse (principalCoordinateMap V H G.denominator)) = 0 := by
    have hGexp : G.localPolynomial H =
        G.numerator.map (principalCoordinateMap V H).toRingHom *
          Polynomial.C (Ring.inverse (principalCoordinateMap V H G.denominator)) := rfl
    have h := hGroot
    rw [hGexp, Polynomial.eval₂_mul, Polynomial.eval₂_map, Polynomial.eval₂_C] at h
    exact h
  have hu := principalCoordinateMap_isUnit_of_dvd V H G.denominator hG
  have hunit : IsUnit (algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot (F.localPolynomial H))
        (Ring.inverse (principalCoordinateMap V H G.denominator))) :=
    (hu.ringInverse.map _)
  have hinv : algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot (F.localPolynomial H))
      (Ring.inverse (principalCoordinateMap V H G.denominator)) *
      Ring.inverse (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot (F.localPolynomial H))
        (Ring.inverse (principalCoordinateMap V H G.denominator))) = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have hzero : (G.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot (F.localPolynomial H))).comp (principalCoordinateMap V H).toRingHom)
        (AdjoinRoot.root (F.localPolynomial H)) *
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot (F.localPolynomial H))
        (Ring.inverse (principalCoordinateMap V H G.denominator))) *
      Ring.inverse (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot (F.localPolynomial H))
        (Ring.inverse (principalCoordinateMap V H G.denominator))) = 0 := by
    rw [hGroot', zero_mul]
  rw [mul_assoc, hinv, mul_one] at hzero
  exact hzero
theorem polynomial_zero_on_flat_open {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e)
    (H q : Poly (skewDim e)) (z : Point (skewDim e))
    (hz : z ∈ evaluationFlat C p) (hzH : MvPolynomial.aeval z H ≠ 0)
    (hq : ∀ x ∈ evaluationFlat C p, MvPolynomial.aeval x H ≠ 0 → MvPolynomial.aeval x q = 0) :
    ∀ x ∈ evaluationFlat C p, MvPolynomial.aeval x q = 0 := by
  let I := MvPolynomial.vanishingIdeal ℂ (evaluationFlat C p)
  letI : I.IsPrime := evaluationFlat_closure_irreducible C p hp
  have hprod : H * q ∈ I := by
    intro x hx
    rw [map_mul]
    by_cases hxH : MvPolynomial.aeval x H = 0
    · rw [hxH, zero_mul]
    · rw [hq x hx hxH, mul_zero]
  have hH : H ∉ I := fun h => hzH (h z hz)
  have hqI : q ∈ I := ((inferInstance : I.IsPrime).mem_or_mem hprod).resolve_left hH
  exact hqI
theorem ambient_map_coefficientBound {n D : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (Q : Polynomial (Poly n)) (hQ : AmbientCoefficientBound D Q) :
    CoefficientBound V D (Q.map (coordinateMap V)) := by
  intro r
  rw [Polynomial.coeff_map]
  exact FractionBound.polynomial _ _ (hQ r)
theorem normalPolynomial_le_of_bound {e D : ℕ} (C : SkewCoordinates e)
    (f : Poly (skewDim e)) (hf : f.totalDegree ≤ D) (i j : Fin e) :
    (normalPolynomial C f i j).totalDegree ≤ D := by
  exact (normalPolynomial_degree_le C f D hf i j).trans (Nat.sub_le _ _)
theorem residual_map_bound {n e D : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (w u : Fin e → Fin e → Poly n) (hw : ∀ i j, (w i j).totalDegree ≤ D)
    (hu : ∀ i j, (u i j).totalDegree ≤ D) (a b i j : Fin e) :
    CoefficientBound V (2 * D)
      ((residualParameterPolynomial w u a b i j).map (coordinateMap V)) ∧
      (((residualParameterPolynomial w u a b i j).map (coordinateMap V)).natDegree ≤ 1) := by
  refine ⟨ambient_map_coefficientBound V _ (residualParameterPolynomial_coefficients w u hw hu a b i j), ?_⟩
  exact (Polynomial.natDegree_map_le.trans (residualParameterPolynomial_degree w u a b i j))
theorem first_map_bound {e D : ℕ} (V : AffineVariety (skewDim e)) [V.ideal.IsPrime]
    (C : SkewCoordinates e) (w : Fin e → Fin e → Poly (skewDim e))
    (hw : ∀ i j, (w i j).totalDegree ≤ D) (a b i j l : Fin e) :
    CoefficientBound V (3 * D)
      ((firstHorizontalTest C w a b i j l).map (coordinateMap V)) ∧
      (((firstHorizontalTest C w a b i j l).map (coordinateMap V)).natDegree ≤ 2) := by
  refine ⟨ambient_map_coefficientBound V _ (firstHorizontalTest_coefficients C w hw a b i j l), ?_⟩
  exact (Polynomial.natDegree_map_le.trans (firstHorizontalTest_degree C w a b i j l))
theorem bounded_family_gcd_of_iso (m d : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
      {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin m)
      (D : ℕ) (f : ι → Polynomial (CarrierField V)),
      (∀ i, CoefficientBound V D (f i)) → (∀ i, (f i).natDegree ≤ d) →
      ∃ (P : Polynomial (CarrierField V)) (U Q : ι → Polynomial (CarrierField V)),
        (P = 0 ∨ P.Monic) ∧ P.natDegree ≤ d ∧
        (∀ i, (U i).natDegree ≤ m * d ^ 2) ∧ (∀ i, (Q i).natDegree ≤ d) ∧
        CoefficientBound V (B * D) P ∧
        (∀ i, CoefficientBound V (B * D) (U i)) ∧
        (∀ i, CoefficientBound V (B * D) (Q i)) ∧
        (∀ i, f i = P * Q i) ∧ P = ∑ i, f i * U i := by
  obtain ⟨B, hB, hraw⟩ := bounded_family_gcd m d
  refine ⟨B, hB, ?_⟩
  intro n V inst ι _ _ e D f hb hd
  let f' : Fin m → Polynomial (CarrierField V) := fun j => f (e.symm j)
  have hfb : ∀ j, CoefficientBound V D (f' j) := fun j => hb _
  have hfd : ∀ j, (f' j).natDegree ≤ d := fun j => hd _
  obtain ⟨P, U', Q', hmono, hPd, hUd, hQd, hPb, hUb, hQb, hquot, heq⟩ :=
    hraw V D f' hfb hfd
  let U : ι → Polynomial (CarrierField V) := fun i => U' (e i)
  let Q : ι → Polynomial (CarrierField V) := fun i => Q' (e i)
  refine ⟨P, U, Q, hmono, hPd, fun i => hUd _, fun i => hQd _, hPb,
    fun i => hUb _, fun i => hQb _, ?_, ?_⟩
  · intro i
    have h := hquot (e i)
    simp only [f', U, Q, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h ⊢
    exact h
  · have hsum : (∑ i, f i * U i) = ∑ j, f' j * U' j := by
      apply Fintype.sum_equiv e
      intro i
      simp only [f', U, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hsum]
    exact heq
def primaryIdx (e c : ℕ) : Type := (Fin c × Fin e × Fin e) ⊕ (Fin e × Fin e × Fin e)
instance primaryIdx_fintype (e c : ℕ) : Fintype (primaryIdx e c) := by
  unfold primaryIdx
  infer_instance
instance primaryIdx_decEq (e c : ℕ) : DecidableEq (primaryIdx e c) := by
  unfold primaryIdx
  infer_instance
def primaryPoly {e c : ℕ} (C : SkewCoordinates e) (V : AffineVariety (skewDim e))
    [V.ideal.IsPrime] (g : Fin c → Poly (skewDim e)) (first : Fin c)
    (a b : Fin e) : primaryIdx e c → Polynomial (CarrierField V)
  | Sum.inl (l, i, j) =>
    (residualParameterPolynomial (normalPolynomial C (g first))
      (normalPolynomial C (g l)) a b i j).map (coordinateMap V)
  | Sum.inr (i, j, l) =>
    (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).map (coordinateMap V)
theorem primaryPoly_bound {e c D : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) [V.ideal.IsPrime]
    (g : Fin c → Poly (skewDim e)) (first : Fin c)
    (hg : ∀ i, (g i).totalDegree ≤ D) (a b : Fin e) :
    ∀ i : primaryIdx e c,
      CoefficientBound V (3 * D) (primaryPoly C V g first a b i) ∧
      ((primaryPoly C V g first a b i).natDegree ≤ 2) := by
  intro i
  cases i with
  | inl h =>
    obtain ⟨l, i, j⟩ := h
    have hw : ∀ p q, ((normalPolynomial C (g first)) p q).totalDegree ≤ D :=
      fun p q => normalPolynomial_le_of_bound C _ (hg first) p q
    have hu : ∀ p q, ((normalPolynomial C (g l)) p q).totalDegree ≤ D :=
      fun p q => normalPolynomial_le_of_bound C _ (hg l) p q
    obtain ⟨hbound, hdeg⟩ := residual_map_bound V _ _ hw hu a b i j
    refine ⟨hbound.mono (by omega), hdeg.trans (by decide)⟩
  | inr h =>
    obtain ⟨i, j, l⟩ := h
    have hw : ∀ p q, ((normalPolynomial C (g first)) p q).totalDegree ≤ D :=
      fun p q => normalPolynomial_le_of_bound C _ (hg first) p q
    exact first_map_bound V C _ hw a b i j l
theorem primary_gcd_uniform (e : ℕ) :
    ∃ Bmax mMax : ℕ, 1 ≤ Bmax ∧ 1 ≤ mMax ∧
      ∀ (c : ℕ), c ≤ skewDim e →
        Fintype.card (primaryIdx e c) ≤ mMax ∧
        ∀ {D : ℕ} (C : SkewCoordinates e) (V : AffineVariety (skewDim e)) [V.ideal.IsPrime]
          (g : Fin c → Poly (skewDim e)) (first : Fin c)
          (hg : ∀ i, (g i).totalDegree ≤ D) (a b : Fin e),
          ∃ (P : Polynomial (CarrierField V)) (U Q : primaryIdx e c → Polynomial (CarrierField V)),
            (P = 0 ∨ P.Monic) ∧ P.natDegree ≤ 2 ∧
            (∀ i, (U i).natDegree ≤ mMax * 4) ∧ (∀ i, (Q i).natDegree ≤ 2) ∧
            CoefficientBound V (Bmax * (3 * D)) P ∧
            (∀ i, CoefficientBound V (Bmax * (3 * D)) (U i)) ∧
            (∀ i, CoefficientBound V (Bmax * (3 * D)) (Q i)) ∧
            (∀ i, primaryPoly C V g first a b i = P * Q i) ∧
            P = ∑ i, primaryPoly C V g first a b i * U i := by
  classical
  let N := skewDim e
  have hN : ∀ c : ℕ, c ≤ N → Fintype.card (primaryIdx e c) ≤ Fintype.card (primaryIdx e N) := by
    intro c hc
    unfold primaryIdx
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  choose B hB using fun (c : Fin (N + 1)) =>
    bounded_family_gcd_of_iso (Fintype.card (primaryIdx e (c.val))) 2
  let Bmax := Finset.sup (Finset.univ : Finset (Fin (N + 1))) (fun c => B c)
  have hBmax1 : 1 ≤ Bmax := by
    have h0 : (⟨0, by omega⟩ : Fin (N + 1)) ∈ (Finset.univ : Finset (Fin (N + 1))) :=
      Finset.mem_univ _
    have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin (N + 1)))) (f := fun c => B c) h0
    obtain ⟨hb1, _⟩ := hB ⟨0, by omega⟩
    omega
  let mMax := max 1 (Fintype.card (primaryIdx e N))
  have hmMax1 : 1 ≤ mMax := le_max_left _ _
  have hmN : ∀ c : ℕ, c ≤ N → Fintype.card (primaryIdx e c) ≤ mMax := by
    intro c hc
    exact (hN c hc).trans (le_max_right _ _)
  refine ⟨Bmax, mMax, hBmax1, hmMax1, ?_⟩
  intro c hc
  refine ⟨hmN c hc, ?_⟩
  intro D C V inst g first hg a b
  let cFin : Fin (N + 1) := ⟨c, by omega⟩
  obtain ⟨hBc1, hBc⟩ := hB cFin
  have hBm : B cFin ≤ Bmax := Finset.le_sup (Finset.mem_univ cFin)
  have hequiv : primaryIdx e c ≃ Fin (Fintype.card (primaryIdx e c)) :=
    Fintype.equivFin _
  obtain ⟨P, U, Q, hmono, hPd, hUd, hQd, hPb, hUb, hQb, hquot, heq⟩ :=
    hBc V hequiv (3 * D) (primaryPoly C V g first a b)
      (fun i => (primaryPoly_bound C V g first hg a b i).1)
      (fun i => (primaryPoly_bound C V g first hg a b i).2)
  refine ⟨P, U, Q, hmono, hPd, ?_, hQd, ?_, ?_, ?_, hquot, heq⟩
  · intro i
    exact (hUd i).trans (Nat.mul_le_mul_right 4 (hmN c hc))
  · exact hPb.mono (Nat.mul_le_mul_right _ hBm)
  · intro i
    exact (hUb i).mono (Nat.mul_le_mul_right _ hBm)
  · intro i
    exact (hQb i).mono (Nat.mul_le_mul_right _ hBm)
def secondIdx (e : ℕ) : Type := Option (Fin e × Fin e)
instance secondIdx_fintype (e : ℕ) : Fintype (secondIdx e) := by
  unfold secondIdx
  infer_instance
instance secondIdx_decEq (e : ℕ) : DecidableEq (secondIdx e) := by
  unfold secondIdx
  infer_instance
theorem separable_of_dvd_of_separable {K : Type*} [Field K]
    {P G : Polynomial K} (hG : G.Separable) (hdiv : P ∣ G) : P.Separable := by
  obtain ⟨a, b, hab⟩ := hG
  obtain ⟨Q, hQ⟩ := hdiv
  refine ⟨a * Q + b * Q.derivative, b * Q, ?_⟩
  have hderiv : (P * Q).derivative = P.derivative * Q + P * Q.derivative :=
    Polynomial.derivative_mul
  calc (a * Q + b * Q.derivative) * P + b * Q * P.derivative
      = a * (P * Q) + b * (P.derivative * Q + P * Q.derivative) := by ring
    _ = a * G + b * (P * Q).derivative := by rw [hQ, hderiv]
    _ = 1 := by
      have hGderiv : (P * Q).derivative = G.derivative := by rw [← hQ]
      rw [hGderiv]
      exact hab
theorem primary_nonzero_of_hyp {e c : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) [V.ideal.IsPrime]
    (g : Fin c → Poly (skewDim e)) (first : Fin c) (a b : Fin e) :
    ((∃ l i j, (residualParameterPolynomial (normalPolynomial C (g first))
        (normalPolynomial C (g l)) a b i j).map (coordinateMap V) ≠ 0) ∨
      (∃ i j l, (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).map
        (coordinateMap V) ≠ 0)) →
    ∃ i : primaryIdx e c, primaryPoly C V g first a b i ≠ 0 := by
  rintro (⟨l, i, j, h⟩ | ⟨i, j, l, h⟩)
  · exact ⟨Sum.inl (l, i, j), h⟩
  · exact ⟨Sum.inr (i, j, l), h⟩
def secondPoly {e : ℕ} (C : SkewCoordinates e) (V : AffineVariety (skewDim e))
    [V.ideal.IsPrime] (W : Fin e → Fin e → Poly (skewDim e)) (a b : Fin e)
    (QG : Polynomial (Poly (skewDim e))) (G : Polynomial (CarrierField V)) :
    secondIdx e → Polynomial (CarrierField V)
  | none => G
  | some (i, j) => (secondHorizontalTest C W a b i j QG).map (coordinateMap V)
theorem secondPoly_bound {e D DG E : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) [V.ideal.IsPrime]
    (W : Fin e → Fin e → Poly (skewDim e)) (hw : ∀ i j, (W i j).totalDegree ≤ D)
    (a b : Fin e) (QG : Polynomial (Poly (skewDim e)))
    (hQG : AmbientCoefficientBound E QG) (hQdeg : QG.natDegree ≤ 2)
    (G : Polynomial (CarrierField V))
    (hGbound : CoefficientBound V DG G) (hGdeg : G.natDegree ≤ 2)
    (D2 : ℕ) (hD2 : D + E ≤ D2) (hG2 : DG ≤ D2) :
    ∀ i : secondIdx e,
      CoefficientBound V D2 (secondPoly C V W a b QG G i) ∧
      ((secondPoly C V W a b QG G i).natDegree ≤ 3) := by
  intro i
  cases i with
  | none =>
    simp only [secondPoly]
    refine ⟨hGbound.mono hG2, hGdeg.trans (by decide)⟩
  | some h =>
    obtain ⟨i, j⟩ := h
    simp only [secondPoly]
    have hbound : AmbientCoefficientBound (D + E)
        (secondHorizontalTest C W a b i j QG) :=
      secondHorizontalTest_coefficients C W hw a b i j QG hQG
    have hdeg : (secondHorizontalTest C W a b i j QG).natDegree ≤ 3 := by
      have h1 := secondHorizontalTest_degree C W a b i j QG
      omega
    refine ⟨(ambient_map_coefficientBound V _ hbound).mono hD2, ?_⟩
    exact (Polynomial.natDegree_map_le.trans hdeg)
set_option maxHeartbeats 2400000 in
theorem nonzero_combined_chart (e : ℕ) :
    ∃ Broot : ℕ, 2 ≤ Broot ∧
      ∀ (C : SkewCoordinates e) (V : AffineVariety (skewDim e)) [V.ideal.IsPrime]
        (c D : ℕ), V.IsIrreducible → V.dimension + c = skewDim e →
        ∀ (g : Fin c → Poly (skewDim e)) (first : Fin c),
          (∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ D) →
          ∀ H0 : Poly (skewDim e), H0 ∉ V.ideal → H0.totalDegree ≤ D →
            (∀ z ∈ V.points, MvPolynomial.eval z H0 ≠ 0 →
              V.IsSmoothAt z ∧ V.tangentSpace z = ⨅ i : Fin c, LinearMap.ker (differential (g i) z)) →
            ∀ a b : Fin e, normalPolynomial C (g first) a b ∉ V.ideal →
              ((∃ l i j, (residualParameterPolynomial (normalPolynomial C (g first))
                (normalPolynomial C (g l)) a b i j).map (coordinateMap V) ≠ 0) ∨
              (∃ i j l, (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).map
                (coordinateMap V) ≠ 0)) →
              Nonempty (ControlledChart C V a Broot ((Broot : ℝ) * (D : ℝ))) := by
  classical
  obtain ⟨Bmax, mMax, hBmax, hmMax, hPrimary⟩ := primary_gcd_uniform e
  obtain ⟨Msr, hMsr, hSr⟩ := bounded_simple_root_fraction 2
  obtain ⟨B2, hB2, hB2raw⟩ := bounded_family_gcd_of_iso (Fintype.card (secondIdx e)) 3
  let m2 := Fintype.card (secondIdx e)
  let K_HG := 9 * Bmax * Msr
  let K_FG := 9 * Bmax * Msr
  let K_HF2 := Msr * B2 * (1 + 9 * Bmax * Msr)
  let K_F2 := Msr * B2 * (1 + 9 * Bmax * Msr)
  let K_P1 := 9 * Bmax
  let K_U1 := mMax * (mMax * 4 + 1) * Bmax * 3
  let K_Q1 := mMax * 9 * Bmax
  let K_U2 := m2 * (m2 * 9 + 1) * B2 * (1 + 9 * Bmax * Msr)
  let K_Q2 := m2 * 4 * B2 * (1 + 9 * Bmax * Msr)
  let K_S1 := 3 * 4 ^ 3 * (9 * Bmax)
  let K_S1den := 3 * K_S1
  let K_G2 := 10 * (9 * Bmax)
  let K_S2 := 3 * 4 ^ 5 * K_G2
  let K_S2den := 5 * K_S2
  let Broot := 2 + (1 + 1 + K_HG + K_FG + K_HF2 + K_F2 + K_P1 + K_U1 + K_Q1 + K_U2 + K_Q2 + K_S1den + K_S2den)
  have hBroot2 : 2 ≤ Broot := by dsimp [Broot]; omega
  refine ⟨Broot, hBroot2, ?_⟩
  intro C V inst c D hV hcodim g first hg H0 hH0 hH0deg hreg a b hδ hnonzero
  have hc_le : c ≤ skewDim e := by omega
  obtain ⟨hmCard, hP1raw⟩ := hPrimary c hc_le
  obtain ⟨P1, U1, Q1, hP1mono, hP1deg, hU1deg, hQ1deg, hP1bound, hU1bound, hQ1bound, hP1quot, hP1bez⟩ :=
    hP1raw (C := C) (V := V) g first (fun i => (hg i).2) a b
  obtain ⟨ine, hine⟩ := primary_nonzero_of_hyp C V g first a b hnonzero
  have hP1ne : P1 ≠ 0 := by
    intro h0
    have hall : ∀ i, primaryPoly C V g first a b i = 0 := by
      intro i
      rw [hP1quot i, h0, zero_mul]
    exact hine (hall ine)
  have hP1monic : P1.Monic := hP1mono.resolve_left hP1ne
  obtain ⟨G, hGmonic, hGsep, hGdeg, hGbound, hGdiv, hP1div⟩ :=
    CoefficientBound.quadratic_squarefree P1 hP1monic hP1deg hP1bound
  have hGne : G ≠ 0 := hGmonic.ne_zero
  have hP1common : CoefficientBound V (9 * Bmax * D) P1 := by
    apply hP1bound.mono
    calc Bmax * (3 * D) = 3 * (Bmax * D) := by ring
      _ ≤ 9 * (Bmax * D) := Nat.mul_le_mul_right _ (by decide)
      _ = 9 * Bmax * D := by ring
  have hGcommon : CoefficientBound V (9 * Bmax * D) G :=
    hGbound.mono (le_of_eq (by ring))
  let S1 := P1 / G
  have hS1eq : P1 = G * S1 := (EuclideanDomain.mul_div_cancel' hGne hGdiv).symm
  have hS1deg : S1.natDegree ≤ 2 := by
    have hdiv : S1 ∣ P1 := ⟨G, by rw [hS1eq, mul_comm]⟩
    exact (Polynomial.natDegree_le_of_dvd hdiv hP1ne).trans hP1deg
  have hS1bound : CoefficientBound V (K_S1 * D) S1 := by
    have hq := hP1common.quotient hGcommon 2 hP1deg
    apply hq.mono
    dsimp [K_S1]
    exact le_of_eq (by ring)
  have hG2bound : CoefficientBound V (K_G2 * D) (G ^ 2) := by
    rw [pow_two]
    exact (hGcommon.mul hGcommon 2 hGdeg hGdeg).mono
      (le_of_eq (by dsimp [K_G2]; ring))
  have hG2deg : (G ^ 2).natDegree ≤ 4 := by
    rw [pow_two]
    calc (G * G).natDegree ≤ G.natDegree + G.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 2 + 2 := Nat.add_le_add hGdeg hGdeg
      _ = 4 := by decide
  let S2 := (G ^ 2) / P1
  have hS2eq : G ^ 2 = P1 * S2 := (EuclideanDomain.mul_div_cancel' hP1ne hP1div).symm
  have hS2deg : S2.natDegree ≤ 4 := by
    have hdiv : S2 ∣ G ^ 2 := ⟨P1, by rw [hS2eq, mul_comm]⟩
    have hG2ne : G ^ 2 ≠ 0 := pow_ne_zero 2 hGne
    exact (Polynomial.natDegree_le_of_dvd hdiv hG2ne).trans hG2deg
  have hS2bound : CoefficientBound V (K_S2 * D) S2 := by
    have hP1common2 : CoefficientBound V (K_G2 * D) P1 := by
      apply hP1common.mono
      dsimp [K_G2]
      calc 9 * Bmax * D = 1 * (9 * Bmax * D) := by ring
        _ ≤ 10 * (9 * Bmax * D) := Nat.mul_le_mul_right _ (by decide)
        _ = 10 * (9 * Bmax) * D := by ring
    have hq := hG2bound.quotient hP1common2 4 hG2deg
    apply hq.mono
    dsimp [K_S2, K_G2]
    exact le_of_eq (by ring)
  obtain ⟨S1F, hS1Fval, hS1Fdeg⟩ :=
    parameterFraction_of_coefficients V S1 hS1bound 2 hS1deg
  obtain ⟨S2F, hS2Fval, hS2Fdeg⟩ :=
    parameterFraction_of_coefficients V S2 hS2bound 4 hS2deg
  obtain ⟨HG, FG, hHG, hHGdeg, hFGval, hFGdeg, hFGgood⟩ :=
    hSr (V := V) _ G hGbound hGdeg hGmonic hGsep
  let W := normalPolynomial C (g first)
  have hw : ∀ i j, (W i j).totalDegree ≤ D :=
    fun i j => normalPolynomial_le_of_bound C _ ((hg first).2) i j
  have hQG : AmbientCoefficientBound (Msr * (3 * (Bmax * (3 * D)))) FG.numerator :=
    FG.numerator_degree
  have hQdeg : FG.numerator.natDegree ≤ 2 := hFGdeg.trans hGdeg
  have hDG : CoefficientBound V (3 * (Bmax * (3 * D))) G := hGbound
  have hD2 : D + Msr * (3 * (Bmax * (3 * D))) ≤ D + Msr * (3 * (Bmax * (3 * D))) := le_rfl
  have hG2 : 3 * (Bmax * (3 * D)) ≤ D + Msr * (3 * (Bmax * (3 * D))) := by
    nlinarith [hMsr, hBmax]
  have hsecondBound : ∀ i : secondIdx e,
      CoefficientBound V (D + Msr * (3 * (Bmax * (3 * D))))
        (secondPoly C V W a b FG.numerator G i) ∧
      ((secondPoly C V W a b FG.numerator G i).natDegree ≤ 3) :=
    secondPoly_bound C V W hw a b FG.numerator hQG hQdeg G hDG hGdeg
      (D + Msr * (3 * (Bmax * (3 * D)))) hD2 hG2
  have hequiv2 : secondIdx e ≃ Fin (Fintype.card (secondIdx e)) := Fintype.equivFin _
  obtain ⟨P2, U2, Q2, hP2mono, hP2deg3, hU2deg, hQ2deg, hP2bound, hU2bound, hQ2bound, hP2quot, hP2bez⟩ :=
    hB2raw V hequiv2 (D + Msr * (3 * (Bmax * (3 * D))))
      (secondPoly C V W a b FG.numerator G)
      (fun i => (hsecondBound i).1) (fun i => (hsecondBound i).2)
  have hGne : G ≠ 0 := hGmonic.ne_zero
  have hP2ne : P2 ≠ 0 := by
    intro h0
    have hG0 : G = 0 := by
      have h := hP2quot (none : secondIdx e)
      simp only [secondPoly] at h
      rw [h0, zero_mul] at h
      exact h
    exact hGne hG0
  have hP2monic : P2.Monic := hP2mono.resolve_left hP2ne
  have hP2deg2 : P2.natDegree ≤ 2 := by
    have hdiv : P2 ∣ G := by
      have h := hP2quot (none : secondIdx e)
      simp only [secondPoly] at h
      exact ⟨Q2 none, h⟩
    exact (Polynomial.natDegree_le_of_dvd hdiv hGne).trans hGdeg
  have hP2sep : P2.Separable :=
    separable_of_dvd_of_separable hGsep (by
      have h := hP2quot (none : secondIdx e)
      simp only [secondPoly] at h
      exact ⟨Q2 none, h⟩)
  obtain ⟨HF2, F2, hHF2, hHF2deg, hF2val, hF2deg, hF2good⟩ :=
    hSr (V := V) _ P2 hP2bound hP2deg2 hP2monic hP2sep
  obtain ⟨P1F, hP1Fval, hP1Fdeg⟩ :=
    parameterFraction_of_coefficients V P1 hP1bound 2 hP1deg
  choose U1F hU1F using fun i =>
    parameterFraction_of_coefficients V (U1 i) (hU1bound i) (mMax * 4) (hU1deg i)
  choose Q1F hQ1F using fun i =>
    parameterFraction_of_coefficients V (Q1 i) (hQ1bound i) 2 (hQ1deg i)
  choose U2F hU2F using fun j =>
    parameterFraction_of_coefficients V (U2 j) (hU2bound j)
      (Fintype.card (secondIdx e) * 9) (hU2deg j)
  choose Q2F hQ2F using fun j =>
    parameterFraction_of_coefficients V (Q2 j) (hQ2bound j) 3 (hQ2deg j)
  let H := H0 * W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
    S1F.denominator * S2F.denominator *
    (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
    (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator))
  have hH0' : coordinateMap V H0 ≠ 0 := fun h => hH0 ((coordinateMap_eq_zero_iff V H0).mp h)
  have hW' : coordinateMap V (W a b) ≠ 0 := fun h => hδ ((coordinateMap_eq_zero_iff V _).mp h)
  have hHG' : coordinateMap V HG ≠ 0 := fun h => hHG ((coordinateMap_eq_zero_iff V HG).mp h)
  have hHF2' : coordinateMap V HF2 ≠ 0 := fun h => hHF2 ((coordinateMap_eq_zero_iff V HF2).mp h)
  have hFG' : coordinateMap V FG.denominator ≠ 0 :=
    fun h => FG.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hF2' : coordinateMap V F2.denominator ≠ 0 :=
    fun h => F2.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hP1' : coordinateMap V P1F.denominator ≠ 0 :=
    fun h => P1F.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hU1' : ∀ i, coordinateMap V (U1F i).denominator ≠ 0 := fun i h =>
    (U1F i).denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hQ1' : ∀ i, coordinateMap V (Q1F i).denominator ≠ 0 := fun i h =>
    (Q1F i).denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hU2' : ∀ j, coordinateMap V (U2F j).denominator ≠ 0 := fun j h =>
    (U2F j).denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hQ2' : ∀ j, coordinateMap V (Q2F j).denominator ≠ 0 := fun j h =>
    (Q2F j).denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hS1' : coordinateMap V S1F.denominator ≠ 0 :=
    fun h => S1F.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hS2' : coordinateMap V S2F.denominator ≠ 0 :=
    fun h => S2F.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
  have hH : H ∉ V.ideal := by
    intro hmem
    have hz := (coordinateMap_eq_zero_iff V H).mpr hmem
    dsimp [H] at hz
    simp only [map_mul, map_prod, Finset.prod_mul_distrib] at hz
    have hprod1U : (∏ i : primaryIdx e c, coordinateMap V (U1F i).denominator) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hU1' i)
    have hprod1Q : (∏ i : primaryIdx e c, coordinateMap V (Q1F i).denominator) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hQ1' i)
    have hprod2U : (∏ j : secondIdx e, coordinateMap V (U2F j).denominator) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hU2' j)
    have hprod2Q : (∏ j : secondIdx e, coordinateMap V (Q2F j).denominator) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hQ2' j)
    have hprod1 := mul_ne_zero hprod1U hprod1Q
    have hprod2 := mul_ne_zero hprod2U hprod2Q
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hH0' hW') hHG') hHF2') hFG') hF2') hP1') hS1') hS2') hprod1) hprod2) hz
  have hHdeg_nat : H.totalDegree ≤ Broot * D := by
    have h0 : H0.totalDegree ≤ 1 * D := by simpa using hH0deg
    have hWdeg : (W a b).totalDegree ≤ 1 * D := by simpa using hw a b
    have hHGdeg' : HG.totalDegree ≤ K_HG * D := by
      dsimp [K_HG]
      have h := hHGdeg
      calc HG.totalDegree ≤ Msr * (3 * (Bmax * (3 * D))) := h
        _ = 9 * Bmax * Msr * D := by ring
        _ = (9 * Bmax * Msr) * D := by ring
    have hFGdeg' : FG.denominator.totalDegree ≤ K_FG * D := by
      dsimp [K_FG]
      have h := FG.denominator_degree
      have hE : Msr * (3 * (Bmax * (3 * D))) = 9 * Bmax * Msr * D := by ring
      calc FG.denominator.totalDegree ≤ Msr * (3 * (Bmax * (3 * D))) := h
        _ = 9 * Bmax * Msr * D := by ring
        _ = (9 * Bmax * Msr) * D := by ring
    have hHF2deg' : HF2.totalDegree ≤ K_HF2 * D := by
      dsimp [K_HF2]
      have h := hHF2deg
      calc HF2.totalDegree ≤ Msr * (B2 * (D + Msr * (3 * (Bmax * (3 * D))))) := h
        _ = Msr * B2 * (1 + 9 * Bmax * Msr) * D := by ring
    have hF2deg' : F2.denominator.totalDegree ≤ K_F2 * D := by
      dsimp [K_F2]
      have h := F2.denominator_degree
      have hE : Msr * (B2 * (D + Msr * (3 * (Bmax * (3 * D))))) =
          Msr * B2 * (1 + 9 * Bmax * Msr) * D := by ring
      calc F2.denominator.totalDegree ≤ Msr * (B2 * (D + Msr * (3 * (Bmax * (3 * D))))) := h
        _ = Msr * B2 * (1 + 9 * Bmax * Msr) * D := by ring
        _ = (Msr * B2 * (1 + 9 * Bmax * Msr)) * D := by ring
    have hP1deg' : P1F.denominator.totalDegree ≤ K_P1 * D := by
      dsimp [K_P1]
      have h := P1F.denominator_degree
      calc P1F.denominator.totalDegree ≤ 3 * (Bmax * (3 * D)) := h
        _ = 9 * Bmax * D := by ring
        _ = (9 * Bmax) * D := by ring
    have hS1deg' : S1F.denominator.totalDegree ≤ K_S1den * D := by
      have h := S1F.denominator_degree
      calc S1F.denominator.totalDegree ≤ 3 * (K_S1 * D) := h
        _ = K_S1den * D := by dsimp [K_S1den]; ring
    have hS2deg' : S2F.denominator.totalDegree ≤ K_S2den * D := by
      have h := S2F.denominator_degree
      calc S2F.denominator.totalDegree ≤ 5 * (K_S2 * D) := h
        _ = K_S2den * D := by dsimp [K_S2den]; ring
    have hU1deg' : ∀ i : primaryIdx e c,
        (U1F i).denominator.totalDegree ≤ ((mMax * 4 + 1) * (Bmax * (3 * D))) := fun i =>
      (U1F i).denominator_degree
    have hQ1deg' : ∀ i : primaryIdx e c,
        (Q1F i).denominator.totalDegree ≤ 3 * (Bmax * (3 * D)) := fun i =>
      (Q1F i).denominator_degree
    have hU2deg'' : ∀ j : secondIdx e,
        (U2F j).denominator.totalDegree ≤
          (m2 * 9 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D))))) := fun j =>
      (U2F j).denominator_degree
    have hQ2deg' : ∀ j : secondIdx e,
        (Q2F j).denominator.totalDegree ≤ 4 * (B2 * (D + Msr * (3 * (Bmax * (3 * D))))) := fun j =>
      (Q2F j).denominator_degree
    have hprod1U : (∏ i : primaryIdx e c, (U1F i).denominator).totalDegree ≤ K_U1 * D := by
      calc (∏ i : primaryIdx e c, (U1F i).denominator).totalDegree
          ≤ ∑ i : primaryIdx e c, ((U1F i).denominator.totalDegree) :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _i : primaryIdx e c, ((mMax * 4 + 1) * (Bmax * (3 * D))) :=
          Finset.sum_le_sum (fun i _ => hU1deg' i)
        _ = Fintype.card (primaryIdx e c) * ((mMax * 4 + 1) * (Bmax * (3 * D))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ mMax * ((mMax * 4 + 1) * (Bmax * (3 * D))) :=
          Nat.mul_le_mul_right _ hmCard
        _ = K_U1 * D := by dsimp [K_U1]; ring
    have hprod1Q : (∏ i : primaryIdx e c, (Q1F i).denominator).totalDegree ≤ K_Q1 * D := by
      calc (∏ i : primaryIdx e c, (Q1F i).denominator).totalDegree
          ≤ ∑ i : primaryIdx e c, ((Q1F i).denominator.totalDegree) :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _i : primaryIdx e c, (3 * (Bmax * (3 * D))) :=
          Finset.sum_le_sum (fun i _ => hQ1deg' i)
        _ = Fintype.card (primaryIdx e c) * (3 * (Bmax * (3 * D))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ mMax * (3 * (Bmax * (3 * D))) :=
          Nat.mul_le_mul_right _ hmCard
        _ = K_Q1 * D := by dsimp [K_Q1]; ring
    have hprod2U : (∏ j : secondIdx e, (U2F j).denominator).totalDegree ≤ K_U2 * D := by
      calc (∏ j : secondIdx e, (U2F j).denominator).totalDegree
          ≤ ∑ j : secondIdx e, ((U2F j).denominator.totalDegree) :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : secondIdx e, ((m2 * 9 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))) :=
          Finset.sum_le_sum (fun j _ => hU2deg'' j)
        _ = m2 * ((m2 * 9 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m2]
        _ = K_U2 * D := by dsimp [K_U2, m2]; ring
    have hprod2Q : (∏ j : secondIdx e, (Q2F j).denominator).totalDegree ≤ K_Q2 * D := by
      calc (∏ j : secondIdx e, (Q2F j).denominator).totalDegree
          ≤ ∑ j : secondIdx e, ((Q2F j).denominator.totalDegree) :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : secondIdx e, (4 * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))) :=
          Finset.sum_le_sum (fun j _ => hQ2deg' j)
        _ = m2 * (4 * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m2]
        _ = K_Q2 * D := by dsimp [K_Q2, m2]; ring
    have hprod1 : (∏ i : primaryIdx e c,
        ((U1F i).denominator * (Q1F i).denominator)).totalDegree ≤ (K_U1 + K_Q1) * D := by
      have hEq : (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) =
          (∏ i : primaryIdx e c, (U1F i).denominator) *
          (∏ i : primaryIdx e c, (Q1F i).denominator) := Finset.prod_mul_distrib
      calc (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)).totalDegree
          = ((∏ i : primaryIdx e c, (U1F i).denominator) *
            (∏ i : primaryIdx e c, (Q1F i).denominator)).totalDegree := by rw [hEq]
        _ ≤ (∏ i : primaryIdx e c, (U1F i).denominator).totalDegree +
            (∏ i : primaryIdx e c, (Q1F i).denominator).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ K_U1 * D + K_Q1 * D := Nat.add_le_add hprod1U hprod1Q
        _ = (K_U1 + K_Q1) * D := by ring
    have hprod2 : (∏ j : secondIdx e,
        ((U2F j).denominator * (Q2F j).denominator)).totalDegree ≤ (K_U2 + K_Q2) * D := by
      have hEq : (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) =
          (∏ j : secondIdx e, (U2F j).denominator) *
          (∏ j : secondIdx e, (Q2F j).denominator) := Finset.prod_mul_distrib
      calc (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)).totalDegree
          = ((∏ j : secondIdx e, (U2F j).denominator) *
            (∏ j : secondIdx e, (Q2F j).denominator)).totalDegree := by rw [hEq]
        _ ≤ (∏ j : secondIdx e, (U2F j).denominator).totalDegree +
            (∏ j : secondIdx e, (Q2F j).denominator).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ K_U2 * D + K_Q2 * D := Nat.add_le_add hprod2U hprod2Q
        _ = (K_U2 + K_Q2) * D := by ring
    have hHle : H.totalDegree ≤
        (1 + 1 + K_HG + K_FG + K_HF2 + K_F2 + K_P1 + K_S1den + K_S2den + (K_U1 + K_Q1) + (K_U2 + K_Q2)) * D := by
      have h1 : H.totalDegree ≤ H0.totalDegree + (W a b).totalDegree + HG.totalDegree +
          HF2.totalDegree + FG.denominator.totalDegree + F2.denominator.totalDegree +
          P1F.denominator.totalDegree + S1F.denominator.totalDegree + S2F.denominator.totalDegree +
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)).totalDegree +
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)).totalDegree := by
        dsimp [H]
        have hp1 : (H0 * W a b).totalDegree ≤ H0.totalDegree + (W a b).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        have hp2 : (H0 * W a b * HG).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp1 le_rfl)
        have hp3 : (H0 * W a b * HG * HF2).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp2 le_rfl)
        have hp4 : (H0 * W a b * HG * HF2 * FG.denominator).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree +
              FG.denominator.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp3 le_rfl)
        have hp5 : (H0 * W a b * HG * HF2 * FG.denominator * F2.denominator).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree +
              FG.denominator.totalDegree + F2.denominator.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp4 le_rfl)
        have hp6 : (H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
            P1F.denominator).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree +
              FG.denominator.totalDegree + F2.denominator.totalDegree +
              P1F.denominator.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp5 le_rfl)
        have hp7 : (H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
            P1F.denominator * S1F.denominator).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree +
              FG.denominator.totalDegree + F2.denominator.totalDegree +
              P1F.denominator.totalDegree + S1F.denominator.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp6 le_rfl)
        have hp8 : (H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
            P1F.denominator * S1F.denominator * S2F.denominator).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree +
              FG.denominator.totalDegree + F2.denominator.totalDegree +
              P1F.denominator.totalDegree + S1F.denominator.totalDegree +
              S2F.denominator.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp7 le_rfl)
        have hp9 : (H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
            P1F.denominator * S1F.denominator * S2F.denominator *
            (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator))).totalDegree ≤
            H0.totalDegree + (W a b).totalDegree + HG.totalDegree + HF2.totalDegree +
              FG.denominator.totalDegree + F2.denominator.totalDegree +
              P1F.denominator.totalDegree + S1F.denominator.totalDegree +
              S2F.denominator.totalDegree +
              (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)).totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp8 le_rfl)
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp9 le_rfl)
      calc H.totalDegree ≤ H0.totalDegree + (W a b).totalDegree + HG.totalDegree +
          HF2.totalDegree + FG.denominator.totalDegree + F2.denominator.totalDegree +
          P1F.denominator.totalDegree + S1F.denominator.totalDegree + S2F.denominator.totalDegree +
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)).totalDegree +
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)).totalDegree := h1
        _ ≤ 1 * D + 1 * D + K_HG * D + K_HF2 * D + K_FG * D + K_F2 * D + K_P1 * D +
          K_S1den * D + K_S2den * D +
          (K_U1 + K_Q1) * D + (K_U2 + K_Q2) * D :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 hWdeg) hHGdeg') hHF2deg') hFGdeg')
            hF2deg') hP1deg') hS1deg') hS2deg') hprod1) hprod2
        _ = (1 + 1 + K_HG + K_FG + K_HF2 + K_F2 + K_P1 + K_S1den + K_S2den + (K_U1 + K_Q1) + (K_U2 + K_Q2)) * D := by ring
    calc H.totalDegree ≤ (1 + 1 + K_HG + K_FG + K_HF2 + K_F2 + K_P1 + K_S1den + K_S2den + (K_U1 + K_Q1) + (K_U2 + K_Q2)) * D := hHle
      _ ≤ Broot * D := Nat.mul_le_mul_right D (by dsimp [Broot]; omega)
  have hHdeg : (H.totalDegree : ℝ) ≤ (Broot : ℝ) * (D : ℝ) := by
    exact_mod_cast hHdeg_nat
  have hHdvd : W a b ∣ H := by
    refine ⟨H0 * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), ?_⟩
    dsimp [H]
    ring
  have hFGdvd : FG.denominator ∣ H := by
    refine ⟨H0 * W a b * HG * HF2 * F2.denominator * P1F.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), ?_⟩
    dsimp [H]
    ring
  have hF2dvd : F2.denominator ∣ H := by
    refine ⟨H0 * W a b * HG * HF2 * FG.denominator * P1F.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), ?_⟩
    dsimp [H]
    ring
  have hH0dvd : H0 ∣ H := by
    refine ⟨W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), ?_⟩
    dsimp [H]
    ring
  let δ := W a b
  let Bf : Fin e → Poly (skewDim e) := fun i => W i b
  let Af : Fin e → Poly (skewDim e) := fun i => W a i
  have hBb : Bf b = 0 := normalPolynomial_self C (g first) b
  have hAb : Af b = δ := rfl
  have hBa : Bf a = δ := rfl
  have hAa : Af a = 0 := normalPolynomial_self C (g first) a
  have hqmonic : (F2.localPolynomial H).Monic :=
    F2.localPolynomial_monic H hH hF2dvd (by rw [hF2val]; exact hP2monic)
  have hqdeg : (F2.localPolynomial H).natDegree ≤ 2 := by
    rw [F2.localPolynomial_degree H hH hF2dvd, hF2val]
    exact hP2deg2
  let q := F2.localPolynomial H
  let v := affineRootDirection V H δ q Bf Af
  have hvb : v b = AdjoinRoot.root q :=
    affineRootDirection_root_coordinate V H δ hHdvd q Bf Af b hBb hAb
  have hva : v a = 1 :=
    affineRootDirection_normalized V H δ hHdvd q Bf Af a hBa hAa
  have hgraph : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
      (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (Bf i)) +
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (Af i)) *
        AdjoinRoot.root q := by
    intro i
    exact affineRootDirection_cleared V H δ hHdvd q Bf Af i
  let F := rootGraphFamily V H q v
  have hFpure : AffineFamily.IsPure F V.dimension := rootGraphFamily_pure V H hH q hqmonic v
  have hFdom : ∀ z ∈ workingPoints V H, ∀ Γ ∈ F, ∃ d, joinPoints z d ∈ Γ.points := fun z hz Γ hΓ =>
    rootGraphFamily_dominant V H hH q hqmonic v z hz.1 (by simpa using hz.2) Γ hΓ
  have hFnorm : ∀ Γ ∈ F, ∀ w ∈ Γ.points, secondPoint w a = 1 := by
    intro Γ hΓ w hw
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    exact rootGraphVariety_normalized V H q v Q a hva w hw
  have hFcont : ∀ Γ ∈ F, ∀ w ∈ Γ.points, firstPoint w ∈ V.points := by
    intro Γ hΓ w hw
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    exact rootGraphVariety_point_containment V H hH q hqmonic v Q w hw
  have hFdim : ∀ Γ ∈ F, Γ.dimension = V.dimension := by
    intro Γ hΓ
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    exact rootGraphVariety_dimension V H hH q hqmonic v Q hQ
  have hHnonzero : ∀ x : Point (skewDim e), MvPolynomial.aeval x H ≠ 0 →
      MvPolynomial.aeval x H0 ≠ 0 ∧ MvPolynomial.aeval x (W a b) ≠ 0 ∧
      MvPolynomial.aeval x HG ≠ 0 ∧ MvPolynomial.aeval x HF2 ≠ 0 ∧
      MvPolynomial.aeval x FG.denominator ≠ 0 ∧ MvPolynomial.aeval x F2.denominator ≠ 0 ∧
      MvPolynomial.aeval x P1F.denominator ≠ 0 ∧
      MvPolynomial.aeval x S1F.denominator ≠ 0 ∧ MvPolynomial.aeval x S2F.denominator ≠ 0 ∧
      (∀ i : primaryIdx e c, MvPolynomial.aeval x (U1F i).denominator ≠ 0 ∧
        MvPolynomial.aeval x (Q1F i).denominator ≠ 0) ∧
      (∀ j : secondIdx e, MvPolynomial.aeval x (U2F j).denominator ≠ 0 ∧
        MvPolynomial.aeval x (Q2F j).denominator ≠ 0) := by
    intro x hx
    have hHGdvd : HG ∣ H := ⟨H0 * W a b * HF2 * FG.denominator * F2.denominator * P1F.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
    have hHF2dvd : HF2 ∣ H := ⟨H0 * W a b * HG * FG.denominator * F2.denominator * P1F.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
    have hP1dvd : P1F.denominator ∣ H := ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
      S1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
    have hS1dvd : S1F.denominator ∣ H := ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
      P1F.denominator * S2F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
    have hS2dvd : S2F.denominator ∣ H := ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator *
      P1F.denominator * S1F.denominator *
      (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) *
      (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
    have hU1dvd : ∀ i : primaryIdx e c, (U1F i).denominator ∣ H := by
      intro i
      have hprod : (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) ∣ H :=
        ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
          S1F.denominator * S2F.denominator *
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
      have hmem : ((U1F i).denominator * (Q1F i).denominator) ∣
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hU : (U1F i).denominator ∣ ((U1F i).denominator * (Q1F i).denominator) :=
        ⟨(Q1F i).denominator, rfl⟩
      exact dvd_trans (dvd_trans hU hmem) hprod
    have hQ1dvd : ∀ i : primaryIdx e c, (Q1F i).denominator ∣ H := by
      intro i
      have hprod : (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) ∣ H :=
        ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
          S1F.denominator * S2F.denominator *
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)), by dsimp [H]; ring⟩
      have hmem : ((U1F i).denominator * (Q1F i).denominator) ∣
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hQ : (Q1F i).denominator ∣ ((U1F i).denominator * (Q1F i).denominator) :=
        ⟨(U1F i).denominator, by ring⟩
      exact dvd_trans (dvd_trans hQ hmem) hprod
    have hU2dvd : ∀ j : secondIdx e, (U2F j).denominator ∣ H := by
      intro j
      have hprod : (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) ∣ H :=
        ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
          S1F.denominator * S2F.denominator *
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)), by dsimp [H]; ring⟩
      have hmem : ((U2F j).denominator * (Q2F j).denominator) ∣
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hU : (U2F j).denominator ∣ ((U2F j).denominator * (Q2F j).denominator) :=
        ⟨(Q2F j).denominator, rfl⟩
      exact dvd_trans (dvd_trans hU hmem) hprod
    have hQ2dvd : ∀ j : secondIdx e, (Q2F j).denominator ∣ H := by
      intro j
      have hprod : (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) ∣ H :=
        ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
          S1F.denominator * S2F.denominator *
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)), by dsimp [H]; ring⟩
      have hmem : ((U2F j).denominator * (Q2F j).denominator) ∣
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hQ : (Q2F j).denominator ∣ ((U2F j).denominator * (Q2F j).denominator) :=
        ⟨(U2F j).denominator, by ring⟩
      exact dvd_trans (dvd_trans hQ hmem) hprod
    refine ⟨eval_nonzero_of_dvd H0 H hH0dvd x hx, eval_nonzero_of_dvd _ H hHdvd x hx,
      eval_nonzero_of_dvd _ H hHGdvd x hx, eval_nonzero_of_dvd _ H hHF2dvd x hx,
      eval_nonzero_of_dvd _ H hFGdvd x hx, eval_nonzero_of_dvd _ H hF2dvd x hx,
      eval_nonzero_of_dvd _ H hP1dvd x hx,
      eval_nonzero_of_dvd _ H hS1dvd x hx, eval_nonzero_of_dvd _ H hS2dvd x hx, ?_, ?_⟩
    · intro i
      exact ⟨eval_nonzero_of_dvd _ H (hU1dvd i) x hx, eval_nonzero_of_dvd _ H (hQ1dvd i) x hx⟩
    · intro j
      exact ⟨eval_nonzero_of_dvd _ H (hU2dvd j) x hx, eval_nonzero_of_dvd _ H (hQ2dvd j) x hx⟩
  have hR : F2.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0 := by
    rw [hvb]
    exact localPolynomial_root_relation F2 H hF2dvd
  have hsmoothBase : ∀ Γ ∈ F, ∀ w ∈ rulingPoints Γ H,
      V.IsSmoothAt (firstPoint w) ∧
      V.tangentSpace (firstPoint w) = ⨅ i : Fin c, LinearMap.ker (differential (g i) (firstPoint w)) := by
    intro Γ hΓ w hw
    obtain ⟨hwΓ, hwH⟩ := hw
    have hxV : firstPoint w ∈ V.points := hFcont Γ hΓ w hwΓ
    have hxH0 : MvPolynomial.aeval (firstPoint w) H0 ≠ 0 :=
      (hHnonzero (firstPoint w) hwH).1
    have hxH0eval : MvPolynomial.eval (firstPoint w) H0 ≠ 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using hxH0
    exact hreg (firstPoint w) hxV hxH0eval
  have hR : F2.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0 := by
    rw [hvb]
    exact localPolynomial_root_relation F2 H hF2dvd
  have hsmooth : ∀ Γ ∈ F, ∀ w ∈ rulingPoints Γ H, Γ.IsSmoothAt w := by
    intro Γ hΓ w hw
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    obtain ⟨hwΓ, hwH⟩ := hw
    have hxV : firstPoint w ∈ V.points := hFcont _ hΓ _ hwΓ
    have hxH : MvPolynomial.aeval (firstPoint w) H ≠ 0 := hwH
    have hxH0 : MvPolynomial.aeval (firstPoint w) H0 ≠ 0 := (hHnonzero _ hxH).1
    have hxW : MvPolynomial.aeval (firstPoint w) (W a b) ≠ 0 :=
      (hHnonzero _ hxH).2.1
    have hxHG : MvPolynomial.aeval (firstPoint w) HG ≠ 0 :=
      (hHnonzero _ hxH).2.2.1
    have hxHF2 : MvPolynomial.aeval (firstPoint w) HF2 ≠ 0 :=
      (hHnonzero _ hxH).2.2.2.1
    obtain ⟨hsm, htan⟩ := hsmoothBase _ hΓ w ⟨hwΓ, hwH⟩
    have hgraphVb : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (Bf i)) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (Af i)) *
          v b := by
      intro i
      simpa [hvb] using hgraph i
    have hRvb : F2.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
        (principalCoordinateMap V H).toRingHom) (v b) = 0 := hR
    have hroot : F2.numerator.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom
        (secondPoint w b) = 0 := by
      have h := rootGraphVariety_root_condition V H q v Q F2.numerator b hRvb w hwΓ
      simpa using h
    have hderiv : (F2.numerator.map (MvPolynomial.aeval (firstPoint w)).toRingHom).derivative.eval
        (secondPoint w b) ≠ 0 := by
      have hgood := hF2good (firstPoint w) hxV (by
        have h := (hHnonzero (firstPoint w) hwH).2.2.2.1
        simpa using h)
      have hdeg : (F2.numerator.map (MvPolynomial.aeval (firstPoint w)).toRingHom).natDegree =
          P2.natDegree := by
        have h1 := F2.specialized_degree (by rw [hF2val]; exact hP2monic) (by rw [hF2val]; exact hF2deg)
          (firstPoint w) hxV (by
          have h := (hHnonzero (firstPoint w) hwH).2.2.2.2.2.1
          simpa using h)
        simpa [hF2val] using h1
      have hrootEval : (F2.numerator.map (MvPolynomial.aeval (firstPoint w)).toRingHom).eval
          (secondPoint w b) = 0 := by
        simpa [Polynomial.eval_map] using hroot
      exact hgood.2.2.2 _ hrootEval
    have hsmth := rootGraphVariety_smooth_tangent (V := V) (hV := hV) (hcodim := hcodim)
      (H := H) (hH := hH) (q := q) (hq := hqmonic) (v := v) (Q := Q) (hQ := hQ)
      (g := g) (hg := fun i => (hg i).1) (R := F2.numerator) (δ := δ) (B := Bf) (A := Af) (b := b)
      (hR := hR) (hgraph := hgraphVb) (w := w) (hw := hwΓ)
      (hsmooth := hsm) (htan := htan) (hδ := hxW)
      (hderiv := by simpa [Polynomial.derivative_map, Polynomial.eval_map] using hderiv)
    exact hsmth.1
  have hwAll : ∀ l : Fin c, ∀ p q : Fin e,
      ((normalPolynomial C (g l)) p q).totalDegree ≤ D :=
    fun l p q => normalPolynomial_le_of_bound C _ ((hg l).2) p q
  have hle_res : 2 * D ≤ (mMax * 4 + 1) * (Bmax * (3 * D)) := by
    calc 2 * D ≤ 3 * D := Nat.mul_le_mul_right D (by decide)
      _ = 1 * (1 * (3 * D)) := by ring
      _ ≤ (mMax * 4 + 1) * (Bmax * (3 * D)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hBmax)
  have hle_first : 3 * D ≤ (mMax * 4 + 1) * (Bmax * (3 * D)) := by
    calc 3 * D = 1 * (1 * (3 * D)) := by ring
      _ ≤ (mMax * 4 + 1) * (Bmax * (3 * D)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hBmax)
  have hle_Q1 : (2 + 1) * (Bmax * (3 * D))
      ≤ (mMax * 4 + 1) * (Bmax * (3 * D)) :=
    Nat.mul_le_mul_right _ (by omega)
  let mPrim := Fintype.card (primaryIdx e c)
  let ePrim : primaryIdx e c ≃ Fin mPrim := Fintype.equivFin _
  set Fprim : Fin mPrim → ParameterFraction V ((mMax * 4 + 1) * (Bmax * (3 * D))) :=
    fun j => match ePrim.symm j with
      | Sum.inl (l, i, j) =>
        (ParameterFraction.ofPolynomial
          (residualParameterPolynomial (normalPolynomial C (g first))
            (normalPolynomial C (g l)) a b i j)
          (residualParameterPolynomial_coefficients _ _ (hwAll first) (hwAll l) a b i j)).mono
        hle_res
      | Sum.inr (i, j, l) =>
        (ParameterFraction.ofPolynomial
          (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l)
          (firstHorizontalTest_coefficients C (normalPolynomial C (g first))
            (hwAll first) a b i j l)).mono
        hle_first
    with hFprim
  set Qprim : Fin mPrim → ParameterFraction V ((mMax * 4 + 1) * (Bmax * (3 * D))) :=
    fun j => ((Q1F (ePrim.symm j)).mono hle_Q1) with hQprim
  set Uprim : Fin mPrim → ParameterFraction V ((mMax * 4 + 1) * (Bmax * (3 * D))) :=
    fun j => U1F (ePrim.symm j) with hUprim
  have hFprimVal : ∀ j : Fin mPrim, (Fprim j).value
      = primaryPoly C V g first a b (ePrim.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    simp only [hFprim, Equiv.symm_apply_apply]
    cases i with
    | inl h =>
      obtain ⟨l, i, j⟩ := h
      simp only [ParameterFraction.value_mono, ParameterFraction.value_ofPolynomial,
        primaryPoly]
    | inr h =>
      obtain ⟨i, j, l⟩ := h
      simp only [ParameterFraction.value_mono, ParameterFraction.value_ofPolynomial,
        primaryPoly]
  have hQprimVal : ∀ j : Fin mPrim, (Qprim j).value = Q1 (ePrim.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    simp only [hQprim, Equiv.symm_apply_apply, ParameterFraction.value_mono]
    exact (hQ1F _).1
  have hUprimVal : ∀ j : Fin mPrim, (Uprim j).value = U1 (ePrim.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    simp only [hUprim, Equiv.symm_apply_apply]
    exact (hU1F _).1
  have hprimQuot : ∀ j : Fin mPrim,
      (Fprim j).value = P1F.value * (Qprim j).value := by
    intro j
    rw [hFprimVal j, hQprimVal j, hP1Fval]
    exact hP1quot _
  have hbezPrim : P1F.value
      = ∑ j : Fin mPrim, (Fprim j).value * (Uprim j).value := by
    rw [hP1Fval, hP1bez]
    apply Fintype.sum_equiv ePrim
    intro i
    simp only [Equiv.symm_apply_apply, hFprimVal, hUprimVal]
  have hm2c : 1 ≤ Fintype.card (secondIdx e) :=
    Fintype.card_pos_iff.mpr ⟨none⟩
  have hle_Q2 : (3 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))
      ≤ (Fintype.card (secondIdx e) * 9 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D))))) := by
    apply Nat.mul_le_mul_right
    calc 3 + 1 ≤ 1 * 9 + 1 := by decide
      _ ≤ Fintype.card (secondIdx e) * 9 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right 9 hm2c) 1
  let mSec := Fintype.card (secondIdx e)
  let eSec : secondIdx e ≃ Fin mSec := Fintype.equivFin _
  set Fsec : Fin mSec → ParameterFraction V (D + Msr * (3 * (Bmax * (3 * D)))) :=
    fun j => match eSec.symm j with
      | none => FG.mono (Nat.le_add_left _ _)
      | some (i, j) =>
        ParameterFraction.ofPolynomial
          (secondHorizontalTest C W a b i j FG.numerator)
          (secondHorizontalTest_coefficients C W hw a b i j FG.numerator hQG)
    with hFsec
  set Qsec : Fin mSec → ParameterFraction V
      ((Fintype.card (secondIdx e) * 9 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))) :=
    fun j => ((Q2F (eSec.symm j)).mono hle_Q2) with hQsec
  set Usec : Fin mSec → ParameterFraction V
      ((Fintype.card (secondIdx e) * 9 + 1) * (B2 * (D + Msr * (3 * (Bmax * (3 * D)))))) :=
    fun j => U2F (eSec.symm j) with hUsec
  have hFsecVal : ∀ j : Fin mSec, (Fsec j).value
      = secondPoly C V W a b FG.numerator G (eSec.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := eSec.surjective j
    simp only [hFsec, Equiv.symm_apply_apply]
    cases i with
    | none =>
      simp only [ParameterFraction.value_mono, hFGval, secondPoly]
    | some h =>
      obtain ⟨i, j⟩ := h
      simp only [ParameterFraction.value_ofPolynomial, secondPoly]
  have hQsecVal : ∀ j : Fin mSec, (Qsec j).value = Q2 (eSec.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := eSec.surjective j
    simp only [hQsec, Equiv.symm_apply_apply, ParameterFraction.value_mono]
    exact (hQ2F _).1
  have hUsecVal : ∀ j : Fin mSec, (Usec j).value = U2 (eSec.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := eSec.surjective j
    simp only [hUsec, Equiv.symm_apply_apply]
    exact (hU2F _).1
  have hsecQuot : ∀ j : Fin mSec,
      (Fsec j).value = F2.value * (Qsec j).value := by
    intro j
    rw [hFsecVal j, hQsecVal j, hF2val]
    exact hP2quot _
  have hbezSec : F2.value
      = ∑ j : Fin mSec, (Fsec j).value * (Usec j).value := by
    rw [hF2val, hP2bez]
    apply Fintype.sum_equiv eSec
    intro i
    simp only [Equiv.symm_apply_apply, hFsecVal, hUsecVal]
  have hS1prod : P1F.value = (FG.mul S1F).value := by
    rw [ParameterFraction.value_mul, hFGval, hS1Fval, hP1Fval]
    exact hS1eq
  have hS2prod : (FG.mul FG).value = (P1F.mul S2F).value := by
    rw [ParameterFraction.value_mul, ParameterFraction.value_mul,
      hFGval, hP1Fval, hS2Fval, ← pow_two]
    exact hS2eq
  have hFsecEval : ∀ (x : Point (skewDim e)) (t : ℂ) (i : secondIdx e),
      (Fsec (eSec i)).eval x t
      = (match i with
        | none => FG.eval x t
        | some (p, q) => (secondHorizontalTest C W a b p q FG.numerator).eval₂
          (MvPolynomial.aeval x).toRingHom t) := by
    intro x t i
    simp only [hFsec, Equiv.symm_apply_apply]
    cases i with
    | none => simp only [ParameterFraction.eval_mono]
    | some h =>
      obtain ⟨p, q⟩ := h
      simp only [ParameterFraction.eval, ParameterFraction.ofPolynomial, map_one,
        div_one]
  have hFprimEval : ∀ (x : Point (skewDim e)) (t : ℂ) (i : primaryIdx e c),
      (Fprim (ePrim i)).eval x t
      = (match i with
        | Sum.inl (l, i, j) => (residualParameterPolynomial (normalPolynomial C (g first))
            (normalPolynomial C (g l)) a b i j).eval₂ (MvPolynomial.aeval x).toRingHom t
        | Sum.inr (i, j, l) => (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).eval₂
            (MvPolynomial.aeval x).toRingHom t) := by
    intro x t i
    simp only [hFprim, Equiv.symm_apply_apply]
    cases i with
    | inl h =>
      obtain ⟨l, i, j⟩ := h
      simp only [ParameterFraction.eval_mono]
      simp only [ParameterFraction.eval, ParameterFraction.ofPolynomial, map_one,
        div_one]
    | inr h =>
      obtain ⟨i, j, l⟩ := h
      simp only [ParameterFraction.eval_mono]
      simp only [ParameterFraction.eval, ParameterFraction.ofPolynomial, map_one,
        div_one]
  have htanTransfer : ∀ (x : Point (skewDim e)) (t : ℂ),
      x ∈ V.points → MvPolynomial.aeval x H ≠ 0 → F2.eval x t = 0 →
      (∀ l i j, (residualParameterPolynomial (normalPolynomial C (g first))
        (normalPolynomial C (g l)) a b i j).eval₂
        (MvPolynomial.aeval x).toRingHom t = 0) ∧
      (∀ i j l, (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).eval₂
        (MvPolynomial.aeval x).toRingHom t = 0) ∧
      FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t = 0 ∧
      (∀ i j, (secondHorizontalTest C W a b i j FG.numerator).eval₂
        (MvPolynomial.aeval x).toRingHom t = 0) := by
    intro x t hx hxH hF2root
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    have hsec := (ParameterFraction.common_roots_of_gcd_identities
      Fsec F2 Qsec Usec hsecQuot hbezSec x hx t
      (fun j => by
        obtain ⟨i, rfl⟩ := eSec.surjective j
        simp only [hFsec, Equiv.symm_apply_apply]
        cases i with
        | none => exact hFGx
        | some h =>
          obtain ⟨i, j⟩ := h
          show MvPolynomial.aeval x 1 ≠ 0
          rw [map_one]
          exact one_ne_zero)
      hF2x
      (fun j => by
        obtain ⟨i, rfl⟩ := eSec.surjective j
        simp only [hQsec, Equiv.symm_apply_apply]
        exact (hUQ2x _).2)
      (fun j => by
        obtain ⟨i, rfl⟩ := eSec.surjective j
        simp only [hUsec, Equiv.symm_apply_apply]
        exact (hUQ2x _).1)).mp hF2root
    have hGroot : FG.eval x t = 0 := by
      have h := hsec (eSec none)
      rw [hFsecEval x t none] at h
      simpa using h
    have hFGnum0 : FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t = 0 := by
      have hdiv : FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t
          / MvPolynomial.aeval x FG.denominator = 0 := hGroot
      exact (div_eq_zero_iff.mp hdiv).resolve_right hFGx
    have hsecond0 : ∀ i j : Fin e, (secondHorizontalTest C W a b i j FG.numerator).eval₂
        (MvPolynomial.aeval x).toRingHom t = 0 := by
      intro i j
      have h := hsec (eSec (some (i, j)))
      rw [hFsecEval x t (some (i, j))] at h
      simpa [ParameterFraction.eval, ParameterFraction.ofPolynomial] using h
    have hP1root : P1F.eval x t = 0 := by
      have heq := ParameterFraction.eval_eq_of_value_eq P1F (FG.mul S1F) hS1prod
        x hx t hP1x
        (by simpa only [ParameterFraction.mul, map_mul] using mul_ne_zero hFGx hS1x)
      rw [heq, ParameterFraction.eval_mul, hGroot, zero_mul]
    have hprim := (ParameterFraction.common_roots_of_gcd_identities
      Fprim P1F Qprim Uprim hprimQuot hbezPrim x hx t
      (fun j => by
        obtain ⟨i, rfl⟩ := ePrim.surjective j
        simp only [hFprim, Equiv.symm_apply_apply]
        cases i with
        | inl h =>
          obtain ⟨l, i, j⟩ := h
          show MvPolynomial.aeval x 1 ≠ 0
          rw [map_one]
          exact one_ne_zero
        | inr h =>
          obtain ⟨i, j, l⟩ := h
          show MvPolynomial.aeval x 1 ≠ 0
          rw [map_one]
          exact one_ne_zero)
      hP1x
      (fun j => by
        obtain ⟨i, rfl⟩ := ePrim.surjective j
        simp only [hQprim, Equiv.symm_apply_apply]
        exact (hUQ1x _).2)
      (fun j => by
        obtain ⟨i, rfl⟩ := ePrim.surjective j
        simp only [hUprim, Equiv.symm_apply_apply]
        exact (hUQ1x _).1)).mp hP1root
    constructor
    · intro l i j
      have h := hprim (ePrim (Sum.inl (l, i, j)))
      rw [hFprimEval x t (Sum.inl (l, i, j))] at h
      simpa using h
    · constructor
      · intro i j l
        have h := hprim (ePrim (Sum.inr (i, j, l)))
        rw [hFprimEval x t (Sum.inr (i, j, l))] at h
        simpa using h
      · exact ⟨hFGnum0, hsecond0⟩
  have hdenFprim : ∀ (x : Point (skewDim e)) (_ : MvPolynomial.aeval x H ≠ 0)
      (j : Fin mPrim), MvPolynomial.aeval x ((Fprim j).denominator) ≠ 0 := by
    intro x hxH j
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    simp only [hFprim, Equiv.symm_apply_apply]
    cases i with
    | inl h =>
      obtain ⟨l, i, j⟩ := h
      show MvPolynomial.aeval x 1 ≠ 0
      rw [map_one]
      exact one_ne_zero
    | inr h =>
      obtain ⟨i, j, l⟩ := h
      show MvPolynomial.aeval x 1 ≠ 0
      rw [map_one]
      exact one_ne_zero
  have hdenQprim : ∀ (x : Point (skewDim e)) (hxH : MvPolynomial.aeval x H ≠ 0)
      (j : Fin mPrim), MvPolynomial.aeval x ((Qprim j).denominator) ≠ 0 := by
    intro x hxH j
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    simp only [hQprim, Equiv.symm_apply_apply]
    exact (hUQ1x _).2
  have hdenUprim : ∀ (x : Point (skewDim e)) (hxH : MvPolynomial.aeval x H ≠ 0)
      (j : Fin mPrim), MvPolynomial.aeval x ((Uprim j).denominator) ≠ 0 := by
    intro x hxH j
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    simp only [hUprim, Equiv.symm_apply_apply]
    exact (hUQ1x _).1
  have hdenFsec : ∀ (x : Point (skewDim e)) (_ : MvPolynomial.aeval x H ≠ 0)
      (j : Fin mSec), MvPolynomial.aeval x ((Fsec j).denominator) ≠ 0 := by
    intro x hxH j
    obtain ⟨i, rfl⟩ := eSec.surjective j
    simp only [hFsec, Equiv.symm_apply_apply]
    cases i with
    | none =>
      obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
        hHnonzero x hxH
      exact hFGx
    | some h =>
      obtain ⟨i, j⟩ := h
      show MvPolynomial.aeval x 1 ≠ 0
      rw [map_one]
      exact one_ne_zero
  have hdenQsec : ∀ (x : Point (skewDim e)) (hxH : MvPolynomial.aeval x H ≠ 0)
      (j : Fin mSec), MvPolynomial.aeval x ((Qsec j).denominator) ≠ 0 := by
    intro x hxH j
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    obtain ⟨i, rfl⟩ := eSec.surjective j
    simp only [hQsec, Equiv.symm_apply_apply]
    exact (hUQ2x _).2
  have hdenUsec : ∀ (x : Point (skewDim e)) (hxH : MvPolynomial.aeval x H ≠ 0)
      (j : Fin mSec), MvPolynomial.aeval x ((Usec j).denominator) ≠ 0 := by
    intro x hxH j
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    obtain ⟨i, rfl⟩ := eSec.surjective j
    simp only [hUsec, Equiv.symm_apply_apply]
    exact (hUQ2x _).1
  have hcovPrim2P1 : ∀ (x : Point (skewDim e)) (t : ℂ),
      x ∈ V.points → MvPolynomial.aeval x H ≠ 0 →
      (∀ l i j, (residualParameterPolynomial (normalPolynomial C (g first))
        (normalPolynomial C (g l)) a b i j).eval₂
        (MvPolynomial.aeval x).toRingHom t = 0) →
      (∀ i j l, (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).eval₂
        (MvPolynomial.aeval x).toRingHom t = 0) →
      P1F.eval x t = 0 := by
    intro x t hx hxH hres hfirst
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    apply (ParameterFraction.common_roots_of_gcd_identities
      Fprim P1F Qprim Uprim hprimQuot hbezPrim x hx t
      (fun j => hdenFprim x hxH j) hP1x
      (fun j => hdenQprim x hxH j) (fun j => hdenUprim x hxH j)).mpr
    intro j
    obtain ⟨i, rfl⟩ := ePrim.surjective j
    rw [hFprimEval x t i]
    cases i with
    | inl h =>
      obtain ⟨l, i, j⟩ := h
      exact hres l i j
    | inr h =>
      obtain ⟨i, j, l⟩ := h
      exact hfirst i j l
  have hS2toG : ∀ (x : Point (skewDim e)) (t : ℂ),
      x ∈ V.points → MvPolynomial.aeval x H ≠ 0 → P1F.eval x t = 0 →
      FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t = 0 := by
    intro x t hx hxH hP1root
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    have heq := ParameterFraction.eval_eq_of_value_eq (FG.mul FG) (P1F.mul S2F) hS2prod
      x hx t
      (by simpa only [ParameterFraction.mul, map_mul] using mul_ne_zero hFGx hFGx)
      (by simpa only [ParameterFraction.mul, map_mul] using mul_ne_zero hP1x hS2x)
    rw [ParameterFraction.eval_mul, ParameterFraction.eval_mul, hP1root, zero_mul] at heq
    have hFG0 : FG.eval x t = 0 := by
      by_contra hne
      exact (mul_ne_zero hne hne) heq
    have hnum : FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t
        / MvPolynomial.aeval x FG.denominator = 0 := hFG0
    exact (div_eq_zero_iff.mp hnum).resolve_right hFGx
  have hsecToF2 : ∀ (x : Point (skewDim e)) (t : ℂ),
      x ∈ V.points → MvPolynomial.aeval x H ≠ 0 →
      (∀ j : Fin mSec, (Fsec j).eval x t = 0) → F2.eval x t = 0 := by
    intro x t hx hxH hall
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero x hxH
    exact (ParameterFraction.common_roots_of_gcd_identities
      Fsec F2 Qsec Usec hsecQuot hbezSec x hx t
      (fun j => hdenFsec x hxH j) hF2x
      (fun j => hdenQsec x hxH j) (fun j => hdenUsec x hxH j)).mpr hall
  have hGdiv2 : G = P2 * Q2 none := by
    simpa only [secondPoly] using hP2quot none
  have hGprod : FG.value = F2.value * (Q2F none).value := by
    rw [hFGval, hF2val, (hQ2F none).1]
    exact hGdiv2
  have hR_FG : FG.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0 := by
    have hQnone : (Q2F none).denominator ∣ H := by
      have hprod : (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) ∣ H :=
        ⟨H0 * W a b * HG * HF2 * FG.denominator * F2.denominator * P1F.denominator *
          S1F.denominator * S2F.denominator *
          (∏ i : primaryIdx e c, ((U1F i).denominator * (Q1F i).denominator)), by dsimp [H]; ring⟩
      have hmem : ((U2F none).denominator * (Q2F none).denominator) ∣
          (∏ j : secondIdx e, ((U2F j).denominator * (Q2F j).denominator)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ none)
      have hQ : (Q2F none).denominator ∣ ((U2F none).denominator * (Q2F none).denominator) :=
        ⟨(U2F none).denominator, by ring⟩
      exact dvd_trans (dvd_trans hQ hmem) hprod
    have hrel := parameter_fraction_divisible_root_relation V F2 FG (Q2F none) H hH
      hF2dvd hFGdvd hQnone hGprod
    rw [hvb]
    exact hrel
  have hsmoothFG : ∀ Γ ∈ F, ∀ w ∈ rulingPoints Γ H,
      Γ.IsSmoothAt w ∧ V.IsSmoothAt (firstPoint w) ∧
      Γ.tangentSpace w =
        LinearMap.ker (TrackA.evaluatedJacobian
          (rootGraphEquations g FG.numerator δ Bf Af b) w).mulVecLin ∧
      (Γ.tangentSpace w).map (pointProjection e) =
        V.tangentSpace (firstPoint w) := by
    intro Γ hΓ w hw
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    obtain ⟨hwΓ, hwH⟩ := hw
    have hxV : firstPoint w ∈ V.points := hFcont _ hΓ _ hwΓ
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero _ hwH
    obtain ⟨hsm, htanV⟩ := hsmoothBase _ hΓ w ⟨hwΓ, hwH⟩
    have hgraphVb : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (Bf i)) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (Af i)) *
          v b := by
      intro i
      simpa [hvb] using hgraph i
    have hrootFG : FG.numerator.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom
        (secondPoint w b) = 0 := by
      have h := rootGraphVariety_root_condition V H q v Q FG.numerator b hR_FG w hwΓ
      simpa using h
    have hderivFG : (FG.numerator.map (MvPolynomial.aeval (firstPoint w)).toRingHom).derivative.eval
        (secondPoint w b) ≠ 0 := by
      have hgood := hFGgood (firstPoint w) hxV hHGx
      have hdeg : (FG.numerator.map (MvPolynomial.aeval (firstPoint w)).toRingHom).natDegree =
          G.natDegree := by
        have h1 := FG.specialized_degree (by rw [hFGval]; exact hGmonic) (by rw [hFGval]; exact hFGdeg)
          (firstPoint w) hxV hFGx
        simpa [hFGval] using h1
      have hrootEval : (FG.numerator.map (MvPolynomial.aeval (firstPoint w)).toRingHom).eval
          (secondPoint w b) = 0 := by
        simpa [Polynomial.eval_map] using hrootFG
      exact hgood.2.2.2 _ hrootEval
    have hsmth := rootGraphVariety_smooth_tangent (V := V) (hV := hV) (hcodim := hcodim)
      (H := H) (hH := hH) (q := q) (hq := hqmonic) (v := v) (Q := Q) (hQ := hQ)
      (g := g) (hg := fun i => (hg i).1) (R := FG.numerator) (δ := δ) (B := Bf) (A := Af) (b := b)
      (hR := hR_FG) (hgraph := hgraphVb) (w := w) (hw := hwΓ)
      (hsmooth := hsm) (htan := htanV) (hδ := hWx)
      (hderiv := by simpa [Polynomial.derivative_map, Polynomial.eval_map] using hderivFG)
    exact ⟨hsmth.1, hsm, hsmth.2.1, hsmth.2.2⟩
  have htan : ∀ Γ ∈ F, ∀ w ∈ rulingPoints Γ H, ∀ i l : Fin e,
      joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i l)) 0
        ∈ Γ.tangentSpace w := by
    intro Γ hΓ w hw i l
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    obtain ⟨hwΓ, hwH⟩ := hw
    have hxV : firstPoint w ∈ V.points := hFcont _ hΓ _ hwΓ
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero _ hwH
    obtain ⟨hsmW, hsmV, hkerV, hprojV⟩ := hsmoothFG _ hΓ w ⟨hwΓ, hwH⟩
    obtain ⟨hsmV2, htanEq⟩ := hsmoothBase _ hΓ w ⟨hwΓ, hwH⟩
    have hroot2 : F2.numerator.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom
        (secondPoint w b) = 0 := by
      have hRvb : F2.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
          (principalCoordinateMap V H).toRingHom) (v b) = 0 := hR
      have h := rootGraphVariety_root_condition V H q v Q F2.numerator b hRvb w hwΓ
      simpa using h
    have hF2eval0 : F2.eval (firstPoint w) (secondPoint w b) = 0 := by
      show F2.numerator.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b)
        / MvPolynomial.aeval (firstPoint w) F2.denominator = 0
      rw [hroot2, zero_div]
    obtain ⟨hres, hfirst, hFGnum, hsecond⟩ :=
      htanTransfer (firstPoint w) (secondPoint w b) hxV hwH hF2eval0
    have hpivot : MvPolynomial.aeval (firstPoint w) (W a b) ≠ 0 :=
      eval_nonzero_of_dvd _ H hHdvd _ hwH
    have hptgraph (m : Fin e) : MvPolynomial.aeval (firstPoint w) δ * secondPoint w m =
        MvPolynomial.aeval (firstPoint w) (Bf m) +
        MvPolynomial.aeval (firstPoint w) (Af m) * secondPoint w b :=
      rootGraphVariety_graph_coordinate V H q v Q δ (Bf m) (Af m) b m
        (by simpa [hvb] using hgraph m) w hwΓ
    have hvalgraph (m : Fin e) : MvPolynomial.aeval (firstPoint w) (W a b) * secondPoint w m =
        MvPolynomial.aeval (firstPoint w) (W m b) +
        MvPolynomial.aeval (firstPoint w) (W a m) * secondPoint w b :=
      hptgraph m
    have hugraph : secondPoint w = directionGraph
        (fun k l => MvPolynomial.aeval (firstPoint w) (W k l)) a b (secondPoint w b) :=
      directionGraph_of_cleared_equations _ a b hpivot _ hvalgraph
    have hconstraints (l : Fin c) : SkewChartConstraints
        (fun k m => MvPolynomial.aeval (firstPoint w) (normalPolynomial C (g l) k m))
        a (secondPoint w) := by
      rw [hugraph]
      apply (directionGraph_constraints_iff (K := ℂ) _ _ a b hpivot (secondPoint w b)).mpr
      intro k m
      have h := hres l k m
      rw [eval_residualParameterPolynomial] at h
      exact h
    have hkernel := normalized_kernel_tangent_of_constraints C V g (firstPoint w)
      htanEq a (secondPoint w) (hFnorm _ hΓ _ hwΓ) hconstraints i l
    have hgraphH : ∀ m : Fin e, MvPolynomial.aeval (firstPoint w) (W m b) +
        secondPoint w b * MvPolynomial.aeval (firstPoint w) (W a m) =
        MvPolynomial.aeval (firstPoint w) (W a b) * secondPoint w m := by
      intro m
      linear_combination -hvalgraph m
    exact horizontal_tangent_of_tests C V _ g W FG.numerator a b w hkerV htanEq hpivot
      hgraphH i l hkernel (fun m => hfirst i l m) (hsecond i l)
  have hlocFin : ∀ z : Point (skewDim e), z ∈ V.points →
      MvPolynomial.aeval z H ≠ 0 →
      ({d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points}.Finite ∧
        {d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points}.ncard ≤ 2) := by
    intro z hz hzH
    obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
      hHnonzero z hzH
    have hRz : FG.numerator.map (MvPolynomial.aeval z).toRingHom ≠ 0 :=
      FG.specialized_nonzero (by rw [hFGval]; exact hGmonic) z hz hFGx
    obtain ⟨hfin, hcard⟩ := rootGraphFamily_finite_fiber V H q v FG.numerator δ Bf Af b
      hR_FG (fun i => by simpa [hvb] using hgraph i) z hWx hRz
    refine ⟨hfin, ?_⟩
    have hdeg : (FG.numerator.map (MvPolynomial.aeval z).toRingHom).natDegree =
        G.natDegree := by
      have h1 := FG.specialized_degree (by rw [hFGval]; exact hGmonic) (by rw [hFGval]; exact hFGdeg)
        z hz hFGx
      simpa [hFGval] using h1
    calc {d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points}.ncard
        ≤ (FG.numerator.map (MvPolynomial.aeval z).toRingHom).natDegree := hcard
      _ = G.natDegree := hdeg
      _ ≤ 2 := hGdeg
  have hfinGamma : ∀ Γ ∈ F, ∀ z ∈ workingPoints V H,
      (directionFiber Γ z).Finite ∧ (directionFiber Γ z).ncard ≤ Broot := by
    intro Γ hΓ z hz
    obtain ⟨hzV, hzH⟩ := hz
    obtain ⟨hfin, hcard⟩ := hlocFin z hzV hzH
    have hsub : directionFiber Γ z
        ⊆ {d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points} := by
      intro d hd
      rw [AffineFamily.points_locus]
      exact Set.mem_biUnion hΓ hd
    refine ⟨hfin.subset hsub, ?_⟩
    calc (directionFiber Γ z).ncard ≤ _ := Set.ncard_le_ncard hsub hfin
      _ ≤ 2 := hcard
      _ ≤ Broot := hBroot2
  have hdomGamma : ∀ Γ ∈ F, ∀ z ∈ workingPoints V H, (directionFiber Γ z).Nonempty := by
    intro Γ hΓ z hz
    obtain ⟨d, hd⟩ := hFdom z hz Γ hΓ
    exact ⟨d, hd⟩
  have hprops : ∀ Γ ∈ F, IsRulingIncidence C V Γ H a 0 Broot := by
    intro Γ hΓ
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    exact rulingIncidence_of_horizontal_tangency C V _ H a 0 Broot hV
      (hFpure _ hΓ).1 hH
      (rootGraphVariety_section_nonzero V H hH q hqmonic v Q hQ)
      (by decide) (by omega)
      (by have h := hFdim _ hΓ; omega) (hFnorm _ hΓ) (hFcont _ hΓ)
      (fun z hz => hdomGamma _ hΓ z hz)
      (fun w hw => let t := hsmoothFG _ hΓ w hw; ⟨t.1, t.2.1, t.2.2.2⟩)
      (fun _ => hfinGamma _ hΓ)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (htan _ hΓ)
  obtain ⟨z0, hzv0, hzH0aeval⟩ := exists_principal_open_point V H hH
  have hzH0 : MvPolynomial.eval z0 H ≠ 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using hzH0aeval
  obtain ⟨hH0z0, hWz0, hHGz0, hHF2z0, hFGz0, hF2z0, hP1z0, hS1z0, hS2z0, hUQ1z0, hUQ2z0⟩ :=
    hHnonzero z0 hzH0aeval
  have hzH0eval : MvPolynomial.eval z0 H0 ≠ 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using hH0z0
  obtain ⟨hsmz0, htnz0⟩ := hreg z0 hzv0 hzH0eval
  have hRz0 : FG.numerator.map (MvPolynomial.aeval z0).toRingHom ≠ 0 :=
    FG.specialized_nonzero (by rw [hFGval]; exact hGmonic) z0 hzv0 hFGz0
  have hderiv0 : ∀ d : Point e, joinPoints z0 d ∈ (AffineFamily.locus F).points →
      FG.numerator.derivative.eval₂ (MvPolynomial.aeval z0).toRingHom (d b) ≠ 0 := by
    intro d hd
    rw [AffineFamily.points_locus] at hd
    obtain ⟨Γ, hΓ, hdΓ⟩ := (by simpa only [Set.mem_iUnion, exists_prop] using hd :
      ∃ Γ ∈ F, joinPoints z0 d ∈ Γ.points)
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    have hxfirst : firstPoint (joinPoints z0 d) = z0 := by ext i; simp [firstPoint, joinPoints]
    have hxsecond : secondPoint (joinPoints z0 d) = d := by ext i; simp [secondPoint, joinPoints]
    have hroot0 : FG.numerator.eval₂ (MvPolynomial.aeval z0).toRingHom (d b) = 0 := by
      have h := rootGraphVariety_root_condition V H q v Q FG.numerator b hR_FG
        (joinPoints z0 d) hdΓ
      rw [hxfirst, hxsecond] at h
      exact h
    have hgood := hFGgood z0 hzv0 hHGz0
    have hrootEval : (FG.numerator.map (MvPolynomial.aeval z0).toRingHom).eval (d b) = 0 := by
      simpa [Polynomial.eval_map] using hroot0
    have hder := hgood.2.2.2 _ hrootEval
    simpa [Polynomial.derivative_map, Polynomial.eval_map] using hder
  have hcard : F.card
      ≤ (FG.numerator.map (MvPolynomial.aeval z0).toRingHom).natDegree :=
    rootGraphFamily_card_le_degree V hV hcodim H hH q hqmonic v g (fun i => (hg i).1)
      FG.numerator δ Bf Af b hR_FG (fun i => by simpa [hvb] using hgraph i) z0 hzv0 hzH0
      hsmz0 htnz0 (eval_nonzero_of_dvd δ H hHdvd z0 hzH0aeval) hRz0 hderiv0
  have hdeg0 : (FG.numerator.map (MvPolynomial.aeval z0).toRingHom).natDegree ≤ 2 := by
    have h1 := FG.specialized_degree (by rw [hFGval]; exact hGmonic) (by rw [hFGval]; exact hFGdeg)
      z0 hzv0 hFGz0
    have h2 : (FG.numerator.map (MvPolynomial.aeval z0).toRingHom).natDegree = G.natDegree := by
      simpa [hFGval] using h1
    rw [h2]
    exact hGdeg
  have hle : F.card ≤ Broot := by
    calc F.card ≤ (FG.numerator.map (MvPolynomial.aeval z0).toRingHom).natDegree := hcard
      _ ≤ 2 := hdeg0
      _ ≤ Broot := hBroot2
  have hcoverage : ∀ p ∈ affineParameters e, firstPoint p.rep a ≠ 0 → evaluationFlat C p ⊆ V.points →
      evaluationFlat C p ⊆ (V.cut H).points ∨
        ∃ i : Fin F.card, p ∈ parameterImage C ((F.equivFin.symm i).val) H := by
    intro p hp ha hflat
    by_cases hcut : evaluationFlat C p ⊆ (V.cut H).points
    · exact Or.inl hcut
    · have hpoint : ∃ x ∈ evaluationFlat C p, MvPolynomial.aeval x H ≠ 0 := by
        by_contra hn
        push_neg at hn
        apply hcut
        intro x hx
        exact (point_mem_cut_iff V H x).mpr ⟨hflat hx, hn x hx⟩
      obtain ⟨x, hx, hxH⟩ := hpoint
      have hxV : x ∈ V.points := hflat hx
      obtain ⟨hH0x, hWx, hHGx, hHF2x, hFGx, hF2x, hP1x, hS1x, hS2x, hUQ1x, hUQ2x⟩ :=
        hHnonzero x hxH
      have hxHeval : MvPolynomial.eval x H ≠ 0 := by
        simpa only [MvPolynomial.aeval_eq_eval] using hxH
      let s := firstPoint p.rep a
      let u : Point e := s⁻¹ • firstPoint p.rep
      have hs : s ≠ 0 := ha
      have hua : u a = 1 := by change s⁻¹ * s = 1; exact inv_mul_cancel₀ hs
      have hu : u ≠ 0 := by
        intro h
        have he := congrFun h a
        rw [hua, Pi.zero_apply] at he
        exact one_ne_zero he
      have hscale : firstPoint p.rep = s • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
      have hwflat := contained_flat_normal_constraints C p V hflat x hx (g first) (hg first).1
        u a hua s hscale
      have hpivotW : MvPolynomial.aeval x (W a b) ≠ 0 :=
        eval_nonzero_of_dvd _ H hHdvd x hxH
      have hq0away : ∀ y ∈ evaluationFlat C p, MvPolynomial.aeval y H ≠ 0 →
          MvPolynomial.aeval y (FG.numerator.eval (MvPolynomial.C (u b))) = 0 := by
        intro y hy hyH
        have hyV : y ∈ V.points := hflat hy
        have hresy : ∀ l i j, (residualParameterPolynomial (normalPolynomial C (g first))
            (normalPolynomial C (g l)) a b i j).eval₂
            (MvPolynomial.aeval y).toRingHom (u b) = 0 :=
          fun l i j => contained_flat_residualParameterPolynomial C p V hflat (g first) (g l)
            (hg first).1 (hg l).1 y hy u a hua s hscale b i j
            (eval_nonzero_of_dvd _ H hHdvd y hyH)
        have hfirsty : ∀ i j l, (firstHorizontalTest C (normalPolynomial C (g first)) a b i j l).eval₂
            (MvPolynomial.aeval y).toRingHom (u b) = 0 :=
          fun i j l => contained_flat_firstHorizontalTest C p V hflat (g first) (hg first).1
            y hy u a hua s hscale b i j l
        have hP1y := hcovPrim2P1 y (u b) hyV hyH hresy hfirsty
        have hGy := hS2toG y (u b) hyV hyH hP1y
        rw [eval_parameterPolynomial]
        exact hGy
      have hGnumx : FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom (u b) = 0 := by
        have h := hq0away x hx hxH
        rw [eval_parameterPolynomial] at h
        exact h
      have hQext : ∀ y ∈ evaluationFlat C p, FG.numerator.eval₂
          (MvPolynomial.aeval y).toRingHom (u b) = 0 := by
        intro y hy
        have h := polynomial_zero_on_flat_open C p hp H
          (FG.numerator.eval (MvPolynomial.C (u b))) x hx hxH hq0away y hy
        rw [eval_parameterPolynomial] at h
        exact h
      have hsecondFlat : ∀ i j : Fin e, (secondHorizontalTest C W a b i j FG.numerator).eval₂
          (MvPolynomial.aeval x).toRingHom (u b) = 0 :=
        fun i j => contained_flat_secondHorizontalTest C p V hflat (g first) (hg first).1
          x hx u a hua s hscale b i j FG.numerator hQext
      have hFGe0x : FG.eval x (u b) = 0 := by
        show FG.numerator.eval₂ (MvPolynomial.aeval x).toRingHom (u b)
          / MvPolynomial.aeval x FG.denominator = 0
        rw [hGnumx]
        exact zero_div _
      have hall : ∀ j : Fin mSec, (Fsec j).eval x (u b) = 0 := by
        intro j
        obtain ⟨i, rfl⟩ := eSec.surjective j
        rw [hFsecEval x (u b) i]
        cases i with
        | none => exact hFGe0x
        | some h =>
          obtain ⟨i, j⟩ := h
          exact hsecondFlat i j
      have hF2ev0 : F2.eval x (u b) = 0 := hsecToF2 x (u b) hxV hxH hall
      have hF2num0 : F2.numerator.eval₂ (MvPolynomial.aeval x).toRingHom (u b) = 0 := by
        have hdiv : F2.numerator.eval₂ (MvPolynomial.aeval x).toRingHom (u b)
            / MvPolynomial.aeval x F2.denominator = 0 := hF2ev0
        exact (div_eq_zero_iff.mp hdiv).resolve_right hF2x
      have hqroot : q.eval₂ (principalCoordinatePoint V H x hxV hxHeval) (u b) = 0 := by
        have hloc := F2.localPolynomial_point H hF2dvd x hxV hxHeval
        have hnum0 : (F2.numerator.map (MvPolynomial.aeval x).toRingHom).eval (u b) = 0 := by
          rw [Polynomial.eval_map]
          exact hF2num0
        have h := congrArg (fun Q : Polynomial ℂ => Q.eval (u b)) hloc
        rw [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, hnum0,
          zero_mul] at h
        exact h
      obtain ⟨Γ, hΓ, hpt⟩ := rootGraphFamily_root_coverage V H q v x hxV hxHeval (u b) hqroot
      have hwflatW : SkewChartConstraints (fun k m => MvPolynomial.aeval x (W k m)) a u :=
        hwflat
      have hueqW : ∀ i, MvPolynomial.aeval x (W a b) * u i =
          MvPolynomial.aeval x (W i b) + MvPolynomial.aeval x (W a i) * u b := by
        intro i
        have h := hwflatW i b
        linear_combination -h
      have hdlift : ∀ i, MvPolynomial.aeval x δ *
          AdjoinRoot.liftAlgHom q (principalCoordinatePoint V H x hxV hxHeval) (u b) hqroot (v i) =
          MvPolynomial.aeval x (Bf i) + MvPolynomial.aeval x (Af i) * u b := by
        intro i
        have h := congrArg (AdjoinRoot.liftAlgHom q
          (principalCoordinatePoint V H x hxV hxHeval) (u b) hqroot) (hgraph i)
        simpa [AdjoinRoot.liftAlgHom_of, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_root,
          principalCoordinatePoint_map, map_mul, map_add] using h
      have hdliftW : ∀ i, MvPolynomial.aeval x (W a b) *
          AdjoinRoot.liftAlgHom q (principalCoordinatePoint V H x hxV hxHeval) (u b) hqroot (v i) =
          MvPolynomial.aeval x (W i b) + MvPolynomial.aeval x (W a i) * u b :=
        fun i => hdlift i
      have huv : u = fun i => AdjoinRoot.liftAlgHom q
          (principalCoordinatePoint V H x hxV hxHeval) (u b) hqroot (v i) := by
        funext i
        apply mul_left_cancel₀ hpivotW
        rw [hueqW i, hdliftW i]
      have hptu : joinPoints x u ∈ Γ.points := by
        rw [huv]
        exact hpt
      have hvec : graphVector C x (firstPoint p.rep) = p.rep := by
        change joinPoints (firstPoint p.rep) (pointOfCovector ((C.decode x).val (firstPoint p.rep))) = p.rep
        rw [show (C.decode x).val (firstPoint p.rep) = covectorOfPoint (secondPoint p.rep) from hx,
          point_covector_inverse, joinPoints_eta]
      have hvecu : s⁻¹ • p.rep = graphVector C x u := by
        rw [← hvec]
        change s⁻¹ • joinPoints (firstPoint p.rep) (pointOfCovector ((C.decode x).val (firstPoint p.rep))) =
          joinPoints u (pointOfCovector ((C.decode x).val u))
        dsimp [u]
        rw [map_smul, pointOfCovector_smul, joinPoints_smul]
      have hparam : graphParameter C x u hu = p := by
        rw [← p.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨s⁻¹, hvecu⟩
      refine Or.inr ⟨F.equivFin ⟨Γ, hΓ⟩, x, u, ?_, hu, hparam⟩
      simp only [Equiv.symm_apply_apply]
      refine ⟨hptu, ?_⟩
      have hpx : firstPoint (joinPoints x u) = x := by ext i; simp [firstPoint, joinPoints]
      rw [hpx]
      exact hxH
  refine ⟨H, hH, hHdeg, F.card, hle,
    fun i => ((F.equivFin.symm i).val), fun _ => 0,
    fun i => hprops _ (F.equivFin.symm i).property, hcoverage⟩
end
end DistinctDistances.TrackB.MBRec
end
