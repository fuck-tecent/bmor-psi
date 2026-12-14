import Mathlib
import Conjectures.Erdos.P1083.Part068

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.RulingTangentSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
theorem normalized_coordinate_tangent {n : ℕ} (X : AffineVariety n)
    (a : Fin n) (c : ℂ) (hnorm : ∀ x ∈ X.points, x a = c)
    (x : Point n) (hx : x ∈ X.points) (u : Point n) (hu : u ∈ X.tangentSpace x) :
    u a = 0 := by
  let f : Poly n := MvPolynomial.X a - MvPolynomial.C c
  have hf : f ∈ X.ideal := by
    rw [← X.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro y hy
    simp only [f, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, hnorm y hy, sub_self]
  have hu_ker : u ∈ LinearMap.ker (differential f x) := by
    have htan : X.tangentSpace x ≤ LinearMap.ker (differential f x) :=
      iInf_le (fun (g : X.ideal) => LinearMap.ker (differential g.val x)) ⟨f, hf⟩
    exact htan hu
  have hdiff : differential f x u = 0 := hu_ker
  rw [bflat_differential_X_sub_C_apply] at hdiff
  exact hdiff
theorem rationalDifferential_one {n m : ℕ} (F : Fin m → Poly n) (x : Point n) :
    TrackD.rationalDifferential F 1 x = LinearMap.pi (fun i => differential (F i) x) := by
  have hdiff1 : differential (1 : Poly n) x = 0 := by
    have hC1 : (1 : Poly n) = MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
    rw [hC1]
    exact bflat_differential_C 1 x
  apply LinearMap.ext
  intro u
  ext i
  simp only [TrackD.rationalDifferential, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_one, inv_one, one_smul, hdiff1,
    LinearMap.zero_apply, smul_zero, sub_zero]
theorem ruling_base_polynomial_not_mem {e j N : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (R : IsRulingIncidence C V Γ H a j N)
    (g : Poly (skewDim e)) (hg : g ∉ V.ideal) :
    rulingOpenPolynomial g ∉ Γ.ideal := by
  intro hΓ
  have hvan : ∀ w ∈ Γ.points, MvPolynomial.aeval w (rulingOpenPolynomial g) = 0 := by
    rw [← Γ.vanishingIdeal_points] at hΓ
    exact fun w hw => MvPolynomial.mem_vanishingIdeal_iff.mp hΓ w hw
  have hvan_first : ∀ w ∈ Γ.points, MvPolynomial.aeval (firstPoint w) g = 0 := by
    intro w hw
    have h := hvan w hw
    rw [eval_rulingOpenPolynomial] at h
    exact h
  have hvan_work : ∀ z ∈ workingPoints V H, MvPolynomial.aeval z g = 0 := by
    intro z hz
    obtain ⟨v, hv⟩ := R.dominant z hz
    have hw : joinPoints z v ∈ Γ.points := hv
    have hfirst : firstPoint (joinPoints z v) = z := by
      ext i; simp [firstPoint, joinPoints]
    have h := hvan_first (joinPoints z v) hw
    rwa [hfirst] at h
  have hHg_van : ∀ z ∈ V.points, MvPolynomial.aeval z (H * g) = 0 := by
    intro z hz
    by_cases hHz : MvPolynomial.aeval z H = 0
    · rw [map_mul, hHz, zero_mul]
    · have hwork : z ∈ workingPoints V H := ⟨hz, hHz⟩
      rw [map_mul, hvan_work z hwork, mul_zero]
  have hHg_ideal : H * g ∈ V.ideal := by
    rw [← V.vanishingIdeal_points]
    exact MvPolynomial.mem_vanishingIdeal_iff.mpr hHg_van
  have hprime : V.ideal.IsPrime := R.variety_irreducible
  cases hprime.mem_or_mem hHg_ideal with
  | inl hH => exact R.nonzero_section hH
  | inr hg_mem => exact hg hg_mem
theorem normalized_graph_parameter_direction {e : ℕ} (C : SkewCoordinates e)
    (a : Fin e) (z z' : Point (skewDim e)) (v v' : Point e)
    (hv : v ≠ 0) (hv' : v' ≠ 0) (hva : v a = 1) (hva' : v' a = 1)
    (hp : graphParameter C z v hv = graphParameter C z' v' hv') :
    v = v' := by
  unfold graphParameter at hp
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hp
  have hfirst : firstPoint (graphVector C z v) = v := by
    ext i
    simp [firstPoint, graphVector, joinPoints]
  have hfirst' : firstPoint (graphVector C z' v') = v' := by
    ext i
    simp [firstPoint, graphVector, joinPoints]
  have hsmul : firstPoint (c • graphVector C z' v') =
      c • firstPoint (graphVector C z' v') := by
    ext i
    simp [firstPoint, Pi.smul_apply]
  have hv_eq : c • v' = v := by
    have h := congrArg firstPoint hc
    rw [hsmul, hfirst', hfirst] at h
    exact h
  have hc1 : c = 1 := by
    have h := congrFun hv_eq a
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hva, hva'] at h
    simpa using h
  subst hc1
  simpa using hv_eq.symm
theorem evaluationFlat_graphParameter_iff {e : ℕ} (C : SkewCoordinates e)
    (z z0 : Point (skewDim e)) (v : Point e) (hv : v ≠ 0) :
    z0 ∈ evaluationFlat C (graphParameter C z v hv) ↔
      (C.decode z0).val v = (C.decode z).val v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (graphVector C z v)
    (graphVector_ne_zero C z v hv)
  have hfirst : firstPoint (graphParameter C z v hv).rep = (a : ℂ) • v := by
    rw [graphParameter, ← ha, Units.smul_def]
    funext i
    simp [firstPoint, graphVector, joinPoints, Pi.smul_apply]
  have hsecond : secondPoint (graphParameter C z v hv).rep =
      (a : ℂ) • pointOfCovector ((C.decode z).val v) := by
    rw [graphParameter, ← ha, Units.smul_def]
    funext i
    simp only [secondPoint, graphVector, joinPoints, Pi.smul_apply, smul_eq_mul,
      Fin.addCases_right]
  change (C.decode z0).val (firstPoint (graphParameter C z v hv).rep) =
    covectorOfPoint (secondPoint (graphParameter C z v hv).rep) ↔ _
  rw [hfirst, hsecond]
  have hcov : covectorOfPoint ((a : ℂ) • pointOfCovector ((C.decode z).val v)) =
      (a : ℂ) • (C.decode z).val v := by
    rw [← pointOfCovector_smul, covector_point_inverse]
  have hlin : (C.decode z0).val ((a : ℂ) • v) = (a : ℂ) • (C.decode z0).val v := by
    simp
  rw [hcov, hlin]
  constructor
  · intro h
    have h' := congrArg (a⁻¹ • ·) h
    simpa [Units.smul_def, smul_smul] using h'
  · intro h
    rw [h]
theorem ruling_normalized_flat_fiber {e j N : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (R : IsRulingIncidence C V Γ H a j N)
    (z : Point (skewDim e)) (v : Point e) (hw : joinPoints z v ∈ rulingPoints Γ H)
    (hv : v ≠ 0) (z' : Point (skewDim e))
    (hflat : z' ∈ evaluationFlat C (graphParameter C z v hv))
    (hH : MvPolynomial.aeval z' H ≠ 0) :
    joinPoints z' v ∈ rulingPoints Γ H := by
  have hz'V : z' ∈ V.points := by
    have hsub := R.actual_flats z v hw hv
    exact hsub hflat
  have hwork' : z' ∈ workingPoints V H := ⟨hz'V, hH⟩
  let p := graphParameter C z v hv
  have hp_mem : p ∈ parameterImage C Γ H := ⟨z, v, hw, hv, rfl⟩
  have hfiber := (R.full_parameter_fibers p hp_mem z' hwork').mp hflat
  obtain ⟨v', hw', hv', hp'⟩ := hfiber
  have hna : v a = 1 := by
    have h := R.normalized (joinPoints z v) hw.1
    have hsec : secondPoint (joinPoints z v) = v := by
      ext i; simp [secondPoint, joinPoints]
    rwa [hsec] at h
  have hna' : v' a = 1 := by
    have h := R.normalized (joinPoints z' v') hw'.1
    have hsec : secondPoint (joinPoints z' v') = v' := by
      ext i; simp [secondPoint, joinPoints]
    rwa [hsec] at h
  have hvv' : v = v' := by
    apply normalized_graph_parameter_direction C a z z' v v' hv hv' hna hna'
    exact hp'.symm
  subst hvv'
  exact hw'
theorem ruling_evaluation_kernel_tangent {e j N : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (R : IsRulingIncidence C V Γ H a j N)
    (z : Point (skewDim e)) (v : Point e) (hw : joinPoints z v ∈ rulingPoints Γ H)
    (hv : v ≠ 0) (dz : Point (skewDim e)) (hker : (C.decode dz).val v = 0) :
    dz ∈ V.tangentSpace z := by
  apply line_direction_mem_tangent V z dz
  intro t
  have hsub := R.actual_flats z v hw hv
  apply hsub
  rw [evaluationFlat_graphParameter_iff]
  have hlin : (C.decode (z + t • dz)).val v = (C.decode z).val v + t • (C.decode dz).val v := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul]
  rw [hlin, hker, smul_zero, add_zero]
theorem bflat_sec_sub_mem {e : ℕ} (v : Point e) (x : Point e) :
    directionQuotientSection v ((Submodule.span ℂ {v}).mkQ x) - x ∈
      Submodule.span ℂ {v} := by
  let S := Submodule.span ℂ {v}
  have hq : S.mkQ (directionQuotientSection v (S.mkQ x) - x) = 0 := by
    rw [map_sub]
    have h := congrArg (fun L : Point e ⧸ S →ₗ[ℂ] Point e ⧸ S => L (S.mkQ x))
      (directionQuotientSection_rightInverse v)
    apply sub_eq_zero.mpr
    simpa only [S, LinearMap.comp_apply, LinearMap.id_apply] using h
  have hk : directionQuotientSection v (S.mkQ x) - x ∈ LinearMap.ker S.mkQ :=
    LinearMap.mem_ker.mpr hq
  simpa only [Submodule.ker_mkQ] using hk
theorem bflat_ker_vanish_left {e : ℕ} (D : LinearMap.BilinForm ℂ (Point e))
    (v : Point e) (h0 : D v = 0) (s : Point e)
    (hs : s ∈ Submodule.span ℂ {v}) (y : Point e) : D s y = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
  simp only [map_smul, LinearMap.smul_apply, h0, LinearMap.zero_apply, smul_zero]
theorem bflat_ker_vanish_right {e : ℕ} (D : LinearMap.BilinForm ℂ (Point e))
    (hD : D.IsAlt) (v : Point e) (h0 : D v = 0) (y s : Point e)
    (hs : s ∈ Submodule.span ℂ {v}) : D y s = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have f1 : D (t • v) y = 0 := by
    simp only [map_smul, LinearMap.smul_apply, h0, LinearMap.zero_apply, smul_zero]
  have hneg : D y (t • v) = - D (t • v) y := (hD.neg_eq _ _).symm
  rw [hneg, f1, neg_zero]
theorem bflat_bilin_shift {e : ℕ} (D : LinearMap.BilinForm ℂ (Point e))
    (hD : D.IsAlt) (v : Point e) (h0 : D v = 0)
    (x s1 w s2 : Point e) (hs1 : s1 ∈ Submodule.span ℂ {v})
    (hs2 : s2 ∈ Submodule.span ℂ {v}) :
    D (x + s1) (w + s2) = D x w := by
  have r1 : D (x + s1) = D x + D s1 := map_add _ _ _
  have r2a : (D x) (w + s2) = D x w + D x s2 := map_add _ _ _
  have r2b : (D s1) (w + s2) = D s1 w + D s1 s2 := map_add _ _ _
  have z1 : D x s2 = 0 := bflat_ker_vanish_right _ hD _ h0 _ _ hs2
  have z2 : D s1 w = 0 := bflat_ker_vanish_left _ _ h0 _ hs1 _
  have z3 : D s1 s2 = 0 := bflat_ker_vanish_left _ _ h0 _ hs1 _
  calc D (x + s1) (w + s2) = (D x + D s1) (w + s2) := by rw [r1]
    _ = D x (w + s2) + D s1 (w + s2) := LinearMap.add_apply _ _ _
    _ = (D x w + D x s2) + (D s1 w + D s1 s2) := by rw [r2a, r2b]
    _ = D x w := by rw [z1, z2, z3]; simp
def bflat_ker_restrict {e : ℕ} (v : Point e) :
    LinearMap.ker (alternatingEvaluation (U := Point e) v) →ₗ[ℂ]
      alternatingForms (U := Point e ⧸ Submodule.span ℂ {v}) where
  toFun k :=
    ⟨k.1.1.comp (directionQuotientSection v) (directionQuotientSection v), fun q => by
      rw [LinearMap.BilinForm.comp_apply]
      exact k.1.2 _⟩
  map_add' a b := by
    apply Subtype.ext
    show (a.1.1 + b.1.1).comp (directionQuotientSection v)
        (directionQuotientSection v) =
      (a.1.1.comp (directionQuotientSection v) (directionQuotientSection v)) +
        (b.1.1.comp (directionQuotientSection v) (directionQuotientSection v))
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.add_apply]
  map_smul' a b := by
    apply Subtype.ext
    show (a • b.1.1).comp (directionQuotientSection v)
        (directionQuotientSection v) =
      a • (b.1.1.comp (directionQuotientSection v) (directionQuotientSection v))
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, smul_eq_mul]
theorem bflat_ker_restrict_apply {e : ℕ} (v : Point e)
    (k : LinearMap.ker (alternatingEvaluation (U := Point e) v))
    (a b : Point e ⧸ Submodule.span ℂ {v}) :
    (bflat_ker_restrict v k).1 a b =
      k.1.1 (directionQuotientSection v a) (directionQuotientSection v b) := rfl
theorem bflat_restrict_agree {e : ℕ} (v : Point e)
    (k : LinearMap.ker (alternatingEvaluation (U := Point e) v))
    (x w : Point e) :
    k.1.1 x w = (bflat_ker_restrict v k).1
      ((Submodule.span ℂ {v}).mkQ x) ((Submodule.span ℂ {v}).mkQ w) := by
  rw [bflat_ker_restrict_apply]
  have hm1 := bflat_sec_sub_mem v x
  have hm2 := bflat_sec_sub_mem v w
  have h0 : k.1.1 v = 0 := LinearMap.mem_ker.mp k.2
  have e1 : directionQuotientSection v ((Submodule.span ℂ {v}).mkQ x) =
      x + (directionQuotientSection v ((Submodule.span ℂ {v}).mkQ x) - x) := by abel
  have e2 : directionQuotientSection v ((Submodule.span ℂ {v}).mkQ w) =
      w + (directionQuotientSection v ((Submodule.span ℂ {v}).mkQ w) - w) := by abel
  rw [e1, e2]
  exact (bflat_bilin_shift _ k.1.2 _ h0 _ _ _ _ hm1 hm2).symm
theorem bflat_restrict_surjective {e : ℕ} (v : Point e) :
    Function.Surjective (bflat_ker_restrict (e := e) v) := by
  intro Q0
  have hmv : (Submodule.span ℂ {v}).mkQ v = 0 := by
    have hmem : (Submodule.span ℂ {v}).mkQ v ∈
        Submodule.map (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}) :=
      Submodule.mem_map.mpr ⟨v, Submodule.mem_span_singleton_self v, rfl⟩
    rw [Submodule.mkQ_map_self] at hmem
    simpa using hmem
  have halt : (Q0.1.comp (Submodule.span ℂ {v}).mkQ
      (Submodule.span ℂ {v}).mkQ).IsAlt := by
    intro q
    rw [LinearMap.BilinForm.comp_apply]
    exact Q0.2 _
  have hker0 : alternatingEvaluation (U := Point e) v
      ⟨Q0.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ, halt⟩ = 0 := by
    apply LinearMap.ext
    intro y
    show (Q0.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ) v y = 0
    rw [LinearMap.BilinForm.comp_apply, hmv]
    simp
  refine ⟨⟨⟨Q0.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ, halt⟩,
    hker0⟩, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro q1
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q1
  apply LinearMap.ext
  intro q2
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q2
  have hsec : ∀ q : Point e ⧸ Submodule.span ℂ {v},
      (Submodule.span ℂ {v}).mkQ (directionQuotientSection v q) = q := by
    intro q
    have h := congrArg (fun L : (Point e ⧸ Submodule.span ℂ {v}) →ₗ[ℂ]
        Point e ⧸ Submodule.span ℂ {v} => L q)
      (directionQuotientSection_rightInverse v)
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  show ((Q0.1.comp (Submodule.span ℂ {v}).mkQ (Submodule.span ℂ {v}).mkQ).comp
    (directionQuotientSection v) (directionQuotientSection v)) _ _ = Q0.1 _ _
  simp only [LinearMap.BilinForm.comp_apply, hsec]
theorem alternating_kernel_quotient_coordinates {e : ℕ} (v : Point e) (hv : v ≠ 0) :
    ∃ ψ : Point (flatDim e) ≃ₗ[ℂ] LinearMap.ker (alternatingEvaluation v),
      ∃ φ : Point (flatDim e) →ₗ[ℂ] alternatingForms (U := Point e ⧸ Submodule.span ℂ {v}),
        Function.Surjective φ ∧ ∀ t : Point (flatDim e), ∀ x w : Point e,
          (ψ t).val.val x w = (φ t).val ((Submodule.span ℂ {v}).mkQ x)
            ((Submodule.span ℂ {v}).mkQ w) := by
  have hPe : Module.finrank ℂ (Point e) = e := Module.finrank_fin_fun ℂ
  have hker : Module.finrank ℂ
      ↥(LinearMap.ker (alternatingEvaluation (U := Point e) v)) = flatDim e := by
    rw [alternatingEvaluation_kernel_finrank v hv, hPe]
    rfl
  have hdom : Module.finrank ℂ (Point (flatDim e)) = flatDim e :=
    Module.finrank_fin_fun ℂ
  letI : AddCommGroup ↥(alternatingForms (U := Point e)) := inferInstance
  letI : AddCommGroup ↥(LinearMap.ker (alternatingEvaluation (U := Point e) v)) :=
    inferInstance
  let ψ : Point (flatDim e) ≃ₗ[ℂ]
      ↥(LinearMap.ker (alternatingEvaluation (U := Point e) v)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdom, hker])
  let φ : Point (flatDim e) →ₗ[ℂ]
      alternatingForms (U := Point e ⧸ Submodule.span ℂ {v}) :=
    (bflat_ker_restrict v).comp ψ.toLinearMap
  refine ⟨ψ, φ, ?_, ?_⟩
  · intro Q
    obtain ⟨k, hk⟩ := bflat_restrict_surjective v Q
    obtain ⟨t, rfl⟩ := ψ.surjective k
    exact ⟨t, hk⟩
  · intro t x w
    exact bflat_restrict_agree v (ψ t) x w
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.RulingGoodOpen
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
theorem polynomial_projective_image_closure_independent {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g h : Poly n)
    (hg : g ∉ X.ideal) (hh : h ∉ X.ideal) (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, (fun i => MvPolynomial.aeval x (F i)) ≠ 0) :
    ProjectiveVariety.closure (polynomialProjectiveImage X g F) =
      ProjectiveVariety.closure (polynomialProjectiveImage X h F) := by
  have transfer (g h : Poly n) (hg : g ∉ X.ideal) :
      (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal ≤
        (ProjectiveVariety.closure (polynomialProjectiveImage X h F)).ideal := by
    intro f hf
    rintro w ⟨hw, hp⟩
    obtain ⟨x, hx, _, hFx, he⟩ := hp
    let v : Point m := fun i => MvPolynomial.aeval x (F i)
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ w v hw hFx).mp he.symm
    have ht0 : t ≠ 0 := by
      intro htzero
      rw [htzero, zero_smul] at ht
      exact hw ht.symm
    let Q : Poly n := MvPolynomial.aeval (fun i => MvPolynomial.C t * F i) f
    have heval (z : Point n) : MvPolynomial.aeval z Q =
        MvPolynomial.aeval (t • (fun i => MvPolynomial.aeval z (F i))) f := by
      dsimp only [Q]
      rw [MvPolynomial.comp_aeval_apply]
      apply congrArg (fun w : Point m => MvPolynomial.aeval w f)
      funext i
      simp
    have hQ : Q ∈ X.ideal := by
      apply principal_open_vanishing X hX g Q hg
      intro z hz hzg
      rw [heval]
      let v' : Point m := fun i => MvPolynomial.aeval z (F i)
      have hv' : v' ≠ 0 := hF z hz
      have htv' : t • v' ≠ 0 := smul_ne_zero ht0 hv'
      have hproj : Projectivization.mk ℂ (t • v') htv' = Projectivization.mk ℂ v' hv' :=
        (Projectivization.mk_eq_mk_iff' ℂ (t • v') v' htv' hv').mpr ⟨t, rfl⟩
      have hp' : Projectivization.mk ℂ v' hv' ∈ polynomialProjectiveImage X g F :=
        ⟨z, hz, hzg, hv', rfl⟩
      exact hf (t • v') ⟨htv', hproj.symm ▸ hp'⟩
    have hz := hx Q hQ
    rw [heval] at hz
    simpa only [← ht] using hz
  apply ProjectiveVariety.ext
  exact le_antisymm (transfer g h hg) (transfer h g hh)
theorem ruling_good_source_open {e j N : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (R : IsRulingIncidence C V Γ H a j N)
    (hj : j = 1)
    (hWdim : (TrackD.rationalImage Γ (rulingGraphPolynomials C) 1).dimension = e - 1) :
    ∃ g : Poly (skewDim e + e), g ∉ Γ.ideal ∧
      ∀ w ∈ Γ.points, MvPolynomial.aeval w g ≠ 0 →
        w ∈ rulingPoints Γ H ∧
        (Γ.tangentSpace w).map (rulingGraphDifferential C w) =
          (TrackD.rationalImage Γ (rulingGraphPolynomials C) 1).tangentSpace
            (graphVector C (firstPoint w) (secondPoint w)) ∧
        Module.finrank ℂ
          ((TrackD.rationalImage Γ (rulingGraphPolynomials C) 1).tangentSpace
            (graphVector C (firstPoint w) (secondPoint w))) = e - 1 ∧
        Module.finrank ℂ (V.tangentSpace (firstPoint w)) + 1 = skewDim e := by
  have h1 : (1 : Poly (skewDim e + e)) ∉ Γ.ideal :=
    Γ.ideal.ne_top_iff_one.mp R.incidence_irreducible.ne_top
  obtain ⟨_, gF, ⟨wF, hwF, hgF⟩, hF⟩ := TrackD.request_rational_image_generic_tangent
    Γ R.incidence_irreducible (rulingGraphPolynomials C) 1 h1
  obtain ⟨gV, ⟨zV, hzV, hgV⟩, hV⟩ := TrackD.general_tangent_finrank V R.variety_irreducible
  have hgFi : gF ∉ Γ.ideal := by intro hf; exact hgF (hwF _ hf)
  have hgVi : gV ∉ V.ideal := by intro hf; exact hgV (hzV _ hf)
  let g := (rulingOpenPolynomial H * gF) * rulingOpenPolynomial gV
  have hg : g ∉ Γ.ideal := by
    intro hmem
    rcases R.incidence_irreducible.mem_or_mem hmem with hmem | hmem
    · rcases R.incidence_irreducible.mem_or_mem hmem with hH | hF
      · exact rulingOpenPolynomial_not_mem C V Γ H a R hH
      · exact hgFi hF
    · exact ruling_base_polynomial_not_mem C V Γ H a R gV hgVi hmem
  refine ⟨g, hg, ?_⟩
  intro w hw hgw
  have hparts : (MvPolynomial.aeval w (rulingOpenPolynomial H) ≠ 0 ∧
      MvPolynomial.aeval w gF ≠ 0) ∧ MvPolynomial.aeval w (rulingOpenPolynomial gV) ≠ 0 := by
    simpa only [g, map_mul, mul_ne_zero_iff] using hgw
  have hwH : MvPolynomial.aeval (firstPoint w) H ≠ 0 := by
    simpa only [eval_rulingOpenPolynomial] using hparts.1.1
  have hwpV : MvPolynomial.aeval (firstPoint w) gV ≠ 0 := by
    simpa only [eval_rulingOpenPolynomial] using hparts.2
  have hgeneric := hF w hw hparts.1.2
  dsimp only at hgeneric
  have hrational : TrackD.rationalPoint (rulingGraphPolynomials C) 1 w =
      graphVector C (firstPoint w) (secondPoint w) := by
    funext i
    simp only [TrackD.rationalPoint, map_one, div_one]
    exact congrFun (eval_rulingGraphPolynomials C w) i
  rw [hrational, rationalDifferential_one] at hgeneric
  have hbase := hV (firstPoint w) (R.point_containment w hw) hwpV
  refine ⟨⟨hw, hwH⟩, hgeneric.2.1, hgeneric.2.2.trans hWdim, ?_⟩
  rw [hbase]
  exact R.codimension_one hj
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.MBRecAux
noncomputable section
namespace DistinctDistances.TrackB.MBRec
noncomputable section
open scoped BigOperators Classical
local instance ddLocal894x1926z0part2 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem localPolynomial_root_relation {n D : ℕ} {V : AffineVariety n}
    (F : ParameterFraction V D) (H : Poly n) (hden : F.denominator ∣ H) :
    F.numerator.eval₂ ((algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot (F.localPolynomial H))).comp (principalCoordinateMap V H).toRingHom)
        (AdjoinRoot.root (F.localPolynomial H)) = 0 := by
  have hunit := principalCoordinateMap_isUnit_of_dvd V H F.denominator hden
  have hroot := AdjoinRoot.eval₂_root (F.localPolynomial H)
  rw [← AdjoinRoot.algebraMap_eq, ParameterFraction.localPolynomial, Polynomial.eval₂_mul,
    Polynomial.eval₂_map, Polynomial.eval₂_C] at hroot
  exact (IsUnit.mul_left_eq_zero
    (hunit.ringInverse.map (algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot (F.localPolynomial H))))).mp hroot
def affineRootDirection {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (B A : Fin e → Poly n) : Fin e → AdjoinRoot q :=
  fun i => algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
      (principalCoordinateMap V H (B i) * Ring.inverse (principalCoordinateMap V H δ)) +
    algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
      (principalCoordinateMap V H (A i) * Ring.inverse (principalCoordinateMap V H δ)) * AdjoinRoot.root q
theorem affineRootDirection_cleared {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (hδ : δ ∣ H) (q : Polynomial (PrincipalCoordinateRing V H)) (B A : Fin e → Poly n) (i : Fin e) :
    algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H δ) *
      affineRootDirection V H δ q B A i =
    algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (B i)) +
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (A i)) *
        AdjoinRoot.root q := by
  have hunit := principalCoordinateMap_isUnit_of_dvd V H δ hδ
  have hcancel : algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
      (principalCoordinateMap V H δ) * algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (Ring.inverse (principalCoordinateMap V H δ)) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hunit, map_one]
  dsimp only [affineRootDirection]
  simp only [map_mul]
  calc
    _ = algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (B i)) *
          (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H δ) *
            algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (Ring.inverse (principalCoordinateMap V H δ))) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (A i)) *
          (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H δ) *
            algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (Ring.inverse (principalCoordinateMap V H δ))) *
          AdjoinRoot.root q := by ring
    _ = _ := by rw [hcancel]; ring
theorem affineRootDirection_root_coordinate {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (hδ : δ ∣ H) (q : Polynomial (PrincipalCoordinateRing V H)) (B A : Fin e → Poly n)
    (b : Fin e) (hB : B b = 0) (hA : A b = δ) :
    affineRootDirection V H δ q B A b = AdjoinRoot.root q := by
  have hunit := principalCoordinateMap_isUnit_of_dvd V H δ hδ
  simp only [affineRootDirection, hB, hA, map_zero, zero_mul, zero_add,
    Ring.mul_inverse_cancel _ hunit, map_one, one_mul]
theorem affineRootDirection_normalized {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (hδ : δ ∣ H) (q : Polynomial (PrincipalCoordinateRing V H)) (B A : Fin e → Poly n)
    (a : Fin e) (hB : B a = δ) (hA : A a = 0) : affineRootDirection V H δ q B A a = 1 := by
  have hunit := principalCoordinateMap_isUnit_of_dvd V H δ hδ
  simp only [affineRootDirection, hB, hA, map_zero, zero_mul, add_zero,
    Ring.mul_inverse_cancel _ hunit, map_one]
def basePointProjection (n e : ℕ) : Point (n + e) →ₗ[ℂ] Point n where
  toFun := firstPoint
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
theorem differential_base_rename {n e : ℕ} (f : Poly n) (w d : Point (n + e)) :
    differential (MvPolynomial.rename (Fin.castAdd e) f) w d =
      differential f (firstPoint w) (firstPoint d) := by
  have hline : polynomialLine w d (MvPolynomial.rename (Fin.castAdd e) f) =
      polynomialLine (firstPoint w) (firstPoint d) f := by
    have hhom : (polynomialLine w d).comp (MvPolynomial.rename (Fin.castAdd e)) =
        polynomialLine (firstPoint w) (firstPoint d) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polynomialLine,
        MvPolynomial.aeval_X]
      rfl
    exact DFunLike.congr_fun hhom f
  rw [← polynomialLine_derivative_zero, hline, polynomialLine_derivative_zero]
theorem differential_add_apply {n : ℕ} (f g : Poly n) (x d : Point n) :
    differential (f + g) x d = differential f x d + differential g x d := by
  simp [differential_apply_sum, map_add, add_mul, Finset.sum_add_distrib]
theorem differential_sub_apply {n : ℕ} (f g : Poly n) (x d : Point n) :
    differential (f - g) x d = differential f x d - differential g x d := by
  simp [differential_apply_sum, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem differential_graphEquation_vertical {n e : ℕ} (δ B A : Poly n)
    (b i : Fin e) (w d : Point (n + e)) (hd : firstPoint d = 0) :
    differential (graphEquationPolynomial δ B A b i) w d =
      MvPolynomial.aeval (firstPoint w) δ * secondPoint d i -
        MvPolynomial.aeval (firstPoint w) A * secondPoint d b := by
  simp only [graphEquationPolynomial, differential_sub_apply, differential_mul_apply,
    differential_base_rename, hd, map_zero, mul_zero, add_zero, differential_X_apply,
    MvPolynomial.aeval_rename]
  change MvPolynomial.aeval (firstPoint w) δ * secondPoint d i - 0 -
    MvPolynomial.aeval (firstPoint w) A * secondPoint d b = _
  ring
theorem differential_rootEquation_vertical {n e : ℕ} (R : Polynomial (Poly n))
    (b : Fin e) (w d : Point (n + e)) (hd : firstPoint d = 0) :
    differential (rootEquationPolynomial R b) w d =
      R.derivative.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) *
        secondPoint d b := by
  induction R using Polynomial.induction_on with
  | C f =>
    simp only [rootEquationPolynomial, Polynomial.eval₂_C,
      Polynomial.derivative_C, Polynomial.eval₂_zero, zero_mul]
    change differential (MvPolynomial.rename (Fin.castAdd e) f) w d = 0
    rw [differential_base_rename, hd, map_zero]
  | add R S hR hS =>
    simp only [rootEquationPolynomial, Polynomial.eval₂_add] at *
    rw [differential_add_apply, hR, hS, Polynomial.derivative_add,
      Polynomial.eval₂_add, add_mul]
  | monomial k f ih =>
    have hstep : Polynomial.C f * Polynomial.X ^ (k + 1) =
        (Polynomial.C f * Polynomial.X ^ k) * Polynomial.X := by rw [pow_succ, mul_assoc]
    rw [hstep]
    have heq : rootEquationPolynomial ((Polynomial.C f * Polynomial.X ^ k) * Polynomial.X) b =
        rootEquationPolynomial (Polynomial.C f * Polynomial.X ^ k) b *
          MvPolynomial.X (Fin.natAdd n b) := by
      simp only [rootEquationPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    rw [heq]
    rw [differential_mul_apply, differential_X_apply, ih, eval_rootEquationPolynomial]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, MvPolynomial.aeval_X,
      secondPoint]
    ring
theorem rootEquationPolynomial_mem_rootGraph {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] (R : Polynomial (Poly n)) (b : Fin e)
    (hR : R.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0) :
    rootEquationPolynomial R b ∈ (rootGraphVariety V H q v Q).ideal := by
  rw [← AffineVariety.vanishingIdeal_points]
  intro w hw
  rw [eval_rootEquationPolynomial]
  exact rootGraphVariety_root_condition V H q v Q R b hR w hw
theorem graphEquationPolynomial_mem_rootGraph {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] (δ B A : Poly n) (b i : Fin e)
    (hv : algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H B) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H A) * v b) :
    graphEquationPolynomial δ B A b i ∈ (rootGraphVariety V H q v Q).ideal := by
  rw [← AffineVariety.vanishingIdeal_points]
  intro w hw
  have h := rootGraphVariety_graph_coordinate V H q v Q δ B A b i hv w hw
  simp only [graphEquationPolynomial, map_sub, map_mul, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_X]
  change MvPolynomial.aeval (firstPoint w) δ * secondPoint w i -
    MvPolynomial.aeval (firstPoint w) B -
      MvPolynomial.aeval (firstPoint w) A * secondPoint w b = 0
  linear_combination h
theorem evaluatedJacobian_ker_iff {m : ℕ} (E : List (Poly m)) (x d : Point m) :
    d ∈ LinearMap.ker (TrackA.evaluatedJacobian E x).mulVecLin ↔
      ∀ f ∈ E, differential f x d = 0 := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  have hget : (∀ i : Fin E.length, differential (E.get i) x d = 0) ↔
      ∀ f ∈ E, differential f x d = 0 := by
    constructor
    · intro h f hf
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
      exact h i
    · intro h i
      exact h _ (List.get_mem _ _)
  rw [← hget]
  simp [TrackA.evaluatedJacobian, TrackA.jacobian, Matrix.mulVec, dotProduct,
    differential, MvPolynomial.aeval_eq_eval]
theorem smooth_tangent_projection_of_equation_kernel {n e : ℕ}
    (V : AffineVariety n) (Γ : AffineVariety (n + e))
    (hV : V.IsIrreducible) (hΓ : Γ.IsIrreducible)
    (hdim : Γ.dimension = V.dimension) (E : List (Poly (n + e)))
    (hlen : E.length = n + e - V.dimension) (hE : ∀ f ∈ E, f ∈ Γ.ideal)
    (w : Point (n + e)) (hw : w ∈ Γ.points) (hbase : firstPoint w ∈ V.points)
    (hsmooth : V.IsSmoothAt (firstPoint w))
    (hproj : ∀ d ∈ LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin,
      firstPoint d ∈ V.tangentSpace (firstPoint w))
    (hvertical : ∀ d ∈ LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin,
      firstPoint d = 0 → d = 0) :
    Γ.IsSmoothAt w ∧ Γ.tangentSpace w =
      LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin ∧
      (Γ.tangentSpace w).map (basePointProjection n e) =
      V.tangentSpace (firstPoint w) := by
  let A := TrackA.evaluatedJacobian E w
  let K := LinearMap.ker A.mulVecLin
  let π := basePointProjection n e
  let πK : K →ₗ[ℂ] V.tangentSpace (firstPoint w) :=
    (π.comp K.subtype).codRestrict _ (fun d => hproj d.val d.property)
  have hπK : Function.Injective πK := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    apply Subtype.ext
    apply hvertical d.val d.property
    exact congrArg Subtype.val hd
  have hVdim : Module.finrank ℂ (V.tangentSpace (firstPoint w)) = V.dimension :=
    hsmooth.2.trans (V.localDimension_eq_dimension _ hV hbase)
  have hKdim : Module.finrank ℂ K ≤ V.dimension := by
    rw [← hVdim]
    exact LinearMap.finrank_le_finrank_of_injective hπK
  have hcodim : V.dimension ≤ n + e := by
    exact (Bridges.affine_dimension_le V).trans (Nat.le_add_right _ _)
  have hA : A.rank = n + e - V.dimension := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank ℂ K = Module.finrank ℂ (Point (n + e)) at hrn
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hu := A.rank_le_height
    have hu' := hu.trans hlen.le
    omega
  obtain ⟨rows, cols, hdet⟩ := TrackA.matrix_rank_minor A hA
  let m := Matrix.det ((TrackA.jacobian E).submatrix rows cols)
  have hm : m ∈ TrackA.jacobianMinors E (n + e - V.dimension) := ⟨rows, cols, rfl⟩
  have hmw : MvPolynomial.eval w m ≠ 0 := by
    have he : (MvPolynomial.eval w).mapMatrix ((TrackA.jacobian E).submatrix rows cols) =
        A.submatrix rows cols := by ext i j; rfl
    change MvPolynomial.eval w ((TrackA.jacobian E).submatrix rows cols).det ≠ 0
    rw [(MvPolynomial.eval w).map_det, he]
    exact hdet
  have hΓsmooth := smooth_of_jacobian_minor Γ hΓ V.dimension hdim E hE m hm w hw hmw
  have htan : Γ.tangentSpace w ≤ K := by
    intro d hd
    apply (evaluatedJacobian_ker_iff E w d).mpr
    intro f hf
    rw [AffineVariety.tangentSpace, Submodule.mem_iInf] at hd
    exact hd ⟨f, hE f hf⟩
  have hmap : (Γ.tangentSpace w).map π ≤ V.tangentSpace (firstPoint w) := by
    rintro d ⟨u, hu, rfl⟩
    exact hproj u (htan hu)
  let f := π.comp (Γ.tangentSpace w).subtype
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    exact Subtype.ext (hvertical d.val (htan d.property) hd)
  have hmapdim : Module.finrank ℂ ((Γ.tangentSpace w).map π) = V.dimension := by
    have hr := LinearMap.finrank_range_of_inj hf
    rw [LinearMap.range_comp, Submodule.range_subtype] at hr
    rw [hr, hΓsmooth.2, Γ.localDimension_eq_dimension _ hΓ hw, hdim]
  have htandim : Module.finrank ℂ (Γ.tangentSpace w) = V.dimension := by
    rw [hΓsmooth.2, Γ.localDimension_eq_dimension _ hΓ hw, hdim]
  have heq : Γ.tangentSpace w = K :=
    Submodule.eq_of_le_of_finrank_le htan (by rw [htandim]; exact hKdim)
  exact ⟨hΓsmooth, heq, Submodule.eq_of_le_of_finrank_le hmap (by rw [hmapdim, hVdim])⟩
def rootGraphEquations {n e c : ℕ} (g : Fin c → Poly n) (R : Polynomial (Poly n))
    (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) : List (Poly (n + e)) :=
  List.ofFn (fun i => MvPolynomial.rename (Fin.castAdd e) (g i)) ++
    [rootEquationPolynomial R b] ++
      ((Finset.univ.erase b).toList.map fun i => graphEquationPolynomial δ (B i) (A i) b i)
theorem rootGraphEquations_base_mem {n e c : ℕ} (g : Fin c → Poly n)
    (R : Polynomial (Poly n)) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) (i : Fin c) :
    MvPolynomial.rename (Fin.castAdd e) (g i) ∈ rootGraphEquations g R δ B A b := by
  simp only [rootGraphEquations, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inl ⟨i, rfl⟩)
theorem rootGraphEquations_root_mem {n e c : ℕ} (g : Fin c → Poly n)
    (R : Polynomial (Poly n)) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) :
    rootEquationPolynomial R b ∈ rootGraphEquations g R δ B A b := by
  simp [rootGraphEquations]
theorem rootGraphEquations_graph_mem {n e c : ℕ} (g : Fin c → Poly n)
    (R : Polynomial (Poly n)) (δ : Poly n) (B A : Fin e → Poly n) (b i : Fin e)
    (hi : i ≠ b) : graphEquationPolynomial δ (B i) (A i) b i ∈ rootGraphEquations g R δ B A b := by
  simp only [rootGraphEquations, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_erase, Finset.mem_univ, and_true]
  exact Or.inr ⟨i, hi, rfl⟩
theorem rootGraphEquations_length {n e c : ℕ} (g : Fin c → Poly n)
    (R : Polynomial (Poly n)) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) :
    (rootGraphEquations g R δ B A b).length = c + e := by
  simp only [rootGraphEquations, List.length_append, List.length_ofFn, List.length_singleton,
    List.length_map, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_fin]
  have := b.isLt
  omega
theorem root_graph_equation_kernel_vertical {n e c : ℕ} (g : Fin c → Poly n)
    (R : Polynomial (Poly n)) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e)
    (w : Point (n + e)) (hδ : MvPolynomial.aeval (firstPoint w) δ ≠ 0)
    (hR : R.derivative.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) ≠ 0)
    (d : Point (n + e))
    (hd : d ∈ LinearMap.ker (TrackA.evaluatedJacobian (rootGraphEquations g R δ B A b) w).mulVecLin)
    (hbase : firstPoint d = 0) : d = 0 := by
  have hd' := (evaluatedJacobian_ker_iff _ w d).mp hd
  have hb := hd' _ (rootGraphEquations_root_mem g R δ B A b)
  rw [differential_rootEquation_vertical R b w d hbase] at hb
  have hbzero : secondPoint d b = 0 := (mul_eq_zero.mp hb).resolve_left hR
  have hsecond : secondPoint d = 0 := by
    funext i
    by_cases hi : i = b
    · simpa only [hi, Pi.zero_apply] using hbzero
    · have h := hd' _ (rootGraphEquations_graph_mem g R δ B A b i hi)
      rw [differential_graphEquation_vertical δ (B i) (A i) b i w d hbase, hbzero,
        mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hδ
  funext i
  refine Fin.addCases (fun j => congrFun hbase j) (fun j => congrFun hsecond j) i
theorem root_graph_equation_kernel_projection {n e c : ℕ}
    (V : AffineVariety n) (g : Fin c → Poly n) (R : Polynomial (Poly n))
    (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) (w : Point (n + e))
    (htan : V.tangentSpace (firstPoint w) = ⨅ i : Fin c, LinearMap.ker (differential (g i) (firstPoint w)))
    (d : Point (n + e))
    (hd : d ∈ LinearMap.ker (TrackA.evaluatedJacobian (rootGraphEquations g R δ B A b) w).mulVecLin) :
    firstPoint d ∈ V.tangentSpace (firstPoint w) := by
  rw [htan, Submodule.mem_iInf]
  intro i
  have h := (evaluatedJacobian_ker_iff _ w d).mp hd _ (rootGraphEquations_base_mem g R δ B A b i)
  rwa [differential_base_rename] at h
theorem baseEquation_mem_rootGraph {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (q : Polynomial (PrincipalCoordinateRing V H))
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (f : Poly n) (hf : f ∈ V.ideal) :
    MvPolynomial.rename (Fin.castAdd e) f ∈ (rootGraphVariety V H q v Q).ideal := by
  change rootGraphMap V H q v Q (MvPolynomial.rename (Fin.castAdd e) f) = 0
  rw [rootGraphMap_base]
  have hz : principalCoordinateMap V H f = 0 := by
    change f ∈ RingHom.ker (principalCoordinateMap V H).toRingHom
    rwa [principalCoordinateMap_ker V H hH]
  rw [hz, map_zero]
theorem rootGraphEquations_mem_ideal {n e c : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (q : Polynomial (PrincipalCoordinateRing V H))
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (g : Fin c → Poly n) (hg : ∀ i, g i ∈ V.ideal) (R : Polynomial (Poly n))
    (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e)
    (hR : R.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0)
    (hgraph : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (B i)) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (A i)) * v b) :
    ∀ f ∈ rootGraphEquations g R δ B A b, f ∈ (rootGraphVariety V H q v Q).ideal := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact baseEquation_mem_rootGraph V H hH q v Q _ (hg i)
    · have heq := List.mem_singleton.mp hf
      subst f
      exact rootEquationPolynomial_mem_rootGraph V H q v Q R b hR
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact graphEquationPolynomial_mem_rootGraph V H q v Q δ (B i) (A i) b i (hgraph i)
theorem rootGraphVariety_smooth_tangent {n e c : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (hcodim : V.dimension + c = n) (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q))
    (g : Fin c → Poly n) (hg : ∀ i, g i ∈ V.ideal) (R : Polynomial (Poly n))
    (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e)
    (hR : R.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0)
    (hgraph : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (B i)) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (A i)) * v b)
    (w : Point (n + e)) (hw : w ∈ (rootGraphVariety V H q v Q).points)
    (hsmooth : V.IsSmoothAt (firstPoint w))
    (htan : V.tangentSpace (firstPoint w) = ⨅ i : Fin c, LinearMap.ker (differential (g i) (firstPoint w)))
    (hδ : MvPolynomial.aeval (firstPoint w) δ ≠ 0)
    (hderiv : R.derivative.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) ≠ 0) :
    let Γ := rootGraphVariety V H q v Q
    Γ.IsSmoothAt w ∧ Γ.tangentSpace w =
      LinearMap.ker (TrackA.evaluatedJacobian (rootGraphEquations g R δ B A b) w).mulVecLin ∧
      (Γ.tangentSpace w).map (basePointProjection n e) =
      V.tangentSpace (firstPoint w) := by
  letI : V.ideal.IsPrime := hV
  let Γ := rootGraphVariety V H q v Q
  let E := rootGraphEquations g R δ B A b
  apply smooth_tangent_projection_of_equation_kernel V Γ hV
    (kernelGraphVariety_irreducible (rootGraphMap V H q v Q))
    (rootGraphVariety_dimension V H hH q hq v Q hQ) E
  · rw [rootGraphEquations_length]
    have := b.isLt
    omega
  · exact rootGraphEquations_mem_ideal V H hH q v Q g hg R δ B A b hR hgraph
  · exact hw
  · exact rootGraphVariety_point_containment V H hH q hq v Q w hw
  · exact hsmooth
  · exact root_graph_equation_kernel_projection V g R δ B A b w htan
  · exact root_graph_equation_kernel_vertical g R δ B A b w hδ hderiv
theorem differential_rootEquation_horizontal {n e : ℕ} (R : Polynomial (Poly n))
    (b : Fin e) (w d : Point (n + e)) (hd : secondPoint d = 0) :
    differential (rootEquationPolynomial R b) w d =
      differential (R.eval (MvPolynomial.C (secondPoint w b))) (firstPoint w) (firstPoint d) := by
  have hline : polynomialLine w d (rootEquationPolynomial R b) =
      polynomialLine (firstPoint w) (firstPoint d) (R.eval (MvPolynomial.C (secondPoint w b))) := by
    apply Polynomial.funext
    intro t
    change Polynomial.aeval t (polynomialLine w d (rootEquationPolynomial R b)) =
      Polynomial.aeval t (polynomialLine (firstPoint w) (firstPoint d)
        (R.eval (MvPolynomial.C (secondPoint w b))))
    rw [eval_polynomialLine, eval_rootEquationPolynomial, eval_polynomialLine,
      eval_parameterPolynomial]
    have hfirst : firstPoint (w + t • d) = firstPoint w + t • firstPoint d := rfl
    have hsecond : secondPoint (w + t • d) = secondPoint w := by
      change secondPoint w + t • secondPoint d = secondPoint w
      rw [hd, smul_zero, add_zero]
    rw [hfirst, hsecond]
  rw [← polynomialLine_derivative_zero, hline, polynomialLine_derivative_zero]
theorem differential_graphEquation_horizontal {n e : ℕ} (δ B A : Poly n)
    (b i : Fin e) (w d : Point (n + e)) (hd : secondPoint d = 0) :
    differential (graphEquationPolynomial δ B A b i) w d =
      -differential (B + MvPolynomial.C (secondPoint w b) * A -
        MvPolynomial.C (secondPoint w i) * δ) (firstPoint w) (firstPoint d) := by
  have hcoord (j : Fin e) : d (Fin.natAdd n j) = 0 := congrFun hd j
  have hC (c : ℂ) : differential (MvPolynomial.C c : Poly n) (firstPoint w) (firstPoint d) = 0 := by
    simp [differential_apply_sum]
  simp only [graphEquationPolynomial, differential_sub_apply, differential_mul_apply,
    differential_base_rename, differential_X_apply, hcoord, mul_zero, zero_add,
    MvPolynomial.aeval_X, differential_add_apply, hC, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, add_zero]
  change secondPoint w i * differential δ (firstPoint w) (firstPoint d) -
      differential B (firstPoint w) (firstPoint d) -
      secondPoint w b * differential A (firstPoint w) (firstPoint d) = _
  ring
def horizontalKernelPolynomial {e : ℕ} (C : SkewCoordinates e) (a i j : Fin e) :
    Fin (skewDim e + e) → Poly (skewDim e + e) :=
  Fin.addCases
    (fun m => MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i j)) m) -
      MvPolynomial.X (Fin.natAdd (skewDim e) j) *
        MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i a)) m) -
      MvPolynomial.X (Fin.natAdd (skewDim e) i) *
        MvPolynomial.C ((C.decode.symm (coordinateSkewPair e a j)) m))
    (fun _ => 0)
theorem eval_horizontalKernelPolynomial {e : ℕ} (C : SkewCoordinates e) (a i j : Fin e)
    (w : Point (skewDim e + e)) :
    (fun m => MvPolynomial.aeval w (horizontalKernelPolynomial C a i j m)) =
      joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i j)) 0 := by
  funext m
  refine Fin.addCases (fun l => ?_) (fun l => ?_) m
  · simp only [horizontalKernelPolynomial, Fin.addCases_left, map_sub, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      joinPoints]
    let α := (LinearMap.proj l : Point (skewDim e) →ₗ[ℂ] ℂ).comp C.decode.symm.toLinearMap
    change _ = α (normalizedKernelPair a (secondPoint w) i j)
    rw [normalizedKernelPair_expansion, normal_map_sub, normal_map_sub, α.map_smul, α.map_smul]
    dsimp [α]
    rfl
  · simp [horizontalKernelPolynomial, joinPoints]
theorem horizontal_kernel_translation {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (hΓ : Γ.IsIrreducible)
    (H : Poly (skewDim e))
    (hH : MvPolynomial.rename (Fin.castAdd e) H ∉ Γ.ideal) (a i j : Fin e)
    (htan : ∀ w ∈ rulingPoints Γ H,
      joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i j)) 0 ∈ Γ.tangentSpace w)
    (z : Point (skewDim e)) (v : Point e) (hz : joinPoints z v ∈ Γ.points) (t : ℂ) :
    joinPoints (z + t • C.decode.symm (normalizedKernelPair a v i j)) v ∈ Γ.points := by
  let b := horizontalKernelPolynomial C a i j
  let H' := MvPolynomial.rename (Fin.castAdd e) H
  have hstable : ∀ f ∈ Γ.ideal, vectorDerivation b f ∈ Γ.ideal := by
    apply tangent_vectorDerivation_preserves_ideal Γ hΓ H' hH b
    intro w hw hwH
    rw [eval_horizontalKernelPolynomial]
    apply htan w
    refine ⟨hw, ?_⟩
    change MvPolynomial.aeval (fun l : Fin (skewDim e) => w (Fin.castAdd e l)) H ≠ 0
    convert hwH using 1 <;> simp [H', MvPolynomial.aeval_rename, firstPoint] <;> rfl
  let d := joinPoints (C.decode.symm (normalizedKernelPair a v i j)) (0 : Point e)
  have hb : ∀ s : ℂ, ∀ m,
      MvPolynomial.aeval (joinPoints z v + s • d) (b m) = d m := by
    intro s m
    have hsecond : secondPoint (joinPoints z v + s • d) = v := by
      ext l
      simp [secondPoint, joinPoints, d]
    have he := congrFun (eval_horizontalKernelPolynomial C a i j (joinPoints z v + s • d)) m
    rw [hsecond] at he
    exact he
  have h := translation_of_vectorDerivation_stable Γ b hstable (joinPoints z v) d hz hb t
  have heq : joinPoints z v + t • d =
      joinPoints (z + t • C.decode.symm (normalizedKernelPair a v i j)) v := by
    ext m
    refine Fin.addCases (fun l => ?_) (fun l => ?_) m <;> simp [joinPoints, d]
  rwa [heq] at h
def horizontalTranslationSpace {n e : ℕ} (Γ : AffineVariety (n + e)) (v : Point e) :
    Submodule ℂ (Point n) :=
  { add_mem' := by
      intro d u hd hu z hz t
      have h := hu (z + t • d) (hd z hz t) t
      have heq : z + t • (d + u) = (z + t • d) + t • u := by rw [smul_add, add_assoc]
      rwa [heq]
    carrier := {d | ∀ z, joinPoints z v ∈ Γ.points → ∀ t : ℂ, joinPoints (z + t • d) v ∈ Γ.points}
    zero_mem' := by intro z hz t; simpa using hz
    smul_mem' := by
      intro s d hd z hz t
      have h := hd z hz (t * s)
      simpa only [smul_smul] using h }
theorem full_horizontal_kernel_translation {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (hΓ : Γ.IsIrreducible)
    (H : Poly (skewDim e)) (hH : MvPolynomial.rename (Fin.castAdd e) H ∉ Γ.ideal)
    (a : Fin e)
    (htan : ∀ w ∈ rulingPoints Γ H, ∀ i j : Fin e,
      joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i j)) 0 ∈ Γ.tangentSpace w)
    (v : Point e) (hva : v a = 1) (d : Point (skewDim e))
    (hd : alternatingEvaluation v (C.decode d) = 0) :
    d ∈ horizontalTranslationSpace Γ v := by
  have hspan : LinearMap.ker (alternatingEvaluation v) ≤
      (horizontalTranslationSpace Γ v).comap C.decode.symm.toLinearMap := by
    rw [normalized_skew_kernel_span a v hva]
    apply Submodule.span_le.mpr
    rintro D ⟨⟨i,j⟩, rfl⟩
    intro z hz t
    exact horizontal_kernel_translation C Γ hΓ H hH a i j (fun w hw => htan w hw i j) z v hz t
  have h := hspan (show C.decode d ∈ LinearMap.ker (alternatingEvaluation v) from hd)
  change C.decode.symm (C.decode d) ∈ horizontalTranslationSpace Γ v at h
  simpa using h
theorem evaluationFlat_graphParameter_iff {e : ℕ} (C : SkewCoordinates e)
    (z y : Point (skewDim e)) (v : Point e) (hv : v ≠ 0) :
    y ∈ evaluationFlat C (graphParameter C z v hv) ↔
      alternatingEvaluation v (C.decode y) = alternatingEvaluation v (C.decode z) := by
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (graphVector C z v) (graphVector_ne_zero C z v hv)
  have hfirst : firstPoint (graphParameter C z v hv).rep = (s : ℂ) • v := by
    rw [graphParameter, ← hs]
    ext i
    simp only [firstPoint, graphVector, joinPoints, Units.smul_def, Pi.smul_apply,
      Fin.addCases_left, smul_eq_mul]
  have hsecond : secondPoint (graphParameter C z v hv).rep =
      pointOfCovector ((s : ℂ) • alternatingEvaluation v (C.decode z)) := by
    rw [graphParameter, ← hs]
    ext i
    simp only [secondPoint, graphVector, joinPoints, Units.smul_def, Pi.smul_apply,
      Fin.addCases_right, pointOfCovector, alternatingEvaluation, LinearMap.smul_apply,
      smul_eq_mul]
    rfl
  change (C.decode y).val (firstPoint (graphParameter C z v hv).rep) =
    covectorOfPoint (secondPoint (graphParameter C z v hv).rep) ↔ _
  rw [hfirst, hsecond, covector_point_inverse, map_smul]
  change (s : ℂ) • alternatingEvaluation v (C.decode y) =
    (s : ℂ) • alternatingEvaluation v (C.decode z) ↔ _
  constructor
  · intro h
    have h' := congrArg (fun u : Module.Dual ℂ (Point e) => ((s : ℂ)⁻¹) • u) h
    simpa only [smul_smul, inv_mul_cancel₀ (Units.ne_zero s), one_smul] using h'
  · intro h
    rw [h]
theorem graphParameter_eq_of_evaluation_eq {e : ℕ} (C : SkewCoordinates e)
    (z y : Point (skewDim e)) (v : Point e) (hv : v ≠ 0)
    (h : alternatingEvaluation v (C.decode y) = alternatingEvaluation v (C.decode z)) :
    graphParameter C y v hv = graphParameter C z v hv := by
  have heq : graphVector C y v = graphVector C z v := by
    change joinPoints v (pointOfCovector (alternatingEvaluation v (C.decode y))) =
      joinPoints v (pointOfCovector (alternatingEvaluation v (C.decode z)))
    rw [h]
  unfold graphParameter
  congr 1
theorem contained_flat_of_horizontal_translations {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (hcontain : ∀ w ∈ Γ.points, firstPoint w ∈ V.points) (a : Fin e)
    (htranslate : ∀ v : Point e, v a = 1 → ∀ d : Point (skewDim e),
      alternatingEvaluation v (C.decode d) = 0 → d ∈ horizontalTranslationSpace Γ v)
    (z : Point (skewDim e)) (v : Point e) (hz : joinPoints z v ∈ Γ.points)
    (hva : v a = 1) (hv : v ≠ 0) :
    evaluationFlat C (graphParameter C z v hv) ⊆ V.points := by
  intro y hy
  have heval := (evaluationFlat_graphParameter_iff C z y v hv).mp hy
  have hker : alternatingEvaluation v (C.decode (y - z)) = 0 := by
    rw [map_sub, map_sub, heval, sub_self]
  have hyΓ := htranslate v hva (y - z) hker z hz 1
  have heq : z + (1 : ℂ) • (y - z) = y := by simp
  rw [heq] at hyΓ
  have h := hcontain (joinPoints y v) hyΓ
  have hfirst : firstPoint (n := skewDim e) (m := e) (joinPoints y v) = y := by
    ext l
    simp [firstPoint, joinPoints]
  rwa [hfirst] at h
theorem full_parameter_fibers_of_horizontal_translations {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e)
    (hnormal : ∀ w ∈ Γ.points, secondPoint w a = 1)
    (htranslate : ∀ v : Point e, v a = 1 → ∀ d : Point (skewDim e),
      alternatingEvaluation v (C.decode d) = 0 → d ∈ horizontalTranslationSpace Γ v)
    (p : ProjectivePoint (e + e)) (hp : p ∈ parameterImage C Γ H)
    (y : Point (skewDim e)) (hy : y ∈ workingPoints V H) :
    y ∈ evaluationFlat C p ↔ ∃ v, joinPoints y v ∈ rulingPoints Γ H ∧
      ∃ hv : v ≠ 0, graphParameter C y v hv = p := by
  obtain ⟨z, v, hz, hv, hparam⟩ := hp
  have hva : v a = 1 := by simpa [secondPoint, joinPoints] using hnormal _ hz.1
  constructor
  · intro hflat
    have heval := (evaluationFlat_graphParameter_iff C z y v hv).mp (hparam ▸ hflat)
    have hker : alternatingEvaluation v (C.decode (y - z)) = 0 := by
      rw [map_sub, map_sub, heval, sub_self]
    have hyΓ := htranslate v hva (y - z) hker z hz.1 1
    have heq : z + (1 : ℂ) • (y - z) = y := by simp
    rw [heq] at hyΓ
    refine ⟨v, ⟨hyΓ, ?_⟩, hv, (graphParameter_eq_of_evaluation_eq C z y v hv heval).trans hparam⟩
    have hfirst : firstPoint (n := skewDim e) (m := e) (joinPoints y v) = y := by
      ext l
      simp [firstPoint, joinPoints]
    rw [hfirst]
    exact hy.2
  · rintro ⟨u, hu, hu0, huparam⟩
    rw [← huparam]
    exact (evaluationFlat_graphParameter_iff C y y u hu0).mpr rfl
theorem horizontal_tangent_of_tests {e c : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (g : Fin c → Poly (skewDim e)) (W : Fin e → Fin e → Poly (skewDim e))
    (R : Polynomial (Poly (skewDim e))) (a b : Fin e)
    (w : Point (skewDim e + e))
    (htan : Γ.tangentSpace w = LinearMap.ker
      (TrackA.evaluatedJacobian (rootGraphEquations g R (W a b)
        (fun l => W l b) (fun l => W a l) b) w).mulVecLin)
    (hbase : V.tangentSpace (firstPoint w) =
      ⨅ l : Fin c, LinearMap.ker (differential (g l) (firstPoint w)))
    (hδ : MvPolynomial.aeval (firstPoint w) (W a b) ≠ 0)
    (hgraph : ∀ l, MvPolynomial.aeval (firstPoint w) (W l b) +
      secondPoint w b * MvPolynomial.aeval (firstPoint w) (W a l) =
        MvPolynomial.aeval (firstPoint w) (W a b) * secondPoint w l)
    (i j : Fin e)
    (hkernel : C.decode.symm (normalizedKernelPair a (secondPoint w) i j) ∈
      V.tangentSpace (firstPoint w))
    (hfirst : ∀ l, (firstHorizontalTest C W a b i j l).eval₂
      (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) = 0)
    (hsecond : (secondHorizontalTest C W a b i j R).eval₂
      (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) = 0) :
    joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i j)) 0 ∈ Γ.tangentSpace w := by
  let d := C.decode.symm (normalizedKernelPair a (secondPoint w) i j)
  let u := joinPoints d (0 : Point e)
  have hufirst : firstPoint u = d := by ext l; simp [u, firstPoint, joinPoints]
  have husecond : secondPoint u = 0 := by ext l; simp [u, secondPoint, joinPoints]
  have hg : ∀ l : Fin c, differential (g l) (firstPoint w) d = 0 := by
    rw [hbase, Submodule.mem_iInf] at hkernel
    exact hkernel
  have hF (l : Fin e) : differential (W l b + MvPolynomial.C (secondPoint w b) * W a l -
      MvPolynomial.C (secondPoint w l) * W a b) (firstPoint w) d = 0 := by
    have h := hfirst l
    rw [eval_firstHorizontalTest C W a b i j l (firstPoint w) (secondPoint w) hgraph] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hδ)
  have hS : differential (R.eval (MvPolynomial.C (secondPoint w b))) (firstPoint w) d = 0 := by
    have h := hsecond
    rw [eval_secondHorizontalTest C W a b i j R (firstPoint w) (secondPoint w) hgraph] at h
    exact (mul_eq_zero.mp h).resolve_left hδ
  rw [htan]
  apply (evaluatedJacobian_ker_iff _ w u).mpr
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hf
      rw [differential_base_rename, hufirst]
      exact hg l
    · have heq := List.mem_singleton.mp hf
      subst f
      rw [differential_rootEquation_horizontal R b w u husecond, hufirst]
      exact hS
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    rw [differential_graphEquation_horizontal (W a b) (W l b) (W a l) b l w u husecond,
      hufirst, hF l, neg_zero]
theorem jacobian_minor_of_kernel_bound {m : ℕ} (E : List (Poly m)) (w : Point m)
    (k : ℕ) (hk : k ≤ m) (hlen : E.length = m - k)
    (hker : Module.finrank ℂ (LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin) ≤ k) :
    ∃ M ∈ TrackA.jacobianMinors E (m - k), MvPolynomial.eval w M ≠ 0 := by
  let A := TrackA.evaluatedJacobian E w
  change Module.finrank ℂ (LinearMap.ker A.mulVecLin) ≤ k at hker
  have hrank : A.rank = m - k := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = Module.finrank ℂ (Point m) at hr
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    have hu := A.rank_le_height.trans hlen.le
    omega
  obtain ⟨rows, cols, hdet⟩ := TrackA.matrix_rank_minor A hrank
  let M := Matrix.det ((TrackA.jacobian E).submatrix rows cols)
  refine ⟨M, ⟨rows, cols, rfl⟩, ?_⟩
  have he : (MvPolynomial.eval w).mapMatrix ((TrackA.jacobian E).submatrix rows cols) =
      A.submatrix rows cols := by ext i j; rfl
  change MvPolynomial.eval w ((TrackA.jacobian E).submatrix rows cols).det ≠ 0
  rw [(MvPolynomial.eval w).map_det, he]
  exact hdet
theorem equation_kernel_finrank_le_of_projection {n e : ℕ}
    (E : List (Poly (n + e))) (w : Point (n + e)) (T : Submodule ℂ (Point n))
    (hproj : ∀ d ∈ LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin, firstPoint d ∈ T)
    (hvertical : ∀ d ∈ LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin, firstPoint d = 0 → d = 0) :
    Module.finrank ℂ (LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin) ≤ Module.finrank ℂ T := by
  let K := LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin
  let f : K →ₗ[ℂ] T := ((basePointProjection n e).comp K.subtype).codRestrict T
    (fun d => hproj d.val d.property)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    exact Subtype.ext (hvertical d.val d.property (congrArg Subtype.val hd))
  exact LinearMap.finrank_le_finrank_of_injective hf
theorem rootGraphFamily_finite_fiber {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (R : Polynomial (Poly n)) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e)
    (hR : R.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0)
    (hgraph : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (B i)) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (A i)) * v b)
    (z : Point n) (hδ : MvPolynomial.aeval z δ ≠ 0)
    (hRz : R.map (MvPolynomial.aeval z).toRingHom ≠ 0) :
    let F := rootGraphFamily V H q v
    {d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points}.Finite ∧
      {d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points}.ncard ≤
        (R.map (MvPolynomial.aeval z).toRingHom).natDegree := by
  let F := rootGraphFamily V H q v
  have hfirst (d : Point e) : firstPoint (joinPoints z d) = z := by ext i; simp [firstPoint, joinPoints]
  have hsecond (d : Point e) : secondPoint (joinPoints z d) = d := by ext i; simp [secondPoint, joinPoints]
  apply graph_root_fiber_bound (AffineFamily.locus F) z (MvPolynomial.aeval z δ) hδ
    (fun i => MvPolynomial.aeval z (B i)) (fun i => MvPolynomial.aeval z (A i)) b
    (R.map (MvPolynomial.aeval z).toRingHom) hRz
  · intro d hd i
    rw [AffineFamily.points_locus] at hd
    obtain ⟨Γ, hΓ, hdΓ⟩ := (by simpa only [Set.mem_iUnion, exists_prop] using hd :
      ∃ Γ ∈ F, joinPoints z d ∈ Γ.points)
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    letI : Q.IsPrime := hQprime
    have h := rootGraphVariety_graph_coordinate V H q v Q δ (B i) (A i) b i (hgraph i)
      (joinPoints z d) hdΓ
    rwa [hfirst, hsecond] at h
  · intro d hd
    rw [AffineFamily.points_locus] at hd
    obtain ⟨Γ, hΓ, hdΓ⟩ := (by simpa only [Set.mem_iUnion, exists_prop] using hd :
      ∃ Γ ∈ F, joinPoints z d ∈ Γ.points)
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    letI : Q.IsPrime := hQprime
    have h := rootGraphVariety_root_condition V H q v Q R b hR (joinPoints z d) hdΓ
    rw [hfirst, hsecond] at h
    simpa only [Polynomial.eval_map] using h
theorem rootGraphFamily_card_le_degree {n e c : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (hcodim : V.dimension + c = n) (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic) (v : Fin e → AdjoinRoot q)
    (g : Fin c → Poly n) (hg : ∀ i, g i ∈ V.ideal) (R : Polynomial (Poly n))
    (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e)
    (hR : R.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0)
    (hgraph : ∀ i, algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (B i)) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H (A i)) * v b)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0)
    (hsmooth : V.IsSmoothAt z)
    (htan : V.tangentSpace z = ⨅ i : Fin c, LinearMap.ker (differential (g i) z))
    (hδ : MvPolynomial.aeval z δ ≠ 0) (hRz : R.map (MvPolynomial.aeval z).toRingHom ≠ 0)
    (hderiv : ∀ d : Point e, joinPoints z d ∈ (AffineFamily.locus (rootGraphFamily V H q v)).points →
      R.derivative.eval₂ (MvPolynomial.aeval z).toRingHom (d b) ≠ 0) :
    (rootGraphFamily V H q v).card ≤ (R.map (MvPolynomial.aeval z).toRingHom).natDegree := by
  letI : V.ideal.IsPrime := hV
  let F := rootGraphFamily V H q v
  let E := rootGraphEquations g R δ B A b
  let T := {d : Point e | joinPoints z d ∈ (AffineFamily.locus F).points}
  obtain ⟨hT, hTcard⟩ := rootGraphFamily_finite_fiber V H q v R δ B A b hR hgraph z hδ hRz
  have hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal := by
    intro f hf
    rw [← AffineVariety.vanishingIdeal_points]
    intro w hw
    rw [AffineFamily.points_locus] at hw
    obtain ⟨Γ, hΓ, hwΓ⟩ := (by simpa only [Set.mem_iUnion, exists_prop] using hw : ∃ Γ ∈ F, w ∈ Γ.points)
    obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
    letI : Q.IsPrime := hQprime
    exact hwΓ _ (rootGraphEquations_mem_ideal V H hH q v Q g hg R δ B A b hR hgraph f hf)
  have hk : V.dimension ≤ n + e := (Bridges.affine_dimension_le V).trans (Nat.le_add_right _ _)
  have hlen : E.length = n + e - V.dimension := by rw [rootGraphEquations_length]; omega
  apply dominant_family_card_le_fiber F z T hT hTcard
  · exact rootGraphFamily_dominant V H hH q hq v z hz hzH
  · intro Γ hΓ d hd
    change joinPoints z d ∈ (AffineFamily.locus F).points
    rw [AffineFamily.points_locus]
    simpa only [Set.mem_iUnion, exists_prop] using (show ∃ Γ ∈ F, joinPoints z d ∈ Γ.points from ⟨Γ, hΓ, hd⟩)
  · intro Γ hΓ Δ hΔ d hdΓ hdΔ
    let x := joinPoints z d
    have hx : x ∈ (AffineFamily.locus F).points := by
      rw [AffineFamily.points_locus]
      simpa only [Set.mem_iUnion, exists_prop] using (show ∃ Γ ∈ F, x ∈ Γ.points from ⟨Γ, hΓ, hdΓ⟩)
    have hxfirst : firstPoint x = z := by ext i; simp [x, firstPoint, joinPoints]
    have hxsecond : secondPoint x = d := by ext i; simp [x, secondPoint, joinPoints]
    have ht : V.tangentSpace (firstPoint x) =
        ⨅ i : Fin c, LinearMap.ker (differential (g i) (firstPoint x)) := by rwa [hxfirst]
    have hproj := root_graph_equation_kernel_projection V g R δ B A b x ht
    have hvert := root_graph_equation_kernel_vertical g R δ B A b x
      (by rwa [hxfirst]) (by rw [hxfirst, hxsecond]; exact hderiv d hx)
    have hK := equation_kernel_finrank_le_of_projection E x (V.tangentSpace (firstPoint x)) hproj hvert
    have hVdim : Module.finrank ℂ (V.tangentSpace (firstPoint x)) = V.dimension := by
      rw [hxfirst, hsmooth.2, V.localDimension_eq_dimension z hV hz]
    rw [hVdim] at hK
    obtain ⟨M, hM, hMx⟩ := jacobian_minor_of_kernel_bound E x V.dimension hk hlen hK
    exact pure_family_unique_at_minor F hk (rootGraphFamily_pure V H hH q hq v) E hE x hx
      ⟨M, hM, hMx⟩ Γ hΓ Δ hΔ hdΓ hdΔ
theorem linear_coordinate_sum {n : ℕ} (α : Point n →ₗ[ℂ] ℂ) (x : Point n) :
    (∑ m : Fin n, α (Pi.single m 1) * x m) = α x := by
  have hx : (∑ m : Fin n, x m • Pi.single m (1 : ℂ)) = x := by
    simpa using (Pi.basisFun ℂ (Fin n)).sum_repr x
  calc
    _ = α (∑ m : Fin n, x m • Pi.single m (1 : ℂ)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = α x := congrArg α hx
def graphVectorPolynomial {e : ℕ} (C : SkewCoordinates e) :
    Fin (e + e) → Poly (skewDim e + e) :=
  Fin.addCases (fun i => MvPolynomial.X (Fin.natAdd (skewDim e) i))
    (fun j => ∑ i : Fin e, MvPolynomial.X (Fin.natAdd (skewDim e) i) *
      ∑ m : Fin (skewDim e),
        MvPolynomial.C ((C.decode (Pi.single m 1)).val (Pi.single i 1) (Pi.single j 1)) *
          MvPolynomial.X (Fin.castAdd e m))
theorem eval_graphVectorPolynomial {e : ℕ} (C : SkewCoordinates e)
    (w : Point (skewDim e + e)) :
    polynomialPointMap (graphVectorPolynomial C) w = graphVector C (firstPoint w) (secondPoint w) := by
  have hcoord (i j : Fin e) :
      (∑ m : Fin (skewDim e), (C.decode (Pi.single m 1)).val (Pi.single i 1) (Pi.single j 1) *
        firstPoint w m) = (C.decode (firstPoint w)).val (Pi.single i 1) (Pi.single j 1) := by
    let α : Point (skewDim e) →ₗ[ℂ] ℂ :=
      { toFun := fun z => (C.decode z).val (Pi.single i 1) (Pi.single j 1)
        map_add' := by intro z u; rw [C.decode.map_add]; rfl
        map_smul' := by intro s z; rw [C.decode.map_smul]; rfl }
    exact linear_coordinate_sum α (firstPoint w)
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [polynomialPointMap, graphVectorPolynomial, Fin.addCases_left,
      MvPolynomial.aeval_X, graphVector, joinPoints]
    rfl
  · simp only [polynomialPointMap, graphVectorPolynomial, Fin.addCases_right, map_sum, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      graphVector, joinPoints, pointOfCovector]
    change (∑ j : Fin e, secondPoint w j *
      ∑ m : Fin (skewDim e), (C.decode (Pi.single m 1)).val (Pi.single j 1) (Pi.single i 1) *
        firstPoint w m) = (C.decode (firstPoint w)).val (secondPoint w) (Pi.single i 1)
    simp_rw [hcoord]
    have hv : (∑ j : Fin e, secondPoint w j • Pi.single j (1 : ℂ)) = secondPoint w := by
      simpa using (Pi.basisFun ℂ (Fin e)).sum_repr (secondPoint w)
    calc
      _ = (C.decode (firstPoint w)).val (∑ j : Fin e, secondPoint w j • Pi.single j (1 : ℂ))
          (Pi.single i 1) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = _ := by rw [hv]
theorem parameterImage_eq_polynomialParameterImage {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    parameterImage C Γ H = polynomialParameterImage Γ (MvPolynomial.rename (Fin.castAdd e) H)
      (graphVectorPolynomial C) := by
  ext p
  constructor
  · rintro ⟨z, v, hz, hv, hp⟩
    let w := joinPoints z v
    have hfirst : firstPoint w = z := by ext i; simp [w, firstPoint, joinPoints]
    have hsecond : secondPoint w = v := by ext i; simp [w, secondPoint, joinPoints]
    have hpmap : polynomialPointMap (graphVectorPolynomial C) w = graphVector C z v := by
      rw [eval_graphVectorPolynomial, hfirst, hsecond]
    refine ⟨w, hz.1, ?_, ?_, ?_⟩
    · convert hz.2 using 1 <;> simp [MvPolynomial.aeval_rename, w, firstPoint, joinPoints] <;> rfl
    · rw [hpmap]
      exact graphVector_ne_zero C z v hv
    · apply Eq.trans ?_ hp
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨1, by simpa only [one_smul] using hpmap.symm⟩
  · rintro ⟨w, hw, hwH, hw0, hp⟩
    have hv : secondPoint w ≠ 0 := by
      intro hv
      rw [eval_graphVectorPolynomial, hv] at hw0
      apply hw0
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [graphVector, joinPoints, Fin.addCases_left, Fin.addCases_right,
          pointOfCovector, map_zero, LinearMap.zero_apply, Pi.zero_apply]
    refine ⟨firstPoint w, secondPoint w, ⟨?_, ?_⟩, hv, ?_⟩
    · rw [joinPoints_eta]
      exact hw
    · rw [joinPoints_eta]
      convert hwH using 1 <;> simp [MvPolynomial.aeval_rename, firstPoint] <;> rfl
    · apply Eq.trans ?_ hp
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨1, by simpa only [one_smul] using eval_graphVectorPolynomial C w⟩
theorem parameterClosure_irreducible_of_normalized {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (hΓ : Γ.IsIrreducible) (H : Poly (skewDim e))
    (hH : MvPolynomial.rename (Fin.castAdd e) H ∉ Γ.ideal) (a : Fin e)
    (hnormal : ∀ w ∈ Γ.points, secondPoint w a = 1) :
    (parameterClosure C Γ H).IsIrreducible := by
  rw [parameterClosure, parameterImage_eq_polynomialParameterImage]
  apply polynomialParameter_closure_irreducible Γ hΓ _ hH (graphVectorPolynomial C)
  intro w hw
  rw [eval_graphVectorPolynomial]
  apply graphVector_ne_zero
  intro hv
  have h := hnormal w hw
  rw [hv, Pi.zero_apply] at h
  exact zero_ne_one h
theorem rulingIncidence_of_horizontal_tangency {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (j N : ℕ)
    (hV : V.IsIrreducible) (hΓ : Γ.IsIrreducible) (hH : H ∉ V.ideal)
    (hΓH : MvPolynomial.rename (Fin.castAdd e) H ∉ Γ.ideal)
    (hj : j ≤ 1) (hN : 1 ≤ N) (hdim : Γ.dimension = V.dimension + j)
    (hnormal : ∀ w ∈ Γ.points, secondPoint w a = 1)
    (hcontain : ∀ w ∈ Γ.points, firstPoint w ∈ V.points)
    (hdominant : ∀ z ∈ workingPoints V H, (directionFiber Γ z).Nonempty)
    (hsmooth : ∀ w ∈ rulingPoints Γ H, Γ.IsSmoothAt w ∧ V.IsSmoothAt (firstPoint w) ∧
      (Γ.tangentSpace w).map (pointProjection e) = V.tangentSpace (firstPoint w))
    (hfinite : j = 0 → ∀ z ∈ workingPoints V H,
      (directionFiber Γ z).Finite ∧ (directionFiber Γ z).ncard ≤ N)
    (hline : j = 1 → ∀ z ∈ workingPoints V H, IsAffineLine (directionFiber Γ z))
    (hcodim : j = 1 → V.dimension + 1 = skewDim e)
    (htan : ∀ w ∈ rulingPoints Γ H, ∀ i l : Fin e,
      joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i l)) 0 ∈ Γ.tangentSpace w) :
    IsRulingIncidence C V Γ H a j N := by
  have htranslate := full_horizontal_kernel_translation C Γ hΓ H hΓH a htan
  refine
    { variety_irreducible := hV
      incidence_irreducible := hΓ
      nonzero_section := hH
      fiber_cases := hj
      bound_positive := hN
      incidence_dimension := hdim
      normalized := hnormal
      point_containment := hcontain
      dominant := hdominant
      smooth := hsmooth
      finite_fiber := hfinite
      line_fiber := hline
      codimension_one := hcodim
      actual_flats := ?_
      full_parameter_fibers := ?_ }
  · intro z v hz hv
    have hva : v a = 1 := by simpa [secondPoint, joinPoints] using hnormal _ hz.1
    exact contained_flat_of_horizontal_translations C V Γ hcontain a htranslate z v hz.1 hva hv
  · exact full_parameter_fibers_of_horizontal_translations C V Γ H a hnormal htranslate
theorem polynomial_trdeg_over_base (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] :
    Algebra.trdeg ℂ (Polynomial R) = Algebra.trdeg ℂ R + 1 := by
  have h := trdeg_add_eq ℂ R (A := Polynomial R)
  rw [Polynomial.trdeg_of_isDomain] at h
  exact h.symm
def lineGraphMap {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (v : Fin e → Polynomial (PrincipalCoordinateRing V H)) :
    Poly (n + e) →ₐ[ℂ] Polynomial (PrincipalCoordinateRing V H) :=
  MvPolynomial.aeval (Fin.addCases
    (fun i => Polynomial.C (principalCoordinateMap V H (MvPolynomial.X i))) v)
theorem lineGraphMap_base {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (v : Fin e → Polynomial (PrincipalCoordinateRing V H)) (f : Poly n) :
    lineGraphMap V H v (MvPolynomial.rename (Fin.castAdd e) f) =
      Polynomial.C (principalCoordinateMap V H f) := by
  have hm : (lineGraphMap V H v).comp (MvPolynomial.rename (Fin.castAdd e)) =
      (Polynomial.CAlgHom (R := ℂ) (A := PrincipalCoordinateRing V H)).comp (principalCoordinateMap V H) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineGraphMap]
  exact DFunLike.congr_fun hm f
def lineGraphVariety {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H)) :
    AffineVariety (n + e) := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  exact kernelGraphVariety (lineGraphMap V H v)
theorem lineGraphVariety_irreducible {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H)) :
    (lineGraphVariety V H hH v).IsIrreducible := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  exact kernelGraphVariety_irreducible (lineGraphMap V H v)
theorem polynomial_graph_dimension {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal)
    (φ : Poly (n + e) →ₐ[ℂ] Polynomial (PrincipalCoordinateRing V H))
    (hφ : ∀ f : Poly n, φ (MvPolynomial.rename (Fin.castAdd e) f) =
      Polynomial.C (principalCoordinateMap V H f)) (b : Fin e)
    (hb : φ (MvPolynomial.X (Fin.natAdd n b)) = Polynomial.X) :
    letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
    (kernelGraphVariety φ).dimension = V.dimension + 1 := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  let Γ := kernelGraphVariety φ
  letI : Γ.ideal.IsPrime := kernelGraphVariety_irreducible φ
  let ι : Poly n →ₐ[ℂ] Poly (n + e) := MvPolynomial.rename (Fin.castAdd e)
  have hcomap : Γ.ideal.comap ι.toRingHom = V.ideal := by
    ext f
    change φ (MvPolynomial.rename (Fin.castAdd e) f) = 0 ↔ f ∈ V.ideal
    rw [hφ, ← map_zero (Polynomial.C : PrincipalCoordinateRing V H →+* _), Polynomial.C_injective.eq_iff]
    change f ∈ RingHom.ker (principalCoordinateMap V H).toRingHom ↔ f ∈ V.ideal
    rw [principalCoordinateMap_ker V H hH]
  let B : (Poly n ⧸ V.ideal) →ₐ[ℂ] (Poly (n + e) ⧸ Γ.ideal) :=
    Ideal.quotientMapₐ Γ.ideal ι (le_of_eq hcomap.symm)
  let x := Ideal.Quotient.mk Γ.ideal (MvPolynomial.X (Fin.natAdd n b))
  let J : Polynomial (Poly n ⧸ V.ideal) →ₐ[ℂ] (Poly (n + e) ⧸ Γ.ideal) :=
    { toRingHom := Polynomial.eval₂RingHom B.toRingHom x
      commutes' := by
        intro c
        change Polynomial.eval₂ B.toRingHom x (Polynomial.C (algebraMap ℂ (Poly n ⧸ V.ideal) c)) = _
        rw [Polynomial.eval₂_C]
        exact B.commutes c }
  let ψ := Ideal.kerLiftAlg φ
  let r := algebraMap (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H)
  have hcomp : ψ.toRingHom.comp J.toRingHom = Polynomial.mapRingHom r := by
    apply Polynomial.ringHom_ext
    · intro s
      change ψ (Polynomial.eval₂ B.toRingHom x (Polynomial.C s)) = Polynomial.map r (Polynomial.C s)
      erw [Polynomial.eval₂_C, Polynomial.map_C]
      refine Quotient.inductionOn' s ?_
      intro f
      change φ (MvPolynomial.rename (Fin.castAdd e) f) =
        Polynomial.C (algebraMap (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H)
          (Ideal.Quotient.mk V.ideal f))
      rw [hφ]
      rfl
    · change ψ (Polynomial.eval₂ B.toRingHom x Polynomial.X) = Polynomial.map r Polynomial.X
      erw [Polynomial.eval₂_X, Polynomial.map_X]
      change φ (MvPolynomial.X (Fin.natAdd n b)) = Polynomial.X
      exact hb
  have hr : Function.Injective r := IsLocalization.injective (PrincipalCoordinateRing V H)
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (fun h => hH (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  have hJ : Function.Injective J := by
    intro p q hpq
    apply Polynomial.map_injective r hr
    change Polynomial.mapRingHom r p = Polynomial.mapRingHom r q
    rw [← hcomp]
    exact congrArg ψ hpq
  have hlo : Algebra.trdeg ℂ (Polynomial (Poly n ⧸ V.ideal)) ≤
      Algebra.trdeg ℂ (Poly (n + e) ⧸ Γ.ideal) := trdeg_le_of_injective J hJ
  have hhi := trdeg_le_of_injective ψ (Ideal.kerLiftAlg_injective φ)
  rw [polynomial_trdeg_over_base] at hlo hhi
  rw [principalCoordinateRing_trdeg V H hH] at hhi
  have heq : Algebra.trdeg ℂ (Poly (n + e) ⧸ Γ.ideal) =
      Algebra.trdeg ℂ (Poly n ⧸ V.ideal) + 1 := le_antisymm hhi hlo
  rw [← affine_dimension_eq_trdeg Γ, ← affine_dimension_eq_trdeg V] at heq
  exact_mod_cast heq
theorem lineGraphVariety_dimension {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (b : Fin e) (hb : v b = Polynomial.X) :
    (lineGraphVariety V H hH v).dimension = V.dimension + 1 := by
  apply polynomial_graph_dimension V H hH (lineGraphMap V H v) (lineGraphMap_base V H v) b
  simpa only [lineGraphMap, MvPolynomial.aeval_X, Fin.addCases_right] using hb
def polynomialCoordinatePoint {n : ℕ} (V : AffineVariety n) (H : Poly n)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) (t : ℂ) :
    Polynomial (PrincipalCoordinateRing V H) →ₐ[ℂ] ℂ :=
  { toRingHom := Polynomial.eval₂RingHom (principalCoordinatePoint V H z hz hzH).toRingHom t
    commutes' := by intro c; simp }
theorem polynomialCoordinatePoint_C {n : ℕ} (V : AffineVariety n) (H : Poly n)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) (t : ℂ)
    (r : PrincipalCoordinateRing V H) :
    polynomialCoordinatePoint V H z hz hzH t (Polynomial.C r) =
      principalCoordinatePoint V H z hz hzH r := by
  change Polynomial.eval₂ (principalCoordinatePoint V H z hz hzH).toRingHom t (Polynomial.C r) = _
  rw [Polynomial.eval₂_C]
  rfl
theorem polynomialCoordinatePoint_X {n : ℕ} (V : AffineVariety n) (H : Poly n)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) (t : ℂ) :
    polynomialCoordinatePoint V H z hz hzH t Polynomial.X = t := by
  change Polynomial.eval₂ (principalCoordinatePoint V H z hz hzH).toRingHom t Polynomial.X = t
  rw [Polynomial.eval₂_X]
theorem lineGraphVariety_point_of_hom {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (z : Point n) (g : Polynomial (PrincipalCoordinateRing V H) →ₐ[ℂ] ℂ)
    (hbase : ∀ f : Poly n, g (Polynomial.C (principalCoordinateMap V H f)) = MvPolynomial.aeval z f) :
    joinPoints z (fun i => g (v i)) ∈ (lineGraphVariety V H hH v).points := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  have hp := kernelGraphVariety_point (lineGraphMap V H v) g
  have heq : (fun i => g (lineGraphMap V H v (MvPolynomial.X i))) = joinPoints z (fun i => g (v i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lineGraphMap, MvPolynomial.aeval_X, Fin.addCases_left, joinPoints]
      simpa only [MvPolynomial.aeval_X] using hbase (MvPolynomial.X j)
    · simp [lineGraphMap, joinPoints]
  rw [heq] at hp
  exact hp
theorem lineGraphVariety_point {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) (t : ℂ) :
    joinPoints z (fun i => polynomialCoordinatePoint V H z hz hzH t (v i)) ∈
      (lineGraphVariety V H hH v).points := by
  apply lineGraphVariety_point_of_hom V H hH v z (polynomialCoordinatePoint V H z hz hzH t)
  intro f
  rw [polynomialCoordinatePoint_C]
  exact principalCoordinatePoint_map V H z hz hzH f
theorem baseEquation_mem_lineGraph {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (f : Poly n) (hf : f ∈ V.ideal) :
    MvPolynomial.rename (Fin.castAdd e) f ∈ (lineGraphVariety V H hH v).ideal := by
  change lineGraphMap V H v (MvPolynomial.rename (Fin.castAdd e) f) = 0
  rw [lineGraphMap_base]
  have hz : principalCoordinateMap V H f = 0 := by
    change f ∈ RingHom.ker (principalCoordinateMap V H).toRingHom
    rwa [principalCoordinateMap_ker V H hH]
  rw [hz, Polynomial.C_0]
theorem lineGraphVariety_point_containment {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (w : Point (n + e)) (hw : w ∈ (lineGraphVariety V H hH v).points) : firstPoint w ∈ V.points := by
  intro f hf
  have h := hw _ (baseEquation_mem_lineGraph V H hH v f hf)
  rw [MvPolynomial.aeval_rename] at h
  exact h
theorem lineGraphVariety_normalized {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (a : Fin e) (ha : v a = 1) (w : Point (n + e)) (hw : w ∈ (lineGraphVariety V H hH v).points) :
    secondPoint w a = 1 := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  exact kernelGraphVariety_coordinate_eq (lineGraphMap V H v) (Fin.natAdd n a) 1
    (by simp [lineGraphMap, ha]) w hw
theorem graphEquation_mem_lineGraph {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (δ B A : Poly n) (b i : Fin e)
    (hv : Polynomial.C (principalCoordinateMap V H δ) * v i =
      Polynomial.C (principalCoordinateMap V H B) + Polynomial.C (principalCoordinateMap V H A) * v b) :
    graphEquationPolynomial δ B A b i ∈ (lineGraphVariety V H hH v).ideal := by
  change lineGraphMap V H v (graphEquationPolynomial δ B A b i) = 0
  simp only [graphEquationPolynomial, map_sub, map_mul, lineGraphMap_base]
  simp only [lineGraphMap, MvPolynomial.aeval_X, Fin.addCases_right]
  linear_combination hv
theorem lineGraphVariety_graph_coordinate {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (δ B A : Poly n) (b i : Fin e)
    (hv : Polynomial.C (principalCoordinateMap V H δ) * v i =
      Polynomial.C (principalCoordinateMap V H B) + Polynomial.C (principalCoordinateMap V H A) * v b)
    (w : Point (n + e)) (hw : w ∈ (lineGraphVariety V H hH v).points) :
    MvPolynomial.aeval (firstPoint w) δ * secondPoint w i =
      MvPolynomial.aeval (firstPoint w) B + MvPolynomial.aeval (firstPoint w) A * secondPoint w b := by
  have h := hw _ (graphEquation_mem_lineGraph V H hH v δ B A b i hv)
  simp only [graphEquationPolynomial, map_sub, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X] at h
  change MvPolynomial.aeval (firstPoint w) δ * secondPoint w i -
    MvPolynomial.aeval (firstPoint w) B - MvPolynomial.aeval (firstPoint w) A * secondPoint w b = 0 at h
  linear_combination h
def affineLineDirection {n e : ℕ} (V : AffineVariety n) (H δ : Poly n) (B A : Fin e → Poly n) :
    Fin e → Polynomial (PrincipalCoordinateRing V H) :=
  fun i => Polynomial.C (principalCoordinateMap V H (B i) * Ring.inverse (principalCoordinateMap V H δ)) +
    Polynomial.C (principalCoordinateMap V H (A i) * Ring.inverse (principalCoordinateMap V H δ)) * Polynomial.X
theorem affineLineDirection_cleared {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (hδ : δ ∣ H) (B A : Fin e → Poly n) (i : Fin e) :
    Polynomial.C (principalCoordinateMap V H δ) * affineLineDirection V H δ B A i =
      Polynomial.C (principalCoordinateMap V H (B i)) + Polynomial.C (principalCoordinateMap V H (A i)) * Polynomial.X := by
  have hu := principalCoordinateMap_isUnit_of_dvd V H δ hδ
  have hc : Polynomial.C (principalCoordinateMap V H δ) *
      Polynomial.C (Ring.inverse (principalCoordinateMap V H δ)) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  simp only [affineLineDirection, map_mul]
  calc
    _ = Polynomial.C (principalCoordinateMap V H (B i)) *
        (Polynomial.C (principalCoordinateMap V H δ) * Polynomial.C (Ring.inverse (principalCoordinateMap V H δ))) +
      Polynomial.C (principalCoordinateMap V H (A i)) *
        (Polynomial.C (principalCoordinateMap V H δ) * Polynomial.C (Ring.inverse (principalCoordinateMap V H δ))) * Polynomial.X := by ring
    _ = _ := by rw [hc]; ring
theorem affineLineDirection_root_coordinate {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (hδ : δ ∣ H) (B A : Fin e → Poly n) (b : Fin e) (hB : B b = 0) (hA : A b = δ) :
    affineLineDirection V H δ B A b = Polynomial.X := by
  have hu := principalCoordinateMap_isUnit_of_dvd V H δ hδ
  simp [affineLineDirection, hB, hA, Ring.mul_inverse_cancel _ hu]
theorem affineLineDirection_normalized {n e : ℕ} (V : AffineVariety n) (H δ : Poly n)
    (hδ : δ ∣ H) (B A : Fin e → Poly n) (a : Fin e) (hB : B a = δ) (hA : A a = 0) :
    affineLineDirection V H δ B A a = 1 := by
  have hu := principalCoordinateMap_isUnit_of_dvd V H δ hδ
  simp [affineLineDirection, hB, hA, Ring.mul_inverse_cancel _ hu]
theorem affine_line_graph_solution_coverage {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (δ : Poly n) (hδ : δ ∣ H) (B A : Fin e → Poly n)
    (b : Fin e) (hB : B b = 0) (hA : A b = δ)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0)
    (hδz : MvPolynomial.aeval z δ ≠ 0) (d : Point e)
    (hd : ∀ i, MvPolynomial.aeval z δ * d i =
      MvPolynomial.aeval z (B i) + MvPolynomial.aeval z (A i) * d b) :
    joinPoints z d ∈ (lineGraphVariety V H hH (affineLineDirection V H δ B A)).points := by
  let v := affineLineDirection V H δ B A
  let g := polynomialCoordinatePoint V H z hz hzH (d b)
  have hvb : v b = Polynomial.X := affineLineDirection_root_coordinate V H δ hδ B A b hB hA
  have hgX : g Polynomial.X = d b := polynomialCoordinatePoint_X V H z hz hzH _
  have hbase (f : Poly n) : g (Polynomial.C (principalCoordinateMap V H f)) = MvPolynomial.aeval z f := by
    rw [polynomialCoordinatePoint_C]
    exact principalCoordinatePoint_map V H z hz hzH f
  have hpoint := lineGraphVariety_point V H hH v z hz hzH (d b)
  have heq : (fun i => g (v i)) = d := by
    funext i
    apply mul_left_cancel₀ hδz
    have h := congrArg g (affineLineDirection_cleared V H δ hδ B A i)
    simp only [map_mul, map_add, hbase, hgX] at h
    exact h.trans (hd i).symm
  rwa [heq] at hpoint
theorem affine_line_graph_fiber {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (δ : Poly n) (hδ : δ ∣ H) (B A : Fin e → Poly n)
    (b : Fin e) (hB : B b = 0) (hA : A b = δ)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0)
    (hδz : MvPolynomial.aeval z δ ≠ 0) :
    {d : Point e | joinPoints z d ∈ (lineGraphVariety V H hH (affineLineDirection V H δ B A)).points} =
      {d : Point e | ∀ i, MvPolynomial.aeval z δ * d i =
        MvPolynomial.aeval z (B i) + MvPolynomial.aeval z (A i) * d b} := by
  ext d
  constructor
  · intro hd i
    have hvb := affineLineDirection_root_coordinate V H δ hδ B A b hB hA
    have hclear := affineLineDirection_cleared V H δ hδ B A i
    rw [← hvb] at hclear
    have h := lineGraphVariety_graph_coordinate V H hH (affineLineDirection V H δ B A)
      δ (B i) (A i) b i hclear (joinPoints z d) hd
    have hfirst : firstPoint (joinPoints z d) = z := by ext j; simp [firstPoint, joinPoints]
    have hsecond : secondPoint (joinPoints z d) = d := by ext j; simp [secondPoint, joinPoints]
    rwa [hfirst, hsecond] at h
  · intro hd
    exact affine_line_graph_solution_coverage V H hH δ hδ B A b hB hA z hz hzH hδz d hd
theorem graph_solution_set_isAffineLine {e : ℕ} (δ : ℂ) (hδ : δ ≠ 0)
    (B A : Point e) (b : Fin e) (hB : B b = 0) (hA : A b = δ) :
    IsAffineLine {d : Point e | ∀ i, δ * d i = B i + A i * d b} := by
  let u : Point e := fun i => B i / δ
  let v : Point e := fun i => A i / δ
  have hvb : v b = 1 := by dsimp [v]; rw [hA, div_self hδ]
  have hv : v ≠ 0 := by
    intro h
    have hz := congrFun h b
    rw [hvb, Pi.zero_apply] at hz
    exact one_ne_zero hz
  refine ⟨u, v, hv, ?_⟩
  ext d
  constructor
  · intro hd
    refine ⟨d b, ?_⟩
    funext i
    change d i = B i / δ + d b * (A i / δ)
    field_simp
    linear_combination hd i
  · rintro ⟨t, rfl⟩ i
    change δ * (B i / δ + t * (A i / δ)) = B i + A i * (B b / δ + t * (A b / δ))
    rw [hB, hA, zero_div, div_self hδ, zero_add, mul_one]
    field_simp
theorem affine_line_graph_line_fiber {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (δ : Poly n) (hδ : δ ∣ H) (B A : Fin e → Poly n)
    (b : Fin e) (hB : B b = 0) (hA : A b = δ)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0)
    (hδz : MvPolynomial.aeval z δ ≠ 0) :
    IsAffineLine {d : Point e | joinPoints z d ∈
      (lineGraphVariety V H hH (affineLineDirection V H δ B A)).points} := by
  rw [affine_line_graph_fiber V H hH δ hδ B A b hB hA z hz hzH hδz]
  exact graph_solution_set_isAffineLine _ hδz _ _ b (by simp [hB]) (by simp [hA])
theorem lineGraphVariety_section_nonzero {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H)) :
    MvPolynomial.rename (Fin.castAdd e) H ∉ (lineGraphVariety V H hH v).ideal := by
  intro hmem
  change lineGraphMap V H v (MvPolynomial.rename (Fin.castAdd e) H) = 0 at hmem
  rw [lineGraphMap_base, ← map_zero (Polynomial.C : PrincipalCoordinateRing V H →+* _),
    Polynomial.C_injective.eq_iff] at hmem
  have hHmem : H ∈ RingHom.ker (principalCoordinateMap V H).toRingHom := hmem
  rw [principalCoordinateMap_ker V H hH] at hHmem
  exact hH hHmem
theorem smooth_line_tangent_projection_of_equation_kernel {n e : ℕ}
    (V : AffineVariety n) (Γ : AffineVariety (n + e))
    (hV : V.IsIrreducible) (hΓ : Γ.IsIrreducible)
    (hdim : Γ.dimension = V.dimension + 1) (E : List (Poly (n + e)))
    (hlen : E.length = n + e - (V.dimension + 1)) (hE : ∀ f ∈ E, f ∈ Γ.ideal)
    (b : Fin e) (w : Point (n + e)) (hw : w ∈ Γ.points) (hbase : firstPoint w ∈ V.points)
    (hsmooth : V.IsSmoothAt (firstPoint w))
    (hproj : ∀ d ∈ LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin,
      firstPoint d ∈ V.tangentSpace (firstPoint w))
    (hvertical : ∀ d ∈ LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin,
      firstPoint d = 0 → secondPoint d b = 0 → d = 0) :
    Γ.IsSmoothAt w ∧ Γ.tangentSpace w =
      LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin ∧
      (Γ.tangentSpace w).map (basePointProjection n e) = V.tangentSpace (firstPoint w) := by
  let K := LinearMap.ker (TrackA.evaluatedJacobian E w).mulVecLin
  let π := basePointProjection n e
  let T := V.tangentSpace (firstPoint w)
  let πK : K →ₗ[ℂ] T := (π.comp K.subtype).codRestrict T (fun d => hproj d.val d.property)
  let β : Point (n + e) →ₗ[ℂ] ℂ := LinearMap.proj (Fin.natAdd n b)
  let F := πK.prod (β.comp K.subtype)
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    apply Subtype.ext
    apply hvertical d.val d.property
    · exact congrArg Subtype.val (congrArg Prod.fst hd)
    · exact congrArg Prod.snd hd
  have hTdim : Module.finrank ℂ T = V.dimension :=
    hsmooth.2.trans (V.localDimension_eq_dimension _ hV hbase)
  have hKdim : Module.finrank ℂ K ≤ V.dimension + 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hF
    simpa only [Module.finrank_prod, Module.finrank_self, hTdim] using h
  have hk : V.dimension + 1 ≤ n + e := by
    rw [← hdim]
    exact Bridges.affine_dimension_le Γ
  obtain ⟨m, hm, hmw⟩ := jacobian_minor_of_kernel_bound E w (V.dimension + 1) hk hlen hKdim
  have hΓsmooth := smooth_of_jacobian_minor Γ hΓ (V.dimension + 1) hdim E hE m hm w hw hmw
  have htan : Γ.tangentSpace w ≤ K := by
    intro d hd
    apply (evaluatedJacobian_ker_iff E w d).mpr
    intro f hf
    rw [AffineVariety.tangentSpace, Submodule.mem_iInf] at hd
    exact hd ⟨f, hE f hf⟩
  have htandim : Module.finrank ℂ (Γ.tangentSpace w) = V.dimension + 1 := by
    rw [hΓsmooth.2, Γ.localDimension_eq_dimension _ hΓ hw, hdim]
  have heq : Γ.tangentSpace w = K :=
    Submodule.eq_of_le_of_finrank_le htan (by rw [htandim]; exact hKdim)
  have hmap : (Γ.tangentSpace w).map π ≤ T := by
    rintro d ⟨u, hu, rfl⟩
    exact hproj u (htan hu)
  let q := π.comp (Γ.tangentSpace w).subtype
  let r := (β.comp (Γ.tangentSpace w).subtype).comp (LinearMap.ker q).subtype
  have hr : Function.Injective r := by
    intro d d' hd
    apply Subtype.ext
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hvertical (d.val.val - d'.val.val)
      (K.sub_mem (htan d.val.property) (htan d'.val.property))
    · change firstPoint d.val.val - firstPoint d'.val.val = 0
      have hd0 : firstPoint d.val.val = 0 := LinearMap.mem_ker.mp d.property
      have hd'0 : firstPoint d'.val.val = 0 := LinearMap.mem_ker.mp d'.property
      rw [hd0, hd'0, sub_self]
    · change d.val.val (Fin.natAdd n b) - d'.val.val (Fin.natAdd n b) = 0
      exact sub_eq_zero.mpr hd
  have hkerdim : Module.finrank ℂ (LinearMap.ker q) ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hr
  have hrank := LinearMap.finrank_range_add_finrank_ker q
  change Module.finrank ℂ (LinearMap.range (π.comp (Γ.tangentSpace w).subtype)) +
    Module.finrank ℂ (LinearMap.ker q) = Module.finrank ℂ (Γ.tangentSpace w) at hrank
  rw [LinearMap.range_comp, Submodule.range_subtype, htandim] at hrank
  have hmapdim : V.dimension ≤ Module.finrank ℂ ((Γ.tangentSpace w).map π) := by omega
  exact ⟨hΓsmooth, heq, Submodule.eq_of_le_of_finrank_le hmap (by rw [hTdim]; exact hmapdim)⟩
def lineGraphEquations {n e c : ℕ} (g : Fin c → Poly n) (δ : Poly n)
    (B A : Fin e → Poly n) (b : Fin e) : List (Poly (n + e)) :=
  List.ofFn (fun i => MvPolynomial.rename (Fin.castAdd e) (g i)) ++
    ((Finset.univ.erase b).toList.map fun i => graphEquationPolynomial δ (B i) (A i) b i)
theorem lineGraphEquations_base_mem {n e c : ℕ} (g : Fin c → Poly n) (δ : Poly n)
    (B A : Fin e → Poly n) (b : Fin e) (i : Fin c) :
    MvPolynomial.rename (Fin.castAdd e) (g i) ∈ lineGraphEquations g δ B A b := by
  simp only [lineGraphEquations, List.mem_append, List.mem_ofFn]
  exact Or.inl ⟨i, rfl⟩
theorem lineGraphEquations_graph_mem {n e c : ℕ} (g : Fin c → Poly n) (δ : Poly n)
    (B A : Fin e → Poly n) (b i : Fin e) (hi : i ≠ b) :
    graphEquationPolynomial δ (B i) (A i) b i ∈ lineGraphEquations g δ B A b := by
  simp only [lineGraphEquations, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_erase, Finset.mem_univ, and_true]
  exact Or.inr ⟨i, hi, rfl⟩
theorem lineGraphEquations_length {n e c : ℕ} (g : Fin c → Poly n) (δ : Poly n)
    (B A : Fin e → Poly n) (b : Fin e) : (lineGraphEquations g δ B A b).length = c + e - 1 := by
  simp only [lineGraphEquations, List.length_append, List.length_ofFn, List.length_map,
    Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  have := b.isLt
  omega
theorem line_graph_equation_kernel_vertical {n e c : ℕ} (g : Fin c → Poly n)
    (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) (w : Point (n + e))
    (hδ : MvPolynomial.aeval (firstPoint w) δ ≠ 0) (d : Point (n + e))
    (hd : d ∈ LinearMap.ker (TrackA.evaluatedJacobian (lineGraphEquations g δ B A b) w).mulVecLin)
    (hbase : firstPoint d = 0) (hb : secondPoint d b = 0) : d = 0 := by
  have hd' := (evaluatedJacobian_ker_iff _ w d).mp hd
  have hsecond : secondPoint d = 0 := by
    funext i
    by_cases hi : i = b
    · simpa only [hi, Pi.zero_apply] using hb
    · have h := hd' _ (lineGraphEquations_graph_mem g δ B A b i hi)
      rw [differential_graphEquation_vertical δ (B i) (A i) b i w d hbase, hb,
        mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hδ
  funext i
  refine Fin.addCases (fun j => congrFun hbase j) (fun j => congrFun hsecond j) i
theorem line_graph_equation_kernel_projection {n e c : ℕ} (V : AffineVariety n)
    (g : Fin c → Poly n) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e) (w : Point (n + e))
    (htan : V.tangentSpace (firstPoint w) = ⨅ i : Fin c, LinearMap.ker (differential (g i) (firstPoint w)))
    (d : Point (n + e))
    (hd : d ∈ LinearMap.ker (TrackA.evaluatedJacobian (lineGraphEquations g δ B A b) w).mulVecLin) :
    firstPoint d ∈ V.tangentSpace (firstPoint w) := by
  rw [htan, Submodule.mem_iInf]
  intro i
  have h := (evaluatedJacobian_ker_iff _ w d).mp hd _ (lineGraphEquations_base_mem g δ B A b i)
  rwa [differential_base_rename] at h
theorem lineGraphEquations_mem_ideal {n e c : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (v : Fin e → Polynomial (PrincipalCoordinateRing V H))
    (g : Fin c → Poly n) (hg : ∀ i, g i ∈ V.ideal) (δ : Poly n) (B A : Fin e → Poly n) (b : Fin e)
    (hgraph : ∀ i, Polynomial.C (principalCoordinateMap V H δ) * v i =
      Polynomial.C (principalCoordinateMap V H (B i)) + Polynomial.C (principalCoordinateMap V H (A i)) * v b) :
    ∀ f ∈ lineGraphEquations g δ B A b, f ∈ (lineGraphVariety V H hH v).ideal := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact baseEquation_mem_lineGraph V H hH v _ (hg i)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact graphEquation_mem_lineGraph V H hH v δ (B i) (A i) b i (hgraph i)
theorem lineGraphVariety_smooth_tangent {n e c : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (hcodim : V.dimension + c = n) (H : Poly n) (hH : H ∉ V.ideal)
    (v : Fin e → Polynomial (PrincipalCoordinateRing V H)) (b : Fin e) (hb : v b = Polynomial.X)
    (g : Fin c → Poly n) (hg : ∀ i, g i ∈ V.ideal) (δ : Poly n) (B A : Fin e → Poly n)
    (hgraph : ∀ i, Polynomial.C (principalCoordinateMap V H δ) * v i =
      Polynomial.C (principalCoordinateMap V H (B i)) + Polynomial.C (principalCoordinateMap V H (A i)) * v b)
    (w : Point (n + e)) (hw : w ∈ (lineGraphVariety V H hH v).points)
    (hsmooth : V.IsSmoothAt (firstPoint w))
    (htan : V.tangentSpace (firstPoint w) = ⨅ i : Fin c, LinearMap.ker (differential (g i) (firstPoint w)))
    (hδ : MvPolynomial.aeval (firstPoint w) δ ≠ 0) :
    let Γ := lineGraphVariety V H hH v
    Γ.IsSmoothAt w ∧ Γ.tangentSpace w =
      LinearMap.ker (TrackA.evaluatedJacobian (lineGraphEquations g δ B A b) w).mulVecLin ∧
      (Γ.tangentSpace w).map (basePointProjection n e) = V.tangentSpace (firstPoint w) := by
  let Γ := lineGraphVariety V H hH v
  let E := lineGraphEquations g δ B A b
  apply smooth_line_tangent_projection_of_equation_kernel V Γ
    (show V.IsIrreducible from (inferInstance : V.ideal.IsPrime))
    (lineGraphVariety_irreducible V H hH v) (lineGraphVariety_dimension V H hH v b hb) E
  · rw [lineGraphEquations_length]
    have := b.isLt
    omega
  · exact lineGraphEquations_mem_ideal V H hH v g hg δ B A b hgraph
  · exact hw
  · exact lineGraphVariety_point_containment V H hH v w hw
  · exact hsmooth
  · exact line_graph_equation_kernel_projection V g δ B A b w htan
  · exact line_graph_equation_kernel_vertical g δ B A b w hδ
theorem line_horizontal_tangent_of_tests {e c : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (g : Fin c → Poly (skewDim e)) (W : Fin e → Fin e → Poly (skewDim e)) (a b : Fin e)
    (w : Point (skewDim e + e))
    (htan : Γ.tangentSpace w = LinearMap.ker
      (TrackA.evaluatedJacobian (lineGraphEquations g (W a b) (fun l => W l b) (fun l => W a l) b) w).mulVecLin)
    (hbase : V.tangentSpace (firstPoint w) = ⨅ l : Fin c, LinearMap.ker (differential (g l) (firstPoint w)))
    (hδ : MvPolynomial.aeval (firstPoint w) (W a b) ≠ 0)
    (hgraph : ∀ l, MvPolynomial.aeval (firstPoint w) (W l b) +
      secondPoint w b * MvPolynomial.aeval (firstPoint w) (W a l) =
        MvPolynomial.aeval (firstPoint w) (W a b) * secondPoint w l)
    (i j : Fin e)
    (hkernel : C.decode.symm (normalizedKernelPair a (secondPoint w) i j) ∈ V.tangentSpace (firstPoint w))
    (hfirst : ∀ l, (firstHorizontalTest C W a b i j l).eval₂
      (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) = 0) :
    joinPoints (C.decode.symm (normalizedKernelPair a (secondPoint w) i j)) 0 ∈ Γ.tangentSpace w := by
  let d := C.decode.symm (normalizedKernelPair a (secondPoint w) i j)
  let u := joinPoints d (0 : Point e)
  have hufirst : firstPoint u = d := by ext l; simp [u, firstPoint, joinPoints]
  have husecond : secondPoint u = 0 := by ext l; simp [u, secondPoint, joinPoints]
  have hg : ∀ l : Fin c, differential (g l) (firstPoint w) d = 0 := by
    rw [hbase, Submodule.mem_iInf] at hkernel
    exact hkernel
  have hF (l : Fin e) : differential (W l b + MvPolynomial.C (secondPoint w b) * W a l -
      MvPolynomial.C (secondPoint w l) * W a b) (firstPoint w) d = 0 := by
    have h := hfirst l
    rw [eval_firstHorizontalTest C W a b i j l (firstPoint w) (secondPoint w) hgraph] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hδ)
  rw [htan]
  apply (evaluatedJacobian_ker_iff _ w u).mpr
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hf
    rw [differential_base_rename, hufirst]
    exact hg l
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    rw [differential_graphEquation_horizontal (W a b) (W l b) (W a l) b l w u husecond,
      hufirst, hF l, neg_zero]
theorem codimension_one_of_proportional_differentials {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hcodim : V.dimension + c = n) (hc : 0 < c)
    (g : Fin c → Poly n) (x : Point n) (hx : x ∈ V.points) (hsmooth : V.IsSmoothAt x)
    (htan : V.tangentSpace x = ⨅ i : Fin c, LinearMap.ker (differential (g i) x))
    (α : Point n →ₗ[ℂ] ℂ) (s : Fin c → ℂ) (hprop : ∀ i, differential (g i) x = s i • α) : c = 1 := by
  have hker : LinearMap.ker α ≤ V.tangentSpace x := by
    intro d hd
    rw [htan, Submodule.mem_iInf]
    intro i
    rw [LinearMap.mem_ker, hprop i, LinearMap.smul_apply, LinearMap.mem_ker.mp hd, smul_zero]
  have hTdim : Module.finrank ℂ (V.tangentSpace x) = V.dimension :=
    hsmooth.2.trans (V.localDimension_eq_dimension x hV hx)
  have hKdim : Module.finrank ℂ (LinearMap.ker α) ≤ V.dimension := by
    rw [← hTdim]
    exact Submodule.finrank_mono hker
  have hRdim : Module.finrank ℂ (LinearMap.range α) ≤ 1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range α)
  have hdim := LinearMap.finrank_range_add_finrank_ker α
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega
theorem differential_proportional_of_normalPolynomial {e c : ℕ} (C : SkewCoordinates e)
    (g : Fin c → Poly (skewDim e)) (f : Poly (skewDim e)) (x : Point (skewDim e)) (s : Fin c → ℂ)
    (hprop : ∀ l i j, MvPolynomial.aeval x (normalPolynomial C (g l) i j) =
      s l * MvPolynomial.aeval x (normalPolynomial C f i j)) :
    ∀ l, differential (g l) x = s l • differential f x := by
  intro l
  have hrel : (differential (g l) x).comp C.decode.symm.toLinearMap =
      s l • ((differential f x).comp C.decode.symm.toLinearMap) := by
    apply normalCoordinates_injective e
    funext i j
    change normalCoordinates ((differential (g l) x).comp C.decode.symm.toLinearMap) i j =
      s l * normalCoordinates ((differential f x).comp C.decode.symm.toLinearMap) i j
    rw [← eval_normalPolynomial, ← eval_normalPolynomial]
    exact hprop l i j
  apply LinearMap.ext
  intro d
  have h := LinearMap.congr_fun hrel (C.decode d)
  change differential (g l) x (C.decode.symm (C.decode d)) =
    s l • differential f x (C.decode.symm (C.decode d)) at h
  rw [C.decode.symm_apply_apply] at h
  exact h
set_option maxHeartbeats 1200000 in
theorem line_chart_codimension_one {e c : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible) (hcodim : V.dimension + c = skewDim e) (hc : 0 < c)
    (g : Fin c → Poly (skewDim e)) (f : Poly (skewDim e)) (x : Point (skewDim e))
    (hx : x ∈ V.points) (hsmooth : V.IsSmoothAt x)
    (htan : V.tangentSpace x = ⨅ i : Fin c, LinearMap.ker (differential (g i) x)) (a b : Fin e)
    (hδ : MvPolynomial.aeval x (normalPolynomial C f a b) ≠ 0)
    (hself : ∀ i j, directionResidualConstant
      (fun k l => MvPolynomial.aeval x (normalPolynomial C f k l))
      (fun k l => MvPolynomial.aeval x (normalPolynomial C f k l)) a b i j = 0)
    (hzero : ∀ t : Fin c, ∀ i j, directionResidualConstant
      (fun k l => MvPolynomial.aeval x (normalPolynomial C f k l))
      (fun k l => MvPolynomial.aeval x (normalPolynomial C (g t) k l)) a b i j = 0)
    (hlinear : ∀ t : Fin c, ∀ i j, directionResidualLinear
      (fun k l => MvPolynomial.aeval x (normalPolynomial C f k l))
      (fun k l => MvPolynomial.aeval x (normalPolynomial C (g t) k l)) a b i j = 0) : c = 1 := by
  let s : Fin c → ℂ := fun l => MvPolynomial.aeval x (normalPolynomial C (g l) a b) /
    MvPolynomial.aeval x (normalPolynomial C f a b)
  apply codimension_one_of_proportional_differentials V hV hcodim hc g x hx hsmooth htan
    (differential f x) s
  apply differential_proportional_of_normalPolynomial C g f x s
  intro l i j
  change MvPolynomial.aeval x (normalPolynomial C (g l) i j) =
    (MvPolynomial.aeval x (normalPolynomial C (g l) a b) /
      MvPolynomial.aeval x (normalPolynomial C f a b)) * MvPolynomial.aeval x (normalPolynomial C f i j)
  exact direction_line_normals_proportional (K := ℂ)
    (fun k l => MvPolynomial.aeval x (normalPolynomial C f k l))
    (fun k j => MvPolynomial.aeval x (normalPolynomial C (g l) k j))
    a b hδ hself (hzero l) (hlinear l) i j
theorem eval_nonzero_of_dvd {n : ℕ} (f H : Poly n) (hf : f ∣ H) (z : Point n)
    (hH : MvPolynomial.aeval z H ≠ 0) : MvPolynomial.aeval z f ≠ 0 := by
  obtain ⟨q, rfl⟩ := hf
  rw [map_mul] at hH
  exact (mul_ne_zero_iff.mp hH).1
theorem exists_principal_open_point {n : ℕ} (V : AffineVariety n) (H : Poly n)
    (hH : H ∉ V.ideal) : ∃ z ∈ V.points, MvPolynomial.aeval z H ≠ 0 := by
  by_contra hn
  push_neg at hn
  apply hH
  rw [← V.vanishingIdeal_points]
  exact hn
theorem map_coordinate_zero_at_point {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (p : Polynomial (Poly n)) (hp : p.map (coordinateMap V) = 0)
    (z : Point n) (hz : z ∈ V.points) : p.map (MvPolynomial.aeval z).toRingHom = 0 := by
  ext r
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  have h := congrArg (fun q : Polynomial (CarrierField V) => q.coeff r) hp
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h
  exact hz _ ((coordinateMap_eq_zero_iff V _).mp h)
theorem eval_parameter_zero_at_point {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (p : Polynomial (Poly n)) (hp : p.map (coordinateMap V) = 0)
    (z : Point n) (hz : z ∈ V.points) (t : ℂ) : p.eval₂ (MvPolynomial.aeval z).toRingHom t = 0 := by
  have h := map_coordinate_zero_at_point V p hp z hz
  have he : p.eval₂ (MvPolynomial.aeval z).toRingHom t =
      (p.map (MvPolynomial.aeval z).toRingHom).eval t := (Polynomial.eval_map _ _).symm
  rw [he, h, Polynomial.eval_zero]
theorem residual_mapped_zero_at_point {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (W U : Fin e → Fin e → Poly n) (a b i j : Fin e)
    (hzero : (residualParameterPolynomial W U a b i j).map (coordinateMap V) = 0)
    (z : Point n) (hz : z ∈ V.points) :
    directionResidualConstant (fun k l => MvPolynomial.aeval z (W k l))
      (fun k l => MvPolynomial.aeval z (U k l)) a b i j = 0 ∧
    directionResidualLinear (fun k l => MvPolynomial.aeval z (W k l))
      (fun k l => MvPolynomial.aeval z (U k l)) a b i j = 0 := by
  have h0 := eval_parameter_zero_at_point V _ hzero z hz 0
  have h1 := eval_parameter_zero_at_point V _ hzero z hz 1
  rw [eval_residualParameterPolynomial, zero_mul, add_zero] at h0
  rw [eval_residualParameterPolynomial, one_mul, h0, zero_add] at h1
  exact ⟨h0, h1⟩
theorem directionGraph_of_cleared_equations {e : ℕ} (W : Fin e → Fin e → ℂ)
    (a b : Fin e) (hδ : W a b ≠ 0) (v : Point e)
    (hgraph : ∀ i, W a b * v i = W i b + W a i * v b) : v = directionGraph W a b (v b) := by
  funext i
  dsimp [directionGraph]
  apply (eq_div_iff hδ).mpr
  have h := hgraph i
  linear_combination h
theorem normalized_kernel_tangent_of_constraints {e c : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (g : Fin c → Poly (skewDim e)) (x : Point (skewDim e))
    (htan : V.tangentSpace x = ⨅ l : Fin c, LinearMap.ker (differential (g l) x))
    (a : Fin e) (v : Point e) (hva : v a = 1)
    (hconstraints : ∀ l, SkewChartConstraints (fun i j => MvPolynomial.aeval x (normalPolynomial C (g l) i j)) a v)
    (i j : Fin e) : C.decode.symm (normalizedKernelPair a v i j) ∈ V.tangentSpace x := by
  rw [htan, Submodule.mem_iInf]
  intro l
  let α := (differential (g l) x).comp C.decode.symm.toLinearMap
  have hc : SkewChartConstraints (normalCoordinates α) a v := by
    simpa only [eval_normalPolynomial] using hconstraints l
  have hker := (annihilates_skew_kernel_iff α a v hva).mpr hc
  have hd : normalizedKernelPair a v i j ∈ LinearMap.ker (alternatingEvaluation v) :=
    normalizedDirectionPullback_eval_zero a v hva (coordinateSkewPair e i j)
  exact hker hd
theorem point_mem_cut_iff {n : ℕ} (V : AffineVariety n) (f : Poly n) (x : Point n) :
    x ∈ (V.cut f).points ↔ x ∈ V.points ∧ MvPolynomial.aeval x f = 0 := by
  have hle : V.ideal ⊔ Ideal.span {f} ≤ (V.cut f).ideal := Ideal.le_radical
  constructor
  · intro hx
    refine ⟨fun g hg => hx g (hle ((le_sup_left : V.ideal ≤ V.ideal ⊔ Ideal.span {f}) hg)), ?_⟩
    exact hx f (hle ((le_sup_right : Ideal.span {f} ≤ V.ideal ⊔ Ideal.span {f})
      (Ideal.subset_span (Set.mem_singleton f))))
  · rintro ⟨hx, hf⟩
    have hker : V.ideal ⊔ Ideal.span {f} ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
      apply sup_le
      · exact hx
      · apply Ideal.span_le.mpr
        intro g hg
        have heq := Set.mem_singleton_iff.mp hg
        subst g
        exact hf
    intro g hg
    obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.mp hg
    have hz : MvPolynomial.aeval x g ^ r = 0 := by
      rw [← map_pow]
      exact hker hr
    exact eq_zero_of_pow_eq_zero hz
theorem rulingIncidence_restrict_bound {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H G : Poly (skewDim e)) (a : Fin e) (j M N : ℕ)
    (F : IsRulingIncidence C V Γ H a j M) (hHG : H ∣ G) (hG : G ∉ V.ideal)
    (hMN : M ≤ N) (hN : 1 ≤ N) : IsRulingIncidence C V Γ G a j N := by
  have hworking : workingPoints V G ⊆ workingPoints V H := by
    intro z hz
    exact ⟨hz.1, eval_nonzero_of_dvd H G hHG z hz.2⟩
  have hruling : rulingPoints Γ G ⊆ rulingPoints Γ H := by
    intro w hw
    exact ⟨hw.1, eval_nonzero_of_dvd H G hHG (firstPoint w) hw.2⟩
  have himage : parameterImage C Γ G ⊆ parameterImage C Γ H := by
    rintro p ⟨z,v,hz,hv,hp⟩
    exact ⟨z,v,hruling hz,hv,hp⟩
  refine
    { variety_irreducible := F.variety_irreducible
      incidence_irreducible := F.incidence_irreducible
      nonzero_section := hG
      fiber_cases := F.fiber_cases
      bound_positive := hN
      incidence_dimension := F.incidence_dimension
      normalized := F.normalized
      point_containment := F.point_containment
      dominant := fun z hz => F.dominant z (hworking hz)
      smooth := fun w hw => F.smooth w (hruling hw)
      finite_fiber := fun hj z hz => ⟨(F.finite_fiber hj z (hworking hz)).1,
        (F.finite_fiber hj z (hworking hz)).2.trans hMN⟩
      line_fiber := fun hj z hz => F.line_fiber hj z (hworking hz)
      codimension_one := F.codimension_one
      actual_flats := fun z v hz hv => F.actual_flats z v (hruling hz) hv
      full_parameter_fibers := ?_ }
  intro p hp z hz
  have h := F.full_parameter_fibers p (himage hp) z (hworking hz)
  constructor
  · intro hflat
    obtain ⟨v,hv,hv0,hp⟩ := h.mp hflat
    refine ⟨v, ⟨hv.1, ?_⟩, hv0, hp⟩
    have hfirst : firstPoint (joinPoints z v) = z := by ext i; simp [firstPoint,joinPoints]
    rw [hfirst]
    exact hz.2
  · rintro ⟨v,hv,hv0,hp⟩
    exact h.mpr ⟨v,hruling hv,hv0,hp⟩
theorem ruling_lifted_section_nonzero {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (j N : ℕ) (F : IsRulingIncidence C V Γ H a j N) :
    MvPolynomial.rename (Fin.castAdd e) H ∉ Γ.ideal := by
  obtain ⟨z,hz,hzH⟩ := exists_principal_open_point V H F.nonzero_section
  obtain ⟨v,hv⟩ := F.dominant z ⟨hz,hzH⟩
  intro hmem
  have hx : joinPoints z v ∈ Γ.points := hv
  have he := hx _ hmem
  rw [MvPolynomial.aeval_rename] at he
  change MvPolynomial.aeval (firstPoint (joinPoints z v)) H = 0 at he
  have hfirst : firstPoint (joinPoints z v) = z := by ext i; simp [firstPoint,joinPoints]
  rw [hfirst] at he
  exact hzH he
theorem ruling_parameter_closure_irreducible {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (j N : ℕ) (F : IsRulingIncidence C V Γ H a j N) :
    (parameterClosure C Γ H).IsIrreducible :=
  parameterClosure_irreducible_of_normalized C Γ F.incidence_irreducible H
    (ruling_lifted_section_nonzero C V Γ H a j N F) a F.normalized
structure ControlledChart {e : ℕ} (C : SkewCoordinates e) (V : AffineVariety (skewDim e))
    (a : Fin e) (M : ℕ) (L : ℝ) where
  exceptional : Poly (skewDim e)
  section_nonzero : exceptional ∉ V.ideal
  section_degree : (exceptional.totalDegree : ℝ) ≤ L
  size : ℕ
  size_bound : size ≤ M
  incidences : Fin size → AffineVariety (skewDim e + e)
  fiber_dimensions : Fin size → ℕ
  properties : ∀ i, IsRulingIncidence C V (incidences i) exceptional a (fiber_dimensions i) M
  coverage : ∀ p ∈ affineParameters e, firstPoint p.rep a ≠ 0 → evaluationFlat C p ⊆ V.points →
    evaluationFlat C p ⊆ (V.cut exceptional).points ∨ ∃ i, p ∈ parameterImage C (incidences i) exceptional
theorem controlled_chart_union {e : ℕ} (C : SkewCoordinates e) (V : AffineVariety (skewDim e))
    (hV : V.IsIrreducible) (M : ℕ) (L : ℝ) (F : ∀ a : Fin e, ControlledChart C V a M L) :
    Nonempty (ControlledRulings C V ((e + 1) * M + 1) ((e : ℝ) * L)) := by
  letI : V.ideal.IsPrime := hV
  let H := ∏ a : Fin e, (F a).exceptional
  have hH : H ∉ V.ideal := by
    intro hmem
    have hz := (coordinateMap_eq_zero_iff V H).mpr hmem
    have hproper (a : Fin e) : coordinateMap V (F a).exceptional ≠ 0 := by
      intro ha
      exact (F a).section_nonzero ((coordinateMap_eq_zero_iff V _).mp ha)
    dsimp [H] at hz
    rw [map_prod] at hz
    exact (Finset.prod_ne_zero_iff.mpr (fun a ha => hproper a)) hz
  have hHdeg : (H.totalDegree : ℝ) ≤ (e : ℝ) * L := by
    have hnat := MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin e)) (fun a => (F a).exceptional)
    have hreal : (H.totalDegree : ℝ) ≤ ∑ a : Fin e, ((F a).exceptional.totalDegree : ℝ) := by exact_mod_cast hnat
    apply hreal.trans
    have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin e))) => (F a).section_degree)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
  have hdiv (a : Fin e) : (F a).exceptional ∣ H := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  let I := Σ a : Fin e, Fin (F a).size
  let s := Fintype.card I
  let η : Fin s ≃ I := (Fintype.equivFin I).symm
  let N := (e + 1) * M + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hMN : M ≤ N := by dsimp [N]; nlinarith
  have hs : s ≤ N := by
    have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin e))) => (F a).size_bound)
    have hcard : s ≤ e * M := by simpa [s,I,Fintype.card_sigma] using hsum
    dsimp [N]
    nlinarith
  have hprops (i : Fin s) : IsRulingIncidence C V ((F (η i).1).incidences (η i).2)
      H (η i).1 ((F (η i).1).fiber_dimensions (η i).2) N :=
    rulingIncidence_restrict_bound C V _ _ H _ _ M N ((F (η i).1).properties (η i).2)
      (hdiv (η i).1) hH hMN hN
  refine ⟨
    { exceptional := H
      section_nonzero := hH
      section_degree := hHdeg
      size := s
      size_bound := hs
      incidences := fun i => (F (η i).1).incidences (η i).2
      charts := fun i => (η i).1
      fiber_dimensions := fun i => (F (η i).1).fiber_dimensions (η i).2
      properties := hprops
      parameter_irreducible := ?_
      coverage := ?_ }⟩
  · intro i
    exact ruling_parameter_closure_irreducible C V _ H _ _ N (hprops i)
  · intro p hp hflat
    by_cases hcut : evaluationFlat C p ⊆ (V.cut H).points
    · exact Or.inl hcut
    have hpoint : ∃ z ∈ evaluationFlat C p, MvPolynomial.aeval z H ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hcut
      intro z hz
      exact (point_mem_cut_iff V H z).mpr ⟨hflat hz, hn z hz⟩
    obtain ⟨z,hz,hzH⟩ := hpoint
    have ha : ∃ a : Fin e, firstPoint p.rep a ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hp.2
      exact funext hn
    obtain ⟨a,ha⟩ := ha
    have hzHa := eval_nonzero_of_dvd (F a).exceptional H (hdiv a) z hzH
    rcases (F a).coverage p hp ha hflat with hbad | hgood
    · exact (hzHa ((point_mem_cut_iff V (F a).exceptional z).mp (hbad hz)).2).elim
    · obtain ⟨k,hk⟩ := hgood
      let i := η.symm ⟨a,k⟩
      have hη : η i = ⟨a,k⟩ := η.apply_symm_apply _
      have hfull := ((F a).properties k).full_parameter_fibers p hk z ⟨hflat hz,hzHa⟩
      obtain ⟨v,hv,hv0,hparam⟩ := hfull.mp hz
      refine Or.inr ⟨i, ?_⟩
      change p ∈ parameterImage C ((F (η i).1).incidences (η i).2) H
      rw [hη]
      refine ⟨z,v,⟨hv.1,?_⟩,hv0,hparam⟩
      have hfirst : firstPoint (joinPoints z v) = z := by ext j; simp [firstPoint,joinPoints]
      rw [hfirst]
      exact hzH
end
end MBRec
end TrackB
end DistinctDistances
end
