import Mathlib
import Conjectures.Erdos.P1083.Part042
import Conjectures.Erdos.P1083.Part054

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.RegularityBudget
noncomputable section
namespace DistinctDistances.SparseCones
noncomputable section
open scoped Classical
def CurveRegularityCertificate {n : ℕ} (F bad : ProjectiveFamily.Family (n + 1))
    (E : List (Poly (n + 1))) (g : Poly (n + 1)) (C D : ℕ) : Prop :=
  bad ⊆ F ∧
  (∀ f ∈ E, f ∈ (ProjectiveFamily.locus F).ideal ∧ f.IsHomogeneous D) ∧
  g.totalDegree ≤ C * D ∧
  (∀ V ∈ F, V ∉ bad → g ∉ V.ideal) ∧
  ∀ p ∈ (ProjectiveFamily.locus F).points, MvPolynomial.eval p.rep g ≠ 0 →
    TrackA.SameGermAt (TrackA.equationLocus E) (ProjectiveFamily.locus F).affineCone p.rep ∧
    (TrackA.equationLocus E).IsSmoothAt p.rep ∧
    (TrackA.equationLocus E).localDimension p.rep = 2 ∧
    ∀ V ∈ F, ∀ W ∈ F, p ∈ V → p ∈ W → V = W
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackD.TripleNonlinearity
noncomputable section
namespace DistinctDistances.TrackD
open scoped Classical
noncomputable section
variable {d : ℕ}
theorem nonlinear_curve_not_contained_in_line (X : AffineVariety d)
    (hX : IsCurve X) (hnl : ¬ IsLine X)
    (L : AffineSubspace ℂ (Point d)) (hL : Module.finrank ℂ L.direction = 1) :
    ¬ X.points ⊆ L := by
  intro hsub
  have hspan : complexSpan X ≤ L := affineSpan_le.mpr hsub
  have hle := Submodule.finrank_mono (AffineSubspace.direction_le hspan)
  have hge := GeoRadial.nonlinear_span_ge_two X hX hnl
  rw [hL] at hle
  omega
theorem nonlinear_curves_generic_nontangency (X Y : AffineVariety d)
    (hX : IsCurve X) (hY : IsCurve Y) (hnlX : ¬ IsLine X) (hnlY : ¬ IsLine Y) :
    ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y) := by
  exact curve_generic_nontangency X Y hX hY
    (nonlinear_curve_not_contained_in_line X hX hnlX)
    (nonlinear_curve_not_contained_in_line Y hY hnlY)
theorem nonlinear_curve_general_viewpoint_centers_separated
    (X : AffineVariety 3) (hX : IsCurve X) (hnl : ¬ IsLine X) (Pc : Finset (Point 3)) :
    ForGeneralPoint X (fun v =>
      (∀ p ∈ Pc, v ≠ p) ∧ ∀ p ∈ Pc, ∀ q ∈ Pc, p ≠ q →
        ∀ (hp : p ≠ v) (hq : q ≠ v), radialProjection v p hp ≠ radialProjection v q hq) := by
  exact general_viewpoint_centers_separated X hX.1
    (Bridges.curve_points_infinite X hX.1 hX.2).nonempty
    (nonlinear_curve_not_contained_in_line X hX hnl) Pc
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackB.NormalizedImageSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
theorem bflat_rationalPoint_one {n m : ℕ} (F : Fin m → Poly n) (x : Point n) :
    TrackD.rationalPoint F 1 x = fun i => MvPolynomial.aeval x (F i) := by
  ext i
  simp only [TrackD.rationalPoint, map_one, div_one, MvPolynomial.aeval_eq_eval]
theorem bflat_aeval_subst {n m : ℕ} (F : Fin m → Poly n) (H : Poly m) (x : Point n) :
    MvPolynomial.aeval x (MvPolynomial.aeval F H) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval x (F i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, MvPolynomial.aeval_X, hp]
def bflat_identityPolynomials (m : ℕ) : Fin m → Poly m := fun i => MvPolynomial.X i
theorem bflat_rep_vanish {m : ℕ} (V : ProjectiveVariety m) (G : Poly m)
    (hG : G ∈ V.ideal) (v : Point m) (hv : v ≠ 0)
    (hp : Projectivization.mk ℂ v hv ∈ V.points) :
    MvPolynomial.aeval v G = 0 := by
  have hcomp : ∀ d, MvPolynomial.aeval v
      (MvPolynomial.homogeneousComponent d G) = 0 := by
    intro d
    have hmem : MvPolynomial.homogeneousComponent d G ∈ V.ideal :=
      MvPolynomial.homogeneousComponent_mem_of_mem V.isHomogeneous hG d
    have hz := hp v hv rfl
    exact MvPolynomial.mem_zeroLocus_iff.mp hz _ hmem
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro d _
  exact hcomp d
theorem normalized_polynomial_image_geometry {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n) (a : Fin m)
    (hnorm : ∀ x ∈ X.points, MvPolynomial.aeval x (F a) = 1) :
    (TrackD.rationalImage X F 1).IsIrreducible ∧
      (TrackD.rationalImage X F 1).dimension =
        (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).dimension ∧
      ∀ y ∈ (TrackD.rationalImage X F 1).points, y a = 1 := by
  set W : AffineVariety m := TrackD.rationalImage X F 1 with hWdef
  obtain ⟨x₀, hx₀, hgx₀⟩ : ∃ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    rw [← X.vanishingIdeal_points]
    exact MvPolynomial.mem_vanishingIdeal_iff.mpr h
  have h1 : (1 : Poly n) ∉ X.ideal := by
    intro hmem
    rw [← X.vanishingIdeal_points] at hmem
    have hz := MvPolynomial.mem_vanishingIdeal_iff.mp hmem x₀ hx₀
    simpa using hz
  have hWirr : W.IsIrreducible :=
    TrackD.rational_image_irreducible X hX F 1 h1
  have heval1 : ∀ x : Point n, MvPolynomial.eval x (1 : Poly n) ≠ 0 := by
    intro x
    simp
  have hWideal : W.ideal =
      MvPolynomial.vanishingIdeal ℂ {y | ∃ x ∈ X, MvPolynomial.eval x (1 : Poly n) ≠ 0 ∧
        TrackD.rationalPoint F 1 x = y} := rfl
  have hnormPt : ∀ y ∈ W.points, y a = 1 := by
    have hXa : (MvPolynomial.X a - MvPolynomial.C 1 : Poly m) ∈ W.ideal := by
      rw [hWideal]
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro y ⟨x, hx, hgx, rfl⟩
      have hFa : MvPolynomial.aeval x (F a) = 1 := hnorm x hx
      rw [bflat_rationalPoint_one]
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, hFa, sub_self]
    intro y hy
    have hz := (TrackD.mem_ideal_iff_eval_zero W _).mp hXa y hy
    have hsub : y a - 1 = 0 := by simpa using hz
    exact sub_eq_zero.mp hsub
  have hW1 : (1 : Poly m) ∉ W.ideal := by
    intro hmem
    have hx₀X : x₀ ∈ X := hx₀
    have hy₀ : TrackD.rationalPoint F 1 x₀ ∈ W.points :=
      TrackD.rationalPoint_mem_image X F 1 x₀ hx₀X (heval1 x₀)
    have hz := (TrackD.mem_ideal_iff_eval_zero W _).mp hmem _ hy₀
    simpa using hz
  have hId : ∀ y ∈ W.points, MvPolynomial.aeval y (1 : Poly m) ≠ 0 →
      (fun i => MvPolynomial.aeval y (bflat_identityPolynomials m i)) ≠ 0 := by
    intro y hy _
    have hay : y a = 1 := hnormPt y hy
    intro hzero
    have hya : y a = 0 := by
      have hcon := congrFun hzero a
      simpa [bflat_identityPolynomials, MvPolynomial.aeval_X] using hcon
    rw [hay] at hya
    exact one_ne_zero hya
  have hfib0 : ∀ p ∈ polynomialProjectiveImage W 1 (bflat_identityPolynomials m),
      (AffineVariety.closure
        (polynomialProjectiveFiber W 1 (bflat_identityPolynomials m) p)).dimension = 0 := by
    intro p hp
    obtain ⟨y₀, hy₀, hg1, hF0, hmk⟩ := hp
    have hcoords0 : (fun i => MvPolynomial.aeval y₀ (bflat_identityPolynomials m i)) = y₀ := by
      ext i
      simp only [bflat_identityPolynomials, MvPolynomial.aeval_X]
    have hay₀ : y₀ a = 1 := hnormPt y₀ hy₀
    have hy0ne : y₀ ≠ 0 := by rwa [hcoords0] at hF0
    have hmk' : Projectivization.mk ℂ y₀ hy0ne = p := by
      simpa only [hcoords0] using hmk
    have hset : polynomialProjectiveFiber W 1 (bflat_identityPolynomials m) p = {y₀} := by
      ext z
      constructor
      · rintro ⟨hz, _, hFz, hmkz⟩
        have hcoordsz : (fun i => MvPolynomial.aeval z (bflat_identityPolynomials m i)) = z := by
          ext i
          simp only [bflat_identityPolynomials, MvPolynomial.aeval_X]
        have hzne0 : z ≠ 0 := by rwa [hcoordsz] at hFz
        have hmkz' : Projectivization.mk ℂ z hzne0 = p := by
          simpa only [hcoordsz] using hmkz
        have hzz : Projectivization.mk ℂ z _ = Projectivization.mk ℂ y₀ _ :=
          hmkz'.trans hmk'.symm
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hzz
        have hza : z a = 1 := hnormPt z hz
        have hsmul : (u : ℂ) • y₀ = z := by simpa [Units.smul_def] using hu
        have hu1 : (u : ℂ) = 1 := by
          have hcon := congrFun hsmul a
          simpa [Pi.smul_apply, smul_eq_mul, hay₀, hza] using hcon
        have hyz : y₀ = z := by
          have h1u : (1 : ℂ) • y₀ = z := by rw [← hu1]; exact hsmul
          simpa using h1u
        exact Set.mem_singleton_iff.mpr hyz.symm
      · intro hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨hy₀, hg1, hF0, hmk⟩
    rw [hset]
    let φ : Point 0 →ₗ[ℂ] Point m := 0
    have hφ : Function.Injective φ := fun _ _ _ => Subsingleton.elim _ _
    have hset0 : {x | ∃ t : Point 0, x = y₀ + φ t ∧
        MvPolynomial.aeval x (1 : Poly m) ≠ 0} = ({y₀} : Set (Point m)) := by
      ext x
      constructor
      · rintro ⟨t, hx, hg⟩
        apply Set.mem_singleton_iff.mpr
        simpa only [φ, LinearMap.zero_apply, add_zero] using hx
      · intro hx
        have hx' : x = y₀ := Set.mem_singleton_iff.mp hx
        subst x
        exact ⟨0, by simp [φ], by simp⟩
    have hzero := Request.affine_linear_principal_open_dimension y₀ φ hφ
      (1 : Poly m) 0 (by simp [φ])
    rw [hset0] at hzero
    exact hzero
  have hdimW := Request.polynomial_projective_image_dimension W hWirr 1 hW1
    (bflat_identityPolynomials m) hId (d := 0) hfib0
  have hPirr : (ProjectiveVariety.closure
      (polynomialProjectiveImage X g F)).IsIrreducible :=
    polynomialProjectiveImage_irreducible X hX g hg F (by
      intro x hx _
      intro hzero
      have hcon := congrFun hzero a
      rw [hnorm x hx] at hcon
      simpa using hcon)
  have hQirr : (ProjectiveVariety.closure
      (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).IsIrreducible :=
    polynomialProjectiveImage_irreducible W hWirr 1 hW1
      (bflat_identityPolynomials m) (by
        intro y hy _
        have hyc : (fun i => MvPolynomial.aeval y (bflat_identityPolynomials m i)) = y := by
          ext i
          simp only [bflat_identityPolynomials, MvPolynomial.aeval_X]
        rw [hyc]
        have hay : y a = 1 := hnormPt y hy
        intro hzero
        rw [hzero] at hay
        simp at hay)
  have hTsub : polynomialProjectiveImage X g F ⊆
      polynomialProjectiveImage W 1 (bflat_identityPolynomials m) := by
    rintro p ⟨x, hx, hxg, hF, hmk⟩
    have hxX : x ∈ X := hx
    have hmem : (fun i => MvPolynomial.aeval x (F i)) ∈ W.points := by
      have hpoint := TrackD.rationalPoint_mem_image X F 1 x hxX (heval1 x)
      rwa [bflat_rationalPoint_one] at hpoint
    have hxa : (fun i => MvPolynomial.aeval x (F i)) a = 1 := hnorm x hx
    have hne : (fun i => MvPolynomial.aeval x (F i)) ≠ 0 := by
      intro hzero
      have hcon := congrFun hzero a
      simp [hxa] at hcon
    have hcc : (fun i => MvPolynomial.aeval (fun j => MvPolynomial.aeval x (F j))
        (bflat_identityPolynomials m i)) = (fun i => MvPolynomial.aeval x (F i)) := by
      ext i
      simp only [bflat_identityPolynomials, MvPolynomial.aeval_X]
    have hne0 : (fun i => MvPolynomial.aeval (fun j => MvPolynomial.aeval x (F j))
        (bflat_identityPolynomials m i)) ≠ 0 := by
      rw [hcc]
      exact hne
    have hunit : (1 : ℂ) • (fun i => MvPolynomial.aeval x (F i)) =
        (fun i => MvPolynomial.aeval (fun j => MvPolynomial.aeval x (F j))
          (bflat_identityPolynomials m i)) := by
      rw [one_smul]
      exact hcc.symm
    refine ⟨_, hmem, by simp, hne0,
      ((Projectivization.mk_eq_mk_iff' ℂ _ _ hne0 hne).mpr ⟨1, hunit⟩).trans hmk⟩
  have hPQ : (ProjectiveVariety.closure
      (polynomialProjectiveImage X g F)).Subvariety
      (ProjectiveVariety.closure
        (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))) := by
    show (ProjectiveVariety.closure
        (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).ideal ≤
      (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal
    intro G hG
    have hG' : G ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives
          (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))) := hG
    show G ∈ MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives (polynomialProjectiveImage X g F))
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro v hv
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hG' v ⟨hv.1, hTsub hv.2⟩
  have hWPts : polynomialProjectiveImage W 1 (bflat_identityPolynomials m) ⊆
      (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).points := by
    intro q hq
    obtain ⟨z, hz, hg1z, hFz, hmkz⟩ := hq
    have hcoordsz : (fun i => MvPolynomial.aeval z (bflat_identityPolynomials m i)) = z := by
      ext i
      simp only [bflat_identityPolynomials, MvPolynomial.aeval_X]
    have hzne : z ≠ 0 := by
      have haz : z a = 1 := hnormPt z hz
      intro hzero
      rw [hzero] at haz
      simp at haz
    have hmkz' : Projectivization.mk ℂ z hzne = q := by
      simpa only [hcoordsz] using hmkz
    rw [← hmkz', ProjectiveVariety.mem_points_mk_iff]
    show z ∈ MvPolynomial.zeroLocus ℂ
      (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro G hG
    have hGvan : G ∈ ProjectiveVariety.vanishingIdeal
        (polynomialProjectiveImage X g F) := hG
    have hpull : MvPolynomial.aeval F G ∈ X.ideal :=
      principal_open_vanishing X hX g _ hg (by
        intro x hx hxg
        rw [bflat_aeval_subst]
        apply MvPolynomial.mem_vanishingIdeal_iff.mp hGvan
        have hxa : (fun i => MvPolynomial.aeval x (F i)) a = 1 := hnorm x hx
        have hne : (fun i => MvPolynomial.aeval x (F i)) ≠ 0 := by
          intro hzero
          have hcon := congrFun hzero a
          simp [hxa] at hcon
        refine ⟨hne, x, hx, hxg, ?_, rfl⟩
        exact hne)
    have hpullV : MvPolynomial.aeval F G ∈
        MvPolynomial.vanishingIdeal ℂ X.points := by
      rw [X.vanishingIdeal_points]
      exact hpull
    have hSwan : ∀ y ∈ {y | ∃ x ∈ X.points,
        (fun i => MvPolynomial.aeval x (F i)) = y},
        MvPolynomial.aeval y G = 0 := by
      rintro y ⟨x, hx, rfl⟩
      rw [← bflat_aeval_subst]
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hpullV x hx
    have hGS : ∀ y ∈ {y | ∃ x ∈ X, MvPolynomial.eval x (1 : Poly n) ≠ 0 ∧
        TrackD.rationalPoint F 1 x = y}, MvPolynomial.aeval y G = 0 := by
      rintro y ⟨x, hx, hgx, rfl⟩
      rw [bflat_rationalPoint_one]
      exact hSwan _ ⟨x, hx, rfl⟩
    have hGW : G ∈ W.ideal := by
      rw [hWideal]
      exact MvPolynomial.mem_vanishingIdeal_iff.mpr hGS
    exact MvPolynomial.mem_zeroLocus_iff.mp hz G hGW
  have hQP : (ProjectiveVariety.closure
      (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).Subvariety
      (ProjectiveVariety.closure (polynomialProjectiveImage X g F)) := by
    show (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal ≤
      (ProjectiveVariety.closure
        (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).ideal
    intro G hG
    show G ∈ MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives
        (polynomialProjectiveImage W 1 (bflat_identityPolynomials m)))
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro v hv
    obtain ⟨hvne, hp⟩ := hv
    exact bflat_rep_vanish _ G hG v hvne (hWPts hp)
  have hideal : (ProjectiveVariety.closure
      (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).ideal =
      (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal :=
    le_antisymm (show (ProjectiveVariety.closure
        (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).ideal ≤
        (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal from hPQ)
      (show (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).ideal ≤
        (ProjectiveVariety.closure
          (polynomialProjectiveImage W 1 (bflat_identityPolynomials m))).ideal from hQP)
  have hQPeq : ProjectiveVariety.closure
      (polynomialProjectiveImage W 1 (bflat_identityPolynomials m)) =
      ProjectiveVariety.closure (polynomialProjectiveImage X g F) :=
    ProjectiveVariety.ext hideal
  rw [hQPeq, Nat.add_zero] at hdimW
  exact ⟨hWirr, hdimW, hnormPt⟩
namespace Request
theorem normalized_polynomial_image_tangent {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n) (a : Fin m)
    (hnorm : ∀ x ∈ X.points, MvPolynomial.aeval x (F a) = 1)
    (y : Point m) (hy : y ∈ (TrackD.rationalImage X F 1).points) :
    (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).affineCone.tangentSpace y =
      (TrackD.rationalImage X F 1).tangentSpace y ⊔ Submodule.span ℂ {y} := by
  classical
  let S := polynomialProjectiveImage X g F
  let W := TrackD.rationalImage X F 1
  let C := (ProjectiveVariety.closure S).affineCone
  let Fx : Point n → Point m := fun x i => MvPolynomial.aeval x (F i)
  have hFxa : ∀ x ∈ X.points, Fx x a = 1 := hnorm
  have hFx0 : ∀ x ∈ X.points, Fx x ≠ 0 := by
    intro x hx h0
    have := hFxa x hx
    rw [h0] at this
    exact zero_ne_one this
  have hFxW : ∀ x ∈ X.points, Fx x ∈ W.points := by
    intro x hx
    apply AffineVariety.subset_closure
    refine ⟨x, hx, by simp, ?_⟩
    funext i
    simp [TrackD.rationalPoint, Fx, MvPolynomial.coe_aeval_eq_eval]
  have hWideal : ∀ f ∈ W.ideal, ∀ x ∈ X.points, MvPolynomial.aeval (Fx x) f = 0 :=
    fun f hf x hx => hFxW x hx f hf
  have hSmem : ∀ x (hx : x ∈ X.points), MvPolynomial.aeval x g ≠ 0 →
      Projectivization.mk ℂ (Fx x) (hFx0 x hx) ∈ S := by
    intro x hx hxg
    exact ⟨x, hx, hxg, hFx0 x hx, rfl⟩
  have hJW : (ProjectiveVariety.closure S).ideal ≤ W.ideal := by
    intro f hf
    have hcomp : MvPolynomial.aeval F f ∈ X.ideal := by
      apply principal_open_vanishing X hX g _ hg
      intro x hx hxg
      rw [GenericFiber.eval_aeval]
      exact hf (Fx x) ⟨hFx0 x hx, hSmem x hx hxg⟩
    change f ∈ MvPolynomial.vanishingIdeal ℂ _
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, hx, -, rfl⟩
    have h := hx _ hcomp
    rw [GenericFiber.eval_aeval] at h
    have hrat : TrackD.rationalPoint F 1 x = Fx x := by
      funext i
      simp [TrackD.rationalPoint, Fx, MvPolynomial.coe_aeval_eq_eval]
    rw [hrat]
    exact h
  have hyC : y ∈ C.points := fun f hf => hy f (hJW hf)
  have hya : y a = 1 := by
    have hmem : (MvPolynomial.X a - 1 : Poly m) ∈ W.ideal := by
      change _ ∈ MvPolynomial.vanishingIdeal ℂ _
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨x, hx, -, rfl⟩
      have h := hnorm x hx
      simp only [map_sub, MvPolynomial.aeval_X, map_one]
      simp [TrackD.rationalPoint, MvPolynomial.coe_aeval_eq_eval] at h ⊢
      rw [h, sub_self]
    have h := hy _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, map_one] at h
    exact sub_eq_zero.mp h
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hya
    exact zero_ne_one hya
  have hSne : S.Nonempty := by
    by_contra hS
    apply hg
    rw [← X.vanishingIdeal_points, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    by_contra hxg
    exact hS ⟨_, hSmem x hx hxg⟩
  have hscale : ∀ c : ℂ, c • y ∈ C.points := by
    intro c
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact zero_mem_projective_cone S hSne
    · have hcy : c • y ≠ 0 := smul_ne_zero hc hy0
      rw [← ProjectiveVariety.mem_points_mk_iff _ _ hcy,
        (Projectivization.mk_eq_mk_iff' ℂ (c • y) y hcy hy0).2 ⟨c, rfl⟩,
        ProjectiveVariety.mem_points_mk_iff]
      exact hyC
  have hyT : y ∈ C.tangentSpace y := by
    apply line_direction_mem_tangent C y y
    intro t
    rw [show y + t • y = (1 + t) • y by rw [add_smul, one_smul]]
    exact hscale (1 + t)
  apply le_antisymm
  · intro v hv
    let w : Point m := v - v a • y
    have hwa : w a = 0 := by
      simp [w, hya]
    have hwC : w ∈ C.tangentSpace y := sub_mem hv (Submodule.smul_mem _ _ hyT)
    have hwW : w ∈ W.tangentSpace y := by
      change w ∈ ⨅ f : W.ideal, LinearMap.ker (differential f.val y)
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      intro f
      let fh := BridgesB.homogenizeAt a f.val
      have hfhJ : fh ∈ C.ideal := by
        change fh ∈ MvPolynomial.vanishingIdeal ℂ _
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        rintro u ⟨hu, x, hx, hxg, hFx, hmk⟩
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u (Fx x) hu hFx).mp hmk.symm
        rw [← hc, BridgesB.aeval_smul_of_isHomogeneous
          (BridgesB.homogenizeAt_isHomogeneous a f.val),
          BridgesB.aeval_homogenizeAt_of_eq_one a f.val (Fx x) (hFxa x hx),
          hWideal f.val f.property x hx, mul_zero]
      have hline : ∀ t : ℂ, MvPolynomial.aeval (y + t • w) f.val =
          MvPolynomial.aeval (y + t • w) fh := by
        intro t
        symm
        apply BridgesB.aeval_homogenizeAt_of_eq_one
        simp [hya, hwa]
      rw [BridgesB.differential_eq_of_line_eq f.val fh y w hline]
      have hwC' : w ∈ ⨅ f : C.ideal, LinearMap.ker (differential f.val y) := hwC
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hwC'
      exact hwC' ⟨fh, hfhJ⟩
    have hv : v = w + v a • y := by
      simp [w]
    rw [hv]
    exact Submodule.add_mem_sup hwW
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  · apply sup_le
    · intro v hv
      change v ∈ ⨅ f : C.ideal, LinearMap.ker (differential f.val y)
      have hv' : v ∈ ⨅ f : W.ideal, LinearMap.ker (differential f.val y) := hv
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv' ⊢
      intro f
      exact hv' ⟨f.val, hJW f.property⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hyT
end Request
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.MBRecAux
noncomputable section
namespace DistinctDistances.TrackB.MBRec
noncomputable section
open scoped BigOperators Classical
def boundedEquationIdeal {n : ℕ} (V : AffineVariety n) (D : ℕ) : Ideal (Poly n) :=
  Ideal.span {f : Poly n | f ∈ V.ideal ∧ f.totalDegree ≤ D}
theorem boundedEquationIdeal_le {n : ℕ} (V : AffineVariety n) (D : ℕ) :
    boundedEquationIdeal V D ≤ V.ideal := by
  apply Ideal.span_le.mpr
  exact fun _ hf => hf.1
theorem boundedEquationIdeal_zero {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) : boundedEquationIdeal V 0 = ⊥ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero hf.2)
    by_cases hz : f.coeff 0 = 0
    · rw [heq, hz, MvPolynomial.C_0]
      exact Ideal.zero_mem _
    · have hu : IsUnit (MvPolynomial.C (f.coeff 0) : Poly n) :=
        (isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C
      exact (hV.ne_top (V.ideal.eq_top_of_isUnit_mem (heq ▸ hf.1) hu)).elim
  · exact bot_le
theorem boundedEquationIdeal_eventually_full {n : ℕ} (V : AffineVariety n) :
    ∃ D : ℕ, boundedEquationIdeal V D = V.ideal := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian V.ideal)
  let D := S.sup MvPolynomial.totalDegree
  refine ⟨D, le_antisymm (boundedEquationIdeal_le V D) ?_⟩
  rw [← hS]
  apply Ideal.span_le.mpr
  intro f hf
  apply Ideal.subset_span
  refine ⟨?_, Finset.le_sup hf⟩
  rw [← hS]
  exact Ideal.subset_span hf
def adequateDegree {n : ℕ} (V : AffineVariety n) (i D : ℕ) : Prop :=
  ∀ Q : Ideal (Poly n), Q ∈ (boundedEquationIdeal V D).minimalPrimes →
    Q ≤ V.ideal → OAI.QuarticPowerFree.affineDimension Q + i ≤ n
theorem adequateDegree_exists {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) (i : ℕ) (hi : i ≤ c) :
    ∃ D : ℕ, adequateDegree V i D := by
  obtain ⟨D, hD⟩ := boundedEquationIdeal_eventually_full V
  refine ⟨D, ?_⟩
  intro Q hQ hQV
  rw [hD] at hQ
  letI : V.ideal.IsPrime := hV
  have hQI : Q = V.ideal := by
    simpa [Ideal.minimalPrimes_eq_subsingleton_self] using hQ
  rw [hQI]
  change V.dimension + i ≤ n
  omega
def partialDegree {n c : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (hd : V.dimension + c = n) (i : ℕ) : ℕ :=
  Nat.find (adequateDegree_exists V hV hd (min i c) (Nat.min_le_right _ _))
theorem partialDegree_adequate {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) (i : ℕ) (hi : i ≤ c) :
    adequateDegree V i (partialDegree V hV hd i) := by
  simpa [partialDegree, Nat.min_eq_left hi] using
    Nat.find_spec (adequateDegree_exists V hV hd (min i c) (Nat.min_le_right _ _))
theorem partialDegree_min {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) (i D : ℕ) (hi : i ≤ c)
    (hD : D < partialDegree V hV hd i) : ¬ adequateDegree V i D := by
  simpa [Nat.min_eq_left hi] using
    Nat.find_min (adequateDegree_exists V hV hd (min i c) (Nat.min_le_right _ _)) hD
theorem partialDegree_mono {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) :
    Monotone (partialDegree V hV hd) := by
  intro i j hij
  apply Nat.find_min'
  intro Q hQ hQV
  have hgood := Nat.find_spec
    (adequateDegree_exists V hV hd (min j c) (Nat.min_le_right _ _))
  have hdim := hgood Q hQ hQV
  have hm := min_le_min_right c hij
  omega
theorem partialDegree_zero {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) : partialDegree V hV hd 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  intro Q hQ hQV
  have hdim : OAI.QuarticPowerFree.affineDimension Q ≤ n :=
    (OAI.QuarticPowerFree.coordinate_hilbert_eventually_polynomial Q).choose_spec.1
  simpa using hdim
theorem partialDegree_positive {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) (i : ℕ)
    (hi : i ≤ c) (hipos : 0 < i) : 0 < partialDegree V hV hd i := by
  by_contra hnot
  have hz : partialDegree V hV hd i = 0 := by omega
  have hgood := partialDegree_adequate V hV hd i hi
  rw [hz] at hgood
  have hbot : (⊥ : Ideal (Poly n)) ∈ (boundedEquationIdeal V 0).minimalPrimes := by
    simp [boundedEquationIdeal_zero V hV, Ideal.minimalPrimes_eq_subsingleton_self]
  have hdim := hgood ⊥ hbot bot_le
  have hwhole : OAI.QuarticPowerFree.affineDimension (⊥ : Ideal (Poly n)) = n := by
    simpa [AffineVariety.whole, AffineVariety.ofIdeal, AffineVariety.dimension,
      Ideal.radical_bot_of_isReduced] using Bridges.affine_whole_dimension n
  rw [hwhole] at hdim
  omega
theorem partialDegree_avoiding_equation {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n)
    (g : Fin c → Poly n) (hgV : ∀ i, g i ∈ V.ideal)
    (p : ℕ) (hp : p < c)
    (hreg : ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal g p) → V.Subvariety W → W.dimension + p = n) :
    ∃ q : Poly n, 0 < q.totalDegree ∧ q ∈ V.ideal ∧
      q.totalDegree ≤ partialDegree V hV hd (p + 1) ∧
      ∀ Q : Ideal (Poly n), Q ∈ (equationPrefixIdeal g p).minimalPrimes →
        Q ≤ V.ideal → q ∉ Q := by
  classical
  let D := partialDegree V hV hd (p + 1)
  let T := (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n)
    (equationPrefixIdeal g p)).toFinset
  let S := T.filter (fun Q => Q ≤ V.ideal)
  have hmem : ∀ Q : Ideal (Poly n), Q ∈ S ↔
      Q ∈ (equationPrefixIdeal g p).minimalPrimes ∧ Q ≤ V.ideal := by
    intro Q
    simp [S, T]
  have hproper : ∀ Q ∈ S, ∃ f : Poly n,
      f ∈ V.ideal ∧ f.totalDegree ≤ D ∧ f ∉ Q := by
    intro Q hQS
    obtain ⟨hQ, hQV⟩ := (hmem Q).mp hQS
    by_contra hno
    push_neg at hno
    have hle : boundedEquationIdeal V D ≤ Q := by
      apply Ideal.span_le.mpr
      exact fun f hf => hno f hf.1 hf.2
    letI : Q.IsPrime := hQ.isPrime
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hle
    let U : AffineVariety n := ⟨P, hP.isPrime.isRadical⟩
    let W : AffineVariety n := ⟨Q, hQ.isPrime.isRadical⟩
    have hWdim := hreg W hQ hQV
    have hUdim := partialDegree_adequate V hV hd (p + 1) (by omega)
      P hP (hPQ.trans hQV)
    have hmono : W.dimension ≤ U.dimension := affine_dimension_mono U W hPQ
    change U.dimension + (p + 1) ≤ n at hUdim
    omega
  let H : Submodule ℂ (Poly n) :=
    V.ideal.restrictScalars ℂ ⊓ OAI.QuarticPowerFree.totalSpace D
  let bad : {Q : Ideal (Poly n) // Q ∈ S} → Submodule ℂ H :=
    fun Q => Submodule.comap H.subtype (Q.1.restrictScalars ℂ)
  have hbad : ∀ Q, bad Q ≠ ⊤ := by
    intro Q htop
    obtain ⟨f, hfV, hfD, hfQ⟩ := hproper Q.1 Q.2
    let x : H := ⟨f, hfV, OAI.QuarticPowerFree.mem_totalSpace.mpr hfD⟩
    have hx : x ∈ bad Q := by rw [htop]; exact Submodule.mem_top
    exact hfQ hx
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  have havoid : ∀ Q, Q ∈ (equationPrefixIdeal g p).minimalPrimes →
      Q ≤ V.ideal → x.val ∉ Q := by
    intro Q hQ hQV hxin
    exact hx ⟨Q, (hmem Q).mpr ⟨hQ, hQV⟩⟩ hxin
  have hpre : equationPrefixIdeal g p ≤ V.ideal :=
    equationPrefixIdeal_le_variety g V hgV p
  letI : V.ideal.IsPrime := hV
  obtain ⟨Q, hQ, hQV⟩ := Ideal.exists_minimalPrimes_le hpre
  have hxne : x.val ≠ 0 := by
    intro hz
    exact havoid Q hQ hQV (hz ▸ Ideal.zero_mem Q)
  exact ⟨x.val, nonzero_equation_positive V hV x.val hxne x.property.1,
    x.property.1, OAI.QuarticPowerFree.mem_totalSpace.mp x.property.2, havoid⟩
theorem compatible_partial_cuts {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n) :
    ∃ g : Fin c → Poly n,
      (∀ i, 0 < (g i).totalDegree ∧ g i ∈ V.ideal ∧
        (g i).totalDegree ≤ partialDegree V hV hd (i.val + 1)) ∧
      V.IsComponentOf (Ideal.span (Set.range g)) ∧
      ∀ p ≤ c, ∀ W : AffineVariety n,
        W.IsComponentOf (equationPrefixIdeal g p) → V.Subvariety W → W.dimension + p = n := by
  classical
  have hex : ∀ p ≤ c, ∃ g : Fin c → Poly n,
      (∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ partialDegree V hV hd (i.val + 1)) ∧
      (∀ i, i.val < p → 0 < (g i).totalDegree) ∧
      ∀ r ≤ p, ∀ W : AffineVariety n,
        W.IsComponentOf (equationPrefixIdeal g r) → V.Subvariety W → W.dimension + r = n := by
    intro p
    induction p with
    | zero =>
      intro hp
      refine ⟨fun _ => 0, (fun i => by simp), ?_, ?_⟩
      · intro i hi
        omega
      · intro r hr W hW hVW
        have hr0 : r = 0 := by omega
        subst r
        have hlower := prefix_component_dimension_lower (fun _ : Fin c => (0 : Poly n))
          0 (by omega) W hW
        have hupper := Bridges.affine_dimension_le W
        omega
    | succ p ih =>
      intro hpc
      obtain ⟨g, hgbounds, hgpos, hgreg⟩ := ih (by omega)
      have hp : p < c := by omega
      obtain ⟨q, hqpos, hqV, hqdeg, hqavoid⟩ := partialDegree_avoiding_equation V hV hd
        g (fun i => (hgbounds i).1) p hp (hgreg p le_rfl)
      let g' := Function.update g ⟨p, hp⟩ q
      refine ⟨g', ?_, ?_, regular_prefix_extension V hV (by omega) g p hp hgreg q hqavoid⟩
      · intro i
        by_cases hi : i = ⟨p, hp⟩
        · subst i
          simpa [g'] using And.intro hqV hqdeg
        · simpa [g', Function.update_of_ne hi] using hgbounds i
      · intro i hi
        by_cases hieq : i = ⟨p, hp⟩
        · subst i
          simpa [g'] using hqpos
        · have hip : i.val < p := by
            have hine : i.val ≠ p := by intro heq; exact hieq (Fin.ext heq)
            omega
          simpa [g', Function.update_of_ne hieq] using hgpos i hip
  obtain ⟨g, hgbounds, hgpos, hgreg⟩ := hex c le_rfl
  have hle : Ideal.span (Set.range g) ≤ V.ideal := by
    apply Ideal.span_le.mpr
    rintro f ⟨i, rfl⟩
    exact (hgbounds i).1
  letI : V.ideal.IsPrime := hV
  obtain ⟨P, hP, hPV⟩ := Ideal.exists_minimalPrimes_le hle
  let U : AffineVariety n := ⟨P, hP.isPrime.isRadical⟩
  have hUpre : U.IsComponentOf (equationPrefixIdeal g c) := by
    change P ∈ (equationPrefixIdeal g c).minimalPrimes
    rw [equationPrefixIdeal_full]
    exact hP
  have hUdim := hgreg c le_rfl U hUpre hPV
  letI : P.IsPrime := hP.isPrime
  have heq : P = V.ideal := Request.affine_prime_same_dimension_eq P V.ideal hPV
    (show U.dimension = V.dimension by omega) rfl
  refine ⟨g, (fun i => ⟨hgpos i i.isLt, (hgbounds i).1, (hgbounds i).2⟩), ?_, hgreg⟩
  change V.ideal ∈ (Ideal.span (Set.range g)).minimalPrimes
  rw [← heq]
  exact hP
theorem shared_hilbert_of_bounded_equations {n : ℕ} (V W : AffineVariety n)
    (D : ℕ) (hVW : V.Subvariety W) (hbounded : boundedEquationIdeal V D ≤ W.ideal) :
    W.hilbert D = V.hilbert D := by
  let E := envelope V.points D
  have hWE : W.Subvariety E := by
    change (Ideal.span {f : Poly n | f ∈ MvPolynomial.vanishingIdeal ℂ V.points ∧
      f.totalDegree ≤ D}).radical ≤ W.ideal
    rw [V.vanishingIdeal_points]
    exact W.isRadical.radical_le_iff.mpr hbounded
  have hclosure : AffineVariety.closure V.points = V :=
    AffineVariety.ext V.vanishingIdeal_points
  have hE : E.hilbert D = V.hilbert D := by
    simpa [E, hilbertOfSet, hclosure] using envelope_hilbert V.points D
  apply le_antisymm
  · exact (W.hilbert_mono E hWE D).trans_eq hE
  · exact V.hilbert_mono W hVW D
theorem compatible_prefix_shared_rank {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n)
    (g : Fin c → Poly n)
    (hgbounds : ∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ partialDegree V hV hd (i.val + 1))
    (hgreg : ∀ p ≤ c, ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal g p) → V.Subvariety W → W.dimension + p = n)
    (j m : ℕ) (hj : j < c)
    (hsmall : partialDegree V hV hd j ≤ m) (hlarge : m < partialDegree V hV hd (j + 1)) :
    ∃ W : AffineVariety n, W.IsComponentOf (equationPrefixIdeal g j) ∧
      V.Subvariety W ∧ W.dimension + j = n ∧
      boundedEquationIdeal V m ≤ W.ideal ∧ W.hilbert m = V.hilbert m := by
  classical
  have hnot := partialDegree_min V hV hd (j + 1) m (by omega) hlarge
  unfold adequateDegree at hnot
  push_neg at hnot
  obtain ⟨Q, hQ, hQV, hQdim⟩ := hnot
  have hpre : equationPrefixIdeal g j ≤ boundedEquationIdeal V m := by
    apply Ideal.span_le.mpr
    rintro f ⟨i, rfl⟩
    change (if i.val < j then g i else 0) ∈ _
    split
    · apply Ideal.subset_span
      exact ⟨(hgbounds i).1, (hgbounds i).2.trans
        ((partialDegree_mono V hV hd (by omega)).trans hsmall)⟩
    · exact Ideal.zero_mem _
  letI : Q.IsPrime := hQ.isPrime
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (hpre.trans hQ.le)
  let W : AffineVariety n := ⟨P, hP.isPrime.isRadical⟩
  let U : AffineVariety n := ⟨Q, hQ.isPrime.isRadical⟩
  have hWV : V.Subvariety W := hPQ.trans hQV
  have hWdim := hgreg j (by omega) W hP hWV
  have hmono : U.dimension ≤ W.dimension := affine_dimension_mono W U hPQ
  change n < U.dimension + (j + 1) at hQdim
  have heqdim : W.dimension = U.dimension := by omega
  letI : P.IsPrime := hP.isPrime
  have heq : P = Q := Request.affine_prime_same_dimension_eq P Q hPQ heqdim rfl
  have hbounded : boundedEquationIdeal V m ≤ W.ideal := by
    change boundedEquationIdeal V m ≤ P
    rw [heq]
    exact hQ.le
  exact ⟨W, hP, hWV, hWdim, hbounded, shared_hilbert_of_bounded_equations V W m hWV hbounded⟩
theorem binomial_upper_power (n k m : ℕ) (hk : k ≤ n) (hm : 1 ≤ m) :
    (m + k).choose k ≤ (n + 1) ^ n * m ^ k := by
  have hbase : m + k ≤ (n + 1) * m := by nlinarith
  calc
    (m + k).choose k ≤ (m + k) ^ k := Nat.choose_le_pow _ _
    _ ≤ ((n + 1) * m) ^ k := Nat.pow_le_pow_left hbase k
    _ = (n + 1) ^ k * m ^ k := mul_pow _ _ _
    _ ≤ (n + 1) ^ n * m ^ k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
theorem affine_locus_singleton {n : ℕ} (V : AffineVariety n) :
    AffineFamily.locus {V} = V := by
  apply AffineVariety.ext
  simp [AffineFamily.locus, AffineVariety.ofIdeal, V.isRadical.radical]
theorem irreducible_hilbert_upper_power {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (k m : ℕ) (hdim : V.dimension = k) (hm : 1 ≤ m) :
    (V.hilbert m : ℚ) ≤ (n + 1 : ℚ) ^ n * V.degree * (m : ℚ) ^ k := by
  have hpure : AffineFamily.IsPure {V} k := by
    intro W hW
    have heq : W = V := Finset.mem_singleton.mp hW
    subst W
    exact ⟨hV, hdim⟩
  have hh := TrackA.poly_hilbert_upper {V} k hpure m
  simp only [AffineFamily.hilbert, affine_locus_singleton, AffineFamily.degree,
    Finset.sum_singleton] at hh
  have hk : k ≤ n := by rw [← hdim]; exact Bridges.affine_dimension_le V
  have hchoose : ((m + k).choose k : ℚ) ≤ (n + 1 : ℚ) ^ n * (m : ℚ) ^ k := by
    exact_mod_cast binomial_upper_power n k m hk hm
  have hdeg : 0 ≤ V.degree := zero_le_one.trans (V.one_le_degree hV.ne_top)
  calc
    (V.hilbert m : ℚ) ≤ V.degree * ((m + k).choose k : ℚ) := hh
    _ ≤ V.degree * ((n + 1 : ℚ) ^ n * (m : ℚ) ^ k) :=
      mul_le_mul_of_nonneg_left hchoose hdeg
    _ = _ := by ring
theorem compatible_prefix_defined_in_degree {n c : ℕ} (g : Fin c → Poly n)
    (j m : ℕ) (hdeg : ∀ i : Fin c, i.val < j → (g i).totalDegree ≤ m)
    (W : AffineVariety n) (hW : W.IsComponentOf (equationPrefixIdeal g j)) :
    AffineFamily.ComponentsDefinedInDegree {W} m := by
  refine ⟨Set.range (fun i : Fin c => if i.val < j then g i else 0), ?_, ?_⟩
  · rintro f ⟨i, rfl⟩
    change (if i.val < j then g i else 0).totalDegree ≤ m
    split
    · exact hdeg i ‹_›
    · simp
  · intro U hU
    have heq : U = W := Finset.mem_singleton.mp hU
    subst U
    exact hW
theorem prefix_budget_step (a b γ P m δ d : ℚ) (n j s : ℕ)
    (hb : 0 < b) (hγ : 0 < γ) (hγone : γ ≤ 1) (hP : 0 ≤ P)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hδm : δ ≤ 2 * m)
    (hjs : j < s) (hsn : s ≤ n) (hsmall : γ * 2 ^ n * b ≤ a)
    (hineq : a * γ ^ j * P * m ^ (s - j) ≤ b * d) :
    γ ^ s * (P * δ ^ (s - j)) ≤ d := by
  have hγpow : γ ^ (s - j) ≤ γ := by
    calc
      γ ^ (s - j) = γ * γ ^ (s - j - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      _ ≤ γ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.le hγone) hγ.le
      _ = γ := mul_one _
  have hδpow : δ ^ (s - j) ≤ 2 ^ n * m ^ (s - j) := by
    calc
      δ ^ (s - j) ≤ (2 * m) ^ (s - j) := pow_le_pow_left₀ hδ hδm _
      _ = 2 ^ (s - j) * m ^ (s - j) := mul_pow _ _ _
      _ ≤ 2 ^ n * m ^ (s - j) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg hm _)
  have hsplit : γ ^ s = γ ^ j * γ ^ (s - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hbound : γ ^ s * (P * δ ^ (s - j)) ≤
      γ ^ j * γ * (P * (2 ^ n * m ^ (s - j))) := by
    rw [hsplit]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hγpow (pow_nonneg hγ.le _)
    · exact mul_le_mul_of_nonneg_left hδpow hP
    · positivity
    · positivity
  apply (mul_le_mul_iff_right₀ hb).mp
  calc
    b * (γ ^ s * (P * δ ^ (s - j))) ≤
        b * (γ ^ j * γ * (P * (2 ^ n * m ^ (s - j)))) :=
      mul_le_mul_of_nonneg_left hbound hb.le
    _ = (γ * 2 ^ n * b) * (γ ^ j * P * m ^ (s - j)) := by ring
    _ ≤ a * (γ ^ j * P * m ^ (s - j)) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = a * γ ^ j * P * m ^ (s - j) := by ring
    _ ≤ b * d := hineq
theorem compatible_prefix_degree_lower {n c : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension + c = n)
    (g : Fin c → Poly n)
    (hgbounds : ∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ partialDegree V hV hd (i.val + 1))
    (hgreg : ∀ p ≤ c, ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal g p) → V.Subvariety W → W.dimension + p = n)
    (a γ : ℚ) (ha : 0 < a) (hγ : 0 < γ) (hγone : γ ≤ 1)
    (hγsmall : γ * 2 ^ n * (n + 1 : ℚ) ^ n ≤ a)
    (hlower : ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → AffineFamily.ComponentsDefinedInDegree F L →
      a * AffineFamily.degree F * (L : ℚ) ^ k ≤ (AffineFamily.hilbert F L : ℚ))
    (s : ℕ) (hs : s ≤ c) (U : AffineVariety n)
    (hU : U.IsComponentOf (equationPrefixIdeal g s)) (hVU : V.Subvariety U) :
    γ ^ s * (∏ t ∈ Finset.range s, (partialDegree V hV hd (t + 1) : ℚ)) ≤ U.degree := by
  classical
  induction s using Nat.strong_induction_on generalizing U with
  | ind s ih =>
    let δ := partialDegree V hV hd
    let P (r : ℕ) : ℚ := ∏ t ∈ Finset.range r, (δ (t + 1) : ℚ)
    have hUdim := hgreg s hs U hU hVU
    have hdegree : (1 : ℚ) ≤ U.degree := U.one_le_degree hU.isPrime.ne_top
    have hsn : s ≤ n := by omega
    by_cases hs0 : s = 0
    · subst s
      simpa using hdegree
    have hspos : 0 < s := by omega
    have hδpos : 0 < δ s := partialDegree_positive V hV hd s hs hspos
    by_cases hδone : δ s = 1
    · have hP : P s = 1 := by
        apply Finset.prod_eq_one
        intro t ht
        have hts : t + 1 ≤ s := by have := Finset.mem_range.mp ht; omega
        have hlow := partialDegree_positive V hV hd (t + 1) (by omega) (by omega)
        have hupp := partialDegree_mono V hV hd hts
        have heq : δ (t + 1) = 1 := by
          change 0 < δ (t + 1) at hlow
          change δ (t + 1) ≤ δ s at hupp
          omega
        simp [heq]
      change γ ^ s * P s ≤ U.degree
      rw [hP, mul_one]
      exact (pow_le_one₀ hγ.le hγone).trans hdegree
    let m := δ s - 1
    have hm : 1 ≤ m := by dsimp [m]; omega
    let J := (Finset.range s).filter fun j => δ j < δ s
    have hJ : J.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hspos, ?_⟩⟩
      simpa [δ, partialDegree_zero V hV hd] using hδpos
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image J id hJ
    obtain ⟨hjs, hjδ⟩ := Finset.mem_filter.mp hj
    have hjs' : j < s := Finset.mem_range.mp hjs
    have hδnext : δ (j + 1) = δ s := by
      have hle := partialDegree_mono V hV hd (show j + 1 ≤ s by omega)
      change δ (j + 1) ≤ δ s at hle
      by_contra hne
      have hlt : δ (j + 1) < δ s := lt_of_le_of_ne hle hne
      by_cases hlast : j + 1 = s
      · simpa [hlast] using hlt
      · have hmem : j + 1 ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hlt⟩
        have hbad := hjmax (j + 1) hmem
        change j + 1 ≤ j at hbad
        omega
    have hsmall : δ j ≤ m := by dsimp [m]; omega
    have hlarge : m < δ (j + 1) := by rw [hδnext]; dsimp [m]; omega
    obtain ⟨W, hW, hVW, hWdim, hbounded, hshared⟩ := compatible_prefix_shared_rank
      V hV hd g hgbounds hgreg j m (by omega) hsmall hlarge
    have hWdegree := ih j hjs' (by omega) W hW hVW
    change γ ^ j * P j ≤ W.degree at hWdegree
    have hpure : AffineFamily.IsPure {W} (n - j) := by
      intro Z hZ
      have heq : Z = W := Finset.mem_singleton.mp hZ
      subst Z
      exact ⟨hW.isPrime, by omega⟩
    have hdefined : AffineFamily.ComponentsDefinedInDegree {W} m :=
      compatible_prefix_defined_in_degree g j m (by
        intro i hi
        exact (hgbounds i).2.trans
          ((partialDegree_mono V hV hd (by omega)).trans hsmall)) W hW
    have hWlower := hlower {W} (n - j) m hpure hm hdefined
    simp only [AffineFamily.hilbert, affine_locus_singleton, AffineFamily.degree,
      Finset.sum_singleton] at hWlower
    have hupper := irreducible_hilbert_upper_power U hU.isPrime (n - s) m (by omega) hm
    have hmono : (V.hilbert m : ℚ) ≤ (U.hilbert m : ℚ) := by
      exact_mod_cast V.hilbert_mono U hVU m
    have hcomparison : a * γ ^ j * P j * (m : ℚ) ^ (n - j) ≤
        (n + 1 : ℚ) ^ n * U.degree * (m : ℚ) ^ (n - s) := by
      calc
        a * γ ^ j * P j * (m : ℚ) ^ (n - j) =
            a * (γ ^ j * P j) * (m : ℚ) ^ (n - j) := by ring
        _ ≤ a * W.degree * (m : ℚ) ^ (n - j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWdegree ha.le) (by positivity)
        _ ≤ (W.hilbert m : ℚ) := hWlower
        _ = (V.hilbert m : ℚ) := by rw [hshared]
        _ ≤ (U.hilbert m : ℚ) := hmono
        _ ≤ _ := hupper
    have hmpos : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hpow : (m : ℚ) ^ (n - j) = (m : ℚ) ^ (s - j) * (m : ℚ) ^ (n - s) := by
      rw [← pow_add]
      congr 1
      omega
    have hineq : a * γ ^ j * P j * (m : ℚ) ^ (s - j) ≤ (n + 1 : ℚ) ^ n * U.degree := by
      apply (mul_le_mul_iff_left₀ (pow_pos hmpos (n - s))).mp
      rw [hpow] at hcomparison
      convert hcomparison using 1 <;> ring
    have htail : P s = P j * (δ s : ℚ) ^ (s - j) := by
      have hsum : s = j + (s - j) := by omega
      change (∏ t ∈ Finset.range s, (δ (t + 1) : ℚ)) = _
      rw [hsum, Finset.prod_range_add]
      rw [← hsum]
      change P j * (∏ t ∈ Finset.range (s - j), (δ (j + t + 1) : ℚ)) = _
      congr 1
      calc
        (∏ t ∈ Finset.range (s - j), (δ (j + t + 1) : ℚ)) =
            ∏ _t ∈ Finset.range (s - j), (δ s : ℚ) := by
          apply Finset.prod_congr rfl
          intro t ht
          have ht' := Finset.mem_range.mp ht
          have hlo := partialDegree_mono V hV hd (show j + 1 ≤ j + t + 1 by omega)
          have hhi := partialDegree_mono V hV hd (show j + t + 1 ≤ s by omega)
          have heq : δ (j + t + 1) = δ s := by
            change δ (j + 1) ≤ δ (j + t + 1) at hlo
            change δ (j + t + 1) ≤ δ s at hhi
            omega
          rw [heq]
        _ = (δ s : ℚ) ^ (s - j) := by simp
    change γ ^ s * P s ≤ U.degree
    rw [htail]
    apply prefix_budget_step a ((n + 1 : ℚ) ^ n) γ (P j) m (δ s) U.degree n j s
      (by positivity) hγ hγone (by dsimp [P]; positivity) hmpos.le (Nat.cast_nonneg _)
      (by exact_mod_cast (show δ s ≤ 2 * m by dsimp [m]; omega)) hjs' hsn hγsmall hineq
theorem walsh_description (n : ℕ) :
    ∃ Cdesc : ℝ, 1 ≤ Cdesc ∧
      ∀ (V : AffineVariety n) (c : ℕ), V.IsIrreducible →
        0 < c → V.dimension + c = n →
        ∃ (f : Fin c → Poly n) (d : Fin c → ℕ),
          (∀ i, 0 < (f i).totalDegree ∧ f i ∈ V.ideal ∧ (f i).totalDegree ≤ d i) ∧
          Monotone d ∧ V.IsComponentOf (Ideal.span (Set.range f)) ∧
          ((∏ i, d i : ℕ) : ℝ) ≤ Cdesc * (V.degree : ℝ) := by
  classical
  obtain ⟨a, ha, hlower⟩ := TrackA.poly_hilbert_at_L n
  let b : ℚ := (n + 1 : ℚ) ^ n
  let γ : ℚ := min 1 (a / (2 ^ n * b))
  have hb : 0 < b := by dsimp [b]; positivity
  have hden : (0 : ℚ) < 2 ^ n * b := by positivity
  have hγ : 0 < γ := lt_min (by norm_num) (div_pos ha hden)
  have hγone : γ ≤ 1 := min_le_left _ _
  have hγsmall : γ * 2 ^ n * (n + 1 : ℚ) ^ n ≤ a := by
    have hbound : γ ≤ a / (2 ^ n * b) := min_le_right _ _
    have hmul := (le_div_iff₀ hden).mp hbound
    simpa [b, mul_assoc] using hmul
  let Cdesc : ℚ := 1 / γ ^ n
  have hγn : 0 < γ ^ n := pow_pos hγ _
  have hCdesc : 1 ≤ Cdesc := by
    apply (le_div_iff₀ hγn).mpr
    simpa using pow_le_one₀ hγ.le hγone (n := n)
  refine ⟨(Cdesc : ℝ), by exact_mod_cast hCdesc, ?_⟩
  intro V c hV hc hd
  obtain ⟨f, hfbounds, hfcomp, hfreg⟩ := compatible_partial_cuts V hV hd
  let d : Fin c → ℕ := fun i => partialDegree V hV hd (i.val + 1)
  have hcomp : V.IsComponentOf (equationPrefixIdeal f c) := by
    rw [equationPrefixIdeal_full]
    exact hfcomp
  have hbudget := compatible_prefix_degree_lower V hV hd f
    (fun i => ⟨(hfbounds i).2.1, (hfbounds i).2.2⟩) hfreg
    a γ ha hγ hγone hγsmall hlower c le_rfl V hcomp le_rfl
  have hprod : (∏ t ∈ Finset.range c, (partialDegree V hV hd (t + 1) : ℚ)) =
      ((∏ i, d i : ℕ) : ℚ) := by
    simp only [Nat.cast_prod, d]
    exact (Fin.prod_univ_eq_prod_range
      (fun t => (partialDegree V hV hd (t + 1) : ℚ)) c).symm
  rw [hprod] at hbudget
  have hcn : c ≤ n := by omega
  have hpower : γ ^ n ≤ γ ^ c := pow_le_pow_of_le_one hγ.le hγone hcn
  have hbudget' : γ ^ n * ((∏ i, d i : ℕ) : ℚ) ≤ V.degree :=
    (mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _)).trans hbudget
  have hfinal : ((∏ i, d i : ℕ) : ℚ) ≤ Cdesc * V.degree := by
    change _ ≤ (1 / γ ^ n) * V.degree
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hγn).mpr
    simpa [mul_comm] using hbudget'
  refine ⟨f, d, hfbounds, ?_, hfcomp, by exact_mod_cast hfinal⟩
  intro i j hij
  exact partialDegree_mono V hV hd (Nat.succ_le_succ hij)
theorem sample_common_linear_form {n : ℕ} (S : Finset (ProjectivePoint n)) :
    ∃ ℓ : Poly n, ℓ.IsHomogeneous 1 ∧
      ∀ p ∈ S, MvPolynomial.aeval p.rep ℓ ≠ 0 := by
  let H := MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1
  let ev (p : S) : H →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval p.val.rep).toLinearMap.comp H.subtype
  let bad (p : S) := LinearMap.ker (ev p)
  have hbad : ∀ p, bad p ≠ ⊤ := by
    intro p htop
    have hz : p.val.rep = 0 := by
      funext i
      let x : H := ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩
      have hx : x ∈ bad p := by rw [htop]; exact Submodule.mem_top
      simpa [bad, ev, x] using hx
    exact p.val.rep_nonzero hz
  obtain ⟨ℓ, hℓ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨ℓ.val, ℓ.property, ?_⟩
  intro p hp hzero
  exact hℓ ⟨p, hp⟩ hzero
theorem projective_sample_card_le_hilbert {n : ℕ} (Y : ProjectiveVariety n)
    (S : Finset (ProjectivePoint n)) (L : ℕ)
    (hY : ∀ p ∈ S, p ∈ Y.points)
    (hsep : ∀ p ∈ S, ∃ (f : Poly n) (D : ℕ), D ≤ L ∧
      f.IsHomogeneous D ∧ MvPolynomial.aeval p.rep f ≠ 0 ∧
      ∀ q ∈ S, q ≠ p → MvPolynomial.aeval q.rep f = 0) :
    S.card ≤ Y.hilbert L := by
  obtain ⟨ℓ, hℓhom, hℓnonzero⟩ := sample_common_linear_form S
  choose f D hDL hhom hnonzero hvanish using fun p : S => hsep p.val p.property
  let F (p : S) : Poly n := f p * ℓ ^ (L - D p)
  have hFhom (p : S) : (F p).IsHomogeneous L := by
    simpa [F, Nat.add_sub_of_le (hDL p)] using (hhom p).mul (hℓhom.pow (L - D p))
  have hFnonzero (p : S) : MvPolynomial.aeval p.val.rep (F p) ≠ 0 := by
    simp only [F, map_mul, map_pow]
    exact mul_ne_zero (hnonzero p) (pow_ne_zero _ (hℓnonzero p.val p.property))
  let G (p : S) : Poly n :=
    MvPolynomial.C ((MvPolynomial.aeval p.val.rep (F p))⁻¹) * F p
  have hGhom (p : S) : (G p).IsHomogeneous L := by
    exact (hFhom p).C_mul _
  have hGval (p q : S) : MvPolynomial.aeval q.val.rep (G p) = if q = p then 1 else 0 := by
    by_cases hqp : q = p
    · subst q
      simp only [G, map_mul, MvPolynomial.aeval_C, if_pos rfl]
      exact inv_mul_cancel₀ (hFnonzero p)
    · have hval : q.val ≠ p.val := by intro heq; exact hqp (Subtype.ext heq)
      have hfzero := hvanish p q.val q.property hval
      simp only [G, F, map_mul, MvPolynomial.aeval_C, map_pow, hfzero, mul_zero,
        zero_mul, if_neg hqp]
  have hI (p : S) : Y.ideal ≤ RingHom.ker (MvPolynomial.aeval p.val.rep).toRingHom := by
    intro g hg
    exact hY p.val p.property p.val.rep p.val.rep_nonzero p.val.mk_rep g hg
  let e (p : S) : (Poly n ⧸ Y.ideal) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ Y.ideal (MvPolynomial.aeval p.val.rep) (hI p)
  let ev : Y.restrictionSpace L →ₗ[ℂ] (S → ℂ) :=
    (LinearMap.pi (fun p => (e p).toLinearMap)).comp (Y.restrictionSpace L).subtype
  let columns (p : S) : Y.restrictionSpace L :=
    ⟨(Ideal.Quotient.mkₐ ℂ Y.ideal).toLinearMap (G p),
      Submodule.mem_map.mpr ⟨G p, hGhom p, rfl⟩⟩
  have hcolumns (p q : S) : ev (columns p) q = if q = p then 1 else 0 := by
    have hcomp : (e q).comp (Ideal.Quotient.mkₐ ℂ Y.ideal) = MvPolynomial.aeval q.val.rep :=
      Ideal.Quotient.liftₐ_comp Y.ideal (MvPolynomial.aeval q.val.rep) (hI q)
    change ((e q).comp (Ideal.Quotient.mkₐ ℂ Y.ideal)) (G p) = _
    rw [hcomp]
    exact hGval p q
  have hsurj : Function.Surjective ev := by
    intro values
    refine ⟨∑ p, values p • columns p, ?_⟩
    funext q
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [hcolumns]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [ProjectiveVariety.hilbert, Module.finrank_fintype_fun_eq_card] using hdim
theorem projective_separator_count (n : ℕ) (C0 : ℝ) (hC0 : 1 ≤ C0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (A : ℝ), 1 ≤ A →
      ∀ P : Finset (ProjectivePoint n),
        (∀ p ∈ P, ∃ (f : Poly n) (D : ℕ), (D : ℝ) ≤ C0 * A ∧
          f.IsHomogeneous D ∧ MvPolynomial.aeval p.rep f ≠ 0 ∧
          ∀ q ∈ P, q ≠ p → MvPolynomial.aeval q.rep f = 0) →
        ∀ (Y : ProjectiveVariety n) (a : ℕ), Y.IsIrreducible →
          Y.dimension = a → a ≤ n →
          ((P.filter fun p => p ∈ Y.points).card : ℝ) ≤ B * (Y.degree : ℝ) * A ^ a := by
  classical
  let T : ℝ := C0 + 1 + n
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨T ^ n, one_le_pow₀ hT, ?_⟩
  intro A hA P hsep Y a hY hdim ha
  let L := Nat.ceil (C0 * A)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hCA : 0 ≤ C0 * A := mul_nonneg (zero_le_one.trans hC0) hA0
  have hL : (L : ℝ) ≤ C0 * A + 1 := (Nat.ceil_lt_add_one hCA).le
  let S := P.filter fun p => p ∈ Y.points
  have hcard : S.card ≤ Y.hilbert L := by
    apply projective_sample_card_le_hilbert Y S L
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      obtain ⟨f, D, hD, hhom, hnonzero, hzero⟩ := hsep p (Finset.mem_filter.mp hp).1
      refine ⟨f, D, ?_, hhom, hnonzero, ?_⟩
      · exact_mod_cast hD.trans (Nat.le_ceil (C0 * A))
      · intro q hq hqp
        exact hzero q (Finset.mem_filter.mp hq).1 hqp
  have hpure : ProjectiveFamily.IsPure {Y} a := by
    intro Z hZ
    have hZY : Z = Y := Finset.mem_singleton.mp hZ
    subst Z
    exact ⟨hY, hdim⟩
  have hupper := TrackA.poly_hilbert_projective_upper {Y} a hpure L
  simp only [ProjectiveFamily.hilbert, ProjectiveFamily.locus_singleton,
    ProjectiveFamily.degree, Finset.sum_singleton] at hupper
  have hupperR : (Y.hilbert L : ℝ) ≤ (Y.degree : ℝ) * ((L + a).choose a : ℝ) := by
    exact_mod_cast hupper
  have hdegree : (0 : ℝ) ≤ (Y.degree : ℝ) := by
    have hd : (1 : ℚ) ≤ Y.degree := by
      rw [← Y.degree_cone]
      exact Y.affineCone.one_le_degree hY.ne_top
    exact zero_le_one.trans (by exact_mod_cast hd)
  have hbase : (L + a : ℝ) ≤ T * A := by
    have ha' : (a : ℝ) ≤ n := by exact_mod_cast ha
    dsimp [T]
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr hA)]
  have hbinom : ((L + a).choose a : ℝ) ≤ T ^ n * A ^ a := by
    calc
      ((L + a).choose a : ℝ) ≤ (L + a : ℝ) ^ a := by
        exact_mod_cast Nat.choose_le_pow (L + a) a
      _ ≤ (T * A) ^ a := pow_le_pow_left₀ (by positivity) hbase _
      _ = T ^ a * A ^ a := mul_pow _ _ _
      _ ≤ T ^ n * A ^ a := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hT ha) (pow_nonneg hA0 _)
  calc
    (S.card : ℝ) ≤ (Y.hilbert L : ℝ) := by exact_mod_cast hcard
    _ ≤ (Y.degree : ℝ) * ((L + a).choose a : ℝ) := hupperR
    _ ≤ (Y.degree : ℝ) * (T ^ n * A ^ a) :=
      mul_le_mul_of_nonneg_left hbinom hdegree
    _ = T ^ n * (Y.degree : ℝ) * A ^ a := by ring
theorem affineFiber_closure_irreducible {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M] (L : Point n →ₗ[ℂ] M) (y : M)
    (hT : ∃ z : Point n, L z = y) :
    (AffineVariety.closure {z : Point n | L z = y}).IsIrreducible := by
  classical
  obtain ⟨z0, hz0⟩ := hT
  let K := LinearMap.ker L
  let b := Module.finBasis ℂ K
  let φ : AffineProjection (Module.finrank ℂ K) n :=
    { linear := K.subtype.comp b.equivFun.symm.toLinearMap
      offset := z0 }
  have hwhole : (AffineVariety.whole : AffineVariety (Module.finrank ℂ K)).points = Set.univ := by
    ext z
    simp [AffineVariety.whole, AffineVariety.points_ofIdeal, MvPolynomial.zeroLocus]
  have himage : φ.apply '' (AffineVariety.whole : AffineVariety (Module.finrank ℂ K)).points =
      {z : Point n | L z = y} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change L ((b.equivFun.symm x : K).val + z0) = y
      rw [map_add, show L (b.equivFun.symm x : K).val = 0 from
        LinearMap.mem_ker.mp (b.equivFun.symm x : K).property, zero_add]
      exact hz0
    · intro hz
      let w : K := ⟨z - z0, by change L (z - z0) = 0; rw [map_sub, hz, hz0, sub_self]⟩
      refine ⟨b.equivFun w, by rw [hwhole]; exact Set.mem_univ _, ?_⟩
      change (b.equivFun.symm (b.equivFun w) : K).val + z0 = z
      rw [LinearEquiv.symm_apply_apply]
      dsimp [w]
      abel
  have hwholeI : (AffineVariety.whole : AffineVariety (Module.finrank ℂ K)).IsIrreducible := by
    change (⊥ : Ideal (Poly (Module.finrank ℂ K))).radical.IsPrime
    rw [Ideal.radical_bot_of_isReduced]
    infer_instance
  have hirr := φ.image_irreducible AffineVariety.whole hwholeI
  rw [φ.image_eq_closure, himage] at hirr
  exact hirr
theorem evaluationFlat_closure_irreducible {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e) :
    (AffineVariety.closure (evaluationFlat C p)).IsIrreducible := by
  let v := firstPoint p.rep
  let y := covectorOfPoint (secondPoint p.rep)
  let L : Point (skewDim e) →ₗ[ℂ] Module.Dual ℂ (Point e) :=
    (alternatingEvaluation v).comp C.decode.toLinearMap
  have hv : v ≠ 0 := hp.2
  have hy : y v = 0 := hp.1
  obtain ⟨D, hD, hEval⟩ := alternating_evaluation_surjective v hv y hy
  apply affineFiber_closure_irreducible L y
  refine ⟨C.decode.symm ⟨D, hD⟩, ?_⟩
  change alternatingEvaluation v (C.decode (C.decode.symm ⟨D, hD⟩)) = y
  rw [LinearEquiv.apply_symm_apply]
  exact hEval
theorem contained_in_component {n : ℕ} (V : AffineVariety n) (T : Set (Point n))
    (hT : (AffineVariety.closure T).IsIrreducible) (hTV : T ⊆ V.points) :
    ∃ W : V.Component, T ⊆ W.variety.points := by
  classical
  have hle : V.ideal ≤ (AffineVariety.closure T).ideal := by
    intro f hf z hz
    exact hTV hz f hf
  letI : (AffineVariety.closure T).ideal.IsPrime := hT
  obtain ⟨Q, hQ, hQT⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨⟨Q, hQ⟩, ?_⟩
  exact (AffineVariety.subset_closure T).trans (MvPolynomial.zeroLocus_anti_mono hQT)
structure ControlledRulings {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (M : ℕ) (L : ℝ) where
  exceptional : Poly (skewDim e)
  section_nonzero : exceptional ∉ V.ideal
  section_degree : (exceptional.totalDegree : ℝ) ≤ L
  size : ℕ
  size_bound : size ≤ M
  incidences : Fin size → AffineVariety (skewDim e + e)
  charts : Fin size → Fin e
  fiber_dimensions : Fin size → ℕ
  properties : ∀ i, IsRulingIncidence C V (incidences i) exceptional (charts i) (fiber_dimensions i) M
  parameter_irreducible : ∀ i, (parameterClosure C (incidences i) exceptional).IsIrreducible
  coverage : ∀ p ∈ affineParameters e, evaluationFlat C p ⊆ V.points →
    evaluationFlat C p ⊆ (V.cut exceptional).points ∨
      ∃ i, p ∈ parameterImage C (incidences i) exceptional
theorem smooth_of_jacobian_minor {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (k : ℕ) (hdim : V.dimension = k) (E : List (Poly n))
    (hE : ∀ f ∈ E, f ∈ V.ideal) (m : Poly n)
    (hm : m ∈ TrackA.jacobianMinors E (n - k))
    (x : Point n) (hx : x ∈ V.points) (hmx : MvPolynomial.eval x m ≠ 0) :
    V.IsSmoothAt x := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian V.ideal
  let E' := E ++ S.toList
  have hAll : ∀ f ∈ E', f ∈ V.ideal := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hE f hf
    · rw [← hS]
      exact Ideal.subset_span (by simpa using hf)
  have hspan : Ideal.span {f : Poly n | f ∈ E'} = V.ideal := by
    apply le_antisymm
    · exact Ideal.span_le.mpr hAll
    · rw [← hS]
      apply Ideal.span_mono
      intro f hf
      exact List.mem_append_right E (by simpa using hf)
  have hEq : TrackA.equationLocus E' = V := by
    apply AffineVariety.ext
    change (Ideal.span {f : Poly n | f ∈ E'}).radical = V.ideal
    rw [hspan, V.isRadical.radical]
  have hm' : m ∈ TrackA.jacobianMinors E' (n - k) := by
    obtain ⟨rows, cols, rfl⟩ := hm
    let rows' : Fin (n - k) ↪ Fin E'.length :=
      { toFun := fun i => ⟨(rows i).val, by dsimp [E']; rw [List.length_append]; omega⟩
        inj' := by
          intro i j hij
          apply rows.injective
          apply Fin.ext
          exact congrArg (fun q : Fin E'.length => q.val) hij }
    refine ⟨rows', cols, ?_⟩
    congr 1
    apply Matrix.ext
    intro i j
    change MvPolynomial.pderiv (cols j) (E.get (rows i)) =
      MvPolynomial.pderiv (cols j) (E'.get (rows' i))
    congr 1
    change E[(rows i).val] = (E ++ S.toList)[(rows i).val]
    exact (List.getElem_append_left (rows i).isLt).symm
  have hk : k ≤ n := by rw [← hdim]; exact Bridges.affine_dimension_le V
  have hF : AffineFamily.IsPure {V} k := by
    intro W hW
    have heq : W = V := Finset.mem_singleton.mp hW
    subst W
    exact ⟨hV, hdim⟩
  have hAllF : ∀ f ∈ E', f ∈ (AffineFamily.locus {V}).ideal := by
    simpa only [affine_locus_singleton] using hAll
  have hxF : x ∈ (AffineFamily.locus {V}).points := by
    simpa only [affine_locus_singleton] using hx
  obtain ⟨hgerm, hsmooth, hlocal, hunique⟩ := TrackA.request_pure_family_jacobian_germ
    {V} k hk hF E' hAllF x hxF ⟨m, hm', hmx⟩
  simpa only [hEq] using hsmooth
theorem singleton_from_affine_list {n : ℕ} (V : AffineVariety n) (L : ℕ)
    (hL : 1 ≤ L) (hdefined : AffineFamily.ComponentsDefinedInDegree {V} L) :
    TrackA.FromAffineLists {V} L := by
  refine ⟨1, fun _ => {V}, fun _ => L, (fun _ => ⟨hL, hdefined⟩), ?_, ?_⟩
  · intro W
    constructor
    · intro hW
      exact ⟨0, hW⟩
    · rintro ⟨i, hi⟩
      exact hi
  · simp
theorem regular_equations_from_components (n : ℕ) :
    ∃ Creg : ℕ, 1 ≤ Creg ∧
      ∀ (V : AffineVariety n) (c L : ℕ), V.IsIrreducible →
        V.dimension + c = n → 1 ≤ L → AffineFamily.ComponentsDefinedInDegree {V} L →
        ∃ (g : Fin c → Poly n) (H : Poly n),
          (∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ Creg * L) ∧
          H ∉ V.ideal ∧ H.totalDegree ≤ Creg * L ∧
          ∀ x ∈ V.points, MvPolynomial.eval x H ≠ 0 →
            V.IsSmoothAt x ∧ V.tangentSpace x = ⨅ i : Fin c, LinearMap.ker (differential (g i) x) := by
  classical
  obtain ⟨C, hC, hregular⟩ := TrackA.poly_regularity_exceptional_degree n
  let Creg := 2 * C * (n + 1)
  refine ⟨Creg, by dsimp [Creg]; nlinarith, ?_⟩
  intro V c L hV hcodim hL hdefined
  have hk : V.dimension ≤ n := Bridges.affine_dimension_le V
  have hpure : AffineFamily.IsPure {V} V.dimension := by
    intro W hW
    have heq : W = V := Finset.mem_singleton.mp hW
    subst W
    exact ⟨hV, rfl⟩
  let D := 2 * C * L
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨bad, hbad, hbaddegree, hrank⟩ := hregular {V} V.dimension L D hk hpure hL
    (singleton_from_affine_list V L hL hdefined) (by dsimp [D]; nlinarith)
  have hVnot : V ∉ bad := by
    intro hmem
    have hbadEq : bad = {V} := le_antisymm hbad (Finset.singleton_subset_iff.mpr hmem)
    simp only [hbadEq, AffineFamily.degree, Finset.sum_singleton] at hbaddegree
    have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
    have hmul := (le_div_iff₀ hDpos).mp hbaddegree
    have hprodpos : (0 : ℚ) < (C : ℚ) * V.degree * (L : ℚ) :=
      mul_pos (mul_pos (by exact_mod_cast hC) (zero_lt_one.trans_le (V.one_le_degree hV.ne_top)))
        (by exact_mod_cast (show 0 < L by omega))
    have hmul' : 2 * ((C : ℚ) * V.degree * (L : ℚ)) ≤ (C : ℚ) * V.degree * (L : ℚ) := by
      convert hmul using 1 <;> simp only [D, Nat.cast_mul, Nat.cast_ofNat] <;> ring
    linarith
  obtain ⟨E, hE, hspan⟩ := TrackA.bounded_equation_list {V} D
  have hEideal : ∀ f ∈ E, f ∈ V.ideal := by
    intro f hf
    simpa only [affine_locus_singleton] using (hE f hf).1
  obtain ⟨m, hm, hmnot⟩ := TrackA.generic_rank_detected_by_minor {V} V V.dimension D hk E hE hspan
    (hrank V (Finset.mem_singleton_self V) hVnot)
  have hc : n - V.dimension = c := by omega
  have hm' : m ∈ TrackA.jacobianMinors E c := by simpa only [hc] using hm
  obtain ⟨rows, cols, hmEq⟩ := hm'
  let g : Fin c → Poly n := fun i => E.get (rows i)
  have hgreg : ∀ i, g i ∈ V.ideal ∧ (g i).totalDegree ≤ Creg * L := by
    intro i
    have h := hE (E.get (rows i)) (List.get_mem _ _)
    refine ⟨hEideal _ (List.get_mem _ _), h.2.trans ?_⟩
    calc
      D = D * 1 := (Nat.mul_one D).symm
      _ ≤ D * (n + 1) := Nat.mul_le_mul_left D (by omega)
      _ = Creg * L := by dsimp [D, Creg]; ring
  have hdegree : m.totalDegree ≤ Creg * L := by
    have hmdeg := TrackA.jacobian_minor_totalDegree E D c (fun f hf => (hE f hf).2) m
      (by simpa only [hc] using hm)
    have hcn : c ≤ n := by omega
    apply hmdeg.trans
    calc
      c * (D - 1) ≤ n * D := Nat.mul_le_mul hcn (Nat.sub_le _ _)
      _ ≤ Creg * L := by
        calc
          n * D ≤ (n + 1) * D := Nat.mul_le_mul_right D (by omega)
          _ = Creg * L := by dsimp [D, Creg]; ring
  refine ⟨g, m, hgreg, hmnot, hdegree, ?_⟩
  intro x hx hmx
  have hsmooth := smooth_of_jacobian_minor V hV V.dimension rfl E hEideal m hm x hx hmx
  refine ⟨hsmooth, ?_⟩
  let B : Matrix (Fin c) (Fin n) ℂ := fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (g i))
  have hBdet : (B.submatrix id cols).det ≠ 0 := by
    rw [hmEq, (MvPolynomial.eval x).map_det] at hmx
    exact hmx
  have hBrank : c ≤ B.rank := by
    have h := B.rank_submatrix_le id cols
    rw [Matrix.rank_of_det_ne_zero hBdet, Fintype.card_fin] at h
    exact h
  have hkerdim : Module.finrank ℂ (LinearMap.ker B.mulVecLin) ≤ V.dimension := by
    have hrankdim := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    change B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) = Module.finrank ℂ (Point n) at hrankdim
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrankdim
    omega
  have hker : LinearMap.ker B.mulVecLin = ⨅ i : Fin c, LinearMap.ker (differential (g i) x) := by
    ext v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    simp [B, differential, Matrix.mulVec, dotProduct, MvPolynomial.aeval_eq_eval]
  have htan : V.tangentSpace x ≤ LinearMap.ker B.mulVecLin := by
    rw [hker]
    apply le_iInf
    intro i
    exact iInf_le_of_le ⟨g i, (hgreg i).1⟩ le_rfl
  have htandim : Module.finrank ℂ (V.tangentSpace x) = V.dimension :=
    hsmooth.2.trans (V.localDimension_eq_dimension x hV hx)
  have heq : V.tangentSpace x = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le htan (by rw [htandim]; exact hkerdim)
  exact heq.trans hker
def normalizedDirectionProjection {e : ℕ} (a : Fin e) (v : Point e) : Point e →ₗ[ℂ] Point e :=
  LinearMap.id - (LinearMap.proj a).smulRight v
def normalizedDirectionPullback {e : ℕ} (a : Fin e) (v : Point e) :
    alternatingForms (U := Point e) →ₗ[ℂ] alternatingForms (U := Point e) where
  toFun D := ⟨D.val.comp (normalizedDirectionProjection a v) (normalizedDirectionProjection a v),
    fun x => D.property ((normalizedDirectionProjection a v) x)⟩
  map_add' D E := by
    apply Subtype.ext
    apply LinearMap.BilinForm.ext
    intro x y
    simp [LinearMap.BilinForm.comp_apply]
  map_smul' c D := by
    apply Subtype.ext
    apply LinearMap.BilinForm.ext
    intro x y
    simp [LinearMap.BilinForm.comp_apply]
def coordinateSkewPair (e : ℕ) (i j : Fin e) : alternatingForms (U := Point e) :=
  ⟨MBFibersAux.skewPair e i j, MBFibersAux.skewPair_isAlt e i j⟩
def normalizedKernelPair {e : ℕ} (a : Fin e) (v : Point e) (i j : Fin e) :
    alternatingForms (U := Point e) :=
  normalizedDirectionPullback a v (coordinateSkewPair e i j)
theorem normalizedDirectionPullback_eval_zero {e : ℕ} (a : Fin e) (v : Point e)
    (hva : v a = 1) (D : alternatingForms (U := Point e)) :
    alternatingEvaluation v (normalizedDirectionPullback a v D) = 0 := by
  have hPv : normalizedDirectionProjection a v v = 0 := by
    simp [normalizedDirectionProjection, hva]
  apply LinearMap.ext
  intro x
  change D.val (normalizedDirectionProjection a v v) (normalizedDirectionProjection a v x) = 0
  rw [hPv, map_zero, LinearMap.zero_apply]
theorem normalizedDirectionPullback_eq {e : ℕ} (a : Fin e) (v : Point e)
    (D : alternatingForms (U := Point e)) (hDv : alternatingEvaluation v D = 0) :
    normalizedDirectionPullback a v D = D := by
  apply Subtype.ext
  apply LinearMap.BilinForm.ext
  intro x y
  have hvD : D.val v = 0 := hDv
  have hxv : D.val x v = 0 := by
    have h := D.property.neg_eq v x
    rw [hvD, LinearMap.zero_apply, neg_zero] at h
    exact h.symm
  change D.val (x - x a • v) (y - y a • v) = D.val x y
  simp [map_sub, map_smul, hvD, hxv]
theorem normalizedKernelPair_expansion {e : ℕ} (a : Fin e) (v : Point e) (i j : Fin e) :
    normalizedKernelPair a v i j = coordinateSkewPair e i j -
      v j • coordinateSkewPair e i a - v i • coordinateSkewPair e a j := by
  apply Subtype.ext
  change (MBFibersAux.skewPair e i j).comp (normalizedDirectionProjection a v)
      (normalizedDirectionProjection a v) = MBFibersAux.skewPair e i j -
        v j • MBFibersAux.skewPair e i a - v i • MBFibersAux.skewPair e a j
  apply LinearMap.BilinForm.ext
  intro x y
  simp only [normalizedKernelPair, normalizedDirectionPullback, coordinateSkewPair,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.BilinForm.comp_apply,
    normalizedDirectionProjection, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, MBFibersAux.skewPair,
    LinearMap.BilinForm.linMulLin_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.smul_apply]
  ring
theorem normalized_skew_kernel_span {e : ℕ} (a : Fin e) (v : Point e) (hva : v a = 1) :
    LinearMap.ker (alternatingEvaluation v) =
      Submodule.span ℂ (Set.range (fun p : Fin e × Fin e => normalizedKernelPair a v p.1 p.2)) := by
  classical
  let S := Submodule.span ℂ (Set.range (fun p : Fin e × Fin e => normalizedKernelPair a v p.1 p.2))
  have hmap : (Submodule.span ℂ (Set.range (MBFibersAux.skewElt e))).map
      (normalizedDirectionPullback a v) ≤ S := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro D ⟨p, rfl⟩
    exact Submodule.subset_span ⟨p.val, rfl⟩
  apply le_antisymm
  · intro D hD
    have hDspan : D ∈ Submodule.span ℂ (Set.range (MBFibersAux.skewElt e)) := by
      rw [MBFibersAux.skewElt_span]
      exact Submodule.mem_top
    have hPB := hmap (Submodule.mem_map.mpr ⟨D, hDspan, rfl⟩)
    rw [normalizedDirectionPullback_eq a v D (LinearMap.mem_ker.mp hD)] at hPB
    exact hPB
  · apply Submodule.span_le.mpr
    rintro D ⟨p, rfl⟩
    exact normalizedDirectionPullback_eval_zero a v hva (coordinateSkewPair e p.1 p.2)
theorem coordinateSkewPair_flip (e : ℕ) (i j : Fin e) :
    coordinateSkewPair e i j = -coordinateSkewPair e j i := by
  apply Subtype.ext
  change MBFibersAux.skewPair e i j = -MBFibersAux.skewPair e j i
  unfold MBFibersAux.skewPair
  abel
theorem coordinateSkewPair_self (e : ℕ) (i : Fin e) : coordinateSkewPair e i i = 0 := by
  apply Subtype.ext
  change MBFibersAux.skewPair e i i = 0
  simp [MBFibersAux.skewPair]
def normalCoordinates {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ) :
    Fin e → Fin e → ℂ := fun i j => α (coordinateSkewPair e i j)
theorem normal_map_neg {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ)
    (D : alternatingForms (U := Point e)) : α (-D) = -α D := by
  have h := congrArg α (neg_add_cancel D)
  rw [α.map_add, α.map_zero] at h
  exact eq_neg_of_add_eq_zero_left h
theorem normal_map_sub {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ)
    (D E : alternatingForms (U := Point e)) : α (D - E) = α D - α E := by
  have hsub : D - E = D + (-E) := by
    apply Subtype.ext
    apply LinearMap.BilinForm.ext
    intro x y
    change D.val x y - E.val x y = D.val x y + -E.val x y
    ring
  rw [hsub, α.map_add, normal_map_neg]
  ring
theorem normalCoordinates_flip {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ)
    (i j : Fin e) : normalCoordinates α i j = -normalCoordinates α j i := by
  unfold normalCoordinates
  rw [coordinateSkewPair_flip]
  exact normal_map_neg α _
theorem normalCoordinates_self {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ)
    (i : Fin e) : normalCoordinates α i i = 0 := by
  simp [normalCoordinates, coordinateSkewPair_self]
theorem normalCoordinates_injective (e : ℕ) :
    Function.Injective (normalCoordinates (e := e)) := by
  intro α β h
  have hspan : Submodule.span ℂ (Set.range (MBFibersAux.skewElt e)) ≤ LinearMap.ker (α - β) := by
    apply Submodule.span_le.mpr
    rintro D ⟨p, rfl⟩
    have hp := congrFun (congrFun h p.val.1) p.val.2
    change α (MBFibersAux.skewElt e p) - β (MBFibersAux.skewElt e p) = 0
    exact sub_eq_zero.mpr hp
  apply LinearMap.ext
  intro D
  have hD : D ∈ Submodule.span ℂ (Set.range (MBFibersAux.skewElt e)) := by
    rw [MBFibersAux.skewElt_span]
    exact Submodule.mem_top
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hspan hD))
theorem normalizedKernelPair_normal {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ)
    (a : Fin e) (v : Point e) (i j : Fin e) :
    α (normalizedKernelPair a v i j) = normalCoordinates α i j +
      v j * normalCoordinates α a i - v i * normalCoordinates α a j := by
  rw [normalizedKernelPair_expansion]
  rw [normal_map_sub, normal_map_sub, α.map_smul, α.map_smul]
  simp only [smul_eq_mul]
  change normalCoordinates α i j - v j * normalCoordinates α i a -
    v i * normalCoordinates α a j = _
  rw [normalCoordinates_flip α i a]
  ring
def SkewChartConstraints {K : Type*} [Field K] {e : ℕ}
    (w : Fin e → Fin e → K) (a : Fin e) (v : Fin e → K) : Prop :=
  ∀ i j, w i j = v i * w a j - v j * w a i
theorem annihilates_skew_kernel_iff {e : ℕ} (α : alternatingForms (U := Point e) →ₗ[ℂ] ℂ)
    (a : Fin e) (v : Point e) (hva : v a = 1) :
    LinearMap.ker (alternatingEvaluation v) ≤ LinearMap.ker α ↔
      SkewChartConstraints (normalCoordinates α) a v := by
  rw [normalized_skew_kernel_span a v hva]
  constructor
  · intro h i j
    have hmem := h (Submodule.subset_span ⟨(i, j), rfl⟩)
    have hz := LinearMap.mem_ker.mp hmem
    rw [normalizedKernelPair_normal] at hz
    linear_combination hz
  · intro h
    apply Submodule.span_le.mpr
    rintro D ⟨p, rfl⟩
    change α (normalizedKernelPair a v p.1 p.2) = 0
    rw [normalizedKernelPair_normal]
    linear_combination h p.1 p.2
def directionGraph {K : Type*} [Field K] {e : ℕ}
    (w : Fin e → Fin e → K) (a b : Fin e) (t : K) : Fin e → K :=
  fun i => (w i b + t * w a i) / w a b
def directionResidualConstant {K : Type*} [Field K] {e : ℕ}
    (w u : Fin e → Fin e → K) (a b i j : Fin e) : K :=
  u i j * w a b - w i b * u a j + w j b * u a i
def directionResidualLinear {K : Type*} [Field K] {e : ℕ}
    (w u : Fin e → Fin e → K) (a b i j : Fin e) : K :=
  w a j * u a i - w a i * u a j
theorem directionGraph_of_constraints {K : Type*} [Field K] {e : ℕ}
    (w : Fin e → Fin e → K) (a b : Fin e) (hwpivot : w a b ≠ 0)
    (v : Fin e → K) (hv : SkewChartConstraints w a v) :
    v = directionGraph w a b (v b) := by
  funext i
  apply (eq_div_iff hwpivot).mpr
  have h := hv i b
  linear_combination -h
theorem directionGraph_constraints_iff {K : Type*} [Field K] {e : ℕ}
    (w u : Fin e → Fin e → K) (a b : Fin e) (hwpivot : w a b ≠ 0) (t : K) :
    SkewChartConstraints u a (directionGraph w a b t) ↔
      ∀ i j, directionResidualConstant w u a b i j + t * directionResidualLinear w u a b i j = 0 := by
  have hid (i j : Fin e) :
      directionResidualConstant w u a b i j + t * directionResidualLinear w u a b i j =
        (u i j - directionGraph w a b t i * u a j + directionGraph w a b t j * u a i) * w a b := by
    dsimp [directionResidualConstant, directionResidualLinear, directionGraph]
    field_simp [hwpivot]
    ring
  constructor
  · intro hv i j
    rw [hid]
    have hz : u i j - directionGraph w a b t i * u a j + directionGraph w a b t j * u a i = 0 := by
      linear_combination hv i j
    rw [hz, zero_mul]
  · intro h i j
    have hm := h i j
    rw [hid] at hm
    have hz := (mul_eq_zero.mp hm).resolve_right hwpivot
    linear_combination hz
theorem direction_line_normals_proportional {K : Type*} [Field K] {e : ℕ}
    (w u : Fin e → Fin e → K) (a b : Fin e) (hwpivot : w a b ≠ 0)
    (hw : ∀ i j, directionResidualConstant w w a b i j = 0)
    (hu0 : ∀ i j, directionResidualConstant w u a b i j = 0)
    (hu1 : ∀ i j, directionResidualLinear w u a b i j = 0) :
    ∀ i j, u i j = (u a b / w a b) * w i j := by
  have haj (j : Fin e) : u a j * w a b = u a b * w a j := by
    have h := hu1 b j
    dsimp [directionResidualLinear] at h
    linear_combination -h
  intro i j
  have h (i j : Fin e) : (u i j * w a b - w i b * u a j + w j b * u a i) * w a b = 0 := by
    have hz := hu0 i j
    dsimp [directionResidualConstant] at hz
    exact mul_eq_zero_of_left hz _
  have hwi := hw i j
  dsimp [directionResidualConstant] at hwi
  have hprod : (u i j * w a b - u a b * w i j) * w a b = 0 := by
    linear_combination h i j - w j b * haj i + w i b * haj j - u a b * hwi
  have hcancel := (mul_eq_zero.mp hprod).resolve_right hwpivot
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hwpivot).mpr (sub_eq_zero.mp hcancel)
theorem differential_apply_sum {n : ℕ} (f : Poly n) (x d : Point n) :
    differential f x d = ∑ i : Fin n, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * d i := by
  simp [differential, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
theorem differential_mul_apply {n : ℕ} (f g : Poly n) (x d : Point n) :
    differential (f * g) x d = MvPolynomial.aeval x f * differential g x d +
      MvPolynomial.aeval x g * differential f x d := by
  simp only [differential_apply_sum]
  calc
    (∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (f * g)) * d i) =
        ∑ i, (MvPolynomial.aeval x f * MvPolynomial.aeval x (MvPolynomial.pderiv i g) +
          MvPolynomial.aeval x g * MvPolynomial.aeval x (MvPolynomial.pderiv i f)) * d i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Derivation.leibniz]
      simp [smul_eq_mul]
    _ = _ := by
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
theorem differential_X_apply {n : ℕ} (i : Fin n) (x d : Point n) :
    differential (MvPolynomial.X i : Poly n) x d = d i := by
  simp [differential_apply_sum, MvPolynomial.pderiv_X, Pi.single_apply]
def polynomialLine {n : ℕ} (x d : Point n) : Poly n →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (d i))
theorem eval_polynomialLine {n : ℕ} (x d : Point n) (f : Poly n) (t : ℂ) :
    Polynomial.aeval t (polynomialLine x d f) = MvPolynomial.aeval (x + t • d) f := by
  unfold polynomialLine
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y : Point n => MvPolynomial.aeval y f)
  funext i
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] <;> ring
theorem polynomialLine_derivative_zero {n : ℕ} (f : Poly n) (x d : Point n) :
    Polynomial.aeval 0 (polynomialLine x d f).derivative = differential f x d := by
  have heval (g : Poly n) : Polynomial.aeval 0 (polynomialLine x d g) = MvPolynomial.aeval x g := by
    simpa using eval_polynomialLine x d g 0
  induction f using MvPolynomial.induction_on with
  | C c => simp [polynomialLine, differential_apply_sum, MvPolynomial.pderiv_C]
  | add f g hf hg =>
    rw [map_add, Polynomial.derivative_add, map_add, hf, hg]
    simp [differential_apply_sum, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hXi : Polynomial.aeval 0 (polynomialLine x d (MvPolynomial.X i)).derivative = d i := by
      simp [polynomialLine]
    rw [map_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul, hf, hXi, heval, heval]
    rw [differential_mul_apply, differential_X_apply, MvPolynomial.aeval_X]
    ring
theorem polynomial_line_differential_zero {n : ℕ} (f : Poly n) (x d : Point n)
    (hzero : ∀ t : ℂ, MvPolynomial.aeval (x + t • d) f = 0) : differential f x d = 0 := by
  have hline : polynomialLine x d f = 0 := by
    apply Polynomial.funext
    intro t
    change Polynomial.aeval t (polynomialLine x d f) = Polynomial.aeval t (0 : Polynomial ℂ)
    rw [map_zero, eval_polynomialLine]
    exact hzero t
  have h := polynomialLine_derivative_zero f x d
  rw [hline] at h
  simpa using h.symm
theorem evaluationFlat_direction_tangent {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (V : AffineVariety (skewDim e))
    (hflat : evaluationFlat C p ⊆ V.points) (x : Point (skewDim e))
    (hx : x ∈ evaluationFlat C p) (d : Point (skewDim e))
    (hd : alternatingEvaluation (firstPoint p.rep) (C.decode d) = 0) :
    d ∈ V.tangentSpace x := by
  rw [AffineVariety.tangentSpace, Submodule.mem_iInf]
  intro f
  apply polynomial_line_differential_zero f.val x d
  intro t
  have hxt : x + t • d ∈ evaluationFlat C p := by
    change alternatingEvaluation (firstPoint p.rep) (C.decode (x + t • d)) =
      covectorOfPoint (secondPoint p.rep)
    rw [map_add, map_smul, map_add, map_smul, hd, smul_zero, add_zero]
    exact hx
  exact hflat hxt f.val f.property
def normalPolynomial {e : ℕ} (C : SkewCoordinates e) (f : Poly (skewDim e))
    (i j : Fin e) : Poly (skewDim e) :=
  ∑ k : Fin (skewDim e), MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i j)) k) *
    MvPolynomial.pderiv k f
theorem eval_normalPolynomial {e : ℕ} (C : SkewCoordinates e) (f : Poly (skewDim e))
    (x : Point (skewDim e)) (i j : Fin e) :
    MvPolynomial.aeval x (normalPolynomial C f i j) =
      normalCoordinates ((differential f x).comp C.decode.symm.toLinearMap) i j := by
  simp only [normalPolynomial, map_sum, map_mul, MvPolynomial.aeval_C,
    normalCoordinates, LinearMap.comp_apply]
  rw [differential_apply_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _
theorem normalPolynomial_self {e : ℕ} (C : SkewCoordinates e) (f : Poly (skewDim e))
    (i : Fin e) : normalPolynomial C f i i = 0 := by
  apply MvPolynomial.funext
  intro x
  change MvPolynomial.aeval x (normalPolynomial C f i i) = MvPolynomial.aeval x 0
  rw [map_zero, eval_normalPolynomial]
  exact normalCoordinates_self _ i
theorem normalPolynomial_degree_le {e : ℕ} (C : SkewCoordinates e) (f : Poly (skewDim e))
    (D : ℕ) (hf : f.totalDegree ≤ D) (i j : Fin e) :
    (normalPolynomial C f i j).totalDegree ≤ D - 1 := by
  unfold normalPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  calc
    (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i j)) k) * MvPolynomial.pderiv k f).totalDegree ≤
        (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i j)) k)).totalDegree +
          (MvPolynomial.pderiv k f).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (MvPolynomial.pderiv k f).totalDegree := by simp
    _ ≤ D - 1 := OAI.QuarticPowerFree.pderiv_degree_le_sub_one f D hf k
theorem contained_flat_normal_constraints {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (V : AffineVariety (skewDim e))
    (hflat : evaluationFlat C p ⊆ V.points) (x : Point (skewDim e))
    (hx : x ∈ evaluationFlat C p) (f : Poly (skewDim e)) (hf : f ∈ V.ideal)
    (v : Point e) (a : Fin e) (hva : v a = 1) (t : ℂ)
    (ht : firstPoint p.rep = t • v) :
    SkewChartConstraints (fun i j => MvPolynomial.aeval x (normalPolynomial C f i j)) a v := by
  let α := (differential f x).comp C.decode.symm.toLinearMap
  have hker : LinearMap.ker (alternatingEvaluation v) ≤ LinearMap.ker α := by
    intro D hD
    have hd : alternatingEvaluation (firstPoint p.rep) (C.decode (C.decode.symm D)) = 0 := by
      rw [LinearEquiv.apply_symm_apply]
      change D.val (firstPoint p.rep) = 0
      rw [ht, map_smul]
      have hDv : D.val v = 0 := hD
      rw [hDv, smul_zero]
    have htan := evaluationFlat_direction_tangent C p V hflat x hx (C.decode.symm D) hd
    rw [AffineVariety.tangentSpace, Submodule.mem_iInf] at htan
    exact htan ⟨f, hf⟩
  have h := (annihilates_skew_kernel_iff α a v hva).mp hker
  intro i j
  simpa only [eval_normalPolynomial, α] using h i j
structure PolynomialFraction {n : ℕ} (V : AffineVariety n) (D : ℕ) where
  numerator : Poly n
  denominator : Poly n
  denominator_proper : denominator ∉ V.ideal
  numerator_degree : numerator.totalDegree ≤ D
  denominator_degree : denominator.totalDegree ≤ D
namespace PolynomialFraction
def eval {n D : ℕ} {V : AffineVariety n} (F : PolynomialFraction V D) (x : Point n) : ℂ :=
  MvPolynomial.aeval x F.numerator / MvPolynomial.aeval x F.denominator
def ofPolynomial {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (f : Poly n) (D : ℕ) (hf : f.totalDegree ≤ D) : PolynomialFraction V D :=
  { numerator := f
    denominator := 1
    denominator_proper := hV.one_notMem
    numerator_degree := hf
    denominator_degree := by simp }
def add {n D E : ℕ} {V : AffineVariety n} (hV : V.IsIrreducible)
    (F : PolynomialFraction V D) (G : PolynomialFraction V E) : PolynomialFraction V (D + E) :=
  { numerator := F.numerator * G.denominator + G.numerator * F.denominator
    denominator := F.denominator * G.denominator
    denominator_proper := fun h => (hV.mem_or_mem h).elim F.denominator_proper G.denominator_proper
    numerator_degree := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add F.numerator_degree G.denominator_degree)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by have := Nat.add_le_add G.numerator_degree F.denominator_degree; omega)
    denominator_degree := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add F.denominator_degree G.denominator_degree) }
def mul {n D E : ℕ} {V : AffineVariety n} (hV : V.IsIrreducible)
    (F : PolynomialFraction V D) (G : PolynomialFraction V E) : PolynomialFraction V (D + E) :=
  { numerator := F.numerator * G.numerator
    denominator := F.denominator * G.denominator
    denominator_proper := fun h => (hV.mem_or_mem h).elim F.denominator_proper G.denominator_proper
    numerator_degree := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add F.numerator_degree G.numerator_degree)
    denominator_degree := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add F.denominator_degree G.denominator_degree) }
def neg {n D : ℕ} {V : AffineVariety n} (F : PolynomialFraction V D) : PolynomialFraction V D :=
  { numerator := -F.numerator
    denominator := F.denominator
    denominator_proper := F.denominator_proper
    numerator_degree := by simpa using F.numerator_degree
    denominator_degree := F.denominator_degree }
def inv {n D : ℕ} {V : AffineVariety n} (F : PolynomialFraction V D)
    (hf : F.numerator ∉ V.ideal) : PolynomialFraction V D :=
  { numerator := F.denominator
    denominator := F.numerator
    denominator_proper := hf
    numerator_degree := F.denominator_degree
    denominator_degree := F.numerator_degree }
def pderiv {n D : ℕ} {V : AffineVariety n} (hV : V.IsIrreducible)
    (F : PolynomialFraction V D) (i : Fin n) : PolynomialFraction V (2 * D) :=
  { numerator := MvPolynomial.pderiv i F.numerator * F.denominator -
      F.numerator * MvPolynomial.pderiv i F.denominator
    denominator := F.denominator * F.denominator
    denominator_proper := fun h => (hV.mem_or_mem h).elim F.denominator_proper F.denominator_proper
    numerator_degree := by
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        have hd := OAI.QuarticPowerFree.pderiv_degree_le_sub_one F.numerator D F.numerator_degree i
        have hden := F.denominator_degree
        omega
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        have hd := OAI.QuarticPowerFree.pderiv_degree_le_sub_one F.denominator D F.denominator_degree i
        have hnum := F.numerator_degree
        omega
    denominator_degree := (MvPolynomial.totalDegree_mul _ _).trans
      (by have := Nat.add_le_add F.denominator_degree F.denominator_degree; omega) }
theorem eval_add {n D E : ℕ} {V : AffineVariety n} (hV : V.IsIrreducible)
    (F : PolynomialFraction V D) (G : PolynomialFraction V E) (x : Point n)
    (hf : MvPolynomial.aeval x F.denominator ≠ 0) (hg : MvPolynomial.aeval x G.denominator ≠ 0) :
    (F.add hV G).eval x = F.eval x + G.eval x := by
  dsimp [add, eval]
  simp only [MvPolynomial.aeval_eq_eval] at hf hg ⊢
  simp only [map_add, map_mul]
  field_simp [hf, hg] <;> ring
theorem eval_mul {n D E : ℕ} {V : AffineVariety n} (hV : V.IsIrreducible)
    (F : PolynomialFraction V D) (G : PolynomialFraction V E) (x : Point n) :
    (F.mul hV G).eval x = F.eval x * G.eval x := by
  simp [mul, eval, map_mul, mul_div_mul_comm]
end PolynomialFraction
def ControlledRulings.mono {e M : ℕ} {C : SkewCoordinates e} {V : AffineVariety (skewDim e)}
    {L L' : ℝ} (F : ControlledRulings C V M L) (hL : L ≤ L') : ControlledRulings C V M L' :=
  { F with section_degree := F.section_degree.trans hL }
abbrev CarrierField {n : ℕ} (V : AffineVariety n) := FractionRing (Poly n ⧸ V.ideal)
def coordinateMap {n : ℕ} (V : AffineVariety n) : Poly n →+* CarrierField V :=
  (algebraMap (Poly n ⧸ V.ideal) (CarrierField V)).comp (Ideal.Quotient.mk V.ideal)
theorem coordinateMap_eq_zero_iff {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime] (f : Poly n) :
    coordinateMap V f = 0 ↔ f ∈ V.ideal := by
  constructor
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (Poly n ⧸ V.ideal) (CarrierField V)
    simpa only [coordinateMap, RingHom.comp_apply, map_zero] using h
  · intro h
    simp only [coordinateMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]
namespace PolynomialFraction
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
def value {D : ℕ} (F : PolynomialFraction V D) : CarrierField V :=
  coordinateMap V F.numerator / coordinateMap V F.denominator
theorem value_denominator_ne_zero {D : ℕ} (F : PolynomialFraction V D) :
    coordinateMap V F.denominator ≠ 0 :=
  fun h => F.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
theorem value_eq_zero_iff {D : ℕ} (F : PolynomialFraction V D) :
    F.value = 0 ↔ F.numerator ∈ V.ideal := by
  rw [value, div_eq_zero_iff]
  simp only [F.value_denominator_ne_zero, or_false]
  exact coordinateMap_eq_zero_iff V _
theorem value_add {D E : ℕ} (F : PolynomialFraction V D) (G : PolynomialFraction V E) :
    (F.add (inferInstance : V.ideal.IsPrime) G).value = F.value + G.value := by
  dsimp [value, add]
  simp only [map_add, map_mul]
  field_simp [F.value_denominator_ne_zero, G.value_denominator_ne_zero] <;> ring
theorem value_mul {D E : ℕ} (F : PolynomialFraction V D) (G : PolynomialFraction V E) :
    (F.mul (inferInstance : V.ideal.IsPrime) G).value = F.value * G.value := by
  simp [value, mul, map_mul, mul_div_mul_comm]
theorem value_neg {D : ℕ} (F : PolynomialFraction V D) : F.neg.value = -F.value := by
  simp [value, neg, neg_div]
theorem value_inv {D : ℕ} (F : PolynomialFraction V D) (hf : F.numerator ∉ V.ideal) :
    (F.inv hf).value = (F.value)⁻¹ := by simp [value, inv]
theorem value_eq_iff_cross_mem {D E : ℕ} (F : PolynomialFraction V D) (G : PolynomialFraction V E) :
    F.value = G.value ↔ F.numerator * G.denominator - G.numerator * F.denominator ∈ V.ideal := by
  rw [value, value, div_eq_div_iff F.value_denominator_ne_zero G.value_denominator_ne_zero]
  rw [← (coordinateMap V).map_mul, ← (coordinateMap V).map_mul, ← sub_eq_zero,
    ← (coordinateMap V).map_sub, coordinateMap_eq_zero_iff]
theorem eval_eq_of_value_eq {D E : ℕ} (F : PolynomialFraction V D) (G : PolynomialFraction V E)
    (h : F.value = G.value) (x : Point n) (hx : x ∈ V.points)
    (hf : MvPolynomial.aeval x F.denominator ≠ 0) (hg : MvPolynomial.aeval x G.denominator ≠ 0) :
    F.eval x = G.eval x := by
  have hmem := (F.value_eq_iff_cross_mem G).mp h
  have hz := hx _ hmem
  simp only [map_sub, map_mul] at hz
  exact (div_eq_div_iff hf hg).mpr (sub_eq_zero.mp hz)
end PolynomialFraction
def FractionBound {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (D : ℕ) (x : CarrierField V) : Prop :=
  ∃ F : PolynomialFraction V D, F.value = x
namespace FractionBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem mono {D E : ℕ} {x : CarrierField V} (hx : FractionBound V D x) (hDE : D ≤ E) :
    FractionBound V E x := by
  obtain ⟨F, hF⟩ := hx
  refine ⟨{ numerator := F.numerator
            denominator := F.denominator
            denominator_proper := F.denominator_proper
            numerator_degree := F.numerator_degree.trans hDE
            denominator_degree := F.denominator_degree.trans hDE }, hF⟩
theorem zero (D : ℕ) : FractionBound V D (0 : CarrierField V) := by
  refine ⟨PolynomialFraction.ofPolynomial V (inferInstance : V.ideal.IsPrime) 0 D (by simp), ?_⟩
  simp [PolynomialFraction.ofPolynomial, PolynomialFraction.value]
theorem polynomial (f : Poly n) (D : ℕ) (hf : f.totalDegree ≤ D) :
    FractionBound V D (coordinateMap V f) := by
  refine ⟨PolynomialFraction.ofPolynomial V (inferInstance : V.ideal.IsPrime) f D hf, ?_⟩
  simp [PolynomialFraction.ofPolynomial, PolynomialFraction.value]
theorem add {D E : ℕ} {x y : CarrierField V} (hx : FractionBound V D x) (hy : FractionBound V E y) :
    FractionBound V (D + E) (x + y) := by
  obtain ⟨F, rfl⟩ := hx
  obtain ⟨G, rfl⟩ := hy
  exact ⟨F.add (inferInstance : V.ideal.IsPrime) G, F.value_add G⟩
theorem mul {D E : ℕ} {x y : CarrierField V} (hx : FractionBound V D x) (hy : FractionBound V E y) :
    FractionBound V (D + E) (x * y) := by
  obtain ⟨F, rfl⟩ := hx
  obtain ⟨G, rfl⟩ := hy
  exact ⟨F.mul (inferInstance : V.ideal.IsPrime) G, F.value_mul G⟩
theorem neg {D : ℕ} {x : CarrierField V} (hx : FractionBound V D x) : FractionBound V D (-x) := by
  obtain ⟨F, rfl⟩ := hx
  exact ⟨F.neg, F.value_neg⟩
theorem sub {D E : ℕ} {x y : CarrierField V} (hx : FractionBound V D x) (hy : FractionBound V E y) :
    FractionBound V (D + E) (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg
theorem inv {D : ℕ} {x : CarrierField V} (hx : FractionBound V D x) (hx0 : x ≠ 0) :
    FractionBound V D x⁻¹ := by
  obtain ⟨F, hF⟩ := hx
  have hf : F.numerator ∉ V.ideal := by
    intro hnum
    exact hx0 (hF.symm.trans (F.value_eq_zero_iff.mpr hnum))
  exact ⟨F.inv hf, F.value_inv hf |>.trans (congrArg Inv.inv hF)⟩
theorem div {D E : ℕ} {x y : CarrierField V} (hx : FractionBound V D x) (hy : FractionBound V E y)
    (hy0 : y ≠ 0) : FractionBound V (D + E) (x / y) := by
  simpa [div_eq_mul_inv] using hx.mul (hy.inv hy0)
theorem sum {ι : Type*} (s : Finset ι) (f : ι → CarrierField V) (D : ℕ)
    (hf : ∀ i ∈ s, FractionBound V D (f i)) :
    FractionBound V (s.card * D) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (V := V) 0
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Nat.succ_mul, Nat.add_comm] using hi'.add hs
end FractionBound
def CoefficientBound {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (D : ℕ) (p : Polynomial (CarrierField V)) : Prop :=
  ∀ i : ℕ, FractionBound V D (p.coeff i)
namespace CoefficientBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem mono {D E : ℕ} {p : Polynomial (CarrierField V)} (hp : CoefficientBound V D p) (hDE : D ≤ E) :
    CoefficientBound V E p := fun i => (hp i).mono hDE
theorem zero (D : ℕ) : CoefficientBound V D (0 : Polynomial (CarrierField V)) := by
  intro i
  simpa using FractionBound.zero (V := V) D
theorem C {D : ℕ} {x : CarrierField V} (hx : FractionBound V D x) :
    CoefficientBound V D (Polynomial.C x) := by
  intro i
  cases i with
  | zero => simpa using hx
  | succ i => simpa using FractionBound.zero (V := V) D
theorem add {D E : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hq : CoefficientBound V E q) : CoefficientBound V (D + E) (p + q) := by
  intro i
  simpa only [Polynomial.coeff_add] using (hp i).add (hq i)
theorem neg {D : ℕ} {p : Polynomial (CarrierField V)} (hp : CoefficientBound V D p) :
    CoefficientBound V D (-p) := by
  intro i
  simpa only [Polynomial.coeff_neg] using (hp i).neg
theorem sub {D E : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hq : CoefficientBound V E q) : CoefficientBound V (D + E) (p - q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg
theorem C_mul {D E : ℕ} {x : CarrierField V} {p : Polynomial (CarrierField V)}
    (hx : FractionBound V D x) (hp : CoefficientBound V E p) : CoefficientBound V (D + E) (Polynomial.C x * p) := by
  intro i
  simpa only [Polynomial.coeff_C_mul] using hx.mul (hp i)
theorem mul_C {D E : ℕ} {x : CarrierField V} {p : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hx : FractionBound V E x) : CoefficientBound V (D + E) (p * Polynomial.C x) := by
  intro i
  simpa only [Polynomial.coeff_mul_C] using (hp i).mul hx
theorem mul_X_pow {D : ℕ} {p : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (k : ℕ) : CoefficientBound V D (p * Polynomial.X ^ k) := by
  intro i
  rw [Polynomial.coeff_mul_X_pow']
  split
  · exact hp _
  · exact FractionBound.zero D
theorem mul {D E : ℕ} {p q : Polynomial (CarrierField V)} (hp : CoefficientBound V D p)
    (hq : CoefficientBound V E q) (d : ℕ) (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d) :
    CoefficientBound V ((2 * d + 1) * (D + E)) (p * q) := by
  intro i
  by_cases hi : i ≤ 2 * d
  · rw [Polynomial.coeff_mul]
    have h := FractionBound.sum (Finset.HasAntidiagonal.antidiagonal i) (fun j => p.coeff j.1 * q.coeff j.2)
      (D + E) (fun j hj => (hp j.1).mul (hq j.2))
    rw [Finset.Nat.card_antidiagonal] at h
    exact h.mono (Nat.mul_le_mul_right (D + E) (by omega))
  · have hdegree : (p * q).natDegree < i := by
      have hmul := Polynomial.natDegree_mul_le (p := p) (q := q)
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdegree]
    exact FractionBound.zero _
end CoefficientBound
namespace CoefficientBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem monic_step {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hq : CoefficientBound V D q) (k : ℕ) :
    CoefficientBound V (3 * D) (p - q * (Polynomial.C p.leadingCoeff * Polynomial.X ^ k)) := by
  have hlc : FractionBound V D p.leadingCoeff := hp p.natDegree
  have hprod := (hq.mul_C hlc).mul_X_pow k
  have hsub := hp.sub hprod
  simpa only [mul_assoc, show D + (D + D) = 3 * D by omega] using hsub
theorem modByMonic_step {p q : Polynomial (CarrierField V)} (hq : q.Monic)
    (hstep : q.degree ≤ p.degree ∧ p ≠ 0) :
    p %ₘ q = (p - q * (Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree))) %ₘ q := by
  simp only [Polynomial.modByMonic, dif_pos hq]
  conv_lhs => rw [Polynomial.divModByMonicAux]
  simp only [dif_pos hstep]
theorem monic_remainder {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hqbound : CoefficientBound V D q) (hq : q.Monic) :
    CoefficientBound V (3 ^ (p.natDegree + 1) * D) (p %ₘ q) := by
  classical
  generalize hm : p.natDegree = m
  induction m using Nat.strong_induction_on generalizing p D with
  | ind m ih =>
    by_cases hp0 : p = 0
    · subst p
      simpa using zero (V := V) (3 ^ (m + 1) * D)
    by_cases hqp : q.degree ≤ p.degree
    · let r := p - q * (Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree))
      have hrbound : CoefficientBound V (3 * D) r := hp.monic_step hqbound _
      have hqbound' : CoefficientBound V (3 * D) q := hqbound.mono (by omega)
      rw [modByMonic_step hq ⟨hqp, hp0⟩]
      change CoefficientBound V (3 ^ (m + 1) * D) (r %ₘ q)
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.zero_modByMonic]
        exact zero _
      have hdegree : r.degree < p.degree := Polynomial.div_wf_lemma ⟨hqp, hp0⟩ hq
      have hnat : r.natDegree < p.natDegree := by
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp0] at hdegree
        exact_mod_cast hdegree
      have hrec := ih r.natDegree (by omega) hrbound hqbound' rfl
      apply hrec.mono
      calc
        3 ^ (r.natDegree + 1) * (3 * D) = 3 ^ (r.natDegree + 2) * D := by
          rw [show r.natDegree + 2 = (r.natDegree + 1) + 1 by omega, pow_succ]
          ring
        _ ≤ 3 ^ (m + 1) * D :=
          Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [(Polynomial.modByMonic_eq_self_iff hq).mpr (lt_of_not_ge hqp)]
      apply hp.mono
      calc
        D = 1 * D := (one_mul D).symm
        _ ≤ 3 ^ (m + 1) * D := Nat.mul_le_mul_right D (one_le_pow₀ (by norm_num))
end CoefficientBound
namespace CoefficientBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem remainder {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hqbound : CoefficientBound V D q)
    (d : ℕ) (hpdeg : p.natDegree ≤ d) :
    CoefficientBound V ((2 * 3 ^ (d + 1)) * D) (p % q) := by
  classical
  by_cases hq0 : q = 0
  · rw [hq0, EuclideanDomain.mod_zero]
    apply hp.mono
    have hpow : 1 ≤ 3 ^ (d + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hlead : FractionBound V D q.leadingCoeff := hqbound q.natDegree
  have hscaled : CoefficientBound V (2 * D) (q * Polynomial.C q.leadingCoeff⁻¹) := by
    simpa only [two_mul] using hqbound.mul_C (hlead.inv hlc)
  rw [Polynomial.mod_def]
  have hresult := monic_remainder (hp.mono (show D ≤ 2 * D by omega)) hscaled
    (Polynomial.monic_mul_leadingCoeff_inv hq0)
  apply hresult.mono
  calc
    3 ^ (p.natDegree + 1) * (2 * D) ≤ 3 ^ (d + 1) * (2 * D) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = (2 * 3 ^ (d + 1)) * D := by ring
theorem euclidean_gcd {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hq : CoefficientBound V D q)
    (d : ℕ) (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d) :
    CoefficientBound V ((2 * 3 ^ (d + 1)) ^ (p.natDegree + 1) * D) (EuclideanDomain.gcd p q) := by
  classical
  let M := 2 * 3 ^ (d + 1)
  have hM : 1 ≤ M := by dsimp [M]; have h := one_le_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (n := d + 1); omega
  generalize hm : p.natDegree = m
  induction m using Nat.strong_induction_on generalizing p q D with
  | ind m ih =>
    by_cases hp0 : p = 0
    · rw [hp0, EuclideanDomain.gcd_zero_left]
      apply hq.mono
      simpa only [one_mul, M] using Nat.mul_le_mul_right D (one_le_pow₀ hM (n := m + 1))
    have hr := hq.remainder hp d hqdeg
    have hp' : CoefficientBound V (M * D) p := hp.mono (by nlinarith)
    rw [EuclideanDomain.gcd_val]
    by_cases hr0 : q % p = 0
    · rw [hr0, EuclideanDomain.gcd_zero_left]
      apply hp.mono
      simpa only [one_mul, M] using Nat.mul_le_mul_right D (one_le_pow₀ hM (n := m + 1))
    have hdegree : (q % p).degree < p.degree := Polynomial.degree_mod_lt q hp0
    have hnat : (q % p).natDegree < p.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp0] at hdegree
      exact_mod_cast hdegree
    have hrdeg : (q % p).natDegree ≤ d := by omega
    have hrec := ih (q % p).natDegree (by omega) hr hp' hrdeg hpdeg rfl
    apply hrec.mono
    calc
      M ^ ((q % p).natDegree + 1) * (M * D) = M ^ ((q % p).natDegree + 2) * D := by
        rw [show (q % p).natDegree + 2 = ((q % p).natDegree + 1) + 1 by omega, pow_succ]
        ring
      _ ≤ M ^ (m + 1) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hM (by omega))
end CoefficientBound
namespace FractionBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem natCast (k D : ℕ) : FractionBound V D (k : CarrierField V) := by
  have hk : (k : Poly n) = MvPolynomial.C (k : ℂ) := (map_natCast MvPolynomial.C k).symm
  have h := polynomial (V := V) (k : Poly n) D
    (by rw [hk]; simp only [MvPolynomial.totalDegree_C, Nat.zero_le])
  simpa only [map_natCast] using h
end FractionBound
namespace CoefficientBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem derivative {D : ℕ} {p : Polynomial (CarrierField V)} (hp : CoefficientBound V D p) :
    CoefficientBound V D p.derivative := by
  intro i
  rw [Polynomial.coeff_derivative]
  simpa only [Nat.add_zero, Nat.cast_add, Nat.cast_one] using
    (hp (i + 1)).mul (FractionBound.natCast (V := V) (i + 1) 0)
theorem divByMonic_step {p q : Polynomial (CarrierField V)} (hq : q.Monic)
    (hstep : q.degree ≤ p.degree ∧ p ≠ 0) :
    p /ₘ q = Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree) +
      (p - q * (Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree))) /ₘ q := by
  simp only [Polynomial.divByMonic, dif_pos hq]
  conv_lhs => rw [Polynomial.divModByMonicAux]
  simp only [dif_pos hstep]
theorem monic_quotient {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hqbound : CoefficientBound V D q) (hq : q.Monic) :
    CoefficientBound V (4 ^ (p.natDegree + 1) * D) (p /ₘ q) := by
  classical
  generalize hm : p.natDegree = m
  induction m using Nat.strong_induction_on generalizing p D with
  | ind m ih =>
    by_cases hp0 : p = 0
    · subst p
      simpa using zero (V := V) (4 ^ (m + 1) * D)
    by_cases hqp : q.degree ≤ p.degree
    · let r := p - q * (Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree))
      let z := Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree)
      have hz : CoefficientBound V D z := (C (hp p.natDegree)).mul_X_pow _
      have hrbound : CoefficientBound V (3 * D) r := hp.monic_step hqbound _
      have hqbound' : CoefficientBound V (3 * D) q := hqbound.mono (by omega)
      rw [divByMonic_step hq ⟨hqp, hp0⟩]
      change CoefficientBound V (4 ^ (m + 1) * D) (z + r /ₘ q)
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.zero_divByMonic, add_zero]
        apply hz.mono
        simpa only [one_mul] using Nat.mul_le_mul_right D
          (one_le_pow₀ (by norm_num : 1 ≤ (4 : ℕ)) (n := m + 1))
      have hdegree : r.degree < p.degree := Polynomial.div_wf_lemma ⟨hqp, hp0⟩ hq
      have hnat : r.natDegree < p.natDegree := by
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp0] at hdegree
        exact_mod_cast hdegree
      have hrec := ih r.natDegree (by omega) hrbound hqbound' rfl
      apply (hz.add hrec).mono
      have hpow : 1 ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      calc
        D + 4 ^ (r.natDegree + 1) * (3 * D) ≤ 4 ^ m * D + 4 ^ m * (3 * D) :=
          Nat.add_le_add (by simpa only [one_mul] using Nat.mul_le_mul_right D hpow)
            (Nat.mul_le_mul_right (3 * D) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        _ = 4 ^ (m + 1) * D := by rw [pow_succ]; ring
    · rw [(Polynomial.divByMonic_eq_zero_iff hq).mpr (lt_of_not_ge hqp)]
      exact zero _
theorem quotient {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hqbound : CoefficientBound V D q)
    (d : ℕ) (hpdeg : p.natDegree ≤ d) :
    CoefficientBound V ((3 * 4 ^ (d + 1)) * D) (p / q) := by
  classical
  by_cases hq0 : q = 0
  · rw [hq0, EuclideanDomain.div_zero]
    exact zero _
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hlead : FractionBound V D q.leadingCoeff := hqbound q.natDegree
  have hscaled : CoefficientBound V (2 * D) (q * Polynomial.C q.leadingCoeff⁻¹) := by
    simpa only [two_mul] using hqbound.mul_C (hlead.inv hlc)
  rw [Polynomial.div_def]
  have hresult := monic_quotient (hp.mono (show D ≤ 2 * D by omega)) hscaled
    (Polynomial.monic_mul_leadingCoeff_inv hq0)
  have hmul := C_mul (hlead.inv hlc) hresult
  apply hmul.mono
  have hpow : 1 ≤ 4 ^ (d + 1) := one_le_pow₀ (by norm_num)
  calc
    D + 4 ^ (p.natDegree + 1) * (2 * D) ≤ 4 ^ (d + 1) * D + 4 ^ (d + 1) * (2 * D) :=
      Nat.add_le_add (by simpa only [one_mul] using Nat.mul_le_mul_right D hpow)
        (Nat.mul_le_mul_right (2 * D) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    _ = (3 * 4 ^ (d + 1)) * D := by ring
end CoefficientBound
namespace FractionBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem intCast (k : ℤ) (D : ℕ) : FractionBound V D (k : CarrierField V) := by
  have hk : (k : Poly n) = MvPolynomial.C (k : ℂ) :=
    (map_intCast (MvPolynomial.C : ℂ →+* Poly n) k).symm
  have h := polynomial (V := V) (k : Poly n) D
    (by rw [hk]; simp only [MvPolynomial.totalDegree_C, Nat.zero_le])
  simpa only [map_intCast] using h
theorem prod {ι : Type*} (s : Finset ι) (f : ι → CarrierField V) (D : ℕ)
    (hf : ∀ i ∈ s, FractionBound V D (f i)) :
    FractionBound V (s.card * D) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using natCast (V := V) 1 0
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.succ_mul, Nat.add_comm] using hi'.mul hs
theorem det {m : ℕ} (A : Matrix (Fin m) (Fin m) (CarrierField V)) (D : ℕ)
    (hA : ∀ i j, FractionBound V D (A i j)) :
    FractionBound V (Fintype.card (Equiv.Perm (Fin m)) * m * D) A.det := by
  classical
  rw [Matrix.det_apply']
  have hterm (σ : Equiv.Perm (Fin m)) :
      FractionBound V (m * D) (((Equiv.Perm.sign σ : ℤ) : CarrierField V) * ∏ i, A (σ i) i) := by
    have hp := prod (Finset.univ : Finset (Fin m)) (fun i => A (σ i) i) D
      (fun i hi => hA (σ i) i)
    have hs := (intCast (V := V) (Equiv.Perm.sign σ : ℤ) 0).mul hp
    simpa using hs
  have hsum := sum Finset.univ
    (fun σ : Equiv.Perm (Fin m) => ((Equiv.Perm.sign σ : ℤ) : CarrierField V) * ∏ i, A (σ i) i)
    (m * D) (fun σ hσ => hterm σ)
  simpa [mul_assoc] using hsum
end FractionBound
theorem polynomial_mem_of_zero_on_principal_open {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (H f : Poly n) (hH : H ∉ V.ideal)
    (hf : ∀ x ∈ V.points, MvPolynomial.aeval x H ≠ 0 → MvPolynomial.aeval x f = 0) :
    f ∈ V.ideal := by
  have hprod : H * f ∈ V.ideal := by
    rw [← V.vanishingIdeal_points]
    intro x hx
    rw [map_mul]
    by_cases hzero : MvPolynomial.aeval x H = 0
    · rw [hzero, zero_mul]
    · rw [hf x hx hzero, mul_zero]
  exact (hV.mem_or_mem hprod).resolve_left hH
def vectorDerivation {n : ℕ} (b : Fin n → Poly n) : Derivation ℂ (Poly n) (Poly n) :=
  ∑ i : Fin n, b i • MvPolynomial.pderiv i
theorem eval_vectorDerivation {n : ℕ} (b : Fin n → Poly n) (f : Poly n) (x : Point n) :
    MvPolynomial.aeval x (vectorDerivation b f) =
      differential f x (fun i => MvPolynomial.aeval x (b i)) := by
  have hsum : vectorDerivation b f = ∑ i : Fin n, b i * MvPolynomial.pderiv i f := by
    change ((∑ i : Fin n, b i • MvPolynomial.pderiv i) : Derivation ℂ (Poly n) (Poly n)).toLinearMap f = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp [Derivation.smul_apply, smul_eq_mul]
  rw [hsum]
  simp only [map_sum, map_mul, differential_apply_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _
theorem tangent_vectorDerivation_preserves_ideal {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (H : Poly n) (hH : H ∉ V.ideal) (b : Fin n → Poly n)
    (htan : ∀ x ∈ V.points, MvPolynomial.aeval x H ≠ 0 →
      (fun i => MvPolynomial.aeval x (b i)) ∈ V.tangentSpace x) :
    ∀ f ∈ V.ideal, vectorDerivation b f ∈ V.ideal := by
  intro f hf
  apply polynomial_mem_of_zero_on_principal_open V hV H _ hH
  intro x hx hxH
  rw [eval_vectorDerivation]
  have h := htan x hx hxH
  rw [AffineVariety.tangentSpace, Submodule.mem_iInf] at h
  exact h ⟨f, hf⟩
theorem eval_polynomialLine_derivative {n : ℕ} (f : Poly n) (x d : Point n) (t : ℂ) :
    Polynomial.aeval t (polynomialLine x d f).derivative = differential f (x + t • d) d := by
  have heval (g : Poly n) : Polynomial.aeval t (polynomialLine x d g) =
      MvPolynomial.aeval (x + t • d) g := eval_polynomialLine x d g t
  induction f using MvPolynomial.induction_on with
  | C c => simp [polynomialLine, differential_apply_sum]
  | add f g hf hg =>
    rw [map_add, Polynomial.derivative_add, map_add, hf, hg]
    simp [differential_apply_sum, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hXi : Polynomial.aeval t (polynomialLine x d (MvPolynomial.X i)).derivative = d i := by
      simp [polynomialLine]
    rw [map_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul, hf, hXi, heval, heval]
    rw [differential_mul_apply, differential_X_apply, MvPolynomial.aeval_X]
    ring
theorem polynomialLine_vectorDerivation {n : ℕ} (b : Fin n → Poly n) (f : Poly n)
    (x d : Point n) (hb : ∀ t : ℂ, ∀ i, MvPolynomial.aeval (x + t • d) (b i) = d i) :
    polynomialLine x d (vectorDerivation b f) = (polynomialLine x d f).derivative := by
  apply Polynomial.funext
  intro t
  change Polynomial.aeval t (polynomialLine x d (vectorDerivation b f)) =
    Polynomial.aeval t (polynomialLine x d f).derivative
  rw [eval_polynomialLine, eval_vectorDerivation, eval_polynomialLine_derivative]
  rw [show (fun i => MvPolynomial.aeval (x + t • d) (b i)) = d from funext (hb t)]
theorem polynomial_eq_zero_of_all_derivatives (p : Polynomial ℂ)
    (hp : ∀ k : ℕ, Polynomial.aeval (0 : ℂ) (Polynomial.derivative^[k] p) = 0) : p = 0 := by
  ext k
  have h := hp k
  have hc := Polynomial.coeff_iterate_derivative (k := k) p 0
  have hzero : (Polynomial.derivative^[k] p).coeff 0 = 0 := by
    change Polynomial.eval (0 : ℂ) (Polynomial.derivative^[k] p) = 0 at h
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h
  rw [hc] at hzero
  simp only [Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul] at hzero
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  exact (mul_eq_zero.mp hzero).resolve_left hfac
theorem translation_of_vectorDerivation_stable {n : ℕ} (V : AffineVariety n)
    (b : Fin n → Poly n) (hstable : ∀ f ∈ V.ideal, vectorDerivation b f ∈ V.ideal)
    (x d : Point n) (hx : x ∈ V.points)
    (hb : ∀ t : ℂ, ∀ i, MvPolynomial.aeval (x + t • d) (b i) = d i) :
    ∀ t : ℂ, x + t • d ∈ V.points := by
  intro t f hf
  have hmem : ∀ k : ℕ, (vectorDerivation b)^[k] f ∈ V.ideal := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstable _ ih
  have hcommute : ∀ k : ℕ, Polynomial.derivative^[k] (polynomialLine x d f) =
      polynomialLine x d ((vectorDerivation b)^[k] f) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (polynomialLine_vectorDerivation b _ x d hb).symm
  have hline : polynomialLine x d f = 0 := by
    apply polynomial_eq_zero_of_all_derivatives
    intro k
    rw [hcommute, eval_polynomialLine]
    simpa using hx _ (hmem k)
  have heval := eval_polynomialLine x d f t
  rw [hline, map_zero] at heval
  exact heval.symm
def polynomialPointMap {n m : ℕ} (F : Fin m → Poly n) (x : Point n) : Point m :=
  fun i => MvPolynomial.aeval x (F i)
def polynomialParameterImage {n m : ℕ} (V : AffineVariety n) (H : Poly n)
    (F : Fin m → Poly n) : Set (ProjectivePoint m) :=
  {p | ∃ x ∈ V.points, MvPolynomial.aeval x H ≠ 0 ∧
    ∃ hx : polynomialPointMap F x ≠ 0, Projectivization.mk ℂ (polynomialPointMap F x) hx = p}
theorem eval_polynomialPoint_pullback {n m : ℕ} (F : Fin m → Poly n) (x : Point n) (f : Poly m) :
    MvPolynomial.aeval x (MvPolynomial.aeval F f) = MvPolynomial.aeval (polynomialPointMap F x) f := by
  rw [MvPolynomial.comp_aeval_apply]
  rfl
theorem polynomialParameter_homogeneous_mem_iff {n m D : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (H : Poly n) (hH : H ∉ V.ideal) (F : Fin m → Poly n)
    (hF : ∀ x ∈ V.points, polynomialPointMap F x ≠ 0)
    (f : Poly m) (hf : f.IsHomogeneous D) :
    f ∈ (ProjectiveVariety.closure (polynomialParameterImage V H F)).ideal ↔
      MvPolynomial.aeval F f ∈ V.ideal := by
  constructor
  · intro h
    apply polynomial_mem_of_zero_on_principal_open V hV H _ hH
    intro x hx hxH
    rw [eval_polynomialPoint_pullback]
    exact h (polynomialPointMap F x) ⟨hF x hx, x, hx, hxH, hF x hx, rfl⟩
  · intro h v hv
    obtain ⟨hv0, x, hx, hxH, hx0, hproj⟩ := hv
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ v (polynomialPointMap F x) hv0 hx0).mp hproj.symm
    have hzero : MvPolynomial.aeval (polynomialPointMap F x) f = 0 := by
      rw [← eval_polynomialPoint_pullback]
      exact hx _ h
    change MvPolynomial.eval v f = 0
    rw [← hc, Bridges.homogeneous_eval_smul f hf]
    have hz : MvPolynomial.eval (polynomialPointMap F x) f = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using hzero
    rw [hz, mul_zero]
local instance ddLocal894x1926z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem polynomialParameter_closure_irreducible {n m : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (H : Poly n) (hH : H ∉ V.ideal) (F : Fin m → Poly n)
    (hF : ∀ x ∈ V.points, polynomialPointMap F x ≠ 0) :
    (ProjectiveVariety.closure (polynomialParameterImage V H F)).IsIrreducible := by
  apply (ProjectiveVariety.closure (polynomialParameterImage V H F)).isHomogeneous.isPrime_of_homogeneous_mem_or_mem
  · intro htop
    have hone : (1 : Poly m) ∈ (ProjectiveVariety.closure (polynomialParameterImage V H F)).ideal := by
      rw [htop]
      trivial
    have h := (polynomialParameter_homogeneous_mem_iff V hV H hH F hF
      1 (MvPolynomial.isHomogeneous_one _ _)).mp hone
    exact hV.one_notMem (by simpa using h)
  · intro f g hf hg hfg
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    have hprod : MvPolynomial.aeval F f * MvPolynomial.aeval F g ∈ V.ideal := by
      have h := (polynomialParameter_homogeneous_mem_iff V hV H hH F hF (f * g) (ha.mul hb)).mp hfg
      simpa only [map_mul] using h
    rcases hV.mem_or_mem hprod with h | h
    · exact Or.inl ((polynomialParameter_homogeneous_mem_iff V hV H hH F hF f ha).mpr h)
    · exact Or.inr ((polynomialParameter_homogeneous_mem_iff V hV H hH F hF g hb).mpr h)
def AmbientCoefficientBound {n : ℕ} (D : ℕ) (p : Polynomial (Poly n)) : Prop :=
  ∀ r, (p.coeff r).totalDegree ≤ D
namespace AmbientCoefficientBound
variable {n D E : ℕ} {p q : Polynomial (Poly n)}
theorem C {f : Poly n} (hf : f.totalDegree ≤ D) :
    AmbientCoefficientBound D (Polynomial.C f) := by
  intro r
  cases r <;> simp [hf]
theorem add (hp : AmbientCoefficientBound D p) (hq : AmbientCoefficientBound E q) :
    AmbientCoefficientBound (max D E) (p + q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hp r) (hq r))
theorem sub (hp : AmbientCoefficientBound D p) (hq : AmbientCoefficientBound E q) :
    AmbientCoefficientBound (max D E) (p - q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le_max (hp r) (hq r))
theorem mul (hp : AmbientCoefficientBound D p) (hq : AmbientCoefficientBound E q) :
    AmbientCoefficientBound (D + E) (p * q) := by
  intro r
  rw [Polynomial.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp s.1) (hq s.2))
theorem mul_X (hp : AmbientCoefficientBound D p) :
    AmbientCoefficientBound D (p * Polynomial.X) := by
  intro r
  cases r with
  | zero => simp
  | succ r => simpa only [Polynomial.coeff_mul_X] using hp r
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Poly n))
    (hf : ∀ i ∈ s, AmbientCoefficientBound D (f i)) :
    AmbientCoefficientBound D (∑ i ∈ s, f i) := by
  intro r
  rw [Polynomial.finsetSum_coeff]
  exact MvPolynomial.totalDegree_finsetSum_le (fun i hi => hf i hi r)
end AmbientCoefficientBound
def directionNumerator {n e : ℕ} (w : Fin e → Fin e → Poly n) (a b i : Fin e) :
    Polynomial (Poly n) := Polynomial.C (w i b) + Polynomial.C (w a i) * Polynomial.X
def kernelDirectionNumerator {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j : Fin e)
    (m : Fin (skewDim e)) : Polynomial (Poly (skewDim e)) :=
  Polynomial.C (w a b) * Polynomial.C (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i j)) m)) -
    directionNumerator w a b j * Polynomial.C (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i a)) m)) -
    directionNumerator w a b i * Polynomial.C (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e a j)) m))
def directionDerivativeNumerator {n e : ℕ} (w : Fin e → Fin e → Poly n)
    (a b l : Fin e) (m : Fin n) : Polynomial (Poly n) :=
  Polynomial.C (MvPolynomial.pderiv m (w l b) * w a b - w l b * MvPolynomial.pderiv m (w a b)) +
    Polynomial.C (MvPolynomial.pderiv m (w a l) * w a b - w a l * MvPolynomial.pderiv m (w a b)) * Polynomial.X
def firstHorizontalTest {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j l : Fin e) :
    Polynomial (Poly (skewDim e)) :=
  ∑ m : Fin (skewDim e), kernelDirectionNumerator C w a b i j m *
    directionDerivativeNumerator w a b l m
theorem affineParameter_natDegree_le {R : Type*} [Semiring R] (u v : R) :
    (Polynomial.C u + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  exact Polynomial.natDegree_add_le_of_degree_le
    (by simp) ((Polynomial.natDegree_mul_le).trans (by simpa using (Polynomial.natDegree_X_le (R := R))))
theorem directionNumerator_degree {n e : ℕ} (w : Fin e → Fin e → Poly n) (a b i : Fin e) :
    (directionNumerator w a b i).natDegree ≤ 1 := affineParameter_natDegree_le _ _
theorem directionNumerator_coefficients {n e D : ℕ} (w : Fin e → Fin e → Poly n)
    (hw : ∀ i j, (w i j).totalDegree ≤ D) (a b i : Fin e) :
    AmbientCoefficientBound D (directionNumerator w a b i) := by
  simpa only [directionNumerator, max_self] using
    (AmbientCoefficientBound.C (hw i b)).add ((AmbientCoefficientBound.C (hw a i)).mul_X)
theorem kernelDirectionNumerator_degree {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j : Fin e) (m : Fin (skewDim e)) :
    (kernelDirectionNumerator C w a b i j m).natDegree ≤ 1 := by
  unfold kernelDirectionNumerator
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · exact (Polynomial.natDegree_mul_le).trans (by simpa using directionNumerator_degree w a b j)
  · exact (Polynomial.natDegree_mul_le).trans (by simpa using directionNumerator_degree w a b i)
end
end MBRec
end TrackB
end DistinctDistances
end
