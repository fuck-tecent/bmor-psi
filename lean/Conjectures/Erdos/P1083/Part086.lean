import Mathlib
import Conjectures.Erdos.P1083.Part067
import Conjectures.Erdos.P1083.Part075
import Conjectures.Erdos.P1083.Part084

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.MDGeoAux
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem projective_plane_curve_degree_le_one_of_linear_equation
    (C : ProjectiveVariety 3) (hC : C.IsIrreducible)
    (hdim : C.dimension = 1) (hne : C.points.Nonempty)
    (f : Poly 3) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ 1) (hmem : f ∈ C.ideal) :
    C.degree ≤ 1 := by
  letI : C.ideal.IsPrime := hC
  let V : AffineVariety 3 := AffineVariety.whole
  have hVI : V.ideal = ⊥ := by
    exact Ideal.radical_bot_of_isReduced
  have hV : V.IsIrreducible := by
    change V.ideal.IsPrime
    rw [hVI]
    infer_instance
  have hVdim : V.dimension = 2 + 1 := Bridges.affine_whole_dimension 3
  have hnot : f ∉ V.ideal := by simpa only [hVI, Ideal.mem_bot] using hf
  have hle : V.ideal ⊔ Ideal.span {f} ≤ C.ideal := by
    rw [hVI, bot_sup_eq]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  obtain ⟨J, hJ, hJC⟩ := Ideal.exists_minimalPrimes_le hle
  let W : AffineVariety 3 := ⟨J, hJ.isPrime.isRadical⟩
  have hWdim : W.dimension = 2 :=
    TrackA.fa_bezout_proper_dimension V W hV f hnot hJ 2 hVdim
  have hcone : C.affineCone.dimension = 2 := by
    rw [C.dimension_cone hne, hdim]
  letI : J.IsPrime := hJ.isPrime
  have heq : J = C.ideal :=
    OAI.QuarticPowerFree.prime_same_dimension_eq J C.ideal hJC hWdim hcone
  have hcomp : C.affineCone.IsComponentOf (V.ideal ⊔ Ideal.span {f}) := by
    change C.ideal ∈ _
    rwa [← heq]
  have hbound := TrackA.fa_bezout_proper_degree V hV f hnot {C.affineCone}
    (by intro Z hZ; simpa only [Finset.mem_singleton.mp hZ] using hcomp) 2 hVdim
  have hbound' : C.degree ≤ (f.totalDegree : ℚ) := by
    simpa only [AffineFamily.degree, Finset.sum_singleton, C.degree_cone,
      V, TrackB.whole_degree, mul_one] using hbound
  exact hbound'.trans (by exact_mod_cast hdeg)
theorem covectorPoly_zero_totalDegree_le {d : ℕ} (lam : Point d →ₗ[ℂ] ℂ) :
    (covectorPoly lam 0).totalDegree ≤ 1 := by
  simp only [covectorPoly, map_zero, MvPolynomial.C_0, sub_zero]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j hj
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp
theorem radial_curve_degree_le_one_of_plane
    (p : Point 3) (Y : AffineVariety 3) (hY : IsCurve Y)
    (F : AffineSubspace ℂ (Point 3)) (hF : Module.finrank ℂ F.direction ≤ 2)
    (hYF : Y.points ⊆ F) (hpF : p ∈ F)
    (hdim : (radialImage p Y).dimension = 1) : (radialImage p Y).degree ≤ 1 := by
  have hproper : F.direction ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, GeoCommon.finrank_point] at hF
    omega
  obtain ⟨a, _, ha⟩ := SetLike.exists_of_lt
    (lt_top_iff_ne_top.mpr hproper)
  obtain ⟨lam, hlam, hmap⟩ := F.direction.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hzero : ∀ u ∈ F.direction, lam u = 0 := by
    intro u hu
    have h : lam u ∈ F.direction.map lam := Submodule.mem_map.mpr ⟨u, hu, rfl⟩
    simpa only [hmap, Submodule.mem_bot] using h
  let f := covectorPoly lam 0
  have hf : f ≠ 0 := by
    intro h
    apply hlam
    have he : MvPolynomial.eval a f = 0 := by rw [h]; simp
    simpa only [f, eval_covectorPoly, sub_zero] using he
  have hmem : f ∈ (radialImage p Y).ideal := by
    rintro u ⟨hu, x, hx, hxp, hxproj⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u (x-p) hu
      (sub_ne_zero.mpr hxp)).mp hxproj.symm
    change MvPolynomial.aeval u f = 0
    change MvPolynomial.eval u (covectorPoly lam 0) = 0
    rw [eval_covectorPoly, sub_zero, ← hc, map_smul]
    rw [hzero (x-p) (AffineSubspace.vsub_mem_direction (hYF hx) hpF)]
    simp
  exact projective_plane_curve_degree_le_one_of_linear_equation (radialImage p Y)
    (radialImage_irreducible p Y hY.1 (GeoRadial.curve_point_off p Y hY))
    hdim (GeoRadial.radial_nonempty p Y hY) f hf
    (covectorPoly_zero_totalDegree_le lam) hmem
theorem radialMapDegree_eq_one_of_exterior_flat {d : ℕ}
    (p : Point d) (Y : AffineVariety d) (hY : IsCurve Y)
    (F : AffineSubspace ℂ (Point d)) (hYF : Y.points ⊆ F) (hpF : p ∉ F)
    (hdim : (radialImage p Y).dimension = 1) : radialMapDegree p Y = 1 := by
  have hA := TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 p hdim
  have hex : ∃ r, GenericallyFiniteRadialDegree p Y r := ⟨_, hA⟩
  have hD : GenericallyFiniteRadialDegree p Y (radialMapDegree p Y) := by
    unfold radialMapDegree
    rw [dif_pos hex]
    exact Nat.find_spec hex
  obtain ⟨hr, g, D, hg, hnot, hfib⟩ := hD
  obtain ⟨z, hz, hgz⟩ := GeoRadial.homogeneous_witness (radialImage p Y) g D hg hnot
  obtain ⟨hfinite, hcard⟩ := hfib z hz hgz
  have hle : (radialFiber p Y z).ncard ≤ 1 :=
    (Set.ncard_le_one hfinite).mpr (GeoRadial.radial_fiber_subsingleton F p Y hYF hpF z)
  omega
theorem curveTripleValid_center_not_mem_plane
    (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃) (hY : IsCurve Y)
    (hmem : Y ∈ ({Y₁, Y₂, Y₃} : Finset _))
    (F : AffineSubspace ℂ (Point 3)) (hF : Module.finrank ℂ F.direction ≤ 2)
    (hYF : Y.points ⊆ F) : p ∉ F := by
  have hEq : radialImage p Y = radialImage p Y₁ := by
    have hm : Y = Y₁ ∨ Y = Y₂ ∨ Y = Y₃ := by simpa using hmem
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact hv.1.symm
    · exact hv.2.1.symm
  intro hpF
  have h := radial_curve_degree_le_one_of_plane p Y hY F hF hYF hpF
    (by rw [hEq]; exact hv.2.2.1)
  rw [hEq] at h
  have hge := hv.2.2.2.1
  linarith
theorem covectorPoly_zero_homogeneous {d : ℕ} (lam : Point d →ₗ[ℂ] ℂ) :
    (covectorPoly lam 0).IsHomogeneous 1 := by
  simp only [covectorPoly, map_zero, MvPolynomial.C_0, sub_zero]
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  exact (MvPolynomial.isHomogeneous_C (Fin d) (lam (Pi.single j 1))).mul
    (MvPolynomial.isHomogeneous_X ℂ j)
def radialRecoveryForms {d : ℕ} (p : Point d) (lam : Point d →ₗ[ℂ] ℂ) : Fin d → Poly d :=
  fun j => MvPolynomial.C (p j) * covectorPoly lam 0 + MvPolynomial.X j
theorem radialRecoveryNumerator_homogeneous {d : ℕ}
    (p : Point d) (lam : Point d →ₗ[ℂ] ℂ) (q : Poly d) :
    (rationalNumerator (radialRecoveryForms p lam) (covectorPoly lam 0) q).IsHomogeneous
      q.totalDegree := by
  have hforms : ∀ j : Option (Fin d),
      (j.elim (covectorPoly lam 0) (radialRecoveryForms p lam)).IsHomogeneous 1 := by
    intro j
    cases j with
    | none => exact covectorPoly_zero_homogeneous lam
    | some j =>
      exact ((MvPolynomial.isHomogeneous_C (Fin d) (p j)).mul
        (covectorPoly_zero_homogeneous lam)).add (MvPolynomial.isHomogeneous_X ℂ j)
  simpa only [rationalNumerator, one_mul] using
    (OAI.PiExponentJets.W22.homogenize_isHomogeneous q).aeval _ hforms
theorem radialRecoveryNumerator_eval {d : ℕ}
    (p x : Point d) (lam : Point d →ₗ[ℂ] ℂ) (h : lam (x-p) = 1) (q : Poly d) :
    MvPolynomial.eval (x-p)
      (rationalNumerator (radialRecoveryForms p lam) (covectorPoly lam 0) q) =
        MvPolynomial.eval x q := by
  have hden : MvPolynomial.eval (x-p) (covectorPoly lam 0) = 1 := by
    simpa using h
  rw [rationalNumerator_eval _ _ _ _ (by rw [hden]; exact one_ne_zero), hden, one_pow, one_mul]
  have hpoint : rationalPoint (radialRecoveryForms p lam) (covectorPoly lam 0) (x-p) = x := by
    ext j
    simp [rationalPoint, radialRecoveryForms, hden]
  rw [hpoint]
theorem exterior_flat_normalizing_covector {d : ℕ}
    (F : AffineSubspace ℂ (Point d)) (hF : (F : Set (Point d)).Nonempty)
    (p : Point d) (hp : p ∉ F) :
    ∃ lam : Point d →ₗ[ℂ] ℂ, ∀ x ∈ F, lam (x-p) = 1 := by
  obtain ⟨a, ha⟩ := hF
  have hap : a-p ∉ F.direction := by
    intro h
    have hpa : p-a ∈ F.direction := by simpa only [neg_sub] using F.direction.neg_mem h
    exact hp ((AffineSubspace.vsub_right_mem_direction_iff_mem ha p).mp hpa)
  obtain ⟨lam, hlam, hmap⟩ := F.direction.exists_dual_map_eq_bot_of_notMem hap inferInstance
  refine ⟨(lam (a-p))⁻¹ • lam, ?_⟩
  intro x hx
  have hxa : lam (x-a) = 0 := by
    have h : lam (x-a) ∈ F.direction.map lam := Submodule.mem_map.mpr
      ⟨x-a, AffineSubspace.vsub_mem_direction hx ha, rfl⟩
    simpa only [hmap, Submodule.mem_bot] using h
  change (lam (a-p))⁻¹ * lam (x-p) = 1
  rw [show x-p = (x-a)+(a-p) by abel, map_add, hxa, zero_add, inv_mul_cancel₀ hlam]
theorem radialRecoveryNumerator_mem_image {d : ℕ}
    (p : Point d) (Y : AffineVariety d) (lam : Point d →ₗ[ℂ] ℂ)
    (hnorm : ∀ x ∈ Y.points, lam (x-p) = 1) (q : Poly d) (hq : q ∈ Y.ideal) :
    rationalNumerator (radialRecoveryForms p lam) (covectorPoly lam 0) q ∈
      (radialImage p Y).ideal := by
  rintro u ⟨hu, x, hx, hxp, hxproj⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u (x-p) hu
    (sub_ne_zero.mpr hxp)).mp hxproj.symm
  change MvPolynomial.aeval u _ = 0
  rw [MvPolynomial.aeval_eq_eval, ← hc,
    Bridges.homogeneous_eval_smul _ (radialRecoveryNumerator_homogeneous p lam q),
    radialRecoveryNumerator_eval p x lam (hnorm x hx) q]
  have heval : MvPolynomial.eval x q = 0 := hx q hq
  rw [heval, mul_zero]
theorem radialImage_injective_on_exterior_flat {d : ℕ}
    (p : Point d) (X Y : AffineVariety d) (F : AffineSubspace ℂ (Point d))
    (hF : (F : Set (Point d)).Nonempty) (hp : p ∉ F)
    (hXF : X.points ⊆ F) (hYF : Y.points ⊆ F)
    (hEq : radialImage p X = radialImage p Y) : X = Y := by
  obtain ⟨lam, hlam⟩ := exterior_flat_normalizing_covector F hF p hp
  have hsub (A B : AffineVariety d) (hAF : A.points ⊆ F) (hBF : B.points ⊆ F)
      (hAB : radialImage p A = radialImage p B) : A.points ⊆ B.points := by
    intro x hx q hq
    have hxp : x ≠ p := by intro he; exact hp (he ▸ hAF hx)
    have hnum := radialRecoveryNumerator_mem_image p B lam
      (fun x hx => hlam x (hBF hx)) q hq
    have hdir : radialProjection p x hxp ∈ (radialImage p B).points := by
      rw [← hAB]
      exact GeoRadial.radial_mem p A x hx hxp
    have hz := hdir (x-p) (sub_ne_zero.mpr hxp) rfl _ hnum
    change MvPolynomial.aeval (x-p) _ = 0 at hz
    rw [MvPolynomial.aeval_eq_eval, radialRecoveryNumerator_eval p x lam (hlam x (hAF hx)) q] at hz
    exact hz
  apply AffineVariety.ext
  exact le_antisymm
    ((AffineVariety.subvariety_iff_points_subset Y X).mpr (hsub Y X hYF hXF hEq.symm))
    ((AffineVariety.subvariety_iff_points_subset X Y).mpr (hsub X Y hXF hYF hEq))
theorem curveTripleValid_distinct_not_common_plane
    (p : Point 3) (Y₁ Y₂ Y₃ X Y : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃) (hX : IsCurve X) (hY : IsCurve Y)
    (hXm : X ∈ ({Y₁, Y₂, Y₃} : Finset _)) (hYm : Y ∈ ({Y₁, Y₂, Y₃} : Finset _))
    (hne : X ≠ Y) (F : AffineSubspace ℂ (Point 3))
    (hF : Module.finrank ℂ F.direction ≤ 2) : ¬ (X.points ⊆ F ∧ Y.points ⊆ F) := by
  rintro ⟨hXF, hYF⟩
  have hpF := curveTripleValid_center_not_mem_plane p Y₁ Y₂ Y₃ X hv hX hXm F hF hXF
  have hFne : (F : Set (Point 3)).Nonempty :=
    (X.points_nonempty_of_isIrreducible hX.1).mono hXF
  have hEq (Z : AffineVariety 3) (hZm : Z ∈ ({Y₁, Y₂, Y₃} : Finset _)) :
      radialImage p Z = radialImage p Y₁ := by
    have hm : Z = Y₁ ∨ Z = Y₂ ∨ Z = Y₃ := by simpa using hZm
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact hv.1.symm
    · exact hv.2.1.symm
  exact hne (radialImage_injective_on_exterior_flat p X Y F hFne hpF hXF hYF
    ((hEq X hXm).trans (hEq Y hYm).symm))
theorem curveTripleValid_source_target_not_common_plane
    (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃) (hY₁ : IsCurve Y₁) (hY : IsCurve Y)
    (hYm : Y ∈ ({Y₂, Y₃} : Finset _))
    (F : AffineSubspace ℂ (Point 3)) (hF : Module.finrank ℂ F.direction ≤ 2) :
    ¬ (Y₁.points ⊆ F ∧ Y.points ⊆ F) := by
  have hm : Y = Y₂ ∨ Y = Y₃ := by simpa using hYm
  have hYall : Y ∈ ({Y₁, Y₂, Y₃} : Finset _) := by
    rcases hm with rfl | rfl <;> simp
  by_cases hEq : Y₁ = Y
  · rintro ⟨h₁F, hYF⟩
    have hpF := curveTripleValid_center_not_mem_plane p Y₁ Y₂ Y₃ Y₁ hv hY₁
      (by simp) F hF h₁F
    have hdeg := radialMapDegree_eq_one_of_exterior_flat p Y₁ hY₁ F h₁F hpF hv.2.2.1
    have hcount := hv.2.2.2.2.2 Y₁ (by simp)
    rw [hdeg] at hcount
    rcases hm with rfl | rfl
    · simp only [hEq, eq_self, ite_true] at hcount
      split_ifs at hcount <;> omega
    · simp only [hEq, eq_self, ite_true] at hcount
      split_ifs at hcount <;> omega
  · exact curveTripleValid_distinct_not_common_plane p Y₁ Y₂ Y₃ Y₁ Y hv hY₁ hY
      (by simp) hYall hEq F hF
theorem curveTripleValid_not_generic_further_root
    (p : Point 3) (Y₁ Y₂ Y₃ Y Z : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃)
    (hY₁ : IsCurve Y₁) (hY : IsCurve Y) (hZ : IsCurve Z)
    (hnl₁ : ¬ IsLine Y₁) (hnlY : ¬ IsLine Y)
    (hYm : Y ∈ ({Y₂, Y₃} : Finset _)) :
    ¬ ForGeneralPair Y₁ Y (fun v y =>
      ∃ z ∈ Z, z ≠ v ∧ z ≠ y ∧ ∃ c : ℂ, z-v = c • (y-v)) := by
  intro hroot
  have htrans := nonlinear_curves_generic_nontangency Y₁ Y hY₁ hY hnl₁ hnlY
  obtain ⟨_, hcommon⟩ := geo_secants_further_root Y₁ Y Z 1 1
    hY₁.1 hY.1 hZ.1 hY₁.2 hY.2 hZ.2 (by norm_num) (by norm_num) htrans hroot
  obtain ⟨F, hF, h₁F, hYF⟩ := hcommon rfl
  exact curveTripleValid_source_target_not_common_plane p Y₁ Y₂ Y₃ Y hv hY₁ hY hYm
    F hF ⟨h₁F, hYF⟩
namespace FiniteFlatSlice
open GeoSlice
variable {d : ℕ}
theorem intersection_rank_lt_of_not_le (F G : AffineSubspace ℝ (Pt d))
    (r : ℕ) (hr : 0 < r) (hF : Module.finrank ℝ F.direction = r)
    (hFG : ¬ F ≤ G) : Module.finrank ℝ (F ⊓ G).direction < r := by
  by_cases hne : ((F ⊓ G : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty
  · have hle : (F ⊓ G).direction ≤ F.direction := AffineSubspace.direction_le inf_le_left
    have hdim := Submodule.finrank_mono hle
    rw [hF] at hdim
    by_contra! hn
    have he : Module.finrank ℝ (F ⊓ G).direction = r := le_antisymm hdim hn
    have hdir := Submodule.eq_of_le_of_finrank_eq hle (he.trans hF.symm)
    have heq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir hne inf_le_left
    exact hFG (heq ▸ inf_le_right)
  · have hs : ((F ⊓ G : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Subsingleton := by
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.subsingleton_empty
    rw [AffineSubspace.direction_eq_bot_iff.mpr hs, finrank_bot]
    exact hr
theorem exists_one_slice (hd : 0 < d) (A : Finset (AffineSubspace ℝ (Pt d))) :
    ∃ K : AffineSubspace ℝ (Pt d), ∀ F ∈ A,
      (((F ⊓ K : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty ↔
        (F : Set (Pt d)).Nonempty ∧ 0 < Module.finrank ℝ F.direction) ∧
      Module.finrank ℝ (F ⊓ K).direction = Module.finrank ℝ F.direction - 1 := by
  let D := insert (⊤ : Submodule ℝ (Pt d)) (A.image AffineSubspace.direction)
  obtain ⟨φ, hφ⟩ := finite_functional D
  have htop : (⊤ : Submodule ℝ (Pt d)) ≠ ⊥ := by
    intro he
    have hdim := congrArg (fun W : Submodule ℝ (Pt d) => Module.finrank ℝ W) he
    simp only [finrank_top, finrank_bot, Pt, finrank_euclideanSpace, Fintype.card_fin] at hdim
    omega
  have hφne : φ ≠ 0 := by
    obtain ⟨v, _, hv⟩ := hφ ⊤ (Finset.mem_insert_self _ _) htop
    intro he
    exact hv (by rw [he]; rfl)
  obtain ⟨u, hu⟩ := LinearMap.surjective hφne (1 : ℝ)
  let Z := A.filter (fun F : AffineSubspace ℝ (Pt d) => Module.finrank ℝ F.direction = 0 ∧
    (F : Set (Pt d)).Nonempty)
  obtain ⟨t, ht⟩ := (Z.image (fun F => φ (point F))).exists_notMem
  refine ⟨level φ t u, ?_⟩
  intro F hF
  by_cases hr : 0 < Module.finrank ℝ F.direction
  · have hdir : F.direction ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at hr
      omega
    have hw : ∃ v ∈ F.direction, φ v ≠ 0 :=
      hφ F.direction (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hF)) hdir
    have hne := slice_nonempty φ t u hu F (affine_nonempty F hdir) hw
    refine ⟨⟨fun _ => ⟨affine_nonempty F hdir, hr⟩, fun _ => hne⟩, ?_⟩
    rw [slice_direction φ t u F hne]
    have hdim := inf_ker_rank φ F.direction hw
    omega
  · have hz : Module.finrank ℝ F.direction = 0 := by omega
    have hsub : (F : Set (Pt d)).Subsingleton :=
      AffineSubspace.direction_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp hz)
    have hn : ¬ ((F ⊓ level φ t u : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty := by
      rintro ⟨x, hx⟩
      have hFne : (F : Set (Pt d)).Nonempty := ⟨x, hx.1⟩
      have hp : point F = x := hsub (point_mem F hFne) hx.1
      apply ht
      exact Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hz, hFne⟩,
        by rw [hp]; exact (level_mem φ t u hu x).mp hx.2⟩
    refine ⟨by simp only [hn, false_iff]; intro h; exact hr h.2, ?_⟩
    have hs : ((F ⊓ level φ t u : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Subsingleton :=
      fun _ hx _ hy => hsub hx.1 hy.1
    rw [AffineSubspace.direction_eq_bot_iff.mpr hs, finrank_bot, hz]
theorem exists_slice (hd : 0 < d) (A : Finset (AffineSubspace ℝ (Pt d))) (n : ℕ) :
    ∃ K : AffineSubspace ℝ (Pt d), ∀ F ∈ A,
      (((F ⊓ K : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty ↔
        (F : Set (Pt d)).Nonempty ∧ n ≤ Module.finrank ℝ F.direction) ∧
      Module.finrank ℝ (F ⊓ K).direction = Module.finrank ℝ F.direction - n := by
  induction n with
  | zero =>
      refine ⟨⊤, ?_⟩
      intro F hF
      have he : F ⊓ (⊤ : AffineSubspace ℝ (Pt d)) = F := inf_top_eq F
      rw [he]
      simp
  | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨J, hJ⟩ := exists_one_slice hd (A.image (fun F => F ⊓ K))
      refine ⟨K ⊓ J, ?_⟩
      intro F hF
      have hprev := hK F hF
      have hnext := hJ (F ⊓ K) (Finset.mem_image_of_mem _ hF)
      rw [inf_assoc] at hnext
      refine ⟨?_, ?_⟩
      · rw [hnext.1, hprev.1, hprev.2]
        constructor
        · rintro ⟨⟨hne, hdim⟩, hpos⟩
          exact ⟨hne, by omega⟩
        · rintro ⟨hne, hdim⟩
          exact ⟨⟨hne, by omega⟩, by omega⟩
      · rw [hnext.2, hprev.2]
        omega
def intersectionArrangement (A : Finset (AffineSubspace ℝ (Pt d))) :
    Finset (AffineSubspace ℝ (Pt d)) :=
  A ∪ (A ×ˢ A).image (fun FG => FG.1 ⊓ FG.2)
theorem mem_intersectionArrangement (A : Finset (AffineSubspace ℝ (Pt d)))
    (F : AffineSubspace ℝ (Pt d)) (hF : F ∈ A) : F ∈ intersectionArrangement A :=
  Finset.mem_union_left _ hF
theorem inf_mem_intersectionArrangement (A : Finset (AffineSubspace ℝ (Pt d)))
    (F G : AffineSubspace ℝ (Pt d)) (hF : F ∈ A) (hG : G ∈ A) :
    F ⊓ G ∈ intersectionArrangement A :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(F, G), Finset.mem_product.mpr ⟨hF, hG⟩, rfl⟩)
theorem exists_point_line_representation (hd : 0 < d) (k : ℕ) (hk : 0 < k)
    (L H : Finset (AffineSubspace ℝ (Pt d)))
    (hL : ∀ F ∈ L, Module.finrank ℝ F.direction = k)
    (hH : ∀ G ∈ H, Module.finrank ℝ G.direction = k + 1) :
    ∃ (a : AffineSubspace ℝ (Pt d) → Pt d)
      (b : AffineSubspace ℝ (Pt d) → AffineSubspace ℝ (Pt d)),
      Set.InjOn a (L : Set (AffineSubspace ℝ (Pt d))) ∧
      Set.InjOn b (H : Set (AffineSubspace ℝ (Pt d))) ∧
      (∀ G ∈ H, IsRealLine (b G)) ∧
      ∀ F ∈ L, ∀ G ∈ H, a F ∈ b G ↔ F ≤ G := by
  let A := L ∪ H
  obtain ⟨K, hK⟩ := exists_slice hd (intersectionArrangement A) k
  have hLA : ∀ F ∈ L, F ∈ A := fun F hF => Finset.mem_union_left _ hF
  have hHA : ∀ G ∈ H, G ∈ A := fun G hG => Finset.mem_union_right _ hG
  have hLslice : ∀ F ∈ L, ((F ⊓ K : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty := by
    intro F hF
    apply (hK F (mem_intersectionArrangement A F (hLA F hF))).1.mpr
    exact ⟨affine_nonempty F (direction_ne_bot_of_rank F k hk (hL F hF)),
      by rw [hL F hF]⟩
  have hHslice : ∀ G ∈ H, IsRealLine (G ⊓ K) := by
    intro G hG
    have hr := (hK G (mem_intersectionArrangement A G (hHA G hG))).2
    change Module.finrank ℝ (G ⊓ K).direction = 1
    rw [hr, hH G hG]
    omega
  let a : AffineSubspace ℝ (Pt d) → Pt d := fun F => point (F ⊓ K)
  let b : AffineSubspace ℝ (Pt d) → AffineSubspace ℝ (Pt d) := fun G => G ⊓ K
  have ha_mem : ∀ F ∈ L, a F ∈ F ∧ a F ∈ K := by
    intro F hF
    exact point_mem (F ⊓ K) (hLslice F hF)
  refine ⟨a, b, ?_, ?_, hHslice, ?_⟩
  · intro F hF G hG he
    by_contra hFG
    have hsmall := intersection_rank_lt F G k hk (hL F hF) (hL G hG) hFG
    have hpF := ha_mem F hF
    have hpG := ha_mem G hG
    have hsurvive : (((F ⊓ G) ⊓ K : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty :=
      ⟨a F, ⟨⟨hpF.1, he.symm ▸ hpG.1⟩, hpF.2⟩⟩
    have hdim := ((hK (F ⊓ G)
      (inf_mem_intersectionArrangement A F G (hLA F hF) (hLA G hG))).1.mp hsurvive).2
    omega
  · intro F hF G hG he
    change F ⊓ K = G ⊓ K at he
    by_contra hFG
    have hsmall := intersection_rank_lt F G (k+1) (by omega) (hH F hF) (hH G hG) hFG
    have hcut := (hK (F ⊓ G)
      (inf_mem_intersectionArrangement A F G (hHA F hF) (hHA G hG))).2
    have hle : F ⊓ K ≤ (F ⊓ G) ⊓ K :=
      le_inf (le_inf inf_le_left (by rw [he]; exact inf_le_left)) inf_le_right
    have hdim := Submodule.finrank_mono (AffineSubspace.direction_le hle)
    have hline : Module.finrank ℝ (F ⊓ K).direction = 1 := hHslice F hF
    rw [hline, hcut] at hdim
    omega
  · intro F hF G hG
    constructor
    · intro hp
      by_contra hFG
      have hsmall := intersection_rank_lt_of_not_le F G k hk (hL F hF) hFG
      have hpF := ha_mem F hF
      have hsurvive : (((F ⊓ G) ⊓ K : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty :=
        ⟨a F, ⟨⟨hpF.1, hp.1⟩, hpF.2⟩⟩
      have hdim := ((hK (F ⊓ G)
        (inf_mem_intersectionArrangement A F G (hLA F hF) (hHA G hG))).1.mp hsurvive).2
      omega
    · intro hFG
      exact ⟨hFG (ha_mem F hF).1, (ha_mem F hF).2⟩
def imageWeight {α β : Type*} (A : Finset α) (a : α → β) (ω : α → ℝ) (q : β) : ℝ :=
  ∑ F ∈ A.filter (fun F => a F = q), ω F
theorem imageWeight_apply {α β : Type*} (A : Finset α) (a : α → β) (ω : α → ℝ)
    (ha : Set.InjOn a (A : Set α)) (F : α) (hF : F ∈ A) :
    imageWeight A a ω (a F) = ω F := by
  have hf : A.filter (fun G => a G = a F) = {F} := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hG, he⟩
      exact ha hG hF he
    · rintro rfl
      exact ⟨hF, rfl⟩
  simp only [imageWeight, hf, Finset.sum_singleton]
theorem filter_image_incidence (L : Finset (AffineSubspace ℝ (Pt d)))
    (a : AffineSubspace ℝ (Pt d) → Pt d)
    (G B : AffineSubspace ℝ (Pt d))
    (hinc : ∀ F ∈ L, a F ∈ B ↔ F ≤ G) :
    (L.image a).filter (fun q => q ∈ B) = (L.filter (fun F => F ≤ G)).image a := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, hp⟩
    exact ⟨F, ⟨hF, (hinc F hF).mp hp⟩, rfl⟩
  · rintro ⟨F, ⟨hF, hFG⟩, rfl⟩
    exact ⟨⟨F, hF, rfl⟩, (hinc F hF).mpr hFG⟩
theorem occ_image (L : Finset (AffineSubspace ℝ (Pt d)))
    (a : AffineSubspace ℝ (Pt d) → Pt d)
    (ha : Set.InjOn a (L : Set (AffineSubspace ℝ (Pt d))))
    (G B : AffineSubspace ℝ (Pt d))
    (hinc : ∀ F ∈ L, a F ∈ B ↔ F ≤ G) :
    occ (L.image a) B = (L.filter (fun F => F ≤ G)).card := by
  rw [occ, filter_image_incidence L a G B hinc]
  exact Finset.card_image_of_injOn fun F hF G hG he =>
    ha (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hG).1 he
theorem sum_imageWeight_incidence (L : Finset (AffineSubspace ℝ (Pt d)))
    (a : AffineSubspace ℝ (Pt d) → Pt d) (ω : AffineSubspace ℝ (Pt d) → ℝ)
    (ha : Set.InjOn a (L : Set (AffineSubspace ℝ (Pt d))))
    (G B : AffineSubspace ℝ (Pt d))
    (hinc : ∀ F ∈ L, a F ∈ B ↔ F ≤ G) :
    ∑ q ∈ (L.image a).filter (fun q => q ∈ B), imageWeight L a ω q =
      ∑ F ∈ L.filter (fun F => F ≤ G), ω F := by
  rw [filter_image_incidence L a G B hinc, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro F hF
    exact imageWeight_apply L a ω ha F (Finset.mem_filter.mp hF).1
  · intro F hF G hG he
    exact ha (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hG).1 he
theorem occupancy_le_mass_div (L : Finset (AffineSubspace ℝ (Pt d)))
    (ω : AffineSubspace ℝ (Pt d) → ℝ) (a M : ℝ) (ha : 0 < a)
    (hlower : ∀ F ∈ L, a ≤ ω F) (G : AffineSubspace ℝ (Pt d))
    (hmass : (∑ F ∈ L.filter (fun F => F ≤ G), ω F) ≤ M) :
    ((L.filter (fun F => F ≤ G)).card : ℝ) ≤ M / a := by
  apply (le_div_iff₀ ha).mpr
  calc
    _ = ∑ F ∈ L.filter (fun F => F ≤ G), a := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ F ∈ L.filter (fun F => F ≤ G), ω F := by
      apply Finset.sum_le_sum
      intro F hF
      exact hlower F (Finset.mem_filter.mp hF).1
    _ ≤ M := hmass
theorem sum_light_weights_le_card_mul {α : Type*} (A : Finset α) (ω : α → ℝ)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ F ∈ A.filter (fun F => ω F < a), ω F) ≤ (A.card : ℝ) * a := by
  calc
    _ ≤ ∑ F ∈ A.filter (fun F => ω F < a), a :=
      Finset.sum_le_sum fun F hF => (Finset.mem_filter.mp hF).2.le
    _ = ((A.filter (fun F => ω F < a)).card : ℝ) * a := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) * a := by
      apply mul_le_mul_of_nonneg_right _ ha
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ A)
theorem weighted_pairs_le_squared_flat_mass
    (L H : Finset (AffineSubspace ℝ (Pt d)))
    (ω : AffineSubspace ℝ (Pt d) → ℝ)
    (R : Finset (AffineSubspace ℝ (Pt d) × AffineSubspace ℝ (Pt d)))
    (join : AffineSubspace ℝ (Pt d) × AffineSubspace ℝ (Pt d) →
      AffineSubspace ℝ (Pt d))
    (hω : ∀ F ∈ L, 0 ≤ ω F) (hR : R ⊆ L ×ˢ L)
    (hjoin : ∀ FG ∈ R, join FG ∈ H ∧ FG.1 ≤ join FG ∧ FG.2 ≤ join FG) :
    (∑ FG ∈ R, ω FG.1 * ω FG.2) ≤
      ∑ G ∈ H, (∑ F ∈ L.filter (fun F => F ≤ G), ω F) ^ 2 := by
  let fiber := fun G => R.filter (fun FG => join FG = G)
  have hfilter : R.filter (fun FG => join FG ∈ H) = R := by
    ext FG
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (hjoin FG h).1⟩⟩
  have hsum : (∑ G ∈ H, ∑ FG ∈ fiber G, ω FG.1 * ω FG.2) =
      ∑ FG ∈ R, ω FG.1 * ω FG.2 := by
    dsimp only [fiber]
    rw [Finset.sum_fiberwise_eq_sum_filter R H join (fun FG => ω FG.1 * ω FG.2), hfilter]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro G hG
  let inside := L.filter (fun F => F ≤ G)
  have hsub : fiber G ⊆ inside ×ˢ inside := by
    intro FG hFG
    obtain ⟨hFR, he⟩ := Finset.mem_filter.mp hFG
    have hFL := Finset.mem_product.mp (hR hFR)
    have hj := hjoin FG hFR
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hFL.1, he ▸ hj.2.1⟩,
      Finset.mem_filter.mpr ⟨hFL.2, he ▸ hj.2.2⟩⟩
  calc
    (∑ FG ∈ fiber G, ω FG.1 * ω FG.2) ≤
        ∑ FG ∈ inside ×ˢ inside, ω FG.1 * ω FG.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro FG hFG _
      have hm := Finset.mem_product.mp hFG
      exact mul_nonneg (hω FG.1 (Finset.mem_filter.mp hm.1).1)
        (hω FG.2 (Finset.mem_filter.mp hm.2).1)
    _ = (∑ F ∈ inside, ω F) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
end FiniteFlatSlice
namespace RealFlatGeometry
variable {d : ℕ}
def realPart : Point d →ₗ[ℝ] Pt d where
  toFun z := (WithLp.toLp 2 fun i => (z i).re)
  map_add' z u := by ext i; simp
  map_smul' c z := by ext i; simp
def imagPart : Point d →ₗ[ℝ] Pt d where
  toFun z := (WithLp.toLp 2 fun i => (z i).im)
  map_add' z u := by ext i; simp
  map_smul' c z := by ext i; simp
@[simp] theorem realPart_toC (x : Pt d) : realPart (toC x) = x := by
  ext i
  simp [realPart, toC]
@[simp] theorem imagPart_toC (x : Pt d) : imagPart (toC x) = 0 := by
  ext i
  simp [imagPart, toC]
@[simp] theorem toC_sub (x y : Pt d) : toC (x-y) = toC x-toC y := by
  ext i
  simp [toC]
@[simp] theorem toC_add (x y : Pt d) : toC (x+y) = toC x+toC y := by
  ext i
  simp [toC]
@[simp] theorem toC_zero : toC (0 : Pt d) = 0 := by
  ext i
  simp [toC]
@[simp] theorem realPart_smul (c : ℂ) (v : Point d) :
    realPart (c • v) = c.re • realPart v - c.im • imagPart v := by
  ext i
  simp [realPart, imagPart, Complex.mul_re]
@[simp] theorem imagPart_smul (c : ℂ) (v : Point d) :
    imagPart (c • v) = c.re • imagPart v + c.im • realPart v := by
  ext i
  simp [realPart, imagPart, Complex.mul_im]
theorem parts_mem_of_mem_span (V : Submodule ℝ (Pt d)) (v : Point d)
    (hv : v ∈ Submodule.span ℂ (toC '' (V : Set (Pt d)))) :
    realPart v ∈ V ∧ imagPart v ∈ V := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨by simpa using hx, by simp⟩
  | zero => simp
  | add v u hv hu ihv ihu =>
      exact ⟨by simpa using V.add_mem ihv.1 ihu.1,
        by simpa using V.add_mem ihv.2 ihu.2⟩
  | smul c v hv ih =>
      exact ⟨by simpa using V.sub_mem (V.smul_mem c.re ih.1) (V.smul_mem c.im ih.2),
        by simpa using V.add_mem (V.smul_mem c.re ih.2) (V.smul_mem c.im ih.1)⟩
def complexify (F : AffineSubspace ℝ (Pt d)) : AffineSubspace ℂ (Point d) :=
  affineSpan ℂ (toC '' (F : Set (Pt d)))
theorem complexify_direction (F : AffineSubspace ℝ (Pt d)) (a : Pt d) (ha : a ∈ F) :
    (complexify F).direction = Submodule.span ℂ (toC '' (F.direction : Set (Pt d))) := by
  rw [complexify, direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℂ
    (Set.mem_image_of_mem toC ha)]
  congr 1
  ext v
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x-a, ?_, ?_⟩
    · change x-a ∈ F.direction
      exact AffineSubspace.vsub_mem_direction hx ha
    · simp only [vsub_eq_sub, toC_sub]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨toC (x+a), Set.mem_image_of_mem toC
      (AffineSubspace.vadd_mem_of_mem_direction hx ha), ?_⟩
    simp only [vsub_eq_sub, toC_add, add_sub_cancel_right]
theorem real_locus_complexify (F : AffineSubspace ℝ (Pt d))
    (hne : (F : Set (Pt d)).Nonempty) (x : Pt d) :
    toC x ∈ complexify F ↔ x ∈ F := by
  obtain ⟨a, ha⟩ := hne
  have hCa : toC a ∈ complexify F := subset_affineSpan ℂ _ (Set.mem_image_of_mem toC ha)
  constructor
  · intro hx
    have hv := AffineSubspace.vsub_mem_direction hx hCa
    rw [complexify_direction F a ha] at hv
    have hm := (parts_mem_of_mem_span F.direction _ hv).1
    have hr : realPart (toC x -ᵥ toC a) = x-a := by
      simp only [vsub_eq_sub, map_sub, realPart_toC]
    rw [hr] at hm
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem ha x).mp hm
  · intro hx
    exact subset_affineSpan ℂ _ (Set.mem_image_of_mem toC hx)
theorem vanishing_on_affineSpan (G : AffineSubspace ℝ (Pt d))
    (x₀ : Pt d) (hx₀ : x₀ ∈ G) (f : Poly d)
    (hvan : ∀ x ∈ G, MvPolynomial.eval (toC x) f = 0)
    (z : Point d) (hz : z ∈ affineSpan ℂ (toC '' (G : Set (Pt d)))) :
    MvPolynomial.eval z f = 0 := by
  classical
  let T : Set (Point d) := toC '' (G : Set (Pt d))
  let S : Set (Point d) := (fun y : Point d => y -ᵥ toC x₀) '' T
  let r : ℕ := Module.finrank ℂ (Submodule.span ℂ S)
  obtain ⟨v, hvS, hvspan, _⟩ :
      ∃ v : Fin r → Point d, (∀ i, v i ∈ S) ∧
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ S ∧ LinearIndependent ℂ v := by
    simpa [r] using Submodule.exists_fun_fin_finrank_span_eq ℂ S
  have hx₀T : toC x₀ ∈ T := Set.mem_image_of_mem toC hx₀
  have hdir : (affineSpan ℂ T).direction = Submodule.span ℂ (Set.range v) := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℂ hx₀T]
    exact hvspan.symm
  have hvWitness : ∀ i, ∃ x : Pt d, x ∈ G ∧ toC x -ᵥ toC x₀ = v i := by
    intro i
    rcases hvS i with ⟨y, hy, hyv⟩
    rcases hy with ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    simpa [hxy] using hyv
  choose x hxG hvx using hvWitness
  have hvxC (i : Fin r) : v i = toC (x i -ᵥ x₀) := by
    rw [← hvx i]
    ext j
    simp [toC]
  let param : Fin d → MvPolynomial (Fin r) ℂ := fun j =>
    MvPolynomial.C (toC x₀ j) +
      ∑ i, MvPolynomial.C (v i j) * MvPolynomial.X i
  let q : MvPolynomial (Fin r) ℂ := MvPolynomial.aeval param f
  have hEval (u : Fin r → ℂ) :
      MvPolynomial.eval u q =
        MvPolynomial.eval (fun j => toC x₀ j + ∑ i, u i * v i j) f := by
    have hcomp : (MvPolynomial.aeval u).comp (MvPolynomial.aeval param) =
        MvPolynomial.aeval (fun j => toC x₀ j + ∑ i, u i * v i j) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [param, mul_comm]
    simpa [q] using congrArg (fun φ : Poly d →ₐ[ℂ] ℂ => φ f) hcomp
  have hrealPoint (u : Fin r → ℝ) :
      (fun j => toC x₀ j + ∑ i, (u i : ℂ) * v i j) =
        toC ((∑ i, u i • (x i -ᵥ x₀)) +ᵥ x₀) := by
    funext j
    simp [toC, hvxC, Finset.sum_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    <;> ring
  have hpointG (u : Fin r → ℝ) :
      (∑ i, u i • (x i -ᵥ x₀)) +ᵥ x₀ ∈ G := by
    apply AffineSubspace.vadd_mem_of_mem_direction
    · exact Submodule.sum_mem _ fun i hi =>
        G.direction.smul_mem _ (AffineSubspace.vsub_mem_direction (hxG i) hx₀)
    · exact hx₀
  have hqzero : q = 0 := by
    apply MvPolynomial.funext_set
      (s := fun _ : Fin r => Set.range (fun t : ℝ => (t : ℂ)))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro u hu
    have hucoord : ∀ i, u i ∈ Set.range (fun t : ℝ => (t : ℂ)) := by
      intro i
      exact (Set.mem_pi.mp hu) i (Set.mem_univ i)
    choose t ht using hucoord
    have huEq : u = fun i => (t i : ℂ) := by
      funext i
      exact (ht i).symm
    rw [huEq, hEval, hrealPoint]
    exact hvan _ (hpointG t)
  have hzdir : z -ᵥ toC x₀ ∈ Submodule.span ℂ (Set.range v) := by
    rw [← hdir]
    exact AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℂ T hx₀T)
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hzdir
  have hqu : MvPolynomial.eval u q = 0 := by rw [hqzero]; simp
  rw [hEval] at hqu
  have hzEq : z = fun j => toC x₀ j + ∑ i, u i * v i j := by
    calc
      z = (z -ᵥ toC x₀) +ᵥ toC x₀ := by simp
      _ = (∑ i, u i • v i) +ᵥ toC x₀ := by rw [hu]
      _ = _ := by
        ext j
        simp [Finset.sum_apply, smul_eq_mul]
        ring
  rw [hzEq]
  exact hqu
theorem closure_subset_complex_flat (T : Set (Point d))
    (F : AffineSubspace ℂ (Point d)) (hF : (F : Set (Point d)).Nonempty)
    (hT : T ⊆ F) : (AffineVariety.closure T).points ⊆ F := by
  obtain ⟨a, ha⟩ := hF
  intro z hz
  by_contra hn
  have hv : z-a ∉ F.direction := by
    intro hv
    exact hn ((AffineSubspace.vsub_right_mem_direction_iff_mem ha z).mp hv)
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem hv
  have hf : covectorPoly L a ∈ (AffineVariety.closure T).ideal := by
    intro x hx
    change MvPolynomial.eval x (covectorPoly L a) = 0
    rw [eval_covectorPoly]
    exact LinearMap.mem_ker.mp (hker
      (AffineSubspace.vsub_mem_direction (hT hx) ha))
  have hzero := hz (covectorPoly L a) hf
  change MvPolynomial.eval z (covectorPoly L a) = 0 at hzero
  rw [eval_covectorPoly] at hzero
  exact hL hzero
theorem closure_image_points (F : AffineSubspace ℝ (Pt d))
    (hne : (F : Set (Pt d)).Nonempty) :
    (AffineVariety.closure (toC '' (F : Set (Pt d)))).points =
      (complexify F : Set (Point d)) := by
  obtain ⟨a, ha⟩ := hne
  apply Set.Subset.antisymm
  · apply closure_subset_complex_flat
    · exact ⟨toC a, subset_affineSpan ℂ _ (Set.mem_image_of_mem toC ha)⟩
    · exact subset_affineSpan ℂ _
  · intro z hz f hf
    apply vanishing_on_affineSpan F a ha f _ z hz
    intro x hx
    exact hf (toC x) (Set.mem_image_of_mem toC hx)
theorem flat_direction_le_tangent (X : AffineVariety d)
    (F : AffineSubspace ℂ (Point d)) (hF : X.points = (F : Set (Point d)))
    (x : Point d) (hx : x ∈ X) : F.direction ≤ X.tangentSpace x := by
  intro v hv
  simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f
  let A : ℂ →ₗ[ℂ] Point d := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  let path : ℂ → Point d := fun t => A t + x
  have hxF : x ∈ F := by change x ∈ X.points at hx; rwa [hF] at hx
  have hpath : HasFDerivAt path A.toContinuousLinearMap 0 := by
    exact A.toContinuousLinearMap.hasFDerivAt.add_const x
  have hzero : (fun t : ℂ => MvPolynomial.eval (path t) f.val) = fun _ => 0 := by
    funext t
    apply (mem_ideal_iff_eval_zero X f.val).mp f.property
    change path t ∈ X.points
    rw [hF]
    exact AffineSubspace.vadd_mem_of_mem_direction (F.direction.smul_mem t hv) hxF
  have hderiv := (polynomial_eval_hasFDerivAt f.val (path 0)).comp 0 hpath
  have hconst : HasFDerivAt (𝕜 := ℂ) (fun t : ℂ => MvPolynomial.eval (path t) f.val) 0 0 := by
    rw [hzero]
    exact hasFDerivAt_const 0 0
  have he := hderiv.unique hconst
  have he1 := congrArg (fun D : ℂ →L[ℂ] ℂ => D 1) he
  simpa [path, A, LinearMap.toContinuousLinearMap] using he1
theorem flat_dimension_eq_finrank (X : AffineVariety d) (hX : X.IsIrreducible)
    (F : AffineSubspace ℂ (Point d)) (hF : X.points = (F : Set (Point d))) :
    X.dimension = Module.finrank ℂ F.direction := by
  obtain ⟨x, hx, hdim⟩ := (request_general_tangent_finrank X hX).exists
  have hxF : x ∈ F := by change x ∈ X.points at hx; rwa [hF] at hx
  have hlow := Submodule.finrank_mono (flat_direction_le_tangent X F hF x hx)
  rw [hdim] at hlow
  have hsub : X.points ⊆ ↑(AffineSubspace.mk' x F.direction) := by
    rw [AffineSubspace.mk'_eq hxF, hF]
  have hupp := GeoCommon.dim_le_of_mem_flat X X.dimension hX rfl x F.direction
    hsub (Module.finrank ℂ F.direction) rfl
  exact le_antisymm hupp hlow
theorem span_complexification_finrank (V : Submodule ℝ (Pt d)) :
    Module.finrank ℂ (Submodule.span ℂ (toC '' (V : Set (Pt d)))) =
      Module.finrank ℝ V := by
  let r := Module.finrank ℂ (Submodule.span ℂ (toC '' (V : Set (Pt d))))
  obtain ⟨v, hv, hspan, hli⟩ :
      ∃ v : Fin r → Point d, (∀ i, v i ∈ toC '' (V : Set (Pt d))) ∧
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ (toC '' (V : Set (Pt d))) ∧
        LinearIndependent ℂ v := by
    simpa only [r] using Submodule.exists_fun_fin_finrank_span_eq ℂ (toC '' (V : Set (Pt d)))
  choose u hu hvu using hv
  have hsumRe : ∀ c : Fin r → ℂ,
      realPart (∑ i, c i • v i) = ∑ i, (c i).re • u i := by
    intro c
    simp only [map_sum, realPart_smul, ← hvu, realPart_toC, imagPart_toC, smul_zero,
      sub_zero]
  have hrealSpan : Submodule.span ℝ (Set.range u) = V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hu i
    · intro x hx
      have hCx : toC x ∈ Submodule.span ℂ (Set.range v) := by
        rw [hspan]
        exact Submodule.subset_span (Set.mem_image_of_mem toC hx)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hCx
      have he := congrArg realPart hc
      rw [hsumRe, realPart_toC] at he
      rw [← he]
      exact Submodule.sum_mem _ fun i _ =>
        (Submodule.span ℝ (Set.range u)).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hliR : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hCc : (∑ j, (c j : ℂ) • v j) = 0 := by
      rw [← toC_zero]
      have hmap : toC (∑ j, c j • u j) = ∑ j, (c j : ℂ) • v j := by
        ext j
        simp [toC, ← hvu, Finset.sum_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← hmap, hc]
    have hi := (Fintype.linearIndependent_iff.mp hli) (fun j => (c j : ℂ)) hCc i
    exact Complex.ofReal_injective hi
  have hdim := finrank_span_eq_card hliR
  rw [hrealSpan, Fintype.card_fin] at hdim
  exact hdim.symm
theorem complexify_finrank (F : AffineSubspace ℝ (Pt d))
    (hne : (F : Set (Pt d)).Nonempty) :
    Module.finrank ℂ (complexify F).direction = Module.finrank ℝ F.direction := by
  obtain ⟨a, ha⟩ := hne
  rw [complexify_direction F a ha]
  exact span_complexification_finrank F.direction
def realPreimage (F : AffineSubspace ℂ (Point d)) : AffineSubspace ℝ (Pt d) :=
  { carrier := {x | toC x ∈ F}
    smul_vsub_vadd_mem' := by
      rintro c p₁ p₂ p₃ hp₁ hp₂ hp₃
      change toC p₁ ∈ F at hp₁
      change toC p₂ ∈ F at hp₂
      change toC p₃ ∈ F at hp₃
      change toC (c • (p₁-p₂)+p₃) ∈ F
      have he : toC (c • (p₁-p₂)+p₃) =
          (c : ℂ) • (toC p₁-toC p₂)+toC p₃ := by
        ext i
        simp [toC]
      rw [he]
      exact F.smul_vsub_vadd_mem' (c : ℂ) hp₁ hp₂ hp₃ }
@[simp] theorem realPreimage_mem (F : AffineSubspace ℂ (Point d)) (x : Pt d) :
    x ∈ realPreimage F ↔ toC x ∈ F := Iff.rfl
theorem complexify_le_iff (F : AffineSubspace ℝ (Pt d))
    (G : AffineSubspace ℂ (Point d)) : complexify F ≤ G ↔ F ≤ realPreimage G := by
  rw [complexify, affineSpan_le]
  constructor
  · intro h x hx
    exact h (Set.mem_image_of_mem toC hx)
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact h hx
theorem complexify_mono (F G : AffineSubspace ℝ (Pt d)) (h : F ≤ G) :
    complexify F ≤ complexify G := by
  apply affineSpan_mono ℂ
  exact Set.image_mono h
theorem complexify_sup (F G : AffineSubspace ℝ (Pt d)) :
    complexify (F ⊔ G) = complexify F ⊔ complexify G := by
  apply le_antisymm
  · apply (complexify_le_iff _ _).mpr
    apply sup_le
    · apply (complexify_le_iff _ _).mp
      exact le_sup_left
    · apply (complexify_le_iff _ _).mp
      exact le_sup_right
  · exact sup_le (complexify_mono F _ le_sup_left) (complexify_mono G _ le_sup_right)
def realCarrier (Z : AffineVariety d) : AffineSubspace ℝ (Pt d) :=
  if h : IsRealFlat Z then h.choose else ⊥
theorem realCarrier_spec (Z : AffineVariety d) (hZ : IsRealFlat Z) :
    (realCarrier Z : Set (Pt d)).Nonempty ∧
    Z.points = (AffineVariety.closure (toC '' (realCarrier Z : Set (Pt d)))).points := by
  unfold realCarrier
  rw [dif_pos hZ]
  exact hZ.choose_spec
theorem realCarrier_complexify (Z : AffineVariety d) (hZ : IsRealFlat Z) :
    Z.points = (complexify (realCarrier Z) : Set (Point d)) := by
  have h := realCarrier_spec Z hZ
  rw [h.2, closure_image_points _ h.1]
theorem realCarrier_mem (Z : AffineVariety d) (hZ : IsRealFlat Z) (x : Pt d) :
    toC x ∈ Z.points ↔ x ∈ realCarrier Z := by
  rw [realCarrier_complexify Z hZ]
  exact real_locus_complexify _ (realCarrier_spec Z hZ).1 x
theorem realCarrier_finrank (Z : AffineVariety d) (hZ : Z.IsIrreducible)
    (hrZ : IsRealFlat Z) : Module.finrank ℝ (realCarrier Z).direction = Z.dimension := by
  have hdim := flat_dimension_eq_finrank Z hZ _ (realCarrier_complexify Z hrZ)
  rw [complexify_finrank _ (realCarrier_spec Z hrZ).1] at hdim
  exact hdim.symm
theorem realCarrier_injective (Y Z : AffineVariety d) (hY : IsRealFlat Y)
    (hZ : IsRealFlat Z) (he : realCarrier Y = realCarrier Z) : Y = Z := by
  apply (AffineVariety.points_eq_iff Y Z).mp
  rw [(realCarrier_spec Y hY).2, (realCarrier_spec Z hZ).2, he]
theorem eq_of_le_of_finrank_eq (F G : AffineSubspace ℝ (Pt d))
    (hF : (F : Set (Pt d)).Nonempty) (hle : F ≤ G)
    (hdim : Module.finrank ℝ F.direction = Module.finrank ℝ G.direction) : F = G := by
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) hdim) hF hle
theorem join_finrank_of_complex_bound (F G : AffineSubspace ℝ (Pt d)) (k : ℕ)
    (hF : (F : Set (Pt d)).Nonempty) (hG : (G : Set (Pt d)).Nonempty)
    (hFk : Module.finrank ℝ F.direction = k) (hGk : Module.finrank ℝ G.direction = k)
    (hne : F ≠ G) (H : AffineSubspace ℂ (Point d))
    (hH : Module.finrank ℂ H.direction ≤ k + 1)
    (hFH : complexify F ≤ H) (hGH : complexify G ≤ H) :
    Module.finrank ℝ (F ⊔ G).direction = k + 1 := by
  have hjoinne : ((F ⊔ G : AffineSubspace ℝ (Pt d)) : Set (Pt d)).Nonempty := by
    obtain ⟨x, hx⟩ := hF
    exact ⟨x, (show F ≤ F ⊔ G from le_sup_left) hx⟩
  have hjoinH : complexify (F ⊔ G) ≤ H := by
    rw [complexify_sup]
    exact sup_le hFH hGH
  have hupp := Submodule.finrank_mono (AffineSubspace.direction_le hjoinH)
  rw [complexify_finrank _ hjoinne] at hupp
  have hhigh : Module.finrank ℝ (F ⊔ G).direction ≤ k+1 := hupp.trans hH
  have hlow : k ≤ Module.finrank ℝ (F ⊔ G).direction := by
    rw [← hFk]
    exact Submodule.finrank_mono (AffineSubspace.direction_le le_sup_left)
  by_contra hn
  have hjoinrank : Module.finrank ℝ (F ⊔ G).direction = k := by omega
  have hFjoin : F = F ⊔ G := eq_of_le_of_finrank_eq F _ hF le_sup_left
    (hFk.trans hjoinrank.symm)
  have hGF : G ≤ F := by rw [hFjoin]; exact le_sup_right
  have he : G = F := eq_of_le_of_finrank_eq G F hG hGF (hGk.trans hFk.symm)
  exact hne he.symm
theorem realCarrier_join_finrank (Y Z : AffineVariety d) (k : ℕ)
    (hY : Y.IsIrreducible) (hZ : Z.IsIrreducible) (hrY : IsRealFlat Y)
    (hrZ : IsRealFlat Z) (hYk : Y.dimension = k) (hZk : Z.dimension = k)
    (hne : Y ≠ Z) (H : AffineSubspace ℂ (Point d))
    (hH : Module.finrank ℂ H.direction ≤ k+1) (hYH : Y.points ⊆ H) (hZH : Z.points ⊆ H) :
    Module.finrank ℝ (realCarrier Y ⊔ realCarrier Z).direction = k+1 := by
  apply join_finrank_of_complex_bound _ _ k (realCarrier_spec Y hrY).1
    (realCarrier_spec Z hrZ).1
    ((realCarrier_finrank Y hY hrY).trans hYk)
    ((realCarrier_finrank Z hZ hrZ).trans hZk)
    (fun he => hne (realCarrier_injective Y Z hrY hrZ he)) H hH
  · rwa [realCarrier_complexify Y hrY] at hYH
  · rwa [realCarrier_complexify Z hrZ] at hZH
theorem complexify_realCarrier_join_eq (Y Z : AffineVariety d) (k : ℕ)
    (hY : Y.IsIrreducible) (hZ : Z.IsIrreducible) (hrY : IsRealFlat Y)
    (hrZ : IsRealFlat Z) (hYk : Y.dimension = k) (hZk : Z.dimension = k)
    (hne : Y ≠ Z) (H : AffineSubspace ℂ (Point d))
    (hH : Module.finrank ℂ H.direction ≤ k+1) (hYH : Y.points ⊆ H) (hZH : Z.points ⊆ H) :
    complexify (realCarrier Y ⊔ realCarrier Z) = H := by
  have hjoinRank := realCarrier_join_finrank Y Z k hY hZ hrY hrZ hYk hZk hne H hH hYH hZH
  have hjoinNe : ((realCarrier Y ⊔ realCarrier Z : AffineSubspace ℝ (Pt d)) :
      Set (Pt d)).Nonempty := by
    obtain ⟨x, hx⟩ := (realCarrier_spec Y hrY).1
    exact ⟨x, (show realCarrier Y ≤ realCarrier Y ⊔ realCarrier Z from le_sup_left) hx⟩
  have hle : complexify (realCarrier Y ⊔ realCarrier Z) ≤ H := by
    rw [complexify_sup]
    exact sup_le (by rwa [realCarrier_complexify Y hrY] at hYH)
      (by rwa [realCarrier_complexify Z hrZ] at hZH)
  have hdim : Module.finrank ℂ (complexify (realCarrier Y ⊔ realCarrier Z)).direction =
      k+1 := (complexify_finrank _ hjoinNe).trans hjoinRank
  have hdirle := AffineSubspace.direction_le hle
  have hdimle := Submodule.finrank_mono hdirle
  have hsame : Module.finrank ℂ (complexify (realCarrier Y ⊔ realCarrier Z)).direction =
      Module.finrank ℂ H.direction := by omega
  have hCne : ((complexify (realCarrier Y ⊔ realCarrier Z)) : Set (Point d)).Nonempty := by
    obtain ⟨x, hx⟩ := hjoinNe
    exact ⟨toC x, subset_affineSpan ℂ _ (Set.mem_image_of_mem toC hx)⟩
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq hdirle hsame) hCne hle
theorem complexify_ne_top_of_finrank_lt (F : AffineSubspace ℝ (Pt d))
    (hF : (F : Set (Pt d)).Nonempty) (hdim : Module.finrank ℝ F.direction < d) :
    complexify F ≠ ⊤ := by
  intro he
  have hrank := complexify_finrank F hF
  rw [he, AffineSubspace.direction_top, finrank_top, GeoCommon.finrank_point] at hrank
  omega
theorem genericallyTransverse_flat_ne {d : ℕ} (X Y : AffineVariety d)
    (hflat : IsFlat X) (htrans : GenericallyTransverse X Y) : X ≠ Y := by
  intro he
  subst Y
  obtain ⟨F, hF⟩ := hflat
  obtain ⟨x, hx, y, hy, hxy⟩ := htrans.exists
  have hxF : x ∈ F := by change x ∈ X.points at hx; rwa [hF] at hx
  have hyF : y ∈ F := by change y ∈ X.points at hy; rwa [hF] at hy
  exact hxy.1 (flat_direction_le_tangent X F hF x hx
    (AffineSubspace.vsub_mem_direction hyF hxF))
end RealFlatGeometry
namespace CarrierWeights
def combined {α : Type*} (I J : Finset α) (a b : α → ℝ) (x : α) : ℝ :=
  (if x ∈ I then a x else 0) + (if x ∈ J then b x else 0)
theorem combined_nonneg {α : Type*} (I J : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ I, 0 ≤ a x) (hb : ∀ x ∈ J, 0 ≤ b x) (x : α) :
    0 ≤ combined I J a b x := by
  unfold combined
  by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;> simp only [hi, hj, if_true, if_false]
  · exact add_nonneg (ha x hi) (hb x hj)
  · simpa using ha x hi
  · simpa using hb x hj
  · norm_num
theorem le_combined_left {α : Type*} (I J : Finset α) (a b : α → ℝ)
    (hb : ∀ x ∈ J, 0 ≤ b x) (x : α) (hx : x ∈ I) :
    a x ≤ combined I J a b x := by
  unfold combined
  rw [if_pos hx]
  by_cases hj : x ∈ J
  · rw [if_pos hj]
    linarith [hb x hj]
  · simp [hj]
theorem le_combined_right {α : Type*} (I J : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ I, 0 ≤ a x) (x : α) (hx : x ∈ J) :
    b x ≤ combined I J a b x := by
  unfold combined
  rw [if_pos hx]
  by_cases hi : x ∈ I
  · rw [if_pos hi]
    linarith [ha x hi]
  · simp [hi]
theorem combined_le {α : Type*} (I J : Finset α) (a b : α → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x ∈ I, a x ≤ A) (hb : ∀ x ∈ J, b x ≤ B)
    (x : α) : combined I J a b x ≤ A+B := by
  unfold combined
  by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;> simp only [hi, hj, if_true, if_false]
  · exact add_le_add (ha x hi) (hb x hj)
  · linarith [ha x hi]
  · linarith [hb x hj]
  · linarith
theorem sum_combined_filter {α : Type*} (I J : Finset α) (a b : α → ℝ) (P : α → Prop) :
    (∑ x ∈ (I ∪ J).filter P, combined I J a b x) =
      (∑ x ∈ I.filter P, a x) + (∑ x ∈ J.filter P, b x) := by
  simp only [combined, Finset.sum_add_distrib]
  have hI : ((I ∪ J).filter P).filter (fun x => x ∈ I) = I.filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hJ : ((I ∪ J).filter P).filter (fun x => x ∈ J) = J.filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [← Finset.sum_filter, ← Finset.sum_filter, hI, hJ]
theorem filter_image {α β : Type*} (A : Finset α) (f : α → β) (P : β → Prop) :
    (A.image f).filter P = (A.filter (fun x => P (f x))).image f := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hp⟩
theorem sum_imageWeight_filter {α β : Type*} (A : Finset α) (f : α → β) (a : α → ℝ)
    (hf : Set.InjOn f (A : Set α)) (P : β → Prop) :
    (∑ y ∈ (A.image f).filter P, FiniteFlatSlice.imageWeight A f a y) =
      ∑ x ∈ A.filter (fun x => P (f x)), a x := by
  rw [filter_image, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    exact FiniteFlatSlice.imageWeight_apply A f a hf x (Finset.mem_filter.mp hx).1
  · intro x hx y hy he
    exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he
theorem card_image_filter {α β : Type*} (A : Finset α) (f : α → β)
    (hf : Set.InjOn f (A : Set α)) (P : β → Prop) :
    ((A.image f).filter P).card = (A.filter (fun x => P (f x))).card := by
  rw [filter_image]
  exact Finset.card_image_of_injOn fun x hx y hy he =>
    hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he
end CarrierWeights
set_option maxHeartbeats 1000000 in
theorem further_root_label_images {d : ℕ} (X Y Y' : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hY' : Y'.IsIrreducible)
    (hdim : Y'.dimension = Y.dimension) (hlpos : 0 < Y.dimension)
    (htr : GenericallyTransverse X Y)
    (hroot : ForGeneralPair X Y (fun x y =>
      ∃ z ∈ Y', z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z - x = c • (y - x))) :
    ∃ i : Fin d,
      rationalImage (productVariety X Y) (secantChartNumerator i) (secantChartDenominator i) =
        rationalImage (productVariety X Y') (secantChartNumerator i) (secantChartDenominator i) ∧
      ∃ x ∈ X, ∃ z ∈ Y', (z-x) i ≠ 0 := by
  obtain ⟨x₀, hx₀, y₀, hy₀, htrans₀⟩ := htr.exists
  have hu₀ : y₀ - x₀ ≠ 0 := by
    intro h
    apply htrans₀.1
    rw [h]
    exact Submodule.zero_mem _
  have hex : ∃ i : Fin d, (y₀ - x₀) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu₀
    funext i
    exact h i
  obtain ⟨i, hi₀⟩ := hex
  let f := secantChartNumerator i
  let g := secantChartDenominator i
  let S := productVariety X Y
  let S' := productVariety X Y'
  let W := rationalImage S f g
  let W' := rationalImage S' f g
  have hS : S.IsIrreducible := productVariety_irreducible X Y hX hY
  have hS' : S'.IsIrreducible := productVariety_irreducible X Y' hX hY'
  have hchart : ForGeneralPair X Y (fun x y => (y - x) i ≠ 0) := by
    refine ⟨MvPolynomial.rename finSumFinEquiv.symm g, ⟨x₀, hx₀, y₀, hy₀, ?_⟩, ?_⟩
    · simpa only [eval_product_rename, g, eval_secantChartDenominator] using hi₀
    · intro x hx y hy hn
      simpa only [eval_product_rename, g, eval_secantChartDenominator] using hn
  have hg : g ∉ S.ideal := by
    intro hg
    have hp : productPoint x₀ y₀ ∈ S := AffineVariety.subset_closure _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
    have hzero := hp g hg
    change MvPolynomial.eval (productPoint x₀ y₀) g = 0 at hzero
    exact hi₀ (by simpa only [g, eval_secantChartDenominator] using hzero)
  have hrootchart := hroot.and hX hY hchart
  have hg' : g ∉ S'.ideal := by
    obtain ⟨x, hx, y, hy, ⟨z, hz, hzx, hzy, c, hline⟩, hi⟩ := hrootchart.exists
    have hc := (further_root_scalar_ne x y z c hzx hzy hline).1
    have hzgi := further_root_chart_ne_zero i x y z c hc hi hline
    intro hg'
    have hp : productPoint x z ∈ S' := AffineVariety.subset_closure _ ⟨x, hx, z, hz, rfl⟩
    have hzero := hp g hg'
    change MvPolynomial.eval (productPoint x z) g = 0 at hzero
    exact hzgi (by simpa only [g, eval_secantChartDenominator] using hzero)
  obtain ⟨hW, hgenW⟩ := request_rational_image_generic_tangent S hS f g hg
  obtain ⟨hW', hgenW'⟩ := request_rational_image_generic_tangent S' hS' f g hg'
  have hsubsetPair : ForGeneralPair X Y (fun x y =>
      MvPolynomial.eval (productPoint x y) g ≠ 0 ∧ rationalPoint f g (productPoint x y) ∈ W') := by
    apply hrootchart.mono
    intro x hx y hy hh
    rcases hh with ⟨⟨z, hz, hzx, hzy, c, hline⟩, hi⟩
    have hc := (further_root_scalar_ne x y z c hzx hzy hline).1
    have hzgi := further_root_chart_ne_zero i x y z c hc hi hline
    refine ⟨by simpa only [g, eval_secantChartDenominator] using hi, ?_⟩
    have heq := further_root_labels_eq i x y z c hc hi hline
    change rationalPoint (secantChartNumerator i) (secantChartDenominator i) (productPoint x y) ∈ W'
    rw [heq]
    exact rationalPoint_mem_image S' f g (productPoint x z)
      (AffineVariety.subset_closure _ ⟨x, hx, z, hz, rfl⟩)
      (by simpa only [g, eval_secantChartDenominator] using hzgi)
  have hsubsetSource : ForGeneralPoint S (fun p => MvPolynomial.eval p g ≠ 0 ∧ rationalPoint f g p ∈ W') := by
    simpa only [productPoint_left_right] using hsubsetPair.on_product
  have hsub : W.Subvariety W' := request_rational_image_generic_subset S hS f g W' hsubsetSource
  have hdx := (general_tangent_finrank X hX).on_left ⟨y₀, hy₀⟩
  have hdy := (general_tangent_finrank Y hY).on_right ⟨x₀, hx₀⟩
  have hrankPair : ForGeneralPair X Y (fun x y => Module.finrank ℂ
      ((S.tangentSpace (productPoint x y)).map (rationalDifferential f g (productPoint x y))) = S.dimension) := by
    apply (((htr.and hX hY hchart).and hX hY hdx).and hX hY hdy).mono
    intro x hx y hy hh
    rcases hh with ⟨⟨⟨htrans, hi⟩, hdx⟩, hdy⟩
    have hr := rational_secant_tangent_finrank X Y i x y hx hy hi htrans.2
    simpa only [S, f, g, product_dimension X Y hX hY, hdx, hdy] using hr
  have hrankSource : ForGeneralPoint S (fun p => Module.finrank ℂ
      ((S.tangentSpace p).map (rationalDifferential f g p)) = S.dimension) := by
    apply hrankPair.on_product.mono
    intro p hp hh
    have heq := productPoint_left_right p
    rw [heq] at hh
    exact hh
  have hdimW : W.dimension = S.dimension :=
    rational_image_dimension_eq_of_generic_rank S hS f g hgenW hrankSource
  have hdimW' : W'.dimension ≤ S'.dimension :=
    rational_image_dimension_le_of_generic_rank S' hS' f g hgenW'
  have hsourceEq : S'.dimension = S.dimension := by
    simp only [S, S', product_dimension X Y hX hY, product_dimension X Y' hX hY', hdim]
  have hdimEq : W.dimension = W'.dimension := by
    have hlo := irreducible_dimension_mono W W' hW hW' hsub
    rw [hsourceEq, ← hdimW] at hdimW'
    exact Nat.le_antisymm hlo hdimW'
  have hpos : 0 < W'.dimension := by
    rw [← hdimEq, hdimW]
    have hsdim := product_dimension X Y hX hY
    change 0 < (productVariety X Y).dimension
    rw [hsdim]
    omega
  have hWW' : W = W' := irreducible_subvariety_eq_of_pos_dimension_eq W W' hW hW' hsub hpos hdimEq
  obtain ⟨x, hx, y, hy, ⟨z, hz, hzx, hzy, c, hline⟩, hi⟩ := hrootchart.exists
  exact ⟨i, hWW', x, hx, z, hz,
    further_root_chart_ne_zero i x y z c
      (further_root_scalar_ne x y z c hzx hzy hline).1 hi hline⟩
def secantDirectionPoly {d : ℕ} (lam : Point d →ₗ[ℂ] ℂ) : Poly (d+d) :=
  MvPolynomial.rename (fun j => finSumFinEquiv (Sum.inr j)) (covectorPoly lam 0)
@[simp] theorem eval_secantDirectionPoly {d : ℕ} (lam : Point d →ₗ[ℂ] ℂ) (x u : Point d) :
    MvPolynomial.eval (productPoint x u) (secantDirectionPoly lam) = lam u := by
  rw [secantDirectionPoly, MvPolynomial.eval_rename]
  have hcoords : productPoint x u ∘ (fun j => finSumFinEquiv (Sum.inr j)) = u := by
    funext j
    exact productPoint_inr x u j
  rw [hcoords, eval_covectorPoly, sub_zero]
theorem generic_further_root_target_in_flat {d : ℕ} (X Y Z : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hZ : Z.IsIrreducible)
    (hdim : Z.dimension = Y.dimension) (hlpos : 0 < Y.dimension)
    (htr : GenericallyTransverse X Y)
    (hroot : ForGeneralPair X Y (fun x y =>
      ∃ z ∈ Z, z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z - x = c • (y - x)))
    (F : AffineSubspace ℂ (Point d)) (hXF : X.points ⊆ F) (hYF : Y.points ⊆ F) :
    Z.points ⊆ F := by
  obtain ⟨i, heq, x₀, hx₀, z₀, hz₀, hi₀⟩ :=
    further_root_label_images X Y Z hX hY hZ hdim hlpos htr hroot
  intro z hz
  by_contra hzF
  have hu : z-x₀ ∉ F.direction := by
    intro hu
    have hm := AffineSubspace.vadd_mem_of_mem_direction hu (hXF hx₀)
    apply hzF
    change z ∈ F
    simpa only [vadd_eq_add, vsub_eq_sub, sub_add_cancel] using hm
  obtain ⟨lam, hlam, hmap⟩ := F.direction.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hzero : ∀ u ∈ F.direction, lam u = 0 := by
    intro u hu
    have hm : lam u ∈ F.direction.map lam := Submodule.mem_map.mpr ⟨u, hu, rfl⟩
    simpa only [hmap, Submodule.mem_bot] using hm
  have hq : secantDirectionPoly lam ∈
      (rationalImage (productVariety X Y) (secantChartNumerator i) (secantChartDenominator i)).ideal := by
    rintro p ⟨a, ha, hg, rfl⟩
    obtain ⟨hx, hy⟩ : productLeft a ∈ X ∧ productRight a ∈ Y := by
      change a ∈ (productVariety X Y).points at ha
      rw [productVariety_points] at ha
      exact ha
    have haeq := productPoint_left_right a
    rw [← haeq] at hg ⊢
    have hi : (productRight a - productLeft a) i ≠ 0 := by
      simpa only [eval_secantChartDenominator] using hg
    change MvPolynomial.eval _ _ = 0
    rw [rational_secant_label i _ _ hi, eval_secantDirectionPoly]
    rw [dirChart, map_smul]
    have hdir : productRight a - productLeft a ∈ F.direction :=
      AffineSubspace.vsub_mem_direction (hYF hy) (hXF hx)
    rw [hzero _ hdir]
    simp
  rw [heq] at hq
  let g : Poly d := MvPolynomial.X i - MvPolynomial.C (x₀ i)
  have heval (u : Point d) : MvPolynomial.eval u g = (u-x₀) i := by
    simp only [g, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.sub_apply]
  have hgen : ForGeneralPoint Z (fun u => MvPolynomial.eval u (covectorPoly lam x₀) = 0) := by
    refine ⟨g, ⟨z₀, hz₀, by simpa only [heval] using hi₀⟩, ?_⟩
    intro u hu hgu
    have hi : (u-x₀) i ≠ 0 := by simpa only [heval] using hgu
    have hp := rationalPoint_mem_image (productVariety X Z) (secantChartNumerator i)
      (secantChartDenominator i) (productPoint x₀ u)
      (AffineVariety.subset_closure _ ⟨x₀, hx₀, u, hu, rfl⟩)
      (by simpa only [eval_secantChartDenominator] using hi)
    have hv := (mem_ideal_iff_eval_zero _ _).mp hq _ hp
    rw [rational_secant_label i x₀ u hi, eval_secantDirectionPoly, dirChart, map_smul,
      smul_eq_mul] at hv
    have hlu : lam (u-x₀) = 0 := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hi)
    rw [eval_covectorPoly]
    exact hlu
  have hzlam := ForGeneralPoint.eval_zero hZ (covectorPoly lam x₀) hgen z hz
  rw [eval_covectorPoly] at hzlam
  exact hlam hzlam
theorem genericallyTransverse_avoid_flat {d : ℕ} (X Z : AffineVariety d)
    (hflat : IsFlat Z) (htr : GenericallyTransverse X Z) :
    ForGeneralPoint X (fun x => x ∉ Z.points) := by
  obtain ⟨F, hF⟩ := hflat
  have hnot : ¬ X.points ⊆ F := by
    intro hXF
    obtain ⟨x, hx, z, hz, htrans⟩ := htr.exists
    have hzF : z ∈ F := by
      change z ∈ Z.points at hz
      rw [hF] at hz
      exact hz
    exact htrans.2 (RealFlatGeometry.flat_direction_le_tangent Z F hF z
      (by change z ∈ Z.points; rwa [hF])
      (AffineSubspace.vsub_mem_direction hzF (hXF hx)))
  apply (ForGeneralPoint.avoid_flat F hnot).mono
  intro x hx hn hxZ
  apply hn
  change x ∈ (F : Set (Point d))
  rwa [← hF]
theorem flat_secant_roots_subsingleton {d : ℕ} (Z : AffineVariety d)
    (hflat : IsFlat Z) (x y : Point d) (hx : x ∉ Z.points) :
    {z : Point d | z ∈ Z ∧ z ≠ x ∧ ∃ c : ℂ, z-x = c • (y-x)}.Subsingleton := by
  obtain ⟨F, hF⟩ := hflat
  have hxF : x ∉ F := by
    intro hxF
    apply hx
    rwa [hF]
  by_cases hyx : y = x
  · rintro z ⟨hz, hzx, c, hc⟩
    rw [hyx, sub_self, smul_zero] at hc
    exact (hzx (sub_eq_zero.mp hc)).elim
  · have hfib := GeoRadial.radial_fiber_subsingleton F x Z
      (by rw [hF]) hxF (radialProjection x y hyx)
    have hsub : {z : Point d | z ∈ Z ∧ z ≠ x ∧ ∃ c : ℂ, z-x = c • (y-x)} ⊆
        radialFiber x Z (radialProjection x y hyx) := by
      rintro z ⟨hz, hzx, c, hc⟩
      refine ⟨hz, hzx, ?_⟩
      exact (Projectivization.mk_eq_mk_iff' ℂ (z-x) (y-x)
        (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hyx)).mpr ⟨c, hc.symm⟩
    exact fun z hz u hu => hfib (hsub hz) (hsub hu)
namespace ConstructibleSecants
def evalPrime {σ : Type*} (x : σ → ℂ) : PrimeSpectrum (MvPolynomial σ ℂ) :=
  ⟨MvPolynomial.vanishingIdeal ℂ {x}, inferInstance⟩
@[simp] theorem mem_evalPrime {σ : Type*} (x : σ → ℂ) (f : MvPolynomial σ ℂ) :
    f ∈ (evalPrime x).asIdeal ↔ MvPolynomial.eval x f = 0 := by
  exact MvPolynomial.mem_vanishingIdeal_singleton_iff x f
theorem evalPrime_maximal {σ : Type*} (x : σ → ℂ) : (evalPrime x).asIdeal.IsMaximal := by
  dsimp [evalPrime]
  infer_instance
@[simp] theorem evalPrime_comap_inl {σ τ : Type*} (x : σ ⊕ τ → ℂ) :
    PrimeSpectrum.comap (MvPolynomial.rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)).toRingHom
      (evalPrime x) = evalPrime (x ∘ Sum.inl) := by
  apply PrimeSpectrum.ext
  ext f
  change MvPolynomial.rename Sum.inl f ∈ (evalPrime x).asIdeal ↔
    f ∈ (evalPrime (x ∘ Sum.inl)).asIdeal
  simp only [mem_evalPrime, MvPolynomial.eval_rename]
theorem projection_closed_point {σ τ : Type*} [Finite σ] [Finite τ]
    (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) (x : σ → ℂ) :
    evalPrime x ∈ PrimeSpectrum.comap
      (MvPolynomial.rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)).toRingHom ''
        PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (σ ⊕ τ) ℂ)) ↔
      ∃ v : τ → ℂ, Sum.elim x v ∈ MvPolynomial.zeroLocus ℂ I := by
  let rho : MvPolynomial σ ℂ →+* MvPolynomial (σ ⊕ τ) ℂ :=
    (MvPolynomial.rename Sum.inl).toRingHom
  constructor
  · rintro ⟨q, hqI, hqx⟩
    have hI : I ≤ q.asIdeal := (PrimeSpectrum.mem_zeroLocus q _).mp hqI
    obtain ⟨M, hM, hqM⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
    have hxq : (evalPrime x).asIdeal = q.asIdeal.comap rho := by
      exact (congrArg PrimeSpectrum.asIdeal hqx).symm
    have hxM : (evalPrime x).asIdeal = M.comap rho :=
      (evalPrime_maximal x).eq_of_le (hM.isPrime.comap rho).ne_top
        (by rw [hxq]; exact Ideal.comap_mono hqM)
    obtain ⟨w, hw⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    have hleft : ∀ j : σ, w (Sum.inl j) = x j := by
      intro j
      let f : MvPolynomial σ ℂ := MvPolynomial.X j - MvPolynomial.C (x j)
      have hf : f ∈ (evalPrime x).asIdeal := by
        rw [mem_evalPrime]
        simp [f]
      have hrf : rho f ∈ M := by
        exact (show f ∈ M.comap rho from hxM ▸ hf)
      rw [hw] at hrf
      have hzero := (MvPolynomial.mem_vanishingIdeal_singleton_iff w (rho f)).mp hrf
      apply sub_eq_zero.mp
      simpa [rho, f] using hzero
    let v : τ → ℂ := fun j => w (Sum.inr j)
    have heq : w = Sum.elim x v := by
      funext j
      cases j with
      | inl j => exact hleft j
      | inr j => rfl
    refine ⟨v, ?_⟩
    intro f hf
    have hfM : f ∈ M := hqM (hI hf)
    rw [hw] at hfM
    have hz := (MvPolynomial.mem_vanishingIdeal_singleton_iff w f).mp hfM
    rw [heq] at hz
    exact hz
  · rintro ⟨v, hv⟩
    refine ⟨evalPrime (Sum.elim x v), ?_, ?_⟩
    · apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
      intro f hf
      exact (mem_evalPrime _ f).mpr (hv f hf)
    · simpa only [evalPrime_comap_inl, Function.comp_def, Sum.elim_inl]
theorem rename_inl_finitePresentation {σ τ : Type*} [Finite σ] [Finite τ] :
    (MvPolynomial.rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)).toRingHom.FinitePresentation := by
  let R := MvPolynomial σ ℂ
  let A := MvPolynomial (σ ⊕ τ) ℂ
  let rho : R →+* A := (MvPolynomial.rename Sum.inl).toRingHom
  letI : Algebra R A := rho.toAlgebra
  letI : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq (by
    intro c
    change MvPolynomial.C c = rho (MvPolynomial.C c)
    exact (MvPolynomial.rename_C (R := ℂ) (Sum.inl : σ → σ ⊕ τ) c).symm)
  letI : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R A
  change @Algebra.FinitePresentation R A _ _ rho.toAlgebra
  exact (Algebra.FinitePresentation.of_finiteType (R := R) (A := A)).mp inferInstance
theorem projection_constructible {σ τ : Type*} [Finite σ] [Finite τ]
    (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) :
    Topology.IsConstructible (PrimeSpectrum.comap
      (MvPolynomial.rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)).toRingHom ''
        PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (σ ⊕ τ) ℂ))) := by
  apply PrimeSpectrum.isConstructible_comap_image rename_inl_finitePresentation
  have hfg : I.FG := (inferInstance : IsNoetherianRing (MvPolynomial (σ ⊕ τ) ℂ)).noetherian I
  have hc := (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hfg).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  simpa only [compl_compl] using hc.compl
theorem general_polynomial_test {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (f : Poly n) :
    ForGeneralPoint V (fun x => (MvPolynomial.eval x f = 0 ↔ f ∈ V.ideal)) := by
  classical
  by_cases hf : f ∈ V.ideal
  · obtain ⟨x, hx⟩ := V.points_nonempty_of_isIrreducible hV
    refine ⟨1, ⟨x, hx, by simp⟩, ?_⟩
    intro y hy hn
    have hz := (mem_ideal_iff_eval_zero V f).mp hf y hy
    simp only [hf, hz]
  · have hex : ∃ x ∈ V, MvPolynomial.eval x f ≠ 0 := by
      by_contra he
      push Not at he
      exact hf ((mem_ideal_iff_eval_zero V f).mpr he)
    exact ⟨f, hex, fun _ _ hn => by simp only [hn, hf]⟩
def basicVerdict {n : ℕ} (V : AffineVariety n)
    (C : PrimeSpectrum.BasicConstructibleSetData (Poly n)) : Prop :=
  (∀ i, C.g i ∈ V.ideal) ∧ C.f ∉ V.ideal
theorem general_basic_piece {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (C : PrimeSpectrum.BasicConstructibleSetData (Poly n)) :
    ForGeneralPoint V (fun x => (evalPrime x ∈ C.toSet ↔ basicVerdict V C)) := by
  have hg := ForGeneralPoint.finset_all hV (V.points_nonempty_of_isIrreducible hV)
    (Finset.univ : Finset (Fin C.n)) (fun i x => (MvPolynomial.eval x (C.g i) = 0 ↔ C.g i ∈ V.ideal))
    (fun i _ => general_polynomial_test V hV (C.g i))
  apply (hg.and hV (general_polynomial_test V hV C.f)).mono
  intro x hx ht
  have hp : evalPrime x ∈ C.toSet ↔
      (∀ i, MvPolynomial.eval x (C.g i) = 0) ∧ MvPolynomial.eval x C.f ≠ 0 := by
    simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
      PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, mem_evalPrime]
  rw [hp]
  constructor
  · rintro ⟨hgx, hfx⟩
    refine ⟨fun i => (ht.1 i (Finset.mem_univ i)).mp (hgx i), ?_⟩
    intro hf
    exact hfx (ht.2.mpr hf)
  · rintro ⟨hgi, hfi⟩
    refine ⟨fun i => (ht.1 i (Finset.mem_univ i)).mpr (hgi i), ?_⟩
    intro hf
    exact hfi (ht.2.mp hf)
theorem general_constructible_data {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (T : PrimeSpectrum.ConstructibleSetData (Poly n)) :
    ForGeneralPoint V (fun x => (evalPrime x ∈ T.toSet ↔ ∃ C ∈ T, basicVerdict V C)) := by
  have ht := ForGeneralPoint.finset_all hV (V.points_nonempty_of_isIrreducible hV) T
    (fun C x => (evalPrime x ∈ C.toSet ↔ basicVerdict V C))
    (fun C _ => general_basic_piece V hV C)
  apply ht.mono
  intro x hx h
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
  constructor
  · rintro ⟨C, hC, hxC⟩
    exact ⟨C, hC, (h C hC).mp hxC⟩
  · rintro ⟨C, hC, hvC⟩
    exact ⟨C, hC, (h C hC).mpr hvC⟩
theorem constructible_point_dichotomy {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (U : Set (PrimeSpectrum (Poly n))) (hU : Topology.IsConstructible U) :
    ForGeneralPoint V (fun x => evalPrime x ∈ U) ∨
      ForGeneralPoint V (fun x => evalPrime x ∉ U) := by
  classical
  obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hU
  have ht := general_constructible_data V hV T
  rw [← hT]
  by_cases hb : ∃ C ∈ T, basicVerdict V C
  · exact Or.inl (ht.mono (fun _ _ h => h.mpr hb))
  · exact Or.inr (ht.mono (fun _ _ h hn => hb (h.mp hn)))
abbrev IncidencePoly (d : ℕ) := MvPolynomial (Fin (d+d) ⊕ Fin 2) ℂ
def incidencePoint {d : ℕ} (x y : Point d) (v : Fin 2 → ℂ) :
    Fin (d+d) ⊕ Fin 2 → ℂ := Sum.elim (productPoint x y) v
def sourceForm {d : ℕ} (j : Fin d) : IncidencePoly d :=
  MvPolynomial.X (Sum.inl (finSumFinEquiv (Sum.inl j)))
def targetForm {d : ℕ} (j : Fin d) : IncidencePoly d :=
  MvPolynomial.X (Sum.inl (finSumFinEquiv (Sum.inr j)))
def rootForm {d : ℕ} (j : Fin d) : IncidencePoly d :=
  sourceForm j + MvPolynomial.X (Sum.inr 0) * (targetForm j - sourceForm j)
def inverseEquation {d : ℕ} (i : Fin d) : IncidencePoly d :=
  MvPolynomial.X (Sum.inr 0) * (MvPolynomial.X (Sum.inr 0) - 1) *
    (targetForm i - sourceForm i) * MvPolynomial.X (Sum.inr 1) - 1
def incidenceIdeal {d : ℕ} (Z : AffineVariety d) (i : Fin d) : Ideal (IncidencePoly d) :=
  Ideal.span (Set.range (fun f : Z.ideal => MvPolynomial.aeval rootForm f.val)) ⊔
    Ideal.span {inverseEquation i}
@[simp] theorem eval_rootForm {d : ℕ} (j : Fin d) (x y : Point d) (v : Fin 2 → ℂ) :
    MvPolynomial.eval (incidencePoint x y v) (rootForm j) = (x + v 0 • (y-x)) j := by
  simp only [rootForm, sourceForm, targetForm, map_add, map_mul, map_sub, MvPolynomial.eval_X,
    incidencePoint, Sum.elim_inl, Sum.elim_inr, productPoint_inl, productPoint_inr,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
@[simp] theorem eval_inverseEquation {d : ℕ} (i : Fin d) (x y : Point d) (v : Fin 2 → ℂ) :
    MvPolynomial.eval (incidencePoint x y v) (inverseEquation i) =
      v 0 * (v 0 - 1) * (y-x) i * v 1 - 1 := by
  simp only [inverseEquation, sourceForm, targetForm, map_mul, map_sub, map_one,
    MvPolynomial.eval_X, incidencePoint, Sum.elim_inl, Sum.elim_inr,
    productPoint_inl, productPoint_inr, Pi.sub_apply]
theorem incidence_mem_iff {d : ℕ} (Z : AffineVariety d) (i : Fin d)
    (x y : Point d) (v : Fin 2 → ℂ) :
    incidencePoint x y v ∈ MvPolynomial.zeroLocus ℂ (incidenceIdeal Z i) ↔
      x + v 0 • (y-x) ∈ Z ∧ v 0 * (v 0 - 1) * (y-x) i * v 1 = 1 := by
  have hcoords : (fun j : Fin d => MvPolynomial.eval (incidencePoint x y v) (rootForm j)) =
      x + v 0 • (y-x) := by
    funext j
    exact eval_rootForm j x y v
  constructor
  · intro hp
    constructor
    · intro f hf
      have hgen : MvPolynomial.aeval rootForm f ∈ incidenceIdeal Z i := by
        apply (le_sup_left : Ideal.span
          (Set.range (fun q : Z.ideal => MvPolynomial.aeval rootForm q.val)) ≤ incidenceIdeal Z i)
        exact Ideal.subset_span ⟨⟨f, hf⟩, rfl⟩
      have hzero := hp _ hgen
      change MvPolynomial.aeval (incidencePoint x y v) (MvPolynomial.aeval rootForm f) = 0 at hzero
      rw [MvPolynomial.comp_aeval_apply] at hzero
      change MvPolynomial.eval
        (fun j => MvPolynomial.eval (incidencePoint x y v) (rootForm j)) f = 0 at hzero
      rw [hcoords] at hzero
      exact hzero
    · have hgen : inverseEquation i ∈ incidenceIdeal Z i := by
        apply (le_sup_right : Ideal.span {inverseEquation i} ≤ incidenceIdeal Z i)
        exact Ideal.subset_span (Set.mem_singleton _)
      have hzero := hp _ hgen
      change MvPolynomial.eval (incidencePoint x y v) (inverseEquation i) = 0 at hzero
      rw [eval_inverseEquation] at hzero
      exact sub_eq_zero.mp hzero
  · rintro ⟨hz, hinv⟩
    have hle : incidenceIdeal Z i ≤
        RingHom.ker (MvPolynomial.aeval (incidencePoint x y v)).toRingHom := by
      apply sup_le
      · apply Ideal.span_le.mpr
        rintro f ⟨q, rfl⟩
        change MvPolynomial.aeval (incidencePoint x y v) (MvPolynomial.aeval rootForm q.val) = 0
        rw [MvPolynomial.comp_aeval_apply]
        change MvPolynomial.eval
          (fun j => MvPolynomial.eval (incidencePoint x y v) (rootForm j)) q.val = 0
        rw [hcoords]
        exact hz q.val q.property
      · apply Ideal.span_le.mpr
        intro f hf
        have hf' : f = inverseEquation i := Set.mem_singleton_iff.mp hf
        subst f
        change MvPolynomial.eval (incidencePoint x y v) (inverseEquation i) = 0
        rw [eval_inverseEquation, hinv, sub_self]
    exact fun f hf => hle hf
theorem further_root_iff_incidence {d : ℕ} (Z : AffineVariety d) (x y : Point d) :
    (∃ z ∈ Z, z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z-x = c • (y-x)) ↔
      ∃ i : Fin d, ∃ v : Fin 2 → ℂ,
        incidencePoint x y v ∈ MvPolynomial.zeroLocus ℂ (incidenceIdeal Z i) := by
  classical
  constructor
  · rintro ⟨z, hz, hzx, hzy, c, hline⟩
    obtain ⟨hc0, hc1⟩ := further_root_scalar_ne x y z c hzx hzy hline
    have hu : y-x ≠ 0 := by
      intro hu
      rw [hu, smul_zero] at hline
      exact hzx (sub_eq_zero.mp hline)
    obtain ⟨i, hi⟩ : ∃ i : Fin d, (y-x) i ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hu (funext hn)
    let a : ℂ := c * (c-1) * (y-x) i
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (sub_ne_zero.mpr hc1)) hi
    let v : Fin 2 → ℂ := Fin.cases c (fun _ => a⁻¹)
    have hv0 : v 0 = c := rfl
    have hv1 : v 1 = a⁻¹ := rfl
    refine ⟨i, v, (incidence_mem_iff Z i x y v).mpr ⟨?_, ?_⟩⟩
    · rw [hv0]
      have heq : x + c • (y-x) = z := by rw [← hline]; abel
      rwa [heq]
    · rw [hv0, hv1]
      exact mul_inv_cancel₀ ha
  · rintro ⟨i, v, hp⟩
    obtain ⟨hz, hinv⟩ := (incidence_mem_iff Z i x y v).mp hp
    have hn : v 0 * (v 0 - 1) * (y-x) i * v 1 ≠ 0 := by rw [hinv]; exact one_ne_zero
    simp only [mul_ne_zero_iff] at hn
    obtain ⟨⟨⟨hc0, hc1⟩, hi⟩, ht⟩ := hn
    have hu : y-x ≠ 0 := by intro hu; exact hi (by rw [hu]; rfl)
    let z : Point d := x + v 0 • (y-x)
    have hline : z-x = v 0 • (y-x) := by dsimp [z]; abel
    have hzx : z ≠ x := by
      intro hz
      have he : v 0 • (y-x) = 0 := by rw [← hline, hz, sub_self]
      exact smul_ne_zero hc0 hu he
    have hzy : z ≠ y := by
      intro hz
      have he : v 0 • (y-x) = y-x := by rw [← hline, hz]
      have he0 : (v 0 - 1) • (y-x) = 0 := by rw [sub_smul, one_smul, he, sub_self]
      exact smul_ne_zero hc1 hu he0
    exact ⟨z, hz, hzx, hzy, v 0, hline⟩
def furtherRootLocus {d : ℕ} (Z : AffineVariety d) : Set (PrimeSpectrum (Poly (d+d))) :=
  ⋃ i : Fin d, PrimeSpectrum.comap
    (MvPolynomial.rename (R := ℂ) (Sum.inl : Fin (d+d) → Fin (d+d) ⊕ Fin 2)).toRingHom ''
      PrimeSpectrum.zeroLocus (incidenceIdeal Z i : Set (IncidencePoly d))
theorem furtherRootLocus_constructible {d : ℕ} (Z : AffineVariety d) :
    Topology.IsConstructible (furtherRootLocus Z) :=
  Topology.IsConstructible.iUnion (fun i => projection_constructible (incidenceIdeal Z i))
theorem mem_furtherRootLocus {d : ℕ} (Z : AffineVariety d) (x y : Point d) :
    evalPrime (productPoint x y) ∈ furtherRootLocus Z ↔
      ∃ z ∈ Z, z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z-x = c • (y-x) := by
  rw [further_root_iff_incidence]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨v, hv⟩ := (projection_closed_point (incidenceIdeal Z i) (productPoint x y)).mp hi
    exact ⟨i, v, hv⟩
  · rintro ⟨i, v, hv⟩
    apply Set.mem_iUnion.mpr
    exact ⟨i, (projection_closed_point (incidenceIdeal Z i) (productPoint x y)).mpr ⟨v, hv⟩⟩
theorem general_product_to_pair {d : ℕ} (X Y : AffineVariety d)
    (Q : Point d → Point d → Prop)
    (h : ForGeneralPoint (productVariety X Y) (fun p => Q (productLeft p) (productRight p))) :
    ForGeneralPair X Y Q := by
  obtain ⟨g, ⟨p, hp, hg⟩, hQ⟩ := h
  have hpXY : productLeft p ∈ X ∧ productRight p ∈ Y := by
    change p ∈ (productVariety X Y).points at hp
    rwa [productVariety_points] at hp
  have hleft (x y : Point d) : productLeft (productPoint x y) = x :=
    congrArg Prod.fst (productLinearEquiv.left_inv (x,y))
  have hright (x y : Point d) : productRight (productPoint x y) = y :=
    congrArg Prod.snd (productLinearEquiv.left_inv (x,y))
  refine ⟨MvPolynomial.rename finSumFinEquiv.symm g,
    ⟨productLeft p, hpXY.1, productRight p, hpXY.2, ?_⟩, ?_⟩
  · simpa only [eval_product_rename, productPoint_left_right] using hg
  · intro x hx y hy hn
    have hp : productPoint x y ∈ productVariety X Y :=
      AffineVariety.subset_closure _ ⟨x, hx, y, hy, rfl⟩
    have hh := hQ (productPoint x y) hp (by simpa only [eval_product_rename] using hn)
    simpa only [hleft, hright] using hh
theorem generic_further_root_dichotomy {d : ℕ} (X Y Z : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) :
    ForGeneralPair X Y (fun x y => ∃ z ∈ Z, z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z-x = c • (y-x)) ∨
    ForGeneralPair X Y (fun x y => ¬ ∃ z ∈ Z, z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z-x = c • (y-x)) := by
  obtain hp | hn := constructible_point_dichotomy (productVariety X Y)
    (productVariety_irreducible X Y hX hY) (furtherRootLocus Z)
    (furtherRootLocus_constructible Z)
  · left
    apply general_product_to_pair X Y
    apply hp.mono
    intro p hp h
    exact (mem_furtherRootLocus Z (productLeft p) (productRight p)).mp
      (by simpa only [productPoint_left_right] using h)
  · right
    apply general_product_to_pair X Y
    apply hn.mono
    intro p hp h hroot
    apply h
    simpa only [productPoint_left_right] using
      (mem_furtherRootLocus Z (productLeft p) (productRight p)).mpr hroot
end ConstructibleSecants
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackE.GlobalConcentration
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem global_concentration (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : Finset (RPoint d), 2 ≤ P.card → Q.card = P.card →
      Mcount P ≤ Ascale d P.card → Mcount Q ≤ Ascale d P.card →
      ∀ W ⊆ P ×ˢ Q, ∀ h : ℕ, h ≤ d →
      ∀ V : AffineVariety (Fintype.card (SkewIdx (d + 1))), V.IsIrreducible →
        V.dimension = Nat.choose d 2 + h →
        ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) ≤
          C * (V.degree : ℝ) * Ascale d P.card ^ h := by
  classical
  obtain ⟨C, hC, hconc⟩ := Bridges.uniform_concentration_all_dimensions_bridge
    (e := d + 1) (by omega) 5 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro P Q hPcard hQcard hMP hMQ W hW h hh V hV hdim
  let A := Ascale d P.card
  obtain ⟨hA, hNcap, hNtotal⟩ := global_parameter_scale hd P.card hPcard
  let Λ := W.image globalParameter
  have hparams : ∀ l ∈ Λ, l.1 ≠ 0 ∧ ∑ i, l.2 i * l.1 i = 0 := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
    exact global_parameter_quadric x
  have hprop : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∀ c : ℂ, l' = c • l → l' = l := by
    intro l hl l' hl' c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hl'
    exact global_parameter_nonproportional x x' c hc
  have hsep : ∀ l ∈ Λ, ∃ (k : ℕ)
      (f : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℂ),
      1 ≤ k ∧ (k : ℝ) ≤ 5 * A ∧ f.IsHomogeneous k ∧
      MvPolynomial.eval (Sum.elim l.1 l.2) f ≠ 0 ∧
      ∀ l' ∈ Λ, l' ≠ l → MvPolynomial.eval (Sum.elim l'.1 l'.2) f = 0 := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨k, f, hk, hkA, hf, hfval, hfzero⟩ :=
      global_parameter_separators P Q A hA hMP hMQ x (hW hx)
    refine ⟨k, f, hk, hkA, hf, hfval, ?_⟩
    intro l' hl' hlne
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hl'
    exact hfzero x' (hW hx') (fun heq => hlne (congrArg globalParameter heq))
  have hcap : ∀ L : Submodule ℂ
      ((Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ)), Module.finrank ℂ L = d + 1 →
      (∀ x ∈ L, ∀ x' ∈ L, ∑ i, (x.2 i * x'.1 i + x'.2 i * x.1 i) = 0) →
      ((Λ.filter (· ∈ L)).card : ℝ) ≤ 5 * A ^ (d + 1 - 2) := by
    intro L _ hL
    have hcount := global_parameter_isotropic_count P Q W hW L hL
    have hexp : d + 1 - 2 = d - 1 := by omega
    rw [hexp]
    exact hcount.trans (hNcap.trans (by
      have hp : 0 ≤ A ^ (d - 1) := pow_nonneg (le_trans (by norm_num) hA) _
      nlinarith))
  have htotal : (Λ.card : ℝ) ≤ 5 * A ^ (d + 1 - 1) := by
    have hcount : (Λ.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
      calc (Λ.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ ((P ×ˢ Q).card : ℝ) := by exact_mod_cast Finset.card_le_card hW
        _ = (P.card : ℝ) ^ 2 := by rw [Finset.card_product, hQcard]; push_cast; ring
    rw [Nat.add_sub_cancel]
    exact hcount.trans (by
      rw [hNtotal]
      have hp : 0 ≤ A ^ d := pow_nonneg (le_trans (by norm_num) hA) _
      nlinarith)
  have hcount := hconc A hA Λ hparams hprop hsep hcap V hV h
    (by omega) (by simpa only [Nat.add_sub_cancel] using hdim) htotal
  refine le_trans ?_ hcount
  have hmaps : Set.MapsTo (globalParameter (d := d))
      (W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points)
      (Λ.filter fun l => skewToPoint '' evalFlat l.1 l.2 ⊆ V.points) := by
    intro x hx
    obtain ⟨hxW, hxV⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem globalParameter hxW, hxV⟩
  exact_mod_cast Finset.card_le_card_of_injOn (globalParameter (d := d)) hmaps
    (global_parameter_injective (d := d)).injOn
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.GlobalRankInputs
noncomputable section
namespace DistinctDistances.Reduction
open scoped BigOperators Classical
noncomputable section
theorem global_rank_degree_scale (A : ℝ) (hA : 1 ≤ A) :
    1 ≤ ⌊A⌋₊ ∧ A ≤ 2 * (⌊A⌋₊ : ℝ) := by
  have hfloor : 1 ≤ ⌊A⌋₊ := by
    have h := Nat.floor_mono hA
    simpa using h
  have hupper : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
  constructor
  · exact hfloor
  · have hfloorR : (1 : ℝ) ≤ (⌊A⌋₊ : ℝ) := by exact_mod_cast hfloor
    linarith
theorem global_rank_weighted_compare {n : ℕ} (F : AffineFamily.Family n)
    (A : ℝ) (hA : 1 ≤ A) (D : ℕ) (hD : 1 ≤ D) (hAD : A ≤ 2 * (D : ℝ))
    (hF : ∀ V ∈ F, V.IsIrreducible ∧ V.dimension ≤ n) :
    (∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension) ≤
      (2 : ℝ) ^ n * (TrackA.affineWeightedDegree F D : ℝ) := by
  have hterm (V : AffineVariety n) (hV : V ∈ F) :
      (V.degree : ℝ) * A ^ V.dimension ≤
        (2 : ℝ) ^ n * ((V.degree : ℝ) * (D : ℝ) ^ V.dimension) := by
    obtain ⟨hVi, hdim⟩ := hF V hV
    have hdegreeQ : 1 ≤ V.degree := AffineVariety.one_le_degree V hVi.ne_top
    have hdegree : 0 ≤ (V.degree : ℝ) := by
      have hdegreeQ0 : (0 : ℚ) ≤ V.degree := le_trans (by norm_num) hdegreeQ
      exact_mod_cast hdegreeQ0
    have hpow : A ^ V.dimension ≤ (2 : ℝ) ^ n * (D : ℝ) ^ V.dimension := by
      calc
        A ^ V.dimension ≤ (2 * (D : ℝ)) ^ V.dimension :=
          pow_le_pow_left₀ (by linarith [hA]) hAD _
        _ = (2 : ℝ) ^ V.dimension * (D : ℝ) ^ V.dimension := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ n * (D : ℝ) ^ V.dimension := by
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hdim)
            (by positivity)
    calc
      (V.degree : ℝ) * A ^ V.dimension ≤
          (V.degree : ℝ) * ((2 : ℝ) ^ n * (D : ℝ) ^ V.dimension) :=
        mul_le_mul_of_nonneg_left hpow hdegree
      _ = (2 : ℝ) ^ n * ((V.degree : ℝ) * (D : ℝ) ^ V.dimension) := by ring
  have hsum :
      (∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension) ≤
        (2 : ℝ) ^ n * ∑ V ∈ F, (V.degree : ℝ) * (D : ℝ) ^ V.dimension := by
    calc
      (∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension) ≤
          ∑ V ∈ F, (2 : ℝ) ^ n * ((V.degree : ℝ) * (D : ℝ) ^ V.dimension) := by
        apply Finset.sum_le_sum
        intro V hV
        exact hterm V hV
      _ = (2 : ℝ) ^ n * ∑ V ∈ F, (V.degree : ℝ) * (D : ℝ) ^ V.dimension := by
        rw [Finset.mul_sum]
  have hcast :
      (TrackA.affineWeightedDegree F D : ℝ) =
        ∑ V ∈ F, (V.degree : ℝ) * (D : ℝ) ^ V.dimension := by
    simp [TrackA.affineWeightedDegree]
  simpa only [hcast] using hsum
theorem global_rank_weighted_count {d : ℕ} (W : Finset (RPoint d × RPoint d))
    (F : AffineFamily.Family (Fintype.card (SkewIdx (d + 1))))
    (C A : ℝ) (hC : 0 < C) (hA : 1 ≤ A) (hF : ∀ V ∈ F, V.IsIrreducible)
    (hcover : ∀ x ∈ W, ∃ V ∈ F,
      skewToPoint '' pairFlat x.1 x.2 ⊆ V.points ∧ Nat.choose d 2 ≤ V.dimension)
    (hcount : ∀ V ∈ F, Nat.choose d 2 ≤ V.dimension →
      ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) ≤
        C * (V.degree : ℝ) * A ^ (V.dimension - Nat.choose d 2)) :
    (W.card : ℝ) * A ^ Nat.choose d 2 ≤
      C * ∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension := by
  classical
  let s := Nat.choose d 2
  let G := F.filter fun V => s ≤ V.dimension
  have hcover' : W ⊆ G.biUnion fun V =>
      W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points := by
    intro x hx
    obtain ⟨V, hV, hcontain, hdim⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr
      ⟨V, Finset.mem_filter.mpr ⟨hV, hdim⟩,
        Finset.mem_filter.mpr ⟨hx, hcontain⟩⟩
  have hcard : (W.card : ℝ) ≤
      ∑ V ∈ G, ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) := by
    have hnat : W.card ≤ (G.biUnion fun V =>
        W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card :=
      Finset.card_le_card hcover'
    have hsumNat : (G.biUnion fun V =>
        W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card ≤
        ∑ V ∈ G, (W.filter fun x =>
          skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card := Finset.card_biUnion_le
    exact_mod_cast hnat.trans hsumNat
  have hpowNonneg : 0 ≤ A ^ s := pow_nonneg (le_trans (by norm_num) hA) _
  have hbase := mul_le_mul_of_nonneg_right hcard hpowNonneg
  have hterm (V : AffineVariety (Fintype.card (SkewIdx (d + 1)))) (hV : V ∈ G) :
      ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) * A ^ s ≤
        C * (V.degree : ℝ) * A ^ V.dimension := by
    have hVF : V ∈ F := (Finset.mem_filter.mp hV).1
    have hdim : s ≤ V.dimension := (Finset.mem_filter.mp hV).2
    have hc := hcount V hVF hdim
    calc
      _ = A ^ s * ((W.filter fun x =>
          skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) := by ring
      _ ≤ A ^ s * (C * (V.degree : ℝ) * A ^ (V.dimension - s)) :=
        mul_le_mul_of_nonneg_left hc hpowNonneg
      _ = C * (V.degree : ℝ) * (A ^ s * A ^ (V.dimension - s)) := by ring
      _ = C * (V.degree : ℝ) * A ^ V.dimension := by
        have hexp : s + (V.dimension - s) = V.dimension := by omega
        rw [← pow_add, hexp]
  have hsumterm :
      (∑ V ∈ G, ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ)) * A ^ s ≤
        ∑ V ∈ G, C * (V.degree : ℝ) * A ^ V.dimension := by
    calc
      _ = ∑ V ∈ G, ((W.filter fun x =>
          skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ) * A ^ s := by
        rw [Finset.sum_mul]
      _ ≤ ∑ V ∈ G, C * (V.degree : ℝ) * A ^ V.dimension := by
        exact Finset.sum_le_sum fun V hV => hterm V hV
  have hdegreeNonneg (V : AffineVariety (Fintype.card (SkewIdx (d + 1))))
      (hV : V ∈ F) : 0 ≤ (V.degree : ℝ) := by
    have hdeg := AffineVariety.one_le_degree V (hF V hV).ne_top
    have hdeg0 : (0 : ℚ) ≤ V.degree := le_trans (by norm_num) hdeg
    exact_mod_cast hdeg0
  have hsumSubset :
      (∑ V ∈ G, (V.degree : ℝ) * A ^ V.dimension) ≤
        ∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun V hV _ =>
      mul_nonneg (hdegreeNonneg V hV) (pow_nonneg (le_trans (by norm_num) hA) _)
  calc
    (W.card : ℝ) * A ^ s ≤
        (∑ V ∈ G, ((W.filter fun x => skewToPoint '' pairFlat x.1 x.2 ⊆ V.points).card : ℝ)) * A ^ s := hbase
    _ ≤ ∑ V ∈ G, C * (V.degree : ℝ) * A ^ V.dimension := hsumterm
    _ = C * ∑ V ∈ G, (V.degree : ℝ) * A ^ V.dimension := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro V hV
      ring
    _ ≤ C * ∑ V ∈ F, (V.degree : ℝ) * A ^ V.dimension :=
      mul_le_mul_of_nonneg_left hsumSubset (le_of_lt hC)
theorem global_rank_envelope_hilbert {d : ℕ} (W : Finset (RPoint d × RPoint d)) (D : ℕ)
    (F : AffineFamily.Family (Fintype.card (SkewIdx (d + 1))))
    (hF : AffineFamily.locus F = envelope (skewToPoint '' (⋃ x ∈ W, pairFlat x.1 x.2)) D) :
    AffineFamily.hilbert F D = restrictionRank (⋃ x ∈ W, pairFlat x.1 x.2) D := by
  rw [AffineFamily.hilbert, hF, envelope_hilbert]
  have hskew : skewToPoint (e := d + 1) =
      (fun z : SkewIdx (d + 1) → ℂ =>
        fun i => z ((Fintype.equivFin (SkewIdx (d + 1))).symm i)) := rfl
  rw [hskew]
  exact (Bridges.restrictionRank_eq_hilbertOfSet
    (Fintype.equivFin (SkewIdx (d + 1))) (⋃ x ∈ W, pairFlat x.1 x.2) D).symm
end
end DistinctDistances.Reduction
end
