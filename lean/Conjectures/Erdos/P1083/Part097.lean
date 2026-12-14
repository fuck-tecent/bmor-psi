import Mathlib
import Conjectures.Erdos.P1083.Part096

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.MReqAux
noncomputable section
namespace DistinctDistances.MReqAux
open scoped Classical BigOperators Matrix
noncomputable section
theorem radialCoordinate_totalDegree_le {n : ℕ} (p : Point n) (i : Fin n) :
    (TrackA.radialCoordinate p i).totalDegree ≤ 1 := by
  unfold TrackA.radialCoordinate
  calc (MvPolynomial.X i - MvPolynomial.C (p i) : Poly n).totalDegree
      ≤ max (MvPolynomial.X i : Poly n).totalDegree
        (MvPolynomial.C (p i) : Poly n).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ 1 := by simp
theorem radialDirectionPullback_totalDegree_le {n : ℕ} (p : Point n) (f : Poly n) :
    (TrackA.radialDirectionPullback p f).totalDegree ≤ f.totalDegree := by
  unfold TrackA.radialDirectionPullback
  exact OAI.QuarticPowerFree.totalDegree_linear_substitute_le _
    (fun i => radialCoordinate_totalDegree_le p i) _
theorem projective_biInf_le_locus {d : ℕ} (F : ProjectiveFamily.Family d) :
    (⨅ C ∈ F, C.ideal) ≤ (ProjectiveFamily.locus F).ideal := by
  intro f hf
  have hfC : ∀ C : ProjectiveVariety d, C ∈ F → f ∈ C.ideal := by
    simpa only [Ideal.mem_iInf] using hf
  rw [← (ProjectiveFamily.locus F).vanishingIdeal_points]
  show f ∈ MvPolynomial.vanishingIdeal ℂ _
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro v ⟨hv0, hpL⟩
  have hpU : Projectivization.mk ℂ v hv0 ∈ ⋃ C ∈ F, C.points := by
    rwa [ProjectiveFamily.points_locus] at hpL
  simp only [Set.mem_iUnion] at hpU
  obtain ⟨C, hCF, hCp⟩ := hpU
  have hcone : v ∈ C.affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff C v hv0).mp hCp
  exact MvPolynomial.mem_zeroLocus_iff.mp hcone f (hfC C hCF)
theorem exists_projective_ideal_le_of_biInf_le {d : ℕ}
    (F : ProjectiveFamily.Family d) (W : ProjectiveVariety d)
    (hW : W.IsIrreducible) (hle : (⨅ C ∈ F, C.ideal) ≤ W.ideal) :
    ∃ C ∈ F, C.ideal ≤ W.ideal := by
  classical
  by_contra hcon
  push_neg at hcon
  have hwit : ∀ C : ProjectiveVariety d, ∃ f : Poly d,
      (C ∈ F → f ∈ C.ideal ∧ f ∉ W.ideal) ∧ (C ∉ F → f = 1) := by
    intro C
    by_cases hC : C ∈ F
    · have hle := hcon C hC
      have hex : ∃ f : Poly d, f ∈ C.ideal ∧ f ∉ W.ideal := by
        by_contra hcon2
        push_neg at hcon2
        exact hle (fun f hf => hcon2 f hf)
      obtain ⟨f, hfC, hfnW⟩ := hex
      exact ⟨f, fun _ => ⟨hfC, hfnW⟩, fun hn => (hn hC).elim⟩
    · exact ⟨1, fun hm => (hC hm).elim, fun _ => rfl⟩
  choose wit hwitC hwit1 using hwit
  have hmem : ∀ C ∈ F, wit C ∈ C.ideal := fun C hC => ((hwitC C) hC).1
  have hnot : ∀ C ∈ F, wit C ∉ W.ideal := fun C hC => ((hwitC C) hC).2
  have hgInf : (∏ C ∈ F, wit C) ∈ (⨅ C ∈ F, C.ideal) := by
    simp only [Ideal.mem_iInf]
    intro C hC
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem wit hC
    rw [hr, mul_comm, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ (hmem C hC)
  have hgW : (∏ C ∈ F, wit C) ∈ W.ideal := hle hgInf
  have key : ∀ s : Finset (ProjectiveVariety d),
      (∏ C ∈ s, wit C) ∈ W.ideal → ∃ C0 ∈ s, wit C0 ∈ W.ideal := by
    intro s
    induction s using Finset.induction
    case empty =>
      intro h
      rw [Finset.prod_empty] at h
      exact (hW.ne_top ((Ideal.eq_top_iff_one W.ideal).mpr h)).elim
    case insert a s has ih =>
      intro h
      rw [Finset.prod_insert has] at h
      rcases hW.mem_or_mem h with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨C0, hC0, hC0W⟩ := ih hs
        exact ⟨C0, Finset.mem_insert_of_mem hC0, hC0W⟩
  obtain ⟨C0, hC0, hC0W⟩ := key F hgW
  exact hnot C0 hC0 hC0W
theorem projective_cone_dimension_mono {d : ℕ} (C W : ProjectiveVariety d)
    (h : C.ideal ≤ W.ideal) : (W.affineCone).dimension ≤ (C.affineCone).dimension := by
  have hmono := TrackA.affine_hilbert_degree_mono C.ideal W.ideal h
  have eW : (W.affineCone).dimension =
      (OAI.QuarticPowerFree.coordinateHilbert W.ideal).natDegree := rfl
  have eC : (C.affineCone).dimension =
      (OAI.QuarticPowerFree.coordinateHilbert C.ideal).natDegree := rfl
  rw [eW, eC]
  exact hmono
theorem projective_ideal_eq_of_cone_dim_eq {d : ℕ} (C W : ProjectiveVariety d)
    (hC : C.IsIrreducible) (hW : W.IsIrreducible)
    (hle : C.ideal ≤ W.ideal)
    (hdim : (W.affineCone).dimension = (C.affineCone).dimension) :
    C.ideal = W.ideal := by
  haveI : C.ideal.IsPrime := hC
  haveI : W.ideal.IsPrime := hW
  have hCk : OAI.QuarticPowerFree.affineDimension C.ideal = (C.affineCone).dimension :=
    rfl
  have hW0 : OAI.QuarticPowerFree.affineDimension W.ideal = (W.affineCone).dimension :=
    rfl
  rw [hdim] at hW0
  exact AffineFamily.prime_same_dimension_eq_of_le C.ideal W.ideal hle hCk hW0
theorem det_ne_zero_of_linearIndependent_rows {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (h : LinearIndependent ℂ S.row) : S.det ≠ 0 := by
  classical
  by_contra h0
  obtain ⟨v, hv0, hvrel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hrel : ∑ j, v j • S.row j = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    show (∑ j, v j * S j k) = 0
    rw [← Matrix.vecMul_apply_eq_sum, hvrel]
    rfl
  have hdep : ¬ LinearIndependent ℂ S.row := by
    rw [Fintype.not_linearIndependent_iff]
    exact ⟨v, hrel, i, by simpa using hi⟩
  exact hdep h
theorem exists_independent_index_select {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin m → V) (r : ℕ)
    (hr : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = r) :
    ∃ a : Fin r → Fin m, LinearIndependent ℂ (v ∘ a) := by
  classical
  haveI := Module.Finite.span_of_finite ℂ (Set.finite_range v)
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  rw [hr] at hex
  obtain ⟨g, hgmem, _, hgind⟩ := hex
  choose a ha using (fun i => Set.mem_range.mp (hgmem i))
  refine ⟨a, ?_⟩
  have hga : v ∘ a = g := funext ha
  rwa [hga]
theorem exists_nonsingular_submatrix_of_rank {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℂ)
    (r : ℕ) (hrank : M.rank = r) :
    ∃ (rows : Fin r → Fin m) (cols : Fin r ↪ Fin d),
      Matrix.det (M.submatrix rows cols) ≠ 0 := by
  classical
  have hspan_row : Module.finrank ℂ (Submodule.span ℂ (Set.range (Mᵀ).col)) = r := by
    rw [← Matrix.range_mulVecLin]
    calc Module.finrank ℂ (LinearMap.range (Mᵀ).mulVecLin) = (Mᵀ).rank := rfl
      _ = M.rank := Matrix.rank_transpose M
      _ = r := hrank
  obtain ⟨rows, hrows_ind⟩ := exists_independent_index_select ((Mᵀ).col) r hspan_row
  set N : Matrix (Fin r) (Fin d) ℂ := M.submatrix rows (fun j => j) with hN
  have hNrow : N.row = (Mᵀ).col ∘ rows := by
    rw [hN]
    rfl
  have hNind : LinearIndependent ℂ N.row := by
    rw [hNrow]
    exact hrows_ind
  have hNrank : N.rank = r := by
    have h := hNind.rank_matrix
    simpa using h
  have hspan_col : Module.finrank ℂ (Submodule.span ℂ (Set.range (Nᵀ).row)) = r := by
    rw [Matrix.row_transpose, ← Matrix.range_mulVecLin]
    calc Module.finrank ℂ (LinearMap.range N.mulVecLin) = N.rank := rfl
      _ = r := hNrank
  obtain ⟨b, hb_ind⟩ := exists_independent_index_select ((Nᵀ).row) r hspan_col
  have hb_inj : Function.Injective b := by
    intro i₁ i₂ h12
    apply hb_ind.injective
    exact congrArg (Nᵀ).row h12
  set cols : Fin r ↪ Fin d := ⟨b, hb_inj⟩ with hcols
  refine ⟨rows, cols, ?_⟩
  have hSTind : LinearIndependent ℂ ((M.submatrix rows cols)ᵀ).row := by
    have hST : ((M.submatrix rows cols)ᵀ).row = (Nᵀ).row ∘ b := by
      rw [hN]
      rfl
    rw [hST]
    exact hb_ind
  have hdetT := det_ne_zero_of_linearIndependent_rows _ hSTind
  rwa [Matrix.det_transpose] at hdetT
theorem smooth_locus_of_tangent_kernel {d : ℕ} (F : Finset (Poly d))
    (Z : AffineVariety d) (q : Point d) (hZ : Z.IsIrreducible)
    (hq : q ∈ Z) (hsmooth : Z.IsSmoothAt q)
    (hF : ∀ f ∈ F, f ∈ Z.ideal) (hker : Z.tangentSpace q = TrackD.jacKer F q) :
    (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d)))).IsSmoothAt q ∧
      (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d)))).localDimension q =
        Z.localDimension q := by
  classical
  set W : AffineVariety d := AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d))) with hW
  obtain ⟨hqmem, hfin⟩ := hsmooth
  have hdimloc : Z.localDimension q = Z.dimension :=
    AffineVariety.localDimension_eq_dimension Z q hZ hq
  have hkle : Z.dimension ≤ d := TrackA.pooling_dimension_le_ambient Z hZ
  set E : List (Poly d) := F.toList with hE
  have hEF : E.toFinset = F := by
    rw [hE]
    exact Finset.toList_toFinset F
  have hkerM : LinearMap.ker (TrackD.evaluatedJacobian E q).mulVecLin =
      TrackD.jacKer F q := by
    rw [← hEF]
    exact TrackD.evaluatedJacobian_kernel E q
  have hfinJ : Module.finrank ℂ (TrackD.jacKer F q) = Z.dimension := by
    rw [← hker, ← hdimloc]
    exact hfin
  have hrank : (TrackD.evaluatedJacobian E q).rank = d - Z.dimension := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (TrackD.evaluatedJacobian E q).mulVecLin
    rw [hkerM, hfinJ] at hrn
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    show Module.finrank ℂ
      (LinearMap.range (TrackD.evaluatedJacobian E q).mulVecLin) = _
    omega
  obtain ⟨rows, cols, hdet⟩ := exists_nonsingular_submatrix_of_rank
    (TrackD.evaluatedJacobian E q) (d - Z.dimension) hrank
  set f : Fin (d - Z.dimension) → Poly d := fun i => E.get (rows i) with hf_def
  have hfinF : ∀ i, f i ∈ (F : Set (Poly d)) := by
    intro i
    rw [hf_def]
    show E.get (rows i) ∈ (F : Set (Poly d))
    rw [← hEF, Finset.mem_coe]
    exact List.mem_toFinset.mpr (List.get_mem E (rows i))
  have hfmem : ∀ i, f i ∈ Z.ideal := fun i => hF _ (Finset.mem_coe.mp (hfinF i))
  have hdet' : Matrix.det
      (fun i j => MvPolynomial.eval q (MvPolynomial.pderiv (cols j) (f i))) ≠ 0 := by
    show Matrix.det
      (fun i j => MvPolynomial.eval q (MvPolynomial.pderiv (cols j) (E.get (rows i)))) ≠ 0
    exact hdet
  have hloc : localizedIdeal Z.ideal q =
      localizedIdeal (Ideal.span (Set.range f)) q :=
    TrackA.request_irreducible_local_jacobian_ideal Z.dimension hkle Z hZ rfl q hq
      f cols hfmem hdet'
  have hspan_le : Ideal.span (Set.range f) ≤ Ideal.span (F : Set (Poly d)) :=
    Ideal.span_mono (by rintro p ⟨i, rfl⟩; exact hfinF i)
  have hWideal : W.ideal = (Ideal.span (F : Set (Poly d))).radical := by
    rw [hW]
    rfl
  have hWZ : W.ideal ≤ Z.ideal := by
    rw [hWideal]
    calc (Ideal.span (F : Set (Poly d))).radical ≤ Z.ideal.radical :=
          Ideal.radical_mono
            (Ideal.span_le.mpr (fun p hp => hF p (Finset.mem_coe.mp hp)))
      _ = Z.ideal := Z.isRadical.radical
  have hqW : q ∈ W.points := MvPolynomial.zeroLocus_anti_mono hWZ hq
  have hlocW : localizedIdeal W.ideal q = localizedIdeal Z.ideal q := by
    apply le_antisymm
    · exact Ideal.map_mono hWZ
    · calc localizedIdeal Z.ideal q
          = localizedIdeal (Ideal.span (Set.range f)) q := hloc
        _ ≤ localizedIdeal (Ideal.span (F : Set (Poly d))) q :=
            Ideal.map_mono hspan_le
        _ ≤ localizedIdeal W.ideal q := by
            apply Ideal.map_mono
            rw [hWideal]
            exact Ideal.le_radical
  have hdimW : W.localDimension q = Z.localDimension q :=
    TrackA.localDimension_eq_of_localizedIdeal_eq W Z q hlocW
  have htanW : W.tangentSpace q = Z.tangentSpace q :=
    TrackA.tangentSpace_eq_of_localizedIdeal_eq W Z q hqW hq hlocW
  refine ⟨⟨hqW, ?_⟩, hdimW⟩
  rw [htanW, hdimW]
  exact hfin
theorem linear_section_isolated_of_tangent_inj {d k : ℕ}
    (Z : AffineVariety (d + d)) (hZ : Z.IsIrreducible)
    (E : Fin (2 * k) → Poly (d + d)) (hlin : ∀ i, (E i).totalDegree ≤ 1)
    (z : Point (d + d)) (hz : z ∈ Z)
    (hzero : ∀ i, MvPolynomial.eval z (E i) = 0)
    (hinj : Function.Injective ((LinearMap.pi (fun i => differential (E i) z)).domRestrict
      (Z.tangentSpace z))) :
    pointIdeal z ∈ (Z.ideal ⊔ Ideal.span (Set.range E)).minimalPrimes := by
  classical
  have hPprime : (pointIdeal z).IsPrime := (pointIdeal_isMaximal z).isPrime
  have hZle : Z.ideal ≤ pointIdeal z := AffineVariety.ideal_le_pointIdeal_of_mem hz
  have hEle : Ideal.span (Set.range E) ≤ pointIdeal z := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    show E i ∈ MvPolynomial.vanishingIdeal ℂ {z}
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simpa using hzero i
  have hJle : Z.ideal ⊔ Ideal.span (Set.range E) ≤ pointIdeal z :=
    sup_le hZle hEle
  refine ⟨⟨hPprime, hJle⟩, ?_⟩
  intro Q hQ hQPle
  obtain ⟨hQprime, hJQ⟩ := hQ
  haveI : Q.IsPrime := hQprime
  set V : AffineVariety (d + d) := ⟨Q, hQprime.isRadical⟩ with hV
  have hVQ : V.ideal = Q := by rw [hV]
  have hVirr : V.IsIrreducible := by rw [hV]; exact hQprime
  have hZQ : Z.ideal ≤ Q :=
    le_sup_left.trans hJQ
  have hEQ : ∀ i, E i ∈ Q := by
    intro i
    have hle2 : Ideal.span (Set.range E)
        ≤ Z.ideal ⊔ Ideal.span (Set.range E) := le_sup_right
    exact hJQ (hle2 (Ideal.subset_span ⟨i, rfl⟩))
  have hzV : z ∈ V.points := by
    rw [hV]
    show z ∈ MvPolynomial.zeroLocus ℂ Q
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hmem : f ∈ pointIdeal z := hQPle hf
    simpa only [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      MvPolynomial.aeval_eq_eval] using hmem
  have htan0 : V.tangentSpace z = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf] at hv
    have hvT : v ∈ Z.tangentSpace z := by
      show v ∈ ⨅ f : Z.ideal, LinearMap.ker (differential f.val z)
      rw [Submodule.mem_iInf]
      intro f
      exact hv ⟨f.val, by rw [hVQ]; exact hZQ f.property⟩
    have hE : ∀ i, differential (E i) z v = 0 := by
      intro i
      have hmem : v ∈ LinearMap.ker (differential (E i) z) :=
        hv ⟨E i, by rw [hVQ]; exact hEQ i⟩
      exact LinearMap.mem_ker.mp hmem
    have hPhi : ((LinearMap.pi (fun i => differential (E i) z)).domRestrict
        (Z.tangentSpace z)) ⟨v, hvT⟩ = 0 := by
      funext i
      show differential (E i) z v = 0
      exact hE i
    have hv0 : (⟨v, hvT⟩ : Z.tangentSpace z) = 0 :=
      hinj (by rw [hPhi, map_zero])
    have hvv : v = 0 := congrArg Subtype.val hv0
    simpa using hvv
  have hdim0 : V.dimension = 0 := by
    have hle := TrackD.tangent_finrank_ge_dimension V hVirr z hzV
    rw [htan0] at hle
    have hfr0 : Module.finrank ℂ ↥(⊥ : Submodule ℂ (Point (d + d))) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hfr0] at hle
    exact Nat.le_zero.mp hle
  obtain ⟨x0, hx0pts, -⟩ := TrackA.zeroDim_irreducible_data V hVirr hdim0
  rw [hx0pts] at hzV
  have hzx0 : z = x0 := Set.mem_singleton_iff.mp hzV
  have hVPts : V.points = {z} := by
    rw [← hzx0] at hx0pts
    exact hx0pts
  have hQeq : Q = pointIdeal z := by
    have h1 : Q = MvPolynomial.vanishingIdeal ℂ V.points := by
      rw [← hVQ]
      exact V.vanishingIdeal_points.symm
    rw [h1, hVPts]
    rfl
  exact le_of_eq hQeq.symm
end
end DistinctDistances.MReqAux
end

-- DistinctDistances.TrackE.RequestsFirstCut
noncomputable section
namespace DistinctDistances.Request
open scoped Classical
noncomputable section
theorem smooth_equation_locus_of_carrier {d : ℕ} (F : Finset (Poly d))
    (Z : AffineVariety d) (q : Point d) (hZ : Z.IsIrreducible)
    (hq : q ∈ Z) (hsmooth : Z.IsSmoothAt q)
    (hF : ∀ f ∈ F, f ∈ Z.ideal) (hker : Z.tangentSpace q = TrackD.jacKer F q) :
    (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d)))).IsSmoothAt q ∧
      (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d)))).localDimension q =
        Z.localDimension q := by
  exact MReqAux.smooth_locus_of_tangent_kernel F Z q hZ hq hsmooth hF hker
end
end DistinctDistances.Request
end

-- DistinctDistances.TrackD.Profiles.RegularityDegreePackages
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem regularity_cut_pooling (d : ℕ) (hd : 3 ≤ d) :
    ∀ ξ > 0, ∀ K ≥ 1, ∃ θ₁ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d) (η : ℝ),
        PieceGood P θ₁ η 1 X → s₁ ≤ X.width →
        ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
          1 ≤ testDeg (cfgB P) X.width b →
          ∀ f : AffineVariety d → Poly d,
            (∀ Z, ((f Z).totalDegree : ℝ) ≤ K * testDeg (cfgB P) X.width b) →
            ∃ (bad : AffineFamily.Family d) (g : Poly d),
              bad ⊆ pieceCarrierFamily X j ∧
              (AffineFamily.degree bad : ℝ) ≤
                eScale (cfgB P) X.width X.path.time j * Real.exp (-ξ / 8 * X.width) ∧
              (g.totalDegree : ℝ) ≤ testDeg (cfgB P) X.width (b + ξ / 4) ∧
              (∀ x ∈ X.pts,
                (∃ Z ∈ X.path.localCarriers j (toC x),
                  f Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (f Z) = 0) →
                MvPolynomial.eval (toC x) g = 0) ∧
              ∀ Z ∈ pieceCarrierFamily X j, Z ∉ bad → g ∉ Z.ideal := by
  intro ξ hξ K hK
  obtain ⟨C, hCpos, hpool⟩ := TrackA.poly_pooling d
  have hxi16 : 0 < ξ / 16 := by positivity
  obtain ⟨θB, hθB, hbez⟩ := prof_budget_bezout d hd (ξ / 16) hxi16
  let θ₁ : ℝ := min θB (ξ / 2)
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁B : θ₁ ≤ θB := min_le_left _ _
  have hθ₁ξ : θ₁ ≤ ξ / 2 := min_le_right _ _
  have hCposR : 0 < (C : ℝ) := by exact_mod_cast hCpos
  have hK2pos : 0 < (K + 2 : ℝ) := by linarith
  have hCp : 0 < (2 * (C : ℝ) * (K + 2) : ℝ) := by positivity
  obtain ⟨sE, hsE⟩ := md_exp_ge (ξ / 16) (2 * (C : ℝ) * (K + 2))
    (by positivity) hCp
  let s₁ : ℝ := max sE 0
  refine ⟨θ₁, hθ₁, s₁, ?_⟩
  intro P X η hX hs j hj b hb hT f hf
  have hs0 : 0 ≤ X.width := le_trans (le_max_right _ _) hs
  have hsE' : sE ≤ X.width := le_trans (le_max_left _ _) hs
  have hB0 : 0 ≤ cfgB P := md_cfgB_nonneg P
  have hXB : PieceGood P θB η 1 X :=
    dprofiles2_pieceGood_mono P X hθ₁B hs0 hX
  by_cases hBpos : 0 < cfgB P
  ·
    have hjLe : j ≤ d := by omega
    have hFpure : AffineFamily.IsPure (pieceCarrierFamily X j) (d - j) :=
      md_piece_pure P X θ₁ η 1 hX j hjLe
    have hTb_nonneg : 0 ≤ testDeg (cfgB P) X.width b :=
      md_testDeg_nonneg _ _ _ hB0
    have hTplus_nonneg : 0 ≤ testDeg (cfgB P) X.width (b + ξ / 4) :=
      md_testDeg_nonneg _ _ _ hB0
    have hTpre_nonneg : 0 ≤ testDeg (cfgB P) X.width (b - ξ + θ₁) :=
      md_testDeg_nonneg _ _ _ hB0
    have hKT_nonneg : 0 ≤ K * testDeg (cfgB P) X.width b := by
      apply mul_nonneg _ hTb_nonneg
      linarith
    let L' : ℕ := ⌈K * testDeg (cfgB P) X.width b⌉₊ + 1
    let D : ℕ := ⌊testDeg (cfgB P) X.width (b + ξ / 4)⌋₊
    have hL'pos : 1 ≤ L' := by dsimp [L']; omega
    have hTplus_ge_one : 1 ≤ testDeg (cfgB P) X.width (b + ξ / 4) := by
      have hexp : 1 ≤ Real.exp ((ξ / 4) * X.width) := by
        apply Real.one_le_exp_iff.mpr
        apply mul_nonneg _ hs0
        positivity
      have hshift := md_testDeg_shift (cfgB P) X.width b (b + ξ / 4)
      rw [show (b + ξ / 4 - b) = ξ / 4 by ring] at hshift
      rw [hshift]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) :=
          mul_le_mul hT hexp zero_le_one (le_trans zero_le_one hT)
    have hDpos : 1 ≤ D := by
      dsimp [D]
      apply Nat.le_floor
      simpa using hTplus_ge_one
    have hD_nonneg_real : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    have hL'ge : (⌈K * testDeg (cfgB P) X.width b⌉₊ : ℝ) ≤ (L' : ℝ) := by
      dsimp [L']
      exact_mod_cast Nat.le_succ _
    have hcut_le : ∀ i : Fin d, i.val < j →
        (X.path.cut i).totalDegree ≤ L' := by
      intro i hi
      have hdeg := hX.degree i
      have hti : X.path.time i + θ₁ ≤ b - ξ + θ₁ := by
        have hplate := (hb i).1 hi
        linarith
      have hTmono : testDeg (cfgB P) X.width (X.path.time i + θ₁) ≤
          testDeg (cfgB P) X.width (b - ξ + θ₁) :=
        md_testDeg_mono_of_nonneg _ _ _ _ hB0 hs0 hti
      have hTpre_le_Tb : testDeg (cfgB P) X.width (b - ξ + θ₁) ≤
          testDeg (cfgB P) X.width b := by
        apply md_testDeg_mono_of_nonneg _ _ _ _ hB0 hs0
        linarith
      have hreal : ((X.path.cut i).totalDegree : ℝ) ≤ K * testDeg (cfgB P) X.width b := by
        calc ((X.path.cut i).totalDegree : ℝ) ≤
              testDeg (cfgB P) X.width (X.path.time i + θ₁) := hdeg
          _ ≤ testDeg (cfgB P) X.width (b - ξ + θ₁) := hTmono
          _ ≤ testDeg (cfgB P) X.width b := hTpre_le_Tb
          _ ≤ K * testDeg (cfgB P) X.width b := by
              have hK1 : 1 ≤ K := hK
              exact le_mul_of_one_le_left hTb_nonneg hK1
      have hceil : ((X.path.cut i).totalDegree : ℝ) ≤ (⌈K * testDeg (cfgB P) X.width b⌉₊ : ℝ) :=
        le_trans hreal (Nat.le_ceil _)
      have hle_real : ((X.path.cut i).totalDegree : ℝ) ≤ (L' : ℝ) :=
        le_trans hceil hL'ge
      exact_mod_cast hle_real
    have hFlists : TrackA.FromAffineLists (pieceCarrierFamily X j) L' :=
      md_piece_from_lists X j L' hL'pos hcut_le
    have hFmem : ∀ Z ∈ pieceCarrierFamily X j,
        X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z := by
      intro Z hZ
      exact (mem_pieceCarrierFamily X j Z).mp hZ
    have hdegF_Q : (∑ Z ∈ pieceCarrierFamily X j, (Z.degree : ℝ)) ≤
        eScale (cfgB P) X.width X.path.time j * Real.exp ((ξ / 16) * X.width) :=
      (hbez P X η 1 hXB hs0 j hjLe (pieceCarrierFamily X j) hFmem).1
    let h : AffineVariety d → Poly d := fun Z =>
      if f Z ∈ Z.ideal then 1 else f Z
    have hh : ∀ V ∈ pieceCarrierFamily X j,
        (h V).totalDegree ≤ L' ∧ h V ∉ V.ideal := by
      intro V hV
      have hpureV := hFpure V hV
      have hirr : V.IsIrreducible := hpureV.1
      have hne : V.ideal ≠ ⊤ := hirr.ne_top
      dsimp only [h]
      by_cases hmem : f V ∈ V.ideal
      · rw [if_pos hmem]
        refine ⟨?_, ?_⟩
        · simpa using Nat.zero_le L'
        · intro h1mem
          have htop : V.ideal = ⊤ := Ideal.eq_top_iff_one V.ideal |>.mpr h1mem
          exact hne htop
      · rw [if_neg hmem]
        refine ⟨?_, hmem⟩
        have hreal : ((f V).totalDegree : ℝ) ≤ K * testDeg (cfgB P) X.width b :=
          hf V
        have hceil : ((f V).totalDegree : ℝ) ≤
            (⌈K * testDeg (cfgB P) X.width b⌉₊ : ℝ) :=
          le_trans hreal (Nat.le_ceil _)
        have hle_real : ((f V).totalDegree : ℝ) ≤ (L' : ℝ) :=
          le_trans hceil hL'ge
        exact_mod_cast hle_real
    have hExp16 : 2 * (C : ℝ) * (K + 2) ≤ Real.exp ((ξ / 16) * X.width) :=
      hsE X.width hsE'
    have hExpMono : Real.exp ((ξ / 16) * X.width) ≤ Real.exp ((ξ / 4) * X.width) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hs0
      linarith
    have hExp4 : 2 * (C : ℝ) * (K + 2) ≤ Real.exp ((ξ / 4) * X.width) :=
      le_trans hExp16 hExpMono
    have hCge1 : 1 ≤ (C : ℝ) := by exact_mod_cast hCpos
    have hK2ge1 : 1 ≤ (K + 2 : ℝ) := by linarith
    have hXge1 : 1 ≤ (C : ℝ) * (K + 2) :=
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (C : ℝ) * (K + 2) :=
          mul_le_mul hCge1 hK2ge1 zero_le_one (le_trans zero_le_one hCge1)
    have hExp4' : (C : ℝ) * (K + 2) + 1 ≤ Real.exp ((ξ / 4) * X.width) := by
      linarith
    have hTpos : 0 < testDeg (cfgB P) X.width b := lt_of_lt_of_le zero_lt_one hT
    have hL'le : (L' : ℝ) ≤ K * testDeg (cfgB P) X.width b + 2 := by
      have hceil_le : (⌈K * testDeg (cfgB P) X.width b⌉₊ : ℝ) ≤
          K * testDeg (cfgB P) X.width b + 1 :=
        md_ceil_le_add_one _ hKT_nonneg
      dsimp [L']
      push_cast
      linarith
    have hL'le2 : (L' : ℝ) ≤ (K + 2) * testDeg (cfgB P) X.width b := by
      have h2le : (2 : ℝ) ≤ 2 * testDeg (cfgB P) X.width b :=
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ 2 * testDeg (cfgB P) X.width b :=
            mul_le_mul_of_nonneg_left hT (by norm_num)
      calc (L' : ℝ) ≤ K * testDeg (cfgB P) X.width b + 2 := hL'le
        _ ≤ K * testDeg (cfgB P) X.width b + 2 * testDeg (cfgB P) X.width b := by
            gcongr
        _ = (K + 2) * testDeg (cfgB P) X.width b := by ring
    have hTplus_eq : testDeg (cfgB P) X.width (b + ξ / 4) =
        testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) := by
      have hshift := md_testDeg_shift (cfgB P) X.width b (b + ξ / 4)
      rw [show (b + ξ / 4 - b) = ξ / 4 by ring] at hshift
      exact hshift
    have hDge : testDeg (cfgB P) X.width (b + ξ / 4) - 1 ≤ (D : ℝ) :=
      md_floor_sub_one_le _ hTplus_nonneg
    have hCLD_real : (C : ℝ) * (L' : ℝ) ≤ (D : ℝ) := by
      calc (C : ℝ) * (L' : ℝ) ≤ (C : ℝ) * ((K + 2) * testDeg (cfgB P) X.width b) :=
            mul_le_mul_of_nonneg_left hL'le2 (le_of_lt hCposR)
        _ = ((C : ℝ) * (K + 2) + 1 - 1) * testDeg (cfgB P) X.width b := by ring
        _ ≤ ((Real.exp ((ξ / 4) * X.width)) - 1) * testDeg (cfgB P) X.width b := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hTpos)
            linarith
        _ = testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) -
            testDeg (cfgB P) X.width b := by ring
        _ ≤ testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) - 1 := by
            linarith [hT]
        _ = testDeg (cfgB P) X.width (b + ξ / 4) - 1 := by rw [hTplus_eq]
        _ ≤ (D : ℝ) := hDge
    have hCLD : C * max L' L' ≤ D := by
      rw [max_self]
      have hcast : ((C * L' : ℕ) : ℝ) ≤ ((D : ℕ) : ℝ) := by
        push_cast
        exact hCLD_real
      exact_mod_cast hcast
    obtain ⟨bad, g, hbad_sub, hbad_degQ, hgdeg_nat, hgne, hgzero, hgproper⟩ :=
      hpool (pieceCarrierFamily X j) (d - j) L' L' D hFpure hL'pos hFlists hL'pos hCLD h hh
    have hgdeg : (g.totalDegree : ℝ) ≤ testDeg (cfgB P) X.width (b + ξ / 4) := by
      have h1 : (g.totalDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hgdeg_nat
      have h2 : (D : ℝ) ≤ testDeg (cfgB P) X.width (b + ξ / 4) :=
        Nat.floor_le hTplus_nonneg
      exact le_trans h1 h2
    have hzero : ∀ x ∈ X.pts,
        (∃ Z ∈ X.path.localCarriers j (toC x),
          f Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (f Z) = 0) →
        MvPolynomial.eval (toC x) g = 0 := by
      intro x hx hcut
      obtain ⟨Z, hZmem, hZnot, hZzero⟩ := hcut
      have hZcar : X.path.IsCarrier j Z := hZmem.1
      have hZpt : toC x ∈ Z := hZmem.2
      have hZinF : Z ∈ pieceCarrierFamily X j :=
        (mem_pieceCarrierFamily X j Z).mpr ⟨hZcar, x, hx, hZpt⟩
      have hhZ : h Z = f Z := by
        dsimp only [h]
        rw [if_neg hZnot]
      have heval_h : MvPolynomial.eval (toC x) (h Z) = 0 := by
        rw [hhZ]
        exact hZzero
      exact hgzero Z hZinF (toC x) hZpt heval_h
    have hbad_deg : (AffineFamily.degree bad : ℝ) ≤
        eScale (cfgB P) X.width X.path.time j * Real.exp (-ξ / 8 * X.width) := by
      have hDposR : 0 < (D : ℝ) := by exact_mod_cast hDpos
      have hDneR : (D : ℝ) ≠ 0 := ne_of_gt hDposR
      have hej_nonneg : 0 ≤ eScale (cfgB P) X.width X.path.time j :=
        md_eScale_nonneg _ _ _ _ hB0
      have hbad_degR : (AffineFamily.degree bad : ℝ) ≤
          (C : ℝ) * ((AffineFamily.degree (pieceCarrierFamily X j) : ℚ) : ℝ) *
            (L' : ℝ) / (D : ℝ) := by
        have hQ := hbad_degQ
        have hcast : ((AffineFamily.degree bad : ℚ) : ℝ) ≤
            (((C : ℚ) * AffineFamily.degree (pieceCarrierFamily X j) *
              (L' : ℚ) / (D : ℚ) : ℚ) : ℝ) := by
          exact_mod_cast hQ
        simpa [push_cast] using hcast
      have hdegF_eq : ((AffineFamily.degree (pieceCarrierFamily X j) : ℚ) : ℝ) =
          ∑ Z ∈ pieceCarrierFamily X j, (Z.degree : ℝ) := by
        simp [AffineFamily.degree]
      rw [hdegF_eq] at hbad_degR
      have hdegF_le : ∑ Z ∈ pieceCarrierFamily X j, (Z.degree : ℝ) ≤
          eScale (cfgB P) X.width X.path.time j * Real.exp ((ξ / 16) * X.width) :=
        hdegF_Q
      have hCL'D_nonneg : 0 ≤ (C : ℝ) * (L' : ℝ) / (D : ℝ) := by
        positivity
      have hbad_le : (AffineFamily.degree bad : ℝ) ≤
          (C : ℝ) * (eScale (cfgB P) X.width X.path.time j *
            Real.exp ((ξ / 16) * X.width)) * (L' : ℝ) / (D : ℝ) := by
        calc (AffineFamily.degree bad : ℝ) ≤
                (C : ℝ) * (∑ Z ∈ pieceCarrierFamily X j, (Z.degree : ℝ)) *
                  (L' : ℝ) / (D : ℝ) := hbad_degR
          _ ≤ (C : ℝ) * (eScale (cfgB P) X.width X.path.time j *
                Real.exp ((ξ / 16) * X.width)) * (L' : ℝ) / (D : ℝ) := by
              gcongr
      have hfactor_nonneg : 0 ≤ eScale (cfgB P) X.width X.path.time j := hej_nonneg
      have hinner : (C : ℝ) * Real.exp ((ξ / 16) * X.width) * (L' : ℝ) / (D : ℝ) ≤
          Real.exp (-ξ / 8 * X.width) := by
        have hTb : 1 ≤ testDeg (cfgB P) X.width b := hT
        have hexp4_pos : 0 < Real.exp ((ξ / 4) * X.width) := Real.exp_pos _
        have hexp16_pos : 0 < Real.exp ((ξ / 16) * X.width) := Real.exp_pos _
        have hexp_neg_pos : 0 < Real.exp (-ξ / 8 * X.width) := Real.exp_pos _
        have hDge2 : testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) / 2 ≤
            (D : ℝ) := by
          have hge : testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) - 1 ≤
              (D : ℝ) := by
            calc testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) - 1 =
                    testDeg (cfgB P) X.width (b + ξ / 4) - 1 := by rw [← hTplus_eq]
              _ ≤ (D : ℝ) := hDge
          have h2le : (2 : ℝ) ≤ 2 * (C : ℝ) * (K + 2) := by linarith [hXge1]
          have h2exp : (2 : ℝ) ≤ Real.exp ((ξ / 4) * X.width) :=
            le_trans h2le hExp4
          have hprod_ge2 : 2 ≤ testDeg (cfgB P) X.width b *
              Real.exp ((ξ / 4) * X.width) := by
            calc (2 : ℝ) = 1 * 2 := by ring
              _ ≤ testDeg (cfgB P) X.width b * Real.exp ((ξ / 4) * X.width) := by
                apply mul_le_mul hTb h2exp (by norm_num) (le_trans zero_le_one hTb)
          linarith
        have hK2_nonneg : 0 ≤ (K + 2 : ℝ) := by linarith
        have hTb_exp_le : testDeg (cfgB P) X.width b *
            Real.exp ((ξ / 4) * X.width) ≤ 2 * (D : ℝ) := by
          linarith [hDge2]
        have hdiv : (L' : ℝ) / (D : ℝ) ≤
            2 * (K + 2) / Real.exp ((ξ / 4) * X.width) := by
          rw [div_le_iff₀ hDposR]
          have h1 : (L' : ℝ) ≤ (K + 2) * testDeg (cfgB P) X.width b := hL'le2
          have h2 : testDeg (cfgB P) X.width b ≤
              2 * (D : ℝ) / Real.exp ((ξ / 4) * X.width) := by
            rw [le_div_iff₀ hexp4_pos]
            linarith [hTb_exp_le]
          calc (L' : ℝ) ≤ (K + 2) * testDeg (cfgB P) X.width b := h1
            _ ≤ (K + 2) * (2 * (D : ℝ) / Real.exp ((ξ / 4) * X.width)) := by
                apply mul_le_mul_of_nonneg_left h2 hK2_nonneg
            _ = 2 * (K + 2) / Real.exp ((ξ / 4) * X.width) * (D : ℝ) := by
                ring
        have hCexp_nonneg : 0 ≤ (C : ℝ) * Real.exp ((ξ / 16) * X.width) := by
          positivity
        calc (C : ℝ) * Real.exp ((ξ / 16) * X.width) * (L' : ℝ) / (D : ℝ) =
                ((C : ℝ) * Real.exp ((ξ / 16) * X.width)) * ((L' : ℝ) / (D : ℝ)) := by
              ring
          _ ≤ ((C : ℝ) * Real.exp ((ξ / 16) * X.width)) *
                (2 * (K + 2) / Real.exp ((ξ / 4) * X.width)) := by
              apply mul_le_mul_of_nonneg_left hdiv hCexp_nonneg
          _ = 2 * (C : ℝ) * (K + 2) * Real.exp ((ξ / 16) * X.width) /
                Real.exp ((ξ / 4) * X.width) := by
              ring
          _ ≤ Real.exp (-ξ / 8 * X.width) := by
            have hexp_split : Real.exp ((ξ / 4) * X.width) =
                Real.exp ((ξ / 16) * X.width) * Real.exp ((3 * ξ / 16) * X.width) := by
              rw [← Real.exp_add]
              congr 1
              ring
            have hexp3_neg : Real.exp ((3 * ξ / 16) * X.width) *
                Real.exp (-ξ / 8 * X.width) =
                Real.exp ((ξ / 16) * X.width) := by
              rw [← Real.exp_add]
              congr 1
              ring
            have hexp4_pos' : 0 < Real.exp ((ξ / 4) * X.width) := hexp4_pos
            rw [div_le_iff₀ hexp4_pos']
            have hexp16_nonneg : 0 ≤ Real.exp ((ξ / 16) * X.width) :=
              le_of_lt hexp16_pos
            have hmul_le : 2 * (C : ℝ) * (K + 2) * Real.exp ((ξ / 16) * X.width) ≤
                Real.exp ((ξ / 16) * X.width) * Real.exp ((ξ / 16) * X.width) :=
              mul_le_mul_of_nonneg_right hExp16 hexp16_nonneg
            have hexp_eq : Real.exp (-ξ / 8 * X.width) * Real.exp ((ξ / 4) * X.width) =
                Real.exp ((ξ / 16) * X.width) * Real.exp ((ξ / 16) * X.width) := by
              have h1 : Real.exp (-ξ / 8 * X.width) * Real.exp ((ξ / 4) * X.width) =
                  Real.exp ((-ξ / 8 + ξ / 4) * X.width) := by
                rw [← Real.exp_add]
                congr 1
                ring
              have h2 : Real.exp ((ξ / 16) * X.width) * Real.exp ((ξ / 16) * X.width) =
                  Real.exp ((ξ / 8) * X.width) := by
                rw [← Real.exp_add]
                congr 1
                ring
              have harg : (-ξ / 8 + ξ / 4) * X.width = (ξ / 8) * X.width := by ring
              rw [h1, harg, ← h2]
            calc 2 * (C : ℝ) * (K + 2) * Real.exp ((ξ / 16) * X.width) ≤
                    Real.exp ((ξ / 16) * X.width) * Real.exp ((ξ / 16) * X.width) :=
                  hmul_le
              _ = Real.exp (-ξ / 8 * X.width) * Real.exp ((ξ / 4) * X.width) := by
                  rw [hexp_eq]
      calc (AffineFamily.degree bad : ℝ) ≤
              (C : ℝ) * (eScale (cfgB P) X.width X.path.time j *
                Real.exp ((ξ / 16) * X.width)) * (L' : ℝ) / (D : ℝ) := hbad_le
        _ = eScale (cfgB P) X.width X.path.time j *
                ((C : ℝ) * Real.exp ((ξ / 16) * X.width) * (L' : ℝ) / (D : ℝ)) := by
            ring
        _ ≤ eScale (cfgB P) X.width X.path.time j * Real.exp (-ξ / 8 * X.width) :=
            mul_le_mul_of_nonneg_left hinner hfactor_nonneg
    exact ⟨bad, g, hbad_sub, hbad_deg, hgdeg, hzero, hgproper⟩
  · have hBzero : cfgB P = 0 := le_antisymm (le_of_not_gt hBpos) hB0
    have hTzero : testDeg (cfgB P) X.width b = 0 := by
      unfold testDeg
      rw [hBzero]
      ring
    rw [hTzero] at hT
    norm_num at hT
set_option maxHeartbeats 1000000 in
theorem regularity_pool_degree_certificate (d : ℕ) (hd : 3 ≤ d) :
    ∀ ξ > 0, ∃ θ₁ > 0, ∃ ρ₀ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (pl : Finset (Piece d)) (s ρ η : ℝ) (t : Fin d → ℝ),
        ρ ≤ ρ₀ → PoolGood P θ₁ η 1 ρ pl s t → s₁ ≤ s → pl.Nonempty →
        ∀ j : ℕ, 0 < j → j < d → ∀ b : ℝ, OnPlateau t j ξ b →
          1 ≤ testDeg (cfgB P) s b →
          ∃ (bad : AffineFamily.Family d) (E : List (Poly d)) (g : Poly d),
            bad ⊆ poolCarrierFamily pl j ∧
            (∀ X ∈ pl, (AffineFamily.degree bad : ℝ) ≤
              eScale (cfgB P) s X.path.time j * Real.exp (-ξ / 8 * s)) ∧
            (∀ f ∈ E, f ∈ (AffineFamily.locus (poolCarrierFamily pl j)).ideal ∧
              (f.totalDegree : ℝ) ≤ testDeg (cfgB P) s (b - ξ / 2)) ∧
            (g.totalDegree : ℝ) ≤ testDeg (cfgB P) s (b - ξ / 2) ∧
            g ∈ Submodule.span ℂ (TrackA.jacobianMinors E j) ∧
            (∀ Z ∈ poolCarrierFamily pl j, Z ∉ bad → g ∉ Z.ideal) ∧
            (∀ y : Point d, MvPolynomial.eval y g ≠ 0 →
              ∀ Z ∈ poolCarrierFamily pl j, ∀ Z' ∈ poolCarrierFamily pl j,
                y ∈ Z → y ∈ Z' → Z = Z') ∧
            1 ≤ testDeg (cfgB P) s (b - ξ / 2) := by
  intro ξ hξ
  obtain ⟨C, hCpos, hreg⟩ := TrackA.poly_regularity d
  have hxi16 : 0 < ξ / 32 := by positivity
  obtain ⟨θB, hθB, hbez⟩ := prof_budget_bezout d hd (ξ / 32) hxi16
  have hdposR : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let θ₁ : ℝ := min θB (ξ / 32)
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁B : θ₁ ≤ θB := min_le_left _ _
  have hθ₁ξ : θ₁ ≤ ξ / 32 := min_le_right _ _
  let ρ₀ : ℝ := min (ξ / 8) (ξ / (32 * (d : ℝ)))
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hρ₀ξ : ρ₀ ≤ ξ / 8 := min_le_left _ _
  have hCposR : 0 < (C : ℝ) := by exact_mod_cast hCpos
  have hC1posR : 0 < ((C : ℝ) + 1) := by positivity
  have hCp : 0 < (100 * ((C : ℝ) + 2) ^ 2 + 100 : ℝ) := by positivity
  obtain ⟨sE, hsE⟩ := md_exp_ge (ξ / 32)
    (100 * ((C : ℝ) + 2) ^ 2 + 100) (by positivity) hCp
  let s₁ : ℝ := max sE 0
  refine ⟨θ₁, hθ₁, ρ₀, hρ₀, s₁, ?_⟩
  intro P pl s ρ η t hρ hpl hs hne j hj0 hj b hb hT
  have hs0 : 0 ≤ s := le_trans (le_max_right _ _) hs
  have hsE' : sE ≤ s := le_trans (le_max_left _ _) hs
  have hB0 : 0 ≤ cfgB P := md_cfgB_nonneg P
  by_cases hBpos : 0 < cfgB P
  · have hjLe : j ≤ d := by omega
    have hFpure : AffineFamily.IsPure (poolCarrierFamily pl j) (d - j) :=
      poolCarrierFamily_pure P pl θ₁ η 1 hpl.pieces j hjLe
    have hρ_nonneg : 0 ≤ ρ := by
      obtain ⟨X0, hX0⟩ := hne
      have hclose := hpl.close X0 hX0 ⟨0, by omega⟩
      have habs : 0 ≤ |(X0.path.time ⟨0, by omega⟩ - t ⟨0, by omega⟩)| :=
        abs_nonneg _
      exact le_trans habs hclose
    have hρ0_le : ρ ≤ ξ / 8 := le_trans hρ hρ₀ξ
    have hwidth_eq : ∀ X ∈ pl, X.width = s := hpl.width
    have hTb_nonneg : 0 ≤ testDeg (cfgB P) s b := md_testDeg_nonneg _ _ _ hB0
    have hTmid_nonneg : 0 ≤ testDeg (cfgB P) s (b - ξ / 2) :=
      md_testDeg_nonneg _ _ _ hB0
    have hTpre_nonneg : 0 ≤ testDeg (cfgB P) s (b - ξ + ρ + θ₁) :=
      md_testDeg_nonneg _ _ _ hB0
    let Tpre : ℝ := testDeg (cfgB P) s (b - ξ + ρ + θ₁)
    let Tmid : ℝ := testDeg (cfgB P) s (b - ξ / 2)
    let L0 : ℕ := ⌈Tpre⌉₊ + 1
    let D : ℕ := ⌊Tmid / ((C : ℝ) + 1)⌋₊
    have hL0pos : 1 ≤ L0 := by dsimp [L0]; omega
    have hTpre_ge_one : 1 ≤ Tpre := by
      obtain ⟨X0, hX0⟩ := hne
      have hX0good := hpl.pieces X0 hX0
      have hX0width : X0.width = s := hwidth_eq X0 hX0
      have hNpos : 0 < cfgN P := by
        by_contra hnot
        have hNzero : cfgN P = 0 := le_antisymm (le_of_not_gt hnot)
          (by unfold cfgN; positivity)
        have hBzero' : cfgB P = 0 := by
          have hcard0 : (P.card : ℝ) = 0 := by simpa [cfgN] using hNzero
          unfold cfgB
          rw [hcard0]
          apply Real.zero_rpow
          have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          exact div_ne_zero one_ne_zero hdne
        linarith
      have hX0size := hX0good.size
      rw [hX0width] at hX0size
      have hcard_posR : 0 < (X0.pts.card : ℝ) := lt_of_lt_of_le
        (mul_pos hNpos (Real.exp_pos _)) hX0size
      have hcard_pos : 0 < X0.pts.card := by exact_mod_cast hcard_posR
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hcard_pos
      have hcut_ge : 1 ≤ (X0.path.cut ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩).totalDegree :=
        dprofiles2_cut_degree_pos P X0 θ₁ η 1 hX0good ⟨x0, hx0⟩ ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩
      have hcut_real : (1 : ℝ) ≤ ((X0.path.cut ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩).totalDegree : ℝ) := by
        exact_mod_cast hcut_ge
      have hdeg_up : ((X0.path.cut ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩).totalDegree : ℝ) ≤
          testDeg (cfgB P) s (X0.path.time ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ + θ₁) := by
        have hdeg := hX0good.degree ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩
        rw [hX0width] at hdeg
        exact hdeg
      have ht_le : X0.path.time ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ + θ₁ ≤ b - ξ + ρ + θ₁ := by
        have ht_ref : t ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ + ξ ≤ b := (hb ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩).1 (Nat.sub_one_lt_of_le hj0 le_rfl)
        have hclose := hpl.close X0 hX0 ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩
        have hle : X0.path.time ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ - t ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ ≤ ρ :=
          le_trans (le_abs_self _) hclose
        linarith
      have hTmono : testDeg (cfgB P) s (X0.path.time ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ + θ₁) ≤ Tpre := by
        dsimp [Tpre]
        apply md_testDeg_mono_of_nonneg _ _ _ _ hB0 hs0 ht_le
      calc (1 : ℝ) ≤ ((X0.path.cut ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩).totalDegree : ℝ) := hcut_real
        _ ≤ testDeg (cfgB P) s (X0.path.time ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ + θ₁) := hdeg_up
        _ ≤ Tpre := hTmono
    have hTmid_ge_one : 1 ≤ Tmid := by
      have hle : b - ξ + ρ + θ₁ ≤ b - ξ / 2 := by
        have hρle : ρ ≤ ξ / 8 := hρ0_le
        have hθle : θ₁ ≤ ξ / 32 := hθ₁ξ
        linarith
      have hmono : Tpre ≤ Tmid := by
        dsimp [Tpre, Tmid]
        apply md_testDeg_mono_of_nonneg _ _ _ _ hB0 hs0 hle
      exact le_trans hTpre_ge_one hmono
    have hDpos : 1 ≤ D := by
      have hC1pos : 0 < (C : ℝ) + 1 := by positivity
      have hCoeff_ge : ξ / 32 ≤ ξ / 2 - ρ - θ₁ := by
        have hρle : ρ ≤ ξ / 8 := hρ0_le
        have hθle : θ₁ ≤ ξ / 32 := hθ₁ξ
        linarith
      have hCoeff_nonneg : 0 ≤ ξ / 2 - ρ - θ₁ := le_trans (by positivity) hCoeff_ge
      have hTmid_eq : Tmid = Tpre * Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
        dsimp [Tmid, Tpre]
        have hshift := md_testDeg_shift (cfgB P) s (b - ξ + ρ + θ₁) (b - ξ / 2)
        rw [show (b - ξ / 2 - (b - ξ + ρ + θ₁)) = ξ / 2 - ρ - θ₁ by ring] at hshift
        exact hshift
      have hExp_ge : Real.exp ((ξ / 32) * s) ≤ Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right hCoeff_ge hs0
      have hC'_le : (100 * ((C : ℝ) + 2) ^ 2 + 100 : ℝ) ≤
          Real.exp ((ξ / 32) * s) := hsE s hsE'
      have hC1_le_exp : (C : ℝ) + 1 ≤ Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
        calc (C : ℝ) + 1 ≤ 100 * ((C : ℝ) + 2) ^ 2 + 100 := by
              nlinarith [hCposR]
          _ ≤ Real.exp ((ξ / 32) * s) := hC'_le
          _ ≤ Real.exp ((ξ / 2 - ρ - θ₁) * s) := hExp_ge
      have hTmid_ge_exp : Real.exp ((ξ / 2 - ρ - θ₁) * s) ≤ Tmid := by
        rw [hTmid_eq]
        exact le_mul_of_one_le_left (Real.exp_nonneg _) hTpre_ge_one
      have hC1_le_Tmid : (C : ℝ) + 1 ≤ Tmid := le_trans hC1_le_exp hTmid_ge_exp
      dsimp [D]
      apply Nat.le_floor
      rw [le_div_iff₀ hC1pos]
      simpa using hC1_le_Tmid
    have hLfun : ∀ X ∈ pl, 1 ≤ L0 := fun X _ => hL0pos
    have hcut_le : ∀ X ∈ pl, ∀ i : Fin d, i.val < j → (X.path.cut i).totalDegree ≤ L0 := by
      intro X hX i hi
      have hXgood := hpl.pieces X hX
      have hXwidth : X.width = s := hwidth_eq X hX
      have hdeg := hXgood.degree i
      rw [hXwidth] at hdeg
      have ht_ref : t i + ξ ≤ b := (hb i).1 hi
      have hclose := hpl.close X hX i
      have hXle : X.path.time i ≤ t i + ρ := by
        have habs := abs_le.mp hclose
        linarith
      have ht_le : X.path.time i + θ₁ ≤ b - ξ + ρ + θ₁ := by linarith
      have hTmono : testDeg (cfgB P) s (X.path.time i + θ₁) ≤ Tpre := by
        dsimp [Tpre]
        apply md_testDeg_mono_of_nonneg _ _ _ _ hB0 hs0 ht_le
      have hreal : ((X.path.cut i).totalDegree : ℝ) ≤ Tpre :=
        le_trans hdeg hTmono
      have hceil : ((X.path.cut i).totalDegree : ℝ) ≤ (⌈Tpre⌉₊ : ℝ) :=
        le_trans hreal (Nat.le_ceil _)
      have hL0ge : (⌈Tpre⌉₊ : ℝ) ≤ (L0 : ℝ) := by
        dsimp [L0]
        exact_mod_cast Nat.le_succ _
      have hle_real : ((X.path.cut i).totalDegree : ℝ) ≤ (L0 : ℝ) :=
        le_trans hceil hL0ge
      exact_mod_cast hle_real
    have hFlists : TrackA.FromAffineLists (poolCarrierFamily pl j) (∑ X ∈ pl, L0) := by
      apply poolCarrierFamily_from_lists pl j (fun _ => L0) _ _
      · intro X hX
        exact hLfun X hX
      · intro X hX i hi
        exact hcut_le X hX i hi
    have hCLD : C * (∑ X ∈ pl, L0) ≤ D := by
      have hC1pos : 0 < (C : ℝ) + 1 := by positivity
      have hC1posNat : 0 < C + 1 := by omega
      have hcard_le : (pl.card : ℝ) ≤ Real.exp (θ₁ * s) := hpl.count
      have hL0_le : (L0 : ℝ) ≤ Tpre + 2 := by
        have hceil_le : (⌈Tpre⌉₊ : ℝ) ≤ Tpre + 1 :=
          md_ceil_le_add_one _ hTpre_nonneg
        dsimp [L0]
        push_cast
        linarith
      have hL0_le3 : (L0 : ℝ) ≤ 3 * Tpre := by
        linarith [hTpre_ge_one]
      have hsum_eq : ((∑ X ∈ pl, L0 : ℕ) : ℝ) = (pl.card : ℝ) * (L0 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hTpre_eq : Tpre = Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s) := by
        dsimp [Tpre, Tmid]
        have hshift := md_testDeg_shift (cfgB P) s (b - ξ / 2) (b - ξ + ρ + θ₁)
        rw [show (b - ξ + ρ + θ₁ - (b - ξ / 2)) = ρ + θ₁ - ξ / 2 by ring] at hshift
        exact hshift
      have hGap1 : ξ / 32 ≤ ξ / 2 - ρ - θ₁ := by
        have hρle : ρ ≤ ξ / 8 := hρ0_le
        have hθle : θ₁ ≤ ξ / 32 := hθ₁ξ
        linarith
      have hGap2 : ξ / 32 ≤ ξ / 2 - ρ - 2 * θ₁ := by
        have hρle : ρ ≤ ξ / 8 := hρ0_le
        have hθle : θ₁ ≤ ξ / 32 := hθ₁ξ
        linarith
      have hExp32 : (100 * ((C : ℝ) + 2) ^ 2 + 100 : ℝ) ≤
          Real.exp ((ξ / 32) * s) := hsE s hsE'
      have hExp_gap1 : Real.exp ((ξ / 32) * s) ≤
          Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right hGap1 hs0
      have hExp_gap2 : Real.exp ((ξ / 32) * s) ≤
          Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right hGap2 hs0
      have hC_nonneg : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
      have h2C1_le : 2 * ((C : ℝ) + 1) ≤
          100 * ((C : ℝ) + 2) ^ 2 + 100 :=
        md_const_2C1_le _ hC_nonneg
      have h6CC1_le : 6 * (C : ℝ) * ((C : ℝ) + 1) ≤
          100 * ((C : ℝ) + 2) ^ 2 + 100 :=
        md_const_le_large3 _ hC_nonneg
      have hTmid_pos : 0 < Tmid := lt_of_lt_of_le zero_lt_one hTmid_ge_one
      have hTmid_nonneg' : 0 ≤ Tmid := le_of_lt hTmid_pos
      have h2C1_le_Tmid : 2 * ((C : ℝ) + 1) ≤ Tmid := by
        calc 2 * ((C : ℝ) + 1) ≤ 100 * ((C : ℝ) + 2) ^ 2 + 100 := h2C1_le
          _ ≤ Real.exp ((ξ / 32) * s) := hExp32
          _ ≤ Real.exp ((ξ / 2 - ρ - θ₁) * s) := hExp_gap1
          _ ≤ Tmid := by
            calc Real.exp ((ξ / 2 - ρ - θ₁) * s) =
                    1 * Real.exp ((ξ / 2 - ρ - θ₁) * s) := by ring
              _ ≤ Tpre * Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
                  apply mul_le_mul_of_nonneg_right hTpre_ge_one (Real.exp_nonneg _)
              _ = Tmid := by
                have hexp_inv : Tpre * Real.exp ((ξ / 2 - ρ - θ₁) * s) = Tmid := by
                  rw [hTpre_eq]
                  have hadd : (ρ + θ₁ - ξ / 2) * s + (ξ / 2 - ρ - θ₁) * s = 0 := by
                    ring
                  calc Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                          Real.exp ((ξ / 2 - ρ - θ₁) * s) =
                          Tmid * (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                            Real.exp ((ξ / 2 - ρ - θ₁) * s)) := by ring
                    _ = Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s +
                            (ξ / 2 - ρ - θ₁) * s) := by rw [← Real.exp_add]
                    _ = Tmid * Real.exp (0 : ℝ) := by rw [hadd]
                    _ = Tmid := by rw [Real.exp_zero, mul_one]
                exact hexp_inv
      have hprod_le : (C : ℝ) * ((pl.card : ℝ) * (L0 : ℝ)) ≤
          Tmid / (2 * ((C : ℝ) + 1)) := by
        have hexp_a_pos : 0 < Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) := Real.exp_pos _
        have h6CC1_le_exp : 6 * (C : ℝ) * ((C : ℝ) + 1) ≤
            Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) :=
          le_trans (le_trans h6CC1_le hExp32) hExp_gap2
        have hcardL0_le : (pl.card : ℝ) * (L0 : ℝ) ≤
            3 * Tmid * Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s) := by
          calc (pl.card : ℝ) * (L0 : ℝ) ≤
                  Real.exp (θ₁ * s) * (3 * Tpre) := by
                apply mul_le_mul hcard_le hL0_le3 (by positivity) (by positivity)
            _ = 3 * (Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s)) *
                  Real.exp (θ₁ * s) := by
                rw [← hTpre_eq]
                ring
            _ = 3 * Tmid * Real.exp ((ρ + 2 * θ₁ - ξ / 2) * s) := by
              have hexp_add : Real.exp ((ρ + θ₁ - ξ / 2) * s) * Real.exp (θ₁ * s) =
                  Real.exp ((ρ + 2 * θ₁ - ξ / 2) * s) := by
                rw [← Real.exp_add]
                congr 1
                ring
              calc 3 * (Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s)) * Real.exp (θ₁ * s) =
                      3 * Tmid * (Real.exp ((ρ + θ₁ - ξ / 2) * s) * Real.exp (θ₁ * s)) := by
                    ring
                _ = 3 * Tmid * Real.exp ((ρ + 2 * θ₁ - ξ / 2) * s) := by
                    rw [hexp_add]
            _ = 3 * Tmid * Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s) := by
              have harg : (ρ + 2 * θ₁ - ξ / 2) * s = -(ξ / 2 - ρ - 2 * θ₁) * s := by
                ring
              rw [harg]
        have hTmid_ne : Tmid ≠ 0 := ne_of_gt hTmid_pos
        have hC1_ne : (2 : ℝ) * ((C : ℝ) + 1) ≠ 0 := by positivity
        rw [div_eq_mul_inv]
        have h1 : (C : ℝ) * ((pl.card : ℝ) * (L0 : ℝ)) ≤
            (C : ℝ) * (3 * Tmid * Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s)) :=
          mul_le_mul_of_nonneg_left hcardL0_le (le_of_lt hCposR)
        have hexp_neg : Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s) =
            (Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s))⁻¹ := by
          have harg : (-(ξ / 2 - ρ - 2 * θ₁)) * s = -(((ξ / 2 - ρ - 2 * θ₁) * s)) := by
            ring
          rw [harg, Real.exp_neg]
        rw [hexp_neg] at h1
        have h2 : (C : ℝ) * (3 * Tmid * (Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s))⁻¹) =
            Tmid * ((3 * (C : ℝ)) / Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s)) := by
          rw [div_eq_mul_inv]
          ring
        have h3 : Tmid * ((2 : ℝ) * ((C : ℝ) + 1))⁻¹ =
            Tmid / (2 * ((C : ℝ) + 1)) := by
          rw [div_eq_mul_inv]
        have hdiv_le : (3 * (C : ℝ)) / Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) ≤
            1 / (2 * ((C : ℝ) + 1)) := by
          rw [div_le_iff₀ hexp_a_pos]
          have hC1pos2 : 0 < (2 : ℝ) * ((C : ℝ) + 1) := by positivity
          have heq : (1 / (2 * ((C : ℝ) + 1))) * Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) =
              Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) / (2 * ((C : ℝ) + 1)) := by
            ring
          rw [heq]
          rw [le_div_iff₀ hC1pos2]
          calc (3 : ℝ) * (C : ℝ) * (2 * ((C : ℝ) + 1)) = 6 * (C : ℝ) * ((C : ℝ) + 1) := by
                ring
            _ ≤ Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s) := h6CC1_le_exp
        have hexp_neg_eq : Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s) =
            (Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s))⁻¹ := by
          have harg2 : (-(ξ / 2 - ρ - 2 * θ₁)) * s = -(((ξ / 2 - ρ - 2 * θ₁) * s)) := by
            ring
          rw [harg2, Real.exp_neg]
        have h1 : (C : ℝ) * ((pl.card : ℝ) * (L0 : ℝ)) ≤
            (C : ℝ) * (3 * Tmid * Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s)) :=
          mul_le_mul_of_nonneg_left hcardL0_le (Nat.cast_nonneg _)
        have h2 : (C : ℝ) * (3 * Tmid * Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s)) =
            Tmid * ((3 * (C : ℝ)) / Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s)) := by
          rw [hexp_neg_eq, div_eq_mul_inv]
          ring
        have h3 : Tmid / (2 * ((C : ℝ) + 1)) =
            Tmid * (1 / (2 * ((C : ℝ) + 1))) := by
          rw [div_eq_mul_inv]
          ring
        calc (C : ℝ) * ((pl.card : ℝ) * (L0 : ℝ)) ≤
                (C : ℝ) * (3 * Tmid * Real.exp (-(ξ / 2 - ρ - 2 * θ₁) * s)) := h1
          _ = Tmid * ((3 * (C : ℝ)) / Real.exp ((ξ / 2 - ρ - 2 * θ₁) * s)) := h2
          _ ≤ Tmid * (1 / (2 * ((C : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hTmid_pos)
          _ = Tmid / (2 * ((C : ℝ) + 1)) := by rw [← h3]
      have hCLD_real : (C : ℝ) * (((∑ X ∈ pl, L0 : ℕ) : ℝ)) ≤ (D : ℝ) := by
        have hC1pos2 : 0 < (2 : ℝ) * ((C : ℝ) + 1) := by positivity
        have hDge' : Tmid / ((C : ℝ) + 1) - 1 ≤ (D : ℝ) := by
          have hnonneg : 0 ≤ Tmid / ((C : ℝ) + 1) := by positivity
          have hfloor := md_floor_sub_one_le (Tmid / ((C : ℝ) + 1)) hnonneg
          simpa [D] using hfloor
        have hmid_le : Tmid / (2 * ((C : ℝ) + 1)) ≤ Tmid / ((C : ℝ) + 1) - 1 := by
          have h1le : 1 ≤ Tmid / (2 * ((C : ℝ) + 1)) := by
            rw [le_div_iff₀ hC1pos2]
            simpa using h2C1_le_Tmid
          have hC1ne : ((C : ℝ) + 1) ≠ 0 := ne_of_gt hC1pos
          have hC1pos2ne : (2 : ℝ) * ((C : ℝ) + 1) ≠ 0 := ne_of_gt hC1pos2
          have heq : Tmid / ((C : ℝ) + 1) - 1 =
              Tmid / (2 * ((C : ℝ) + 1)) + (Tmid / (2 * ((C : ℝ) + 1)) - 1) := by
            field_simp
            ring
          have hsplit : Tmid / ((C : ℝ) + 1) =
              Tmid / (2 * ((C : ℝ) + 1)) + Tmid / (2 * ((C : ℝ) + 1)) := by
            field_simp
            ring
          linarith [h1le]
        calc (C : ℝ) * (((∑ X ∈ pl, L0 : ℕ) : ℝ)) =
                (C : ℝ) * ((pl.card : ℝ) * (L0 : ℝ)) := by rw [hsum_eq]
          _ ≤ Tmid / (2 * ((C : ℝ) + 1)) := hprod_le
          _ ≤ Tmid / ((C : ℝ) + 1) - 1 := hmid_le
          _ ≤ (D : ℝ) := hDge'
      have hcast : ((C * (∑ X ∈ pl, L0) : ℕ) : ℝ) ≤ ((D : ℕ) : ℝ) := by
        push_cast
        simpa [hsum_eq] using hCLD_real
      exact_mod_cast hcast
    obtain ⟨bad, E, g, hbad_sub, hbad_degQ, hEdeg, hgdeg_nat, hgspan, hgproper, hgunique⟩ :=
      hreg (poolCarrierFamily pl j) (d - j) (∑ X ∈ pl, L0) D
        (by omega) hFpure (by
          obtain ⟨X0, hX0⟩ := hne
          have hsub : {X0} ⊆ pl := Finset.singleton_subset_iff.mpr hX0
          have hle : ∑ X ∈ ({X0} : Finset (Piece d)), L0 ≤ ∑ X ∈ pl, L0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          have heq : ∑ X ∈ ({X0} : Finset (Piece d)), L0 = L0 := by simp
          linarith [hL0pos]) hFlists hCLD
    have hbad_perX : ∀ X ∈ pl, (AffineFamily.degree bad : ℝ) ≤
        eScale (cfgB P) s X.path.time j * Real.exp (-ξ / 8 * s) := by
      intro X0 hX0
      have hpure_each : ∀ X ∈ pl, AffineFamily.IsPure (pieceCarrierFamily X j) (d - j) := by
        intro X hX
        exact md_piece_pure P X θ₁ η 1 (hpl.pieces X hX) j hjLe
      have hdeg_pool_le : (AffineFamily.degree (poolCarrierFamily pl j) : ℝ) ≤
          ∑ X ∈ pl, ((AffineFamily.degree (pieceCarrierFamily X j) : ℚ) : ℝ) := by
        have hbi : poolCarrierFamily pl j = pl.biUnion (fun X => pieceCarrierFamily X j) := by
          simp [poolCarrierFamily]
        have hQ : AffineFamily.degree (poolCarrierFamily pl j) ≤
            ∑ X ∈ pl, AffineFamily.degree (pieceCarrierFamily X j) := by
          rw [hbi]
          exact TrackA.pooling_degree_biUnion pl _ (d - j) (fun X hX => hpure_each X hX)
        have hcast : ((AffineFamily.degree (poolCarrierFamily pl j) : ℚ) : ℝ) ≤
            ((∑ X ∈ pl, AffineFamily.degree (pieceCarrierFamily X j) : ℚ) : ℝ) := by
          exact_mod_cast hQ
        simpa using hcast
      have hdeg_piece_le : ∀ X ∈ pl, ((AffineFamily.degree (pieceCarrierFamily X j) : ℚ) : ℝ) ≤
          eScale (cfgB P) s X.path.time j * Real.exp ((ξ / 32) * s) := by
        intro X hX
        have hXwidth0 : 0 ≤ X.width := by
          rw [hwidth_eq X hX]
          exact hs0
        have hXgoodB : PieceGood P θB η 1 X :=
          dprofiles2_pieceGood_mono P X hθ₁B hXwidth0 (hpl.pieces X hX)
        have hFmemX : ∀ Z ∈ pieceCarrierFamily X j,
            X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z := by
          intro Z hZ
          exact (mem_pieceCarrierFamily X j Z).mp hZ
        have hbezX := (hbez P X η 1 hXgoodB hXwidth0 j hjLe _ hFmemX).1
        rw [hwidth_eq X hX] at hbezX
        have heq : ((AffineFamily.degree (pieceCarrierFamily X j) : ℚ) : ℝ) =
            ∑ Z ∈ pieceCarrierFamily X j, (Z.degree : ℝ) := by
          simp [AffineFamily.degree]
        rw [heq]
        exact hbezX
      have hescale_close : ∀ X ∈ pl,
          eScale (cfgB P) s X.path.time j ≤
            eScale (cfgB P) s X0.path.time j * Real.exp (2 * (d : ℝ) * ρ * s) := by
        intro X hX
        have hcardS : (Finset.univ.filter (fun i : Fin d => i.val < j)).card = j := by
          have hcard_ge : (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card =
              d - j := RankCore.card_after j hjLe
          have hcard_univ : (Finset.univ : Finset (Fin d)).card = d := by
            simp [Finset.card_univ, Fintype.card_fin]
          have hdisj : Disjoint (Finset.univ.filter (fun i : Fin d => i.val < j))
              (Finset.univ.filter (fun i : Fin d => j ≤ i.val)) := by
            apply Finset.disjoint_filter.mpr
            intro i _ hlt hle
            omega
          have hunion : Finset.univ.filter (fun i : Fin d => i.val < j) ∪
              Finset.univ.filter (fun i : Fin d => j ≤ i.val) = Finset.univ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro _; trivial
            · intro _; exact lt_or_ge _ _
          have hcard_add := Finset.card_union_of_disjoint hdisj
          rw [hunion, hcard_univ, hcard_ge] at hcard_add
          omega
        have hXX0_le : ∀ i : Fin d, i.val < j →
            X.path.time i ≤ X0.path.time i + 2 * ρ := by
          intro i hi
          have htX : X.path.time i ≤ t i + ρ := by
            have hclose := hpl.close X hX i
            have habs := abs_le.mp hclose
            linarith
          have htX0 : t i - ρ ≤ X0.path.time i := by
            have hclose0 := hpl.close X0 hX0 i
            have habs0 := abs_le.mp hclose0
            linarith
          linarith
        have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
            X.path.time i ≤
            (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
              2 * ρ * (j : ℝ) := by
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X.path.time i ≤
                  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
                    (X0.path.time i + 2 * ρ) := by
                apply Finset.sum_le_sum
                intro i hi
                have hi' : i.val < j := Finset.mem_filter.mp hi |>.2
                exact hXX0_le i hi'
            _ = (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
                  2 * ρ * (j : ℝ) := by
                rw [Finset.sum_add_distrib]
                congr 1
                rw [Finset.sum_const, hcardS]
                ring
        have hj_le_d : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hjLe
        have hρ_nonneg' : 0 ≤ ρ := hρ_nonneg
        have h2ρj_le : 2 * ρ * (j : ℝ) ≤ 2 * (d : ℝ) * ρ := by
          have h2ρ_nonneg : 0 ≤ 2 * ρ := by positivity
          calc 2 * ρ * (j : ℝ) = (2 * ρ) * (j : ℝ) := by ring
            _ ≤ (2 * ρ) * (d : ℝ) :=
              mul_le_mul_of_nonneg_left hj_le_d h2ρ_nonneg
            _ = 2 * (d : ℝ) * ρ := by ring
        have hsum_le2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
            X.path.time i ≤
            (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
              2 * (d : ℝ) * ρ := by
          linarith [hsum_le, h2ρj_le]
        have heScale_eq_X : eScale (cfgB P) s X.path.time j =
            (cfgB P ^ j) * Real.exp ((∑ i ∈ Finset.univ.filter
              (fun i : Fin d => i.val < j), X.path.time i) * s) := by
          dsimp [eScale, cutScale, testDeg]
          rw [Finset.prod_mul_distrib]
          congr 1
          · rw [Finset.prod_const, hcardS]
          · rw [← Real.exp_sum]
            congr 1
            rw [Finset.sum_mul]
        have heScale_eq_X0 : eScale (cfgB P) s X0.path.time j =
            (cfgB P ^ j) * Real.exp ((∑ i ∈ Finset.univ.filter
              (fun i : Fin d => i.val < j), X0.path.time i) * s) := by
          dsimp [eScale, cutScale, testDeg]
          rw [Finset.prod_mul_distrib]
          congr 1
          · rw [Finset.prod_const, hcardS]
          · rw [← Real.exp_sum]
            congr 1
            rw [Finset.sum_mul]
        have hBpow_nonneg : 0 ≤ (cfgB P ^ j : ℝ) := pow_nonneg hB0 _
        have hexp_sum_le : Real.exp ((∑ i ∈ Finset.univ.filter
              (fun i : Fin d => i.val < j), X.path.time i) * s) ≤
            Real.exp (((∑ i ∈ Finset.univ.filter
              (fun i : Fin d => i.val < j), X0.path.time i) + 2 * (d : ℝ) * ρ) * s) := by
          apply Real.exp_le_exp.mpr
          have hsum_le_X0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
              X.path.time i ≤
              (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
                2 * (d : ℝ) * ρ := by
            have hXX0_le : ∀ i : Fin d, i.val < j →
                X.path.time i ≤ X0.path.time i + 2 * ρ := by
              intro i hi
              have htX : X.path.time i ≤ t i + ρ := by
                have hclose := hpl.close X hX i
                have habs := abs_le.mp hclose
                linarith
              have htX0 : t i - ρ ≤ X0.path.time i := by
                have hclose0 := hpl.close X0 hX0 i
                have habs0 := abs_le.mp hclose0
                linarith
              linarith
            have hsum_le_2ρj : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
                X.path.time i ≤
                (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
                  2 * ρ * (j : ℝ) := by
              calc ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X.path.time i ≤
                      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
                        (X0.path.time i + 2 * ρ) := by
                    apply Finset.sum_le_sum
                    intro i hi
                    have hi' : i.val < j := Finset.mem_filter.mp hi |>.2
                    exact hXX0_le i hi'
                _ = (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
                      2 * ρ * (j : ℝ) := by
                    rw [Finset.sum_add_distrib]
                    congr 1
                    rw [Finset.sum_const, hcardS]
                    ring
            have hj_le_d : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hjLe
            have h2ρj_le : 2 * ρ * (j : ℝ) ≤ 2 * (d : ℝ) * ρ := by
              have h2ρ_nonneg : 0 ≤ 2 * ρ := by positivity
              calc 2 * ρ * (j : ℝ) = (2 * ρ) * (j : ℝ) := by ring
                _ ≤ (2 * ρ) * (d : ℝ) :=
                  mul_le_mul_of_nonneg_left hj_le_d h2ρ_nonneg
                _ = 2 * (d : ℝ) * ρ := by ring
            linarith [hsum_le_2ρj, h2ρj_le]
          calc (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X.path.time i) * s ≤
                  ((∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
                    2 * (d : ℝ) * ρ) * s := by
                apply mul_le_mul_of_nonneg_right hsum_le_X0 hs0
            _ = ((∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), X0.path.time i) +
                  2 * (d : ℝ) * ρ) * s := by ring
        have hexp_add2 : Real.exp (((∑ i ∈ Finset.univ.filter
              (fun i : Fin d => i.val < j), X0.path.time i) + 2 * (d : ℝ) * ρ) * s) =
            Real.exp ((∑ i ∈ Finset.univ.filter
              (fun i : Fin d => i.val < j), X0.path.time i) * s) *
              Real.exp (2 * (d : ℝ) * ρ * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hBpow_nonneg2 : 0 ≤ (cfgB P ^ j : ℝ) := pow_nonneg hB0 _
        calc eScale (cfgB P) s X.path.time j
              = (cfgB P ^ j) * Real.exp ((∑ i ∈ Finset.univ.filter
                (fun i : Fin d => i.val < j), X.path.time i) * s) := heScale_eq_X
            _ ≤ (cfgB P ^ j) * Real.exp (((∑ i ∈ Finset.univ.filter
                (fun i : Fin d => i.val < j), X0.path.time i) + 2 * (d : ℝ) * ρ) * s) := by
              apply mul_le_mul_of_nonneg_left hexp_sum_le hBpow_nonneg2
            _ = (cfgB P ^ j) * (Real.exp ((∑ i ∈ Finset.univ.filter
                (fun i : Fin d => i.val < j), X0.path.time i) * s) *
                Real.exp (2 * (d : ℝ) * ρ * s)) := by
              rw [hexp_add2]
            _ = ((cfgB P ^ j) * Real.exp ((∑ i ∈ Finset.univ.filter
                (fun i : Fin d => i.val < j), X0.path.time i) * s)) *
                Real.exp (2 * (d : ℝ) * ρ * s) := by
              ring
            _ = eScale (cfgB P) s X0.path.time j * Real.exp (2 * (d : ℝ) * ρ * s) := by
              rw [← heScale_eq_X0]
      have hDposR : 0 < (D : ℝ) := by exact_mod_cast hDpos
      have hCnonneg : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
      have hTmid_pos : 0 < Tmid := lt_of_lt_of_le zero_lt_one hTmid_ge_one
      have hTpre_pos : 0 < Tpre := lt_of_lt_of_le zero_lt_one hTpre_ge_one
      have heX0_nonneg : 0 ≤ eScale (cfgB P) s X0.path.time j :=
        md_eScale_nonneg _ _ _ _ hB0
      have hbad_degR : (AffineFamily.degree bad : ℝ) ≤
          (C : ℝ) * (((AffineFamily.degree (poolCarrierFamily pl j) : ℚ)) : ℝ) *
            ((((∑ X ∈ pl, L0 : ℕ)) : ℝ)) / (D : ℝ) := by
        have hQ := hbad_degQ
        have hcast : ((AffineFamily.degree bad : ℚ) : ℝ) ≤
            (((((C : ℚ) * AffineFamily.degree (poolCarrierFamily pl j) *
              ((∑ X ∈ pl, L0 : ℕ) : ℚ) / (D : ℚ) : ℚ))) : ℝ) := by
          exact_mod_cast hQ
        simpa [push_cast] using hcast
      have hE32_pos : 0 < Real.exp ((ξ / 32) * s) := Real.exp_pos _
      have hE2d_pos : 0 < Real.exp (2 * (d : ℝ) * ρ * s) := Real.exp_pos _
      have hpiece_unif : ∀ X ∈ pl, ((((AffineFamily.degree (pieceCarrierFamily X j) : ℚ))) : ℝ) ≤
          eScale (cfgB P) s X0.path.time j * Real.exp (2 * (d : ℝ) * ρ * s) *
            Real.exp ((ξ / 32) * s) := by
        intro X hX
        calc ((((AffineFamily.degree (pieceCarrierFamily X j) : ℚ))) : ℝ)
              ≤ eScale (cfgB P) s X.path.time j * Real.exp ((ξ / 32) * s) :=
              hdeg_piece_le X hX
          _ ≤ (eScale (cfgB P) s X0.path.time j * Real.exp (2 * (d : ℝ) * ρ * s)) *
              Real.exp ((ξ / 32) * s) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hE32_pos)
              exact hescale_close X hX
          _ = eScale (cfgB P) s X0.path.time j * Real.exp (2 * (d : ℝ) * ρ * s) *
              Real.exp ((ξ / 32) * s) := by ring
      have hpool_le : ((((AffineFamily.degree (poolCarrierFamily pl j) : ℚ))) : ℝ) ≤
          (pl.card : ℝ) * (eScale (cfgB P) s X0.path.time j *
            Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by
        calc ((((AffineFamily.degree (poolCarrierFamily pl j) : ℚ))) : ℝ)
              ≤ ∑ X ∈ pl, ((((AffineFamily.degree (pieceCarrierFamily X j) : ℚ))) : ℝ) :=
              hdeg_pool_le
          _ ≤ ∑ X ∈ pl, (eScale (cfgB P) s X0.path.time j *
              Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by
              apply Finset.sum_le_sum
              intro X hX
              exact hpiece_unif X hX
          _ = (pl.card : ℝ) * (eScale (cfgB P) s X0.path.time j *
              Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (pl.card : ℝ) ≤ Real.exp (θ₁ * s) := hpl.count
      have hcard_nonneg : 0 ≤ (pl.card : ℝ) := Nat.cast_nonneg _
      have hL0_le3 : (L0 : ℝ) ≤ 3 * Tpre := by
        have hceil_le : (⌈Tpre⌉₊ : ℝ) ≤ Tpre + 1 :=
          md_ceil_le_add_one _ (le_of_lt hTpre_pos)
        have hL0_eq : (L0 : ℝ) = (⌈Tpre⌉₊ : ℝ) + 1 := by
          dsimp [L0]
          push_cast
          ring
        linarith [hTpre_ge_one]
      have hsum_eq : ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) = (pl.card : ℝ) * (L0 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hTpre_eq : Tpre = Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s) := by
        dsimp [Tpre, Tmid]
        have hshift := md_testDeg_shift (cfgB P) s (b - ξ / 2) (b - ξ + ρ + θ₁)
        rw [show (b - ξ + ρ + θ₁ - (b - ξ / 2)) = ρ + θ₁ - ξ / 2 by ring] at hshift
        exact hshift
      have hTmid_eq : Tmid = Tpre * Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
        dsimp [Tmid, Tpre]
        have hshift := md_testDeg_shift (cfgB P) s (b - ξ + ρ + θ₁) (b - ξ / 2)
        rw [show (b - ξ / 2 - (b - ξ + ρ + θ₁)) = ξ / 2 - ρ - θ₁ by ring] at hshift
        exact hshift
      have hExp32 : (100 * ((C : ℝ) + 2) ^ 2 + 100 : ℝ) ≤ Real.exp ((ξ / 32) * s) :=
        hsE s hsE'
      have h6CC1_le : 6 * (C : ℝ) * ((C : ℝ) + 1) ≤
          100 * ((C : ℝ) + 2) ^ 2 + 100 :=
        md_const_le_large3 _ hCnonneg
      have h2C1_le : 2 * ((C : ℝ) + 1) ≤ 100 * ((C : ℝ) + 2) ^ 2 + 100 :=
        md_const_2C1_le _ hCnonneg
      have hρ8 : ρ ≤ ξ / 8 := hρ0_le
      have hθ32 : θ₁ ≤ ξ / 32 := hθ₁ξ
      have hρd : ρ ≤ ξ / (32 * (d : ℝ)) := le_trans hρ (min_le_right _ _)
      have h2dρ_le : 2 * (d : ℝ) * ρ ≤ ξ / 16 := by
        have hdpos : 0 < (d : ℝ) := hdposR
        have h1 : (d : ℝ) * ρ ≤ ξ / 32 := by
          calc (d : ℝ) * ρ = ρ * (d : ℝ) := by ring
            _ ≤ (ξ / (32 * (d : ℝ))) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right hρd (le_of_lt hdpos)
            _ = ξ / 32 := by
              field_simp
        linarith
      have hGap1 : ξ / 32 ≤ ξ / 2 - ρ - θ₁ := by linarith
      have hExp_gap1 : Real.exp ((ξ / 32) * s) ≤ Real.exp ((ξ / 2 - ρ - θ₁) * s) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right hGap1 hs0
      have h2C1_le_Tmid : 2 * ((C : ℝ) + 1) ≤ Tmid := by
        calc 2 * ((C : ℝ) + 1) ≤ 100 * ((C : ℝ) + 2) ^ 2 + 100 := h2C1_le
          _ ≤ Real.exp ((ξ / 32) * s) := hExp32
          _ ≤ Real.exp ((ξ / 2 - ρ - θ₁) * s) := hExp_gap1
          _ ≤ Tmid := by
            rw [hTmid_eq]
            exact le_mul_of_one_le_left (Real.exp_nonneg _) hTpre_ge_one
      have hDge_half : Tmid / (2 * ((C : ℝ) + 1)) ≤ (D : ℝ) := by
        have hC1pos2 : 0 < 2 * ((C : ℝ) + 1) := by positivity
        have hC1ne : ((C : ℝ) + 1) ≠ 0 := ne_of_gt hC1posR
        have hDge' : Tmid / ((C : ℝ) + 1) - 1 ≤ (D : ℝ) := by
          have hnonneg : 0 ≤ Tmid / ((C : ℝ) + 1) := by positivity
          have hfloor := md_floor_sub_one_le (Tmid / ((C : ℝ) + 1)) hnonneg
          simpa [D] using hfloor
        have hge2 : (2 : ℝ) ≤ Tmid / ((C : ℝ) + 1) := by
          rw [le_div_iff₀ hC1posR]
          linarith [h2C1_le_Tmid]
        have hsplit : Tmid / ((C : ℝ) + 1) =
            Tmid / (2 * ((C : ℝ) + 1)) + Tmid / (2 * ((C : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      have hS_le : ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) ≤ (pl.card : ℝ) * (3 * Tpre) := by
        rw [hsum_eq]
        apply mul_le_mul_of_nonneg_left hL0_le3 hcard_nonneg
      have hCoeff_nonneg : 0 ≤ (C : ℝ) * (pl.card : ℝ) / (D : ℝ) *
          Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) := by
        apply mul_nonneg
        · apply mul_nonneg
          · apply div_nonneg
            · apply mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · apply Nat.cast_nonneg _
          · exact Real.exp_nonneg _
        · exact Real.exp_nonneg _
      have hbad_le_mid : (AffineFamily.degree bad : ℝ) ≤
          eScale (cfgB P) s X0.path.time j *
            ((C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ) *
              Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by
        have hpool_nonneg : 0 ≤ ((((AffineFamily.degree (poolCarrierFamily pl j) : ℚ))) : ℝ) := by
          have hQnonneg : 0 ≤ AffineFamily.degree (poolCarrierFamily pl j) := by
            dsimp [AffineFamily.degree]
            apply Finset.sum_nonneg
            intro V hV
            have hprime : V.ideal.IsPrime := (hFpure V hV).1
            have htop : V.ideal ≠ ⊤ := hprime.ne_top
            exact le_trans (by decide : (0 : ℚ) ≤ 1) (AffineVariety.one_le_degree V htop)
          exact_mod_cast hQnonneg
        have hKS_nonneg : 0 ≤ (C : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ) := by
          apply div_nonneg
          · apply mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · apply Nat.cast_nonneg _
        calc (AffineFamily.degree bad : ℝ)
              ≤ (C : ℝ) * ((((AffineFamily.degree (poolCarrierFamily pl j) : ℚ))) : ℝ) *
                ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ) := hbad_degR
          _ = ((C : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ)) *
              ((((AffineFamily.degree (poolCarrierFamily pl j) : ℚ))) : ℝ) := by ring
          _ ≤ ((C : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ)) *
              ((pl.card : ℝ) * (eScale (cfgB P) s X0.path.time j *
                Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s))) :=
              mul_le_mul_of_nonneg_left hpool_le hKS_nonneg
          _ = eScale (cfgB P) s X0.path.time j *
              ((C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ) *
                Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by ring
      have hbracket : (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ) *
          Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) ≤
          Real.exp (-ξ / 8 * s) := by
        have hEneg_nonneg : 0 ≤ Real.exp (-ξ / 8 * s) := Real.exp_nonneg _
        have h6_le_exp32 : 6 * (C : ℝ) * ((C : ℝ) + 1) ≤ Real.exp ((ξ / 32) * s) :=
          le_trans h6CC1_le hExp32
        have hcard2_le : (pl.card : ℝ) * (pl.card : ℝ) ≤
            Real.exp (θ₁ * s) * Real.exp (θ₁ * s) :=
          mul_le_mul hcard_le hcard_le hcard_nonneg (le_of_lt (Real.exp_pos _))
        have hcard_exp2 : Real.exp (θ₁ * s) * Real.exp (θ₁ * s) =
            Real.exp (2 * θ₁ * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hCS_le : (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) ≤
            (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) * (3 * Tpre) := by
          calc (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ)
                ≤ (C : ℝ) * (pl.card : ℝ) * ((pl.card : ℝ) * (3 * Tpre)) := by
                apply mul_le_mul_of_nonneg_left hS_le
                apply mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            _ = (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) * (3 * Tpre) := by ring
        have hDposR' : 0 < (D : ℝ) := hDposR
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_iff₀ hDposR']
        have hEneg_pos : 0 < Real.exp (-ξ / 8 * s) := Real.exp_pos _
        have hEhalf_nonneg : 0 ≤ Tmid / (2 * ((C : ℝ) + 1)) := by
          apply div_nonneg (le_of_lt hTmid_pos)
          apply mul_nonneg (by norm_num) (le_trans (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one))
        suffices hmain : (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) *
            Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) ≤
            Real.exp (-ξ / 8 * s) * (Tmid / (2 * ((C : ℝ) + 1))) by
          calc (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) *
                Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)
                ≤ Real.exp (-ξ / 8 * s) * (Tmid / (2 * ((C : ℝ) + 1))) := hmain
            _ ≤ Real.exp (-ξ / 8 * s) * (D : ℝ) :=
                mul_le_mul_of_nonneg_left hDge_half (le_of_lt hEneg_pos)
            _ = Real.exp (-ξ / 8 * s) * (D : ℝ) := by ring
        have hTmid_ne : Tmid ≠ 0 := ne_of_gt hTmid_pos
        have hC1pos2 : 0 < 2 * ((C : ℝ) + 1) := by positivity
        have hnum_le : (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) *
            Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) ≤
            (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) * (3 * Tmid *
              Real.exp ((ρ + θ₁ - ξ / 2) * s)) *
              Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) := by
          have h1 : (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) ≤
              (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) * (3 * Tpre) := hCS_le
          have hpos2 : 0 ≤ Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) := by
            apply mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
          calc (C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) *
                Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)
                = ((C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ)) *
                  (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by ring
            _ ≤ ((C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) * (3 * Tpre)) *
                  (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) :=
                mul_le_mul_of_nonneg_right h1 hpos2
            _ = (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) * (3 * Tmid *
                  Real.exp ((ρ + θ₁ - ξ / 2) * s)) *
                  Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) := by
                rw [hTpre_eq]
                ring
        have ha_ge : ξ / 32 ≤ 11 * ξ / 32 - ρ - 3 * θ₁ - 2 * (d : ℝ) * ρ := by
          linarith [hρ8, hθ32, h2dρ_le]
        have hexp_a_ge : Real.exp ((ξ / 32) * s) ≤
            Real.exp ((11 * ξ / 32 - ρ - 3 * θ₁ - 2 * (d : ℝ) * ρ) * s) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right ha_ge hs0
        have h6_le_expa : 6 * (C : ℝ) * ((C : ℝ) + 1) ≤
            Real.exp ((11 * ξ / 32 - ρ - 3 * θ₁ - 2 * (d : ℝ) * ρ) * s) :=
          le_trans h6_le_exp32 hexp_a_ge
        have hcard2_exp_le : (pl.card : ℝ) * (pl.card : ℝ) ≤ Real.exp (2 * θ₁ * s) :=
          le_trans hcard2_le (le_of_eq hcard_exp2)
        have hexp_all_eq : Real.exp (2 * θ₁ * s) *
            (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
              (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s))) =
            Real.exp ((3 * θ₁ + ρ + 2 * (d : ℝ) * ρ - 15 * ξ / 32) * s) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have hexp_final_eq : Real.exp ((11 * ξ / 32 - ρ - 3 * θ₁ - 2 * (d : ℝ) * ρ) * s) *
            Real.exp ((3 * θ₁ + ρ + 2 * (d : ℝ) * ρ - 15 * ξ / 32) * s) =
            Real.exp (-ξ / 8 * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hRHS1_le : (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) *
            (3 * Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s)) *
            Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) ≤
            Real.exp (-ξ / 8 * s) * (Tmid / (2 * ((C : ℝ) + 1))) := by
          have hEq1 : (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) *
              (3 * Tmid * Real.exp ((ρ + θ₁ - ξ / 2) * s)) *
              Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s) =
              Tmid * (3 * (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) *
                (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                  (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)))) := by
            ring
          have hEq2 : Real.exp (-ξ / 8 * s) * (Tmid / (2 * ((C : ℝ) + 1))) =
              Tmid * (Real.exp (-ξ / 8 * s) / (2 * ((C : ℝ) + 1))) := by
            ring
          rw [hEq1, hEq2]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hTmid_pos)
          have hEq3 : 3 * (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) *
              (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s))) ≤
              Real.exp (-ξ / 8 * s) / (2 * ((C : ℝ) + 1)) := by
            rw [le_div_iff₀ hC1pos2]
            have hEq4 : 3 * (C : ℝ) * ((pl.card : ℝ) * (pl.card : ℝ)) *
                (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                  (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s))) *
                (2 * ((C : ℝ) + 1)) =
                6 * (C : ℝ) * ((C : ℝ) + 1) * ((pl.card : ℝ) * (pl.card : ℝ)) *
                  (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                    (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s))) := by
              ring
            rw [hEq4]
            have h6C_nonneg : 0 ≤ 6 * (C : ℝ) * ((C : ℝ) + 1) := by positivity
            have hexp_mid_nonneg : 0 ≤ Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := by
              positivity
            calc 6 * (C : ℝ) * ((C : ℝ) + 1) * ((pl.card : ℝ) * (pl.card : ℝ)) *
                  (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                    (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)))
                ≤ 6 * (C : ℝ) * ((C : ℝ) + 1) * Real.exp (2 * θ₁ * s) *
                  (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                    (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s))) := by
                  apply mul_le_mul_of_nonneg_right _ hexp_mid_nonneg
                  apply mul_le_mul_of_nonneg_left hcard2_exp_le h6C_nonneg
              _ = 6 * (C : ℝ) * ((C : ℝ) + 1) *
                  (Real.exp (2 * θ₁ * s) *
                    (Real.exp ((ρ + θ₁ - ξ / 2) * s) *
                      (Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)))) := by
                ring
              _ = 6 * (C : ℝ) * ((C : ℝ) + 1) *
                  Real.exp ((3 * θ₁ + ρ + 2 * (d : ℝ) * ρ - 15 * ξ / 32) * s) := by
                rw [hexp_all_eq]
              _ ≤ Real.exp ((11 * ξ / 32 - ρ - 3 * θ₁ - 2 * (d : ℝ) * ρ) * s) *
                  Real.exp ((3 * θ₁ + ρ + 2 * (d : ℝ) * ρ - 15 * ξ / 32) * s) :=
                mul_le_mul_of_nonneg_right h6_le_expa (Real.exp_nonneg _)
              _ = Real.exp (-ξ / 8 * s) := hexp_final_eq
          exact hEq3
        exact le_trans hnum_le hRHS1_le
      calc (AffineFamily.degree bad : ℝ)
            ≤ eScale (cfgB P) s X0.path.time j *
              ((C : ℝ) * (pl.card : ℝ) * ((((∑ X ∈ pl, L0 : ℕ))) : ℝ) / (D : ℝ) *
                Real.exp (2 * (d : ℝ) * ρ * s) * Real.exp ((ξ / 32) * s)) := hbad_le_mid
        _ ≤ eScale (cfgB P) s X0.path.time j * Real.exp (-ξ / 8 * s) :=
            mul_le_mul_of_nonneg_left hbracket heX0_nonneg
    have hEdegR : ∀ f ∈ E, f ∈ (AffineFamily.locus (poolCarrierFamily pl j)).ideal ∧
        (f.totalDegree : ℝ) ≤ Tmid := by
      intro f hf
      obtain ⟨hfmem, hfdeg⟩ := hEdeg f hf
      refine ⟨hfmem, ?_⟩
      have h1 : (f.totalDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hfdeg
      have h2 : (D : ℝ) ≤ Tmid / ((C : ℝ) + 1) := by
        have hle : (D : ℝ) ≤ Tmid / ((C : ℝ) + 1) := Nat.floor_le
          (by positivity)
        exact hle
      have h3 : Tmid / ((C : ℝ) + 1) ≤ Tmid := by
        have hC1ge1 : 1 ≤ (C : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
        exact div_le_self hTmid_nonneg hC1ge1
      exact le_trans h1 (le_trans h2 h3)
    have hgdegR : (g.totalDegree : ℝ) ≤ Tmid := by
      have h1 : (g.totalDegree : ℝ) ≤ ((C * D : ℕ) : ℝ) := by exact_mod_cast hgdeg_nat
      have h2 : ((C * D : ℕ) : ℝ) = (C : ℝ) * (D : ℝ) := by push_cast; ring
      rw [h2] at h1
      have hDle : (D : ℝ) ≤ Tmid / ((C : ℝ) + 1) := Nat.floor_le (by positivity)
      have hCle : (C : ℝ) * (Tmid / ((C : ℝ) + 1)) ≤ Tmid := by
        have hC1ge : (C : ℝ) ≤ (C : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        calc (C : ℝ) * (Tmid / ((C : ℝ) + 1)) = Tmid * ((C : ℝ) / ((C : ℝ) + 1)) := by
                ring
          _ ≤ Tmid * 1 := by
              apply mul_le_mul_of_nonneg_left _ hTmid_nonneg
              rw [div_le_one hC1posR]
              exact hC1ge
          _ = Tmid := by ring
      calc (g.totalDegree : ℝ) ≤ (C : ℝ) * (D : ℝ) := h1
        _ ≤ (C : ℝ) * (Tmid / ((C : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact hDle
        _ ≤ Tmid := hCle
    have hgspanR : g ∈ Submodule.span ℂ (TrackA.jacobianMinors E j) := by
      have hj_eq : d - (d - j) = j := Nat.sub_sub_self hjLe
      have hspan := hgspan
      simpa [hj_eq] using hspan
    have huniqR : ∀ y : Point d, MvPolynomial.eval y g ≠ 0 →
        ∀ Z ∈ poolCarrierFamily pl j, ∀ Z' ∈ poolCarrierFamily pl j,
          y ∈ Z → y ∈ Z' → Z = Z' := by
      intro y hy Z hZ Z' hZ' hyZ hyZ'
      have hy_locus : y ∈ (AffineFamily.locus (poolCarrierFamily pl j)).points := by
        rw [AffineFamily.points_locus]
        exact Set.mem_iUnion₂.mpr ⟨Z, hZ, hyZ⟩
      obtain ⟨_, _, _, hunique⟩ := hgunique y hy_locus hy
      exact hunique Z hZ Z' hZ' hyZ hyZ'
    exact ⟨bad, E, g, hbad_sub, hbad_perX, hEdegR, hgdegR, hgspanR, hgproper, huniqR,
      hTmid_ge_one⟩
  · have hBzero : cfgB P = 0 := le_antisymm (le_of_not_gt hBpos) hB0
    have hTzero : testDeg (cfgB P) s b = 0 := by
      unfold testDeg
      rw [hBzero]
      ring
    rw [hTzero] at hT
    norm_num at hT
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.RegularityChosenCuts
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem prof_regularity_cuts_with_margin (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∀ K ≥ 1, ∃ θ₁ > 0, ∃ η > 0,
      η ≤ ξ / 2 ∧ ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d), PieceGood P θ₁ η 1 X → s₁ ≤ X.width →
        ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
          1 ≤ testDeg (cfgB P) X.width b →
          ∀ f : AffineVariety d → Poly d,
            (∀ Z, ((f Z).totalDegree : ℝ) ≤ K * testDeg (cfgB P) X.width b) →
            ((X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
                f Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (f Z) = 0)).card : ℝ) ≤
              θ * X.pts.card := by
  intro θ hθ ξ hξ K hK
  obtain ⟨θD, hθD, sD, hpool⟩ := regularity_cut_pooling d hd ξ hξ K hK
  let γ : ℝ := ξ / 128
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨θB, hθB, hbez⟩ := prof_budget_bezout d hd γ hγ
  obtain ⟨θS, hθS, ξS, hξS, sS, hsum⟩ := prof_budget_sum d hd γ hγ
  obtain ⟨sE, hE⟩ := regularity_exp_threshold (ξ / 16) (θ / 2)
    (by positivity) (by positivity)
  let θ₁ : ℝ := min θD (min θB (min θS (min γ (θ / 2))))
  let η : ℝ := min ξS (ξ / 2)
  let s₁ : ℝ := max sD (max sS (max sE 1))
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηS : η ≤ ξS := min_le_left _ _
  have hηξ : η ≤ ξ / 2 := min_le_right _ _
  have hθ₁D : θ₁ ≤ θD := min_le_left _ _
  have hθ₁B : θ₁ ≤ θB := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₁S : θ₁ ≤ θS :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hθ₁γ : θ₁ ≤ γ :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hθ₁θ : θ₁ ≤ θ / 2 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  refine ⟨θ₁, hθ₁, η, hη, hηξ, s₁, ?_⟩
  intro P X hX hs j hj b hb hT f hf
  have hsD : sD ≤ X.width := (le_max_left _ _).trans hs
  have hsS : sS ≤ X.width := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hsE : sE ≤ X.width :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs
  have hs1 : 1 ≤ X.width :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs
  have hs0 : 0 ≤ X.width := by linarith
  have hXD := dprofiles2_pieceGood_mono P X hθ₁D hs0 hX
  obtain ⟨bad, g, hbad, hdeg, hgdeg, hzero, hproper⟩ :=
    hpool P X η hXD hsD j hj b hb hT f hf
  have hXB := dprofiles2_pieceGood_mono P X hθ₁B hs0 hX
  have hXS := dprofiles2_pieceGood_mono P X hθ₁S hs0 hX
  have hXγ := dprofiles2_pieceGood_mono P X hθ₁γ hs0 hX
  have htimes := hsum P X η 1 hη hηS le_rfl hXS hsS
  have hpure : ∀ Z ∈ bad, Z.IsIrreducible := by
    intro Z hZ
    exact ((mem_pieceCarrierFamily X j Z).mp (hbad hZ)).1.isPrime
  have hB0 : 0 ≤ cfgB P := by unfold cfgB; positivity
  have hm := regularity_bad_mass P X j bad η (ξ / 8) γ γ (by omega) hs0 hB0
    hXγ (by simpa only [neg_div] using hdeg) hpure (abs_le.mp htimes).2 (fun A hA =>
      (hbez P X η 1 hXB hs0 j (by omega) A hA).2)
  have hexp : Real.exp ((γ + 2 * γ - ξ / 8) * X.width) ≤ θ / 2 := by
    apply (Real.exp_le_exp.mpr ?_).trans (hE X.width hsE)
    apply mul_le_mul_of_nonneg_right _ hs0
    dsimp [γ]
    linarith
  have hbadMass : ((X.pts.filter (fun x =>
      ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)).card : ℝ) ≤
        (θ / 2) * X.pts.card := by
    calc
      _ ≤ X.pts.card * Real.exp ((γ + 2 * γ - ξ / 8) * X.width) := hm
      _ ≤ X.pts.card * (θ / 2) := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have hb' : OnPlateau X.path.time j η (b + ξ / 4) := by
    intro i
    obtain ⟨hpre, hpost⟩ := hb i
    constructor
    · intro hi
      have h := hpre hi
      linarith
    · intro hi
      have h := hpost hi
      linarith
  have hT' : 1 ≤ testDeg (cfgB P) X.width (b + ξ / 4) := by
    apply hT.trans
    unfold testDeg
    gcongr
    linarith
  have hcap := hX.noCapture j hj (b + ξ / 4) hb' hT' g (by simpa using hgdeg)
  have hcap' : ((X.path.captured j X.pts g).card : ℝ) ≤ (θ / 2) * X.pts.card :=
    hcap.trans (mul_le_mul_of_nonneg_right hθ₁θ (Nat.cast_nonneg _))
  have hcount := regularity_cut_count X j f g bad (θ / 2) (θ / 2)
    hzero hproper hbadMass hcap'
  simpa only [show θ / 2 + θ / 2 = θ by ring] using hcount
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.RegularityChosenJacobian
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem prof_regularity_jacobian_with_margin (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∃ θ₁ > 0, ∃ η > 0, ∃ ρ₀ > 0,
      η ≤ ξ / 4 ∧ ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (pl : Finset (Piece d)) (s ρ : ℝ) (t : Fin d → ℝ),
        ρ ≤ ρ₀ → PoolGood P θ₁ η 1 ρ pl s t → s₁ ≤ s →
        ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau t j ξ b → 1 ≤ testDeg (cfgB P) s b →
          ∃ (F : Finset (Poly d)) (gph : Poly d),
            (∀ f ∈ F, (f.totalDegree : ℝ) ≤ testDeg (cfgB P) s b) ∧
            (gph.totalDegree : ℝ) ≤ testDeg (cfgB P) s b ∧
            (∀ Z, PoolCarrier pl j Z → ∀ f ∈ F, f ∈ Z.ideal) ∧
            (∀ y : Point d, MvPolynomial.eval y gph ≠ 0 →
              Module.finrank ℂ (jacKer F y) + j ≤ d) ∧
            ∀ X ∈ pl, ((X.pts.filter (fun x => ¬ JacRegularAt pl j F gph (toC x))).card : ℝ) ≤
              θ * X.pts.card := by
  intro θ hθ ξ hξ
  obtain ⟨θD, hθD, ρD, hρD, sD, hdegree⟩ := regularity_pool_degree_certificate d hd ξ hξ
  obtain ⟨θC, hθC, ηC, hηC, hηCxi, sC, hcuts⟩ :=
    prof_regularity_cuts_with_margin d hd (θ / 2) (by positivity) (ξ / 2)
      (by positivity) 1 le_rfl
  let γ : ℝ := ξ / 128
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨θB, hθB, hbez⟩ := prof_budget_bezout d hd γ hγ
  obtain ⟨θS, hθS, ξS, hξS, sS, hsum⟩ := prof_budget_sum d hd γ hγ
  obtain ⟨sE, hE⟩ := regularity_exp_threshold (ξ / 16) (θ / 2)
    (by positivity) (by positivity)
  let θ₁ : ℝ := min θD (min θC (min θB (min θS γ)))
  let η : ℝ := min ηC ξS
  let ρ₀ : ℝ := min ρD (ξ / 8)
  let s₁ : ℝ := max sD (max sC (max sS (max sE 1)))
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hηC' : η ≤ ηC := min_le_left _ _
  have hηS : η ≤ ξS := min_le_right _ _
  have hηxi : η ≤ ξ / 4 := hηC'.trans (by linarith)
  have hθ₁D : θ₁ ≤ θD := min_le_left _ _
  have hθ₁C : θ₁ ≤ θC := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₁B : θ₁ ≤ θB :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hθ₁S : θ₁ ≤ θS :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hθ₁γ : θ₁ ≤ γ :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  refine ⟨θ₁, hθ₁, η, hη, ρ₀, hρ₀, hηxi, s₁, ?_⟩
  intro P pl s ρ t hρ hpl hs j hj b hb hT
  have hsD : sD ≤ s := (le_max_left _ _).trans hs
  have hsC : sC ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hsS : sS ≤ s :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs
  have hsE : sE ≤ s :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hs
  have hs1 : 1 ≤ s :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hs
  have hs0 : 0 ≤ s := by linarith
  have hB0 : 0 ≤ cfgB P := by unfold cfgB; positivity
  by_cases hnonempty : pl.Nonempty
  · by_cases hj0 : j = 0
    · subst j
      have hzero := regularity_jacobian_zero P pl θ₁ η 1 (testDeg (cfgB P) s b)
        hpl.pieces hT
      refine ⟨∅, 1, by simp, ?_, by simp, hzero.1, ?_⟩
      · simpa using (by linarith : (0 : ℝ) ≤ testDeg (cfgB P) s b)
      · intro X hX
        have hempty : X.pts.filter (fun x => ¬ JacRegularAt pl 0 ∅ 1 (toC x)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxX, hbad⟩ := Finset.mem_filter.mp hx
          exact hbad (hzero.2 X hX x hxX)
        rw [hempty]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    · have hplD := regularity_pool_tolerance_mono P pl θ₁ θD η 1 ρ s t hθ₁D hs0 hpl
      obtain ⟨bad, E, g, hbad, hdeg, hEdeg, hgdeg, hgspan, hproper, hunique, hInterior⟩ :=
        hdegree P pl s ρ η t (hρ.trans (min_le_left _ _)) hplD hsD hnonempty j
          (by omega) hj b hb hT
      have hpure := poolCarrierFamily_pure P pl θ₁ η 1 hpl.pieces j (by omega)
      have hbadPure : ∀ Z ∈ bad, Z.IsIrreducible := fun Z hZ => (hpure Z (hbad hZ)).1
      have hbadMass : ∀ X ∈ pl, ((X.pts.filter (fun x =>
          ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)).card : ℝ) ≤
            (θ / 2) * X.pts.card := by
        intro X hX
        have hwidth := hpl.width X hX
        have hX0 : 0 ≤ X.width := by simpa [hwidth] using hs0
        have hXB := dprofiles2_pieceGood_mono P X hθ₁B hX0 (hpl.pieces X hX)
        have hXS := dprofiles2_pieceGood_mono P X hθ₁S hX0 (hpl.pieces X hX)
        have hXγ := dprofiles2_pieceGood_mono P X hθ₁γ hX0 (hpl.pieces X hX)
        have htimes := hsum P X η 1 hη hηS le_rfl hXS (by simpa [hwidth] using hsS)
        have hm := regularity_bad_mass P X j bad η (ξ / 8) γ γ (by omega) hX0 hB0
          hXγ (by simpa only [hwidth, neg_div] using hdeg X hX) hbadPure
          (abs_le.mp htimes).2 (fun A hA =>
            (hbez P X η 1 hXB hX0 j (by omega) A hA).2)
        have hexp : Real.exp ((γ + 2 * γ - ξ / 8) * X.width) ≤ θ / 2 := by
          apply (Real.exp_le_exp.mpr ?_).trans (hE X.width (by simpa [hwidth] using hsE))
          apply mul_le_mul_of_nonneg_right _ hX0
          dsimp [γ]
          linarith
        exact hm.trans (by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hexp
            (Nat.cast_nonneg X.pts.card))
      have htest : testDeg (cfgB P) s (b - ξ / 2) ≤ testDeg (cfgB P) s (b - ξ / 4) :=
        regularity_test_mono _ _ _ _ hB0 hs0 (by linarith)
      have htestOut : testDeg (cfgB P) s (b - ξ / 2) ≤ testDeg (cfgB P) s b :=
        regularity_test_mono _ _ _ _ hB0 hs0 (by linarith)
      have hcutMass : ∀ X ∈ pl, ((X.pts.filter (fun x =>
          ∃ Z ∈ X.path.localCarriers j (toC x),
            g ∉ Z.ideal ∧ MvPolynomial.eval (toC x) g = 0)).card : ℝ) ≤
            (θ / 2) * X.pts.card := by
        intro X hX
        have hwidth := hpl.width X hX
        have hXC := pieceGood_margin_mono P X θC η ηC 1 hηC'
          (dprofiles2_pieceGood_mono P X hθ₁C (by simpa [hwidth] using hs0) (hpl.pieces X hX))
        have hbX : OnPlateau X.path.time j (ξ / 2) (b - ξ / 4) := by
          intro i
          obtain ⟨hpre, hpost⟩ := hb i
          obtain ⟨hlo, hhi⟩ := abs_le.mp (hpl.close X hX i)
          have hρsmall : ρ ≤ ξ / 8 := hρ.trans (min_le_right _ _)
          constructor
          · intro hi
            have h := hpre hi
            linarith
          · intro hi
            have h := hpost hi
            linarith
        have hc := hcuts P X hXC (by simpa [hwidth] using hsC) j hj (b - ξ / 4) hbX
          (by simpa [hwidth] using hInterior.trans htest) (fun _ => g)
          (by intro Z; simpa [hwidth] using hgdeg.trans htest)
        simpa using hc
      have hcert := jacobian_pool_certificate P pl θ₁ η 1 hpl.pieces j (by omega)
        (testDeg (cfgB P) s b) E g bad
        (fun f hf => ⟨(hEdeg f hf).1, (hEdeg f hf).2.trans htestOut⟩)
        (hgdeg.trans htestOut) hgspan hproper hunique (θ / 2) (θ / 2) hbadMass hcutMass
      refine ⟨E.toFinset, g, hcert.1, hcert.2.1, hcert.2.2.1, hcert.2.2.2.1, ?_⟩
      simpa only [show θ / 2 + θ / 2 = θ by ring] using hcert.2.2.2.2
  · have hempty : pl = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    refine ⟨∅, 0, by simp, ?_, by simp, by simp, ?_⟩
    · simpa using (by linarith : (0 : ℝ) ≤ testDeg (cfgB P) s b)
    · simp [hempty]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.RegularityChosenNonreal
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : ℕ}
private theorem aux1007_dnonreal_vanishing_on_affineSpan (G : AffineSubspace ℝ (Pt d))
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
private def aux1007_dnonrealAffineLinearPoly (L : Point d →ₗ[ℂ] ℂ) (a : Point d) : Poly d :=
  (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i) -
    MvPolynomial.C (L a)
private theorem aux1007_dnonrealAffineLinearPoly_degree (L : Point d →ₗ[ℂ] ℂ) (a : Point d) :
    (aux1007_dnonrealAffineLinearPoly L a).totalDegree ≤ 1 := by
  classical
  have hsum :
      (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    calc
      _ ≤ (MvPolynomial.C (L (Pi.single i 1))).totalDegree +
          (MvPolynomial.X i : Poly d).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = 1 := by simp
  unfold aux1007_dnonrealAffineLinearPoly
  rw [sub_eq_add_neg]
  calc
    _ ≤ max _ _ := MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := max_le hsum (by simp)
private theorem aux1007_dnonrealAffineLinearPoly_eval (L : Point d →ₗ[ℂ] ℂ) (a y : Point d) :
    MvPolynomial.eval y (aux1007_dnonrealAffineLinearPoly L a) = L (y -ᵥ a) := by
  classical
  have hy : y = ∑ i : Fin d, y i • (Pi.single i (1 : ℂ) : Point d) := by
    ext j
    simp [Pi.single_apply]
  unfold aux1007_dnonrealAffineLinearPoly
  rw [MvPolynomial.eval_sub]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  have hlin :
      (∑ i : Fin d, L (Pi.single i (1 : ℂ)) * y i) = L y := by
    calc
      _ = ∑ i : Fin d, L (y i • (Pi.single i (1 : ℂ) : Point d)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [map_smul, mul_comm]
      _ = L (∑ i : Fin d, y i • (Pi.single i (1 : ℂ) : Point d)) := by rw [map_sum]
      _ = L y := congrArg L hy.symm
  rw [vsub_eq_sub, map_sub, hlin]
private theorem aux1007_dnonreal_affine_separator (Z : AffineVariety d) (hflat : IsFlat Z)
    (hnonreal : ¬ IsRealFlat Z) (hne : ∃ x : Pt d, toC x ∈ Z) :
    ∃ f : Poly d, f.totalDegree ≤ 1 ∧
      (∀ x : Pt d, toC x ∈ Z → MvPolynomial.eval (toC x) f = 0) ∧
      ∃ z ∈ Z, MvPolynomial.eval z f ≠ 0 := by
  classical
  obtain ⟨F, hF⟩ := hflat
  rcases hne with ⟨x₀, hx₀Z⟩
  have hx₀F : toC x₀ ∈ F := by
    change toC x₀ ∈ Z.points at hx₀Z
    rw [hF] at hx₀Z
    exact hx₀Z
  let G : AffineSubspace ℝ (Pt d) :=
    { carrier := {x | toC x ∈ F}
      smul_vsub_vadd_mem' := by
        rintro t p₁ p₂ p₃ hp₁ hp₂ hp₃
        change toC p₁ ∈ F at hp₁
        change toC p₂ ∈ F at hp₂
        change toC p₃ ∈ F at hp₃
        have ht := F.smul_vsub_vadd_mem' (t : ℂ) hp₁ hp₂ hp₃
        change toC (t • (p₁ -ᵥ p₂) +ᵥ p₃) ∈ F
        have hmap : toC (t • (p₁ -ᵥ p₂) +ᵥ p₃) =
            (t : ℂ) • (toC p₁ -ᵥ toC p₂) +ᵥ toC p₃ := by
          ext i
          simp [toC, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
        rw [hmap]
        exact ht }
  have hGmem (x : Pt d) : x ∈ G ↔ toC x ∈ F := Iff.rfl
  have hx₀G : x₀ ∈ G := hGmem x₀ |>.2 hx₀F
  let T : Set (Point d) := toC '' (G : Set (Pt d))
  let H : AffineSubspace ℂ (Point d) := affineSpan ℂ T
  have hTsub : T ⊆ Z.points := by
    rintro y ⟨x, hxG, rfl⟩
    rw [hF]
    exact (hGmem x).mp hxG
  have hTsubF : T ⊆ (F : Set (Point d)) := by
    rintro y ⟨x, hxG, rfl⟩
    exact (hGmem x).mp hxG
  have hHle : H ≤ F := affineSpan_le_of_subset_coe hTsubF
  have hHne : H ≠ F := by
    intro hHF
    have hclosure : AffineVariety.closure T = Z := by
      apply AffineVariety.ext
      apply le_antisymm
      · intro f hf
        change f ∈ MvPolynomial.vanishingIdeal ℂ T at hf
        change f ∈ Z.ideal
        rw [← AffineVariety.vanishingIdeal_points Z]
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
        intro z hz
        have hfvan : ∀ x ∈ G, MvPolynomial.eval (toC x) f = 0 := by
          intro x hx
          exact hf (toC x) (Set.mem_image_of_mem toC hx)
        have hzF : z ∈ F := by
          change z ∈ Z.points at hz
          rw [hF] at hz
          exact hz
        have hzH : z ∈ H := by rw [hHF]; exact hzF
        exact aux1007_dnonreal_vanishing_on_affineSpan G x₀ hx₀G f hfvan z hzH
      · intro f hf
        change f ∈ Z.ideal at hf
        rw [← AffineVariety.vanishingIdeal_points Z] at hf
        change f ∈ MvPolynomial.vanishingIdeal ℂ T
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
        intro z hz
        rcases hz with ⟨x, hxG, rfl⟩
        exact hf (toC x) (hTsub (Set.mem_image_of_mem toC hxG))
    have hreal : IsRealFlat Z := by
      refine ⟨G, ⟨x₀, hx₀G⟩, ?_⟩
      change Z.points = (AffineVariety.closure T).points
      rw [hclosure]
    exact hnonreal hreal
  have hHlt : H < F := lt_of_le_of_ne hHle hHne
  obtain ⟨z, hzF, hznotH⟩ := AffineSubspace.exists_of_lt hHlt
  have hx₀H : toC x₀ ∈ H := subset_affineSpan ℂ T
    (Set.mem_image_of_mem toC hx₀G)
  have hvnot : z -ᵥ toC x₀ ∉ H.direction := by
    intro hv
    have hzH : (z -ᵥ toC x₀) +ᵥ toC x₀ ∈ H :=
      AffineSubspace.vadd_mem_of_mem_direction hv hx₀H
    exact hznotH (by simpa using hzH)
  obtain ⟨L, hLv, hker⟩ := Submodule.exists_le_ker_of_notMem hvnot
  let f : Poly d := aux1007_dnonrealAffineLinearPoly L (toC x₀)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact aux1007_dnonrealAffineLinearPoly_degree L (toC x₀)
  · intro x hxZ
    have hxF : toC x ∈ F := by
      change toC x ∈ Z.points at hxZ
      rw [hF] at hxZ
      exact hxZ
    have hxG : x ∈ G := (hGmem x).2 hxF
    have hxH : toC x ∈ H := subset_affineSpan ℂ T
      (Set.mem_image_of_mem toC hxG)
    rw [aux1007_dnonrealAffineLinearPoly_eval]
    apply hker
    exact AffineSubspace.vsub_mem_direction hxH hx₀H
  · refine ⟨z, ?_, ?_⟩
    · change z ∈ Z.points
      rw [hF]
      exact hzF
    · rw [aux1007_dnonrealAffineLinearPoly_eval]
      exact hLv
theorem prof_regularity_nonreal_with_margin (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∃ θ₁ > 0, ∃ η > 0, η ≤ ξ / 2 ∧ ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d), PieceGood P θ₁ η 1 X → s₁ ≤ X.width →
        ∀ j : ℕ, j < d → (∃ b : ℝ, OnPlateau X.path.time j ξ b ∧
          1 ≤ testDeg (cfgB P) X.width b) →
          ((X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
              IsFlat Z ∧ ¬ IsRealFlat Z)).card : ℝ) ≤ θ * X.pts.card := by
  intro θ hθ ξ hξ
  obtain ⟨θ₁, hθ₁, η, hη, hηξ, s₁, hcuts⟩ :=
    prof_regularity_cuts_with_margin d hd θ hθ ξ hξ 1 (by norm_num)
  refine ⟨θ₁, hθ₁, η, hη, hηξ, s₁, ?_⟩
  intro P X hX hs j hj hb
  rcases hb with ⟨b, hbplateau, hT⟩
  let nonrealAt (Z : AffineVariety d) :=
    IsFlat Z ∧ ¬ IsRealFlat Z ∧ ∃ x : Pt d, toC x ∈ Z
  let g : AffineVariety d → Poly d := fun Z =>
    if h : nonrealAt Z then
      Classical.choose (aux1007_dnonreal_affine_separator Z h.1 h.2.1 h.2.2)
    else 0
  have hspec (Z : AffineVariety d) (h : nonrealAt Z) :
      (g Z).totalDegree ≤ 1 ∧
        (∀ x : Pt d, toC x ∈ Z → MvPolynomial.eval (toC x) (g Z) = 0) ∧
        ∃ z ∈ Z, MvPolynomial.eval z (g Z) ≠ 0 := by
    simpa [g, nonrealAt, h] using
      (Classical.choose_spec (aux1007_dnonreal_affine_separator Z h.1 h.2.1 h.2.2))
  have hgdeg (Z : AffineVariety d) :
      ((g Z).totalDegree : ℝ) ≤ 1 * testDeg (cfgB P) X.width b := by
    by_cases h : nonrealAt Z
    · have hdeg : ((g Z).totalDegree : ℝ) ≤ 1 := by
        exact_mod_cast (hspec Z h).1
      calc
        _ ≤ 1 := hdeg
        _ ≤ 1 * testDeg (cfgB P) X.width b := by nlinarith [hT]
    · have hg0 : g Z = 0 := by simp [g, h]
      rw [hg0]
      simp only [MvPolynomial.totalDegree_zero, Nat.cast_zero]
      nlinarith [hT]
  have hcut := hcuts P X hX hs j hj b hbplateau hT g hgdeg
  let bad : Finset (Pt d) := X.pts.filter (fun x =>
    ∃ Z ∈ X.path.localCarriers j (toC x), IsFlat Z ∧ ¬ IsRealFlat Z)
  let captured : Finset (Pt d) := X.pts.filter (fun x =>
    ∃ Z ∈ X.path.localCarriers j (toC x),
      g Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (g Z) = 0)
  have hsub : bad ⊆ captured := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxin, hbad⟩
    rcases hbad with ⟨Z, hZ, hflat, hnonreal⟩
    have hlocal : X.path.IsCarrier j Z ∧ toC x ∈ Z := by
      change Z ∈ X.path.localCarriers j (toC x) at hZ
      exact hZ
    have hcondition : nonrealAt Z := ⟨hflat, hnonreal, x, hlocal.2⟩
    have hsep := hspec Z hcondition
    have hnot : g Z ∉ Z.ideal := by
      intro hf
      rw [← AffineVariety.vanishingIdeal_points Z] at hf
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hf
      rcases hsep.2.2 with ⟨z, hz, hznz⟩
      exact hznz (hf z hz)
    have heval : MvPolynomial.eval (toC x) (g Z) = 0 := hsep.2.1 x hlocal.2
    exact Finset.mem_filter.mpr ⟨hxin, ⟨Z, hZ, hnot, heval⟩⟩
  have hcaptured : (captured.card : ℝ) ≤ θ * X.pts.card := by
    simpa [captured] using hcut
  have hcard : (bad.card : ℝ) ≤ (captured.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    (bad.card : ℝ) ≤ (captured.card : ℝ) := hcard
    _ ≤ θ * X.pts.card := hcaptured
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackE.RequestsDirectionCuts
noncomputable section
namespace DistinctDistances.Request
noncomputable section
theorem bounded_radial_pullback {d L : ℕ} (p : Point d) (Y : AffineVariety d)
    (f : Poly d) (hf : f.IsHomogeneous L) :
    ∃ g : Poly d, g.totalDegree ≤ L ∧
      (f ∉ (radialImage p Y).ideal → g ∉ Y.ideal) ∧
      ∀ x : Point d, MvPolynomial.eval x g = MvPolynomial.eval (x - p) f := by
  refine ⟨TrackA.radialDirectionPullback p f, ?_, ?_, ?_⟩
  · calc (TrackA.radialDirectionPullback p f).totalDegree ≤ f.totalDegree :=
          MReqAux.radialDirectionPullback_totalDegree_le p f
      _ ≤ L := hf.totalDegree_le
  · intro hnot
    exact TrackA.radialDirectionPullback_not_mem Y p f hf hnot
  · intro x
    exact TrackA.radialDirectionPullback_eval p x f
end
end DistinctDistances.Request
end

-- DistinctDistances.TrackE.RequestsDirectionComponents
noncomputable section
namespace DistinctDistances.Request
open scoped Classical
noncomputable section
theorem projective_irreducible_container {d : ℕ} (V : ProjectiveVariety d)
    (F : ProjectiveFamily.Family d) (hF : ∀ C ∈ F, C.IsIrreducible)
    (hlocus : ProjectiveFamily.locus F = V) (W : ProjectiveVariety d)
    (hW : W.IsIrreducible) (hWV : W.Subvariety V) :
    ∃ C ∈ F, W.Subvariety C ∧ W.dimension ≤ C.dimension ∧
      (W.dimension = C.dimension → W = C) := by
  classical
  have hWV' : V.ideal ≤ W.ideal := hWV
  have hInfV : (⨅ C ∈ F, C.ideal) ≤ V.ideal := by
    rw [← hlocus]
    exact MReqAux.projective_biInf_le_locus F
  have hInfW : (⨅ C ∈ F, C.ideal) ≤ W.ideal := hInfV.trans hWV'
  obtain ⟨C, hCF, hCW⟩ := MReqAux.exists_projective_ideal_le_of_biInf_le F W hW hInfW
  have hWC : W.Subvariety C := hCW
  have hCne := ProjectiveFamily.irreducible_points_nonempty C (hF C hCF)
  have hWne := ProjectiveFamily.irreducible_points_nonempty W hW
  have hconeW := ProjectiveVariety.dimension_cone W hWne
  have hconeC := ProjectiveVariety.dimension_cone C hCne
  have hmono := MReqAux.projective_cone_dimension_mono C W hCW
  have hdim : W.dimension ≤ C.dimension := by omega
  refine ⟨C, hCF, hWC, hdim, ?_⟩
  intro heq
  have hcone_eq : (W.affineCone).dimension = (C.affineCone).dimension := by omega
  have hI := MReqAux.projective_ideal_eq_of_cone_dim_eq C W (hF C hCF) hW hCW hcone_eq
  exact ProjectiveVariety.ext hI.symm
end
end DistinctDistances.Request
end

-- DistinctDistances.TrackD.Profiles.RegularitySequenceAdapters
noncomputable section
namespace DistinctDistances.TrackD
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem regularity_jacobian_sequence (d : ℕ) (hd : 3 ≤ d)
    (P : ℕ → Finset (Pt d)) (pl : ℕ → Finset (Piece d)) (s : ℕ → ℝ) (t : Fin d → ℝ)
    (hgood : ∀ θ > 0, ∀ η > 0, ∀ ρ > 0,
      ∀ᶠ i in atTop, PoolGood (P i) θ η 1 ρ (pl i) (s i) t)
    (hgrows : Tendsto s atTop atTop) (θ ξ : ℝ) (hθ : 0 < θ) (hξ : 0 < ξ) :
    ∀ᶠ i in atTop, ∀ j : ℕ, j < d → ∀ b : ℝ, OnPlateau t j ξ b →
      1 ≤ testDeg (cfgB (P i)) (s i) b →
      ∃ (F : Finset (Poly d)) (g : Poly d),
        (∀ f ∈ F, (f.totalDegree : ℝ) ≤ testDeg (cfgB (P i)) (s i) b) ∧
        (g.totalDegree : ℝ) ≤ testDeg (cfgB (P i)) (s i) b ∧
        (∀ Z, PoolCarrier (pl i) j Z → ∀ f ∈ F, f ∈ Z.ideal) ∧
        (∀ y : Point d, MvPolynomial.eval y g ≠ 0 → Module.finrank ℂ (jacKer F y) + j ≤ d) ∧
        ∀ X ∈ pl i, ((X.pts.filter (fun x => ¬ JacRegularAt (pl i) j F g (toC x))).card : ℝ) ≤
          θ * X.pts.card := by
  obtain ⟨θ₁, hθ₁, η, hη, ρ₀, hρ₀, _, s₁, hJac⟩ :=
    prof_regularity_jacobian_with_margin d hd θ hθ ξ hξ
  have hρ : 0 < ρ₀ / 2 := by positivity
  filter_upwards [hgood θ₁ hθ₁ η hη (ρ₀ / 2) hρ, hgrows.eventually_ge_atTop s₁] with i hi hs
  exact hJac (P i) (pl i) (s i) (ρ₀ / 2) t (by linarith) hi hs
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackE.LocalMultiplicityAux
noncomputable section
namespace DistinctDistances.LocalMultiplicityAux
noncomputable section
open scoped Classical
theorem whole_localHilbert {n : ℕ} (p : Point n) (t : ℕ) :
    (AffineVariety.whole (n := n)).localHilbert p t = ((t+n).choose n : ℕ∞) := by
  have hwhole : (AffineVariety.whole (n := n)).ideal = ⊥ :=
    Ideal.radical_bot_of_isReduced
  unfold AffineVariety.localHilbert localLengthAt localizedIdeal
  rw [hwhole, bot_sup_eq, Ideal.map_pow,
    IsLocalization.AtPrime.map_eq_maximalIdeal, TrackA.point_power_length]
theorem whole_localHilbertPolynomial {n : ℕ} (p : Point n) :
    (AffineVariety.whole (n := n)).localHilbertPolynomial p =
      Polynomial.preHilbertPoly ℚ n 0 := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [TrackA.localHilbertPolynomial_eventually AffineVariety.whole p] with t ht
  rw [ht, whole_localHilbert, ENat.toNat_natCast,
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le _), Nat.sub_zero]
theorem whole_multiplicity_one {n : ℕ} (p : Point n) :
    (AffineVariety.whole (n := n)).multiplicity p = 1 := by
  simp only [AffineVariety.multiplicity, AffineVariety.localDimension,
    whole_localHilbertPolynomial, Polynomial.natDegree_preHilbertPoly,
    Polynomial.coeff_preHilbertPoly_self]
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n)
theorem smooth_multiplicity_one {n : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (p : Point n) (hp : X.IsSmoothAt p) :
    X.multiplicity p = 1 := by
  obtain ⟨g, hg, hker⟩ := TrackD.tangent_square_equations X p
  let M : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => MvPolynomial.eval p (MvPolynomial.pderiv j (g i))
  have hkerM : LinearMap.ker M.mulVecLin = X.tangentSpace p := hker
  have hfin : Module.finrank ℂ (X.tangentSpace p) = X.dimension :=
    hp.2.trans (X.localDimension_eq_dimension p hX hp.1)
  have hkle : X.dimension ≤ n := TrackD.dimension_le_ambient X hX
  have hrank : M.rank = n - X.dimension := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hkerM, hfin] at h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    change Module.finrank ℂ (LinearMap.range M.mulVecLin) = _
    omega
  obtain ⟨rows, cols, hdet⟩ := MReqAux.exists_nonsingular_submatrix_of_rank
    M (n - X.dimension) hrank
  let f : Fin (n - X.dimension) → Poly n := fun i => g (rows i)
  have hf : ∀ i, f i ∈ X.ideal := fun i => hg (rows i)
  have hzero : ∀ i, MvPolynomial.eval p (f i) = 0 := by
    intro i
    simpa only [MvPolynomial.aeval_eq_eval] using hp.1 (f i) (hf i)
  have hdet' : Matrix.det (fun i j => MvPolynomial.eval p
      (MvPolynomial.pderiv (cols j) (f i))) ≠ 0 := hdet
  let W := TrackA.jacobianContractedVariety p f cols hzero hdet'
  have hlocal : localizedIdeal X.ideal p = localizedIdeal W.ideal p := by
    calc
      localizedIdeal X.ideal p = localizedIdeal (Ideal.span (Set.range f)) p :=
        TrackA.request_irreducible_local_jacobian_ideal X.dimension hkle X hX rfl
          p hp.1 f cols hf hdet'
      _ = localizedIdeal W.ideal p := (TrackA.jacobianContractedIdeal_localized p f).symm
  calc
    X.multiplicity p = W.multiplicity p :=
      TrackA.multiplicity_eq_of_localHilbert_eq X p W p
        (TrackA.localHilbert_eq_of_localizedIdeal_eq X W p hlocal)
    _ = (AffineVariety.whole (n := X.dimension)).multiplicity (0 : Point X.dimension) :=
      TrackA.multiplicity_eq_of_localHilbert_eq W p AffineVariety.whole 0
        (TrackA.jacobianContractedVariety_localHilbert hkle p f cols hzero hdet')
    _ = 1 := whole_multiplicity_one _
end
end DistinctDistances.LocalMultiplicityAux
end

-- DistinctDistances.TrackE.MOCurveAux
noncomputable section
namespace DistinctDistances.SparseCones.MOCurveAux
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}
theorem projectiveSubvariety_of_points_subset
    (W V : ProjectiveVariety n) (h : W.points ⊆ V.points) :
    W.Subvariety V := by
  have hrep : ProjectiveVariety.nonzeroRepresentatives W.points ⊆
      ProjectiveVariety.nonzeroRepresentatives V.points := by
    intro v hv
    obtain ⟨hv0, hmem⟩ := hv
    exact ⟨hv0, h hmem⟩
  have hvan : MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives V.points) ≤
      MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives W.points) :=
    MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrep
  have hW : MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives W.points) = W.ideal :=
    ProjectiveVariety.vanishingIdeal_points W
  have hV : MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives V.points) = V.ideal :=
    ProjectiveVariety.vanishingIdeal_points V
  rw [hV, hW] at hvan
  exact hvan
theorem projective_closure_points_subset_of_subset
    (S : Set (ProjectivePoint n)) (V : ProjectiveVariety n)
    (hS : S ⊆ V.points) :
    (ProjectiveVariety.closure S).points ⊆ V.points := by
  intro z hz
  have hz' : ∀ (v : Point n) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = z →
      v ∈ MvPolynomial.zeroLocus ℂ (ProjectiveVariety.vanishingIdeal S) := by
    intro v hv he
    exact hz v hv he
  intro v hv he
  intro f hf
  have hfV : f ∈ ProjectiveVariety.vanishingIdeal V.points := by
    rw [ProjectiveVariety.vanishingIdeal_points]
    exact hf
  have hfS : f ∈ ProjectiveVariety.vanishingIdeal S := by
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro w ⟨hw0, hwS⟩
    have hwV : Projectivization.mk ℂ w hw0 ∈ V.points := hS hwS
    have hwCone : w ∈ V.affineCone.points :=
      (ProjectiveVariety.mem_points_mk_iff V w hw0).mp hwV
    exact MvPolynomial.mem_zeroLocus_iff.mp hwCone f hf
  have hmem := hz' v hv he f hfS
  simpa [MvPolynomial.aeval_eq_eval] using hmem
theorem mo_eval_translate (p x : Point n) (g : Poly n) :
    MvPolynomial.eval x
        (MvPolynomial.aeval (fun a => (MvPolynomial.X a -
          MvPolynomial.C (p a) : Poly n)) g) =
      MvPolynomial.eval (x - p) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul]
    simp
theorem mo_eval_translate_aeval (p x : Point n) (g : Poly n) :
    (MvPolynomial.aeval x
        (MvPolynomial.aeval (fun a => (MvPolynomial.X a -
          MvPolynomial.C (p a) : Poly n)) g)) =
      (MvPolynomial.aeval (x - p) g) :=
  mo_eval_translate p x g
end
end DistinctDistances.SparseCones.MOCurveAux
end
