import Mathlib
import Conjectures.Erdos.P1083.Part030
import Conjectures.Erdos.P1083.Part037
import Conjectures.Erdos.P1083.Part038
import Conjectures.Erdos.P1083.Part044

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.Intersections
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem fa_bezout_proper_dimension {n : ℕ} (V W : AffineVariety n)
    (hV : V.IsIrreducible) (f : Poly n) (hf : f ∉ V.ideal)
    (hW : W.IsComponentOf (V.ideal ⊔ Ideal.span {f})) (k : ℕ)
    (hdim : V.dimension = k+1) : W.dimension = k := by
  letI : V.ideal.IsPrime := hV
  letI : W.ideal.IsPrime := hW.isPrime
  exact OAI.QuarticPowerFree.proper_cut_component_dimension
    V.ideal W.ideal f hf hW hdim
theorem fa_bezout_proper_degree {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (f : Poly n) (hf : f ∉ V.ideal)
    (F : AffineFamily.Family n) (hF : ∀ W ∈ F, W.IsComponentOf (V.ideal ⊔ Ideal.span {f}))
    (k : ℕ) (hdim : V.dimension = k+1) :
    AffineFamily.degree F ≤ (f.totalDegree : ℚ) * V.degree := by
  classical
  letI : V.ideal.IsPrime := hV
  have hQ : ∀ W : F, W.val.ideal ∈ (V.ideal ⊔ Ideal.span {f}).minimalPrimes := by
    intro W
    exact hF W.val W.property
  have hQi : Function.Injective (fun W : F => W.val.ideal) := by
    intro W₁ W₂ h
    apply Subtype.ext
    exact AffineVariety.ext h
  have hdegree :
      (∑ W : F, OAI.QuarticPowerFree.affineDegree W.val.ideal) ≤
        (f.totalDegree : ℚ) * OAI.QuarticPowerFree.affineDegree V.ideal :=
    OAI.QuarticPowerFree.proper_cut_sum_affineDegree_le
      V.ideal f hf hdim (fun W : F => W.val.ideal) hQ hQi
  have hsum :
      (∑ W ∈ F, OAI.QuarticPowerFree.affineDegree W.ideal) =
        ∑ W : F, OAI.QuarticPowerFree.affineDegree W.val.ideal := by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach F _).symm
  simpa only [AffineFamily.degree, AffineVariety.degree] using hsum.trans_le hdegree
private theorem projective_points_nonempty_of_irreducible {n : ℕ}
    (V : ProjectiveVariety n) (hV : V.IsIrreducible) : V.points.Nonempty := by
  classical
  by_contra hne
  have hcone : V.affineCone.points ⊆ ({0} : Set (Point n)) := by
    intro x hx
    by_contra hnot
    have hx0 : x ≠ 0 := by simpa using hnot
    have hproj : Projectivization.mk ℂ x hx0 ∈ V.points :=
      (ProjectiveVariety.mem_points_mk_iff V x hx0).2 hx
    exact hne ⟨Projectivization.mk ℂ x hx0, hproj⟩
  have hcoord : ∀ i : Fin n, MvPolynomial.X i ∈ V.ideal := by
    intro i
    change MvPolynomial.X i ∈ V.affineCone.ideal
    rw [← AffineVariety.vanishingIdeal_points V.affineCone,
      MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := by simpa using hcone hx
    subst x
    simp
  have hone : (1 : Poly n) ∈ V.ideal := by
    apply V.isSaturated
    intro i
    exact ⟨1, by simpa using hcoord i⟩
  exact hV.ne_top (V.ideal.eq_top_iff_one.mpr hone)
theorem fa_bezout_projective_cut {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (f : Poly n) (d : ℕ) (hhom : f.IsHomogeneous d)
    (hf : f ∉ V.ideal) (k : ℕ) (hdim : V.dimension = k+1)
    (F : ProjectiveFamily.Family n)
    (hF : ∀ W ∈ F, W.ideal ∈ (V.ideal ⊔ Ideal.span {f}).minimalPrimes) :
    (∀ W ∈ F, W.dimension = k) ∧ ProjectiveFamily.degree F ≤ (d : ℚ) * V.degree := by
  classical
  letI : V.ideal.IsPrime := hV
  have hVne : V.points.Nonempty := projective_points_nonempty_of_irreducible V hV
  have hVconeDim : V.affineCone.dimension = (k+1)+1 := by
    rw [ProjectiveVariety.dimension_cone V hVne, hdim]
  refine ⟨?_, ?_⟩
  · intro W hWF
    have hWcomp : W.affineCone.IsComponentOf
        (V.affineCone.ideal ⊔ Ideal.span {f}) := hF W hWF
    have hWconeDim : W.affineCone.dimension = k+1 :=
      fa_bezout_proper_dimension V.affineCone W.affineCone hV f hf hWcomp
        (k+1) hVconeDim
    have hWne : W.points.Nonempty :=
      projective_points_nonempty_of_irreducible W hWcomp.isPrime
    have hWcone := ProjectiveVariety.dimension_cone W hWne
    omega
  · have hQ : ∀ W : F, W.val.ideal ∈ (V.ideal ⊔ Ideal.span {f}).minimalPrimes := by
      intro W
      exact hF W.val W.property
    have hQi : Function.Injective (fun W : F => W.val.ideal) := by
      intro W₁ W₂ h
      apply Subtype.ext
      exact ProjectiveVariety.ext h
    have hdegreeCone :
        (∑ W : F, OAI.QuarticPowerFree.affineDegree W.val.ideal) ≤
          (f.totalDegree : ℚ) * OAI.QuarticPowerFree.affineDegree V.ideal :=
      OAI.QuarticPowerFree.proper_cut_sum_affineDegree_le V.ideal f hf hVconeDim
        (fun W : F => W.val.ideal) hQ hQi
    have hdegreeNonneg : (0 : ℚ) ≤ V.affineCone.degree :=
      (zero_le_one).trans (V.affineCone.one_le_degree hV.ne_top)
    have hdtotal : (f.totalDegree : ℚ) ≤ (d : ℚ) := by
      exact_mod_cast hhom.totalDegree_le
    have hdegreeCone' :
        (∑ W : F, OAI.QuarticPowerFree.affineDegree W.val.ideal) ≤
          (d : ℚ) * V.affineCone.degree := by
      calc
        _ ≤ (f.totalDegree : ℚ) * V.affineCone.degree := hdegreeCone
        _ ≤ (d : ℚ) * V.affineCone.degree := mul_le_mul_of_nonneg_right hdtotal hdegreeNonneg
    have hsum : ProjectiveFamily.degree F =
        ∑ W : F, OAI.QuarticPowerFree.affineDegree W.val.ideal := by
      calc
        ProjectiveFamily.degree F = ∑ W ∈ F, W.affineCone.degree := by
          unfold ProjectiveFamily.degree
          refine Finset.sum_congr rfl ?_
          intro W hW
          exact (ProjectiveVariety.degree_cone W).symm
        _ = ∑ W : F, W.val.affineCone.degree := by
          rw [Finset.univ_eq_attach]
          exact (Finset.sum_attach F _).symm
        _ = _ := rfl
    rw [← V.degree_cone]
    exact hsum ▸ hdegreeCone'
theorem fa_bezout_zero_dimensional {n : ℕ} (V : AffineVariety n) (hV : V.IsPure 0) :
    V.points.Finite ∧ (V.points.ncard : ℚ) = V.degree := by
  classical
  let F : AffineFamily.Family n := Finset.univ.image
    (fun c : V.Component => c.variety)
  have hFp : AffineFamily.IsPure F 0 := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨c, -, rfl⟩
    exact ⟨AffineVariety.Component.irreducible c, hV c⟩
  have hVarietyEq : V = AffineFamily.locus F := by
    apply (AffineVariety.points_eq_iff V (AffineFamily.locus F)).mp
    rw [AffineVariety.points_components, AffineFamily.points_locus]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hx⟩
      refine ⟨c.variety, ?_, hx⟩
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · rintro ⟨W, hW, hx⟩
      rcases Finset.mem_image.mp hW with ⟨c, -, rfl⟩
      exact ⟨c, hx⟩
  have hdecomp : V.degree = AffineFamily.degree F := by
    calc
      V.degree = (AffineFamily.locus F).degree := congrArg AffineVariety.degree hVarietyEq
      _ = AffineFamily.degree F := AffineFamily.degree_locus F 0 hFp
  have hdata (W : F) : ∃ x : Point n, W.val.points = {x} ∧ W.val.degree = 1 := by
    exact zeroDim_irreducible_data W.val (hFp W.val W.property).1
      (hFp W.val W.property).2
  let pt : F → Point n := fun W => Classical.choose (hdata W)
  have hpt (W : F) : W.val.points = {pt W} ∧ W.val.degree = 1 :=
    Classical.choose_spec (hdata W)
  have hptInj : Function.Injective pt := by
    intro W₁ W₂ h
    apply Subtype.ext
    apply (AffineVariety.points_eq_iff W₁.val W₂.val).mp
    calc
      W₁.val.points = {pt W₁} := (hpt W₁).1
      _ = {pt W₂} := congrArg (fun x : Point n => ({x} : Set (Point n))) h
      _ = W₂.val.points := (hpt W₂).1.symm
  have hfamily : V.points = ⋃ W ∈ F, W.points :=
    (congrArg AffineVariety.points hVarietyEq).trans (AffineFamily.points_locus F)
  have hVpoints : V.points = Set.range pt := by
    rw [hfamily]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨W, hW, hx⟩
      refine ⟨⟨W, hW⟩, ?_⟩
      rw [(hpt ⟨W, hW⟩).1] at hx
      exact (Set.mem_singleton_iff.mp hx).symm
    · rintro ⟨W, rfl⟩
      exact ⟨W.val, W.property, by rw [(hpt W).1]; simp⟩
  have hfinite : V.points.Finite := by
    rw [hVpoints]
    exact Set.finite_range pt
  have hcard : (V.points.ncard : ℚ) = F.card := by
    rw [hVpoints, Set.ncard_range_of_injective hptInj]
    simp
  have hdegree : V.degree = (F.card : ℚ) := by
    rw [hdecomp]
    change AffineFamily.degree F = (F.card : ℚ)
    unfold AffineFamily.degree
    calc
      (∑ W ∈ F, W.degree) = ∑ W ∈ F, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro W hW
        exact (hpt ⟨W, hW⟩).2
      _ = F.card := by simp
  exact ⟨hfinite, hcard.trans hdegree.symm⟩
theorem fa_bezout_components {n c : ℕ} (hc : c ≤ n) (f : Fin c → Poly n)
    (hdegree : ∀ i, 1 ≤ (f i).totalDegree) (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F (n-c))
    (hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span (Set.range f))) :
    (∑ V ∈ F, V.degree) ≤ ∏ i, ((f i).totalDegree : ℚ) :=
  components_core n c hc f hdegree F hF hcomponents
theorem fa_bezout_refined_two {n : ℕ} (hn : 2 ≤ n) (f : Fin 2 → Poly n)
    (hdegree : ∀ i, 1 ≤ (f i).totalDegree) (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F (n-2))
    (hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span (Set.range f))) :
    ∃ m : AffineVariety n → ℕ,
      (∀ V ∈ F, ∀ hV : V.IsIrreducible,
        componentLength (Ideal.span (Set.range f)) V hV = (m V : ℕ∞)) ∧
      (∑ V ∈ F, (m V : ℚ) * V.degree) ≤ ∏ i, ((f i).totalDegree : ℚ) :=
  refined_two_core hn f hdegree F hF hcomponents
theorem fa_bezout_weighted_cut {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (k : ℕ) (hdim : V.dimension = k+1) (f : Poly n) (hf : f ∉ V.ideal)
    (F : AffineFamily.Family n)
    (hF : ∀ W ∈ F, W.IsComponentOf (V.ideal ⊔ Ideal.span {f})) :
    ∃ m : AffineVariety n → ℕ,
      (∀ W ∈ F, ∀ hW : W.IsIrreducible,
        componentLength (V.ideal ⊔ Ideal.span {f}) W hW = (m W : ℕ∞)) ∧
      (∑ W ∈ F, (m W : ℚ) * W.degree) ≤ (f.totalDegree : ℚ) * V.degree := by
  exact weighted_cut_core V hV k hdim f hf F hF
theorem fa_bezout_curve_length {n : ℕ} (C : AffineVariety n) (hC : C.IsIrreducible)
    (hdim : C.dimension = 1) (f : Poly n) (hf : f ∉ C.ideal) (p : Point n) (hp : p ∈ C.points) :
    ∃ length : ℕ, localLengthAt (C.ideal ⊔ Ideal.span {f}) p = (length : ℕ∞) ∧
      (length : ℚ) ≤ (f.totalDegree : ℚ) * C.degree := by
  classical
  by_cases hfp : MvPolynomial.eval p f = 0
  · let J : Ideal (Poly n) := C.ideal ⊔ Ideal.span {f}
    have hfpoint : f ∈ pointIdeal p := by
      change f ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point n))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hfp
    have hJpoint : J ≤ pointIdeal p := by
      apply sup_le
      · intro g hg
        change g ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point n))
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        exact hp g hg
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfpoint)
    letI : (pointIdeal p).IsPrime := (pointIdeal_isMaximal p).isPrime
    obtain ⟨P, hPmin, hPpoint⟩ := Ideal.exists_minimalPrimes_le hJpoint
    let W : AffineVariety n := ⟨P, hPmin.isPrime.isRadical⟩
    have hWcomp : W.IsComponentOf J := hPmin
    have hWdim : W.dimension = 0 :=
      fa_bezout_proper_dimension C W hC f hf hWcomp 0 hdim
    letI : P.IsPrime := hPmin.isPrime
    have hPdim : OAI.QuarticPowerFree.affineDimension P = 0 := hWdim
    have hPmax : P.IsMaximal := OAI.QuarticPowerFree.zeroDim_isMaximal P hPdim
    have hPeq : P = pointIdeal p := hPmax.eq_of_le (pointIdeal_isMaximal p).ne_top hPpoint
    have hpointmin : pointIdeal p ∈ J.minimalPrimes := by
      rw [← hPeq]
      exact hPmin
    let Vp : AffineVariety n := ⟨pointIdeal p, (pointIdeal_isMaximal p).isPrime.isRadical⟩
    have hVp : Vp.IsIrreducible := (pointIdeal_isMaximal p).isPrime
    have hVpdegree : Vp.degree = 1 := by
      change OAI.QuarticPowerFree.affineDegree (pointIdeal p) = 1
      exact affine_point_degree_one p
    have hVpcomp : Vp.IsComponentOf J := hpointmin
    let F : AffineFamily.Family n := {Vp}
    have hF : ∀ W ∈ F, W.IsComponentOf (C.ideal ⊔ Ideal.span {f}) := by
      intro W hW
      have hW' : W = Vp := Finset.mem_singleton.mp hW
      subst W
      exact hVpcomp
    obtain ⟨m, hm, hbound⟩ := fa_bezout_weighted_cut C hC 0 hdim f hf F hF
    have hlength : localLengthAt J p = (m Vp : ℕ∞) := by
      have hcomponent := hm Vp (Finset.mem_singleton_self Vp) hVp
      change Module.length (Localization.AtPrime (pointIdeal p))
          (Localization.AtPrime (pointIdeal p) ⧸
            (C.ideal ⊔ Ideal.span {f}).map
              (algebraMap (Poly n) (Localization.AtPrime (pointIdeal p)))) = _ at hcomponent
      change Module.length (Localization.AtPrime (pointIdeal p))
          (Localization.AtPrime (pointIdeal p) ⧸
            (C.ideal ⊔ Ideal.span {f}).map
              (algebraMap (Poly n) (Localization.AtPrime (pointIdeal p)))) = _
      exact hcomponent
    have hmbound : (m Vp : ℚ) ≤ (f.totalDegree : ℚ) * C.degree := by
      simpa [F, hVpdegree] using hbound
    exact ⟨m Vp, hlength, hmbound⟩
  · have hfpoint : f ∉ pointIdeal p := by
      intro h
      change f ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point n)) at h
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at h
      exact hfp h
    let A : Type := PointLocalRing p
    let K : Ideal A := localizedIdeal (C.ideal ⊔ Ideal.span {f}) p
    have hden : f ∈ (pointIdeal p).primeCompl := by
      simpa only [Ideal.mem_primeCompl_iff] using hfpoint
    have hfunit : IsUnit (algebraMap (Poly n) A f) :=
      IsLocalization.map_units A ⟨f, hden⟩
    have hfinK : algebraMap (Poly n) A f ∈ K := by
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
    have hKtop : K = ⊤ := K.eq_top_of_isUnit_mem hfinK hfunit
    have hzero : localLengthAt (C.ideal ⊔ Ideal.span {f}) p = 0 := by
      change Module.length A (A ⧸ K) = 0
      rw [hKtop]
      exact Module.length_eq_zero
    have hCdegree : (0 : ℚ) ≤ C.degree :=
      (zero_le_one).trans (C.one_le_degree hC.ne_top)
    refine ⟨0, ?_, ?_⟩
    · simpa using hzero
    · exact mul_nonneg (Nat.cast_nonneg _) hCdegree
theorem fa_bezout_relative_points {n : ℕ} (V : AffineVariety n) (u : ℕ)
    (hV : V.IsPure u) (E : Set (Poly n)) (L : ℕ) (hL : 1 ≤ L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (S : Finset (Point n))
    (hS : ∀ x ∈ S, pointIdeal x ∈ (V.ideal ⊔ Ideal.span E).minimalPrimes) :
    (S.card : ℚ) ≤ V.degree * (L : ℚ)^u := by
  exact relative_pure_point_bound V hV E L hL hE S hS
theorem fa_bezout_plane_local_orders (f g : Poly 2) (p : Point 2) (r s : ℕ)
    (hf : OrderAtLeast f p r) (hg : OrderAtLeast g p s) :
    ((r*s : ℕ) : ℕ∞) ≤ localLengthAt (Ideal.span {f, g}) p := by
  by_cases hr0 : r = 0
  · subst r
    simp
  by_cases hs0 : s = 0
  · subst s
    simp
  let R := PointLocalRing p
  let m := IsLocalRing.maximalIdeal R
  let fR := algebraMap (Poly 2) R f
  let gR := algebraMap (Poly 2) R g
  have hf' : fR ∈ m^r := by
    dsimp [m, fR]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal p) R,
      ← Ideal.map_pow (algebraMap (Poly 2) R) (pointIdeal p) r]
    exact Ideal.mem_map_of_mem _ (show f ∈ pointIdeal p^r from hf)
  have hg' : gR ∈ m^s := by
    dsimp [m, gR]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal p) R,
      ← Ideal.map_pow (algebraMap (Poly 2) R) (pointIdeal p) s]
    exact Ideal.mem_map_of_mem _ (show g ∈ pointIdeal p^s from hg)
  have hcut := length_two_order_cut_bound R m fR gR r s (by omega) (by omega) hf' hg'
  have hlocal : localLengthAt (Ideal.span {f,g}) p =
      Module.length R (R ⧸ Ideal.span {fR,gR}) := by
    unfold localLengthAt localizedIdeal
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rw [plane_point_power_length p, plane_point_power_length p,
    plane_point_power_length p, ← hlocal] at hcut
  rw [show r+s-1+1 = r+s by omega, show s-1+1 = s by omega,
    show r-1+1 = r by omega] at hcut
  by_cases htop : localLengthAt (Ideal.span {f,g}) p = ⊤
  · rw [htop]
    exact le_top
  lift localLengthAt (Ideal.span {f,g}) p to ℕ using htop with L hL
  have hcutQ : ((r+s).choose 2 : ℚ) ≤ (s.choose 2 : ℚ)+(r.choose 2 : ℚ)+(L : ℚ) := by
    exact_mod_cast hcut
  have hchoose : ((r+s).choose 2 : ℚ) =
      (s.choose 2 : ℚ)+(r.choose 2 : ℚ)+(r : ℚ)*(s : ℚ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  have hbound : (r : ℚ)*(s : ℚ) ≤ (L : ℚ) := by
    rw [hchoose] at hcutQ
    linarith
  exact_mod_cast hbound
theorem poly_separators_physical {n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin n))) :
    ∀ p ∈ P, ∃ s : Poly n, s.totalDegree ≤ 2 * (OAI.ErdosDistinctDistances.distances P).card ∧
      MvPolynomial.eval (OAI.ErdosDistinctDistances.complexPoint p) s = 1 ∧
      ∀ q ∈ P, q ≠ p → MvPolynomial.eval (OAI.ErdosDistinctDistances.complexPoint q) s = 0 := by
  classical
  intro p hp
  refine ⟨OAI.ErdosDistinctDistances.physicalSeparator P p, ?_, ?_, ?_⟩
  · exact OAI.ErdosDistinctDistances.degree_physicalSeparator P p
  · exact OAI.ErdosDistinctDistances.eval_physicalSeparator_self P p
  · intro q hq hpq
    exact OAI.ErdosDistinctDistances.eval_physicalSeparator_ne hp hq hpq.symm
private noncomputable def componentFamily {n : ℕ} (V : AffineVariety n) :
    AffineFamily.Family n := by
  classical
  exact Finset.univ.image (fun c : V.Component => c.variety)
private theorem componentFamily_pure {n u : ℕ} (V : AffineVariety n)
    (hV : V.IsPure u) : AffineFamily.IsPure (componentFamily V) u := by
  classical
  intro W hW
  rcases Finset.mem_image.mp hW with ⟨c, -, rfl⟩
  exact ⟨AffineVariety.Component.irreducible c, hV c⟩
private theorem componentFamily_locus {n : ℕ} (V : AffineVariety n) :
    V = AffineFamily.locus (componentFamily V) := by
  apply (AffineVariety.points_eq_iff _ _).mp
  rw [AffineVariety.points_components, AffineFamily.points_locus]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨c, hx⟩
    refine ⟨c.variety, ?_, hx⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  · rintro ⟨W, hW, hx⟩
    rcases Finset.mem_image.mp hW with ⟨c, -, rfl⟩
    exact ⟨c, hx⟩
private theorem componentFamily_degree {n u : ℕ} (V : AffineVariety n)
    (hV : V.IsPure u) : V.degree = AffineFamily.degree (componentFamily V) := by
  calc
    V.degree = (AffineFamily.locus (componentFamily V)).degree :=
      congrArg (fun X : AffineVariety n => X.degree) (componentFamily_locus V)
    _ = AffineFamily.degree (componentFamily V) :=
      AffineFamily.degree_locus _ _ (componentFamily_pure V hV)
private theorem affineVariety_dimension_le {n : ℕ} (V : AffineVariety n) :
    V.dimension ≤ n := by
  change V.hilbertPolynomial.natDegree ≤ n
  obtain ⟨Q, hQ, N, hQevent⟩ :=
    OAI.QuarticPowerFree.coordinate_hilbert_eventually_polynomial V.ideal
  have hevent : ∀ᶠ T : ℕ in Filter.atTop,
      Q.eval (T : ℚ) = V.hilbertPolynomial.eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N, hQevent⟩,
      OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal] with T hQT hVQ
    exact hQT.symm.trans hVQ
  have hEq : Q = V.hilbertPolynomial :=
    OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq Q _ hevent
  rw [← hEq]
  exact hQ
private theorem sample_filter_card_le_family_sum {n : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin n))) (V : AffineVariety n)
    (F : AffineFamily.Family n) (hpoints : V.points = ⋃ W ∈ F, W.points) :
    (P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)).card ≤
      ∑ W ∈ F,
        (P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ W)).card := by
  classical
  let S := P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)
  let T : AffineVariety n → Finset (EuclideanSpace ℝ (Fin n)) := fun W =>
    P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ W)
  have hsubset : S ⊆ F.biUnion T := by
    intro p hp
    change p ∈ P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V) at hp
    have hpV := (Finset.mem_filter.mp hp).2
    change OAI.ErdosDistinctDistances.complexPoint p ∈ V.points at hpV
    have hpU : OAI.ErdosDistinctDistances.complexPoint p ∈ ⋃ W ∈ F, W.points := by
      rw [hpoints] at hpV
      exact hpV
    rcases Set.mem_iUnion₂.mp hpU with ⟨W, hW, hpW⟩
    exact Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, hpW⟩⟩
  calc
    S.card ≤ (F.biUnion T).card := Finset.card_le_card hsubset
    _ ≤ ∑ W ∈ F, (T W).card := Finset.card_biUnion_le
private theorem sample_bound_by_dimension (n u : ℕ) :
    ∀ (P : Finset (EuclideanSpace ℝ (Fin n))) (V : AffineVariety n), V.IsPure u →
      ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)).card : ℚ) ≤
        (3 : ℚ)^u * V.degree *
          (1 + (OAI.ErdosDistinctDistances.distances P).card : ℚ)^u := by
  induction u with
  | zero =>
      intro P V hV
      classical
      let S := P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)
      obtain ⟨hfinite, hzero⟩ := fa_bezout_zero_dimensional V hV
      have hcp : Function.Injective (OAI.ErdosDistinctDistances.complexPoint :
          EuclideanSpace ℝ (Fin n) → Point n) := by
        intro p q hpq
        ext i
        exact Complex.ofReal_injective (congrFun hpq i)
      have hsubset :
          OAI.ErdosDistinctDistances.complexPoint '' (S : Set (EuclideanSpace ℝ (Fin n))) ⊆
            V.points := by
        intro z hz
        rcases (Set.mem_image _ _ _).mp hz with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      have hImage :
          (OAI.ErdosDistinctDistances.complexPoint ''
            (S : Set (EuclideanSpace ℝ (Fin n)))).ncard = S.card := by
        rw [Set.ncard_image_of_injective (S : Set (EuclideanSpace ℝ (Fin n))) hcp,
          Set.ncard_coe_finset]
      have hcard : S.card ≤ V.points.ncard := by
        calc
          S.card = (OAI.ErdosDistinctDistances.complexPoint ''
              (S : Set (EuclideanSpace ℝ (Fin n)))).ncard := hImage.symm
          _ ≤ V.points.ncard := Set.ncard_le_ncard hsubset hfinite
      have hcardQ : (S.card : ℚ) ≤ V.degree := by
        have hq : (S.card : ℚ) ≤ (V.points.ncard : ℚ) := by exact_mod_cast hcard
        rw [hzero] at hq
        exact hq
      simpa [S] using hcardQ
  | succ k ih =>
      have hirred : ∀ (P : Finset (EuclideanSpace ℝ (Fin n))) (V : AffineVariety n),
          V.IsIrreducible → V.dimension = k+1 →
          ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)).card : ℚ) ≤
            (3 : ℚ)^(k+1) * V.degree *
              (1 + (OAI.ErdosDistinctDistances.distances P).card : ℚ)^(k+1) := by
        intro P V hV hdim
        classical
        let S := P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)
        by_cases hSempty : S = ∅
        · have hdeg1 : 1 ≤ V.degree := AffineVariety.one_le_degree V hV.ne_top
          have hdeg : 0 ≤ V.degree := (by norm_num : (0 : ℚ) ≤ 1).trans hdeg1
          have hnonneg :
              0 ≤ (3 : ℚ)^(k+1) * V.degree *
                (1 + (OAI.ErdosDistinctDistances.distances P).card : ℚ)^(k+1) := by
            positivity
          simpa [S, hSempty] using hnonneg
        · obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
          have hpP : p ∈ P := (Finset.mem_filter.mp hpS).1
          have hpV : OAI.ErdosDistinctDistances.complexPoint p ∈ V.points :=
            (Finset.mem_filter.mp hpS).2
          obtain ⟨s, hsdeg, hsone, hszero⟩ := poly_separators_physical P p hpP
          have hsnot : s ∉ V.ideal := by
            intro hsI
            have hz := (MvPolynomial.mem_zeroLocus_iff.mp hpV) s hsI
            rw [MvPolynomial.aeval_eq_eval, hsone] at hz
            exact one_ne_zero hz
          let Wfam := componentFamily (AffineVariety.cut V s)
          have hWcomp : ∀ W ∈ Wfam,
              W.IsComponentOf (V.ideal ⊔ Ideal.span {s}) := by
            intro W hW
            rcases Finset.mem_image.mp hW with ⟨c, -, rfl⟩
            change c.val ∈ (V.ideal ⊔ Ideal.span {s}).minimalPrimes
            simpa [AffineVariety.cut, AffineVariety.ofIdeal] using c.property
          have hWdim : ∀ W ∈ Wfam, W.dimension = k := by
            intro W hW
            exact fa_bezout_proper_dimension V W hV s hsnot (hWcomp W hW) k hdim
          have hWpure : AffineFamily.IsPure Wfam k := by
            intro W hW
            rcases Finset.mem_image.mp hW with ⟨c, -, rfl⟩
            exact ⟨AffineVariety.Component.irreducible c, hWdim _ hW⟩
          have hcutPure : (AffineVariety.cut V s).IsPure k := by
            intro c
            have hc : c.variety ∈ Wfam :=
              Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
            exact hWdim c.variety hc
          have hWdegree : AffineFamily.degree Wfam ≤ (s.totalDegree : ℚ) * V.degree :=
            fa_bezout_proper_degree V hV s hsnot Wfam hWcomp k hdim
          have hcutDegree : (AffineVariety.cut V s).degree ≤
              (s.totalDegree : ℚ) * V.degree := by
            calc
              (AffineVariety.cut V s).degree = AffineFamily.degree Wfam :=
                componentFamily_degree _ hcutPure
              _ ≤ (s.totalDegree : ℚ) * V.degree := hWdegree
          let T := P.filter
            (fun q => OAI.ErdosDistinctDistances.complexPoint q ∈ AffineVariety.cut V s)
          have hsubset : S ⊆ insert p T := by
            intro q hq
            by_cases hqp : q = p
            · subst q
              exact Finset.mem_insert_self p T
            · apply Finset.mem_insert.mpr
              right
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, ?_⟩
              have hqV : OAI.ErdosDistinctDistances.complexPoint q ∈ V.points :=
                (Finset.mem_filter.mp hq).2
              have hqsep := hszero q (Finset.mem_filter.mp hq).1 hqp
              have hspan : Ideal.span {s} ≤
                  MvPolynomial.vanishingIdeal ℂ
                    {OAI.ErdosDistinctDistances.complexPoint q} := by
                apply Ideal.span_le.mpr
                intro f hf
                rcases Set.mem_singleton_iff.mp hf with rfl
                change f ∈ MvPolynomial.vanishingIdeal ℂ
                  ({OAI.ErdosDistinctDistances.complexPoint q} : Set (Point n))
                rw [MvPolynomial.mem_vanishingIdeal_iff]
                intro z hz
                have hzq : z = OAI.ErdosDistinctDistances.complexPoint q :=
                  Set.mem_singleton_iff.mp hz
                subst z
                simpa only [MvPolynomial.aeval_eq_eval] using hqsep
              have hqvan : OAI.ErdosDistinctDistances.complexPoint q ∈
                  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
                    {OAI.ErdosDistinctDistances.complexPoint q}) := by
                exact MvPolynomial.zeroLocus_vanishingIdeal_le
                  (V := {OAI.ErdosDistinctDistances.complexPoint q}) (by simp)
              have hqspan : OAI.ErdosDistinctDistances.complexPoint q ∈
                  MvPolynomial.zeroLocus ℂ (Ideal.span {s}) :=
                MvPolynomial.zeroLocus_anti_mono hspan hqvan
              have hqzero : OAI.ErdosDistinctDistances.complexPoint q ∈
                  MvPolynomial.zeroLocus ℂ (V.ideal ⊔ Ideal.span {s}) := by
                rw [MvPolynomial.mem_zeroLocus_iff]
                intro f hf
                rcases Submodule.mem_sup.mp hf with ⟨a, ha, b, hb, hab⟩
                rw [← hab, map_add]
                have h₁ := (MvPolynomial.mem_zeroLocus_iff.mp hqV) a ha
                have h₂ := (MvPolynomial.mem_zeroLocus_iff.mp hqspan) b hb
                simp [h₁, h₂]
              have hqcut : OAI.ErdosDistinctDistances.complexPoint q ∈
                  AffineVariety.cut V s := by
                change OAI.ErdosDistinctDistances.complexPoint q ∈
                  (AffineVariety.ofIdeal (V.ideal ⊔ Ideal.span {s})).points
                rw [AffineVariety.points_ofIdeal]
                exact hqzero
              exact hqcut
          have hcard : S.card ≤ T.card + 1 := by
            calc
              S.card ≤ (insert p T).card := Finset.card_le_card hsubset
              _ ≤ T.card + 1 := Finset.card_insert_le p T
          have hT : (T.card : ℚ) ≤ (3 : ℚ)^k *
              (AffineVariety.cut V s).degree *
                (1 + (OAI.ErdosDistinctDistances.distances P).card : ℚ)^k := by
            simpa [T] using ih P (AffineVariety.cut V s) hcutPure
          let M : ℚ := 1 + (OAI.ErdosDistinctDistances.distances P).card
          have hM : 1 ≤ M := by
            dsimp [M]
            exact le_add_of_nonneg_right (Nat.cast_nonneg _)
          have hdeg1 : 1 ≤ V.degree := AffineVariety.one_le_degree V hV.ne_top
          have hsdegQ : (s.totalDegree : ℚ) ≤ 2 * M := by
            have h : (s.totalDegree : ℚ) ≤
                2 * (OAI.ErdosDistinctDistances.distances P).card := by exact_mod_cast hsdeg
            dsimp [M]
            nlinarith
          have hunit : 1 ≤ (3 : ℚ)^k * V.degree * M^(k+1) := by
            have h₃ : (1 : ℚ) ≤ (3 : ℚ)^k := one_le_pow₀ (by norm_num)
            have hMpow : (1 : ℚ) ≤ M^(k+1) := one_le_pow₀ hM
            calc
              1 = 1 * 1 * 1 := by ring
              _ ≤ (3 : ℚ)^k * V.degree * M^(k+1) := by gcongr
          have hcutScaled :
              (3 : ℚ)^k * (AffineVariety.cut V s).degree * M^k ≤
                (3 : ℚ)^k * ((s.totalDegree : ℚ) * V.degree) * M^k := by
            have h₁ := mul_le_mul_of_nonneg_left hcutDegree (by positivity :
              0 ≤ (3 : ℚ)^k)
            have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ M^k)
            simpa [mul_assoc] using h₂
          have hsepScaled :
              (3 : ℚ)^k * ((s.totalDegree : ℚ) * V.degree) * M^k ≤
                (3 : ℚ)^k * ((2 * M) * V.degree) * M^k := by
            have h₁ := mul_le_mul_of_nonneg_right hsdegQ (by positivity : 0 ≤ V.degree)
            have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (3 : ℚ)^k)
            have h₃ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ M^k)
            simpa [mul_assoc] using h₃
          have hrec :
              1 + (3 : ℚ)^k * (AffineVariety.cut V s).degree * M^k ≤
                (3 : ℚ)^(k+1) * V.degree * M^(k+1) := by
            calc
              _ ≤ 1 + (3 : ℚ)^k * ((s.totalDegree : ℚ) * V.degree) * M^k :=
                by simpa [add_comm] using add_le_add_left hcutScaled 1
              _ ≤ 1 + (3 : ℚ)^k * ((2 * M) * V.degree) * M^k :=
                by simpa [add_comm] using add_le_add_left hsepScaled 1
              _ = 1 + 2 * ((3 : ℚ)^k * V.degree * M^(k+1)) := by
                rw [pow_succ]
                ring
              _ ≤ 3 * ((3 : ℚ)^k * V.degree * M^(k+1)) := by linarith
              _ = (3 : ℚ)^(k+1) * V.degree * M^(k+1) := by
                rw [pow_succ]
                ring
          have hcardQ : (S.card : ℚ) ≤
              1 + (3 : ℚ)^k * (AffineVariety.cut V s).degree * M^k := by
            have hcast : (S.card : ℚ) ≤ (T.card : ℚ) + 1 := by exact_mod_cast hcard
            exact hcast.trans (by simpa [add_comm] using add_le_add_left hT 1)
          have hfinal := hcardQ.trans hrec
          simpa [S, M] using hfinal
      intro P V hV
      classical
      let F := componentFamily V
      have hF : AffineFamily.IsPure F (k+1) := componentFamily_pure V hV
      have hdeg : V.degree = AffineFamily.degree F := componentFamily_degree V hV
      have hpoints : V.points = ⋃ W ∈ F, W.points := by
        rw [componentFamily_locus V]
        exact AffineFamily.points_locus F
      have hcount := sample_filter_card_le_family_sum P V F hpoints
      let M : ℚ := 1 + (OAI.ErdosDistinctDistances.distances P).card
      have hcounts : ∀ W ∈ F,
          ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ W)).card : ℚ) ≤
            (3 : ℚ)^(k+1) * W.degree * M^(k+1) := by
        intro W hW
        have hWdata := hF W hW
        exact hirred P W hWdata.1 hWdata.2
      have hsum :
          ∑ W ∈ F,
            ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ W)).card : ℚ) ≤
          ∑ W ∈ F, (3 : ℚ)^(k+1) * W.degree * M^(k+1) :=
        Finset.sum_le_sum fun W hW => hcounts W hW
      have hsumEq :
          ∑ W ∈ F, (3 : ℚ)^(k+1) * W.degree * M^(k+1) =
            (3 : ℚ)^(k+1) * AffineFamily.degree F * M^(k+1) := by
        calc
          _ = ∑ W ∈ F, ((3 : ℚ)^(k+1) * M^(k+1)) * W.degree := by
            apply Finset.sum_congr rfl
            intro W hW
            ring
          _ = ((3 : ℚ)^(k+1) * M^(k+1)) *
              (∑ W ∈ F, W.degree) := by rw [← Finset.mul_sum]
          _ = (3 : ℚ)^(k+1) * AffineFamily.degree F * M^(k+1) := by
            simp only [AffineFamily.degree]
            ring
      have hcountQ :
          ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)).card : ℚ) ≤
            ∑ W ∈ F,
              ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ W)).card : ℚ) :=
        by exact_mod_cast hcount
      calc
        _ ≤ _ := hcountQ
        _ ≤ _ := hsum
        _ = (3 : ℚ)^(k+1) * V.degree * M^(k+1) := by rw [hsumEq, ← hdeg]
theorem poly_separators_sample_bound (n : ℕ) :
    ∃ C : ℚ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin n)))
      (V : AffineVariety n) (u : ℕ), V.IsPure u →
      ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)).card : ℚ) ≤
        C * V.degree * (1 + (OAI.ErdosDistinctDistances.distances P).card : ℚ)^u := by
  classical
  refine ⟨(3 : ℚ)^n, by positivity, ?_⟩
  intro P V u hV
  let F := componentFamily V
  have hF : AffineFamily.IsPure F u := componentFamily_pure V hV
  have hdegree : V.degree = AffineFamily.degree F := componentFamily_degree V hV
  have hpoints : V.points = ⋃ W ∈ F, W.points := by
    rw [componentFamily_locus V]
    exact AffineFamily.points_locus F
  by_cases hFnonempty : F.Nonempty
  · obtain ⟨W, hW⟩ := hFnonempty
    have hWdata := hF W hW
    have hu : u ≤ n := hWdata.2.symm.trans_le (affineVariety_dimension_le W)
    let M : ℚ := 1 + (OAI.ErdosDistinctDistances.distances P).card
    have hbound := sample_bound_by_dimension n u P V hV
    have hboundM :
        ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V)).card : ℚ) ≤
          (3 : ℚ)^u * V.degree * M^u := by simpa [M] using hbound
    have hdegreeNonneg : 0 ≤ V.degree := by
      rw [hdegree, AffineFamily.degree]
      apply Finset.sum_nonneg
      intro W hW
      exact le_trans (by norm_num)
        (AffineVariety.one_le_degree W (hF W hW).1.ne_top)
    have hpow : (3 : ℚ)^u ≤ (3 : ℚ)^n := pow_le_pow_right₀ (by norm_num) hu
    have hscale :
        (3 : ℚ)^u * V.degree * M^u ≤ (3 : ℚ)^n * V.degree * M^u := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hdegreeNonneg) (by positivity)
    calc
      _ ≤ (3 : ℚ)^u * V.degree * M^u := hboundM
      _ ≤ (3 : ℚ)^n * V.degree * M^u := hscale
      _ = (3 : ℚ)^n * V.degree *
          (1 + (OAI.ErdosDistinctDistances.distances P).card : ℚ)^u := by rfl
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFnonempty
    have hVempty : V.points = ∅ := by
      rw [hpoints]
      simp [hFempty]
    have hSempty :
        P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ V) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpV := (Finset.mem_filter.mp hp).2
      change OAI.ErdosDistinctDistances.complexPoint p ∈ V.points at hpV
      simp [hVempty] at hpV
    have hdegreeZero : V.degree = 0 := by
      rw [hdegree, AffineFamily.degree, hFempty]
      simp
    simp [hSempty, hdegreeZero]
theorem poly_separators_isolation {n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ E : Finset (Poly n),
      (∀ f ∈ E, f.totalDegree ≤ 2 * (1 + (OAI.ErdosDistinctDistances.distances P).card) + 1) ∧
      MvPolynomial.zeroLocus ℂ (Ideal.span (E : Set (Poly n))) =
        OAI.ErdosDistinctDistances.complexPoint '' (P : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  refine ⟨OAI.ErdosDistinctDistances.isolationPolynomials P, ?_, ?_⟩
  · intro f hf
    have h := OAI.ErdosDistinctDistances.degree_isolationPolynomials
      (f := f) (by simpa using hf)
    omega
  · ext z
    rw [MvPolynomial.zeroLocus_span]
    simpa only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      MvPolynomial.aeval_eq_eval] using
      (OAI.ErdosDistinctDistances.isolation_zero_iff P z)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackD.CurveSections
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem component_family_locus (V : AffineVariety d) :
    AffineFamily.locus (Finset.univ.image (fun W : V.Component => W.variety)) = V := by
  apply (AffineVariety.points_eq_iff _ _).mp
  rw [AffineFamily.points_locus, AffineVariety.points_components V]
  ext x
  simp
theorem proper_curve_section (Y : AffineVariety d) (hY : IsCurve Y)
    (f : Poly d) (hf : f ∉ Y.ideal) :
    (Y.cut f).points.Finite ∧
      ((Y.cut f).points.ncard : ℚ) ≤ (f.totalDegree : ℚ) * Y.degree := by
  let V := Y.cut f
  have hcomponent (W : V.Component) : W.variety.IsComponentOf
      (Y.ideal ⊔ Ideal.span {f}) := by
    change W.val ∈ (Y.ideal ⊔ Ideal.span {f}).minimalPrimes
    simpa only [AffineVariety.IsComponentOf, V, AffineVariety.cut,
      AffineVariety.ofIdeal, Ideal.radical_minimalPrimes] using W.property
  have hpure : V.IsPure 0 := by
    intro W
    exact TrackA.fa_bezout_proper_dimension Y W.variety hY.1 f hf
      (hcomponent W) 0 hY.2
  obtain ⟨hfin, hcard⟩ := TrackA.fa_bezout_zero_dimensional V hpure
  let F : AffineFamily.Family d := Finset.univ.image (fun W : V.Component => W.variety)
  have hF : AffineFamily.IsPure F 0 := by
    intro W hW
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨A.irreducible, hpure A⟩
  have hFc : ∀ W ∈ F, W.IsComponentOf (Y.ideal ⊔ Ideal.span {f}) := by
    intro W hW
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hW
    exact hcomponent A
  have hdegree : V.degree = AffineFamily.degree F := by
    have heq : AffineFamily.locus F = V := component_family_locus V
    rw [← heq]
    exact AffineFamily.degree_locus F 0 hF
  refine ⟨hfin, ?_⟩
  rw [hcard, hdegree]
  exact TrackA.fa_bezout_proper_degree Y hY.1 f hf F hFc 0 hY.2
theorem covectorPoly_degree_le_one (f : Point d →ₗ[ℂ] ℂ) (y : Point d) :
    (covectorPoly f y).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
theorem planar_line_equation (L : AffineSubspace ℂ (Point 2))
    (hL : Module.finrank ℂ L.direction = 1) :
    ∃ f : Poly 2, f.totalDegree ≤ 1 ∧
      ∀ x : Point 2, MvPolynomial.eval x f = 0 ↔ x ∈ L := by
  have hne : (L : Set (Point 2)).Nonempty := by
    apply L.nonempty_iff_ne_bot.mpr
    intro h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hL
    norm_num at hL
  obtain ⟨y, hy⟩ := hne
  have htop : L.direction ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at hL
    norm_num [Point] at hL
  have hex : ∃ w : Point 2, w ∉ L.direction := by
    by_contra h
    push Not at h
    apply htop
    exact top_unique (fun w _ => h w)
  obtain ⟨w, hw⟩ := hex
  obtain ⟨lam, hlam, hmap⟩ := L.direction.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hzero : ∀ u ∈ L.direction, lam u = 0 := by
    intro u hu
    have hm : lam u ∈ L.direction.map lam := Submodule.mem_map.mpr ⟨u, hu, rfl⟩
    simpa only [hmap, Submodule.mem_bot] using hm
  have hlam0 : lam ≠ 0 := by
    intro h
    simpa [h] using hlam
  have hdimker : Module.finrank ℂ (LinearMap.ker lam) = 1 := by
    have h : Module.finrank ℂ (LinearMap.ker lam) + 1 = 2 := by
      simpa [Point] using Module.Dual.finrank_ker_add_one_of_ne_zero hlam0
    omega
  have hker : L.direction = LinearMap.ker lam :=
    Submodule.eq_of_le_of_finrank_eq (fun u hu => hzero u hu) (hL.trans hdimker.symm)
  refine ⟨covectorPoly lam y, covectorPoly_degree_le_one lam y, ?_⟩
  intro x
  rw [eval_covectorPoly]
  change x - y ∈ LinearMap.ker lam ↔ x ∈ L
  rw [← hker]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hy x
theorem planar_curve_line_intersection (Y : AffineVariety 2) (hY : IsCurve Y)
    (L : AffineSubspace ℂ (Point 2)) (hL : Module.finrank ℂ L.direction = 1)
    (hproper : ¬ Y.points ⊆ L) :
    (Y.points ∩ (L : Set (Point 2))).Finite ∧
      ((Y.points ∩ (L : Set (Point 2))).ncard : ℝ) ≤ (Y.degree : ℝ) := by
  obtain ⟨f, hdegree, hline⟩ := planar_line_equation L hL
  have hf : f ∉ Y.ideal := by
    intro hf
    apply hproper
    intro x hx
    exact (hline x).mp ((mem_ideal_iff_eval_zero Y f).mp hf x hx)
  have heq : (Y.cut f).points = Y.points ∩ (L : Set (Point 2)) := by
    ext x
    rw [AffineVariety.cut, AffineVariety.points_ofIdeal]
    constructor
    · intro hx
      refine ⟨fun g hg => hx g (Ideal.mem_sup_left hg), (hline x).mp ?_⟩
      exact hx f (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
    · rintro ⟨hx, hxL⟩ g hg
      have hI : Y.ideal ⊔ Ideal.span {f} ≤
          MvPolynomial.vanishingIdeal ℂ {x} := by
        apply sup_le
        · intro a ha z hz
          have hz' : z = x := Set.mem_singleton_iff.mp hz
          subst z
          exact hx a ha
        · apply Ideal.span_le.mpr
          intro a ha z hz
          have ha' : a = f := Set.mem_singleton_iff.mp ha
          subst a
          have hz' : z = x := Set.mem_singleton_iff.mp hz
          subst z
          exact (hline x).mpr hxL
      exact hI hg x (Set.mem_singleton x)
  obtain ⟨hfin, hcard⟩ := proper_curve_section Y hY f hf
  rw [heq] at hfin hcard
  refine ⟨hfin, ?_⟩
  have hnonneg : 0 ≤ Y.degree := (Y.one_le_degree hY.1.ne_top).trans' (by norm_num)
  have hbound : ((Y.points ∩ (L : Set (Point 2))).ncard : ℚ) ≤ Y.degree := by
    apply hcard.trans
    have hdegQ : (f.totalDegree : ℚ) ≤ 1 := by exact_mod_cast hdegree
    simpa using mul_le_mul_of_nonneg_right hdegQ hnonneg
  exact_mod_cast hbound
end
end DistinctDistances.TrackD
end

-- DistinctDistances.Bridges.CurveSamples
noncomputable section
namespace DistinctDistances.Bridges
open scoped Classical
noncomputable section
theorem irreducible_isPure {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible) :
    V.IsPure V.dimension := by
  letI : V.ideal.IsPrime := hV
  intro W
  have hW : W.val = V.ideal := by
    simpa only [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] using W.property
  have he : W.variety = V := AffineVariety.ext hW
  rw [he]
theorem curve_sample_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (TrackD.Pt d)) (Y : AffineVariety d),
      TrackD.IsCurve Y →
      (TrackD.massOn P Y.points : ℝ) ≤ C * (Y.degree : ℝ) * TrackD.cfgM P := by
  obtain ⟨C, hC, hbound⟩ := TrackA.poly_separators_sample_bound d
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  intro P Y hY
  have hpure : Y.IsPure 1 := by
    simpa only [hY.2] using irreducible_isPure Y hY.1
  have h := hbound P Y 1 hpure
  have hq :
      ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ Y)).card : ℚ) ≤
        C * Y.degree * (1 + ((OAI.ErdosDistinctDistances.distances P).card : ℚ)) := by
    simpa only [pow_one] using h
  have hr :
      ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ Y)).card : ℝ) ≤
        (C : ℝ) * (Y.degree : ℝ) *
          (1 + ((OAI.ErdosDistinctDistances.distances P).card : ℝ)) := by
    exact_mod_cast hq
  change ((P.filter (fun p => OAI.ErdosDistinctDistances.complexPoint p ∈ Y)).card : ℝ) ≤
    (C : ℝ) * (Y.degree : ℝ) * ((distinctDistances P : ℝ) + 1)
  simpa only [distinctDistances, distanceSet, OAI.ErdosDistinctDistances.distances, add_comm]
    using hr
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.CurveComponents
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
theorem curve_eq_of_infinite_subvariety {n : ℕ} (V W : AffineVariety n)
    (hV : V.IsIrreducible) (hdim : V.dimension = 1) (hW : W.IsIrreducible)
    (hVW : V.ideal ≤ W.ideal) (hinfinite : W.points.Infinite) : V = W := by
  classical
  apply AffineVariety.ext
  by_contra hne
  obtain ⟨f, hfW, hfV⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hVW hne)
  let : W.ideal.IsPrime := hW
  obtain ⟨P, hP, hPW⟩ := Ideal.exists_minimalPrimes_le
    (sup_le hVW (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfW)))
  let Y : AffineVariety n := ⟨P, hP.isPrime.isRadical⟩
  have hY : Y.IsIrreducible := hP.isPrime
  have hYdim : Y.dimension = 0 := TrackA.fa_bezout_proper_dimension V Y hV f hfV hP 0 hdim
  have hpure : Y.IsPure 0 := by
    simpa only [hYdim] using irreducible_isPure Y hY
  have hfinite := (TrackA.fa_bezout_zero_dimensional Y hpure).1
  have hsubset : W.points ⊆ Y.points := MvPolynomial.zeroLocus_anti_mono hPW
  exact hinfinite (hfinite.subset hsubset)
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.CommonLineComponents
noncomputable section
namespace DistinctDistances.Bridges
open UniqueFactorizationMonoid
noncomputable section
theorem prime_divisor_mem (P : Ideal (Poly 3)) (hP : P.IsPrime) (f : Poly 3)
    (hf : f ≠ 0) (hmem : f ∈ P) : ∃ p : Poly 3, Prime p ∧ p ∣ f ∧ p ∈ P := by
  classical
  let : StrongNormalizationMonoid (Poly 3) := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hprod : (normalizedFactors f).prod ∈ P :=
    P.mem_of_dvd (prod_normalizedFactors hf).symm.dvd hmem
  obtain ⟨p, hpf, hpP⟩ := (hP.multiset_prod_mem_iff_exists_mem (normalizedFactors f)).mp hprod
  exact ⟨p, prime_of_normalized_factor p hpf, dvd_of_mem_normalizedFactors hpf, hpP⟩
theorem complex_common_line_component (f g : Poly 3) (hf : f ≠ 0)
    (hcop : IsRelPrime f g) (l : TrackC.Line 3)
    (hfl : f ∈ (realLineLift l).ideal) (hgl : g ∈ (realLineLift l).ideal) :
    (realLineLift l).IsComponentOf (Ideal.span {f, g}) := by
  classical
  let V := realLineLift l
  let : V.ideal.IsPrime := realLineLift_irreducible l
  have hIV : Ideal.span ({f, g} : Set (Poly 3)) ≤ V.ideal :=
    Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨hfl, hgl⟩)
  obtain ⟨R, hR, hRV⟩ := Ideal.exists_minimalPrimes_le hIV
  let : R.IsPrime := hR.isPrime
  have hfR : f ∈ R := hR.le (Ideal.subset_span (by simp))
  have hgR : g ∈ R := hR.le (Ideal.subset_span (by simp))
  obtain ⟨p, hp, hpf, hpR⟩ := prime_divisor_mem R hR.isPrime f hf hfR
  let hpideal : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  let X := primeHypersurface p hpideal
  have hX : X.IsIrreducible := hpideal
  have hXdim : X.dimension = 2 := primeHypersurface_dimension p hpideal hp.ne_zero
    (totalDegree_pos_of_not_isUnit p hp.ne_zero hp.not_isUnit)
  have hgX : g ∉ X.ideal := by
    intro hgP
    exact hp.not_isUnit (hcop hpf (Ideal.mem_span_singleton.mp hgP))
  have hcutR : X.ideal ⊔ Ideal.span {g} ≤ R :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpR))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgR))
  obtain ⟨Q, hQ, hQR⟩ := Ideal.exists_minimalPrimes_le hcutR
  let Y : AffineVariety 3 := ⟨Q, hQ.isPrime.isRadical⟩
  have hY : Y.IsIrreducible := hQ.isPrime
  have hYdim : Y.dimension = 1 :=
    TrackA.fa_bezout_proper_dimension X Y hX g hgX hQ 1 hXdim
  have hYV : Y = V := curve_eq_of_infinite_subvariety Y V hY hYdim
    (realLineLift_irreducible l) (hQR.trans hRV) (realLineLift_points_infinite l)
  have hQV : Q = V.ideal := congrArg AffineVariety.ideal hYV
  have hRVeq : R = V.ideal := le_antisymm hRV (hQV ▸ hQR)
  change V.ideal ∈ (Ideal.span {f, g}).minimalPrimes
  rw [← hRVeq]
  exact hR
theorem real_common_line_components (f g : TrackC.Poly 3) (hf : f ≠ 0) (_hg : g ≠ 0)
    (hcop : IsRelPrime f g) :
    ∃ lift : TrackC.Line 3 → AffineVariety 3, Function.Injective lift ∧
      ∀ l : TrackC.Line 3, TrackC.onPolynomial f l → TrackC.onPolynomial g l →
        (lift l).IsComponentOf (Ideal.span
          {MvPolynomial.map (algebraMap ℝ ℂ) f, MvPolynomial.map (algebraMap ℝ ℂ) g}) ∧
        (lift l).dimension = 1 ∧ (lift l).degree = 1 := by
  refine ⟨realLineLift, realLineLift_injective, ?_⟩
  intro l hfl hgl
  have hmapinj : Function.Injective
      (MvPolynomial.map (algebraMap ℝ ℂ) : TrackC.Poly 3 → Poly 3) :=
    MvPolynomial.map_injective _ Complex.ofReal_injective
  have hfmap : MvPolynomial.map (algebraMap ℝ ℂ) f ≠ 0 :=
    fun hz => hf (hmapinj (hz.trans (map_zero _).symm))
  exact ⟨complex_common_line_component _ _ hfmap (real_coprimality f g hcop) l
      (realLineLift_onPolynomial l f hfl) (realLineLift_onPolynomial l g hgl),
    realLineLift_dimension_degree l⟩
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.BezoutComponents
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators
noncomputable section
theorem card_degree_one_components (f g : Poly 3)
    (hf : 1 ≤ f.totalDegree) (hg : 1 ≤ g.totalDegree)
    (F : AffineFamily.Family 3) (hF : AffineFamily.IsPure F 1)
    (hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span {f, g}))
    (hdegree : ∀ V ∈ F, V.degree = 1) :
    (F.card : ℚ) ≤ (f.totalDegree : ℚ) * g.totalDegree := by
  classical
  let fs : Fin 2 → Poly 3 := ![f, g]
  have hfs : ∀ i, 1 ≤ (fs i).totalDegree := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hspan : Ideal.span (Set.range fs) = Ideal.span ({f, g} : Set (Poly 3)) := by
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  have hcomps : ∀ V ∈ F, V.IsComponentOf (Ideal.span (Set.range fs)) := by
    simpa only [hspan] using hcomponents
  calc
    (F.card : ℚ) = ∑ V ∈ F, (1 : ℚ) := by simp
    _ = ∑ V ∈ F, V.degree := by
      apply Finset.sum_congr rfl
      intro V hV
      exact (hdegree V hV).symm
    _ ≤ ∏ i, ((fs i).totalDegree : ℚ) :=
      TrackA.fa_bezout_components (n := 3) (c := 2) (by decide) fs hfs F hF hcomps
    _ = (f.totalDegree : ℚ) * g.totalDegree := by simp [fs, Fin.prod_univ_two]
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.RealCommonLines
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
theorem real_totalDegree_map (f : TrackC.Poly 3) :
    (MvPolynomial.map (algebraMap ℝ ℂ) f).totalDegree = f.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective f (f := algebraMap ℝ ℂ) Complex.ofReal_injective]
theorem coprime_common_lines_real (f g : TrackC.Poly 3) (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : IsRelPrime f g) :
    TrackC.FiniteCardBound {l : TrackC.Line 3 | TrackC.onPolynomial f l ∧ TrackC.onPolynomial g l}
      ((f.totalDegree : ℝ) * g.totalDegree) := by
  classical
  let S : Set (TrackC.Line 3) := {l | TrackC.onPolynomial f l ∧ TrackC.onPolynomial g l}
  by_cases hS : S.Nonempty
  · obtain ⟨lift, hinj, hlift⟩ := real_common_line_components f g hf hg hcop
    obtain ⟨l₀, hl₀⟩ := hS
    let fc := MvPolynomial.map (algebraMap ℝ ℂ) f
    let gc := MvPolynomial.map (algebraMap ℝ ℂ) g
    have hmapinj : Function.Injective
        (MvPolynomial.map (algebraMap ℝ ℂ) : TrackC.Poly 3 → Poly 3) :=
      MvPolynomial.map_injective _ Complex.ofReal_injective
    have hfc : fc ≠ 0 := fun hz => hf (hmapinj (hz.trans (map_zero _).symm))
    have hgc : gc ≠ 0 := fun hz => hg (hmapinj (hz.trans (map_zero _).symm))
    have hcomp₀ := (hlift l₀ hl₀.1 hl₀.2).1
    have hfc_mem : fc ∈ (lift l₀).ideal := hcomp₀.le (Ideal.subset_span (by simp [fc]))
    have hgc_mem : gc ∈ (lift l₀).ideal := hcomp₀.le (Ideal.subset_span (by simp [gc]))
    have hfc_unit : ¬ IsUnit fc := fun hu => hcomp₀.isPrime.ne_top
      ((lift l₀).ideal.eq_top_of_isUnit_mem hfc_mem hu)
    have hgc_unit : ¬ IsUnit gc := fun hu => hcomp₀.isPrime.ne_top
      ((lift l₀).ideal.eq_top_of_isUnit_mem hgc_mem hu)
    have hfcdeg : 1 ≤ fc.totalDegree :=
      Nat.succ_le_of_lt (totalDegree_pos_of_not_isUnit fc hfc hfc_unit)
    have hgcdeg : 1 ≤ gc.totalDegree :=
      Nat.succ_le_of_lt (totalDegree_pos_of_not_isUnit gc hgc hgc_unit)
    have hfinitebound (L : Finset (TrackC.Line 3)) (hL : (L : Set (TrackC.Line 3)) ⊆ S) :
        (L.card : ℝ) ≤ (f.totalDegree : ℝ) * g.totalDegree := by
      let F := L.image lift
      have hF : AffineFamily.IsPure F 1 := by
        intro V hV
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hV
        have hdata := hlift l (hL hl).1 (hL hl).2
        exact ⟨hdata.1.isPrime, hdata.2.1⟩
      have hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span {fc, gc}) := by
        intro V hV
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hV
        exact (hlift l (hL hl).1 (hL hl).2).1
      have hdegree : ∀ V ∈ F, V.degree = 1 := by
        intro V hV
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hV
        exact (hlift l (hL hl).1 (hL hl).2).2.2
      have hb := card_degree_one_components fc gc hfcdeg hgcdeg F hF hcomponents hdegree
      have hcard : F.card = L.card := Finset.card_image_of_injective L hinj
      rw [hcard, real_totalDegree_map f, real_totalDegree_map g] at hb
      exact_mod_cast hb
    have hfinite : S.Finite := by
      by_contra hinfinite
      obtain ⟨L, hL, hcard⟩ := Set.Infinite.exists_subset_card_eq hinfinite
        (f.totalDegree * g.totalDegree + 1)
      have hb : L.card ≤ f.totalDegree * g.totalDegree := by
        exact_mod_cast hfinitebound L hL
      omega
    refine ⟨hfinite, ?_⟩
    rw [Set.ncard_eq_toFinset_card S hfinite]
    exact hfinitebound hfinite.toFinset (fun l hl => hfinite.mem_toFinset.mp hl)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hfinite : S.Finite := by
      rw [he]
      exact Set.finite_empty
    refine ⟨hfinite, ?_⟩
    change (S.ncard : ℝ) ≤ (f.totalDegree : ℝ) * g.totalDegree
    rw [he, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackA.CurveHilbertSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open Filter
open scoped Classical
theorem curve_hilbert_double_order_bound (R : Type*) [CommRing R] (m : Ideal R) (a : R)
    (ha : a ∈ m^2) (L : ℕ)
    (hlen : Module.length R (R ⧸ Ideal.span {a}) = (L : ℕ∞))
    (P : Polynomial ℚ) (hdeg : P.natDegree ≤ 1) (N : ℕ)
    (hP : ∀ t ≥ N, ∃ v : ℕ,
      Module.length R (R ⧸ m^(t+1)) = (v : ℕ∞) ∧ P.eval (t : ℚ) = (v : ℚ)) :
    2 * P.coeff 1 ≤ (L : ℚ) := by
  have hlength (j : ℕ) : Module.length R (R ⧸ m^(2*j)) ≤ (j : ℕ∞)*(L : ℕ∞) := by
    have hpow : a^j ∈ m^(2*j) := by
      simpa only [← pow_mul] using Ideal.pow_mem_pow ha j
    have hsub : Ideal.span {a^j} ≤ m^(2*j) := Ideal.span_le.mpr (by
      intro b hb
      rcases Set.mem_singleton_iff.mp hb with rfl
      exact hpow)
    calc
      Module.length R (R ⧸ m^(2*j)) ≤ Module.length R (R ⧸ Ideal.span {a^j}) :=
        Module.length_le_of_surjective (Submodule.factor hsub) (Submodule.factor_surjective hsub)
      _ ≤ (j : ℕ∞) * Module.length R (R ⧸ Ideal.span {a}) := curve_length_span_pow_le R a j
      _ = (j : ℕ∞)*(L : ℕ∞) := by rw [hlen]
  let P₂ : Polynomial ℚ := (Polynomial.taylor (-1) P).comp (Polynomial.C 2 * Polynomial.X)
  let Q : Polynomial ℚ := Polynomial.C (L : ℚ) * Polynomial.X
  have hTaylor : (Polynomial.taylor (-1) P).natDegree ≤ 1 := by simpa using hdeg
  have hArg : (Polynomial.C (2 : ℚ)*Polynomial.X).natDegree ≤ 1 := by
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have hP₂ : P₂.natDegree ≤ 1 :=
    Polynomial.natDegree_comp_le.trans
      (((Nat.mul_le_mul_left _ hArg).trans_eq (Nat.mul_one _)).trans hTaylor)
  have hQ : Q.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simp)
  have hle : ∀ᶠ j : ℕ in atTop, P₂.eval (j : ℚ) ≤ Q.eval (j : ℚ) := by
    apply eventually_atTop.mpr
    refine ⟨N+1, ?_⟩
    intro j hj
    obtain ⟨v, hv, hvP⟩ := hP (2*j-1) (by omega)
    have hExp : 2*j-1+1 = 2*j := by omega
    rw [hExp] at hv
    have hb := hlength j
    rw [hv] at hb
    have hbQ : (v : ℚ) ≤ (j : ℚ)*(L : ℚ) := by exact_mod_cast hb
    have hcast : ((2*j-1 : ℕ) : ℚ) = 2*(j : ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*j)]
      push_cast
      rfl
    have heval : P₂.eval (j : ℚ) = P.eval ((2*j-1 : ℕ) : ℚ) := by
      simp only [P₂, Polynomial.eval_comp, Polynomial.taylor_eval, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [hcast]
      congr 1
      ring
    rw [heval, hvP]
    simpa [Q, Polynomial.eval_mul, mul_comm] using hbQ
  have hc := OAI.QuarticPowerFree.coeff_le_of_eventually_nat_eval_le P₂ Q 1 hP₂ hQ hle
  dsimp [P₂, Q] at hc
  rw [Polynomial.comp_C_mul_X_coeff,
    OAI.QuarticPowerFree.coeff_taylor_high P (-1) 1 hdeg] at hc
  simpa [mul_comm] using hc
theorem curve_double_order_length_core {n : ℕ} (C : AffineVariety n)
    (hC : C.IsIrreducible) (hdim : C.dimension = 1) (p : Point n) (hp : p ∈ C.points)
    (f : Poly n) (hf : f ∉ C.ideal)
    (horder : localClass C p f ∈ carrierMaximalIdeal C p ^ 2) :
    ∃ length : ℕ, localLengthAt (C.ideal ⊔ Ideal.span {f}) p = (length : ℕ∞) ∧
      2*C.multiplicity p ≤ (length : ℚ) := by
  letI : CommRing (CarrierLocalRing C p) :=
    { __ := (inferInstance : Ring (CarrierLocalRing C p))
      mul_comm := fun a b => mul_comm a b }
  obtain ⟨length, hlength, _⟩ := fa_bezout_curve_length C hC hdim f hf p hp
  have hlen : Module.length (CarrierLocalRing C p)
      (CarrierLocalRing C p ⧸ Ideal.span {localClass C p f}) = (length : ℕ∞) := by
    rwa [curve_cut_length_carrier] at hlength
  have hdim' : C.localDimension p = 1 :=
    (C.localDimension_eq_dimension p hC hp).trans hdim
  have hdeg : (C.localHilbertPolynomial p).natDegree ≤ 1 := by
    simpa only [AffineVariety.localDimension] using hdim'.le
  obtain ⟨N, hN⟩ := (C.localHilbert_eventually_polynomial p).choose_spec.2
  have hvalues : ∀ t ≥ N, ∃ v : ℕ,
      Module.length (CarrierLocalRing C p)
        (CarrierLocalRing C p ⧸ carrierMaximalIdeal C p ^ (t+1)) = (v : ℕ∞) ∧
      (C.localHilbertPolynomial p).eval (t : ℚ) = (v : ℚ) := by
    intro t ht
    obtain ⟨v, hv, hPv⟩ := hN t ht
    exact ⟨v, (curve_localHilbert_carrier C p t).symm.trans hv, hPv⟩
  have hbound : 2*(C.localHilbertPolynomial p).coeff 1 ≤ (length : ℚ) :=
    curve_hilbert_double_order_bound (CarrierLocalRing C p)
    (carrierMaximalIdeal C p) (localClass C p f) horder length hlen
    (C.localHilbertPolynomial p) hdeg N hvalues
  refine ⟨length, hlength, ?_⟩
  simpa [AffineVariety.multiplicity, hdim'] using hbound
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RetractionLengthAux
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open MvPolynomial
theorem pointIdeal_eq_comap_of_eval {n m : ℕ} (φ : Poly n →ₐ[ℂ] Poly m)
    (a : Point n) (y : Point m) (h : ∀ f, eval y (φ f) = eval a f) :
    pointIdeal a = (pointIdeal y).comap φ.toRingHom := by
  ext f
  change f ∈ vanishingIdeal ℂ ({a} : Set (Point n)) ↔
    φ f ∈ vanishingIdeal ℂ ({y} : Set (Point m))
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
  change eval a f = 0 ↔ eval y (φ f) = 0
  rw [h]
theorem localized_hilbert_ideal_map_le {n m : ℕ} (Z : AffineVariety n) (W : AffineVariety m)
    (φ : Poly n →ₐ[ℂ] Poly m) (a : Point n) (y : Point m)
    (hφa : ∀ f, eval y (φ f) = eval a f) (hφZ : ∀ f ∈ Z.ideal, φ f ∈ W.ideal) (t : ℕ) :
    (localizedIdeal (Z.ideal ⊔ pointIdeal a ^ (t+1)) a).map
        (Localization.localRingHom (pointIdeal a) (pointIdeal y) φ.toRingHom
          (pointIdeal_eq_comap_of_eval φ a y hφa)) ≤
      localizedIdeal (W.ideal ⊔ pointIdeal y ^ (t+1)) y := by
  let Φ := Localization.localRingHom (pointIdeal a) (pointIdeal y) φ.toRingHom
    (pointIdeal_eq_comap_of_eval φ a y hφa)
  have hcomp : Φ.comp (algebraMap (Poly n) (PointLocalRing a)) =
      (algebraMap (Poly m) (PointLocalRing y)).comp φ.toRingHom :=
    RingHom.ext fun f => Localization.localRingHom_to_map (pointIdeal a) (pointIdeal y)
      φ.toRingHom (pointIdeal_eq_comap_of_eval φ a y hφa) f
  unfold localizedIdeal
  rw [Ideal.map_map, hcomp, ← Ideal.map_map]
  apply Ideal.map_mono
  rw [Ideal.map_sup, Ideal.map_pow]
  apply sup_le_sup
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    exact hφZ f hf
  · apply Ideal.pow_right_mono
    rw [Ideal.map_le_iff_le_comap, pointIdeal_eq_comap_of_eval φ a y hφa]
theorem localHilbert_eq_of_retraction {n m : ℕ} (Z : AffineVariety n) (W : AffineVariety m)
    (φ : Poly n →ₐ[ℂ] Poly m) (ψ : Poly m →ₐ[ℂ] Poly n) (hφψ : ∀ g, φ (ψ g) = g)
    (a : Point n) (y : Point m)
    (hφa : ∀ f, eval y (φ f) = eval a f) (hψy : ∀ g, eval a (ψ g) = eval y g)
    (hφZ : ∀ f ∈ Z.ideal, φ f ∈ W.ideal) (hψW : ∀ g ∈ W.ideal, ψ g ∈ Z.ideal)
    (hret : ∀ f, ψ (φ f) - f ∈ Z.ideal) (t : ℕ) :
    Z.localHilbert a t = W.localHilbert y t := by
  let Ra := PointLocalRing a
  let Ry := PointLocalRing y
  let Ja := localizedIdeal (Z.ideal ⊔ pointIdeal a ^ (t+1)) a
  let Jy := localizedIdeal (W.ideal ⊔ pointIdeal y ^ (t+1)) y
  let Φ : Ra →+* Ry := Localization.localRingHom (pointIdeal a) (pointIdeal y) φ.toRingHom
    (pointIdeal_eq_comap_of_eval φ a y hφa)
  let Ψ : Ry →+* Ra := Localization.localRingHom (pointIdeal y) (pointIdeal a) ψ.toRingHom
    (pointIdeal_eq_comap_of_eval ψ y a hψy)
  have hΦ (f : Poly n) : Φ (algebraMap (Poly n) Ra f) = algebraMap (Poly m) Ry (φ f) :=
    Localization.localRingHom_to_map _ _ _ _ _
  have hΨ (g : Poly m) : Ψ (algebraMap (Poly m) Ry g) = algebraMap (Poly n) Ra (ψ g) :=
    Localization.localRingHom_to_map _ _ _ _ _
  have hΦJ : Ja ≤ Jy.comap Φ :=
    Ideal.map_le_iff_le_comap.mp (localized_hilbert_ideal_map_le Z W φ a y hφa hφZ t)
  have hΨJ : Jy ≤ Ja.comap Ψ :=
    Ideal.map_le_iff_le_comap.mp (localized_hilbert_ideal_map_le W Z ψ y a hψy hψW t)
  let Φq : Ra ⧸ Ja →+* Ry ⧸ Jy := Ideal.quotientMap Jy Φ hΦJ
  let Ψq : Ry ⧸ Jy →+* Ra ⧸ Ja := Ideal.quotientMap Ja Ψ hΨJ
  have hΦΨ : Φq.comp Ψq = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (pointIdeal y).primeCompl
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change Φq (Ψq (Ideal.Quotient.mk Jy (algebraMap (Poly m) Ry g))) =
      Ideal.Quotient.mk Jy (algebraMap (Poly m) Ry g)
    rw [Ideal.quotientMap_mk, hΨ, Ideal.quotientMap_mk, hΦ, hφψ]
  have hΨΦ : Ψq.comp Φq = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (pointIdeal a).primeCompl
    have hmem (f : Poly n) : algebraMap (Poly n) Ra (ψ (φ f)) - algebraMap (Poly n) Ra f ∈ Ja := by
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (hret f))
    refine RingHom.ext fun f => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change Ψq (Φq (Ideal.Quotient.mk Ja (algebraMap (Poly n) Ra f))) =
      Ideal.Quotient.mk Ja (algebraMap (Poly n) Ra f)
    rw [Ideal.quotientMap_mk, hΦ, Ideal.quotientMap_mk, hΨ]
    exact Ideal.Quotient.eq.mpr (hmem f)
  let e : (Ra ⧸ Ja) ≃+* (Ry ⧸ Jy) := RingEquiv.ofRingHom Φq Ψq hΦΨ hΨΦ
  have hsmul (c : ℂ) (x : Ra ⧸ Ja) : e (c • x) = c • e x := by
    have h1 : c • x = algebraMap ℂ (Ra ⧸ Ja) c * x := Algebra.smul_def c x
    have h2 : c • e x = algebraMap ℂ (Ry ⧸ Jy) c * e x := Algebra.smul_def c (e x)
    rw [h1, h2, map_mul]
    congr 1
    have hc : algebraMap ℂ (Ra ⧸ Ja) c =
        Ideal.Quotient.mk Ja (algebraMap (Poly n) Ra (MvPolynomial.C c)) := by
      rw [IsScalarTower.algebraMap_apply ℂ Ra (Ra ⧸ Ja),
        IsScalarTower.algebraMap_apply ℂ (Poly n) Ra]
      rfl
    have hc' : algebraMap ℂ (Ry ⧸ Jy) c =
        Ideal.Quotient.mk Jy (algebraMap (Poly m) Ry (MvPolynomial.C c)) := by
      rw [IsScalarTower.algebraMap_apply ℂ Ry (Ry ⧸ Jy),
        IsScalarTower.algebraMap_apply ℂ (Poly m) Ry]
      rfl
    rw [hc, hc']
    change Φq (Ideal.Quotient.mk Ja _) = _
    have hcomm := φ.commutes c
    simp only [MvPolynomial.algebraMap_eq] at hcomm
    rw [Ideal.quotientMap_mk, hΦ, hcomm]
  let eℂ : (Ra ⧸ Ja) ≃ₗ[ℂ] (Ry ⧸ Jy) :=
    { e.toAddEquiv with map_smul' := hsmul }
  unfold AffineVariety.localHilbert localLengthAt
  rw [point_local_length_eq_complex_length a, point_local_length_eq_complex_length y]
  exact eℂ.length_eq
def singletonPointVariety {n : ℕ} (x : Point n) : AffineVariety n :=
  ⟨pointIdeal x, (pointIdeal_isMaximal x).isPrime.isRadical⟩
theorem singletonPointVariety_injective {n : ℕ} :
    Function.Injective (singletonPointVariety (n := n)) := by
  intro x y h
  have hI : pointIdeal x = pointIdeal y := congrArg AffineVariety.ideal h
  funext i
  have hxi : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal x := by
    change MvPolynomial.X i - MvPolynomial.C (x i) ∈
      MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hyi : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal y := by
    rw [← hI]
    exact hxi
  have heval := (MvPolynomial.mem_vanishingIdeal_singleton_iff y _).mp hyi
  have heval' : y i - x i = 0 := by simpa using heval
  exact (sub_eq_zero.mp heval').symm
theorem singletonPointVariety_irreducible {n : ℕ} (x : Point n) :
    (singletonPointVariety x).IsIrreducible := (pointIdeal_isMaximal x).isPrime
theorem singletonPointVariety_degree {n : ℕ} (x : Point n) :
    (singletonPointVariety x).degree = 1 := by
  change OAI.QuarticPowerFree.affineDegree (pointIdeal x) = 1
  exact affine_point_degree_one x
theorem singletonPointVariety_dimension {n : ℕ} (x : Point n) :
    (singletonPointVariety x).dimension = 0 := by
  let I : Ideal (Poly n) := pointIdeal x
  let ev : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hI : I = RingHom.ker ev.toRingHom := by
    ext f
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n)) ↔
      f ∈ RingHom.ker ev.toRingHom
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  have hev : Function.Surjective ev := by
    intro c
    exact ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly n ⧸ I) ≃ₐ[ℂ] ℂ := by
    rw [hI]
    exact Ideal.quotientKerAlgEquivOfSurjective hev
  have htrdeg : Algebra.trdeg ℂ (Poly n ⧸ I) = 0 := by
    letI : Algebra.IsAlgebraic ℂ (Poly n ⧸ I) := e.symm.isAlgebraic
    exact trdeg_eq_zero_iff.mpr ‹Algebra.IsAlgebraic ℂ (Poly n ⧸ I)›
  have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I
    (OAI.QuarticPowerFree.coordinateHilbert I)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually I)
  have hnat : (OAI.QuarticPowerFree.coordinateHilbert I).natDegree = 0 := by
    exact_mod_cast hdim.trans htrdeg
  change OAI.QuarticPowerFree.affineDimension I = 0
  exact hnat
theorem curve_hilbert_order_one_bound (R : Type*) [CommRing R] (m : Ideal R) (a : R)
    (ha : a ∈ m) (L : ℕ)
    (hlen : Module.length R (R ⧸ Ideal.span {a}) = (L : ℕ∞))
    (P : Polynomial ℚ) (hdeg : P.natDegree ≤ 1) (N : ℕ)
    (hP : ∀ t ≥ N, ∃ v : ℕ,
      Module.length R (R ⧸ m^(t+1)) = (v : ℕ∞) ∧ P.eval (t : ℚ) = (v : ℚ)) :
    P.coeff 1 ≤ (L : ℚ) := by
  have hlength (j : ℕ) : Module.length R (R ⧸ m^j) ≤ (j : ℕ∞)*(L : ℕ∞) := by
    have hpow : a^j ∈ m^j := Ideal.pow_mem_pow ha j
    have hsub : Ideal.span {a^j} ≤ m^j := Ideal.span_le.mpr (by
      intro b hb
      rcases Set.mem_singleton_iff.mp hb with rfl
      exact hpow)
    calc
      Module.length R (R ⧸ m^j) ≤ Module.length R (R ⧸ Ideal.span {a^j}) :=
        Module.length_le_of_surjective (Submodule.factor hsub) (Submodule.factor_surjective hsub)
      _ ≤ (j : ℕ∞) * Module.length R (R ⧸ Ideal.span {a}) :=
        curve_length_span_pow_le R a j
      _ = (j : ℕ∞)*(L : ℕ∞) := by rw [hlen]
  let P₁ : Polynomial ℚ := Polynomial.taylor (-1) P
  let Q : Polynomial ℚ := Polynomial.C (L : ℚ) * Polynomial.X
  have hP₁ : P₁.natDegree ≤ 1 := by simpa [P₁] using hdeg
  have hQ : Q.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simp)
  have hle : ∀ᶠ j : ℕ in Filter.atTop, P₁.eval (j : ℚ) ≤ Q.eval (j : ℚ) := by
    apply Filter.eventually_atTop.mpr
    refine ⟨N+1, ?_⟩
    intro j hj
    obtain ⟨v, hv, hvP⟩ := hP (j-1) (by omega)
    have hExp : j-1+1 = j := by omega
    rw [hExp] at hv
    have hb := hlength j
    rw [hv] at hb
    have hbQ : (v : ℚ) ≤ (j : ℚ)*(L : ℚ) := by exact_mod_cast hb
    have hcast : ((j-1 : ℕ) : ℚ) = (j : ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      push_cast
      rfl
    have heval : P₁.eval (j : ℚ) = P.eval ((j-1 : ℕ) : ℚ) := by
      simp only [P₁, Polynomial.taylor_eval]
      rw [hcast]
      congr 1
      ring
    rw [heval, hvP]
    simpa [Q, Polynomial.eval_mul, mul_comm] using hbQ
  have hc := OAI.QuarticPowerFree.coeff_le_of_eventually_nat_eval_le P₁ Q 1 hP₁ hQ hle
  dsimp [P₁, Q] at hc
  rw [OAI.QuarticPowerFree.coeff_taylor_high P (-1) 1 hdeg] at hc
  simpa using hc
theorem curve_order_one_length {n : ℕ} (C : AffineVariety n)
    (hC : C.IsIrreducible) (hdim : C.dimension = 1) (p : Point n) (hp : p ∈ C.points)
    (f : Poly n) (hf : f ∉ C.ideal) (hfp : MvPolynomial.eval p f = 0) :
    ∃ length : ℕ, localLengthAt (C.ideal ⊔ Ideal.span {f}) p = (length : ℕ∞) ∧
      C.multiplicity p ≤ (length : ℚ) := by
  letI : CommRing (CarrierLocalRing C p) :=
    { __ := (inferInstance : Ring (CarrierLocalRing C p))
      mul_comm := fun a b => mul_comm a b }
  obtain ⟨length, hlength, _⟩ := fa_bezout_curve_length C hC hdim f hf p hp
  have hlen : Module.length (CarrierLocalRing C p)
      (CarrierLocalRing C p ⧸ Ideal.span {localClass C p f}) = (length : ℕ∞) := by
    rwa [curve_cut_length_carrier] at hlength
  have hfpoint : f ∈ pointIdeal p := by
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point n))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hfp
  have horder : localClass C p f ∈ carrierMaximalIdeal C p :=
    Ideal.mem_map_of_mem _ hfpoint
  have hdim' : C.localDimension p = 1 :=
    (C.localDimension_eq_dimension p hC hp).trans hdim
  have hdeg : (C.localHilbertPolynomial p).natDegree ≤ 1 := by
    simpa only [AffineVariety.localDimension] using hdim'.le
  obtain ⟨N, hN⟩ := (C.localHilbert_eventually_polynomial p).choose_spec.2
  have hvalues : ∀ t ≥ N, ∃ v : ℕ,
      Module.length (CarrierLocalRing C p)
        (CarrierLocalRing C p ⧸ carrierMaximalIdeal C p ^ (t+1)) = (v : ℕ∞) ∧
      (C.localHilbertPolynomial p).eval (t : ℚ) = (v : ℚ) := by
    intro t ht
    obtain ⟨v, hv, hPv⟩ := hN t ht
    exact ⟨v, (curve_localHilbert_carrier C p t).symm.trans hv, hPv⟩
  have hbound : (C.localHilbertPolynomial p).coeff 1 ≤ (length : ℚ) :=
    curve_hilbert_order_one_bound (CarrierLocalRing C p)
    (carrierMaximalIdeal C p) (localClass C p f) horder length hlen
    (C.localHilbertPolynomial p) hdeg N hvalues
  refine ⟨length, hlength, ?_⟩
  simpa [AffineVariety.multiplicity, hdim'] using hbound
theorem curve_cut_point_minimal {n : ℕ} (Y : AffineVariety n) (hY : Y.IsIrreducible)
    (hdim : Y.dimension = 1) (f : Poly n) (hf : f ∉ Y.ideal)
    (p : Point n) (hp : p ∈ Y.points) (hfp : MvPolynomial.eval p f = 0) :
    pointIdeal p ∈ (Y.ideal ⊔ Ideal.span {f}).minimalPrimes := by
  have hfpoint : f ∈ pointIdeal p := by
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point n))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hfp
  have hJpoint : Y.ideal ⊔ Ideal.span {f} ≤ pointIdeal p := by
    apply sup_le
    · intro g hg
      change g ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point n))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hp g hg
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfpoint)
  letI : (pointIdeal p).IsPrime := (pointIdeal_isMaximal p).isPrime
  obtain ⟨P, hPmin, hPpoint⟩ := Ideal.exists_minimalPrimes_le hJpoint
  let W : AffineVariety n := ⟨P, hPmin.isPrime.isRadical⟩
  have hWcomp : W.IsComponentOf (Y.ideal ⊔ Ideal.span {f}) := hPmin
  have hWdim : W.dimension = 0 :=
    fa_bezout_proper_dimension Y W hY f hf hWcomp 0 hdim
  letI : P.IsPrime := hPmin.isPrime
  have hPdim : OAI.QuarticPowerFree.affineDimension P = 0 := hWdim
  have hPmax : P.IsMaximal := OAI.QuarticPowerFree.zeroDim_isMaximal P hPdim
  have hPeq : P = pointIdeal p := hPmax.eq_of_le (pointIdeal_isMaximal p).ne_top hPpoint
  rw [← hPeq]
  exact hPmin
theorem curve_two_point_cut {n : ℕ} (Y : AffineVariety n) (hY : Y.IsIrreducible)
    (hdim : Y.dimension = 1) (f : Poly n) (hf : f ∉ Y.ideal) (hfdeg : f.totalDegree ≤ 1)
    (p q : Point n) (hpq : p ≠ q) (hp : p ∈ Y.points) (hq : q ∈ Y.points)
    (hfp : MvPolynomial.eval p f = 0) (hfq : MvPolynomial.eval q f = 0) :
    Y.multiplicity p + Y.multiplicity q ≤ Y.degree := by
  let Vp := singletonPointVariety p
  let Vq := singletonPointVariety q
  have hne : Vp ≠ Vq := fun h => hpq (singletonPointVariety_injective h)
  have hVirr (x : Point n) : (singletonPointVariety x).IsIrreducible := singletonPointVariety_irreducible x
  have hVdeg (x : Point n) : (singletonPointVariety x).degree = 1 := singletonPointVariety_degree x
  let F : AffineFamily.Family n := {Vp, Vq}
  have hF : ∀ W ∈ F, W.IsComponentOf (Y.ideal ⊔ Ideal.span {f}) := by
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact curve_cut_point_minimal Y hY hdim f hf p hp hfp
    · rw [Finset.mem_singleton.mp hW]
      exact curve_cut_point_minimal Y hY hdim f hf q hq hfq
  obtain ⟨m, hm, hbound⟩ := fa_bezout_weighted_cut Y hY 0 hdim f hf F hF
  have hlocal (x : Point n) (hx : singletonPointVariety x ∈ F) :
      localLengthAt (Y.ideal ⊔ Ideal.span {f}) x = (m (singletonPointVariety x) : ℕ∞) := by
    have hcomponent := hm (singletonPointVariety x) hx (hVirr x)
    change Module.length (Localization.AtPrime (pointIdeal x))
        (Localization.AtPrime (pointIdeal x) ⧸
          (Y.ideal ⊔ Ideal.span {f}).map
            (algebraMap (Poly n) (Localization.AtPrime (pointIdeal x)))) = _ at hcomponent
    change Module.length (Localization.AtPrime (pointIdeal x))
        (Localization.AtPrime (pointIdeal x) ⧸
          (Y.ideal ⊔ Ideal.span {f}).map
            (algebraMap (Poly n) (Localization.AtPrime (pointIdeal x)))) = _
    exact hcomponent
  have hmult (x : Point n) (hxY : x ∈ Y.points) (hfx : MvPolynomial.eval x f = 0)
      (hx : singletonPointVariety x ∈ F) :
      Y.multiplicity x ≤ (m (singletonPointVariety x) : ℚ) := by
    obtain ⟨len, hlen, hle⟩ := curve_order_one_length Y hY hdim x hxY f hf hfx
    have heq : len = m (singletonPointVariety x) := by
      have h := hlen.symm.trans (hlocal x hx)
      exact_mod_cast h
    rw [← heq]
    exact hle
  have hpF : Vp ∈ F := Finset.mem_insert_self _ _
  have hqF : Vq ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsum : (∑ W ∈ F, (m W : ℚ) * W.degree) = (m Vp : ℚ) + (m Vq : ℚ) := by
    rw [Finset.sum_pair hne, hVdeg p, hVdeg q]
    ring
  have hdegY : 0 ≤ Y.degree := (zero_le_one).trans (Y.one_le_degree hY.ne_top)
  have hfdegQ : (f.totalDegree : ℚ) ≤ 1 := by exact_mod_cast hfdeg
  have hcut : (f.totalDegree : ℚ) * Y.degree ≤ Y.degree := by
    nlinarith
  have h1 := hmult p hp hfp hpF
  have h2 := hmult q hq hfq hqF
  rw [hsum] at hbound
  linarith
theorem exists_linear_through_two_or_line {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1)
    (p q : Point n) (hpq : p ≠ q) :
    (∃ f : Poly n, f.totalDegree ≤ 1 ∧ f ∉ Y.ideal ∧
      MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval q f = 0) ∨
    ∃ a v : Point n, v ≠ 0 ∧ Y.points = {z | ∃ t : ℂ, z = a + t • v} := by
  let u : Point n := q - p
  have hu : u ≠ 0 := by
    intro h
    exact hpq (sub_eq_zero.mp h).symm
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hdeg1 (a b : ℂ) (k : Fin n) :
      (MvPolynomial.C a * (MvPolynomial.X k - MvPolynomial.C b) : Poly n).totalDegree ≤ 1 := by
    calc
      _ ≤ (MvPolynomial.C a : Poly n).totalDegree +
          (MvPolynomial.X k - MvPolynomial.C b : Poly n).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) (by
        simpa only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, Nat.max_zero] using
          MvPolynomial.totalDegree_sub (MvPolynomial.X k : Poly n) (MvPolynomial.C b))
      _ = 1 := rfl
  by_cases hoff : ∃ z ∈ Y.points, ∃ j k : Fin n,
      u j * (z k - p k) - u k * (z j - p j) ≠ 0
  · left
    obtain ⟨z, hz, j, k, hjk⟩ := hoff
    let f : Poly n := MvPolynomial.C (u j) * (MvPolynomial.X k - MvPolynomial.C (p k)) -
      MvPolynomial.C (u k) * (MvPolynomial.X j - MvPolynomial.C (p j))
    have hfeval (x : Point n) :
        MvPolynomial.eval x f = u j * (x k - p k) - u k * (x j - p j) := by
      simp [f]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hdeg1 _ _ _) (hdeg1 _ _ _))
    · intro hfY
      apply hjk
      rw [← hfeval z]
      have h := hz f hfY
      simpa [MvPolynomial.aeval_eq_eval] using h
    · rw [hfeval]
      ring
    · rw [hfeval]
      simp only [u, Pi.sub_apply]
      ring
  · right
    push Not at hoff
    have hsub : Y.points ⊆ (Bridges.complexLine p u).points := by
      rw [Bridges.complexLine_points p u j₀ hj₀]
      intro z hz
      refine ⟨(u j₀)⁻¹ * (z j₀ - p j₀), ?_⟩
      funext k
      have h := hoff z hz j₀ k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h
    letI : (Bridges.complexLine p u).ideal.IsPrime := Bridges.complexLine_irreducible p u
    have hI := (AffineVariety.subvariety_iff_points_subset Y (Bridges.complexLine p u)).mpr hsub
    have he := OAI.QuarticPowerFree.prime_same_dimension_eq (Bridges.complexLine p u).ideal
      Y.ideal hI (Bridges.complexLine_dimension p u j₀ hj₀) hdim
    have hYL : Y = Bridges.complexLine p u := AffineVariety.ext he.symm
    exact ⟨p, u, hu, by rw [hYL, Bridges.complexLine_points p u j₀ hj₀]⟩
theorem exists_prime_factor_mem {n : ℕ} (Q : Ideal (Poly n)) [hQ : Q.IsPrime] (f : Poly n)
    (hf0 : f ≠ 0) (hf : f ∈ Q) : ∃ π : Poly n, Prime π ∧ π ∣ f ∧ π ∈ Q := by
  revert hf0 hf
  refine UniqueFactorizationMonoid.induction_on_prime f ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro x hx _ hxQ
    exact absurd (Ideal.eq_top_of_isUnit_mem Q hxQ hx) hQ.ne_top
  · intro a p ha hp ih _ hpa
    rcases hQ.mem_or_mem hpa with hpQ | haQ
    · exact ⟨p, hp, dvd_mul_right p a, hpQ⟩
    · obtain ⟨π, hπ, hπa, hπQ⟩ := ih ha haQ
      exact ⟨π, hπ, hπa.mul_left p, hπQ⟩
theorem totalDegree_pos_of_prime {n : ℕ} (π : Poly n) (hπ : Prime π) : 0 < π.totalDegree := by
  by_contra h
  have h0 : π.totalDegree = 0 := by omega
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  apply hπ.not_isUnit
  rw [hc]
  apply IsUnit.map MvPolynomial.C
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  apply hπ.ne_zero
  rw [hc, hzero, map_zero]
theorem coprime_minimalPrime_dimension {n : ℕ} (f g : Poly (n+1)) (hf0 : f ≠ 0)
    (hcop : ∀ d : Poly (n+1), d ∣ f → d ∣ g → IsUnit d)
    (Q : Ideal (Poly (n+1))) (hQ : Q ∈ (Ideal.span ({f, g} : Set (Poly (n+1)))).minimalPrimes)
    (k : ℕ) (hn : n = k + 1) :
    OAI.QuarticPowerFree.affineDimension Q = k := by
  letI : Q.IsPrime := hQ.isPrime
  have hfQ : f ∈ Q := hQ.1.2 (Ideal.subset_span (by simp))
  have hgQ : g ∈ Q := hQ.1.2 (Ideal.subset_span (by simp))
  obtain ⟨π, hπ, hπf, hπQ⟩ := exists_prime_factor_mem Q f hf0 hfQ
  have hπg : ¬ π ∣ g := fun h => hπ.not_isUnit (hcop π hπf h)
  have hprime : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let V : AffineVariety (n+1) := ⟨Ideal.span {π}, hprime.isRadical⟩
  have hV : V.IsIrreducible := hprime
  have hVdim : V.dimension = k + 1 := by
    change OAI.QuarticPowerFree.affineDimension (Ideal.span {π}) = k+1
    rw [OAI.QuarticPowerFree.affineDimension_hypersurface π hπ.ne_zero
      (totalDegree_pos_of_prime π hπ), hn]
  have hgV : g ∉ V.ideal := fun h => hπg (Ideal.mem_span_singleton.mp h)
  have hle : V.ideal ⊔ Ideal.span {g} ≤ Q :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπQ))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgQ))
  obtain ⟨Q', hQ', hQ'Q⟩ := Ideal.exists_minimalPrimes_le hle
  have hspan : Ideal.span ({f, g} : Set (Poly (n+1))) ≤ Q' := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases hx with rfl | hx
    · obtain ⟨c, hc⟩ := hπf
      apply hQ'.1.2
      apply Ideal.mem_sup_left
      rw [hc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)
    · rw [Set.mem_singleton_iff.mp hx]
      exact hQ'.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
  have hQQ' : Q ≤ Q' := hQ.2 ⟨hQ'.1.1, hspan⟩ hQ'Q
  have heq : Q' = Q := le_antisymm hQ'Q hQQ'
  let W : AffineVariety (n+1) := ⟨Q, hQ.isPrime.isRadical⟩
  have hW : W.IsComponentOf (V.ideal ⊔ Ideal.span {g}) := by
    change Q ∈ _
    rw [← heq]
    exact hQ'
  exact fa_bezout_proper_dimension V W hV g hgV hW k hVdim
theorem prime_eq_pointIdeal_of_finite_zeroLocus {n : ℕ} (Q : Ideal (Poly n)) [hQ : Q.IsPrime]
    (hfin : (MvPolynomial.zeroLocus ℂ Q).Finite) :
    ∃ x : Point n, Q = pointIdeal x := by
  have hrad : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ Q) = Q :=
    (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical Q).trans hQ.isRadical.radical
  by_contra hno
  push Not at hno
  have hout : ∀ x ∈ hfin.toFinset, ∃ h ∈ pointIdeal x, h ∉ Q := by
    intro x hx
    have hxZ : x ∈ MvPolynomial.zeroLocus ℂ Q := hfin.mem_toFinset.mp hx
    have hxQ : Q ≤ pointIdeal x := by
      intro f hf
      change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      rw [MvPolynomial.mem_zeroLocus_iff] at hxZ
      simpa [MvPolynomial.aeval_eq_eval] using hxZ f hf
    by_contra hcon
    push Not at hcon
    exact hno x (le_antisymm hxQ (fun h hh => hcon h hh))
  choose h hh hhQ using hout
  let P : Poly n := ∏ x ∈ hfin.toFinset.attach, h x.1 x.2
  have hPQ : P ∈ Q := by
    rw [← hrad, MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    rw [map_prod]
    apply Finset.prod_eq_zero (i := ⟨y, hfin.mem_toFinset.mpr hy⟩) (Finset.mem_attach _ _)
    have hy' := hh y (hfin.mem_toFinset.mpr hy)
    change h y _ ∈ MvPolynomial.vanishingIdeal ℂ ({y} : Set (Point n)) at hy'
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hy'
    simpa [MvPolynomial.aeval_eq_eval] using hy'
  obtain ⟨x, -, hx⟩ := hQ.prod_mem_iff.mp hPQ
  exact hhQ x.1 x.2 hx
def projectiveCommonZeros (f g : Poly 3) : Set (ProjectivePoint 3) :=
  {p | MvPolynomial.eval p.rep f = 0 ∧ MvPolynomial.eval p.rep g = 0}
theorem homogeneous_eval_smul {n D : ℕ} (F : Poly n) (hF : F.IsHomogeneous D)
    (c : ℂ) (v : Point n) :
    MvPolynomial.eval (c • v) F = c^D * MvPolynomial.eval v F := by
  have h := homogeneous_aeval_scale F hF c v
  simp only [MvPolynomial.aeval_eq_eval] at h
  exact h
theorem projectiveCommonZeros_finite (f g : Poly 3) (hf0 : f ≠ 0) (D E : ℕ)
    (hfh : f.IsHomogeneous D) (hgh : g.IsHomogeneous E)
    (hcop : ∀ d : Poly 3, d ∣ f → d ∣ g → IsUnit d) :
    (projectiveCommonZeros f g).Finite := by
  let I : Ideal (Poly 3) := Ideal.span ({f, g} : Set (Poly 3))
  have hmin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  let L : ProjectivePoint 3 → Ideal (Poly 3) := fun p => (Bridges.complexLine 0 p.rep).ideal
  have hmaps : Set.MapsTo L (projectiveCommonZeros f g) I.minimalPrimes := by
    intro p hp
    obtain ⟨j, hj⟩ : ∃ j, p.rep j ≠ 0 := by
      by_contra h
      push Not at h
      exact p.rep_nonzero (funext h)
    letI : (L p).IsPrime := Bridges.complexLine_irreducible 0 p.rep
    have hLdim : OAI.QuarticPowerFree.affineDimension (L p) = 0 + 1 :=
      Bridges.complexLine_dimension 0 p.rep j hj
    have hIL : I ≤ L p := by
      change I ≤ (Bridges.complexLine 0 p.rep).ideal
      rw [← AffineVariety.vanishingIdeal_points, Bridges.complexLine_points 0 p.rep j hj]
      apply Ideal.span_le.mpr
      intro q hq
      rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨t, rfl⟩
      rcases hq with rfl | hq
      · simp only [zero_add, MvPolynomial.aeval_eq_eval]
        rw [homogeneous_eval_smul q hfh, hp.1, mul_zero]
      · rw [Set.mem_singleton_iff.mp hq]
        simp only [zero_add, MvPolynomial.aeval_eq_eval]
        rw [homogeneous_eval_smul g hgh, hp.2, mul_zero]
    obtain ⟨Q, hQ, hQL⟩ := Ideal.exists_minimalPrimes_le hIL
    letI : Q.IsPrime := hQ.isPrime
    have hQdim : OAI.QuarticPowerFree.affineDimension Q = 0 + 1 :=
      coprime_minimalPrime_dimension f g hf0 hcop Q hQ 1 rfl
    have hQeq : Q = L p := OAI.QuarticPowerFree.prime_same_dimension_eq Q (L p) hQL hQdim hLdim
    rw [← hQeq]
    exact hQ
  have hinj : Set.InjOn L (projectiveCommonZeros f g) := by
    intro p _ q _ hpq
    obtain ⟨j, hj⟩ : ∃ j, p.rep j ≠ 0 := by
      by_contra h
      push Not at h
      exact p.rep_nonzero (funext h)
    obtain ⟨k, hk⟩ : ∃ k, q.rep k ≠ 0 := by
      by_contra h
      push Not at h
      exact q.rep_nonzero (funext h)
    have hlines : Bridges.complexLine 0 p.rep = Bridges.complexLine 0 q.rep :=
      AffineVariety.ext hpq
    have hmem : q.rep ∈ (Bridges.complexLine 0 p.rep).points := by
      rw [hlines, Bridges.complexLine_points 0 q.rep k hk]
      exact ⟨1, by simp⟩
    rw [Bridges.complexLine_points 0 p.rep j hj] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [zero_add] at ht
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
    exact ((Projectivization.mk_eq_mk_iff' ℂ q.rep p.rep q.rep_nonzero p.rep_nonzero).mpr
      ⟨t, ht.symm⟩).symm
  exact Set.Finite.of_finite_image (hmin.subset hmaps.image_subset) hinj
theorem exists_avoiding_parameter (S : Finset (ProjectivePoint 3)) :
    ∃ t : ℂ, ∀ p ∈ S, p.rep 0 + t * p.rep 1 + t^2 * p.rep 2 ≠ 0 := by
  classical
  let P : ProjectivePoint 3 → Polynomial ℂ := fun p =>
    Polynomial.C (p.rep 0) + Polynomial.C (p.rep 1) * Polynomial.X +
      Polynomial.C (p.rep 2) * Polynomial.X^2
  have hP (p : ProjectivePoint 3) : P p ≠ 0 := by
    intro hzero
    apply p.rep_nonzero
    have h0 := congrArg (fun F : Polynomial ℂ => F.coeff 0) hzero
    have h1 := congrArg (fun F : Polynomial ℂ => F.coeff 1) hzero
    have h2 := congrArg (fun F : Polynomial ℂ => F.coeff 2) hzero
    simp [P, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0 h1 h2
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  let Q : Polynomial ℂ := ∏ p ∈ S, P p
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => hP p)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
  refine ⟨t, ?_⟩
  have hQt : Q.eval t ≠ 0 := by
    intro h
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h
  intro p hp
  have hprod : ∏ q ∈ S, (P q).eval t ≠ 0 := by
    rwa [← Polynomial.eval_prod]
  have hpt := (Finset.prod_ne_zero_iff.mp hprod) p hp
  have hev : (P p).eval t = p.rep 0 + t * p.rep 1 + t^2 * p.rep 2 := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  rwa [hev] at hpt
def polarChart (t : ℂ) : Fin 3 → Poly 2 :=
  ![1 - MvPolynomial.C t * MvPolynomial.X 0 - MvPolynomial.C (t^2) * MvPolynomial.X 1,
    MvPolynomial.X 0, MvPolynomial.X 1]
def polarLift (t : ℂ) (x : Point 2) : Point 3 :=
  ![1 - t * x 0 - t^2 * x 1, x 0, x 1]
theorem eval_polarChart (t : ℂ) (x : Point 2) (k : Fin 3) :
    MvPolynomial.eval x (polarChart t k) = polarLift t x k := by
  fin_cases k <;> simp [polarChart, polarLift]
theorem eval_aeval_polarChart (t : ℂ) (x : Point 2) (F : Poly 3) :
    MvPolynomial.eval x (MvPolynomial.aeval (polarChart t) F) =
      MvPolynomial.eval (polarLift t x) F := by
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have h : (fun k => MvPolynomial.aeval x (polarChart t k)) = polarLift t x := by
    funext k
    exact eval_polarChart t x k
  rw [h]
  rfl
theorem polarChart_degree (t : ℂ) (k : Fin 3) : (polarChart t k).totalDegree ≤ 1 := by
  have hX (j : Fin 2) : (MvPolynomial.X j : Poly 2).totalDegree ≤ 1 := by
    simp
  have hCX (c : ℂ) (j : Fin 2) :
      (MvPolynomial.C c * MvPolynomial.X j : Poly 2).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  fin_cases k
  · simp only [polarChart, Fin.zero_eta, Matrix.cons_val_zero]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hCX _ _))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hCX _ _))
    simp
  · simpa [polarChart] using hX 0
  · simpa [polarChart] using hX 1
theorem polarLift_ne_zero (t : ℂ) (x : Point 2) : polarLift t x ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [polarLift] at h0 h1 h2
  rw [h1, h2] at h0
  simp at h0
theorem polarLift_injective_mk (t : ℂ) (x y : Point 2)
    (h : Projectivization.mk ℂ (polarLift t x) (polarLift_ne_zero t x) =
      Projectivization.mk ℂ (polarLift t y) (polarLift_ne_zero t y)) : x = y := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [polarLift] at h0 h1 h2
  have hc1 : c = 1 := by
    rw [← h1, ← h2] at h0
    linear_combination h0
  subst hc1
  funext j
  fin_cases j
  · simp at h1
    exact h1.symm
  · simp at h2
    exact h2.symm
def polarPoint (t : ℂ) (p : ProjectivePoint 3) : Point 2 :=
  let ℓ := p.rep 0 + t * p.rep 1 + t^2 * p.rep 2
  ![p.rep 1 / ℓ, p.rep 2 / ℓ]
theorem polarLift_polarPoint (t : ℂ) (p : ProjectivePoint 3)
    (hℓ : p.rep 0 + t * p.rep 1 + t^2 * p.rep 2 ≠ 0) :
    polarLift t (polarPoint t p) = (p.rep 0 + t * p.rep 1 + t^2 * p.rep 2)⁻¹ • p.rep := by
  funext k
  fin_cases k
  · simp only [polarLift, polarPoint, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · simp [polarLift, polarPoint, div_eq_mul_inv, mul_comm]
  · simp [polarLift, polarPoint, div_eq_mul_inv, mul_comm]
theorem polarPoint_injOn (t : ℂ) (S : Finset (ProjectivePoint 3))
    (hS : ∀ p ∈ S, p.rep 0 + t * p.rep 1 + t^2 * p.rep 2 ≠ 0) :
    Set.InjOn (polarPoint t) (S : Set (ProjectivePoint 3)) := by
  intro p hp q hq hpq
  set ℓp := p.rep 0 + t * p.rep 1 + t^2 * p.rep 2 with hℓp
  set ℓq := q.rep 0 + t * q.rep 1 + t^2 * q.rep 2 with hℓq
  have hlp : polarLift t (polarPoint t p) = ℓp⁻¹ • p.rep := polarLift_polarPoint t p (hS p hp)
  have hlq : polarLift t (polarPoint t q) = ℓq⁻¹ • q.rep := polarLift_polarPoint t q (hS q hq)
  have hne : ℓp ≠ 0 := hS p hp
  have heq : ℓp⁻¹ • p.rep = ℓq⁻¹ • q.rep := by rw [← hlp, ← hlq, hpq]
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
  apply (Projectivization.mk_eq_mk_iff' ℂ p.rep q.rep p.rep_nonzero q.rep_nonzero).mpr
  refine ⟨ℓp * ℓq⁻¹, ?_⟩
  rw [mul_smul, ← heq, smul_smul, mul_inv_cancel₀ hne, one_smul]
theorem polar_moving_chart_order (t : ℂ) (F : Poly 3) (D : ℕ) (hF : F.IsHomogeneous D)
    (p : ProjectivePoint 3) (hℓ : p.rep 0 + t * p.rep 1 + t^2 * p.rep 2 ≠ 0)
    (i : Fin 3) (hi : p.rep i ≠ 0) (r : ℕ)
    (horder : OrderAtLeast (chartPullback i F) (chartCoordinates i p) r) :
    OrderAtLeast (MvPolynomial.aeval (polarChart t) F) (polarPoint t p) r := by
  have hlift := polarLift_polarPoint t p hℓ
  have heval (k : Fin 3) : MvPolynomial.eval (polarPoint t p) (polarChart t k) =
      (p.rep 0 + t * p.rep 1 + t^2 * p.rep 2)⁻¹ * p.rep k := by
    rw [eval_polarChart, hlift]
    rfl
  apply homogeneous_pullback_order (polarChart t) F hF (polarPoint t p) i
  · rw [heval]
    exact mul_ne_zero (inv_ne_zero hℓ) hi
  · have hpt : (fun j => MvPolynomial.eval (polarPoint t p) (polarChart t (i.succAbove j)) /
        MvPolynomial.eval (polarPoint t p) (polarChart t i)) = chartCoordinates i p := by
      funext j
      rw [heval, heval]
      simp only [chartCoordinates]
      field_simp
    rw [hpt]
    exact horder
theorem totalDegree_pos_of_eval_zero' {n : ℕ} (f : Poly n)
    (hf : f ≠ 0) (x : Point n) (hfx : MvPolynomial.eval x f = 0) :
    0 < f.totalDegree := by
  by_contra hnot
  have hz : f.totalDegree = 0 := Nat.eq_zero_of_not_pos hnot
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
  rw [hconst, MvPolynomial.eval_C] at hfx
  apply hf
  rw [hconst, hfx, map_zero]
theorem not_isUnit_of_totalDegree_pos {n : ℕ} (f : Poly n) (h : 0 < f.totalDegree) :
    ¬ IsUnit f := by
  intro hu
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have hf0 : f ≠ 0 := hu.ne_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hf0 hg0
  rw [hg, MvPolynomial.totalDegree_one] at hdeg
  omega
theorem aeval_polarChart_ne_zero (t : ℂ) (F : Poly 3) (D : ℕ) (hF : F.IsHomogeneous D)
    (hF0 : F ≠ 0) : MvPolynomial.aeval (polarChart t) F ≠ 0 := by
  intro hzero
  apply hF0
  let ℓ : Poly 3 := MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1 +
    MvPolynomial.C (t^2) * MvPolynomial.X 2
  have hℓeval (w : Point 3) : MvPolynomial.eval w ℓ = w 0 + t * w 1 + t^2 * w 2 := by
    simp [ℓ]
  have hℓ0 : ℓ ≠ 0 := by
    intro h
    have h1 := hℓeval ![1, 0, 0]
    rw [h, map_zero] at h1
    simp at h1
  have hprod : ℓ * F = 0 := by
    apply MvPolynomial.funext
    intro w
    simp only [map_mul, map_zero]
    by_cases hw : MvPolynomial.eval w ℓ = 0
    · rw [hw, zero_mul]
    · rw [hℓeval] at hw
      let c : ℂ := w 0 + t * w 1 + t^2 * w 2
      let y : Point 2 := ![w 1 / c, w 2 / c]
      have hwy : w = c • polarLift t y := by
        funext k
        fin_cases k
        · simp only [polarLift, y, c, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp
          ring
        · have hc : c ≠ 0 := hw
          show w 1 = c * (w 1 / c)
          field_simp
        · have hc : c ≠ 0 := hw
          show w 2 = c * (w 2 / c)
          field_simp
      have hy : MvPolynomial.eval (polarLift t y) F = 0 := by
        rw [← eval_aeval_polarChart, hzero, map_zero]
      rw [hwy, homogeneous_eval_smul F hF, hy, mul_zero, mul_zero]
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd h hℓ0
  · exact h
theorem polar_budget_core (μ : ProjectivePoint 3 → ℚ) (f g : Poly 3) (a : ℕ)
    (hf0 : f ≠ 0) (ha : 1 ≤ a) (hfdeg : f.totalDegree = a) (hfhom : f.IsHomogeneous a)
    (hghom : g.IsHomogeneous (a-1)) (hgdeg : g.totalDegree ≤ a - 1)
    (hcop : ∀ d : Poly 3, d ∣ f → d ∣ g → IsUnit d)
    (S : Finset (ProjectivePoint 3))
    (hS : ∀ p ∈ S, ∃ m : ℕ, 2 ≤ m ∧ μ p = m ∧
      OrderAtLeast (chartPullback (chartIndex p) f) (chartCoordinates (chartIndex p) p) m ∧
      OrderAtLeast (chartPullback (chartIndex p) g) (chartCoordinates (chartIndex p) p) (m-1)) :
    ∑ p ∈ S, μ p * (μ p - 1) ≤ (a : ℚ) * ((a : ℚ) - 1) := by
  classical
  have haQ : (1 : ℚ) ≤ a := by exact_mod_cast ha
  by_cases hSe : S = ∅
  · rw [hSe, Finset.sum_empty]
    nlinarith
  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
  choose! m hm2 hμ hford hgord using hS
  obtain ⟨t, ht⟩ := exists_avoiding_parameter S
  let u : Poly 2 := MvPolynomial.aeval (polarChart t) f
  let v : Poly 2 := MvPolynomial.aeval (polarChart t) g
  have huord (p) (hp : p ∈ S) : OrderAtLeast u (polarPoint t p) (m p) :=
    polar_moving_chart_order t f a hfhom p (ht p hp) (chartIndex p) (chartIndex_nonzero p) _
      (hford p hp)
  have hvord (p) (hp : p ∈ S) : OrderAtLeast v (polarPoint t p) (m p - 1) :=
    polar_moving_chart_order t g (a-1) hghom p (ht p hp) (chartIndex p) (chartIndex_nonzero p) _
      (hgord p hp)
  have hupt (p) (hp : p ∈ S) : u ∈ pointIdeal (polarPoint t p) :=
    Ideal.pow_le_self (by have := hm2 p hp; omega) (huord p hp)
  have hvpt (p) (hp : p ∈ S) : v ∈ pointIdeal (polarPoint t p) :=
    Ideal.pow_le_self (by have := hm2 p hp; omega) (hvord p hp)
  have hevalpt (q : Poly 2) (x : Point 2) (hq : q ∈ pointIdeal x) : MvPolynomial.eval x q = 0 := by
    change q ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point 2)) at hq
    rwa [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hq
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact not_isUnit_of_totalDegree_pos f (by omega) (hcop f dvd_rfl (dvd_zero f))
  have hu0 : u ≠ 0 := aeval_polarChart_ne_zero t f a hfhom hf0
  have hv0 : v ≠ 0 := aeval_polarChart_ne_zero t g (a-1) hghom hg0
  have hZfin := projectiveCommonZeros_finite f g hf0 a (a-1) hfhom hghom hcop
  let J : Ideal (Poly 2) := Ideal.span ({u, v} : Set (Poly 2))
  have hVfin : (MvPolynomial.zeroLocus ℂ J).Finite := by
    have hmaps : Set.MapsTo
        (fun y => Projectivization.mk ℂ (polarLift t y) (polarLift_ne_zero t y))
        (MvPolynomial.zeroLocus ℂ J) (projectiveCommonZeros f g) := by
      intro y hy
      rw [MvPolynomial.mem_zeroLocus_iff] at hy
      have hyu : MvPolynomial.eval (polarLift t y) f = 0 := by
        have h := hy u (Ideal.subset_span (by simp))
        rw [← eval_aeval_polarChart]
        exact h
      have hyv : MvPolynomial.eval (polarLift t y) g = 0 := by
        have h := hy v (Ideal.subset_span (by simp))
        rw [← eval_aeval_polarChart]
        exact h
      obtain ⟨c, hc⟩ :=
        Projectivization.exists_smul_eq_mk_rep ℂ (polarLift t y) (polarLift_ne_zero t y)
      refine ⟨?_, ?_⟩
      · change MvPolynomial.eval (Projectivization.mk ℂ _ _).rep f = 0
        rw [← hc, Units.smul_def, homogeneous_eval_smul f hfhom, hyu, mul_zero]
      · change MvPolynomial.eval (Projectivization.mk ℂ _ _).rep g = 0
        rw [← hc, Units.smul_def, homogeneous_eval_smul g hghom, hyv, mul_zero]
    exact Set.Finite.of_finite_image (hZfin.subset hmaps.image_subset)
      (fun y1 _ y2 _ h => polarLift_injective_mk t y1 y2 h)
  have hpmin (p) (hp : p ∈ S) : pointIdeal (polarPoint t p) ∈ J.minimalPrimes := by
    have hle : J ≤ pointIdeal (polarPoint t p) := by
      apply Ideal.span_le.mpr
      intro q hq
      rcases hq with rfl | hq
      · exact hupt p hp
      · rw [Set.mem_singleton_iff.mp hq]
        exact hvpt p hp
    letI : (pointIdeal (polarPoint t p)).IsPrime := (pointIdeal_isMaximal _).isPrime
    obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hle
    letI : Q.IsPrime := hQ.isPrime
    obtain ⟨y, hy⟩ := prime_eq_pointIdeal_of_finite_zeroLocus Q
      (hVfin.subset (MvPolynomial.zeroLocus_anti_mono hQ.1.2))
    have hQeq : Q = pointIdeal (polarPoint t p) := by
      rw [hy] at hQle ⊢
      exact (pointIdeal_isMaximal y).eq_of_le (pointIdeal_isMaximal _).ne_top hQle
    rw [← hQeq]
    exact hQ
  have hupos : 0 < u.totalDegree :=
    totalDegree_pos_of_eval_zero' u hu0 (polarPoint t p₀) (hevalpt u _ (hupt p₀ hp₀))
  have hvpos : 0 < v.totalDegree :=
    totalDegree_pos_of_eval_zero' v hv0 (polarPoint t p₀) (hevalpt v _ (hvpt p₀ hp₀))
  have hudeg : u.totalDegree ≤ a := hfdeg ▸
    OAI.QuarticPowerFree.totalDegree_linear_substitute_le (polarChart t) (polarChart_degree t) f
  have hvdeg : v.totalDegree ≤ a - 1 :=
    (OAI.QuarticPowerFree.totalDegree_linear_substitute_le (polarChart t)
      (polarChart_degree t) g).trans hgdeg
  let eqs : Fin 2 → Poly 2 := ![u, v]
  have hrange : Set.range eqs = {u, v} := by
    ext q
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, eqs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  let T : Finset (Point 2) := S.image (polarPoint t)
  let F : AffineFamily.Family 2 := T.image singletonPointVariety
  have hFpure : AffineFamily.IsPure F 0 := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨singletonPointVariety_irreducible x, singletonPointVariety_dimension x⟩
  have hcomponents : ∀ U ∈ F, U.IsComponentOf (Ideal.span (Set.range eqs)) := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    change pointIdeal (polarPoint t p) ∈ (Ideal.span (Set.range eqs)).minimalPrimes
    rw [hrange]
    exact hpmin p hp
  have hdegree : ∀ j, 1 ≤ (eqs j).totalDegree := by
    intro j
    fin_cases j
    · exact hupos
    · exact hvpos
  obtain ⟨mm, hmm, hbezout⟩ :=
    fa_bezout_refined_two (by omega) eqs hdegree F hFpure hcomponents
  have hweightSum : (∑ U ∈ F, (mm U : ℚ) * U.degree) =
      ∑ x ∈ T, (mm (singletonPointVariety x) : ℚ) := by
    rw [Finset.sum_image (fun x _ y _ h => singletonPointVariety_injective h)]
    apply Finset.sum_congr rfl
    intro x _
    rw [singletonPointVariety_degree, mul_one]
  have hprod : ∏ j : Fin 2, ((eqs j).totalDegree : ℚ) =
      (u.totalDegree : ℚ) * (v.totalDegree : ℚ) := by
    simp [eqs, Fin.prod_univ_two]
  have hlocal (x : Point 2) (hx : x ∈ T) :
      localLengthAt (Ideal.span {u, v}) x = (mm (singletonPointVariety x) : ℕ∞) := by
    have h := hmm (singletonPointVariety x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (singletonPointVariety_irreducible x)
    rw [hrange] at h
    change Module.length (Localization.AtPrime (pointIdeal x))
      (Localization.AtPrime (pointIdeal x) ⧸
        (Ideal.span {u, v}).map (algebraMap (Poly 2) (Localization.AtPrime (pointIdeal x)))) = _ at h
    unfold localLengthAt localizedIdeal
    exact h
  have hpointLower (p) (hp : p ∈ S) :
      μ p * (μ p - 1) ≤ (mm (singletonPointVariety (polarPoint t p)) : ℚ) := by
    have hlen := fa_bezout_plane_local_orders u v (polarPoint t p) (m p) (m p - 1)
      (huord p hp) (hvord p hp)
    rw [hlocal _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)] at hlen
    have hnat : m p * (m p - 1) ≤ mm (singletonPointVariety (polarPoint t p)) := by
      exact_mod_cast hlen
    rw [hμ p hp]
    have h1 : 1 ≤ m p := by have := hm2 p hp; omega
    calc (m p : ℚ) * ((m p : ℚ) - 1) = ((m p * (m p - 1) : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
      _ ≤ _ := by exact_mod_cast hnat
  have himage : (∑ x ∈ T, (mm (singletonPointVariety x) : ℚ)) =
      ∑ p ∈ S, (mm (singletonPointVariety (polarPoint t p)) : ℚ) :=
    Finset.sum_image (fun p hp q hq h => polarPoint_injOn t S ht (Finset.mem_coe.mpr hp)
      (Finset.mem_coe.mpr hq) h)
  calc ∑ p ∈ S, μ p * (μ p - 1) ≤ ∑ p ∈ S, (mm (singletonPointVariety (polarPoint t p)) : ℚ) :=
        Finset.sum_le_sum hpointLower
    _ = ∑ U ∈ F, (mm U : ℚ) * U.degree := by rw [hweightSum, himage]
    _ ≤ ∏ j : Fin 2, ((eqs j).totalDegree : ℚ) := hbezout
    _ = (u.totalDegree : ℚ) * (v.totalDegree : ℚ) := hprod
    _ ≤ (a : ℚ) * ((a : ℚ) - 1) := by
        have h1 : (u.totalDegree : ℚ) ≤ a := by exact_mod_cast hudeg
        have hcast : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
          rw [Nat.cast_sub ha, Nat.cast_one]
        have h2 : (v.totalDegree : ℚ) ≤ (a : ℚ) - 1 := by
          rw [← hcast]
          exact_mod_cast hvdeg
        have h3 : (0 : ℚ) ≤ v.totalDegree := Nat.cast_nonneg _
        nlinarith
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackE.GlobalParameters
noncomputable section
namespace DistinctDistances.Reduction
open scoped BigOperators
open Classical
noncomputable section
variable {d : ℕ}
def globalParameter (x : RPoint d × RPoint d) :
    (Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ) :=
  (pairParamV x.1 x.2, pairParamY x.1 x.2)
private lemma sum_cplx_mul_global (a b : RPoint d) :
    ∑ i, cplx a i * cplx b i = ((inner ℝ a b : ℝ) : ℂ) := by
  simp only [cplx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem global_parameter_quadric (x : RPoint d × RPoint d) :
    (globalParameter x).1 ≠ 0 ∧
      ∑ i, (globalParameter x).2 i * (globalParameter x).1 i = 0 := by
  constructor
  · intro hv
    have hlast := congrFun hv (Fin.last d)
    have hfalse : (1 : ℂ) = 0 := by
      simpa [globalParameter, pairParamV] using hlast
    exact one_ne_zero hfalse
  · change ∑ i, pairParamY x.1 x.2 i * pairParamV x.1 x.2 i = 0
    rw [Fin.sum_univ_castSucc]
    simp only [pairParamY, pairParamV, Fin.snoc_castSucc, Fin.snoc_last]
    rw [sum_cplx_mul_global, real_inner_comm]
    simp
theorem global_parameter_injective :
    Function.Injective (globalParameter (d := d)) := by
  intro x x' h
  have hV := congrArg Prod.fst h
  have hY := congrArg Prod.snd h
  change pairParamV x.1 x.2 = pairParamV x'.1 x'.2 at hV
  change pairParamY x.1 x.2 = pairParamY x'.1 x'.2 at hY
  have hmidC : cplx (pairMid x.1 x.2) = cplx (pairMid x'.1 x'.2) := by
    funext i
    have hi := congrFun hV i.castSucc
    simpa [pairParamV] using hi
  have hdiffC : cplx (pairHalfDiff x.1 x.2) = cplx (pairHalfDiff x'.1 x'.2) := by
    funext i
    have hi := congrFun hY i.castSucc
    simpa [pairParamY] using hi
  have hcplx : Function.Injective (cplx (d := d)) := by
    intro a b hab
    ext i
    exact Complex.ofReal_injective (by simpa [cplx] using congrFun hab i)
  have hmid : pairMid x.1 x.2 = pairMid x'.1 x'.2 := hcplx hmidC
  have hdiff : pairHalfDiff x.1 x.2 = pairHalfDiff x'.1 x'.2 := hcplx hdiffC
  have hmidAdd (p q : RPoint d) : pairMid p q + pairHalfDiff p q = p := by
    dsimp [pairMid, pairHalfDiff]
    module
  have hmidSub (p q : RPoint d) : pairMid p q - pairHalfDiff p q = q := by
    dsimp [pairMid, pairHalfDiff]
    module
  have hp : x.1 = x'.1 := by
    calc
      x.1 = pairMid x.1 x.2 + pairHalfDiff x.1 x.2 := (hmidAdd x.1 x.2).symm
      _ = pairMid x'.1 x'.2 + pairHalfDiff x'.1 x'.2 := by rw [hmid, hdiff]
      _ = x'.1 := hmidAdd x'.1 x'.2
  have hq : x.2 = x'.2 := by
    calc
      x.2 = pairMid x.1 x.2 - pairHalfDiff x.1 x.2 := (hmidSub x.1 x.2).symm
      _ = pairMid x'.1 x'.2 - pairHalfDiff x'.1 x'.2 := by rw [hmid, hdiff]
      _ = x'.2 := hmidSub x'.1 x'.2
  exact Prod.ext hp hq
theorem global_parameter_nonproportional (x x' : RPoint d × RPoint d) (c : ℂ)
    (hc : globalParameter x' = c • globalParameter x) :
    globalParameter x' = globalParameter x := by
  have hlast := congrFun (congrArg Prod.fst hc) (Fin.last d)
  have hc1 : c = 1 := by
    simpa [globalParameter, pairParamV] using hlast.symm
  subst c
  simpa using hc
private lemma global_parameter_pairing_formula (x x' : RPoint d × RPoint d) :
    ∑ i, ((globalParameter x).2 i * (globalParameter x').1 i +
      (globalParameter x').2 i * (globalParameter x).1 i) =
        - ((inner ℝ (pairMid x.1 x.2 - pairMid x'.1 x'.2)
          (pairHalfDiff x.1 x.2 - pairHalfDiff x'.1 x'.2) : ℝ) : ℂ) := by
  change ∑ i, (pairParamY x.1 x.2 i * pairParamV x'.1 x'.2 i +
      pairParamY x'.1 x'.2 i * pairParamV x.1 x.2 i) = _
  rw [Fin.sum_univ_castSucc]
  simp only [pairParamY, pairParamV, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.sum_add_distrib, sum_cplx_mul_global, sum_cplx_mul_global]
  rw [real_inner_comm (pairMid x'.1 x'.2) (pairHalfDiff x.1 x.2),
    real_inner_comm (pairMid x.1 x.2) (pairHalfDiff x'.1 x'.2)]
  simp only [mul_one]
  push_cast
  have hreal :
      inner ℝ (pairMid x'.1 x'.2) (pairHalfDiff x.1 x.2) +
      inner ℝ (pairMid x.1 x.2) (pairHalfDiff x'.1 x'.2) +
      (-inner ℝ (pairMid x.1 x.2) (pairHalfDiff x.1 x.2) +
        -inner ℝ (pairMid x'.1 x'.2) (pairHalfDiff x'.1 x'.2)) =
        - inner ℝ (pairMid x.1 x.2 - pairMid x'.1 x'.2)
          (pairHalfDiff x.1 x.2 - pairHalfDiff x'.1 x'.2) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  exact_mod_cast hreal
theorem global_parameter_separators (P Q : Finset (RPoint d)) (A : ℝ) (hA : 1 ≤ A)
    (hP : Mcount P ≤ A) (hQ : Mcount Q ≤ A)
    (x : RPoint d × RPoint d) (hx : x ∈ P ×ˢ Q) :
    ∃ (k : ℕ) (f : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℂ),
      1 ≤ k ∧ (k : ℝ) ≤ 5 * A ∧ f.IsHomogeneous k ∧
      MvPolynomial.eval (Sum.elim (globalParameter x).1 (globalParameter x).2) f ≠ 0 ∧
      ∀ x' ∈ P ×ˢ Q, x' ≠ x →
      MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2) f = 0 := by
  classical
  obtain ⟨hxP, hxQ⟩ := Finset.mem_product.mp hx
  obtain ⟨sP, hsPdeg, hsPone, hsPzero⟩ := TrackA.poly_separators_physical P x.1 hxP
  obtain ⟨sQ, hsQdeg, hsQone, hsQzero⟩ := TrackA.poly_separators_physical Q x.2 hxQ
  have hsPdeg' : sP.totalDegree ≤ 2 * distinctDistances P := by
    simpa [distinctDistances, distanceSet, OAI.ErdosDistinctDistances.distances] using hsPdeg
  have hsQdeg' : sQ.totalDegree ≤ 2 * distinctDistances Q := by
    simpa [distinctDistances, distanceSet, OAI.ErdosDistinctDistances.distances] using hsQdeg
  have hsPdegR : (sP.totalDegree : ℝ) ≤ 2 * (distinctDistances P : ℝ) := by
    exact_mod_cast hsPdeg'
  have hsQdegR : (sQ.totalDegree : ℝ) ≤ 2 * (distinctDistances Q : ℝ) := by
    exact_mod_cast hsQdeg'
  have hPbound : (distinctDistances P : ℝ) + 1 ≤ A := by
    simpa [Mcount] using hP
  have hQbound : (distinctDistances Q : ℝ) + 1 ≤ A := by
    simpa [Mcount] using hQ
  have hcomplex (p : RPoint d) : OAI.ErdosDistinctDistances.complexPoint p = cplx p := by
    funext i
    rfl
  have hsPone' : MvPolynomial.eval (cplx x.1) sP = 1 := by
    rw [← hcomplex x.1]
    exact hsPone
  have hsQone' : MvPolynomial.eval (cplx x.2) sQ = 1 := by
    rw [← hcomplex x.2]
    exact hsQone
  have hsPzero' (p : RPoint d) (hp : p ∈ P) (hne : p ≠ x.1) :
      MvPolynomial.eval (cplx p) sP = 0 := by
    rw [← hcomplex p]
    exact hsPzero p hp hne
  have hsQzero' (q : RPoint d) (hq : q ∈ Q) (hne : q ≠ x.2) :
      MvPolynomial.eval (cplx q) sQ = 0 := by
    rw [← hcomplex q]
    exact hsQzero q hq hne
  let α := Fin (d + 1) ⊕ Fin (d + 1)
  let σp : Fin (d + 1) → MvPolynomial α ℂ := Fin.cases
    (MvPolynomial.X (Sum.inl (Fin.last d)))
    (fun i => MvPolynomial.X (Sum.inl i.castSucc) + MvPolynomial.X (Sum.inr i.castSucc))
  let σq : Fin (d + 1) → MvPolynomial α ℂ := Fin.cases
    (MvPolynomial.X (Sum.inl (Fin.last d)))
    (fun i => MvPolynomial.X (Sum.inl i.castSucc) - MvPolynomial.X (Sum.inr i.castSucc))
  have hσp (i : Fin (d + 1)) : (σp i).IsHomogeneous 1 := by
    cases i using Fin.cases with
    | zero =>
        simpa [σp] using (MvPolynomial.isHomogeneous_X ℂ (Sum.inl (Fin.last d)))
    | succ j =>
        simpa [σp] using
          (MvPolynomial.isHomogeneous_X ℂ (Sum.inl j.castSucc)).add
            (MvPolynomial.isHomogeneous_X ℂ (Sum.inr j.castSucc))
  have hσq (i : Fin (d + 1)) : (σq i).IsHomogeneous 1 := by
    cases i using Fin.cases with
    | zero =>
        simpa [σq] using (MvPolynomial.isHomogeneous_X ℂ (Sum.inl (Fin.last d)))
    | succ j =>
        simpa [σq] using
          (MvPolynomial.isHomogeneous_X ℂ (Sum.inl j.castSucc)).sub
            (MvPolynomial.isHomogeneous_X ℂ (Sum.inr j.castSucc))
  have hcplxAdd (a b : RPoint d) : cplx (a + b) = cplx a + cplx b := by
    funext i
    simp [cplx]
  have hcplxSub (a b : RPoint d) : cplx (a - b) = cplx a - cplx b := by
    funext i
    simp [cplx]
  have hmidAdd (a b : RPoint d) : pairMid a b + pairHalfDiff a b = a := by
    dsimp [pairMid, pairHalfDiff]
    module
  have hmidSub (a b : RPoint d) : pairMid a b - pairHalfDiff a b = b := by
    dsimp [pairMid, pairHalfDiff]
    module
  have hmidAddC (a b : RPoint d) :
      cplx (pairMid a b) + cplx (pairHalfDiff a b) = cplx a := by
    calc
      _ = cplx (pairMid a b + pairHalfDiff a b) := (hcplxAdd _ _).symm
      _ = cplx a := congrArg cplx (hmidAdd a b)
  have hmidSubC (a b : RPoint d) :
      cplx (pairMid a b) - cplx (pairHalfDiff a b) = cplx b := by
    calc
      _ = cplx (pairMid a b - pairHalfDiff a b) := (hcplxSub _ _).symm
      _ = cplx b := congrArg cplx (hmidSub a b)
  have hσpEval (x' : RPoint d × RPoint d) :
      (fun i => MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2)
        (σp i)) = Fin.cons (1 : ℂ) (cplx x'.1) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [σp, globalParameter, pairParamV]
    | succ j =>
        simp only [σp, Fin.cases_succ, MvPolynomial.eval_add, MvPolynomial.eval_X,
          Sum.elim_inl, Sum.elim_inr, globalParameter, pairParamV, pairParamY,
          Fin.snoc_castSucc, Fin.cons_succ]
        exact congrFun (hmidAddC x'.1 x'.2) j
  have hσqEval (x' : RPoint d × RPoint d) :
      (fun i => MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2)
        (σq i)) = Fin.cons (1 : ℂ) (cplx x'.2) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [σq, globalParameter, pairParamV]
    | succ j =>
        simp only [σq, Fin.cases_succ, MvPolynomial.eval_sub, MvPolynomial.eval_X,
          Sum.elim_inl, Sum.elim_inr, globalParameter, pairParamV, pairParamY,
          Fin.snoc_castSucc, Fin.cons_succ]
        exact congrFun (hmidSubC x'.1 x'.2) j
  have hevsub (z : α → ℂ) (σ : Fin (d + 1) → MvPolynomial α ℂ)
      (g : MvPolynomial (Fin (d + 1)) ℂ) :
      MvPolynomial.eval z (MvPolynomial.aeval σ g) =
        MvPolynomial.aeval (fun i => MvPolynomial.eval z (σ i)) g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X, map_mul,
          MvPolynomial.aeval_X, ha]
  let sPh := Bridges.homogenize sP
  let sQh := Bridges.homogenize sQ
  have hsPh : sPh.IsHomogeneous sP.totalDegree := Bridges.homogenize_homogeneous sP
  have hsQh : sQh.IsHomogeneous sQ.totalDegree := Bridges.homogenize_homogeneous sQ
  have hsubP := hsPh.aeval σp hσp
  have hsubQ := hsQh.aeval σq hσq
  have hEvalP (x' : RPoint d × RPoint d) :
      MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2)
        (MvPolynomial.aeval σp sPh) = MvPolynomial.eval (cplx x'.1) sP := by
    calc
      _ = MvPolynomial.aeval
          (fun i => MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2)
            (σp i)) sPh := hevsub _ _ _
      _ = MvPolynomial.aeval (Fin.cons (1 : ℂ) (cplx x'.1)) sPh := by rw [hσpEval x']
      _ = MvPolynomial.eval (cplx x'.1) sP := by
        rw [MvPolynomial.aeval_eq_eval, Bridges.eval_homogenize_cons]
  have hEvalQ (x' : RPoint d × RPoint d) :
      MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2)
        (MvPolynomial.aeval σq sQh) = MvPolynomial.eval (cplx x'.2) sQ := by
    calc
      _ = MvPolynomial.aeval
          (fun i => MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2)
            (σq i)) sQh := hevsub _ _ _
      _ = MvPolynomial.aeval (Fin.cons (1 : ℂ) (cplx x'.2)) sQh := by rw [hσqEval x']
      _ = MvPolynomial.eval (cplx x'.2) sQ := by
        rw [MvPolynomial.aeval_eq_eval, Bridges.eval_homogenize_cons]
  let k := sP.totalDegree + sQ.totalDegree + 1
  let f := (MvPolynomial.aeval σp sPh * MvPolynomial.aeval σq sQh) *
    MvPolynomial.X (Sum.inl (Fin.last d))
  have hfHom : f.IsHomogeneous k := by
    simpa [f, k] using (hsubP.mul hsubQ).mul
      (MvPolynomial.isHomogeneous_X ℂ (Sum.inl (Fin.last d)))
  have hkBound : (k : ℝ) ≤ 5 * A := by
    dsimp [k]
    push_cast
    nlinarith [hsPdegR, hsQdegR, hPbound, hQbound, hA]
  have hEvalF (x' : RPoint d × RPoint d) :
      MvPolynomial.eval (Sum.elim (globalParameter x').1 (globalParameter x').2) f =
        MvPolynomial.eval (cplx x'.1) sP * MvPolynomial.eval (cplx x'.2) sQ := by
    simp only [f, MvPolynomial.eval_mul]
    rw [hEvalP x', hEvalQ x']
    simp [globalParameter, pairParamV]
  refine ⟨k, f, by dsimp [k]; omega, hkBound, hfHom, ?_, ?_⟩
  · rw [hEvalF x, hsPone', hsQone']
    norm_num
  · intro x' hx' hne
    obtain ⟨hxP', hxQ'⟩ := Finset.mem_product.mp hx'
    by_cases hpEq : x'.1 = x.1
    · have hqNe : x'.2 ≠ x.2 := by
        intro hqEq
        exact hne (Prod.ext hpEq hqEq)
      rw [hEvalF x', hsQzero' x'.2 hxQ' hqNe]
      simp
    · rw [hEvalF x', hsPzero' x'.1 hxP' hpEq, zero_mul]
theorem global_parameter_isotropic_first_injective
    (L : Submodule ℂ ((Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ)))
    (hL : ∀ l ∈ L, ∀ l' ∈ L,
      ∑ i, (l.2 i * l'.1 i + l'.2 i * l.1 i) = 0)
    (x x' : RPoint d × RPoint d) (hx : globalParameter x ∈ L)
    (hx' : globalParameter x' ∈ L) (hp : x.1 = x'.1) : x = x' := by
  have hpair := hL (globalParameter x) hx (globalParameter x') hx'
  rw [global_parameter_pairing_formula] at hpair
  have hmid : pairMid x.1 x.2 - pairMid x'.1 x'.2 =
      (1 / 2 : ℝ) • (x.2 - x'.2) := by
    rw [hp]
    dsimp [pairMid]
    module
  have hdiff : pairHalfDiff x.1 x.2 - pairHalfDiff x'.1 x'.2 =
      (-1 / 2 : ℝ) • (x.2 - x'.2) := by
    rw [hp]
    dsimp [pairHalfDiff]
    module
  rw [hmid, hdiff] at hpair
  have hinner : inner ℝ ((1 / 2 : ℝ) • (x.2 - x'.2))
      ((-1 / 2 : ℝ) • (x.2 - x'.2)) = 0 := by
    apply Complex.ofReal_injective
    exact neg_eq_zero.mp hpair
  have hnormsq : ‖x.2 - x'.2‖ ^ 2 = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hinner
    nlinarith [hinner]
  have hnorm : ‖x.2 - x'.2‖ = 0 := by nlinarith [hnormsq]
  have hq : x.2 = x'.2 := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  exact Prod.ext hp hq
theorem global_parameter_scale (hd : 3 ≤ d) (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ Ascale d N ∧ (N : ℝ) ≤ Ascale d N ^ (d - 1) ∧
      (N : ℝ) ^ 2 = Ascale d N ^ d := by
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hdreal : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA : 1 ≤ Ascale d N := by
    unfold Ascale
    exact Real.one_le_rpow hNreal (by positivity)
  have hscalePow : Ascale d N ^ (d - 1) =
      (N : ℝ) ^ (((2 : ℝ) / (d : ℝ)) * ((d - 1 : ℕ) : ℝ)) := by
    change ((N : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ^ (d - 1) = _
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / (d : ℝ))) (d - 1),
      ← Real.rpow_mul (Nat.cast_nonneg N)]
  have hexp : (1 : ℝ) ≤ ((2 : ℝ) / (d : ℝ)) * ((d - 1 : ℕ) : ℝ) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      simp
    rw [hsub, div_mul_eq_mul_div]
    apply (le_div_iff₀ hdpos).2
    nlinarith
  have hNpow : (N : ℝ) ≤
      (N : ℝ) ^ (((2 : ℝ) / (d : ℝ)) * ((d - 1 : ℕ) : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hNreal hexp
    simpa only [Real.rpow_one] using h
  have hsq : (N : ℝ) ^ 2 = Ascale d N ^ d := by
    unfold Ascale
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg N)]
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [div_mul_cancel₀ _ hdne]
    norm_cast
  refine ⟨hA, ?_, hsq⟩
  rw [hscalePow]
  exact hNpow
theorem global_parameter_isotropic_count (P Q : Finset (RPoint d))
    (W : Finset (RPoint d × RPoint d)) (hW : W ⊆ P ×ˢ Q)
    (L : Submodule ℂ ((Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ)))
    (hL : ∀ l ∈ L, ∀ l' ∈ L,
      ∑ i, (l.2 i * l'.1 i + l'.2 i * l.1 i) = 0) :
    (((W.image globalParameter).filter (· ∈ L)).card : ℝ) ≤ P.card := by
  classical
  let U := W.filter fun x => globalParameter x ∈ L
  let S := (W.image globalParameter).filter (· ∈ L)
  have himage : U.image globalParameter = S := by
    ext l
    simp only [U, S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hLx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hLx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hLx⟩
      exact ⟨x, ⟨hx, hLx⟩, rfl⟩
  have hmaps : Set.MapsTo Prod.fst (U : Set (RPoint d × RPoint d)) P := by
    intro x hx
    have hxU : x ∈ U := hx
    have hxW : x ∈ W := (Finset.mem_filter.mp hxU).1
    have hxp := hW hxW
    exact (Finset.mem_product.mp hxp).1
  have hinj : Set.InjOn Prod.fst (U : Set (RPoint d × RPoint d)) := by
    intro x hx x' hx' hfirst
    have hxU : x ∈ U := hx
    have hx'U : x' ∈ U := hx'
    exact global_parameter_isotropic_first_injective L hL x x'
      (Finset.mem_filter.mp hxU).2 (Finset.mem_filter.mp hx'U).2 hfirst
  have hcardU : U.card ≤ P.card := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
  have hcardImage : S.card ≤ U.card := by
    rw [← himage]
    exact Finset.card_image_le
  calc
    (S.card : ℝ) ≤ U.card := by exact_mod_cast hcardImage
    _ ≤ P.card := by exact_mod_cast hcardU
end
end DistinctDistances.Reduction
end
