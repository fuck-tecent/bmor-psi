import Mathlib
import Conjectures.Erdos.P1083.Part035
import Conjectures.Erdos.P1083.Part036
import Conjectures.Erdos.P1083.Part039

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.RelativePointBezoutSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem relative_irreducible_point_bound {n u : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hdim : V.dimension = u)
    (E : Set (Poly n)) (L : ℕ) (hL : 1 ≤ L) (hE : ∀ f ∈ E, f.totalDegree ≤ L)
    (S : Finset (Point n))
    (hS : ∀ x ∈ S, pointIdeal x ∈ (V.ideal ⊔ Ideal.span E).minimalPrimes) :
    (S.card : ℚ) ≤ V.degree * (L : ℚ)^u := by
  induction u generalizing V S with
  | zero =>
    obtain ⟨z, hz, hdegree⟩ := zeroDim_irreducible_data V hV hdim
    have hsub : S ⊆ {z} := by
      intro x hx
      have h := relative_isolated_point_mem V E x (hS x hx)
      rw [hz, Set.mem_singleton_iff] at h
      simpa using h
    have hc := Finset.card_le_card hsub
    rw [hdegree, pow_zero, mul_one]
    exact_mod_cast hc
  | succ u ih =>
    have hdegree : (0 : ℚ) ≤ V.degree := zero_le_one.trans (V.one_le_degree hV.ne_top)
    by_cases hempty : S = ∅
    · subst S
      simpa using mul_nonneg hdegree (pow_nonneg (Nat.cast_nonneg L) (u+1))
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨f, hfE, hfV⟩ := relative_isolated_proper_equation V hV hdim E x0 (hS x0 hx0)
    let F := pooling_cut_components V f
    have hF : AffineFamily.IsPure F u := pooling_cut_components_pure V hV f hfV u hdim
    let T (W : AffineVariety n) := S.filter (fun (x : Point n) => x ∈ W.points)
    have hbound : ∀ W ∈ F, ((T W).card : ℚ) ≤ W.degree * (L : ℚ)^u := by
      intro W hW
      apply ih W (hF W hW).1 (hF W hW).2 (T W)
      intro x hx
      obtain ⟨hxS, hxW⟩ := Finset.mem_filter.mp hx
      exact relative_isolated_point_transfer V W E x
        (le_sup_left.trans (pooling_cut_components_mem V W f hW).le) hxW (hS x hxS)
    have hcover : S ⊆ F.biUnion T := by
      intro x hx
      have hxV := relative_isolated_point_mem V E x (hS x hx)
      have hfx : MvPolynomial.eval x f = 0 := by
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mp
          ((hS x hx).le (Ideal.mem_sup_right (Ideal.subset_span hfE)))
      obtain ⟨W, hW, hxW⟩ := pooling_cut_point V f x hxV hfx
      exact Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_filter.mpr ⟨hx, hxW⟩⟩
    have hcount : S.card ≤ ∑ W ∈ F, (T W).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hcut : AffineFamily.degree F ≤ (f.totalDegree : ℚ) * V.degree :=
      pooling_cut_components_degree V hV f hfV u hdim
    have hfdegree : (f.totalDegree : ℚ) ≤ L := by exact_mod_cast hE f hfE
    calc
      (S.card : ℚ) ≤ ∑ W ∈ F, ((T W).card : ℚ) := by exact_mod_cast hcount
      _ ≤ ∑ W ∈ F, W.degree * (L : ℚ)^u := Finset.sum_le_sum hbound
      _ = AffineFamily.degree F * (L : ℚ)^u := by rw [← Finset.sum_mul]; rfl
      _ ≤ ((f.totalDegree : ℚ) * V.degree) * (L : ℚ)^u :=
        mul_le_mul_of_nonneg_right hcut (pow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ((L : ℚ) * V.degree) * (L : ℚ)^u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfdegree hdegree)
          (pow_nonneg (Nat.cast_nonneg _) _)
      _ = V.degree * (L : ℚ)^(u+1) := by rw [pow_succ]; ring
theorem relative_pure_point_bound {n u : ℕ} (V : AffineVariety n)
    (hV : V.IsPure u) (E : Set (Poly n)) (L : ℕ) (hL : 1 ≤ L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (S : Finset (Point n))
    (hS : ∀ x ∈ S, pointIdeal x ∈ (V.ideal ⊔ Ideal.span E).minimalPrimes) :
    (S.card : ℚ) ≤ V.degree * (L : ℚ)^u := by
  let F : AffineFamily.Family n := Finset.univ.image (fun c : V.Component => c.variety)
  have hF : AffineFamily.IsPure F u := by
    intro W hW
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨c.irreducible, hV c⟩
  have hlocus : V = AffineFamily.locus F := by
    apply (AffineVariety.points_eq_iff _ _).mp
    rw [AffineVariety.points_components, AffineFamily.points_locus]
    ext x
    constructor
    · intro hx
      obtain ⟨c, hxc⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨c.variety, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hxc⟩
    · intro hx
      obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
      exact Set.mem_iUnion.mpr ⟨c, hxW⟩
  have hdegree : V.degree = AffineFamily.degree F := by
    rw [hlocus]
    exact AffineFamily.degree_locus F u hF
  let T (W : AffineVariety n) := S.filter (fun (x : Point n) => x ∈ W.points)
  have hbound : ∀ W ∈ F, ((T W).card : ℚ) ≤ W.degree * (L : ℚ)^u := by
    intro W hW
    apply relative_irreducible_point_bound W (hF W hW).1 (hF W hW).2 E L hL hE (T W)
    intro x hx
    obtain ⟨hxS, hxW⟩ := Finset.mem_filter.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    exact relative_isolated_point_transfer V c.variety E x c.property.le hxW (hS x hxS)
  have hcover : S ⊆ F.biUnion T := by
    intro x hx
    have hxV := relative_isolated_point_mem V E x (hS x hx)
    rw [hlocus, AffineFamily.points_locus] at hxV
    obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp hxV
    exact Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_filter.mpr ⟨hx, hxW⟩⟩
  have hcount : S.card ≤ ∑ W ∈ F, (T W).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    (S.card : ℚ) ≤ ∑ W ∈ F, ((T W).card : ℚ) := by exact_mod_cast hcount
    _ ≤ ∑ W ∈ F, W.degree * (L : ℚ)^u := Finset.sum_le_sum hbound
    _ = V.degree * (L : ℚ)^u := by rw [← Finset.sum_mul, hdegree]; rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.PolarChartSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem chartPullback_pderiv (i : Fin 3) (f : Poly 3) (j : Fin 2) :
    chartPullback i (MvPolynomial.pderiv (i.succAbove j) f) =
      MvPolynomial.pderiv j (chartPullback i f) := by
  simpa only [chartPullback, MvPolynomial.aeval_def, OAI.Nagata.W27.directChartHom,
    MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom, map_one]
    using (OAI.Nagata.Workers.W25.pderiv_directChartHom i f j).symm
theorem firstPolar_chart_order (f : Poly 3) (d : ℕ) (hf : f.IsHomogeneous d)
    (w : Fin 3 → ℂ) (i : Fin 3) (p : Point 2) (r : ℕ)
    (horder : OrderAtLeast (chartPullback i f) p r) :
    OrderAtLeast (chartPullback i (firstPolar f w)) p (r-1) := by
  cases r with
  | zero => simp [OrderAtLeast]
  | succ r =>
    let I := pointIdealOver p ^ r
    have hsurviving (j : Fin 2) :
        chartPullback i (MvPolynomial.pderiv (i.succAbove j) f) ∈ I := by
      rw [chartPullback_pderiv]
      exact pderiv_order_drop _ p (r+1) horder j
    have hEuler := congrArg (chartPullback i) hf.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul] at hEuler
    rw [Fin.sum_univ_succAbove _ i] at hEuler
    have hX : chartPullback i (MvPolynomial.X i) = 1 := by simp [chartPullback]
    rw [hX, one_mul] at hEuler
    have hsum : (∑ j : Fin 2, chartPullback i (MvPolynomial.X (i.succAbove j)) *
        chartPullback i (MvPolynomial.pderiv (i.succAbove j) f)) ∈ I := by
      exact Ideal.sum_mem _ (fun j hj => Ideal.mul_mem_left _ _ (hsurviving j))
    have hfmem : chartPullback i f ∈ I :=
      Ideal.pow_le_pow_right (Nat.le_succ r) horder
    have homitted : chartPullback i (MvPolynomial.pderiv i f) ∈ I := by
      have htotal : chartPullback i (MvPolynomial.pderiv i f) +
          (∑ j : Fin 2, chartPullback i (MvPolynomial.X (i.succAbove j)) *
            chartPullback i (MvPolynomial.pderiv (i.succAbove j) f)) ∈ I := by
        rw [hEuler]
        exact I.nsmul_mem hfmem d
      have hdiff := I.sub_mem htotal hsum
      simpa only [add_sub_cancel_right] using hdiff
    change chartPullback i (∑ j, w j • MvPolynomial.pderiv j f) ∈ I
    rw [map_sum]
    apply Ideal.sum_mem
    intro j hj
    rw [map_smul]
    apply (I.restrictScalars ℂ).smul_mem
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩
    · exact homitted
    · exact hsurviving a
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialInfinitySupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
def radialInfinityCut {n : ℕ} (X : AffineVariety n) : AffineVariety (n+1) :=
  (projectiveClosure X).affineCone.cut (MvPolynomial.X 0)
def radialInfinityAffineImage {n : ℕ} (X : AffineVariety n) (p : Point n) : AffineVariety n :=
  (⟨radialLinearProjection p, 0⟩ : AffineProjection (n+1) n).image (radialInfinityCut X)
def radialInfinityImage {n : ℕ} (X : AffineVariety n) (p : Point n) : ProjectiveVariety n :=
  ProjectiveVariety.closure {z | ∃ v : Point (n+1),
    v ∈ (projectiveClosure X).affineCone.points ∧ v 0 = 0 ∧
    ∃ hφ : radialLinearProjection p v ≠ 0,
      Projectivization.mk ℂ (radialLinearProjection p v) hφ = z}
theorem radialInfinityCut_mem {n : ℕ} (X : AffineVariety n) (v : Point (n+1))
    (hv : v ∈ (projectiveClosure X).affineCone.points) (hv0 : v 0 = 0) :
    v ∈ (radialInfinityCut X).points := by
  rw [radialInfinityCut, AffineVariety.cut, AffineVariety.points_ofIdeal]
  have hI : (projectiveClosure X).ideal ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom :=
    fun F hF => hv F hF
  have hX : Ideal.span {(MvPolynomial.X 0 : Poly (n+1))} ≤
      RingHom.ker (MvPolynomial.aeval v).toRingHom := by
    apply Ideal.span_le.mpr
    rintro F rfl
    change MvPolynomial.aeval v (MvPolynomial.X 0) = 0
    simpa using hv0
  exact fun F hF => sup_le hI hX hF
set_option maxHeartbeats 800000 in
theorem radialInfinity_ideal_le {n : ℕ} (X : AffineVariety n) (p : Point n) :
    (radialInfinityAffineImage X p).ideal ≤ (radialInfinityImage X p).ideal := by
  intro F hF
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  rintro w ⟨hw, v, hv, hv0, hφ, heq⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w
    (radialLinearProjection p v) hw hφ).mp heq.symm
  have hcv : c • v ∈ (radialInfinityCut X).points :=
    radialInfinityCut_mem X (c • v) (cone_smul_mem _ v hv c)
      (by simp [Pi.smul_apply, hv0])
  have hpull : (⟨radialLinearProjection p, 0⟩ : AffineProjection (n+1) n).pullback F ∈
      (radialInfinityCut X).ideal := hF
  have hz := hcv _ hpull
  rw [AffineProjection.eval_pullback] at hz
  have hvec : (⟨radialLinearProjection p, 0⟩ : AffineProjection (n+1) n).apply (c • v) = w := by
    simpa [AffineProjection.apply, map_smul] using hc
  rwa [hvec] at hz
set_option maxHeartbeats 800000 in
theorem radialInfinity_dimension_le {n k : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (hdim : X.dimension = k) (p : Point n) :
    (radialInfinityAffineImage X p).dimension ≤ k := by
  let V := projectiveClosure X
  let K := V.ideal ⊔ Ideal.span {(MvPolynomial.X 0 : Poly (n+1))}
  let Q := OAI.QuarticPowerFree.coordinateHilbert K
  let A := radialInfinityCut X
  let W := radialInfinityAffineImage X p
  have hne := X.points_nonempty_of_isIrreducible hX
  obtain ⟨x, hx⟩ := hne
  have hVne : V.points.Nonempty := ⟨affineEmbedding x, (affineEmbedding_mem_closure X x).mpr hx⟩
  have hVdim : V.affineCone.dimension = k+1 := by
    rw [V.dimension_cone hVne, projectiveClosure_dimension X ⟨x, hx⟩, hdim]
  have hX0 : (MvPolynomial.X 0 : Poly (n+1)) ∉ V.ideal := by
    intro hmem
    have hz := projectiveClosure_aeval_mem X _ hmem
    have hzero := hx _ hz
    have hbad : (1 : ℂ) = 0 := by simpa using hzero
    exact one_ne_zero hbad
  letI : V.ideal.IsPrime := projectiveClosure_isIrreducible X hX
  have hQdeg : Q.natDegree ≤ k :=
    (OAI.QuarticPowerFree.proper_cut_hilbert_polynomial V.ideal (MvPolynomial.X 0) hX0
      (OAI.QuarticPowerFree.coordinateHilbert V.ideal) Q
      ((OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal).mono (fun _ h => h.symm))
      ((OAI.QuarticPowerFree.coordinateHilbert_eventually K).mono (fun _ h => h.symm))
      k hVdim.le).1
  have hpb : (⟨radialLinearProjection p, 0⟩ : AffineProjection (n+1) n).pullback =
      linearPullback (radialLinearProjection p) := by
    ext j
    simp [AffineProjection.pullback, linearPullback]
  have hWideal : W.ideal = A.ideal.comap (linearPullback (radialLinearProjection p)).toRingHom := by
    change A.ideal.comap (⟨radialLinearProjection p, 0⟩ : AffineProjection (n+1) n).pullback.toRingHom = _
    rw [hpb]
  have hproj (T : ℕ) : W.hilbert T ≤ A.hilbert T := by
    have h := OAI.QuarticPowerFree.polynomial_projection_hilbert_le A.ideal W.ideal
      (linearCoordinate (radialLinearProjection p)) 1
      (fun j => (linearCoordinate_homogeneous _ j).totalDegree_le) (fun F => by
        rw [Ideal.Quotient.eq_zero_iff_mem, hWideal, Ideal.mem_comap]
        rfl) T
    change W.hilbert T ≤ A.hilbert (1*T) at h
    simpa only [Nat.one_mul] using h
  have hcut (T : ℕ) : A.hilbert T ≤ Module.finrank ℂ
      ((OAI.QuarticPowerFree.totalSpace T).map (Ideal.Quotient.mkₐ ℂ K).toLinearMap) :=
    OAI.QuarticPowerFree.quotient_hilbert_le K A.ideal Ideal.le_radical T
  have hWQ : ∀ᶠ T : ℕ in Filter.atTop, W.hilbertPolynomial.eval (T : ℚ) ≤ Q.eval (T : ℚ) := by
    filter_upwards [W.hilbert_eventually, OAI.QuarticPowerFree.coordinateHilbert_eventually K]
      with T hW hQ
    rw [← hW, ← hQ]
    exact_mod_cast (hproj T).trans (hcut T)
  have hWnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ W.hilbertPolynomial.eval (T : ℚ) := by
    filter_upwards [W.hilbert_eventually] with T hT
    rw [← hT]
    positivity
  exact (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hWnonneg hWQ).trans hQdeg
set_option maxHeartbeats 800000 in
theorem radial_no_infinity_polynomial {n k : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (hdim : X.dimension = k) (p : Point n)
    (himage : (radialImage p X).dimension = k) (hactual : ∃ x ∈ X.points, x ≠ p) :
    ∃ (H : Poly n) (D : ℕ), H.IsHomogeneous D ∧ H ∉ (radialImage p X).ideal ∧
      H ∈ (radialInfinityImage X p).ideal := by
  let Y := radialImage p X
  let W := radialInfinityAffineImage X p
  let Z := radialInfinityImage X p
  obtain ⟨x, hx, hxne⟩ := hactual
  have hYne : Y.points.Nonempty :=
    ⟨radialProjection p x hxne, ProjectiveVariety.subset_closure _ ⟨x, hx, hxne, rfl⟩⟩
  have hYdim : Y.affineCone.dimension = k+1 := by rw [Y.dimension_cone hYne, himage]
  have hWdim := radialInfinity_dimension_le X hX hdim p
  change W.dimension ≤ k at hWdim
  have hnot : ¬ Z.ideal ≤ Y.ideal := by
    intro hZY
    have hWY : W.ideal ≤ Y.ideal := (radialInfinity_ideal_le X p).trans hZY
    have hle : ∀ᶠ T : ℕ in Filter.atTop,
        Y.affineCone.hilbertPolynomial.eval (T : ℚ) ≤ W.hilbertPolynomial.eval (T : ℚ) := by
      filter_upwards [Y.affineCone.hilbert_eventually, W.hilbert_eventually] with T hY hW
      rw [← hY, ← hW]
      exact_mod_cast OAI.QuarticPowerFree.quotient_hilbert_le W.ideal Y.ideal hWY T
    have hnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ Y.affineCone.hilbertPolynomial.eval (T : ℚ) := by
      filter_upwards [Y.affineCone.hilbert_eventually] with T hT
      rw [← hT]
      positivity
    have hdimle := OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hnonneg hle
    change Y.affineCone.dimension ≤ W.dimension at hdimle
    omega
  change ¬ ∀ G, G ∈ Z.ideal → G ∈ Y.ideal at hnot
  push Not at hnot
  obtain ⟨G, hGZ, hGY⟩ := hnot
  have hex : ∃ d, MvPolynomial.homogeneousComponent d G ∉ Y.ideal := by
    by_contra h
    push Not at h
    apply hGY
    rw [← MvPolynomial.sum_homogeneousComponent G]
    exact Y.ideal.sum_mem (fun d hd => h d)
  obtain ⟨d, hd⟩ := hex
  exact ⟨MvPolynomial.homogeneousComponent d G, d,
    MvPolynomial.homogeneousComponent_isHomogeneous d G, hd,
    MvPolynomial.homogeneousComponent_mem_of_mem Z.isHomogeneous hGZ d⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialFiberSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem radial_actual_of_generic {n r : ℕ} (X : AffineVariety n) (p : Point n)
    (hr : GenericallyFiniteRadialDegree p X r) : ∃ x ∈ X.points, x ≠ p := by
  obtain ⟨hr, g, D, hg, hgnot, hgeneric⟩ := hr
  change g ∉ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
    {z | ∃ x ∈ X.points, ∃ hx : x ≠ p, radialProjection p x hx = z}) at hgnot
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hgnot
  push Not at hgnot
  obtain ⟨v, ⟨hv, x, hx, hxne, heq⟩, hgv⟩ := hgnot
  exact ⟨x, hx, hxne⟩
theorem radial_projective_fiber_eq {n : ℕ} (X : AffineVariety n) (p : Point n)
    (z : ProjectivePoint n)
    (hchart : ∀ q ∈ projectiveFiber (radialLinearProjection p) (projectiveClosure X) z,
      q.rep 0 ≠ 0) :
    projectiveFiber (radialLinearProjection p) (projectiveClosure X) z =
      affineEmbedding '' radialFiber p X z := by
  ext q
  constructor
  · intro hq
    have hq0 := hchart q hq
    obtain ⟨hqX, hφ, hmap⟩ := hq
    let x := chartCoordinates 0 q
    have hemb : affineEmbedding x = q := affineEmbedding_chartCoordinates q hq0
    have hx : x ∈ X.points := (affineEmbedding_mem_closure X x).mp (by rwa [hemb])
    have hφx : radialLinearProjection p (affineEmbedding x).rep ≠ 0 := by rwa [hemb]
    have hxne : x ≠ p := (radialLinearProjection_embedding_nonzero p x).mp hφx
    refine ⟨x, ⟨hx, hxne, ?_⟩, hemb⟩
    rw [← projectiveMap_radial p x hxne hφx]
    simpa only [hemb] using hmap
  · rintro ⟨x, ⟨hx, hxne, hmap⟩, rfl⟩
    have hφ := (radialLinearProjection_embedding_nonzero p x).mpr hxne
    exact ⟨(affineEmbedding_mem_closure X x).mpr hx, hφ,
      (projectiveMap_radial p x hxne hφ).trans hmap⟩
theorem radial_generic_projective_degree {n k r : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (hdim : X.dimension = k) (p : Point n)
    (himage : (radialImage p X).dimension = k) (hr : GenericallyFiniteRadialDegree p X r) :
    GenericallyFiniteProjectiveDegree (radialLinearProjection p) (projectiveClosure X) r := by
  have hactual := radial_actual_of_generic X p hr
  have himageEq := radial_projective_image X p hactual
  have hYirr := radialImage_irreducible p X hX hactual
  obtain ⟨H, E, hHhom, hHnot, hHZ⟩ := radial_no_infinity_polynomial X hX hdim p himage hactual
  obtain ⟨hrpos, g, D, hghom, hgnot, hgeneric⟩ := hr
  refine ⟨hrpos, g*H, D+E, hghom.mul hHhom, ?_, ?_⟩
  · rw [himageEq]
    intro hprod
    exact (hYirr.mem_or_mem hprod).elim hgnot hHnot
  · intro z hz hprod
    rw [himageEq] at hz
    have hprod' : MvPolynomial.eval z.rep g * MvPolynomial.eval z.rep H ≠ 0 := by
      simpa only [map_mul] using hprod
    have hgval : MvPolynomial.aeval z.rep g ≠ 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using (mul_ne_zero_iff.mp hprod').1
    have hHval := (mul_ne_zero_iff.mp hprod').2
    obtain ⟨hfinite, hcard⟩ := hgeneric z hz hgval
    have hchart : ∀ q ∈ projectiveFiber (radialLinearProjection p) (projectiveClosure X) z,
        q.rep 0 ≠ 0 := by
      intro q hq hq0
      obtain ⟨hqX, hφ, hmap⟩ := hq
      have hzInf : z ∈ (radialInfinityImage X p).points := by
        apply ProjectiveVariety.subset_closure
        exact ⟨q.rep, hqX q.rep q.rep_nonzero (Projectivization.mk_rep q), hq0, hφ, hmap⟩
      have hzH : MvPolynomial.eval z.rep H = 0 :=
        hzInf z.rep z.rep_nonzero (Projectivization.mk_rep z) H hHZ
      exact hHval hzH
    rw [radial_projective_fiber_eq X p z hchart]
    exact ⟨hfinite.image affineEmbedding,
      (Set.ncard_image_of_injective _ affineEmbedding_injective).trans hcard⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveCutProjectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
def projectiveCutImage {a b : ℕ} (V : ProjectiveVariety a) (f : Poly a)
    (φ : LinearProjection a b) : ProjectiveVariety b :=
  ProjectiveVariety.closure {z | ∃ v ∈ V.affineCone.points,
    MvPolynomial.eval v f = 0 ∧ ∃ hv : φ v ≠ 0, Projectivization.mk ℂ (φ v) hv = z}
theorem cone_cut_mem {a : ℕ} (V : ProjectiveVariety a) (f : Poly a) (v : Point a)
    (hv : v ∈ V.affineCone.points) (hf : MvPolynomial.eval v f = 0) :
    v ∈ (V.affineCone.cut f).points := by
  rw [AffineVariety.cut, AffineVariety.points_ofIdeal]
  have hI : V.ideal ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom := fun g hg => hv g hg
  have hfI : Ideal.span {f} ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom := by
    apply Ideal.span_le.mpr
    rintro g rfl
    simpa [MvPolynomial.aeval_eq_eval] using hf
  exact fun g hg => sup_le hI hfI hg
set_option maxHeartbeats 800000 in
theorem cone_cut_projection_dimension {a b k : ℕ} (V : ProjectiveVariety a)
    (hV : V.IsIrreducible) (hdim : V.affineCone.dimension = k+1)
    (f : Poly a) (hf : f ∉ V.ideal) (φ : LinearProjection a b) :
    ((⟨φ, 0⟩ : AffineProjection a b).image (V.affineCone.cut f)).dimension ≤ k := by
  let K := V.ideal ⊔ Ideal.span {f}
  let Q := OAI.QuarticPowerFree.coordinateHilbert K
  let A := V.affineCone.cut f
  let W := (⟨φ, 0⟩ : AffineProjection a b).image A
  letI : V.ideal.IsPrime := hV
  have hQdeg : Q.natDegree ≤ k :=
    (OAI.QuarticPowerFree.proper_cut_hilbert_polynomial V.ideal f hf
      (OAI.QuarticPowerFree.coordinateHilbert V.ideal) Q
      ((OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal).mono (fun _ h => h.symm))
      ((OAI.QuarticPowerFree.coordinateHilbert_eventually K).mono (fun _ h => h.symm))
      k hdim.le).1
  have hpb : (⟨φ, 0⟩ : AffineProjection a b).pullback = linearPullback φ := by
    ext j
    simp [AffineProjection.pullback, linearPullback]
  have hWideal : W.ideal = A.ideal.comap (linearPullback φ).toRingHom := by
    change A.ideal.comap (⟨φ, 0⟩ : AffineProjection a b).pullback.toRingHom = _
    rw [hpb]
  have hproj (T : ℕ) : W.hilbert T ≤ A.hilbert T := by
    have h := OAI.QuarticPowerFree.polynomial_projection_hilbert_le A.ideal W.ideal
      (linearCoordinate φ) 1
      (fun j => (linearCoordinate_homogeneous _ j).totalDegree_le) (fun F => by
        rw [Ideal.Quotient.eq_zero_iff_mem, hWideal, Ideal.mem_comap]
        rfl) T
    change W.hilbert T ≤ A.hilbert (1*T) at h
    simpa only [Nat.one_mul] using h
  have hcut (T : ℕ) : A.hilbert T ≤ Module.finrank ℂ
      ((OAI.QuarticPowerFree.totalSpace T).map (Ideal.Quotient.mkₐ ℂ K).toLinearMap) :=
    OAI.QuarticPowerFree.quotient_hilbert_le K A.ideal Ideal.le_radical T
  have hWQ : ∀ᶠ T : ℕ in Filter.atTop, W.hilbertPolynomial.eval (T : ℚ) ≤ Q.eval (T : ℚ) := by
    filter_upwards [W.hilbert_eventually, OAI.QuarticPowerFree.coordinateHilbert_eventually K]
      with T hW hQ
    rw [← hW, ← hQ]
    exact_mod_cast (hproj T).trans (hcut T)
  have hnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ W.hilbertPolynomial.eval (T : ℚ) := by
    filter_upwards [W.hilbert_eventually] with T hT
    rw [← hT]
    positivity
  exact (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hnonneg hWQ).trans hQdeg
set_option maxHeartbeats 800000 in
theorem cone_cut_image_ideal_le {a b e : ℕ} (V : ProjectiveVariety a) (f : Poly a)
    (hf : f.IsHomogeneous e) (φ : LinearProjection a b) :
    ((⟨φ, 0⟩ : AffineProjection a b).image (V.affineCone.cut f)).ideal ≤
      (projectiveCutImage V f φ).ideal := by
  intro F hF
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  rintro w ⟨hw, v, hv, hvf, hφ, heq⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w (φ v) hw hφ).mp heq.symm
  have hcv : c • v ∈ (V.affineCone.cut f).points := by
    apply cone_cut_mem V f _ (cone_smul_mem V v hv c)
    rw [Bridges.homogeneous_eval_smul f hf, hvf, mul_zero]
  have hpull : (⟨φ, 0⟩ : AffineProjection a b).pullback F ∈ (V.affineCone.cut f).ideal := hF
  have hz := hcv _ hpull
  rw [AffineProjection.eval_pullback] at hz
  have hvec : (⟨φ, 0⟩ : AffineProjection a b).apply (c • v) = w := by
    simpa [AffineProjection.apply, map_smul] using hc
  rwa [hvec] at hz
set_option maxHeartbeats 800000 in
theorem cone_cut_image_separator {a b k e : ℕ} (V : ProjectiveVariety a)
    (hV : V.IsIrreducible) (hdim : V.affineCone.dimension = k+1)
    (f : Poly a) (hfhom : f.IsHomogeneous e) (hf : f ∉ V.ideal)
    (φ : LinearProjection a b) (Y : ProjectiveVariety b)
    (hYne : Y.points.Nonempty) (hYdim : Y.dimension = k) :
    ∃ (H : Poly b) (E : ℕ), H.IsHomogeneous E ∧ H ∉ Y.ideal ∧
      H ∈ (projectiveCutImage V f φ).ideal := by
  let W := (⟨φ, 0⟩ : AffineProjection a b).image (V.affineCone.cut f)
  let Z := projectiveCutImage V f φ
  have hWdim := cone_cut_projection_dimension V hV hdim f hf φ
  change W.dimension ≤ k at hWdim
  have hYcone : Y.affineCone.dimension = k+1 := by rw [Y.dimension_cone hYne, hYdim]
  have hnot : ¬ Z.ideal ≤ Y.ideal := by
    intro hZY
    have hWY : W.ideal ≤ Y.ideal := (cone_cut_image_ideal_le V f hfhom φ).trans hZY
    have hle : ∀ᶠ T : ℕ in Filter.atTop,
        Y.affineCone.hilbertPolynomial.eval (T : ℚ) ≤ W.hilbertPolynomial.eval (T : ℚ) := by
      filter_upwards [Y.affineCone.hilbert_eventually, W.hilbert_eventually] with T hY hW
      rw [← hY, ← hW]
      exact_mod_cast OAI.QuarticPowerFree.quotient_hilbert_le W.ideal Y.ideal hWY T
    have hnonneg : ∀ᶠ T : ℕ in Filter.atTop, 0 ≤ Y.affineCone.hilbertPolynomial.eval (T : ℚ) := by
      filter_upwards [Y.affineCone.hilbert_eventually] with T hT
      rw [← hT]
      positivity
    have hdl := OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hnonneg hle
    change Y.affineCone.dimension ≤ W.dimension at hdl
    omega
  change ¬ ∀ G, G ∈ Z.ideal → G ∈ Y.ideal at hnot
  push Not at hnot
  obtain ⟨G, hGZ, hGY⟩ := hnot
  have hex : ∃ d, MvPolynomial.homogeneousComponent d G ∉ Y.ideal := by
    by_contra hn
    push Not at hn
    apply hGY
    rw [← MvPolynomial.sum_homogeneousComponent G]
    exact Y.ideal.sum_mem (fun d _ => hn d)
  obtain ⟨d, hd⟩ := hex
  exact ⟨MvPolynomial.homogeneousComponent d G, d,
    MvPolynomial.homogeneousComponent_isHomogeneous d G, hd,
    MvPolynomial.homogeneousComponent_mem_of_mem Z.isHomogeneous hGZ d⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialIntersectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem equal_dimension_separator {n l : ℕ} (X W : AffineVariety n)
    (hX : X.IsIrreducible) (hW : W.IsIrreducible) (hl : 1 ≤ l)
    (hXd : X.dimension = l) (hWd : W.dimension = l) (hne : X ≠ W) :
    ∃ f : Poly n, f ∈ W.ideal ∧ f ∉ X.ideal := by
  have hnot : ¬ W.ideal ≤ X.ideal := by
    intro hle
    letI : W.ideal.IsPrime := hW
    have he := OAI.QuarticPowerFree.prime_same_dimension_eq (h := l-1)
      W.ideal X.ideal hle (by change W.dimension = _; omega)
      (by change X.dimension = _; omega)
    exact hne (AffineVariety.ext he.symm)
  change ¬ ∀ f, f ∈ W.ideal → f ∈ X.ideal at hnot
  push Not at hnot
  exact hnot
theorem projectiveHomogenize_eval_cons {n : ℕ} (f : Poly n) (x : Point n) :
    MvPolynomial.eval (Fin.cons 1 x) (projectiveHomogenize f.totalDegree f) =
      MvPolynomial.eval x f := by
  have h := congrArg (MvPolynomial.aeval x) (projectiveHomogenize_aeval f)
  rw [MvPolynomial.comp_aeval_apply] at h
  have hcoords : (fun j : Fin (n+1) => MvPolynomial.aeval x
      ((Fin.cons (1 : Poly n) MvPolynomial.X : Fin (n+1) → Poly n) j)) =
      Fin.cons (1 : ℂ) x := by
    ext j
    cases j using Fin.cases <;> simp
  rw [hcoords] at h
  simpa only [MvPolynomial.aeval_eq_eval] using h
set_option maxHeartbeats 800000 in
theorem radial_fiber_avoids_proper_cut {n l : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (hXd : X.dimension = l) (p : Point n)
    (himage : (radialImage p X).dimension = l) (hactual : ∃ x ∈ X.points, x ≠ p)
    (f : Poly n) (hf : f ∉ X.ideal) :
    ∃ (H : Poly n) (e : ℕ), H.IsHomogeneous e ∧ H ∉ (radialImage p X).ideal ∧
      ∀ z : ProjectivePoint n, MvPolynomial.eval z.rep H ≠ 0 →
        ∀ x ∈ radialFiber p X z, MvPolynomial.eval x f ≠ 0 := by
  let V := projectiveClosure X
  let F := projectiveHomogenize f.totalDegree f
  let φ := radialLinearProjection p
  let Y := radialImage p X
  obtain ⟨x0, hx0, hx0ne⟩ := hactual
  have hVne : V.points.Nonempty :=
    ⟨affineEmbedding x0, (affineEmbedding_mem_closure X x0).2 hx0⟩
  have hVdim : V.affineCone.dimension = l+1 := by
    rw [V.dimension_cone hVne, projectiveClosure_dimension X ⟨x0, hx0⟩, hXd]
  have hVprime : V.IsIrreducible := projectiveClosure_isIrreducible X hX
  have hFhom : F.IsHomogeneous f.totalDegree := projectiveHomogenize_homogeneous _ _
  have hFnot : F ∉ V.ideal := by
    intro h
    apply hf
    have hh := projectiveClosure_aeval_mem X F h
    rwa [projectiveHomogenize_aeval] at hh
  have hYne : Y.points.Nonempty :=
    ⟨radialProjection p x0 hx0ne, ProjectiveVariety.subset_closure _ ⟨x0, hx0, hx0ne, rfl⟩⟩
  obtain ⟨H, e, hHhom, hHnot, hHZ⟩ := cone_cut_image_separator V hVprime hVdim F
    hFhom hFnot φ Y hYne himage
  refine ⟨H, e, hHhom, hHnot, ?_⟩
  intro z hz x hx hfx
  obtain ⟨hxX, hxne, hproj⟩ := hx
  have hcons0 : (Fin.cons (1 : ℂ) x : Point (n+1)) ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin (n+1))
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hh)
  have hconsV : Fin.cons (1 : ℂ) x ∈ V.affineCone.points := by
    apply (ProjectiveVariety.mem_points_mk_iff V _ hcons0).1
    exact (affineEmbedding_mem_closure X x).2 hxX
  have hconsF : MvPolynomial.eval (Fin.cons 1 x) F = 0 :=
    (projectiveHomogenize_eval_cons f x).trans hfx
  have hφ : φ (Fin.cons 1 x) ≠ 0 := by
    simpa only [φ, radialLinearProjection_cons] using sub_ne_zero.mpr hxne
  have hzZ : z ∈ (projectiveCutImage V F φ).points := by
    apply ProjectiveVariety.subset_closure
    refine ⟨Fin.cons 1 x, hconsV, hconsF, hφ, ?_⟩
    simpa only [φ, radialLinearProjection_cons, radialProjection] using hproj
  have hzcone : z.rep ∈ (projectiveCutImage V F φ).affineCone.points := by
    apply (ProjectiveVariety.mem_points_mk_iff _ _ z.rep_nonzero).1
    simpa using hzZ
  apply hz
  simpa only [MvPolynomial.aeval_eq_eval] using hzcone H hHZ
theorem radial_fibers_disjoint_open {n l : ℕ} (X W : AffineVariety n)
    (hX : X.IsIrreducible) (hW : W.IsIrreducible) (hl : 1 ≤ l)
    (hXd : X.dimension = l) (hWd : W.dimension = l) (hne : X ≠ W)
    (p : Point n) (himage : (radialImage p X).dimension = l)
    (hactual : ∃ x ∈ X.points, x ≠ p) :
    ∃ (H : Poly n) (e : ℕ), H.IsHomogeneous e ∧ H ∉ (radialImage p X).ideal ∧
      ∀ z : ProjectivePoint n, MvPolynomial.eval z.rep H ≠ 0 →
        Disjoint (radialFiber p X z) (radialFiber p W z) := by
  obtain ⟨f, hfW, hfX⟩ := equal_dimension_separator X W hX hW hl hXd hWd hne
  obtain ⟨H, e, hhom, hnot, havoid⟩ := radial_fiber_avoids_proper_cut X hX hXd p
    himage hactual f hfX
  refine ⟨H, e, hhom, hnot, ?_⟩
  intro z hz
  rw [Set.disjoint_left]
  intro x hxX hxW
  apply havoid z hz x hxX
  simpa only [MvPolynomial.aeval_eq_eval] using hxW.1 f hfW
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SimultaneousRadialFiberSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem projective_homogeneous_nonzero_point {n e : ℕ} (Y : ProjectiveVariety n)
    (H : Poly n) (hh : H.IsHomogeneous e) (hn : H ∉ Y.ideal) :
    ∃ z ∈ Y.points, MvPolynomial.eval z.rep H ≠ 0 := by
  rw [← Y.vanishingIdeal_points] at hn
  change H ∉ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives Y.points) at hn
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨v, ⟨hv0, hvY⟩, hvH⟩ := hn
  refine ⟨Projectivization.mk ℂ v hv0, hvY, ?_⟩
  intro hz
  apply hvH
  simpa only [MvPolynomial.aeval_eq_eval] using
    (Bridges.homogeneous_eval_zero_mk_iff H hh v hv0).1 hz
set_option maxHeartbeats 800000 in
theorem simultaneous_radial_fibers {n l : ℕ} (J : AffineFamily.Family n)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety n) (hY : Y ∈ J)
    (p : Point n) (himage : (radialImage p Y).dimension = l)
    (himages : ∀ V ∈ J, radialImage p V = radialImage p Y)
    (r : AffineVariety n → ℕ)
    (hgen : ∀ V ∈ J, GenericallyFiniteRadialDegree p V (r V))
    (f : Poly n) (hfY : f ∈ Y.ideal)
    (hproper : ∃ y ∈ Y.points, ∃ t : ℂ, MvPolynomial.eval (p + t • (y-p)) f ≠ 0) :
    ∃ z ∈ (radialImage p Y).points, rayPolynomial p z.rep f ≠ 0 ∧
      (∀ V ∈ J, (radialFiber p V z).Finite ∧ (radialFiber p V z).ncard = r V) ∧
      ∀ V ∈ J, ∀ W ∈ J, V ≠ W → Disjoint (radialFiber p V z) (radialFiber p W z) := by
  let Z := radialImage p Y
  have hZprime : Z.IsIrreducible := radialImage_irreducible p Y (hJ Y hY).1
    (radial_actual_of_generic Y p (hgen Y hY))
  letI : Z.ideal.IsPrime := hZprime
  have hgw (V : J) : ∃ (g : Poly n) (d : ℕ), g.IsHomogeneous d ∧ g ∉ Z.ideal ∧
      ∀ z ∈ Z.points, MvPolynomial.aeval z.rep g ≠ 0 →
        (radialFiber p V.val z).Finite ∧ (radialFiber p V.val z).ncard = r V.val := by
    obtain ⟨_, g, d, hhom, hnot, hgeneric⟩ := hgen V.val V.property
    rw [himages V.val V.property] at hnot hgeneric
    exact ⟨g, d, hhom, hnot, hgeneric⟩
  choose g d hghom hgnot hgeneric using hgw
  let Pairs := {a : J × J // a.1 ≠ a.2}
  have hpw (a : Pairs) : ∃ (H : Poly n) (e : ℕ), H.IsHomogeneous e ∧ H ∉ Z.ideal ∧
      ∀ z : ProjectivePoint n, MvPolynomial.eval z.rep H ≠ 0 →
        Disjoint (radialFiber p a.val.1.val z) (radialFiber p a.val.2.val z) := by
    let V := a.val.1.val
    let W := a.val.2.val
    have hne : V ≠ W := fun he => a.property (Subtype.ext he)
    have hVdim : (radialImage p V).dimension = l := by
      rw [himages V a.val.1.property]
      exact himage
    obtain ⟨H, e, hh, hn, hdisj⟩ := radial_fibers_disjoint_open V W
      (hJ V a.val.1.property).1 (hJ W a.val.2.property).1 hl
      (hJ V a.val.1.property).2 (hJ W a.val.2.property).2 hne p hVdim
      (radial_actual_of_generic V p (hgen V a.val.1.property))
    rw [himages V a.val.1.property] at hn
    exact ⟨H, e, hh, hn, hdisj⟩
  choose H e hHhom hHnot hdisj using hpw
  obtain ⟨H0, e0, h0hom, h0not, h0ray⟩ := ray_nonzero_principal_open p Y f hfY hproper
  let Q := H0 * (∏ V : J, g V) * (∏ a : Pairs, H a)
  have hgp : (∏ V : J, g V) ∉ Z.ideal := by
    intro h
    obtain ⟨V, _, hV⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hgnot V hV
  have hHp : (∏ a : Pairs, H a) ∉ Z.ideal := by
    intro h
    obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hHnot a ha
  have hQnot : Q ∉ Z.ideal := by
    intro h
    rcases hZprime.mem_or_mem h with h | h
    · exact (hZprime.mem_or_mem h).elim h0not hgp
    · exact hHp h
  have hQhom : Q.IsHomogeneous (e0 + (∑ V : J, d V) + ∑ a : Pairs, e a) :=
    (h0hom.mul (MvPolynomial.IsHomogeneous.prod Finset.univ g d (fun V _ => hghom V))).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ H e (fun a _ => hHhom a))
  obtain ⟨z, hz, hzQ⟩ := projective_homogeneous_nonzero_point Z Q hQhom hQnot
  have hzparts : MvPolynomial.eval z.rep H0 ≠ 0 ∧
      (∏ V : J, MvPolynomial.eval z.rep (g V)) ≠ 0 ∧
      (∏ a : Pairs, MvPolynomial.eval z.rep (H a)) ≠ 0 := by
    simpa only [Q, map_mul, map_prod, mul_ne_zero_iff, and_assoc] using hzQ
  refine ⟨z, hz, h0ray z hzparts.1, ?_, ?_⟩
  · intro V hV
    apply hgeneric ⟨V, hV⟩ z hz
    have h := (Finset.prod_ne_zero_iff.mp hzparts.2.1) ⟨V, hV⟩ (Finset.mem_univ _)
    simpa only [MvPolynomial.aeval_eq_eval] using h
  · intro V hV W hW hne
    let a : Pairs := ⟨(⟨V, hV⟩, ⟨W, hW⟩), fun he => hne (congrArg Subtype.val he)⟩
    exact hdisj a z ((Finset.prod_ne_zero_iff.mp hzparts.2.2) a (Finset.mem_univ _))
end
end DistinctDistances.TrackA
end
