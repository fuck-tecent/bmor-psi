import Mathlib
import Conjectures.Erdos.P1083.Part069
import Conjectures.Erdos.P1083.Part070

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.NarrowSolutionListSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem narrow_parameter_solution_list {n l : ℕ} (J : AffineFamily.Family n)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety n) (hY : Y ∈ J)
    (S : Finset (Point n)) (himage : ∀ p ∈ S, (radialImage p Y).dimension = l) :
    ∃ y ∈ Y.points, ∃ Q : Finset (Point (n+1)),
      Q.card = ∑ p ∈ S, (groupDepth p J Y - 1) ∧
      ∀ q ∈ Q, ∃ p ∈ S, ∃ V ∈ J, ∃ hpy : y ≠ p,
        Fin.tail q ∈ V.points ∧
        (radialFiber p V (radialProjection p y hpy)).Finite ∧
        (∀ W ∈ J, Fin.tail q ∈ W.points → W = V) ∧
        p = lineParameterPoint y q := by
  obtain ⟨y, hy, hgood⟩ := common_actual_radial_root_counts J hl hJ Y hY S himage
  let hpy (p : S) : y ≠ p.val := (hgood p.val p.property).choose
  let T (p : S) : Set (Point n) :=
    groupMovingFiber J p.val Y (radialProjection p.val y (hpy p)) y
  have hfinite (p : S) : (T p).Finite := (hgood p.val p.property).choose_spec.1
  letI (p : S) : Fintype (T p) := (hfinite p).fintype
  let U := (p : S) × T p
  have hparam : ∀ u : U, ∃ t : ℂ, u.1.val = y + t • (u.2.val-y) := by
    intro u
    obtain ⟨V, hV, hx, hf, hu, t, ht, htu⟩ :=
      (hgood u.1.val u.1.property).choose_spec.2.2 u.2.val u.2.property
    exact ⟨t, ht⟩
  choose τ hτ using hparam
  let q (u : U) : Point (n+1) := Fin.cons (τ u) u.2.val
  have htail (u : U) : Fin.tail (q u) = u.2.val := Fin.tail_cons _ _
  have hmap (u : U) : lineParameterPoint y (q u) = u.1.val := by
    simpa only [lineParameterPoint, q, Fin.cons_zero, Fin.tail_cons] using (hτ u).symm
  have hinj : Function.Injective q := by
    intro a b he
    have hp : a.1 = b.1 := Subtype.ext
      ((hmap a).symm.trans ((congrArg (lineParameterPoint y) he).trans (hmap b)))
    have hx : a.2.val = b.2.val :=
      (htail a).symm.trans ((congrArg Fin.tail he).trans (htail b))
    cases a with
    | mk p x =>
      cases b with
      | mk r z =>
        cases hp
        exact congrArg (Sigma.mk p) (Subtype.ext hx)
  let Q := Finset.univ.image q
  refine ⟨y, hy, Q, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma]
    calc
      (∑ p : S, Fintype.card (T p)) = ∑ p : S, (groupDepth p.val J Y - 1) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Set.fintypeCard_eq_ncard]
        exact (hgood p.val p.property).choose_spec.2.1
      _ = ∑ p ∈ S, (groupDepth p J Y - 1) :=
        Finset.sum_coe_sort S (fun p => groupDepth p J Y - 1)
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨V, hV, hx, hf, huniq, hparameter⟩ :=
      (hgood u.1.val u.1.property).choose_spec.2.2 u.2.val u.2.property
    refine ⟨u.1.val, u.1.property, V, hV, hpy u.1, ?_, hf, ?_, (hmap u).symm⟩
    · rw [htail]
      exact hx.1
    · simpa only [htail] using huniq
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NarrowBezoutCountSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem narrow_root_count_dimensional {n l : ℕ} (J : AffineFamily.Family n)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety n) (hY : Y ∈ J)
    (S : Finset (Point n)) (E : Set (Poly n)) (L : ℕ) (hL : 1 ≤ L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (hS : IsolatedPoints E S)
    (himage : ∀ p ∈ S, (radialImage p Y).dimension = l) :
    (∑ p ∈ S, ((groupDepth p J Y - 1 : ℕ) : ℚ)) ≤
      (l+1 : ℕ) * AffineFamily.degree J * (2*L : ℕ)^(l+1) := by
  obtain ⟨y, hy, Q, hcard, hgood⟩ := narrow_parameter_solution_list J hl hJ Y hY S himage
  let R (V : AffineVariety n) :=
    Q.filter (fun (q : Point (n+1)) => Fin.tail q ∈ V.points)
  let φ := polynomialPointPullback (lineParameterCoordinate y)
  let E' : Set (Poly (n+1)) := φ.toRingHom '' E
  have hE' : ∀ f ∈ E', f.totalDegree ≤ 2*L := by
    rintro f ⟨g, hg, rfl⟩
    exact (lineParameter_pullback_degree y g).trans (Nat.mul_le_mul_left 2 (hE g hg))
  have hbound : ∀ V ∈ J,
      ((R V).card : ℚ) ≤ (l+1 : ℕ) * V.degree * (2*L : ℕ)^(l+1) := by
    intro V hV
    have hpure : (lineCylinder V).IsPure (l+1) := by
      rw [← (hJ V hV).2]
      exact lineCylinder_pure V (hJ V hV).1
    have hisolated : ∀ q ∈ R V,
        pointIdeal q ∈ ((lineCylinder V).ideal ⊔ Ideal.span E').minimalPrimes := by
      intro q hq
      obtain ⟨hqQ, hqV⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hp, W, hW, hpy, hxW, hfinite, huniq, hmap⟩ := hgood q hqQ
      have hVW : V = W := huniq V hV hqV
      have hfV : (radialFiber p V (radialProjection p y hpy)).Finite := by
        rwa [hVW]
      have ht : p = y + q 0 • (Fin.tail q-y) := hmap
      have h := lineCylinder_isolated_parameter V (Ideal.span E) p y (Fin.tail q)
        hpy hqV (q 0) ht (hS p hp) hfV
      simpa only [Fin.cons_self_tail, Ideal.map_span, φ, E'] using h
    have hbez := fa_bezout_relative_points (lineCylinder V) (l+1) hpure E'
      (2*L) (by omega) hE' (R V) hisolated
    have hdegree := lineCylinder_degree_le V (hJ V hV).1
    rw [(hJ V hV).2] at hdegree
    exact hbez.trans (mul_le_mul_of_nonneg_right hdegree (pow_nonneg (Nat.cast_nonneg _) _))
  have hcover : Q ⊆ J.biUnion R := by
    intro q hq
    obtain ⟨p, hp, V, hV, hpy, hxV, hf, hu, hm⟩ := hgood q hq
    exact Finset.mem_biUnion.mpr ⟨V, hV, Finset.mem_filter.mpr ⟨hq, hxV⟩⟩
  have hcount : Q.card ≤ ∑ V ∈ J, (R V).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    (∑ p ∈ S, ((groupDepth p J Y - 1 : ℕ) : ℚ)) = (Q.card : ℚ) := by
      exact_mod_cast hcard.symm
    _ ≤ ∑ V ∈ J, ((R V).card : ℚ) := by exact_mod_cast hcount
    _ ≤ ∑ V ∈ J, (l+1 : ℕ) * V.degree * (2*L : ℕ)^(l+1) :=
      Finset.sum_le_sum hbound
    _ = (l+1 : ℕ) * AffineFamily.degree J * (2*L : ℕ)^(l+1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NarrowRootBoundSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem narrow_root_count_bound {n l : ℕ} (J : AffineFamily.Family n)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety n) (hY : Y ∈ J)
    (S : Finset (Point n)) (E : Set (Poly n)) (L : ℕ) (hL : 1 ≤ L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (hS : IsolatedPoints E S)
    (himage : ∀ p ∈ S, (radialImage p Y).dimension = l) :
    (∑ p ∈ S, ((groupDepth p J Y - 1 : ℕ) : ℚ)) ≤
      ((n+1 : ℕ) * (2 : ℚ)^(n+1)) * AffineFamily.degree J * (L : ℚ)^(l+1) := by
  have hdim : l ≤ n := by
    rw [← (hJ Y hY).2]
    exact pooling_dimension_le_ambient Y (hJ Y hY).1
  have hdegree : (0 : ℚ) ≤ AffineFamily.degree J := by
    apply Finset.sum_nonneg
    intro V hV
    exact zero_le_one.trans (V.one_le_degree (hJ V hV).1.ne_top)
  have hfactor : (l+1 : ℕ) * (2 : ℚ)^(l+1) ≤ (n+1 : ℕ) * (2 : ℚ)^(n+1) := by
    apply mul_le_mul
    · exact_mod_cast Nat.add_le_add_right hdim 1
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact pow_nonneg (by norm_num) _
    · exact Nat.cast_nonneg _
  calc
    _ ≤ (l+1 : ℕ) * AffineFamily.degree J * (2*L : ℕ)^(l+1) :=
      narrow_root_count_dimensional J hl hJ Y hY S E L hL hE hS himage
    _ = ((l+1 : ℕ) * (2 : ℚ)^(l+1)) * AffineFamily.degree J * (L : ℚ)^(l+1) := by
      push_cast
      rw [mul_pow]
      ring
    _ ≤ ((n+1 : ℕ) * (2 : ℚ)^(n+1)) * AffineFamily.degree J * (L : ℚ)^(l+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hdegree)
        (pow_nonneg (Nat.cast_nonneg _) _)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.DepthAlgebra
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open Filter
open scoped BigOperators Classical Topology
theorem dep_radial_degree_exists {d : ℕ} (Y : AffineVariety d) (hY : Y.IsIrreducible)
    (l : ℕ) (hl : 1 ≤ l) (hdim : Y.dimension = l) (p : Point d)
    (himage : (radialImage p Y).dimension = l) :
    GenericallyFiniteRadialDegree p Y (radialMapDegree p Y) := by
  have hex := radial_generic_degree_exists Y hY hl hdim p himage
  simpa only [radialMapDegree, dif_pos hex] using hex.choose_spec
theorem dep_depth_to_degree {d : ℕ} (J : AffineFamily.Family d) (l : ℕ)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (p : Point d) (R : ℚ)
    (himages : ∀ Y ∈ J, (radialImage p Y).dimension = l)
    (hmult : ∀ Y ∈ J, Y.multiplicity p ≤ Y.degree / 2)
    (hdepth : ∀ Y ∈ J, (groupDepth p J Y : ℚ) ≤ R) :
    AffineFamily.degree J ≤ 2 * R * ProjectiveFamily.degree (projectedFamily p J) := by
  classical
  let F : ProjectiveFamily.Family d := projectedFamily p J
  have himageDegreeNonneg (Y : AffineVariety d) : 0 ≤ (radialImage p Y).degree := by
    unfold ProjectiveVariety.degree
    exact OAI.PiExponentJets.W22.actualMultiplicity_nonneg _ _ _ (le_rfl)
  have hcarrierBound (Y : AffineVariety d) (hY : Y ∈ J) :
      Y.degree ≤ 2 * (radialMapDegree p Y : ℚ) * (radialImage p Y).degree := by
    obtain ⟨hYirr, hYdim⟩ := hJ Y hY
    have hfinite := dep_radial_degree_exists Y hYirr l hl hYdim p (himages Y hY)
    have hformula := poly_projection_radial Y hYirr l hl hYdim p (himages Y hY)
      (radialMapDegree p Y) hfinite
    linarith [hmult Y hY]
  have hfiberBound (Y : AffineVariety d) (hY : Y ∈ J) :
      (∑ Z ∈ J.filter (fun Z => radialImage p Z = radialImage p Y), Z.degree) ≤
        2 * (groupDepth p J Y : ℚ) * (radialImage p Y).degree := by
    let fiber := J.filter (fun Z => radialImage p Z = radialImage p Y)
    calc
      (∑ Z ∈ fiber, Z.degree) ≤
          ∑ Z ∈ fiber, 2 * (radialMapDegree p Z : ℚ) * (radialImage p Y).degree := by
        apply Finset.sum_le_sum
        intro Z hZ
        obtain ⟨hZJ, hZimage⟩ := Finset.mem_filter.mp hZ
        have hZbound := hcarrierBound Z hZJ
        rw [hZimage] at hZbound
        exact hZbound
      _ = (∑ Z ∈ fiber, (radialMapDegree p Z : ℚ)) *
          (2 * (radialImage p Y).degree) := by
        calc
          (∑ Z ∈ fiber, 2 * (radialMapDegree p Z : ℚ) * (radialImage p Y).degree) =
              ∑ Z ∈ fiber, (radialMapDegree p Z : ℚ) *
                (2 * (radialImage p Y).degree) := by
            apply Finset.sum_congr rfl
            intro Z hZ
            ring
          _ = (∑ Z ∈ fiber, (radialMapDegree p Z : ℚ)) *
              (2 * (radialImage p Y).degree) := (Finset.sum_mul ..).symm
      _ = 2 * (groupDepth p J Y : ℚ) * (radialImage p Y).degree := by
        simp [fiber, groupDepth, Nat.cast_sum]
        ring
  have hgroupBound (W : ProjectiveVariety d) (hW : W ∈ F) :
      (∑ Z ∈ J.filter (fun Z => radialImage p Z = W), Z.degree) ≤ 2 * R * W.degree := by
    obtain ⟨Y₀, hY₀, hY₀W⟩ := Finset.mem_image.mp hW
    have hfiber := hfiberBound Y₀ hY₀
    rw [← hY₀W]
    calc
      (∑ Z ∈ J.filter (fun Z => radialImage p Z = radialImage p Y₀), Z.degree) ≤
          2 * (groupDepth p J Y₀ : ℚ) * (radialImage p Y₀).degree := hfiber
      _ ≤ 2 * R * (radialImage p Y₀).degree := by
        calc
          2 * (groupDepth p J Y₀ : ℚ) * (radialImage p Y₀).degree =
              2 * ((groupDepth p J Y₀ : ℚ) * (radialImage p Y₀).degree) := by ring
          _ ≤ 2 * (R * (radialImage p Y₀).degree) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hdepth Y₀ hY₀) (himageDegreeNonneg Y₀)) (by norm_num)
          _ = 2 * R * (radialImage p Y₀).degree := by ring
  have hfilterImage : J.filter (fun Y => radialImage p Y ∈ F) = J := by
    apply Finset.filter_eq_self.mpr
    intro Y hY
    exact Finset.mem_image.mpr ⟨Y, hY, rfl⟩
  have hpartition :
      (∑ Y ∈ J, Y.degree) =
        ∑ W ∈ F, ∑ Y ∈ J.filter (fun Y => radialImage p Y = W), Y.degree := by
    calc
      (∑ Y ∈ J, Y.degree) =
          ∑ Y ∈ J.filter (fun Y => radialImage p Y ∈ F), Y.degree := by rw [hfilterImage]
      _ = ∑ W ∈ F, ∑ Y ∈ J.filter (fun Y => radialImage p Y = W), Y.degree :=
        (Finset.sum_fiberwise_eq_sum_filter J F (radialImage p) (fun Y => Y.degree)).symm
  change (∑ Y ∈ J, Y.degree) ≤ 2 * R * (∑ W ∈ F, W.degree)
  calc
    (∑ Y ∈ J, Y.degree) =
        ∑ W ∈ F, ∑ Y ∈ J.filter (fun Y => radialImage p Y = W), Y.degree := hpartition
    _ ≤ ∑ W ∈ F, 2 * R * W.degree := Finset.sum_le_sum fun W hW => hgroupBound W hW
    _ = 2 * R * (∑ W ∈ F, W.degree) := by rw [Finset.mul_sum]
theorem dep_row_deletion {d : ℕ} (centers : Finset (Point d))
    (J : AffineFamily.Family d) (mass : AffineVariety d → ℕ)
    (hcenters : 1 ≤ centers.card) (hmass : 1 ≤ ∑ Y ∈ J, mass Y)
    (bad : Finset (Point d × AffineVariety d)) (hbad : bad ⊆ centers.product J) :
    let total : ℝ := ∑ Y ∈ J, (mass Y : ℝ)
    let α : ℝ := (∑ a ∈ bad, (mass a.2 : ℝ)) / ((centers.card : ℝ) * total)
    ∃ badCenters : Finset (Point d), badCenters ⊆ centers ∧
      (badCenters.card : ℝ) ≤ (centers.card : ℝ) * Real.sqrt α ∧
      ∀ p ∈ centers, p ∉ badCenters →
        (∑ Y ∈ J.filter (fun Y => (p,Y) ∈ bad), (mass Y : ℝ)) ≤ total * Real.sqrt α := by
  classical
  dsimp only
  let total : ℝ := ∑ Y ∈ J, (mass Y : ℝ)
  let badMass : ℝ := ∑ a ∈ bad, (mass a.2 : ℝ)
  let α : ℝ := badMass / ((centers.card : ℝ) * total)
  change ∃ badCenters : Finset (Point d), badCenters ⊆ centers ∧
    (badCenters.card : ℝ) ≤ (centers.card : ℝ) * Real.sqrt α ∧
    ∀ p ∈ centers, p ∉ badCenters →
      (∑ Y ∈ J.filter (fun Y => (p,Y) ∈ bad), (mass Y : ℝ)) ≤ total * Real.sqrt α
  have hcentersPos : 0 < (centers.card : ℝ) := by
    have h : 0 < centers.card := by omega
    exact_mod_cast h
  have htotalPos : 0 < total := by
    dsimp [total]
    have h : 0 < ∑ Y ∈ J, mass Y := by omega
    exact_mod_cast h
  have hdenPos : 0 < (centers.card : ℝ) * total := mul_pos hcentersPos htotalPos
  have hbadMassNonneg : 0 ≤ badMass := by
    dsimp [badMass]
    exact Finset.sum_nonneg fun a ha => Nat.cast_nonneg (mass a.2)
  have hαNonneg : 0 ≤ α := by
    dsimp [α]
    exact div_nonneg hbadMassNonneg hdenPos.le
  have hrootNonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hrootSq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαNonneg
  have hbalance : badMass = α * (centers.card : ℝ) * total := by
    dsimp [α]
    field_simp [ne_of_gt hdenPos]
  let rowMass : Point d → ℝ := fun p =>
    ∑ Y ∈ J.filter (fun Y => (p,Y) ∈ bad), (mass Y : ℝ)
  have hrowNonneg (p : Point d) : 0 ≤ rowMass p := by
    dsimp [rowMass]
    exact Finset.sum_nonneg fun Y hY => Nat.cast_nonneg (mass Y)
  have hrowSum : (∑ p ∈ centers, rowMass p) = badMass := by
    dsimp [rowMass, badMass]
    simp only [Finset.sum_filter]
    change (∑ p ∈ centers, ∑ Y ∈ J,
      (fun a : Point d × AffineVariety d =>
        if a ∈ bad then (mass a.2 : ℝ) else 0) (p,Y)) = _
    rw [← Finset.sum_product']
    change (∑ a ∈ centers.product J,
      if a ∈ bad then (mass a.2 : ℝ) else 0) = _
    rw [← Finset.sum_filter]
    have hfilter : (centers.product J).filter (fun a => a ∈ bad) = bad := by
      apply Finset.ext
      intro a
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => h.2
      · intro ha
        exact ⟨hbad ha, ha⟩
    rw [hfilter]
  let threshold : ℝ := total * Real.sqrt α
  let badCenters : Finset (Point d) := centers.filter (fun p => threshold < rowMass p)
  have hbadCentersSubset : badCenters ⊆ centers := Finset.filter_subset _ _
  have hrowThreshold (p : Point d) (hp : p ∈ centers) (hpnot : p ∉ badCenters) :
      rowMass p ≤ threshold := by
    apply le_of_not_gt
    intro hlarge
    exact hpnot (Finset.mem_filter.mpr ⟨hp, hlarge⟩)
  have hbadRowsLower : (badCenters.card : ℝ) * threshold ≤
      ∑ p ∈ badCenters, rowMass p := by
    calc
      (badCenters.card : ℝ) * threshold = ∑ _p ∈ badCenters, threshold := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ badCenters, rowMass p :=
        Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
  have hbadRowsUpper : (∑ p ∈ badCenters, rowMass p) ≤ badMass := by
    calc
      (∑ p ∈ badCenters, rowMass p) ≤ ∑ p ∈ centers, rowMass p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hbadCentersSubset
        intro p hp hpn
        exact hrowNonneg p
      _ = badMass := hrowSum
  refine ⟨badCenters, hbadCentersSubset, ?_, ?_⟩
  · by_cases hrootZero : Real.sqrt α = 0
    · have hαZero : α = 0 := by rw [← hrootSq, hrootZero]; simp
      have hbadMassZero : badMass = 0 := by rw [hbalance, hαZero]; ring
      have hrowLeBadMass (p : Point d) (hp : p ∈ centers) : rowMass p ≤ badMass := by
        calc
          rowMass p ≤ ∑ q ∈ centers, rowMass q := by
            have hsingle : ({p} : Finset (Point d)) ⊆ centers := by simp [hp]
            have hs := Finset.sum_le_sum_of_subset_of_nonneg hsingle
              (fun q hq hqnot => hrowNonneg q)
            simpa using hs
          _ = badMass := hrowSum
      have hbadCentersEmpty : badCenters = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hlarge := (Finset.mem_filter.mp hp).2
        have hrowzero : rowMass p ≤ 0 := by
          simpa [hbadMassZero] using hrowLeBadMass p (Finset.mem_filter.mp hp).1
        have hthresholdZero : threshold = 0 := by simp [threshold, hrootZero]
        linarith
      simp [hbadCentersEmpty, hrootZero]
    · have hrootPos : 0 < Real.sqrt α :=
        lt_of_le_of_ne hrootNonneg (Ne.symm hrootZero)
      by_contra hlarge
      have hcount : (centers.card : ℝ) * Real.sqrt α < (badCenters.card : ℝ) :=
        lt_of_not_ge hlarge
      have hcountMul := mul_lt_mul_of_pos_right hcount (mul_pos htotalPos hrootPos)
      have hbalanceRoot :
          (centers.card : ℝ) * Real.sqrt α * (total * Real.sqrt α) =
            α * (centers.card : ℝ) * total := by
        calc
          (centers.card : ℝ) * Real.sqrt α * (total * Real.sqrt α) =
              (Real.sqrt α) ^ 2 * (centers.card : ℝ) * total := by ring
          _ = α * (centers.card : ℝ) * total := by rw [hrootSq]
      have hbadRowsUpper' : (badCenters.card : ℝ) * threshold ≤
          α * (centers.card : ℝ) * total := by
        calc
          (badCenters.card : ℝ) * threshold ≤ ∑ p ∈ badCenters, rowMass p := hbadRowsLower
          _ ≤ badMass := hbadRowsUpper
          _ = α * (centers.card : ℝ) * total := hbalance
      dsimp [threshold] at hcountMul hbadRowsUpper'
      rw [hbalanceRoot] at hcountMul
      linarith
  · intro p hp hpnot
    simpa [rowMass, threshold] using hrowThreshold p hp hpnot
theorem dep_first_cut_depth {d : ℕ} (J : AffineFamily.Family d) (l : ℕ)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety d) (hY : Y ∈ J)
    (p : Point d) (himage : (radialImage p Y).dimension = l)
    (f : Poly d) (L : ℕ) (hf : f.totalDegree ≤ L)
    (hzero : ∀ Z ∈ J, f ∈ Z.ideal)
    (hproper : ∃ y ∈ Y.points, ∃ t : ℂ, MvPolynomial.eval (p + t • (y-p)) f ≠ 0) :
    groupDepth p J Y ≤ L := by
  let G := J.filter (fun Z => radialImage p Z = radialImage p Y)
  have hGJ : G ⊆ J := Finset.filter_subset _ _
  have hG : AffineFamily.IsPure G l := fun Z hZ => hJ Z (hGJ hZ)
  have hYG : Y ∈ G := Finset.mem_filter.mpr ⟨hY, rfl⟩
  have himages : ∀ Z ∈ G, radialImage p Z = radialImage p Y :=
    fun Z hZ => (Finset.mem_filter.mp hZ).2
  have hgeneric : ∀ Z ∈ G, GenericallyFiniteRadialDegree p Z (radialMapDegree p Z) := by
    intro Z hZ
    exact dep_radial_degree_exists Z (hG Z hZ).1 l hl (hG Z hZ).2 p
      (by rw [himages Z hZ]; exact himage)
  obtain ⟨z, hz, hQne, hfibers, hdisjoint⟩ := simultaneous_radial_fibers G hl hG Y hYG p
    himage himages (radialMapDegree p) hgeneric f (hzero Y hY) hproper
  have hcount := radial_fiber_sum_le_ray_degree G p z f
    (fun Z hZ => hzero Z (hGJ hZ)) (fun Z hZ => (hfibers Z hZ).1) hdisjoint hQne
  have hsum : (∑ Z ∈ G, (radialFiber p Z z).ncard) = ∑ Z ∈ G, radialMapDegree p Z :=
    Finset.sum_congr rfl (fun Z hZ => (hfibers Z hZ).2)
  change (∑ Z ∈ G, radialMapDegree p Z) ≤ L
  rw [← hsum]
  exact hcount.trans hf
theorem dep_narrow_root_count (d : ℕ) :
    ∃ C : ℚ, 0 < C ∧ ∀ (J : AffineFamily.Family d) (l : ℕ),
      1 ≤ l → AffineFamily.IsPure J l → ∀ (Y : AffineVariety d), Y ∈ J →
      ∀ (S : Finset (Point d)) (E : Set (Poly d)) (L : ℕ),
      1 ≤ L → (∀ f ∈ E, f.totalDegree ≤ L) → IsolatedPoints E S →
      (∀ p ∈ S, (radialImage p Y).dimension = l) →
      (∑ p ∈ S, ((groupDepth p J Y - 1 : ℕ) : ℚ)) ≤
        C * AffineFamily.degree J * (L : ℚ)^(l+1) := by
  refine ⟨((d+1 : ℕ) : ℚ) * (2 : ℚ)^(d+1), by positivity, ?_⟩
  intro J l hl hJ Y hY S E L hL hE hS himage
  exact narrow_root_count_bound J hl hJ Y hY S E L hL hE hS himage
theorem dep_sylvester_rank {F : Type*} [Field F] (L : ℕ) (hL : 1 ≤ L)
    (f g : MvPolynomial (Fin 2) F) (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L)
    (hnonzero : f ≠ 0 ∨ g ≠ 0) :
    Matrix.rank (sylvesterMatrix L f g) = 2*L - (binaryGcd f g).totalDegree := by
  exact sylvester_rank_core L hL f g hf hg hnonzero
theorem dep_wide_rank_loss {d : ℕ} (X : AffineVariety d) (hX : X.IsIrreducible)
    (J : AffineFamily.Family d) (l : ℕ) (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l)
    (Y : AffineVariety d) (hY : Y ∈ J) (E : Set (Poly d)) (L q r : ℕ)
    (hL : 1 ≤ L) (hrL : r ≤ L) (hgap : 2*q+8 ≤ r)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L)
    (hcomponents : ∀ Z ∈ J, Z.IsComponentOf (Ideal.span E))
    (hgeneric : GenericMovingRootBound X Y J q)
    (S : Finset (Point d)) (hS : ∀ p ∈ S, p ∈ X.points)
    (himages : ∀ p ∈ S, (radialImage p Y).dimension = l) :
    ∃ (A : Matrix (Fin (2*L)) (Fin (2*L)) (Poly d)) (ρ : ℕ),
      L ≤ ρ ∧ ρ ≤ 2*L ∧ (∀ i j, (A i j).totalDegree ≤ L) ∧ GenericMatrixRank X A ρ ∧
      ∀ p ∈ S, r < groupDepth p J Y →
        Matrix.rank (fun i j => MvPolynomial.eval p (A i j)) ≤ ρ-r/2 := by
  have hsylvester : A2SylvesterRank := by
    intro K instK B hB f g hf hg hnonzero
    exact dep_sylvester_rank B hB f g hf hg hnonzero
  exact a2_wide_rank_loss_package hsylvester X hX J l hl hJ Y hY E L q r
    hL hrL hgap hE hcomponents hgeneric S hS himages
theorem dep_wide_proper_test {d : ℕ} (X : AffineVariety d) (hX : X.IsIrreducible)
    (J : AffineFamily.Family d) (l : ℕ) (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l)
    (Y : AffineVariety d) (hY : Y ∈ J) (E : Set (Poly d)) (L q r : ℕ)
    (hL : 1 ≤ L) (hrL : r ≤ L) (hgap : 2*q+8 ≤ r)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L)
    (hcomponents : ∀ Z ∈ J, Z.IsComponentOf (Ideal.span E))
    (hgeneric : GenericMovingRootBound X Y J q)
    (S : Finset (Point d)) (hS : ∀ p ∈ S, p ∈ X.points)
    (himages : ∀ p ∈ S, (radialImage p Y).dimension = l) :
    ∃ g : Poly d, g ∉ X.ideal ∧ (r/2) * g.totalDegree ≤ (d+1) * (2*L^2) ∧
      ∀ p ∈ S, r < groupDepth p J Y → MvPolynomial.eval p g = 0 := by
  classical
  obtain ⟨A, ρ, hρLower, hρUpper, hAdegree, hGenericRank, hRankDrop⟩ :=
    dep_wide_rank_loss X hX J l hl hJ Y hY E L q r hL hrL hgap hE hcomponents
      hgeneric S hS himages
  rcases hGenericRank with ⟨_, rows, cols, hminorNot⟩
  let Q : Poly d := Matrix.det (A.submatrix rows cols)
  have hdetDegree (B : Matrix (Fin ρ) (Fin ρ) (Poly d))
      (hB : ∀ i j, (B i j).totalDegree ≤ L) :
      B.det.totalDegree ≤ ρ * L := by
    rw [Matrix.det_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ hσ
    calc
      (Equiv.Perm.sign σ • ∏ i : Fin ρ, B (σ i) i).totalDegree ≤
          (∏ i : Fin ρ, B (σ i) i).totalDegree :=
        MvPolynomial.totalDegree_smul_le _ _
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin ρ)), (B (σ i) i).totalDegree := by
        simpa using MvPolynomial.totalDegree_finsetProd
          (Finset.univ : Finset (Fin ρ)) (fun i => B (σ i) i)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin ρ)), L := by
        apply Finset.sum_le_sum
        intro i hi
        exact hB (σ i) i
      _ = ρ * L := by simp
  have hQdegree : Q.totalDegree ≤ 2 * L^2 := by
    calc
      Q.totalDegree ≤ ρ * L := by
        simpa [Q] using hdetDegree (A.submatrix rows cols)
          (fun i j => hAdegree (rows i) (cols j))
      _ ≤ (2 * L) * L := Nat.mul_le_mul_right L hρUpper
      _ = 2 * L^2 := by ring
  have hQnotVan : Q ∉ MvPolynomial.vanishingIdeal ℂ X.points := by
    simpa [Q, AffineVariety.vanishingIdeal_points] using hminorNot
  have hQnotAll : ¬ ∀ x ∈ X.points, MvPolynomial.eval x Q = 0 := by
    simpa only [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_eq_eval]
      using hQnotVan
  push_neg at hQnotAll
  obtain ⟨x, hx, hQx⟩ := hQnotAll
  have hhalfPos : 1 ≤ r/2 := by omega
  have hhalfLe : r/2 ≤ ρ := by omega
  let highS := S.filter (fun p => r < groupDepth p J Y)
  obtain ⟨g, hdegree, hzero, htest⟩ :=
    poly_matrix_multiplicity_compression A highS x rows cols hhalfPos hhalfLe
      (2 * L^2) (by simpa [Q] using hQdegree)
      (by
        intro p hp
        exact hRankDrop p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) hQx
  have hgnot : g ∉ X.ideal := by
    intro hg
    have heval := (MvPolynomial.mem_zeroLocus_iff.mp hx) g hg
    apply htest
    simpa only [MvPolynomial.aeval_eq_eval] using heval
  refine ⟨g, hgnot, hdegree, ?_⟩
  intro p hp hdepth
  exact hzero p (Finset.mem_filter.mpr ⟨hp, hdepth⟩)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackD.GeoRadialDegree
noncomputable section
namespace DistinctDistances.TrackD.GeoRadial
open scoped Classical
noncomputable section
variable {d : ℕ}
theorem radial_injective_flat (S : AffineSubspace ℂ (Point d)) (p : Point d)
    (hp : p ∉ S) (x y : Point d) (hx : x ∈ S) (hy : y ∈ S)
    (hxp : x ≠ p) (hyp : y ≠ p)
    (he : radialProjection p x hxp = radialProjection p y hyp) : x = y := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (x-p) (y-p)
    (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hyp)).mp he
  by_cases hc1 : c = 1
  · have hs : y-p = x-p := by simpa [hc1] using hc
    have h := congrArg (fun v : Point d => v+p) hs
    simpa only [sub_add_cancel] using h.symm
  · have hc0 : c-1 ≠ 0 := sub_ne_zero.mpr hc1
    have hxy : x-y = (c-1) • (y-p) := by
      calc
        x-y = (x-p)-(y-p) := by abel
        _ = c • (y-p)-(y-p) := by rw [← hc]
        _ = _ := by rw [sub_smul, one_smul]
    have hd : x-y ∈ S.direction := by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hy
    have hdy : y-p ∈ S.direction := by
      have h := S.direction.smul_mem (c-1)⁻¹ hd
      rwa [hxy, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
    have hdp : p-y ∈ S.direction := by
      simpa only [neg_sub] using S.direction.neg_mem hdy
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdp hy
    have hpS : p ∈ S := by simpa only [vadd_eq_add, sub_add_cancel] using hmem
    exact (hp hpS).elim
theorem radial_fiber_subsingleton (S : AffineSubspace ℂ (Point d)) (p : Point d)
    (Y : AffineVariety d) (hYS : Y.points ⊆ S) (hp : p ∉ S) (z : ProjectivePoint d) :
    (radialFiber p Y z).Subsingleton := by
  intro x hx y hy
  obtain ⟨hxp, hxz⟩ := hx.2
  obtain ⟨hyp, hyz⟩ := hy.2
  exact radial_injective_flat S p hp x y (hYS hx.1) (hYS hy.1) hxp hyp
    (hxz.trans hyz.symm)
theorem homogeneous_witness (R : ProjectiveVariety d) (g : Poly d) (D : ℕ)
    (hg : g.IsHomogeneous D) (hnot : g ∉ R.ideal) :
    ∃ z ∈ R.points, MvPolynomial.aeval z.rep g ≠ 0 := by
  rw [← R.vanishingIdeal_points] at hnot
  change g ∉ MvPolynomial.vanishingIdeal ℂ
    (ProjectiveVariety.nonzeroRepresentatives R.points) at hnot
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot
  push Not at hnot
  obtain ⟨v, ⟨hv, hvR⟩, he⟩ := hnot
  refine ⟨Projectivization.mk ℂ v hv, hvR, ?_⟩
  intro hzero
  apply he
  exact (Bridges.homogeneous_eval_zero_mk_iff g hg v hv).mp hzero
theorem radial_degree_preserved (p : Point d) (Y : AffineVariety d) (hY : IsCurve Y)
    (S : AffineSubspace ℂ (Point d)) (hYS : Y.points ⊆ S) (hp : p ∉ S)
    (himage : (radialImage p Y).dimension = 1) :
    (radialImage p Y).degree = Y.degree := by
  have hr := TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 p himage
  have hf := TrackA.poly_projection_radial Y hY.1 1 (by norm_num) hY.2 p himage
    (TrackA.radialMapDegree p Y) hr
  obtain ⟨hrpos, g, D, hg, hnot, hfib⟩ := hr
  obtain ⟨z, hz, hgz⟩ := homogeneous_witness (radialImage p Y) g D hg hnot
  obtain ⟨hfin, hcard⟩ := hfib z hz hgz
  have hle : (radialFiber p Y z).ncard ≤ 1 :=
    (Set.ncard_le_one hfin).mpr (fun x hx y hy => radial_fiber_subsingleton S p Y hYS hp z hx hy)
  have hr1 : TrackA.radialMapDegree p Y = 1 := by omega
  have hpY : p ∉ Y.points := fun h => hp (hYS h)
  rw [hr1, Nat.cast_one, one_mul, Y.multiplicity_eq_zero_off p hpY, sub_zero] at hf
  exact hf
end
end DistinctDistances.TrackD.GeoRadial
end

-- DistinctDistances.TrackD.GeoCounting
noncomputable section
namespace DistinctDistances.TrackD.GeoCounting
open scoped BigOperators Classical
noncomputable section
theorem toC_injective {d : ℕ} : Function.Injective (toC (d := d)) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (congrFun h i)
theorem projective_degree_ge_one {d : ℕ} (V : ProjectiveVariety d)
    (hV : V.IsIrreducible) : (1 : ℝ) ≤ V.degree := by
  have h := V.affineCone.one_le_degree hV.ne_top
  rw [V.degree_cone] at h
  exact_mod_cast h
theorem assignment_sum_le {d : ℕ} (P : Finset (Pt d)) (𝒴 : Finset (AffineVariety d))
    (S : AffineVariety d → Finset (Pt d)) (hS : Assignment P 𝒴 S)
    (I : Finset (AffineVariety d)) (hI : I ⊆ 𝒴) :
    (∑ Y ∈ I, ((S Y).card : ℝ)) ≤ cfgN P := by
  have hdisj : (I : Set (AffineVariety d)).PairwiseDisjoint S := by
    intro Y hY Z hZ hne
    exact hS.disjoint (hI hY) (hI hZ) hne
  have hsub : I.biUnion S ⊆ P := by
    intro q hq
    obtain ⟨Y, hY, hq⟩ := Finset.mem_biUnion.mp hq
    exact hS.subset Y (hI hY) hq
  have hcard : ∑ Y ∈ I, (S Y).card ≤ P.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  change (∑ Y ∈ I, ((S Y).card : ℝ)) ≤ (P.card : ℝ)
  exact_mod_cast hcard
theorem assigned_mass_le {d : ℕ} (P : Finset (Pt d)) (𝒴 : Finset (AffineVariety d))
    (S : AffineVariety d → Finset (Pt d)) (hS : Assignment P 𝒴 S)
    (Y : AffineVariety d) (hY : Y ∈ 𝒴) : (S Y).card ≤ massOn P Y.points := by
  apply Finset.card_le_card
  intro q hq
  exact Finset.mem_filter.mpr ⟨hS.subset Y hY hq, hS.mem Y hY q hq⟩
theorem two_cover_card_le {α ι : Type*} (T : Finset (α × α))
    (I J : Finset ι) (S Q R : ι → Finset α)
    (hcover : ∀ t ∈ T,
      (∃ i ∈ I, t ∈ Q i ×ˢ S i) ∨ (∃ j ∈ J, t ∈ R j ×ˢ S j)) :
    (T.card : ℝ) ≤
      ∑ i ∈ I, ((Q i).card : ℝ) * (S i).card +
        ∑ j ∈ J, ((R j).card : ℝ) * (S j).card := by
  have hsub : T ⊆ I.biUnion (fun i => Q i ×ˢ S i) ∪
      J.biUnion (fun j => R j ×ˢ S j) := by
    intro t ht
    rcases hcover t ht with ⟨i, hi, hti⟩ | ⟨j, hj, htj⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i, hi, hti⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, htj⟩))
  have hcard : T.card ≤
      ∑ i ∈ I, (Q i).card * (S i).card + ∑ j ∈ J, (R j).card * (S j).card := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (∑ i ∈ I, (Q i ×ˢ S i).card) + ∑ j ∈ J, (R j ×ˢ S j).card :=
        (add_le_add) Finset.card_biUnion_le Finset.card_biUnion_le
      _ = _ := by simp only [Finset.card_product]
  exact_mod_cast hcard
theorem filtered_weight_eq {α ι : Type*} (P : Finset α) (I : Finset ι)
    (n : ι → ℝ) (Q : α → ι → Prop) :
    (∑ i ∈ I, ((P.filter (fun p => Q p i)).card : ℝ) * n i) =
      ∑ p ∈ P, ∑ i ∈ I.filter (fun i => Q p i), n i := by
  calc
    _ = ∑ i ∈ I, ∑ p ∈ P, if Q p i then n i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p ∈ P, ∑ i ∈ I, if Q p i then n i else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_filter]
theorem center_card_le {d : ℕ} (P : Finset (Pt d)) (T : Set (Point d))
    (hT : T.Finite) (r : ℝ) (hcard : (T.ncard : ℝ) ≤ r) :
    ((P.filter (fun p => toC p ∈ T)).card : ℝ) ≤ r := by
  have hsub : (↑((P.filter (fun p => toC p ∈ T)).image toC) : Set (Point d)) ⊆ T := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hp).2
  have h := Set.ncard_le_ncard hsub hT
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ toC_injective] at h
  exact (by exact_mod_cast h :
    ((P.filter (fun p => toC p ∈ T)).card : ℝ) ≤ T.ncard).trans hcard
end
end DistinctDistances.TrackD.GeoCounting
end

-- DistinctDistances.TrackD.GeoD4Groups
noncomputable section
namespace DistinctDistances.TrackD.GeoD4
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def exteriorGroup (Cf : Pt d → ProjectiveFamily.Family d) (p : Pt d)
    (Y : AffineVariety d) : Option (ProjectiveVariety d) :=
  if toC p ∉ complexSpan Y ∧ ProjectsInto (Cf p) p Y then
    some (radialImage (toC p) Y) else none
def groupDegree (γ : ProjectiveVariety d) : ℝ := max 1 (γ.degree : ℝ)
theorem group_eq_some (Cf : Pt d → ProjectiveFamily.Family d) (p : Pt d)
    (Y : AffineVariety d) (γ : ProjectiveVariety d) :
    exteriorGroup Cf p Y = some γ ↔
      toC p ∉ complexSpan Y ∧ ProjectsInto (Cf p) p Y ∧ radialImage (toC p) Y = γ := by
  constructor
  · intro h
    unfold exteriorGroup at h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2, Option.some.inj h⟩
  · rintro ⟨hp, hproj, he⟩
    simp [exteriorGroup, hp, hproj, he]
theorem group_mem (Cf : Pt d → ProjectiveFamily.Family d) (p : Pt d)
    (Y : AffineVariety d) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (hC : IsDirectionalFamily (Cf p)) (γ : ProjectiveVariety d)
    (hgrp : exteriorGroup Cf p Y = some γ) : γ ∈ Cf p := by
  obtain ⟨_, hproj, he⟩ := (group_eq_some Cf p Y γ).mp hgrp
  have hmem := (GeoRadial.radial_member p Y hY hnl (Cf p) hC hproj).1
  rwa [he] at hmem
theorem group_degree_eq (Cf : Pt d → ProjectiveFamily.Family d) (p : Pt d)
    (Y : AffineVariety d) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (hC : IsDirectionalFamily (Cf p)) (γ : ProjectiveVariety d)
    (hgrp : exteriorGroup Cf p Y = some γ) : groupDegree γ = (Y.degree : ℝ) := by
  obtain ⟨hp, hproj, he⟩ := (group_eq_some Cf p Y γ).mp hgrp
  have himage := (GeoRadial.radial_member p Y hY hnl (Cf p) hC hproj).2
  have hYS : Y.points ⊆ complexSpan Y := subset_affineSpan ℂ _
  have hdeg := GeoRadial.radial_degree_preserved (toC p) Y hY (complexSpan Y) hYS hp himage
  rw [he] at hdeg
  have hmem := group_mem Cf p Y hY hnl hC γ hgrp
  have hone := GeoCounting.projective_degree_ge_one γ (hC γ hmem).1
  rw [groupDegree, max_eq_right hone]
  exact_mod_cast hdeg
theorem degree_sum (C : ProjectiveFamily.Family d) (hC : IsDirectionalFamily C) :
    (∑ γ ∈ C, groupDegree γ) = (ProjectiveFamily.degree C : ℝ) := by
  calc
    _ = ∑ γ ∈ C, (γ.degree : ℝ) := by
      apply Finset.sum_congr rfl
      intro γ hγ
      exact max_eq_right (GeoCounting.projective_degree_ge_one γ (hC γ hγ).1)
    _ = _ := by simp [ProjectiveFamily.degree]
theorem group_mass_le (P : Finset (Pt d)) (𝒴 : Finset (AffineVariety d))
    (S : AffineVariety d → Finset (Pt d)) (hS : Assignment P 𝒴 S)
    (Cf : Pt d → ProjectiveFamily.Family d) (p : Pt d) (hC : IsDirectionalFamily (Cf p))
    (Y : AffineVariety d) (hYmem : Y ∈ 𝒴) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (γ : ProjectiveVariety d) (hgrp : exteriorGroup Cf p Y = some γ)
    (C₁ : ℝ) (hsample : (massOn P Y.points : ℝ) ≤ C₁ * (Y.degree : ℝ) * cfgM P) :
    ((S Y).card : ℝ) ≤ C₁ * cfgM P * groupDegree γ := by
  calc
    _ ≤ (massOn P Y.points : ℝ) := by
      exact_mod_cast GeoCounting.assigned_mass_le P 𝒴 S hS Y hYmem
    _ ≤ _ := hsample
    _ = _ := by rw [group_degree_eq Cf p Y hY hnl hC γ hgrp]; ring
theorem pair_sum_le (P : Finset (Pt d)) (Cf : Pt d → ProjectiveFamily.Family d)
    (hCf : ∀ p ∈ P, IsDirectionalFamily (Cf p))
    (Y Y' : AffineVariety d) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (C₂ : ℝ)
    (hfin : {p : Point d | p ∉ complexSpan Y ∧ p ∉ complexSpan Y' ∧
      radialImage p Y = radialImage p Y'}.Finite)
    (hcard : ({p : Point d | p ∉ complexSpan Y ∧ p ∉ complexSpan Y' ∧
      radialImage p Y = radialImage p Y'}.ncard : ℝ) ≤ C₂ * (Y.degree : ℝ)) :
    (∑ p ∈ P, ∑ γ ∈ Cf p,
      if exteriorGroup Cf p Y = some γ ∧ exteriorGroup Cf p Y' = some γ
      then (groupDegree γ)⁻¹ else 0) ≤ C₂ := by
  let T := {p : Point d | p ∉ complexSpan Y ∧ p ∉ complexSpan Y' ∧
    radialImage p Y = radialImage p Y'}
  have hD : (0 : ℝ) < Y.degree := by
    have h := Y.one_le_degree hY.1.ne_top
    exact_mod_cast (by linarith : (0 : ℚ) < Y.degree)
  have hpoint : ∀ p ∈ P, (∑ γ ∈ Cf p,
      if exteriorGroup Cf p Y = some γ ∧ exteriorGroup Cf p Y' = some γ
      then (groupDegree γ)⁻¹ else 0) ≤
      if toC p ∈ T then (Y.degree : ℝ)⁻¹ else 0 := by
    intro p hp
    cases hgrp : exteriorGroup Cf p Y with
    | none => simp [hgrp]; split_ifs <;> positivity
    | some γ =>
      have hγ := group_mem Cf p Y hY hnl (hCf p hp) γ hgrp
      rw [Finset.sum_eq_single γ]
      · by_cases hgrp' : exteriorGroup Cf p Y' = some γ
        · have h1 := (group_eq_some Cf p Y γ).mp hgrp
          have h2 := (group_eq_some Cf p Y' γ).mp hgrp'
          have hT : toC p ∈ T := ⟨h1.1, h2.1, h1.2.2.trans h2.2.2.symm⟩
          simp [hgrp, hgrp', hT, group_degree_eq Cf p Y hY hnl (hCf p hp) γ hgrp]
        · simp [hgrp, hgrp']; split_ifs <;> positivity
      · intro γ' hγ' hne
        simp [hgrp, Ne.symm hne]
      · intro hnot
        exact (hnot hγ).elim
  have hcount : ((P.filter (fun p => toC p ∈ T)).card : ℝ) ≤ C₂ * (Y.degree : ℝ) :=
    by
      convert GeoCounting.center_card_le P T hfin (C₂ * (Y.degree : ℝ)) hcard using 1
      congr 2
      ext p
      simp only [Finset.mem_filter]
  calc
    _ ≤ ∑ p ∈ P, if toC p ∈ T then (Y.degree : ℝ)⁻¹ else 0 :=
      Finset.sum_le_sum hpoint
    _ = ((P.filter (fun p => toC p ∈ T)).card : ℝ) * (Y.degree : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (C₂ * (Y.degree : ℝ)) * (Y.degree : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcount (inv_nonneg.mpr hD.le)
    _ = C₂ := by field_simp
end
end DistinctDistances.TrackD.GeoD4
end

-- DistinctDistances.TrackD.GeoD4Cover
noncomputable section
namespace DistinctDistances.TrackD.GeoD4
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def planarCurves (𝒴 : Finset (AffineVariety d)) : Finset (AffineVariety d) :=
  𝒴.filter (fun Y => ¬ IsLine Y ∧ Module.finrank ℂ (complexSpan Y).direction = 2)
def boundedCurves (𝒴 : Finset (AffineVariety d)) : Finset (AffineVariety d) :=
  𝒴.filter (fun Y => ¬ IsLine Y ∧ Module.finrank ℂ (complexSpan Y).direction ≤ 3)
def innerCenters (P : Finset (Pt d)) (Y : AffineVariety d) : Finset (Pt d) :=
  P.filter (fun p => toC p ∈ complexSpan Y)
def outerCenters (P : Finset (Pt d)) (Cf : Pt d → ProjectiveFamily.Family d)
    (Y : AffineVariety d) : Finset (Pt d) :=
  P.filter (fun p => (exteriorGroup Cf p Y).isSome)
theorem nonlinear_pair_bound (d : ℕ) (hd : 4 ≤ d) (P : Finset (Pt d))
    (c₀ : ℝ) (hcap : RealFlatCap P c₀)
    (Cf : Pt d → ProjectiveFamily.Family d) (hCf : ∀ p ∈ P, IsDirectionalFamily (Cf p))
    (𝒴 : Finset (AffineVariety d)) (S : AffineVariety d → Finset (Pt d))
    (hS : Assignment P 𝒴 S) (hcurves : ∀ Y ∈ 𝒴, IsCurve Y) :
    (((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
        ∃ Y ∈ 𝒴, ¬ IsLine Y ∧ pq.2 ∈ S Y ∧ ProjectsInto (Cf pq.1) pq.1 Y)).card : ℝ) ≤
      cfgN P ^ 2 * cfgB P ^ (-c₀) +
        ∑ p ∈ P, ∑ Y ∈ (planarCurves 𝒴).filter (fun Y => (exteriorGroup Cf p Y).isSome),
          ((S Y).card : ℝ) := by
  let T := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
    ∃ Y ∈ 𝒴, ¬ IsLine Y ∧ pq.2 ∈ S Y ∧ ProjectsInto (Cf pq.1) pq.1 Y)
  have hcover : ∀ t ∈ T,
      (∃ Y ∈ boundedCurves 𝒴, t ∈ innerCenters P Y ×ˢ S Y) ∨
        (∃ Y ∈ planarCurves 𝒴, t ∈ outerCenters P Cf Y ×ˢ S Y) := by
    intro t ht
    obtain ⟨htP, _, Y, hY, hnl, hq, hproj⟩ := Finset.mem_filter.mp ht
    have hpP := (Finset.mem_product.mp htP).1
    have hYC := hcurves Y hY
    by_cases hp : toC t.1 ∈ complexSpan Y
    · left
      refine ⟨Y, Finset.mem_filter.mpr ⟨hY, hnl, ?_⟩, ?_⟩
      · exact (GeoRadial.projects_span t.1 Y hYC hnl (Cf t.1) (hCf _ hpP) hproj).1
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hp⟩, hq⟩
    · right
      refine ⟨Y, Finset.mem_filter.mpr ⟨hY, hnl, ?_⟩, ?_⟩
      · exact GeoRadial.exterior_planar t.1 Y hYC hnl (Cf t.1) (hCf _ hpP) hproj hp
      · apply Finset.mem_product.mpr
        refine ⟨Finset.mem_filter.mpr ⟨hpP, ?_⟩, hq⟩
        simp [exteriorGroup, hp, hproj]
  have hcount := GeoCounting.two_cover_card_le T (boundedCurves 𝒴) (planarCurves 𝒴)
    S (innerCenters P) (outerCenters P Cf) hcover
  have hinner : ∀ Y ∈ boundedCurves 𝒴,
      ((innerCenters P Y).card : ℝ) ≤ cfgN P * cfgB P ^ (-c₀) := by
    intro Y hY
    have hspan := (Finset.mem_filter.mp hY).2.2
    exact complexFlatCap_of_real P c₀ hcap (complexSpan Y) (GeoRadial.proper_span d hd Y hspan)
  have hsum := GeoCounting.assignment_sum_le P 𝒴 S hS (boundedCurves 𝒴)
    (Finset.filter_subset _ _)
  have hN0 : 0 ≤ cfgN P := by unfold cfgN; positivity
  have hB0 : 0 ≤ cfgB P ^ (-c₀) := Real.rpow_nonneg (by unfold cfgB; positivity) _
  have hinner_sum : (∑ Y ∈ boundedCurves 𝒴, ((innerCenters P Y).card : ℝ) * (S Y).card) ≤
      cfgN P ^ 2 * cfgB P ^ (-c₀) := by
    calc
      _ ≤ ∑ Y ∈ boundedCurves 𝒴, (cfgN P * cfgB P ^ (-c₀)) * ((S Y).card : ℝ) :=
        Finset.sum_le_sum (fun Y hY => mul_le_mul_of_nonneg_right (hinner Y hY) (Nat.cast_nonneg _))
      _ = (cfgN P * cfgB P ^ (-c₀)) * ∑ Y ∈ boundedCurves 𝒴, ((S Y).card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (cfgN P * cfgB P ^ (-c₀)) * cfgN P :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hN0 hB0)
      _ = _ := by ring
  have houter : (∑ Y ∈ planarCurves 𝒴, ((outerCenters P Cf Y).card : ℝ) * (S Y).card) =
      ∑ p ∈ P, ∑ Y ∈ (planarCurves 𝒴).filter (fun Y => (exteriorGroup Cf p Y).isSome),
        ((S Y).card : ℝ) := by
    convert GeoCounting.filtered_weight_eq P (planarCurves 𝒴)
      (fun Y => ((S Y).card : ℝ)) (fun p Y => (exteriorGroup Cf p Y).isSome) using 1
    · apply Finset.sum_congr rfl
      intro Y hY
      congr 3
      ext p
      simp only [outerCenters, Finset.mem_filter]
    · apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr
      · ext Y
        simp only [Finset.mem_filter]
      · intro Y hY
        rfl
  calc
    _ ≤ _ := hcount
    _ ≤ cfgN P ^ 2 * cfgB P ^ (-c₀) +
        ∑ Y ∈ planarCurves 𝒴, ((outerCenters P Cf Y).card : ℝ) * (S Y).card :=
      (add_le_add) hinner_sum le_rfl
    _ = _ := by
      exact congrArg (fun r : ℝ => cfgN P ^ 2 * cfgB P ^ (-c₀) + r) houter
end
end DistinctDistances.TrackD.GeoD4
end

-- DistinctDistances.TrackD.GeoD4Scale
noncomputable section
namespace DistinctDistances.TrackD.GeoD4
open Filter
open scoped BigOperators Classical Topology
noncomputable section
theorem small_constants (C₁ C₂ ε : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    ∃ η > 0, 2 * C₁ * η ^ 2 ≤ ε / 4 ∧ Real.sqrt (2 * C₂ * η) ≤ ε / 4 := by
  let η := min 1 (min (ε / (8 * (C₁ + 1))) (ε ^ 2 / (32 * (C₂ + 1))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηa : η ≤ ε / (8 * (C₁ + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ ε ^ 2 / (32 * (C₂ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ha := (le_div_iff₀ (by positivity : 0 < 8 * (C₁ + 1))).mp hηa
  have hb := (le_div_iff₀ (by positivity : 0 < 32 * (C₂ + 1))).mp hηb
  have hsq : η ^ 2 ≤ η := by
    nlinarith [mul_le_mul_of_nonneg_right hη1 hη.le]
  refine ⟨η, hη, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C₁)]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ ε / 4)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
theorem core_rhs (N A M η C₁ C₂ t ε : ℝ) (hN : 1 ≤ N) (hA : 1 ≤ A)
    (hM0 : 0 ≤ M) (hM : M ≤ η * A) (hη : 0 ≤ η) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : 2 * C₁ * η ^ 2 ≤ ε / 4) (hb : Real.sqrt (2 * C₂ * η) ≤ ε / 4)
    (ht : t ≤ ε / 2) :
    N ^ 2 * t + 2 * C₁ * M * N * (η * N / A) +
        Real.sqrt (2 * C₂ * (η * N / A)) * N ^ ((3 : ℝ) / 2) ≤ ε * N ^ 2 := by
  have hNp : 0 < N := by linarith
  have hAp : 0 < A := by linarith
  have hmain : 2 * C₁ * M * N * (η * N / A) ≤ (ε / 4) * N ^ 2 := by
    calc
      _ ≤ 2 * C₁ * (η * A) * N * (η * N / A) := by gcongr
      _ = (2 * C₁ * η ^ 2) * N ^ 2 := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hE : η * N / A ≤ η * N := div_le_self (by positivity) hA
  have hEs : 2 * C₂ * (η * N / A) ≤ (2 * C₂ * η) * N := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * C₂)]
  have hpower : Real.sqrt N * N ^ ((3 : ℝ) / 2) = N ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp]
    norm_num
  have hsqrt : Real.sqrt (2 * C₂ * (η * N / A)) * N ^ ((3 : ℝ) / 2) ≤
      (ε / 4) * N ^ 2 := by
    calc
      _ ≤ Real.sqrt ((2 * C₂ * η) * N) * N ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEs) (Real.rpow_nonneg hNp.le _)
      _ = Real.sqrt (2 * C₂ * η) * N ^ 2 := by
        rw [Real.sqrt_mul (by positivity), mul_assoc, hpower]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have htail := mul_le_mul_of_nonneg_left ht (sq_nonneg N)
  linarith
theorem scales {d : ℕ} (P : Finset (Pt d)) (hP : 1 ≤ P.card) :
    1 ≤ cfgN P ∧ 1 ≤ cfgA P ∧ 0 ≤ cfgM P := by
  have hN : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
  refine ⟨hN, ?_, ?_⟩
  · unfold cfgA
    exact Real.one_le_rpow hN (by positivity)
  · unfold cfgM
    positivity
theorem tail_threshold (d : ℕ) (hd : 4 ≤ d) (c₀ ε : ℝ) (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : Finset (Pt d), N₀ ≤ P.card → cfgB P ^ (-c₀) ≤ ε / 2 := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht := (tendsto_rpow_neg_atTop (div_pos hc₀ hdp)).comp tendsto_natCast_atTop_atTop
  have hhalf : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hhalf))
  refine ⟨N₀, ?_⟩
  intro P hP
  have h := (hN₀ P.card hP).le
  dsimp only [Function.comp_apply] at h
  unfold cfgB
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  convert h using 1 <;> ring
end
end DistinctDistances.TrackD.GeoD4
end

-- DistinctDistances.TrackD.GeoD3Degree
noncomputable section
namespace DistinctDistances.TrackD.GeoD3
open scoped BigOperators Classical
noncomputable section
 theorem radial_degree_unique (p : Point 3) (Y : AffineVariety 3) (hY : IsCurve Y)
    (r s : ℕ) (hr : GenericallyFiniteRadialDegree p Y r)
    (hs : GenericallyFiniteRadialDegree p Y s) : r = s := by
  let R := radialImage p Y
  have hR : R.IsIrreducible := radialImage_irreducible p Y hY.1
    (GeoRadial.curve_point_off p Y hY)
  obtain ⟨_, g, D, hg, hnotg, hfibg⟩ := hr
  obtain ⟨_, f, E, hf, hnotf, hfibf⟩ := hs
  have hprod : g*f ∉ R.ideal := by
    intro h
    exact (hR.mem_or_mem h).elim hnotg hnotf
  obtain ⟨z, hz, hzf⟩ := GeoRadial.homogeneous_witness R (g*f) (D+E) (hg.mul hf) hprod
  rw [map_mul] at hzf
  have hgz := (mul_ne_zero_iff.mp hzf).1
  have hfz := (mul_ne_zero_iff.mp hzf).2
  exact (hfibg z hz hgz).2.symm.trans (hfibf z hz hfz).2
 theorem projective_curve_degree_nat {d : ℕ} (R : ProjectiveVariety d)
    (hR : R.IsIrreducible) (hdim : R.dimension = 1) :
    ∃ a : ℕ, R.degree = (a : ℚ) := by
  have hdegree : R.degree = R.hilbertPolynomial.coeff 1 := by
    simp only [ProjectiveVariety.degree, OAI.PiExponentJets.W22.actualMultiplicity,
      hdim, Nat.factorial_one, Nat.cast_one, mul_one]
  rw [hdegree]
  obtain ⟨N, hN⟩ := R.hilbert_eventually
  apply Bridges.linearPolynomial_slope_nat R.hilbertPolynomial hdim.le
    (by rw [← hdegree, ← R.degree_cone]; exact (R.affineCone.one_le_degree hR.ne_top).trans' (by norm_num)) (N+1)
  intro t ht
  exact ⟨R.hilbert t, (hN t (by omega)).symm⟩
 theorem degree_ge_two_or_one {d : ℕ} (R : ProjectiveVariety d)
    (hR : R.IsIrreducible) (hdim : R.dimension = 1) :
    2 ≤ R.degree ∨ R.degree = 1 := by
  obtain ⟨a, ha⟩ := projective_curve_degree_nat R hR hdim
  have hone := R.affineCone.one_le_degree hR.ne_top
  rw [R.degree_cone, ha] at hone
  have ha1 : 1 ≤ a := by exact_mod_cast hone
  by_cases ha2 : 2 ≤ a
  · left; rw [ha]; exact_mod_cast ha2
  · right
    have haeq : a = 1 := by omega
    simpa only [haeq, Nat.cast_one] using ha
 def linearForm (c : Point 3) : Poly 3 := ∑ j : Fin 3, MvPolynomial.C (c j) * MvPolynomial.X j
 def linearEval (c : Point 3) : Point 3 →ₗ[ℂ] ℂ :=
   ∑ j : Fin 3, c j • LinearMap.proj j
 theorem eval_linearForm (c x : Point 3) : MvPolynomial.aeval x (linearForm c) = linearEval c x := by
   simp [linearForm, linearEval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
 theorem degree_one_plane (R : ProjectiveVariety 3) (hR : R.IsIrreducible)
    (hdim : R.dimension = 1) (hdeg : R.degree = 1) :
    ∃ W : Submodule ℂ (Point 3), Module.finrank ℂ W ≤ 2 ∧
      ∀ z ∈ R.points, z.submodule ≤ W := by
  let L : Point 3 →ₗ[ℂ] Poly 3 :=
    ∑ j : Fin 3, (LinearMap.mulRight ℂ (MvPolynomial.X j)).comp
      ((Algebra.linearMap ℂ (Poly 3)).comp (LinearMap.proj j))
  have hL (c : Point 3) : L c = linearForm c := by
    simp [L, linearForm, LinearMap.sum_apply, LinearMap.comp_apply]
  let q := (Ideal.Quotient.mkₐ ℂ R.ideal).toLinearMap.comp L
  have hqle : LinearMap.range q ≤ R.restrictionSpace 1 := by
    rintro y ⟨c, rfl⟩
    refine ⟨linearForm c, ?_, ?_⟩
    · change (linearForm c).IsHomogeneous 1
      apply MvPolynomial.IsHomogeneous.sum
      intro j hj
      exact (MvPolynomial.isHomogeneous_C (Fin 3) (c j)).mul (MvPolynomial.isHomogeneous_X ℂ j)
    · exact congrArg (Ideal.Quotient.mk R.ideal) (hL c)
  have hupper : R.hilbert 1 ≤ 2 := by
    have hpure : ProjectiveFamily.IsPure {R} 1 := by
      intro V hV; simpa only [Finset.mem_singleton.mp hV] using And.intro hR hdim
    have hlocus : ProjectiveFamily.locus {R} = R := by
      apply ProjectiveVariety.ext
      have hset : (⋃ V ∈ ({R} : ProjectiveFamily.Family 3), V.points) = R.points := by
        ext z; simp
      change ProjectiveVariety.vanishingIdeal (⋃ V ∈ ({R} : ProjectiveFamily.Family 3), V.points) = R.ideal
      rw [hset]
      exact R.vanishingIdeal_points
    have h := TrackA.poly_hilbert_projective_upper {R} 1 hpure 1
    exact_mod_cast (by simpa [ProjectiveFamily.hilbert, hlocus,
      ProjectiveFamily.degree, hdeg] using h : (R.hilbert 1 : ℚ) ≤ 2)
  have hrank : Module.finrank ℂ (LinearMap.range q) ≤ 2 :=
    (Submodule.finrank_mono hqle).trans hupper
  have hkpos : 0 < Module.finrank ℂ (LinearMap.ker q) := by
    have he := q.finrank_range_add_finrank_ker
    have h3 : Module.finrank ℂ (Point 3) = 3 := GeoCommon.finrank_point 3
    rw [h3] at he
    omega
  obtain ⟨c, hc⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkpos
  have hc0 : (c : Point 3) ≠ 0 := fun h => hc (Subtype.ext h)
  have hcI : linearForm c ∈ R.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := c.property
    change q c = 0 at h
    change Ideal.Quotient.mk R.ideal (L c) = 0 at h
    rwa [hL] at h
  have hlin : linearEval c ≠ 0 := by
    intro hzero
    apply hc0
    funext j
    have he := congrArg (fun f : Point 3 →ₗ[ℂ] ℂ => f (Pi.single j 1)) hzero
    simpa [linearEval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Pi.single_apply] using he
  let W := LinearMap.ker (linearEval c)
  have hWne : W ≠ ⊤ := by
    intro htop
    apply hlin
    exact LinearMap.ker_eq_top.mp htop
  have hWrank : Module.finrank ℂ W ≤ 2 := by
    have hlt := Submodule.finrank_lt hWne
    rw [GeoCommon.finrank_point 3] at hlt
    omega
  refine ⟨W, hWrank, ?_⟩
  intro z hz
  rw [Projectivization.submodule_eq]
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change linearEval c z.rep = 0
  rw [← eval_linearForm]
  exact hz z.rep z.rep_nonzero z.mk_rep _ hcI
 theorem degree_one_center_in_span (p : Pt 3) (Y : AffineVariety 3)
    (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (himage : (radialImage (toC p) Y).dimension = 1)
    (hdeg : (radialImage (toC p) Y).degree = 1) :
    Module.finrank ℂ (complexSpan Y).direction = 2 ∧ toC p ∈ complexSpan Y := by
  let R := radialImage (toC p) Y
  obtain ⟨W, hW, hrep⟩ := degree_one_plane R
    (radialImage_irreducible _ _ hY.1 (GeoRadial.curve_point_off _ Y hY)) himage hdeg
  let G := AffineSubspace.mk' (toC p) W
  have hYG : Y.points ⊆ G := GeoRadial.radial_subset_flat (toC p) Y W hrep
  have hSG : complexSpan Y ≤ G := affineSpan_le.mpr hYG
  have hdir : (complexSpan Y).direction ≤ G.direction := AffineSubspace.direction_le hSG
  have hle : Module.finrank ℂ (complexSpan Y).direction ≤ Module.finrank ℂ W := by
    have h : Module.finrank ℂ (complexSpan Y).direction ≤ Module.finrank ℂ G.direction :=
      Submodule.finrank_mono hdir
    dsimp only [G] at h
    rw [AffineSubspace.direction_mk'] at h
    exact h
  have hge := GeoRadial.nonlinear_span_ge_two Y hY hnl
  have hS2 : Module.finrank ℂ (complexSpan Y).direction = 2 := by omega
  have hGdim : Module.finrank ℂ G.direction = 2 := by
    dsimp only [G]
    rw [AffineSubspace.direction_mk']
    have hW2 : Module.finrank ℂ W = 2 := by omega
    exact hW2
  have hdirs : (complexSpan Y).direction = G.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir (hS2.trans hGdim.symm)
  have hSne := (Bridges.curve_points_infinite Y hY.1 hY.2).nonempty.mono (subset_affineSpan ℂ _)
  have heq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirs hSne hSG
  refine ⟨hS2, ?_⟩
  rw [heq]
  exact AffineSubspace.self_mem_mk' _ _
end
end DistinctDistances.TrackD.GeoD3
end

-- DistinctDistances.TrackD.GeoD3Groups
noncomputable section
namespace DistinctDistances.TrackD.GeoD3
open scoped BigOperators Classical
noncomputable section
 def group (Cf : Pt 3 → ProjectiveFamily.Family 3) (p : Pt 3)
    (Y : AffineVariety 3) : Option (ProjectiveVariety 3) :=
  if ProjectsInto (Cf p) p Y ∧ 2 ≤ (radialImage (toC p) Y).degree ∧
      Y.multiplicity (toC p) ≤ Y.degree / 2 then some (radialImage (toC p) Y) else none
 def mapDegree (p : Pt 3) (Y : AffineVariety 3) : ℕ := max 1 (TrackA.radialMapDegree (toC p) Y)
 theorem group_eq_some (Cf : Pt 3 → ProjectiveFamily.Family 3) (p : Pt 3)
    (Y : AffineVariety 3) (γ : ProjectiveVariety 3) : group Cf p Y = some γ ↔
    ProjectsInto (Cf p) p Y ∧ 2 ≤ (radialImage (toC p) Y).degree ∧
      Y.multiplicity (toC p) ≤ Y.degree / 2 ∧ radialImage (toC p) Y = γ := by
  constructor
  · intro h
    unfold group at h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2.1, hc.2.2, Option.some.inj h⟩
  · rintro ⟨hproj, hdeg, hmult, he⟩
    unfold group
    rw [if_pos ⟨hproj, hdeg, hmult⟩, he]
 theorem group_mem (Cf : Pt 3 → ProjectiveFamily.Family 3) (p : Pt 3)
    (Y : AffineVariety 3) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (hC : IsDirectionalFamily (Cf p)) (γ : ProjectiveVariety 3)
    (hg : group Cf p Y = some γ) : γ ∈ Cf p := by
  obtain ⟨hproj, _, _, he⟩ := (group_eq_some Cf p Y γ).mp hg
  have h := (GeoRadial.radial_member p Y hY hnl (Cf p) hC hproj).1
  rwa [he] at h
 theorem group_mapDegree_eq (Cf : Pt 3 → ProjectiveFamily.Family 3) (p : Pt 3)
    (Y : AffineVariety 3) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (hC : IsDirectionalFamily (Cf p)) (γ : ProjectiveVariety 3)
    (hg : group Cf p Y = some γ) : mapDegree p Y = TrackA.radialMapDegree (toC p) Y := by
  obtain ⟨hproj, _, _, _⟩ := (group_eq_some Cf p Y γ).mp hg
  have himage := (GeoRadial.radial_member p Y hY hnl (Cf p) hC hproj).2
  have hr := TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 (toC p) himage
  exact max_eq_right (by have h := hr.1; omega)
 theorem group_mass_le (P : Finset (Pt 3)) (𝒴 : Finset (AffineVariety 3))
    (S : AffineVariety 3 → Finset (Pt 3)) (hS : Assignment P 𝒴 S)
    (Cf : Pt 3 → ProjectiveFamily.Family 3) (p : Pt 3) (hC : IsDirectionalFamily (Cf p))
    (Y : AffineVariety 3) (hYmem : Y ∈ 𝒴) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (γ : ProjectiveVariety 3) (hg : group Cf p Y = some γ)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hsample : (massOn P Y.points : ℝ) ≤ C * (Y.degree : ℝ) * cfgM P) :
    ((S Y).card : ℝ) ≤ (2*C) * cfgM P * mapDegree p Y * GeoD4.groupDegree γ := by
  obtain ⟨hproj, hdeg, hmult, he⟩ := (group_eq_some Cf p Y γ).mp hg
  have himage := (GeoRadial.radial_member p Y hY hnl (Cf p) hC hproj).2
  have hr := TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 (toC p) himage
  have hf := TrackA.poly_projection_radial Y hY.1 1 (by norm_num) hY.2 (toC p) himage
    (TrackA.radialMapDegree (toC p) Y) hr
  rw [he] at hf
  have hYdeg : Y.degree ≤ 2 * (TrackA.radialMapDegree (toC p) Y : ℚ) * γ.degree := by linarith
  have heq : GeoD4.groupDegree γ = (γ.degree : ℝ) := by
    rw [GeoD4.groupDegree]
    exact max_eq_right (GeoCounting.projective_degree_ge_one γ
      (hC γ (group_mem Cf p Y hY hnl hC γ hg)).1)
  have hdegR : (Y.degree : ℝ) ≤ 2 * (mapDegree p Y : ℝ) * (γ.degree : ℝ) := by
    rw [group_mapDegree_eq Cf p Y hY hnl hC γ hg]
    exact_mod_cast hYdeg
  have hM0 : 0 ≤ cfgM P := by unfold cfgM; positivity
  calc
    _ ≤ (massOn P Y.points : ℝ) := by
      exact_mod_cast GeoCounting.assigned_mass_le P 𝒴 S hS Y hYmem
    _ ≤ _ := hsample
    _ ≤ C * (2 * (mapDegree p Y : ℝ) * (γ.degree : ℝ)) * cfgM P := by
      gcongr
    _ = _ := by rw [heq]; ring
 theorem group_sum_le (P : Finset (Pt 3)) (Cf : Pt 3 → ProjectiveFamily.Family 3)
    (hCf : ∀ p ∈ P, IsDirectionalFamily (Cf p))
    (Y : AffineVariety 3) (hY : IsCurve Y) (hnl : ¬ IsLine Y)
    (Q : Pt 3 → Prop) (C : ℝ)
    (hbound : ∑ p ∈ (P.filter Q).image toC,
      (((radialImage p Y).degree : ℝ))⁻¹ ^ 2 ≤ C) :
    (∑ p ∈ P, ∑ γ ∈ Cf p,
      if group Cf p Y = some γ ∧ Q p then (GeoD4.groupDegree γ)⁻¹ ^ 2 else 0) ≤ C := by
  have hpoint : ∀ p ∈ P, (∑ γ ∈ Cf p,
      if group Cf p Y = some γ ∧ Q p then (GeoD4.groupDegree γ)⁻¹ ^ 2 else 0) ≤
      if Q p then (((radialImage (toC p) Y).degree : ℝ))⁻¹ ^ 2 else 0 := by
    intro p hp
    cases hg : group Cf p Y with
    | none => simp [hg]; split_ifs <;> positivity
    | some γ =>
      have hγ := group_mem Cf p Y hY hnl (hCf p hp) γ hg
      rw [Finset.sum_eq_single γ]
      · have he := (group_eq_some Cf p Y γ).mp hg
        have hD : GeoD4.groupDegree γ = (γ.degree : ℝ) :=
          max_eq_right (GeoCounting.projective_degree_ge_one γ (hCf p hp γ hγ).1)
        simp [hg, hD, he.2.2.2]
      · intro γ' hγ' hne; simp [hg, Ne.symm hne]
      · intro hnot; exact (hnot hγ).elim
  calc
    _ ≤ ∑ p ∈ P, if Q p then (((radialImage (toC p) Y).degree : ℝ))⁻¹ ^ 2 else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ p ∈ P.filter Q, (((radialImage (toC p) Y).degree : ℝ))⁻¹ ^ 2 :=
      (Finset.sum_filter ..).symm
    _ = ∑ p ∈ (P.filter Q).image toC, (((radialImage p Y).degree : ℝ))⁻¹ ^ 2 := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => GeoCounting.toC_injective h
    _ ≤ C := hbound
end
end DistinctDistances.TrackD.GeoD3
end

-- DistinctDistances.TrackD.GeoD3Cover
noncomputable section
namespace DistinctDistances.TrackD.GeoD3
open scoped BigOperators Classical
noncomputable section
 def nonlinearCurves (𝒴 : Finset (AffineVariety 3)) := 𝒴.filter (fun Y => ¬ IsLine Y)
 def badCenters (P : Finset (Pt 3)) (Y : AffineVariety 3) : Finset (Pt 3) :=
  P.filter (fun p => Y.degree / 2 < Y.multiplicity (toC p) ∨
    (Module.finrank ℂ (complexSpan Y).direction = 2 ∧ toC p ∈ complexSpan Y))
 def groupCenters (P : Finset (Pt 3)) (Cf : Pt 3 → ProjectiveFamily.Family 3)
    (Y : AffineVariety 3) : Finset (Pt 3) := P.filter (fun p => (group Cf p Y).isSome)
 theorem bad_card_le (P : Finset (Pt 3)) (Y : AffineVariety 3)
    (c₀ C : ℝ) (hcap : RealFlatCap P c₀)
    (hfin : {p : Point 3 | Y.degree / 2 < Y.multiplicity p}.Finite)
    (hcard : ({p : Point 3 | Y.degree / 2 < Y.multiplicity p}.ncard : ℝ) ≤ C) :
    ((badCenters P Y).card : ℝ) ≤ C + cfgN P * cfgB P ^ (-c₀) := by
  let H := P.filter (fun p => Y.degree / 2 < Y.multiplicity (toC p))
  let L := P.filter (fun p => Module.finrank ℂ (complexSpan Y).direction = 2 ∧
    toC p ∈ complexSpan Y)
  have hbad : badCenters P Y = H ∪ L := by
    ext p; simp [badCenters, H, L, and_or_left]
  have hH : (H.card : ℝ) ≤ C := by
    convert GeoCounting.center_card_le P
      {p : Point 3 | Y.degree / 2 < Y.multiplicity p} hfin C hcard using 1
    congr 2; ext p; simp [H]
  have hL : (L.card : ℝ) ≤ cfgN P * cfgB P ^ (-c₀) := by
    by_cases hdim : Module.finrank ℂ (complexSpan Y).direction = 2
    · have hproper : complexSpan Y ≠ ⊤ := by
        intro he
        rw [he, AffineSubspace.direction_top, finrank_top, GeoCommon.finrank_point] at hdim
        omega
      have h := complexFlatCap_of_real P c₀ hcap (complexSpan Y) hproper
      convert h using 1
      congr 2; ext p; simp [L, hdim]
    · simp only [L, hdim, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      unfold cfgN cfgB; positivity
  rw [hbad]
  have hu : ((H ∪ L).card : ℝ) ≤ H.card + L.card := by exact_mod_cast Finset.card_union_le H L
  linarith
 theorem nonlinear_pair_bound (P : Finset (Pt 3))
    (c₀ : ℝ) (hcap : RealFlatCap P c₀)
    (Cf : Pt 3 → ProjectiveFamily.Family 3) (hCf : ∀ p ∈ P, IsDirectionalFamily (Cf p))
    (𝒴 : Finset (AffineVariety 3)) (S : AffineVariety 3 → Finset (Pt 3))
    (hS : Assignment P 𝒴 S) (hcurves : ∀ Y ∈ 𝒴, IsCurve Y)
    (C : ℝ) (hC : 0 ≤ C)
    (hhigh : ∀ Y ∈ 𝒴, ¬ IsLine Y →
      {p : Point 3 | Y.degree / 2 < Y.multiplicity p}.Finite ∧
      ({p : Point 3 | Y.degree / 2 < Y.multiplicity p}.ncard : ℝ) ≤ C) :
    (((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
      ∃ Y ∈ 𝒴, ¬ IsLine Y ∧ pq.2 ∈ S Y ∧ ProjectsInto (Cf pq.1) pq.1 Y)).card : ℝ) ≤
      C * cfgN P + cfgN P ^ 2 * cfgB P ^ (-c₀) +
        ∑ p ∈ P, ∑ Y ∈ (nonlinearCurves 𝒴).filter (fun Y => (group Cf p Y).isSome),
          ((S Y).card : ℝ) := by
  let T := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
    ∃ Y ∈ 𝒴, ¬ IsLine Y ∧ pq.2 ∈ S Y ∧ ProjectsInto (Cf pq.1) pq.1 Y)
  let I := nonlinearCurves 𝒴
  have hcover : ∀ t ∈ T,
      (∃ Y ∈ I, t ∈ badCenters P Y ×ˢ S Y) ∨
      (∃ Y ∈ I, t ∈ groupCenters P Cf Y ×ˢ S Y) := by
    intro t ht
    obtain ⟨htP, _, Y, hY, hnl, hq, hproj⟩ := Finset.mem_filter.mp ht
    have hpP := (Finset.mem_product.mp htP).1
    have hYC := hcurves Y hY
    have hYI : Y ∈ I := Finset.mem_filter.mpr ⟨hY, hnl⟩
    by_cases hmult : Y.degree / 2 < Y.multiplicity (toC t.1)
    · left
      exact ⟨Y, hYI, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hpP, Or.inl hmult⟩, hq⟩⟩
    · have himage := (GeoRadial.radial_member t.1 Y hYC hnl (Cf t.1) (hCf _ hpP) hproj).2
      have hirr := radialImage_irreducible (toC t.1) Y hYC.1
        (GeoRadial.curve_point_off _ Y hYC)
      rcases degree_ge_two_or_one _ hirr himage with hdeg | hdeg
      · right
        refine ⟨Y, hYI, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpP, ?_⟩, hq⟩⟩
        simp [group, hproj, hdeg, le_of_not_gt hmult]
      · left
        have hplane := degree_one_center_in_span t.1 Y hYC hnl himage hdeg
        exact ⟨Y, hYI, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hpP, Or.inr hplane⟩, hq⟩⟩
  have hcount := GeoCounting.two_cover_card_le T I I S (badCenters P) (groupCenters P Cf) hcover
  have hbad : ∀ Y ∈ I, ((badCenters P Y).card : ℝ) ≤ C + cfgN P * cfgB P ^ (-c₀) := by
    intro Y hY
    obtain ⟨hYm, hnl⟩ := Finset.mem_filter.mp hY
    obtain ⟨hfin, hcard⟩ := hhigh Y hYm hnl
    exact bad_card_le P Y c₀ C hcap hfin hcard
  have hsum := GeoCounting.assignment_sum_le P 𝒴 S hS I (Finset.filter_subset _ _)
  have hbad_sum : (∑ Y ∈ I, ((badCenters P Y).card : ℝ) * (S Y).card) ≤
      C * cfgN P + cfgN P ^ 2 * cfgB P ^ (-c₀) := by
    calc
      _ ≤ ∑ Y ∈ I, (C + cfgN P * cfgB P ^ (-c₀)) * ((S Y).card : ℝ) :=
        Finset.sum_le_sum fun Y hY => mul_le_mul_of_nonneg_right (hbad Y hY) (Nat.cast_nonneg _)
      _ = (C + cfgN P * cfgB P ^ (-c₀)) * ∑ Y ∈ I, ((S Y).card : ℝ) :=
        (Finset.mul_sum ..).symm
      _ ≤ (C + cfgN P * cfgB P ^ (-c₀)) * cfgN P :=
        mul_le_mul_of_nonneg_left hsum (by unfold cfgN cfgB; positivity)
      _ = _ := by ring
  have houter : (∑ Y ∈ I, ((groupCenters P Cf Y).card : ℝ) * (S Y).card) =
      ∑ p ∈ P, ∑ Y ∈ I.filter (fun Y => (group Cf p Y).isSome), ((S Y).card : ℝ) := by
    convert GeoCounting.filtered_weight_eq P I (fun Y => ((S Y).card : ℝ))
      (fun p Y => (group Cf p Y).isSome) using 1
    · apply Finset.sum_congr rfl
      intro Y hY; congr 3; ext p; simp only [groupCenters, Finset.mem_filter]
    · apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr
      · ext Y; simp only [Finset.mem_filter]
      · intro Y hY; rfl
  calc
    _ ≤ _ := hcount
    _ ≤ C * cfgN P + cfgN P ^ 2 * cfgB P ^ (-c₀) +
        ∑ Y ∈ I, ((groupCenters P Cf Y).card : ℝ) * (S Y).card := add_le_add hbad_sum le_rfl
    _ = _ := congrArg (fun r : ℝ => C * cfgN P + cfgN P ^ 2 * cfgB P ^ (-c₀) + r) houter
end
end DistinctDistances.TrackD.GeoD3
end

-- DistinctDistances.TrackD.GeoD3Scale
noncomputable section
namespace DistinctDistances.TrackD.GeoD3
open Filter
open scoped BigOperators Classical Topology
noncomputable section
 theorem small_constant (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ η > 0, η ≤ 1 ∧ 12*C*η^2 ≤ ε/2 := by
  let η := min 1 (ε/(24*(C+1)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have ha := (le_div_iff₀ (by positivity : 0 < 24*(C+1))).mp (min_le_right 1 (ε/(24*(C+1))))
  change η*(24*(C+1)) ≤ ε at ha
  have hsq : η^2 ≤ η := by nlinarith
  refine ⟨η, hη, hη1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 12*C)]
 theorem core_rhs (N M η C K H v ε : ℝ) (hN : 1 ≤ N)
    (hM0 : 0 ≤ M) (hM : M ≤ η * N^((2:ℝ)/3)) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : 12*C*η^2 ≤ ε/2)
    (htail : H*N^(-1:ℝ) + v + K*N^(-(1:ℝ)/9) ≤ ε/2) :
    H*N + N^2*v + 12*C*M*N*(η*N/N^((2:ℝ)/3)) +
      K*N^((5:ℝ)/3)*(η*N/N^((2:ℝ)/3))^((2:ℝ)/3) ≤ ε*N^2 := by
  have hNp : 0 < N := by linarith
  have hAp : 0 < N^((2:ℝ)/3) := Real.rpow_pos_of_pos hNp _
  have hmain : 12*C*M*N*(η*N/N^((2:ℝ)/3)) ≤ (ε/2)*N^2 := by
    calc
      _ ≤ 12*C*(η*N^((2:ℝ)/3))*N*(η*N/N^((2:ℝ)/3)) := by gcongr
      _ = (12*C*η^2)*N^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hE : η*N/N^((2:ℝ)/3) ≤ N^((1:ℝ)/3) := by
    calc
      _ ≤ N/N^((2:ℝ)/3) :=
        div_le_div_of_nonneg_right (by nlinarith) hAp.le
      _ = N^(1:ℝ)/N^((2:ℝ)/3) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hNp]; norm_num
  have hpowers : N^((5:ℝ)/3)*(N^((1:ℝ)/3))^((2:ℝ)/3) = N^2*N^(-(1:ℝ)/9) := by
    rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp, ← Real.rpow_natCast, ← Real.rpow_add hNp]
    norm_num
  have htriple : K*N^((5:ℝ)/3)*(η*N/N^((2:ℝ)/3))^((2:ℝ)/3) ≤
      K*N^2*N^(-(1:ℝ)/9) := by
    calc
      _ ≤ K*N^((5:ℝ)/3)*(N^((1:ℝ)/3))^((2:ℝ)/3) := by gcongr
      _ = _ := by rw [mul_assoc, hpowers]; ring
  have hH : H*N = N^2*(H*N^(-1:ℝ)) := by
    rw [Real.rpow_neg_one]
    field_simp
  have htail := mul_le_mul_of_nonneg_left htail (sq_nonneg N)
  rw [hH]
  nlinarith
 theorem tail_threshold (c₀ ε H K : ℝ) (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : Finset (Pt 3), N₀ ≤ P.card →
      H*(cfgN P)^(-1:ℝ) + cfgB P^(-c₀) + K*(cfgN P)^(-(1:ℝ)/9) ≤ ε/2 := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hnat
  have h₂ := (tendsto_rpow_neg_atTop (div_pos hc₀ (by norm_num : (0:ℝ)<3))).comp hnat
  have h₃ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/9)).comp hnat
  have htotal : Tendsto (fun n : ℕ => H*(n:ℝ)^(-1:ℝ) + (n:ℝ)^(-(c₀/3)) +
      K*(n:ℝ)^(-(1:ℝ)/9)) atTop (𝓝 0) := by
    simpa [neg_div, one_div] using ((h₁.const_mul H).add h₂).add (h₃.const_mul K)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htotal.eventually (Iio_mem_nhds (by positivity : (0:ℝ)<ε/2)))
  refine ⟨N₀, ?_⟩
  intro P hP
  have h := (hN₀ P.card hP).le
  unfold cfgN cfgB
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  convert h using 1 <;> ring
end
end DistinctDistances.TrackD.GeoD3
end
