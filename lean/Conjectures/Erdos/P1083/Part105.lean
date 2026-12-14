import Mathlib
import Conjectures.Erdos.P1083.Part100
import Conjectures.Erdos.P1083.Part103

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.CommonImageSource
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem common_product_image_source_ideal (i₀ : Fin d) (X Y : AffineVariety d)
    (hX : X.IsIrreducible) (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (f : Poly d) :
    commonSourcePolynomial f ∈ (commonProductImage i₀ X Y).ideal ↔ f ∈ X.ideal := by
  constructor
  · intro hf
    obtain ⟨x₀, hx₀, y₀, hy₀, hi₀⟩ := hchart
    let g : Poly d := MvPolynomial.C (y₀ i₀) - MvPolynomial.X i₀
    have hgeneral : TrackD.ForGeneralPoint X (fun x => MvPolynomial.eval x f = 0) := by
      refine ⟨g, ⟨x₀, hx₀, ?_⟩, ?_⟩
      · simpa only [g, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Pi.sub_apply] using hi₀
      · intro x hx hnonzero
        have hi : (y₀ - x) i₀ ≠ 0 := by
          simpa only [g, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Pi.sub_apply] using hnonzero
        have hlabel := common_product_label_mem i₀ X Y x y₀ hx hy₀ hi
        have hz := (TrackD.mem_ideal_iff_eval_zero (commonProductImage i₀ X Y)
          (commonSourcePolynomial f)).mp hf _ hlabel
        simpa only [eval_common_source_polynomial] using hz
    exact (TrackD.mem_ideal_iff_eval_zero X f).mpr
      (TrackD.ForGeneralPoint.eval_zero hX f hgeneral)
  · intro hf
    intro z hz
    obtain ⟨p, hp, hg, rfl⟩ := hz
    have hxy : TrackD.productLeft p ∈ X ∧ TrackD.productRight p ∈ Y := by
      change p ∈ (TrackD.productVariety X Y).points at hp
      rw [TrackD.productVariety_points] at hp
      exact hp
    let x := TrackD.productLeft p
    let y := TrackD.productRight p
    have hp' : TrackD.productPoint x y = p := TrackD.productPoint_left_right p
    rw [← hp'] at hg ⊢
    have hi : (y - x) i₀ ≠ 0 := by
      simpa only [TrackD.eval_secantChartDenominator] using hg
    change MvPolynomial.eval (TrackD.rationalPoint
      (TrackD.secantChartNumerator i₀) (TrackD.secantChartDenominator i₀)
      (TrackD.productPoint x y)) (commonSourcePolynomial f) = 0
    rw [TrackD.rational_secant_label i₀ x y hi, eval_common_source_polynomial]
    exact (TrackD.mem_ideal_iff_eval_zero X f).mp hf x hxy.1
theorem common_product_source_eq_of_image_eq (i₀ : Fin d)
    (X Y X' Y' : AffineVariety d) (hX : X.IsIrreducible) (hX' : X'.IsIrreducible)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hchart' : ∃ x ∈ X', ∃ y ∈ Y', (y - x) i₀ ≠ 0)
    (himage : commonProductImage i₀ X Y = commonProductImage i₀ X' Y') : X = X' := by
  have hideal : (commonProductImage i₀ X Y).ideal =
      (commonProductImage i₀ X' Y').ideal := by
    rw [himage]
  have heq : X.ideal = X'.ideal := by
    ext f
    calc f ∈ X.ideal
        ↔ commonSourcePolynomial f ∈ (commonProductImage i₀ X Y).ideal :=
          (common_product_image_source_ideal i₀ X Y hX hchart f).symm
      _ ↔ commonSourcePolynomial f ∈ (commonProductImage i₀ X' Y').ideal := by
          rw [hideal]
      _ ↔ f ∈ X'.ideal :=
          common_product_image_source_ideal i₀ X' Y' hX' hchart' f
  exact AffineVariety.ext heq
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageGeometry
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem common_product_image_geometry (i₀ : Fin d) (X Y : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (htrans : TrackD.ForGeneralPair X Y (fun x y => y - x ∉ Y.tangentSpace y)) :
    (commonProductImage i₀ X Y).IsIrreducible ∧
      (commonProductImage i₀ X Y).dimension = X.dimension + Y.dimension := by
  let S := TrackD.productVariety X Y
  let f := TrackD.secantChartNumerator i₀
  let g := TrackD.secantChartDenominator i₀
  have hS : S.IsIrreducible := TrackD.productVariety_irreducible X Y hX hY
  have hg : g ∉ S.ideal := common_image_domain_not_mem i₀ X Y hchart
  obtain ⟨himage, hgeneric⟩ := TrackD.request_rational_image_generic_tangent S hS f g hg
  have hchartgen := common_product_chart_general i₀ X Y hchart
  have hdx := (TrackD.general_tangent_finrank X hX).on_left
    (TrackD.irreducible_points_nonempty Y hY)
  have hdy := (TrackD.general_tangent_finrank Y hY).on_right
    (TrackD.irreducible_points_nonempty X hX)
  have hrank : TrackD.ForGeneralPair X Y (fun x y => Module.finrank ℂ
      ((S.tangentSpace (TrackD.productPoint x y)).map
        (TrackD.rationalDifferential f g (TrackD.productPoint x y))) = S.dimension) := by
    apply (((htrans.and hX hY hchartgen).and hX hY hdx).and hX hY hdy).mono
    intro x hx y hy hh
    rcases hh with ⟨⟨⟨htr, hi⟩, hdx⟩, hdy⟩
    have h := TrackD.rational_secant_tangent_finrank X Y i₀ x y hx hy hi htr
    simpa only [S, f, g, TrackD.product_dimension X Y hX hY, hdx, hdy] using h
  obtain ⟨x, hx, y, hy, hgen, hrank⟩ :=
    (hgeneric.on_product.and hX hY hrank).exists
  rw [hgen.2.1, hgen.2.2] at hrank
  refine ⟨himage, ?_⟩
  simpa only [S, f, g, commonProductImage, TrackD.product_dimension X Y hX hY] using hrank
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageTesting
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_graph_complete_images {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (j : ℕ) (hj : j < d) (τph : ℝ) (W : CommonPhysicalSequence T M j τph)
    (τ ξ : ℝ) (hτ : -1 < τ) (hξ : 0 < ξ)
    (hplateau : TrackD.OnPlateau M.b j ξ τ) :
    ∀ θ : ℝ, 0 < θ → ∀ K : ℝ, 1 ≤ K → ∀ᶠ i in atTop,
      ∀ (i₀ : Fin d) (𝒢 : Set (TrackD.PairPoly d)),
        (∀ G ∈ 𝒢, (G.totalDegree : ℝ) ≤
          K * TrackD.testDeg (TrackD.cfgB (regime.P i)) (M.s i) τ) →
        ∀ (Γ : Finset (RPoint d × RPoint d)),
          Γ ⊆ TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i) →
          (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 ∧
            ∀ G ∈ 𝒢, MvPolynomial.eval
              (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G = 0) →
          commonImageGoodGraph i₀ Γ 𝒢 (W.owner i) ⊆ Γ ∧
          ((Γ \ commonImageGoodGraph i₀ Γ 𝒢 (W.owner i)).card : ℝ) ≤
            θ * (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card ∧
          ∀ pq ∈ commonImageGoodGraph i₀ Γ 𝒢 (W.owner i), ∀ G ∈ 𝒢,
            commonPairEquation G ∈
              (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).ideal := by
  intro θ hθ K hK
  obtain ⟨θ₁, hθ₁, η, hη, hηξ, ρ₀, hρ₀, s₁, hproduct⟩ :=
    TrackD.prof_product_testing_labels_with_margin d
      regime.dimension_ge_three θ hθ ξ hξ K hK
  filter_upwards [M.good θ₁ hθ₁ η hη 1 le_rfl
      (ρ₀ / 2) (by positivity), M.width_grows.eventually_ge_atTop s₁,
    common_physical_test_degree_one M τ hτ] with i hpool hs hT
  intro i₀ 𝒢 hdegree Γ hsub hgraph
  have hsource : TrackD.CarrierAssignment (T.sources i) j (W.owner i) := by
    intro X hX q hq
    exact W.supported i X (Finset.mem_union_left _ hX) q hq
  have htarget : TrackD.CarrierAssignment (T.targets i) j (W.owner i) := by
    intro Y hY q hq
    exact W.supported i Y (Finset.mem_union_right _ hY) q hq
  let bad : Finset (RPoint d × RPoint d) := Γ.filter (fun pq =>
    ∃ G ∈ 𝒢, ∃ x ∈ W.owner i pq.1, ∃ y ∈ W.owner i pq.2,
      (y - x) i₀ ≠ 0 ∧ MvPolynomial.eval (TrackD.labelPt i₀ x y) G ≠ 0)
  have hbad : (bad.card : ℝ) ≤
      θ * (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card :=
    hproduct (regime.P i) (T.sources i) (T.targets i) (M.s i) (ρ₀ / 2) M.b
      (by linarith) hpool.1 hpool.2 hs j hj τ hplateau hT
      (W.owner i) (W.owner i) hsource htarget i₀ 𝒢 hdegree Γ hsub hgraph
  have hmissing : Γ \ commonImageGoodGraph i₀ Γ 𝒢 (W.owner i) ⊆ bad := by
    intro pq hpq
    obtain ⟨hpq, hnot⟩ := Finset.mem_sdiff.mp hpq
    have hn : ¬ ∀ G ∈ 𝒢, commonPairEquation G ∈
        (commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2)).ideal := by
      intro hh
      exact hnot (Finset.mem_filter.mpr ⟨hpq, hh⟩)
    push_neg at hn
    obtain ⟨G, hG, hnG⟩ := hn
    have hnPair : ¬ ∀ x ∈ W.owner i pq.1, ∀ y ∈ W.owner i pq.2,
        (y - x) i₀ ≠ 0 → MvPolynomial.eval (TrackD.labelPt i₀ x y) G = 0 := by
      intro hh
      exact hnG ((common_product_image_equation_iff i₀
        (W.owner i pq.1) (W.owner i pq.2) G).mpr hh)
    push_neg at hnPair
    obtain ⟨x, hx, y, hy, hi, hzero⟩ := hnPair
    exact Finset.mem_filter.mpr ⟨hpq, G, hG, x, hx, y, hy, hi, hzero⟩
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · have hcard : ((Γ \ commonImageGoodGraph i₀ Γ 𝒢 (W.owner i)).card : ℝ) ≤
        (bad.card : ℝ) := by exact_mod_cast Finset.card_le_card hmissing
    exact hcard.trans hbad
  · intro pq hpq G hG
    exact (Finset.mem_filter.mp hpq).2 G hG
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonCarrierData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def commonOwnerFamily (S : Finset (RPoint d)) (α : RPoint d → AffineVariety d) :
    AffineFamily.Family d := S.image α
def commonOwnerFiber (S : Finset (RPoint d)) (α : RPoint d → AffineVariety d)
    (Z : AffineVariety d) : Finset (RPoint d) := S.filter (fun q => α q = Z)
namespace CommonPhysicalSequence
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
def sourceCarriers (W : CommonPhysicalSequence T M j τ) (i : ℕ) : AffineFamily.Family d :=
  commonOwnerFamily (W.sources i) (W.owner i)
def targetCarriers (W : CommonPhysicalSequence T M j τ) (i : ℕ) : AffineFamily.Family d :=
  commonOwnerFamily (W.targets i) (W.owner i)
def sourceAssigned (W : CommonPhysicalSequence T M j τ) (i : ℕ) :
    AffineVariety d → Finset (RPoint d) := commonOwnerFiber (W.sources i) (W.owner i)
def targetAssigned (W : CommonPhysicalSequence T M j τ) (i : ℕ) :
    AffineVariety d → Finset (RPoint d) := commonOwnerFiber (W.targets i) (W.owner i)
end CommonPhysicalSequence
def commonCarrierScale {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (M : CommonPoolProfile T) (j i : ℕ) : ℝ :=
  TrackD.eScale (regime.B i) (M.s i) M.b j
def CommonCarrierBudgets {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (i : ℕ) (η : ℝ) : Prop :=
  (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ)) ≤
      commonCarrierScale M j i * Real.exp (η * M.s i) ∧
  (∑ Y ∈ W.targetCarriers i, (Y.degree : ℝ)) ≤
      commonCarrierScale M j i * Real.exp (η * M.s i) ∧
  (∀ X ∈ W.sourceCarriers i, ((W.sourceAssigned i X).card : ℝ) ≤
    ((W.sources i).card : ℝ) * (X.degree : ℝ) / commonCarrierScale M j i *
      Real.exp (η * M.s i)) ∧
  (∀ Y ∈ W.targetCarriers i, ((W.targetAssigned i Y).card : ℝ) ≤
    ((W.targets i).card : ℝ) * (Y.degree : ℝ) / commonCarrierScale M j i *
      Real.exp (η * M.s i))
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonPointLifting
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_product_image_contains_open {d : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    ∃ h : Poly (d + d), h ∉ (commonProductImage i₀ X Y).ideal ∧
      ∀ z ∈ commonProductImage i₀ X Y, MvPolynomial.eval z h ≠ 0 →
        ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0 ∧
          TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x)) = z := by
  let V := TrackD.productVariety X Y
  have hV : V.IsIrreducible := TrackD.productVariety_irreducible X Y hX hY
  let f := TrackD.secantChartNumerator i₀
  let g := TrackD.secantChartDenominator i₀
  have hg : g ∉ V.ideal := common_image_domain_not_mem i₀ X Y hchart
  letI : V.ideal.IsPrime := hV
  let K := FractionRing (Poly (d + d) ⧸ V.ideal)
  let φ : Poly (d + d) →ₐ[ℂ] K := TrackD.coordinateFieldMap V.ideal K
  have hφker : RingHom.ker φ = V.ideal := TrackD.coordinateFieldMap_kernel V.ideal K
  have hφg : φ g ≠ 0 := by
    intro hz
    exact hg (hφker ▸ RingHom.mem_ker.mpr hz)
  let θ := commonReciprocalEvaluation K φ g
  let P : Ideal (Poly (d + d + 1)) := RingHom.ker θ
  haveI : P.IsPrime := RingHom.ker_isPrime θ
  let Ψ := commonReciprocalLabelMap f
  have hcomp : θ.comp Ψ = TrackD.rationalFieldPullback K φ f g :=
    common_reciprocal_composition K φ f g
  have hkernel : P.comap Ψ = (TrackD.rationalImage V f g).ideal := by
    calc
      P.comap Ψ = RingHom.ker (θ.comp Ψ) := rfl
      _ = RingHom.ker (TrackD.rationalFieldPullback K φ f g) := by rw [hcomp]
      _ = _ := TrackD.rationalFieldPullback_kernel V hV K f g hg
  have hOne : (1 : Poly (d + d + 1)) ∉ P := by
    change θ 1 ≠ 0
    simpa using (one_ne_zero : (1 : K) ≠ 0)
  obtain ⟨h, hh, hlift⟩ := ImageOpen.polynomial_point_image_contains_open Ψ P 1 hOne
  refine ⟨h, by rwa [hkernel] at hh, ?_⟩
  intro z hz hzh
  have hzP : ∀ a ∈ P.comap Ψ, MvPolynomial.aeval z a = 0 := by
    intro a ha
    rw [hkernel] at ha
    simpa only [MvPolynomial.aeval_eq_eval] using hz a ha
  obtain ⟨q, hq, _, hcoord⟩ := hlift z hzP (by
    simpa only [MvPolynomial.aeval_eq_eval] using hzh)
  have hx := common_reciprocal_point_source V K φ hφker g q hq
  obtain ⟨hxg, hrecip⟩ := common_reciprocal_point_denominator K φ g hφg q hq
  let w : Point (d + d) := Fin.tail q
  have hw : w ∈ TrackD.productVariety X Y := hx
  have hgw : MvPolynomial.eval w g ≠ 0 := hxg
  have hz : TrackD.rationalPoint f g w = z := by
    funext i
    exact (common_reciprocal_point_label f g q hrecip i).symm.trans (hcoord i)
  have hwp : TrackD.productLeft w ∈ X ∧ TrackD.productRight w ∈ Y := by
    change w ∈ (TrackD.productVariety X Y).points at hw
    rwa [TrackD.productVariety_points] at hw
  have hi : (TrackD.productRight w - TrackD.productLeft w) i₀ ≠ 0 := by
    have hgw' : MvPolynomial.eval
        (TrackD.productPoint (TrackD.productLeft w) (TrackD.productRight w)) g ≠ 0 := by
      simpa only [TrackD.productPoint_left_right] using hgw
    simpa only [g, TrackD.eval_secantChartDenominator] using hgw'
  refine ⟨TrackD.productLeft w, hwp.1, TrackD.productRight w, hwp.2, hi, ?_⟩
  rw [← TrackD.rational_secant_label i₀ _ _ hi, TrackD.productPoint_left_right]
  exact hz
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRadialContainment
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_radial_generic_subset {d : ℕ} (Y : AffineVariety d)
    (hY : Y.IsIrreducible) (p : Point d) (Z : ProjectiveVariety d)
    (hgen : TrackD.ForGeneralPoint Y (fun y =>
      ∃ hy : y ≠ p, radialProjection p y hy ∈ Z)) :
    (radialImage p Y).Subvariety Z := by
  intro a ha
  change a ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
    {z | ∃ y ∈ Y.points, ∃ hy : y ≠ p, radialProjection p y hy = z})
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro v ⟨hv, y, hy, hpy, hproj⟩
  obtain ⟨c, hscalar⟩ := (Projectivization.mk_eq_mk_iff' ℂ v (y - p) hv
    (sub_ne_zero.mpr hpy)).mp hproj.symm
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hscalar
    exact hv hscalar.symm
  let pull : Poly d := MvPolynomial.aeval
    (fun i => MvPolynomial.C c * (MvPolynomial.X i - MvPolynomial.C (p i))) a
  have heval (z : Point d) : MvPolynomial.eval z pull =
      MvPolynomial.eval (c • (z - p)) a := by
    dsimp only [pull]
    rw [TrackD.eval_polynomial_substitution]
    apply congrArg (fun t : Point d => MvPolynomial.eval t a)
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  have hzero : TrackD.ForGeneralPoint Y (fun z => MvPolynomial.eval z pull = 0) := by
    apply hgen.mono
    intro z hz hh
    obtain ⟨hpz, hZ⟩ := hh
    rw [heval]
    have hn : c • (z - p) ≠ 0 := smul_ne_zero hc (sub_ne_zero.mpr hpz)
    have hmk : Projectivization.mk ℂ (c • (z - p)) hn = radialProjection p z hpz :=
      (Projectivization.mk_eq_mk_iff' ℂ (c • (z - p)) (z - p) hn
        (sub_ne_zero.mpr hpz)).mpr ⟨c, rfl⟩
    simpa only [MvPolynomial.aeval_eq_eval] using hZ (c • (z - p)) hn hmk a ha
  have hz := TrackD.ForGeneralPoint.eval_zero hY pull hzero y hy
  rw [heval, hscalar] at hz
  simpa only [MvPolynomial.aeval_eq_eval] using hz
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRadialImages
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
variable {d : ℕ}
theorem common_product_images_general_radial_eq (i₀ : Fin d)
    (X Y Y' : AffineVariety d) (hX : X.IsIrreducible)
    (hY : Y.IsIrreducible) (hY' : Y'.IsIrreducible)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hchart' : ∃ x ∈ X, ∃ y ∈ Y', (y - x) i₀ ≠ 0)
    (heq : commonProductImage i₀ X Y = commonProductImage i₀ X Y') :
    TrackD.ForGeneralPoint X (fun x => radialImage x Y = radialImage x Y') := by
  have one (Y₁ Y₂ : AffineVariety d) (h₁ : Y₁.IsIrreducible)
      (h₂ : Y₂.IsIrreducible)
      (hchart₂ : ∃ x ∈ X, ∃ y ∈ Y₂, (y - x) i₀ ≠ 0)
      (himage : commonProductImage i₀ X Y₁ = commonProductImage i₀ X Y₂) :
      TrackD.ForGeneralPoint X (fun x =>
        (radialImage x Y₁).Subvariety (radialImage x Y₂)) := by
    let f := TrackD.secantChartNumerator i₀
    let g := TrackD.secantChartDenominator i₀
    obtain ⟨a, ha, hlift⟩ := common_product_image_contains_open i₀ X Y₂ hX h₂ hchart₂
    have ha₂ : a ∉ (commonProductImage i₀ X Y₂).ideal := ha
    have ha₁ : a ∉ (commonProductImage i₀ X Y₁).ideal := by
      rwa [himage]
    have hopen := (TrackD.rational_image_nonzero_open
      (TrackD.productVariety X Y₁) f g a ha₁).on_product
    have hpair : TrackD.ForGeneralPair X Y₁ (fun x y =>
        ∃ hy : y ≠ x, radialProjection x y hy ∈ radialImage x Y₂) := by
      apply hopen.mono
      intro x hx y hy hh
      have hi : (y - x) i₀ ≠ 0 := by
        simpa only [g, TrackD.eval_secantChartDenominator] using hh.1
      let z := TrackD.rationalPoint f g (TrackD.productPoint x y)
      have hz₁ : z ∈ commonProductImage i₀ X Y₁ :=
        TrackD.rationalPoint_mem_image (TrackD.productVariety X Y₁) f g
          (TrackD.productPoint x y) (AffineVariety.subset_closure _ ⟨x, hx, y, hy, rfl⟩) hh.1
      have hz₂ : z ∈ commonProductImage i₀ X Y₂ := by
        rwa [← himage]
      obtain ⟨x', hx', y', hy', hi', hlabel⟩ := hlift z hz₂ hh.2
      have heqLabel : TrackD.productPoint x (TrackD.dirChart (LinearMap.proj i₀) (y - x)) =
          TrackD.productPoint x' (TrackD.dirChart (LinearMap.proj i₀) (y' - x')) := by
        rw [← TrackD.rational_secant_label i₀ x y hi]
        exact hlabel.symm
      obtain ⟨_, hxy, hxy', hdir⟩ := common_equal_labels_direction i₀ x y x' y' hi hi' heqLabel
      refine ⟨hxy, ?_⟩
      rw [hdir]
      exact ProjectiveVariety.subset_closure _ ⟨y', hy', hxy', rfl⟩
    apply hpair.swap.fiber_right.mono
    intro x hx htarget
    exact common_radial_generic_subset Y₁ h₁ x (radialImage x Y₂) htarget
  have hforward := one Y Y' hY hY' hchart' heq
  have hbackward := one Y' Y hY' hY hchart heq.symm
  apply (hforward.and hX hbackward).mono
  intro x hx hh
  exact ProjectiveVariety.ext (le_antisymm hh.2 hh.1)
theorem common_product_family_radial_eq (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (F : AffineFamily.Family d)
    (hF : ∀ Y ∈ F, Y.IsIrreducible)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    TrackD.ForGeneralPoint X (fun x => ∀ Y ∈ F, ∀ Y' ∈ F,
      commonProductImage i₀ X Y = commonProductImage i₀ X Y' →
        radialImage x Y = radialImage x Y') := by
  classical
  have hne : X.points.Nonempty :=
    AffineVariety.points_nonempty_of_isIrreducible X hX
  obtain ⟨x0, hx0⟩ := hne
  let I := F ×ˢ F
  have hI : ∀ p ∈ I, TrackD.ForGeneralPoint X (fun x =>
      commonProductImage i₀ X p.1 = commonProductImage i₀ X p.2 →
        radialImage x p.1 = radialImage x p.2) := by
    intro p hp
    have hp' : p.1 ∈ F ∧ p.2 ∈ F := Finset.mem_product.mp hp
    have hY := hF p.1 hp'.1
    have hY' := hF p.2 hp'.2
    have hc := hchart p.1 hp'.1
    have hc' := hchart p.2 hp'.2
    by_cases heq : commonProductImage i₀ X p.1 = commonProductImage i₀ X p.2
    · have hgen := common_product_images_general_radial_eq i₀ X p.1 p.2
        hX hY hY' hc hc' heq
      exact hgen.mono (fun x _ h _ => h)
    · exact ⟨1, ⟨x0, hx0, by simp⟩, fun x _ _ hcontra => absurd hcontra heq⟩
  have hall := TrackD.ForGeneralPoint.finset_all hX ⟨x0, hx0⟩ I _ hI
  apply hall.mono
  intro x hx hall Y hYmem Y' hY'mem heq
  exact hall (Y, Y') (Finset.mem_product.mpr ⟨hYmem, hY'mem⟩) heq
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRadialChartInputs
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_radial_chart_point {d : ℕ} (i₀ : Fin d) (p y : Point d) :
    TrackD.rationalPoint (commonRadialNumerator p) (commonRadialDenominator i₀ p) y =
      TrackD.dirChart (LinearMap.proj i₀) (y - p) := by
  funext j
  simp only [TrackD.rationalPoint, TrackD.dirChart, commonRadialNumerator,
    commonRadialDenominator, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.sub_apply]
  rw [div_eq_mul_inv, mul_comm]
theorem common_radial_chart_differential {d : ℕ} (i₀ : Fin d) (p y : Point d) :
    TrackD.rationalDifferential (commonRadialNumerator p) (commonRadialDenominator i₀ p) y =
      TrackD.dirChartDeriv (LinearMap.proj i₀) (y - p) := by
  have hdiff_num : ∀ j : Fin d,
      differential (commonRadialNumerator p j) y = LinearMap.proj j := by
    intro j
    simp only [commonRadialNumerator, TrackD.differential_sub, TrackD.differential_X,
      TrackD.differential_C, sub_zero]
  have hdiff_den :
      differential (commonRadialDenominator i₀ p) y = LinearMap.proj i₀ := by
    simp only [commonRadialDenominator, commonRadialNumerator,
      TrackD.differential_sub, TrackD.differential_X, TrackD.differential_C,
      sub_zero]
  have heval_num : ∀ j : Fin d,
      MvPolynomial.eval y (commonRadialNumerator p j) = (y - p) j := by
    intro j
    simp only [commonRadialNumerator, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Pi.sub_apply]
  have heval_den :
      MvPolynomial.eval y (commonRadialDenominator i₀ p) = (y - p) i₀ := by
    simp only [commonRadialDenominator, commonRadialNumerator, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C,
      Pi.sub_apply]
  apply LinearMap.ext
  intro w
  funext j
  simp only [TrackD.rationalDifferential, TrackD.dirChartDeriv, LinearMap.pi_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, hdiff_num, hdiff_den, heval_num, heval_den]
  rw [div_eq_mul_inv]
  ring
theorem common_radial_chart_point_slice {d : ℕ} (Y : AffineVariety d)
    (i₀ : Fin d) (p y : Point d) (hy : y ∈ Y) (hi : (y - p) i₀ ≠ 0) :
    TrackD.dirChart (LinearMap.proj i₀) (y - p) ∈
      TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀) := by
  have hne : y ≠ p := fun he => hi (by simp [he])
  have hw_eq : TrackD.dirChart (LinearMap.proj i₀) (y - p) =
      ((y - p) i₀)⁻¹ • (y - p) := by
    simp only [TrackD.dirChart, LinearMap.proj_apply]
  have hw_i0 : (TrackD.dirChart (LinearMap.proj i₀) (y - p)) i₀ = 1 := by
    rw [hw_eq, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]
  have hw_ne : TrackD.dirChart (LinearMap.proj i₀) (y - p) ≠ 0 := by
    intro hz
    have h := congrFun hz i₀
    rw [hw_i0] at h
    exact one_ne_zero h
  have hmk : Projectivization.mk ℂ (TrackD.dirChart (LinearMap.proj i₀) (y - p)) hw_ne =
      radialProjection p y hne := by
    unfold radialProjection
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hw_ne (sub_ne_zero.mpr hne)).mpr
    exact ⟨((y - p) i₀)⁻¹, hw_eq⟩
  have hTmem : radialProjection p y hne ∈ (radialImage p Y).points := by
    apply ProjectiveVariety.subset_closure
    exact ⟨y, hy, hne, rfl⟩
  have hmem : Projectivization.mk ℂ (TrackD.dirChart (LinearMap.proj i₀) (y - p)) hw_ne ∈
      (radialImage p Y).points := hmk ▸ hTmem
  have hcone : TrackD.dirChart (LinearMap.proj i₀) (y - p) ∈
      (radialImage p Y).affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff _ _ hw_ne).mp hmem
  apply (TrackA.linearSlice_points _ _ _).mpr
  refine ⟨hcone, ?_⟩
  simpa only [MvPolynomial.eval_X] using hw_i0
theorem common_radial_chart_coordinate_not_mem {d : ℕ} (Y : AffineVariety d)
    (i₀ : Fin d) (p : Point d) (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0) :
    MvPolynomial.X i₀ ∉ (radialImage p Y).ideal := by
  intro hmem
  obtain ⟨y, hy, hi⟩ := hchart
  have hs := common_radial_chart_point_slice Y i₀ p y hy hi
  obtain ⟨hcone, h1⟩ := (TrackA.linearSlice_points _ _ _).mp hs
  have hz : MvPolynomial.eval (TrackD.dirChart (LinearMap.proj i₀) (y - p))
      (MvPolynomial.X i₀) = 0 :=
    (TrackD.mem_ideal_iff_eval_zero (radialImage p Y).affineCone _).1 hmem _ hcone
  rw [h1] at hz
  exact one_ne_zero hz
theorem common_radial_chart_homogenize_zero {d : ℕ} (i₀ : Fin d)
    (q : Poly d) (v : Point d) (hi : v i₀ ≠ 0)
    (hq : MvPolynomial.eval (TrackD.dirChart (LinearMap.proj i₀) v) q = 0) :
    MvPolynomial.eval v
      (TrackA.chartHomogenize (MvPolynomial.X i₀) q.totalDegree q) = 0 := by
  have hc : ((v i₀)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hi
  have hw_eq : TrackD.dirChart (LinearMap.proj i₀) v = (v i₀)⁻¹ • v := by
    simp only [TrackD.dirChart, LinearMap.proj_apply]
  have hℓ1 : MvPolynomial.eval (TrackD.dirChart (LinearMap.proj i₀) v)
      (MvPolynomial.X i₀) = 1 := by
    simp only [TrackD.dirChart, LinearMap.proj_apply, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]
  have hℓhom : (MvPolynomial.X i₀ : Poly d).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ i₀
  have hhom : (TrackA.chartHomogenize (MvPolynomial.X i₀) q.totalDegree q).IsHomogeneous
      q.totalDegree :=
    TrackA.chartHomogenize_homogeneous _ _ hℓhom
  have heq : MvPolynomial.eval (TrackD.dirChart (LinearMap.proj i₀) v)
      (TrackA.chartHomogenize (MvPolynomial.X i₀) q.totalDegree q) =
      MvPolynomial.eval (TrackD.dirChart (LinearMap.proj i₀) v) q :=
    TrackA.chartHomogenize_eval _ _ le_rfl _ hℓ1
  have hzero : MvPolynomial.eval (TrackD.dirChart (LinearMap.proj i₀) v)
      (TrackA.chartHomogenize (MvPolynomial.X i₀) q.totalDegree q) = 0 :=
    heq.trans hq
  rw [hw_eq, Bridges.homogeneous_eval_smul _ hhom] at hzero
  rcases mul_eq_zero.mp hzero with hpow | heval
  · exact (pow_ne_zero _ hc) hpow |>.elim
  · exact heval
theorem common_radial_homogeneous_equation {d : ℕ} (Y : AffineVariety d)
    (hY : Y.IsIrreducible) (p : Point d) (a : Poly d) (D : ℕ)
    (ha : a.IsHomogeneous D)
    (hgen : TrackD.ForGeneralPoint Y (fun y => MvPolynomial.eval (y - p) a = 0)) :
    a ∈ (radialImage p Y).ideal := by
  have heval : ∀ y : Point d,
      MvPolynomial.eval y
        (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (p i)) a) =
        MvPolynomial.eval (y - p) a := by
    intro y
    have hfun : (fun i => MvPolynomial.eval y
        (MvPolynomial.X i - MvPolynomial.C (p i))) = y - p := by
      funext i
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.sub_apply]
    rw [TrackD.eval_polynomial_substitution, hfun]
  have hgen_b : TrackD.ForGeneralPoint Y (fun y =>
      MvPolynomial.eval y
        (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (p i)) a) = 0) := by
    apply hgen.mono
    intro y hy h
    rw [heval]
    exact h
  have hall : ∀ y ∈ Y,
      MvPolynomial.eval y
        (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (p i)) a) = 0 :=
    TrackD.ForGeneralPoint.eval_zero hY _ hgen_b
  have hall_sub : ∀ y ∈ Y, MvPolynomial.eval (y - p) a = 0 := by
    intro y hy
    rw [← heval]
    exact hall y hy
  change a ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
    {z | ∃ x ∈ Y.points, ∃ hx : x ≠ p, radialProjection p x hx = z})
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro v ⟨hv, y, hy, hne, hproj⟩
  have hsub : y - p ≠ 0 := sub_ne_zero.mpr hne
  have hmk : Projectivization.mk ℂ v hv = Projectivization.mk ℂ (y - p) hsub := by
    have hrw : radialProjection p y hne = Projectivization.mk ℂ (y - p) hsub := rfl
    rw [hrw] at hproj
    exact hproj.symm
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ v (y - p) hv hsub).mp hmk
  rw [MvPolynomial.aeval_eq_eval, ← hc, Bridges.homogeneous_eval_smul _ ha,
    hall_sub y hy, mul_zero]
theorem common_radial_chart_tangent_finrank {d : ℕ} (Y : AffineVariety d)
    (i₀ : Fin d) (p y : Point d) (hi : (y - p) i₀ ≠ 0)
    (htrans : y - p ∉ Y.tangentSpace y) :
    Module.finrank ℂ ((Y.tangentSpace y).map
      (TrackD.rationalDifferential (commonRadialNumerator p)
        (commonRadialDenominator i₀ p) y)) =
      Module.finrank ℂ (Y.tangentSpace y) := by
  rw [common_radial_chart_differential]
  have hlam : ((LinearMap.proj i₀ : Point d →ₗ[ℂ] ℂ)) (y - p) ≠ 0 := by
    simpa only [LinearMap.proj_apply] using hi
  have hinj : Function.Injective
      ((TrackD.dirChartDeriv (LinearMap.proj i₀) (y - p)).domRestrict
        (Y.tangentSpace y)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v, hv⟩ hz
    change TrackD.dirChartDeriv (LinearMap.proj i₀) (y - p) v = 0 at hz
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (TrackD.dirChartDeriv_kernel_mem_line _ _ _ hlam hz)
    have ha0 : a = 0 := by
      by_contra hn
      apply htrans
      have hu := (Y.tangentSpace y).smul_mem a⁻¹ hv
      simpa only [← ha, smul_smul, inv_mul_cancel₀ hn, one_smul] using hu
    have hv0 : v = 0 := by
      rw [← ha, ha0, zero_smul]
    exact Subtype.ext hv0
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRadialChartImage
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_radial_chart_image_eq_slice {d : ℕ} (Y : AffineVariety d)
    (hY : Y.IsIrreducible) (i₀ : Fin d) (p : Point d)
    (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0) :
    commonRadialChartImage i₀ p Y =
      TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀) := by
  let g := commonRadialDenominator i₀ p
  have hchartgen : TrackD.ForGeneralPoint Y (fun y => (y - p) i₀ ≠ 0) := by
    refine ⟨g, ?_, ?_⟩
    · obtain ⟨y, hy, hi⟩ := hchart
      exact ⟨y, hy, by simpa [g, commonRadialDenominator, commonRadialNumerator] using hi⟩
    · intro y hy hi
      simpa [g, commonRadialDenominator, commonRadialNumerator] using hi
  have hactual : ∃ y ∈ Y.points, y ≠ p := by
    obtain ⟨y, hy, hi⟩ := hchart
    refine ⟨y, hy, ?_⟩
    intro he
    subst y
    simp at hi
  have hZ := radialImage_irreducible p Y hY hactual
  have hℓ := MvPolynomial.isHomogeneous_X ℂ i₀
  have hℓnot := common_radial_chart_coordinate_not_mem Y i₀ p hchart
  apply AffineVariety.ext
  ext q
  constructor
  · intro hq
    apply (TrackA.chartHomogenize_mem_iff (radialImage p Y) hZ
      (MvPolynomial.X i₀) q hℓ hℓnot le_rfl).2
    apply common_radial_homogeneous_equation Y hY p _ q.totalDegree
      (TrackA.chartHomogenize_homogeneous (MvPolynomial.X i₀) q hℓ)
    apply hchartgen.mono
    intro y hy hi
    apply common_radial_chart_homogenize_zero i₀ q (y - p) hi
    have hg : MvPolynomial.eval y (commonRadialDenominator i₀ p) ≠ 0 := by
      simpa [commonRadialDenominator, commonRadialNumerator] using hi
    have hm := TrackD.rationalPoint_mem_image Y (commonRadialNumerator p)
      (commonRadialDenominator i₀ p) y hy hg
    change TrackD.rationalPoint (commonRadialNumerator p)
      (commonRadialDenominator i₀ p) y ∈ commonRadialChartImage i₀ p Y at hm
    rw [common_radial_chart_point] at hm
    exact (TrackD.mem_ideal_iff_eval_zero (commonRadialChartImage i₀ p Y) q).1
      hq _ hm
  · intro hq
    change q ∈ MvPolynomial.vanishingIdeal ℂ
      {z | ∃ y ∈ Y, MvPolynomial.eval y (commonRadialDenominator i₀ p) ≠ 0 ∧
        TrackD.rationalPoint (commonRadialNumerator p)
          (commonRadialDenominator i₀ p) y = z}
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro z ⟨y, hy, hg, rfl⟩
    have hi : (y - p) i₀ ≠ 0 := by
      simpa [commonRadialDenominator, commonRadialNumerator] using hg
    have hs := common_radial_chart_point_slice Y i₀ p y hy hi
    have hz := (TrackD.mem_ideal_iff_eval_zero
      (TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)) q).1 hq _ hs
    simpa only [MvPolynomial.aeval_eq_eval, common_radial_chart_point] using hz
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRadialDimension
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_radial_dimension_from_transversality {d : ℕ}
    (Y : AffineVariety d) (hY : Y.IsIrreducible) (i₀ : Fin d) (p : Point d)
    (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0)
    (htrans : TrackD.ForGeneralPoint Y (fun y => y - p ∉ Y.tangentSpace y)) :
    (radialImage p Y).dimension = Y.dimension := by
  let f := commonRadialNumerator p
  let g := commonRadialDenominator i₀ p
  have hg : g ∉ Y.ideal := by
    intro hmem
    obtain ⟨y, hy, hi⟩ := hchart
    have hz := (TrackD.mem_ideal_iff_eval_zero Y g).1 hmem y hy
    exact hi (by simpa [g, commonRadialDenominator, commonRadialNumerator] using hz)
  obtain ⟨_, hgeneric⟩ := TrackD.request_rational_image_generic_tangent Y hY f g hg
  have hchartgen : TrackD.ForGeneralPoint Y (fun y => (y - p) i₀ ≠ 0) := by
    refine ⟨g, ?_, ?_⟩
    · obtain ⟨y, hy, hi⟩ := hchart
      exact ⟨y, hy, by simpa [g, commonRadialDenominator, commonRadialNumerator] using hi⟩
    · intro y hy hi
      simpa [g, commonRadialDenominator, commonRadialNumerator] using hi
  have hrank : TrackD.ForGeneralPoint Y (fun y => Module.finrank ℂ
      ((Y.tangentSpace y).map (TrackD.rationalDifferential f g y)) = Y.dimension) := by
    apply ((htrans.and hY hchartgen).and hY (TrackD.general_tangent_finrank Y hY)).mono
    intro y hy hh
    rcases hh with ⟨⟨htr, hi⟩, hdim⟩
    have hr := common_radial_chart_tangent_finrank Y i₀ p y hi htr
    simpa only [f, g, hdim] using hr
  have hdim := TrackD.rational_image_dimension_eq_of_generic_rank Y hY f g hgeneric hrank
  have hactual : ∃ y ∈ Y.points, y ≠ p := by
    obtain ⟨y, hy, hi⟩ := hchart
    refine ⟨y, hy, ?_⟩
    intro he
    subst y
    simp at hi
  have hZ := radialImage_irreducible p Y hY hactual
  have hslice : (TrackA.projectiveLinearSlice (radialImage p Y)
      (MvPolynomial.X i₀)).dimension = Y.dimension := by
    rw [← common_radial_chart_image_eq_slice Y hY i₀ p hchart]
    simpa only [commonRadialChartImage, f, g] using hdim
  exact (TrackA.linearSlice_dimension (radialImage p Y) hZ (MvPolynomial.X i₀)
    (MvPolynomial.isHomogeneous_X ℂ i₀)
    (common_radial_chart_coordinate_not_mem Y i₀ p hchart)).symm.trans hslice
theorem common_product_general_radial_dimension {d : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (htrans : TrackD.ForGeneralPair X Y (fun x y => y - x ∉ Y.tangentSpace y)) :
    TrackD.ForGeneralPoint X (fun x => (radialImage x Y).dimension = Y.dimension) := by
  have hchartgen := common_product_chart_general i₀ X Y hchart
  have hsource := (htrans.and hX hY hchartgen).swap.fiber_right
  apply hsource.mono
  intro x hx hgen
  have htr : TrackD.ForGeneralPoint Y (fun y => y - x ∉ Y.tangentSpace y) :=
    hgen.mono (fun y hy h => h.1)
  obtain ⟨y, hy, hh⟩ := hgen.exists
  exact common_radial_dimension_from_transversality Y hY i₀ x ⟨y, hy, hh.2⟩ htr
theorem common_product_family_radial_dimension {d : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (F : AffineFamily.Family d)
    (hF : ∀ Y ∈ F, Y.IsIrreducible)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (htrans : ∀ Y ∈ F,
      TrackD.ForGeneralPair X Y (fun x y => y - x ∉ Y.tangentSpace y)) :
    TrackD.ForGeneralPoint X (fun x =>
      ∀ Y ∈ F, (radialImage x Y).dimension = Y.dimension) := by
  have hne : X.points.Nonempty := X.points_nonempty_of_isIrreducible hX
  apply TrackD.ForGeneralPoint.finset_all hX hne F _ _
  intro Y hY
  exact common_product_general_radial_dimension i₀ X Y hX (hF Y hY)
    (hchart Y hY) (htrans Y hY)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonDepthInputs
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_radial_fiber_subset_moving_roots {d : ℕ}
    (F : AffineFamily.Family d) (V : AffineVariety d) (hV : V ∈ F)
    (p y : Point d) (hpy : y ≠ p) :
    radialFiber p V (radialProjection p y hpy) ⊆ TrackD.movingRoots F p y := by
  intro z hz
  obtain ⟨hzV, hzx, heq⟩ := hz
  have hproj : Projectivization.mk ℂ (z - p) (sub_ne_zero.mpr hzx) =
      Projectivization.mk ℂ (y - p) (sub_ne_zero.mpr hpy) := heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (z - p) (y - p)
    (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hpy)).mp hproj
  exact ⟨⟨V, hV, hzV⟩, hzx, c, hc.symm⟩
theorem common_radial_fiber_sum_le_moving_roots {d : ℕ}
    (F G : AffineFamily.Family d) (hGF : G ⊆ F)
    (p y : Point d) (hpy : y ≠ p) (r : AffineVariety d → ℕ)
    (hfinite : ∀ V ∈ G, (radialFiber p V (radialProjection p y hpy)).Finite)
    (hcount : ∀ V ∈ G, (radialFiber p V (radialProjection p y hpy)).ncard = r V)
    (hdisjoint : ∀ V ∈ G, ∀ W ∈ G, V ≠ W →
      Disjoint (radialFiber p V (radialProjection p y hpy))
        (radialFiber p W (radialProjection p y hpy)))
    (hroots : (TrackD.movingRoots F p y).Finite) :
    (∑ V ∈ G, r V) ≤ (TrackD.movingRoots F p y).ncard := by
  classical
  have hsub_each : ∀ V ∈ G,
      radialFiber p V (radialProjection p y hpy) ⊆ TrackD.movingRoots F p y :=
    fun V hV => common_radial_fiber_subset_moving_roots F V (hGF hV) p y hpy
  have hUsub : (⋃ V ∈ (↑G : Set (AffineVariety d)),
      radialFiber p V (radialProjection p y hpy)) ⊆ TrackD.movingRoots F p y := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨V, hVG, hzV⟩ := hz
    have hV : V ∈ G := Finset.mem_coe.mp hVG
    exact hsub_each V hV hzV
  let s : AffineVariety d → Finset (Point d) := fun V =>
    if h : V ∈ G then (hfinite V h).toFinset else ∅
  have hs_coe : ∀ V (hV : V ∈ G),
      ((s V : Finset (Point d)) : Set (Point d)) =
        radialFiber p V (radialProjection p y hpy) := by
    intro V hV
    have hVs : s V = (hfinite V hV).toFinset := dite_eq_left hV
    rw [hVs]
    exact Set.Finite.coe_toFinset (hfinite V hV)
  have hs_card : ∀ V (hV : V ∈ G), (s V).card = r V := by
    intro V hV
    have hVs : s V = (hfinite V hV).toFinset := dite_eq_left hV
    have h1 : (s V).card = (radialFiber p V (radialProjection p y hpy)).ncard := by
      rw [hVs, ← Set.ncard_eq_toFinset_card _ (hfinite V hV)]
    rw [h1, hcount V hV]
  have hs_disj : (↑G : Set (AffineVariety d)).PairwiseDisjoint s := by
    intro V hVG W hWG hne
    have hV : V ∈ G := Finset.mem_coe.mp hVG
    have hW : W ∈ G := Finset.mem_coe.mp hWG
    have hset : Disjoint (radialFiber p V (radialProjection p y hpy))
        (radialFiber p W (radialProjection p y hpy)) :=
      hdisjoint V hV W hW hne
    rw [← hs_coe V hV, ← hs_coe W hW] at hset
    exact Finset.disjoint_coe.mp hset
  have hcard : (G.biUnion s).card = ∑ V ∈ G, r V := by
    rw [Finset.card_biUnion hs_disj]
    apply Finset.sum_congr rfl
    intro V hV
    exact hs_card V hV
  have hcoe : ((G.biUnion s : Finset (Point d)) : Set (Point d)) =
      ⋃ V ∈ (↑G : Set (AffineVariety d)),
        radialFiber p V (radialProjection p y hpy) := by
    rw [Finset.coe_biUnion]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨V, hVG, hzV⟩
      have hV : V ∈ G := Finset.mem_coe.mp hVG
      refine ⟨V, hVG, ?_⟩
      rw [hs_coe V hV] at hzV
      exact hzV
    · rintro ⟨V, hVG, hzV⟩
      have hV : V ∈ G := Finset.mem_coe.mp hVG
      refine ⟨V, hVG, ?_⟩
      rw [hs_coe V hV]
      exact hzV
  have hncard_eq : (⋃ V ∈ (↑G : Set (AffineVariety d)),
      radialFiber p V (radialProjection p y hpy)).ncard = ∑ V ∈ G, r V := by
    rw [← hcoe, Set.ncard_coe_finset, hcard]
  rw [← hncard_eq]
  exact Set.ncard_le_ncard hUsub hroots
theorem common_moving_roots_mono {d : ℕ} (F L : AffineFamily.Family d)
    (hFL : F ⊆ L) (p y : Point d) :
    TrackD.movingRoots F p y ⊆ TrackD.movingRoots L p y := by
  intro z hz
  obtain ⟨⟨Z, hZF, hzZ⟩, hne, c, hc⟩ := hz
  exact ⟨⟨Z, hFL hZF, hzZ⟩, hne, c, hc⟩
theorem common_complete_image_degree_sum_le_depth {d : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (F : AffineFamily.Family d) (p : Point d)
    (Y : AffineVariety d)
    (hequal : ∀ V ∈ F, commonProductImage i₀ X V = commonProductImage i₀ X Y →
      radialImage p V = radialImage p Y) :
    (∑ V ∈ F.filter (fun V => commonProductImage i₀ X V = commonProductImage i₀ X Y),
      TrackA.radialMapDegree p V) ≤ TrackA.groupDepth p F Y := by
  unfold TrackA.groupDepth
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro V hV
    simp only [Finset.mem_filter] at hV ⊢
    obtain ⟨hVF, hVP⟩ := hV
    exact ⟨hVF, hequal V hVF hVP⟩
  · intro V _ _
    exact Nat.zero_le _
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonDepthSums
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_radial_group_depth_of_moving_roots {d k : ℕ}
    (F : AffineFamily.Family d) (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k)
    (p : Point d) (himages : ∀ V ∈ F, (radialImage p V).dimension = k)
    (Y : AffineVariety d) (hY : Y ∈ F) (R : ℝ)
    (hroots : TrackD.ForGeneralPoint Y (fun y =>
      (TrackD.movingRoots F p y).Finite ∧
        ((TrackD.movingRoots F p y).ncard : ℝ) ≤ R)) :
    (TrackA.groupDepth p F Y : ℝ) ≤ R := by
  have hYirr := (hF Y hY).1
  have hgeneric (V : AffineVariety d) (hV : V ∈ F) :
      GenericallyFiniteRadialDegree p V (TrackA.radialMapDegree p V) :=
    TrackA.dep_radial_degree_exists V (hF V hV).1 k hk (hF V hV).2 p (himages V hV)
  obtain ⟨Q, e, hhom, hnot, hopen⟩ := TrackA.radial_group_fiber_open F hk hF Y hY p
    (himages Y hY) (TrackA.radialMapDegree p) (fun V hV _ => hgeneric V hV)
  obtain ⟨a, ha, hap⟩ := TrackA.radial_center_coordinate_separator Y hYirr hk (hF Y hY).2 p
  have hQpull := TrackA.radialDirectionPullback_not_mem Y p Q hhom hnot
  have hprod : a * TrackA.radialDirectionPullback p Q ∉ Y.ideal := by
    intro hmem
    exact (hYirr.mem_or_mem hmem).elim ha hQpull
  have havoid : TrackD.ForGeneralPoint Y (fun y => ∃ hpy : y ≠ p,
      MvPolynomial.eval (radialProjection p y hpy).rep Q ≠ 0) := by
    refine ⟨a * TrackA.radialDirectionPullback p Q, ?_, ?_⟩
    · exact GenericFiber.exists_point_of_not_mem Y _ hprod
    · intro y hy hval
      have hparts : MvPolynomial.eval y a ≠ 0 ∧
          MvPolynomial.eval y (TrackA.radialDirectionPullback p Q) ≠ 0 := by
        simpa only [map_mul, mul_ne_zero_iff] using hval
      have hpy : y ≠ p := by
        intro he
        exact hparts.1 (he ▸ hap)
      exact ⟨hpy, TrackA.radialDirectionPullback_nonzero p y hpy Q hhom hparts.2⟩
  obtain ⟨y, hy, hh⟩ := (hroots.and hYirr havoid).exists
  rcases hh with ⟨hroot, hpy, hQ⟩
  let z := radialProjection p y hpy
  have hz : z ∈ (radialImage p Y).points :=
    ProjectiveVariety.subset_closure _ ⟨y, hy, hpy, rfl⟩
  have hfibers := hopen z hQ
  let G := F.filter (fun V => radialImage p V = radialImage p Y)
  have hcount (V : AffineVariety d) (hV : V ∈ G) :
      (radialFiber p V z).Finite ∧
        (radialFiber p V z).ncard = TrackA.radialMapDegree p V := by
    obtain ⟨hVF, heq⟩ := Finset.mem_filter.mp hV
    exact hfibers.1 V hVF heq hz
  have hdisjoint (V : AffineVariety d) (hV : V ∈ G)
      (W : AffineVariety d) (hW : W ∈ G) (hne : V ≠ W) :
      Disjoint (radialFiber p V z) (radialFiber p W z) := by
    obtain ⟨hVF, heq⟩ := Finset.mem_filter.mp hV
    exact hfibers.2 V hVF heq W (Finset.mem_filter.mp hW).1 hne
  have hsum := common_radial_fiber_sum_le_moving_roots F G (Finset.filter_subset _ _)
    p y hpy (TrackA.radialMapDegree p)
    (fun V hV => (hcount V hV).1) (fun V hV => (hcount V hV).2) hdisjoint hroot.1
  have hn : TrackA.groupDepth p F Y ≤ (TrackD.movingRoots F p y).ncard := by
    simpa only [TrackA.groupDepth, G] using hsum
  have hnR : (TrackA.groupDepth p F Y : ℝ) ≤
      ((TrackD.movingRoots F p y).ncard : ℝ) := by
    exact_mod_cast hn
  exact hnR.trans hroot.2
theorem common_general_radial_group_depth {d k : ℕ}
    (X : AffineVariety d) (hX : X.IsIrreducible)
    (F : AffineFamily.Family d) (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k) (R : ℝ)
    (himages : TrackD.ForGeneralPoint X (fun x =>
      ∀ V ∈ F, (radialImage x V).dimension = k))
    (hroots : ∀ Y ∈ F, TrackD.ForGeneralPair X Y (fun x y =>
      (TrackD.movingRoots F x y).Finite ∧
        ((TrackD.movingRoots F x y).ncard : ℝ) ≤ R)) :
    TrackD.ForGeneralPoint X (fun x =>
      ∀ Y ∈ F, (TrackA.groupDepth x F Y : ℝ) ≤ R) := by
  have hsource : TrackD.ForGeneralPoint X (fun x => ∀ Y ∈ F,
      TrackD.ForGeneralPoint Y (fun y => (TrackD.movingRoots F x y).Finite ∧
        ((TrackD.movingRoots F x y).ncard : ℝ) ≤ R)) := by
    apply TrackD.ForGeneralPoint.finset_all hX (X.points_nonempty_of_isIrreducible hX) F
      (fun Y x => TrackD.ForGeneralPoint Y (fun y =>
        (TrackD.movingRoots F x y).Finite ∧ ((TrackD.movingRoots F x y).ncard : ℝ) ≤ R))
    intro Y hY
    exact (hroots Y hY).swap.fiber_right
  apply (himages.and hX hsource).mono
  intro x hx hh Y hY
  exact common_radial_group_depth_of_moving_roots F hk hF x hh.1 Y hY R (hh.2 Y hY)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonDepthImages
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_original_list_radial_depth {d k : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible)
    (F L : AffineFamily.Family d) (hFL : F ⊆ L)
    (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k) (R : ℝ)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hdepth : ∀ Y ∈ F, TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots L x y).Finite ∧
        ((TrackD.movingRoots L x y).ncard : ℝ) ≤ R)) :
    TrackD.ForGeneralPoint X (fun x =>
      (∀ Y ∈ F, (radialImage x Y).dimension = k) ∧
      (∀ Y ∈ F, (TrackA.groupDepth x F Y : ℝ) ≤ R) ∧
      (∀ Y ∈ F, ∀ Y' ∈ F,
        commonProductImage i₀ X Y = commonProductImage i₀ X Y' →
          radialImage x Y = radialImage x Y') ∧
      (∀ Y ∈ F,
        ((∑ V ∈ F.filter (fun V =>
          commonProductImage i₀ X V = commonProductImage i₀ X Y),
            TrackA.radialMapDegree x V) : ℝ) ≤ R)) := by
  have hFirr (Y : AffineVariety d) (hY : Y ∈ F) : Y.IsIrreducible := (hF Y hY).1
  have htrans (Y : AffineVariety d) (hY : Y ∈ F) : TrackD.ForGeneralPair X Y
      (fun x y => y - x ∉ Y.tangentSpace y) := by
    exact (hdepth Y hY).mono (fun x hx y hy hh => hh.2.1)
  have hdim0 := common_product_family_radial_dimension i₀ X hX F hFirr hchart htrans
  have himages : TrackD.ForGeneralPoint X (fun x =>
      ∀ V ∈ F, (radialImage x V).dimension = k) := by
    apply hdim0.mono
    intro x hx hh V hV
    exact (hh V hV).trans (hF V hV).2
  have hroots (Y : AffineVariety d) (hY : Y ∈ F) : TrackD.ForGeneralPair X Y
      (fun x y => (TrackD.movingRoots F x y).Finite ∧
        ((TrackD.movingRoots F x y).ncard : ℝ) ≤ R) := by
    apply (hdepth Y hY).mono
    intro x hx y hy hh
    rcases hh with ⟨_, _, hfinite, hbound⟩
    have hsub := common_moving_roots_mono F L hFL x y
    have hn := Set.ncard_le_ncard hsub hfinite
    have hnR : ((TrackD.movingRoots F x y).ncard : ℝ) ≤
        ((TrackD.movingRoots L x y).ncard : ℝ) := by
      exact_mod_cast hn
    exact ⟨hfinite.subset hsub, hnR.trans hbound⟩
  have hgroups := common_general_radial_group_depth X hX F hk hF R himages hroots
  have hequal := common_product_family_radial_eq i₀ X hX F hFirr hchart
  apply ((himages.and hX hgroups).and hX hequal).mono
  intro x hx hh
  refine ⟨hh.1.1, hh.1.2, hh.2, ?_⟩
  intro Y hY
  have hn := common_complete_image_degree_sum_le_depth i₀ X F x Y
    (fun V hV heq => hh.2 V hV Y hY heq)
  have hnR : ((∑ V ∈ F.filter (fun V =>
      commonProductImage i₀ X V = commonProductImage i₀ X Y),
        TrackA.radialMapDegree x V) : ℝ) ≤ (TrackA.groupDepth x F Y : ℝ) := by
    exact_mod_cast hn
  exact hnR.trans (hh.1.2 Y hY)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonProjectionInputs
noncomputable section
namespace DistinctDistances.Request
noncomputable section
theorem common_smooth_multiplicity_one {d : ℕ} (X : AffineVariety d)
    (hX : X.IsIrreducible) (p : Point d) (hp : X.IsSmoothAt p) :
    X.multiplicity p = 1 := by
  exact LocalMultiplicityAux.smooth_multiplicity_one X hX p hp
end
end DistinctDistances.Request
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_original_list_chart_witnesses {d : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (F : AffineFamily.Family d)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    TrackD.ForGeneralPoint X (fun p => ∀ Y ∈ F, ∃ y ∈ Y, (y - p) i₀ ≠ 0) := by
  have hne := X.points_nonempty_of_isIrreducible hX
  apply TrackD.ForGeneralPoint.finset_all hX hne F
    (fun Y p => ∃ y ∈ Y, (y - p) i₀ ≠ 0)
  intro Y hY
  have hpair := common_product_chart_general i₀ X Y (hchart Y hY)
  have hsrc : TrackD.ForGeneralPoint X
      (fun x => TrackD.ForGeneralPoint Y (fun y => (y - x) i₀ ≠ 0)) :=
    hpair.swap.fiber_right
  apply hsrc.mono
  intro x hx hin
  obtain ⟨y, hy, hxy⟩ := hin.exists
  exact ⟨y, hy, hxy⟩
theorem common_radial_degree_ge_one {d : ℕ} (i₀ : Fin d)
    (Y : AffineVariety d) (hY : Y.IsIrreducible) (p : Point d)
    (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0) :
    1 ≤ (radialImage p Y).degree := by
  obtain ⟨y, hy, hi⟩ := hchart
  have hne_p : y ≠ p := by
    intro he
    apply hi
    rw [he]
    simp
  have hactual : ∃ x ∈ Y.points, x ≠ p := ⟨y, hy, hne_p⟩
  have hirr := radialImage_irreducible p Y hY hactual
  have hcoord := common_radial_chart_coordinate_not_mem Y i₀ p ⟨y, hy, hi⟩
  have hhom : (MvPolynomial.X i₀ : Poly d).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ i₀
  have hslice_irr := TrackA.linearSlice_irreducible (radialImage p Y) hirr _ hhom hcoord
  have hdeg_eq := TrackA.linearSlice_degree (radialImage p Y) hirr _ hhom hcoord
  have hne_top : (TrackA.projectiveLinearSlice (radialImage p Y)
      (MvPolynomial.X i₀)).ideal ≠ ⊤ := hslice_irr.ne_top
  have h1 := AffineVariety.one_le_degree _ hne_top
  rw [hdeg_eq] at h1
  exact h1
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonCenterMultiplicity
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_general_center_multiplicity {d k : ℕ}
    (X Y : AffineVariety d) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hk : 1 ≤ k) (hXd : X.dimension = k) (hYd : Y.dimension = k) :
    TrackD.ForGeneralPoint X (fun p => Y.multiplicity p ≤ 1) := by
  by_cases heq : X = Y
  · subst Y
    apply (TrackD.general_tangent_finrank X hX).mono
    intro p hp hdim
    have hsmooth : X.IsSmoothAt p :=
      ⟨hp, hdim.trans (X.localDimension_eq_dimension p hX hp).symm⟩
    exact le_of_eq (Request.common_smooth_multiplicity_one X hX p hsmooth)
  · obtain ⟨g, hgY, hgX⟩ := TrackA.equal_dimension_separator X Y hX hY hk hXd hYd heq
    refine ⟨g, GenericFiber.exists_point_of_not_mem X g hgX, ?_⟩
    intro p hp hgp
    have hpY : p ∉ Y := by
      intro hmem
      exact hgp ((TrackD.mem_ideal_iff_eval_zero Y g).1 hgY p hmem)
    rw [Y.multiplicity_eq_zero_off p hpY]
    norm_num
theorem common_original_list_center_multiplicity {d k : ℕ}
    (X : AffineVariety d) (hX : X.IsIrreducible) (hXd : X.dimension = k)
    (F : AffineFamily.Family d) (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k) :
    TrackD.ForGeneralPoint X (fun p => ∀ Y ∈ F, Y.multiplicity p ≤ 1) := by
  have hne := X.points_nonempty_of_isIrreducible hX
  apply TrackD.ForGeneralPoint.finset_all hX hne F
    (fun Y p => Y.multiplicity p ≤ 1)
  intro Y hY
  have hYirr := (hF Y hY).1
  have hYdim := (hF Y hY).2
  exact common_general_center_multiplicity X Y hX hYirr hk hXd hYdim
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonPointProjection
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_point_projection_budget {d k : ℕ} (i₀ : Fin d)
    (Y : AffineVariety d) (hY : Y.IsIrreducible) (hk : 1 ≤ k)
    (hYd : Y.dimension = k) (p : Point d)
    (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0)
    (himage : (radialImage p Y).dimension = k) (hmult : Y.multiplicity p ≤ 1) :
    Y.degree ≤ 2 * (TrackA.radialMapDegree p Y : ℚ) * (radialImage p Y).degree := by
  have hfinite := TrackA.dep_radial_degree_exists Y hY k hk hYd p himage
  have hformula := TrackA.poly_projection_radial Y hY k hk hYd p himage
    (TrackA.radialMapDegree p Y) hfinite
  have hmap : (1 : ℚ) ≤ (TrackA.radialMapDegree p Y : ℚ) := by
    exact_mod_cast hfinite.1
  have hradial := common_radial_degree_ge_one i₀ Y hY p hchart
  have hproduct : (1 : ℚ) ≤
      (TrackA.radialMapDegree p Y : ℚ) * (radialImage p Y).degree := by
    simpa only [one_mul] using mul_le_mul hmap hradial (by norm_num : (0 : ℚ) ≤ 1)
      (by positivity : (0 : ℚ) ≤ (TrackA.radialMapDegree p Y : ℚ))
  linarith
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonProjectionBudgets
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_original_list_projection_budgets {d k : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (hXd : X.dimension = k)
    (F L : AffineFamily.Family d) (hFL : F ⊆ L)
    (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k) (R : ℝ)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hdepth : ∀ Y ∈ F, TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots L x y).Finite ∧
        ((TrackD.movingRoots L x y).ncard : ℝ) ≤ R)) :
    TrackD.ForGeneralPoint X (fun p =>
      (∀ Y ∈ F,
        (∃ y ∈ Y, (y - p) i₀ ≠ 0) ∧
        (radialImage p Y).dimension = k ∧ Y.multiplicity p ≤ 1 ∧
        1 ≤ (radialImage p Y).degree ∧
        GenericallyFiniteRadialDegree p Y (TrackA.radialMapDegree p Y) ∧
        (Y.degree : ℝ) ≤ 2 * (TrackA.radialMapDegree p Y : ℝ) *
          ((radialImage p Y).degree : ℝ)) ∧
      (∀ Y ∈ F, ∀ Y' ∈ F,
        commonProductImage i₀ X Y = commonProductImage i₀ X Y' →
          radialImage p Y = radialImage p Y') ∧
      (∀ Y ∈ F,
        ((∑ V ∈ F.filter (fun V =>
          commonProductImage i₀ X V = commonProductImage i₀ X Y),
            TrackA.radialMapDegree p V) : ℝ) ≤ R)) := by
  have hradial := common_original_list_radial_depth i₀ X hX F L hFL hk hF R hchart hdepth
  have hcharts := common_original_list_chart_witnesses i₀ X hX F hchart
  have hmult := common_original_list_center_multiplicity X hX hXd F hk hF
  apply ((hradial.and hX hcharts).and hX hmult).mono
  intro p hp hh
  refine ⟨?_, hh.1.1.2.2.1, hh.1.1.2.2.2⟩
  intro Y hY
  have hYirr := (hF Y hY).1
  have hYdim := (hF Y hY).2
  have hchartY := hh.1.2 Y hY
  have himageY := hh.1.1.1 Y hY
  have hmultY := hh.2 Y hY
  have hfinite := TrackA.dep_radial_degree_exists Y hYirr k hk hYdim p himageY
  have hprojection := common_point_projection_budget i₀ Y hYirr hk hYdim p
    hchartY himageY hmultY
  refine ⟨hchartY, himageY, hmultY,
    common_radial_degree_ge_one i₀ Y hYirr p hchartY, hfinite, ?_⟩
  exact_mod_cast hprojection
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonMixedInputs
noncomputable section
namespace DistinctDistances.Request
noncomputable section
theorem common_linear_section_isolated {d k : ℕ}
    (Z : AffineVariety (d + d)) (hZ : Z.IsIrreducible)
    (E : Fin (2 * k) → Poly (d + d)) (hlin : ∀ i, (E i).totalDegree ≤ 1)
    (z : Point (d + d)) (hz : z ∈ Z)
    (hzero : ∀ i, MvPolynomial.eval z (E i) = 0)
    (hinj : Function.Injective ((LinearMap.pi (fun i => differential (E i) z)).domRestrict
      (Z.tangentSpace z))) :
    pointIdeal z ∈ (Z.ideal ⊔ Ideal.span (Set.range E)).minimalPrimes := by
  exact MReqAux.linear_section_isolated_of_tangent_inj Z hZ E hlin z hz hzero hinj
end
end DistinctDistances.Request
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_affine_projection_rational_point {d k : ℕ}
    (φ : AffineProjection d k) (x : Point d) :
    TrackD.rationalPoint (fun i => φ.pullback (MvPolynomial.X i)) 1 x = φ.apply x := by
  funext i
  simp only [TrackD.rationalPoint]
  have h1 : MvPolynomial.eval x (1 : Poly d) = 1 := by simp
  rw [h1, div_one]
  have h := φ.eval_pullback x (MvPolynomial.X i)
  simp only [MvPolynomial.aeval_X] at h
  simpa using h
theorem common_affine_projection_rational_image {d k : ℕ}
    (X : AffineVariety d) (φ : AffineProjection d k) :
    TrackD.rationalImage X (fun i => φ.pullback (MvPolynomial.X i)) 1 = φ.image X := by
  have hpt : ∀ x : Point d,
      TrackD.rationalPoint (fun i => φ.pullback (MvPolynomial.X i)) 1 x = φ.apply x :=
    fun x => common_affine_projection_rational_point φ x
  have hset : {y | ∃ x ∈ X, MvPolynomial.eval x (1 : Poly d) ≠ 0 ∧
      TrackD.rationalPoint (fun i => φ.pullback (MvPolynomial.X i)) 1 x = y} =
      φ.apply '' X.points := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx, _, rfl⟩
      exact ⟨x, hx, (hpt x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp, hpt x⟩
  have himg : TrackD.rationalImage X (fun i => φ.pullback (MvPolynomial.X i)) 1 =
      AffineVariety.closure (φ.apply '' X.points) := by
    unfold TrackD.rationalImage
    rw [hset]
  rw [himg, ← φ.image_eq_closure]
theorem common_affine_projection_rational_differential {d k : ℕ}
    (φ : AffineProjection d k) (x : Point d) :
    TrackD.rationalDifferential (fun i => φ.pullback (MvPolynomial.X i)) 1 x = φ.linear := by
  have h1 : MvPolynomial.eval x (1 : Poly d) = 1 := by simp
  have hdiff1 : differential (1 : Poly d) x = 0 := by simp [differential]
  have hpull : ∀ i : Fin k, φ.pullback (MvPolynomial.X i) =
      linearCoordinate φ.linear i + MvPolynomial.C (φ.offset i) := fun i => by
    simp [AffineProjection.pullback]
  have hadd : ∀ (f g : Poly d) (v : Point d),
      differential (f + g) x v = differential f x v + differential g x v := by
    intro f g v
    simp [differential, LinearMap.sum_apply, LinearMap.smul_apply, add_mul,
      Finset.sum_add_distrib]
  have hC : ∀ (c : ℂ), differential (MvPolynomial.C c) x = 0 := fun c => by
    simp [differential]
  have hlin : ∀ (j : Fin k) (v : Point d),
      differential (linearCoordinate φ.linear j) x v = φ.linear v j := by
    intro j v
    simp only [linearCoordinate, differential, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    have hsum : ∀ k0 : Fin d, MvPolynomial.aeval x
        (MvPolynomial.pderiv k0 (∑ i : Fin d,
          MvPolynomial.C (φ.linear (Pi.single i 1) j) * MvPolynomial.X i)) =
        φ.linear (Pi.single k0 1) j := by
      intro k0
      rw [map_sum]
      simp only [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
      simp only [map_mul, MvPolynomial.aeval_C, Pi.single_apply, apply_ite,
        Algebra.algebraMap_self, RingHom.id_apply, map_one, map_zero,
        mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    simp_rw [hsum]
    have hx : v = ∑ i : Fin d, v i • (Pi.single i (1 : ℂ) : Point d) := by
      simpa using ((Pi.basisFun ℂ (Fin d)).sum_repr v).symm
    have hlin2 : φ.linear v j = ∑ i : Fin d, v i * φ.linear (Pi.single i (1 : ℂ)) j := by
      have h := congrFun (congrArg φ.linear hx) j
      rw [map_sum] at h
      simpa [map_smul, Pi.smul_apply, smul_eq_mul] using h
    calc (∑ i : Fin d, φ.linear (Pi.single i 1) j * v i)
        = ∑ i : Fin d, v i * φ.linear (Pi.single i 1) j := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = φ.linear v j := hlin2.symm
  have hpull_diff : ∀ i : Fin k, differential (φ.pullback (MvPolynomial.X i)) x =
      (LinearMap.proj i).comp φ.linear := by
    intro i
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hpull i, hadd, hC]
    simpa using hlin i v
  have hrw : TrackD.rationalDifferential (fun i => φ.pullback (MvPolynomial.X i)) 1 x =
      LinearMap.pi (fun i => differential (φ.pullback (MvPolynomial.X i)) x) := by
    unfold TrackD.rationalDifferential
    congr 1
    funext i
    rw [h1, hdiff1]
    simp [inv_one, one_smul, smul_zero, sub_zero]
  rw [hrw]
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.pi_apply, hpull_diff, LinearMap.comp_apply, LinearMap.proj_apply]
theorem common_zero_ideal_tangent_space {k : ℕ} (V : AffineVariety k)
    (hV : V.ideal = ⊥) (x : Point k) : V.tangentSpace x = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  simp only [AffineVariety.tangentSpace, Submodule.mem_iInf]
  intro f
  have hf0 : (f.val : Poly k) = 0 := by
    have hmem : f.val ∈ (⊥ : Ideal (Poly k)) := hV ▸ f.property
    exact Ideal.mem_bot.mp hmem
  rw [hf0]
  simp only [LinearMap.mem_ker]
  have hdiff : differential (0 : Poly k) x = 0 := by
    simp [differential]
  rw [hdiff]
  simp
theorem common_eval_tail_rename {d : ℕ} (q : Point (d + 1)) (a : Poly d) :
    MvPolynomial.aeval q (commonTailRename a) = MvPolynomial.eval (Fin.tail q) a := by
  have h : (commonTailRename (n := d) a) = MvPolynomial.rename Fin.succ a := rfl
  rw [h, MvPolynomial.aeval_rename]
  have hcomp : q ∘ Fin.succ = Fin.tail q := by
    funext i
    rfl
  rw [hcomp]
  rfl
theorem common_simultaneous_normalization_sections_in_open
    {d k : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (V : ι → AffineVariety d)
    (hV : ∀ i ∈ I, (V i).IsIrreducible ∧ (V i).dimension = k)
    (φ : AffineProjection d k)
    (hnorm : ∀ i ∈ I, TrackA.FiniteAffineProjection φ (V i) ∧ ∃ r : ℕ,
      (r : ℚ) = (V i).degree ∧ φ.GenericallyFiniteOfDegree (V i) r)
    (g : ι → Poly d) (hg : ∀ i ∈ I, g i ∉ (V i).ideal) :
    ∃ t : Point k, ∃ S : ι → Finset (Point d), ∀ i ∈ I,
      ((S i).card : ℚ) = (V i).degree ∧
      (∀ x, x ∈ S i ↔ x ∈ V i ∧ φ.apply x = t) ∧
      ∀ x ∈ S i, MvPolynomial.eval x (g i) ≠ 0 := by
  classical
  by_cases hI : I.Nonempty
  · obtain ⟨i0, hi0⟩ := hI
    have hget : ∀ j : ↥I, ∃ b : Poly k, ∃ c : Poly k, ∃ r : ℕ,
        b ∉ (φ.image (V j.val)).ideal ∧
        c ∉ (φ.image (V j.val)).ideal ∧
        (r : ℚ) = (V j.val).degree ∧
        (∀ t ∈ (φ.image (V j.val)).points, MvPolynomial.aeval t c ≠ 0 →
          (φ.fiber (V j.val) t).Finite ∧ (φ.fiber (V j.val) t).ncard = r) ∧
        (∀ x ∈ (V j.val), MvPolynomial.eval (φ.apply x) b ≠ 0 →
          MvPolynomial.eval x (g j.val) ≠ 0) := by
      intro j
      have hi := j.property
      obtain ⟨hirr, hdim⟩ := hV j.val hi
      obtain ⟨hfin, r, hrdeg, hgen⟩ := hnorm j.val hi
      obtain ⟨b, hb, havoid⟩ :=
        common_finite_cut_base_open (V j.val) hirr hdim φ hfin (g j.val) (hg j.val hi)
      obtain ⟨_, c, hc, hcount⟩ := hgen
      exact ⟨b, c, r, hb, hc, hrdeg, hcount, havoid⟩
    choose b c r hr using hget
    have hb : ∀ j : ↥I, b j ∉ (φ.image (V j.val)).ideal := fun j => (hr j).1
    have hc : ∀ j : ↥I, c j ∉ (φ.image (V j.val)).ideal := fun j => (hr j).2.1
    have hrdeg : ∀ j : ↥I, ((r j : ℕ) : ℚ) = (V j.val).degree := fun j => (hr j).2.2.1
    have hcount : ∀ j : ↥I, ∀ t ∈ (φ.image (V j.val)).points,
        MvPolynomial.aeval t (c j) ≠ 0 →
          (φ.fiber (V j.val) t).Finite ∧ (φ.fiber (V j.val) t).ncard = r j :=
      fun j => (hr j).2.2.2.1
    have havoid : ∀ j : ↥I, ∀ x ∈ (V j.val),
        MvPolynomial.eval (φ.apply x) (b j) ≠ 0 →
          MvPolynomial.eval x (g j.val) ≠ 0 :=
      fun j => (hr j).2.2.2.2
    have hbot : ∀ j : ↥I, (φ.image (V j.val)).ideal = ⊥ := by
      intro j
      have hi := j.property
      obtain ⟨hirr, hdim⟩ := hV j.val hi
      obtain ⟨hfin, _, _, _⟩ := hnorm j.val hi
      exact TrackA.finite_affine_projection_image_ideal_bot (V j.val) hirr hdim φ hfin
    have hbne : ∀ j : ↥I, b j ≠ 0 := fun j hzero =>
      hb j (hzero ▸ Ideal.zero_mem _)
    have hcne : ∀ j : ↥I, c j ≠ 0 := fun j hzero =>
      hc j (hzero ▸ Ideal.zero_mem _)
    have hBne : (∏ j : ↥I, (b j * c j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact mul_ne_zero (hbne j) (hcne j)
    have hBmem : (∏ j : ↥I, (b j * c j)) ∉ (φ.image (V i0)).ideal := by
      intro hmem
      have hbot0 := hbot ⟨i0, hi0⟩
      have hzero : (∏ j : ↥I, (b j * c j)) = 0 :=
        Ideal.mem_bot.mp (hbot0 ▸ hmem)
      exact hBne hzero
    obtain ⟨t, htmem, htB⟩ := GenericFiber.exists_point_of_not_mem
      (φ.image (V i0)) (∏ j : ↥I, (b j * c j)) hBmem
    have hBt : MvPolynomial.aeval t (∏ j : ↥I, (b j * c j)) ≠ 0 := htB
    have hprod_eq : MvPolynomial.aeval t (∏ j : ↥I, (b j * c j)) =
        ∏ j : ↥I, (MvPolynomial.aeval t (b j) * MvPolynomial.aeval t (c j)) := by
      simp [map_prod, map_mul]
    have hne_all : ∀ j : ↥I, MvPolynomial.aeval t (b j) ≠ 0 ∧
        MvPolynomial.aeval t (c j) ≠ 0 := by
      rw [hprod_eq] at hBt
      rw [Finset.prod_ne_zero_iff] at hBt
      intro j
      have hj := hBt j (Finset.mem_univ j)
      exact mul_ne_zero_iff.mp hj
    have ht_mem : ∀ (i : ι) (hi : i ∈ I), t ∈ (φ.image (V i)).points := by
      intro i hi
      simp only [AffineVariety.points, MvPolynomial.mem_zeroLocus_iff, hbot ⟨i, hi⟩,
        Ideal.mem_bot]
      intro f hf
      rw [hf]
      simp
    refine ⟨t, fun i => if hi : i ∈ I then
      (hcount ⟨i, hi⟩ t (ht_mem i hi) (hne_all ⟨i, hi⟩).2).1.toFinset else ∅, fun i hi => ?_⟩
    simp only [dif_pos hi]
    have hcnt := hcount ⟨i, hi⟩ t (ht_mem i hi) (hne_all ⟨i, hi⟩).2
    have hdeg := hrdeg ⟨i, hi⟩
    have hav := havoid ⟨i, hi⟩
    have hb_ne : MvPolynomial.eval t (b ⟨i, hi⟩) ≠ 0 := (hne_all ⟨i, hi⟩).1
    refine ⟨?_, ?_, ?_⟩
    · have hn : (hcnt.1.toFinset.card : ℚ) = (r ⟨i, hi⟩ : ℚ) := by
        have hcard : hcnt.1.toFinset.card = r ⟨i, hi⟩ := by
          rw [← Set.ncard_eq_toFinset_card _ hcnt.1]
          exact hcnt.2
        rw [hcard]
      rw [hn, hdeg]
    · intro x
      exact hcnt.1.mem_toFinset
    · intro x hx
      have hfib := (hcnt.1.mem_toFinset.mp hx)
      have hbx : MvPolynomial.eval (φ.apply x) (b ⟨i, hi⟩) ≠ 0 := by
        have heq : φ.apply x = t := hfib.2
        rw [heq]
        exact hb_ne
      exact hav x hfib.1 hbx
  · refine ⟨0, fun _ => ∅, fun i hi => False.elim (hI ⟨i, hi⟩)⟩
def commonBlockLinearMap {d k : ℕ} (φ ψ : LinearProjection d k) :
    Point (d + d) →ₗ[ℂ] Point (k + k) :=
  (TrackD.productLinearEquiv (d := k)).toLinearMap.comp
    ((φ.prodMap ψ).comp (TrackD.productLinearEquiv (d := d)).symm.toLinearMap)
theorem common_block_linear_map_product {d k : ℕ} (φ ψ : LinearProjection d k)
    (x v : Point d) :
    commonBlockLinearMap φ ψ (TrackD.productPoint x v) =
      TrackD.productPoint (φ x) (ψ v) := by
  unfold commonBlockLinearMap
  simp only [LinearMap.comp_apply]
  have hbase : (TrackD.productLinearEquiv (d := d)).symm (TrackD.productPoint x v)
      = (x, v) := by
    have h := (TrackD.productLinearEquiv (d := d)).left_inv (x, v)
    simpa [TrackD.productLinearEquiv] using h
  have hsym : (TrackD.productLinearEquiv (d := d)).symm.toLinearMap
      (TrackD.productPoint x v) = (x, v) := hbase
  rw [hsym]
  simp only [LinearMap.prodMap_apply]
  rfl
def commonTangentPair {d : ℕ} (i₀ : Fin d) (X Y : AffineVariety d)
    (p y : Point d) : Prop :=
  (y - p) i₀ ≠ 0 ∧
  ((TrackD.productVariety X Y).tangentSpace (TrackD.productPoint p y)).map
    (TrackD.rationalDifferential (TrackD.secantChartNumerator i₀)
      (TrackD.secantChartDenominator i₀) (TrackD.productPoint p y)) =
    (commonProductImage i₀ X Y).tangentSpace
      (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))) ∧
  (Y.tangentSpace y).map (TrackD.dirChartDeriv (LinearMap.proj i₀) (y - p)) =
    (TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)).tangentSpace
      (TrackD.dirChart (LinearMap.proj i₀) (y - p))
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonNormalizationTangents
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_normalization_general_tangent_injective {d k : ℕ}
    (X : AffineVariety d) (hX : X.IsIrreducible) (hd : X.dimension = k)
    (φ : AffineProjection d k) (hfinite : TrackA.FiniteAffineProjection φ X) :
    TrackD.ForGeneralPoint X (fun x =>
      Function.Injective (φ.linear.domRestrict (X.tangentSpace x))) := by
  let f : Fin k → Poly d := fun i => φ.pullback (MvPolynomial.X i)
  obtain ⟨_, hgeneric⟩ := TrackD.request_rational_image_generic_tangent X hX f 1 hX.one_notMem
  have hbot := TrackA.finite_affine_projection_image_ideal_bot X hX hd φ hfinite
  apply (hgeneric.and hX (TrackD.general_tangent_finrank X hX)).mono
  intro x hx hh
  have hmap : (X.tangentSpace x).map φ.linear = ⊤ := by
    have hm := hh.1.2.1
    dsimp only [f] at hm
    rw [common_affine_projection_rational_differential,
      common_affine_projection_rational_image,
      common_zero_ideal_tangent_space (φ.image X) hbot] at hm
    exact hm
  have hdims : Module.finrank ℂ (X.tangentSpace x) = Module.finrank ℂ (Point k) := by
    simpa only [Point, Module.finrank_pi, Fintype.card_fin] using hh.2.trans hd
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdims).2
  rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict]
  exact hmap
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRadialOpenLifting
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_radial_slice_lifts_target_open {d : ℕ} (i₀ : Fin d)
    (Y : AffineVariety d) (hY : Y.IsIrreducible) (p : Point d)
    (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0) (a : Poly d) (ha : a ∉ Y.ideal) :
    ∃ b : Poly d, b ∉ (TrackA.projectiveLinearSlice (radialImage p Y)
      (MvPolynomial.X i₀)).ideal ∧
      ∀ v ∈ TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀),
        MvPolynomial.eval v b ≠ 0 → ∃ y ∈ Y,
          (y - p) i₀ ≠ 0 ∧ MvPolynomial.eval y a ≠ 0 ∧
            TrackD.dirChart (LinearMap.proj i₀) (y - p) = v := by
  let f := commonRadialNumerator p
  let g := commonRadialDenominator i₀ p
  have hg : g ∉ Y.ideal := by
    intro hmem
    obtain ⟨y, hy, hi⟩ := hchart
    exact hi (by simpa [g, commonRadialDenominator, commonRadialNumerator] using
      (TrackD.mem_ideal_iff_eval_zero Y g).1 hmem y hy)
  letI : Y.ideal.IsPrime := hY
  let K := FractionRing (Poly d ⧸ Y.ideal)
  let φ : Poly d →ₐ[ℂ] K := TrackD.coordinateFieldMap Y.ideal K
  have hφker : RingHom.ker φ = Y.ideal := TrackD.coordinateFieldMap_kernel Y.ideal K
  have hφg : φ g ≠ 0 := by
    intro hz
    exact hg (hφker ▸ RingHom.mem_ker.mpr hz)
  let θ := commonReciprocalEvaluation K φ g
  let P : Ideal (Poly (d + 1)) := RingHom.ker θ
  haveI : P.IsPrime := RingHom.ker_isPrime θ
  let Ψ := commonReciprocalLabelMap f
  have hcomp : θ.comp Ψ = TrackD.rationalFieldPullback K φ f g :=
    common_reciprocal_composition K φ f g
  have hkernel : P.comap Ψ = (commonRadialChartImage i₀ p Y).ideal := by
    calc
      P.comap Ψ = RingHom.ker (θ.comp Ψ) := rfl
      _ = RingHom.ker (TrackD.rationalFieldPullback K φ f g) := by rw [hcomp]
      _ = _ := TrackD.rationalFieldPullback_kernel Y hY K f g hg
  have hcut : commonTailRename a ∉ P := by
    intro hmem
    have hz : θ (commonTailRename a) = 0 := RingHom.mem_ker.mp hmem
    have hφa : φ a = 0 := by
      simpa only [θ, common_reciprocal_tail] using hz
    exact ha (hφker ▸ RingHom.mem_ker.mpr hφa)
  obtain ⟨b, hb, hlift⟩ := ImageOpen.polynomial_point_image_contains_open Ψ P
    (commonTailRename a) hcut
  have hslice := common_radial_chart_image_eq_slice Y hY i₀ p hchart
  refine ⟨b, ?_, ?_⟩
  · rwa [hkernel, hslice] at hb
  · intro v hv hvb
    have hvR : v ∈ commonRadialChartImage i₀ p Y := by rwa [hslice]
    have hvP : ∀ q ∈ P.comap Ψ, MvPolynomial.aeval v q = 0 := by
      intro q hq
      rw [hkernel] at hq
      simpa only [MvPolynomial.aeval_eq_eval] using hvR q hq
    obtain ⟨q, hq, hqa, hcoord⟩ := hlift v hvP (by
      simpa only [MvPolynomial.aeval_eq_eval] using hvb)
    have hy := common_reciprocal_point_source Y K φ hφker g q hq
    obtain ⟨hqg, hrecip⟩ := common_reciprocal_point_denominator K φ g hφg q hq
    have hi : (Fin.tail q - p) i₀ ≠ 0 := by
      simpa [g, commonRadialDenominator, commonRadialNumerator] using hqg
    have hpoint : TrackD.rationalPoint f g (Fin.tail q) = v := by
      funext i
      exact (common_reciprocal_point_label f g q hrecip i).symm.trans (hcoord i)
    refine ⟨Fin.tail q, hy, hi, ?_, ?_⟩
    · simpa only [common_eval_tail_rename] using hqa
    · rw [← common_radial_chart_point i₀ p (Fin.tail q)]
      exact hpoint
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonTangentOpens
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_product_general_tangent_opens {d : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    TrackD.ForGeneralPoint X (fun p =>
      TrackD.ForGeneralPoint Y (fun y => commonTangentPair i₀ X Y p y)) := by
  let V := TrackD.productVariety X Y
  let f := TrackD.secantChartNumerator i₀
  let g := TrackD.secantChartDenominator i₀
  have hV := TrackD.productVariety_irreducible X Y hX hY
  have hg : g ∉ V.ideal := common_image_domain_not_mem i₀ X Y hchart
  obtain ⟨_, hgeneric⟩ := TrackD.request_rational_image_generic_tangent V hV f g hg
  have hpair0 : TrackD.ForGeneralPair X Y (fun p y => (y - p) i₀ ≠ 0 ∧
      ((TrackD.productVariety X Y).tangentSpace (TrackD.productPoint p y)).map
        (TrackD.rationalDifferential (TrackD.secantChartNumerator i₀)
          (TrackD.secantChartDenominator i₀) (TrackD.productPoint p y)) =
        (commonProductImage i₀ X Y).tangentSpace
          (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p)))) := by
    apply hgeneric.on_product.mono
    intro p hp y hy hh
    have hi : (y - p) i₀ ≠ 0 := by
      simpa only [g, TrackD.eval_secantChartDenominator] using hh.1
    refine ⟨hi, ?_⟩
    simpa only [V, f, g, commonProductImage, TrackD.rational_secant_label i₀ p y hi]
      using hh.2.1
  apply hpair0.swap.fiber_right.mono
  intro p hp htarget
  obtain ⟨y₀, hy₀, hh₀⟩ := htarget.exists
  have hchartp : ∃ y ∈ Y, (y - p) i₀ ≠ 0 := ⟨y₀, hy₀, hh₀.1⟩
  let fr := commonRadialNumerator p
  let gr := commonRadialDenominator i₀ p
  have hgr : gr ∉ Y.ideal := by
    intro hmem
    exact hh₀.1 (by simpa [gr, commonRadialDenominator, commonRadialNumerator] using
      (TrackD.mem_ideal_iff_eval_zero Y gr).1 hmem y₀ hy₀)
  obtain ⟨_, hradial⟩ := TrackD.request_rational_image_generic_tangent Y hY fr gr hgr
  apply (htarget.and hY hradial).mono
  intro y hy hh
  refine ⟨hh.1.1, hh.1.2, ?_⟩
  have hm := hh.2.2.1
  change (Y.tangentSpace y).map (TrackD.rationalDifferential
    (commonRadialNumerator p) (commonRadialDenominator i₀ p) y) =
    (commonRadialChartImage i₀ p Y).tangentSpace
      (TrackD.rationalPoint (commonRadialNumerator p) (commonRadialDenominator i₀ p) y) at hm
  rw [common_radial_chart_differential, common_radial_chart_point,
    common_radial_chart_image_eq_slice Y hY i₀ p hchartp] at hm
  exact hm
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonBlockTangents
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_label_block_tangent_injective {d k : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (p y : Point d) (hp : p ∈ X) (hy : y ∈ Y)
    (hpair : commonTangentPair i₀ X Y p y) (φ ψ : LinearProjection d k)
    (hsource : Function.Injective (φ.domRestrict (X.tangentSpace p)))
    (hdirection : Function.Injective (ψ.domRestrict
      ((TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)).tangentSpace
        (TrackD.dirChart (LinearMap.proj i₀) (y - p))))) :
    Function.Injective ((commonBlockLinearMap φ ψ).domRestrict
      ((commonProductImage i₀ X Y).tangentSpace
        (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))))) := by
  have hmap : (commonProductImage i₀ X Y).tangentSpace
      (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))) =
      ((X.tangentSpace p).prod (Y.tangentSpace y)).map
        ((TrackD.productLinearEquiv (d := d)).toLinearMap.comp
          (TrackD.labelDeriv (LinearMap.proj i₀) p y)) := by
    rw [Submodule.map_comp]
    exact hpair.2.1.symm.trans (TrackD.rational_secant_tangent_map X Y i₀ p y hp hy hpair.1)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hzero
  change commonBlockLinearMap φ ψ (w : Point (d + d)) = 0 at hzero
  have hw := (SetLike.ext_iff.mp hmap w.val).mp w.property
  obtain ⟨a, ha, hae⟩ := Submodule.mem_map.mp hw
  rw [← hae] at hzero
  change commonBlockLinearMap φ ψ (TrackD.productPoint
    (TrackD.labelDeriv (LinearMap.proj i₀) p y a).1
    (TrackD.labelDeriv (LinearMap.proj i₀) p y a).2) = 0 at hzero
  rw [common_block_linear_map_product] at hzero
  change (TrackD.productLinearEquiv (d := k))
    (φ (TrackD.labelDeriv (LinearMap.proj i₀) p y a).1,
      ψ (TrackD.labelDeriv (LinearMap.proj i₀) p y a).2) = 0 at hzero
  have hb := congrArg (TrackD.productLinearEquiv (d := k)).symm hzero
  simp only [LinearEquiv.symm_apply_apply, map_zero] at hb
  have hξsub : (⟨a.1, ha.1⟩ : X.tangentSpace p) = 0 := by
    apply hsource
    simpa [TrackD.labelDeriv] using congrArg Prod.fst hb
  have hξ : a.1 = 0 := congrArg Subtype.val hξsub
  let v := TrackD.dirChartDeriv (LinearMap.proj i₀) (y - p) a.2
  have hv : v ∈ (TrackA.projectiveLinearSlice (radialImage p Y)
      (MvPolynomial.X i₀)).tangentSpace (TrackD.dirChart (LinearMap.proj i₀) (y - p)) := by
    rw [← hpair.2.2]
    exact Submodule.mem_map.mpr ⟨a.2, ha.2, rfl⟩
  have hvsub : (⟨v, hv⟩ : (TrackA.projectiveLinearSlice (radialImage p Y)
      (MvPolynomial.X i₀)).tangentSpace (TrackD.dirChart (LinearMap.proj i₀) (y - p))) = 0 := by
    apply hdirection
    simpa [TrackD.labelDeriv, hξ, v] using congrArg Prod.snd hb
  have hvzero : v = 0 := congrArg Subtype.val hvsub
  have hl : TrackD.labelDeriv (LinearMap.proj i₀) p y a = 0 := by
    apply Prod.ext
    · simpa [TrackD.labelDeriv] using hξ
    · simpa [TrackD.labelDeriv, hξ, v] using hvzero
  apply Subtype.ext
  change (w : Point (d + d)) = 0
  rw [← hae]
  change (TrackD.productLinearEquiv (d := d)).toLinearMap
    (TrackD.labelDeriv (LinearMap.proj i₀) p y a) = 0
  rw [hl, map_zero]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonSectionInputs
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
def commonSectionSourceCondition {d k : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (φ : AffineProjection d k) (s : Point k)
    (p : Point d) : Prop :=
  p ∈ X ∧ φ.apply p = s ∧ Function.Injective (φ.linear.domRestrict (X.tangentSpace p)) ∧
  (∃ y ∈ Y, (y - p) i₀ ≠ 0) ∧ (radialImage p Y).dimension = k ∧
  TrackD.ForGeneralPoint Y (fun y => commonTangentPair i₀ X Y p y)
theorem common_block_affine_equations {d k : ℕ} (φ ψ : AffineProjection d k)
    (s t : Point k) :
    ∃ E : Fin (2 * k) → Poly (d + d),
      (∀ i, (E i).totalDegree ≤ 1) ∧
      (∀ p v : Point d, (∀ i, MvPolynomial.eval (TrackD.productPoint p v) (E i) = 0) ↔
        φ.apply p = s ∧ ψ.apply v = t) ∧
      ∀ z : Point (d + d), LinearMap.ker (LinearMap.pi (fun i => differential (E i) z)) =
        LinearMap.ker (commonBlockLinearMap φ.linear ψ.linear) := by
  classical
  have hkk : k + k = 2 * k := by omega
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr hkk)
  let inlMap : Fin d → Fin (d + d) := fun i => finSumFinEquiv (Sum.inl i)
  let inrMap : Fin d → Fin (d + d) := fun i => finSumFinEquiv (Sum.inr i)
  let leftPoly : Fin k → Poly (d + d) := fun j =>
    MvPolynomial.rename inlMap (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j))
  let rightPoly : Fin k → Poly (d + d) := fun j =>
    MvPolynomial.rename inrMap (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j))
  let E : Fin (2 * k) → Poly (d + d) :=
    fun i => Sum.elim leftPoly rightPoly (e.symm i)
  have hEleft : ∀ j, E (e (Sum.inl j)) = leftPoly j := by
    intro j
    show Sum.elim leftPoly rightPoly (e.symm (e (Sum.inl j))) = leftPoly j
    rw [Equiv.symm_apply_apply]
    rfl
  have hEright : ∀ j, E (e (Sum.inr j)) = rightPoly j := by
    intro j
    show Sum.elim leftPoly rightPoly (e.symm (e (Sum.inr j))) = rightPoly j
    rw [Equiv.symm_apply_apply]
    rfl
  have hdeg_left : ∀ j, (leftPoly j).totalDegree ≤ 1 := by
    intro j
    show (MvPolynomial.rename inlMap _).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    exact TrackA.projection_base_degree φ j
  have hdeg_right : ∀ j, (rightPoly j).totalDegree ≤ 1 := by
    intro j
    show (MvPolynomial.rename inrMap _).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    exact TrackA.projection_base_degree ψ j
  have hdeg : ∀ i, (E i).totalDegree ≤ 1 := by
    intro i
    have hq := e.symm i
    cases hqq : e.symm i with
    | inl j =>
      have hEi : E i = leftPoly j := by
        show Sum.elim leftPoly rightPoly (e.symm i) = leftPoly j
        rw [hqq]
        rfl
      rw [hEi]
      exact hdeg_left j
    | inr j =>
      have hEi : E i = rightPoly j := by
        show Sum.elim leftPoly rightPoly (e.symm i) = rightPoly j
        rw [hqq]
        rfl
      rw [hEi]
      exact hdeg_right j
  have heval_left : ∀ (p v : Point d) (j : Fin k),
      MvPolynomial.eval (TrackD.productPoint p v) (leftPoly j) =
        (φ.apply p) j - s j := by
    intro p v j
    show MvPolynomial.eval (TrackD.productPoint p v)
      (MvPolynomial.rename inlMap _) = _
    rw [TrackD.eval_product_left_rename]
    have hpb := φ.eval_pullback p (MvPolynomial.X j)
    have heq : MvPolynomial.eval p (φ.pullback (MvPolynomial.X j)) =
        (φ.apply p) j := by
      have h1 : MvPolynomial.aeval p (φ.pullback (MvPolynomial.X j)) =
          MvPolynomial.aeval (φ.apply p) (MvPolynomial.X j) := hpb
      simpa [MvPolynomial.aeval_eq_eval] using h1
    simp [heq]
  have heval_right : ∀ (p v : Point d) (j : Fin k),
      MvPolynomial.eval (TrackD.productPoint p v) (rightPoly j) =
        (ψ.apply v) j - t j := by
    intro p v j
    show MvPolynomial.eval (TrackD.productPoint p v)
      (MvPolynomial.rename inrMap _) = _
    rw [TrackD.eval_product_right_rename]
    have hpb := ψ.eval_pullback v (MvPolynomial.X j)
    have heq : MvPolynomial.eval v (ψ.pullback (MvPolynomial.X j)) =
        (ψ.apply v) j := by
      have h1 : MvPolynomial.aeval v (ψ.pullback (MvPolynomial.X j)) =
          MvPolynomial.aeval (ψ.apply v) (MvPolynomial.X j) := hpb
      simpa [MvPolynomial.aeval_eq_eval] using h1
    simp [heq]
  have hforall : ∀ (p v : Point d),
      (∀ i, MvPolynomial.eval (TrackD.productPoint p v) (E i) = 0) ↔
        (∀ j, MvPolynomial.eval (TrackD.productPoint p v) (leftPoly j) = 0) ∧
        (∀ j, MvPolynomial.eval (TrackD.productPoint p v) (rightPoly j) = 0) := by
    intro p v
    constructor
    · intro h
      constructor
      · intro j
        have hj := h (e (Sum.inl j))
        rwa [hEleft] at hj
      · intro j
        have hj := h (e (Sum.inr j))
        rwa [hEright] at hj
    · rintro ⟨hl, hr⟩ i
      cases hqq : e.symm i with
      | inl j =>
        have hEi : E i = leftPoly j := by
          show Sum.elim leftPoly rightPoly (e.symm i) = leftPoly j
          rw [hqq]
          rfl
        rw [hEi]
        exact hl j
      | inr j =>
        have hEi : E i = rightPoly j := by
          show Sum.elim leftPoly rightPoly (e.symm i) = rightPoly j
          rw [hqq]
          rfl
        rw [hEi]
        exact hr j
  have heval_iff : ∀ (p v : Point d),
      (∀ i, MvPolynomial.eval (TrackD.productPoint p v) (E i) = 0) ↔
        φ.apply p = s ∧ ψ.apply v = t := by
    intro p v
    rw [hforall p v]
    constructor
    · rintro ⟨hl, hr⟩
      constructor
      · funext j
        have hj := hl j
        rw [heval_left p v j] at hj
        exact sub_eq_zero.mp hj
      · funext j
        have hj := hr j
        rw [heval_right p v j] at hj
        exact sub_eq_zero.mp hj
    · rintro ⟨hps, hvt⟩
      constructor
      · intro j
        rw [heval_left p v j]
        have hj : (φ.apply p) j = s j := congrFun hps j
        exact sub_eq_zero.mpr hj
      · intro j
        rw [heval_right p v j]
        have hj : (ψ.apply v) j = t j := congrFun hvt j
        exact sub_eq_zero.mpr hj
  have hpullφ : ∀ (x : Point d) (j : Fin k) (v : Point d),
      differential (φ.pullback (MvPolynomial.X j)) x v = (φ.linear v) j := by
    intro x j v
    have hrat := common_affine_projection_rational_differential φ x
    have hratPi : TrackD.rationalDifferential
        (fun i => φ.pullback (MvPolynomial.X i)) 1 x =
        LinearMap.pi (fun i => differential (φ.pullback (MvPolynomial.X i)) x) := by
      unfold TrackD.rationalDifferential
      have heval1 : MvPolynomial.eval x (1 : Poly d) = 1 := by simp
      have hdiff1 : differential (1 : Poly d) x = 0 := by
        have h1 : (1 : Poly d) = MvPolynomial.C (1 : ℂ) := (map_one _).symm
        rw [h1]
        exact TrackD.differential_C 1 x
      simp [heval1, hdiff1]
    have hpiEq : LinearMap.pi (fun i => differential (φ.pullback (MvPolynomial.X i)) x) =
        φ.linear := by
      rw [← hratPi]
      exact hrat
    have h := LinearMap.congr_fun hpiEq v
    have hj := congrFun h j
    simpa [LinearMap.pi_apply] using hj
  have hpullψ : ∀ (x : Point d) (j : Fin k) (v : Point d),
      differential (ψ.pullback (MvPolynomial.X j)) x v = (ψ.linear v) j := by
    intro x j v
    have hrat := common_affine_projection_rational_differential ψ x
    have hratPi : TrackD.rationalDifferential
        (fun i => ψ.pullback (MvPolynomial.X i)) 1 x =
        LinearMap.pi (fun i => differential (ψ.pullback (MvPolynomial.X i)) x) := by
      unfold TrackD.rationalDifferential
      have heval1 : MvPolynomial.eval x (1 : Poly d) = 1 := by simp
      have hdiff1 : differential (1 : Poly d) x = 0 := by
        have h1 : (1 : Poly d) = MvPolynomial.C (1 : ℂ) := (map_one _).symm
        rw [h1]
        exact TrackD.differential_C 1 x
      simp [heval1, hdiff1]
    have hpiEq : LinearMap.pi (fun i => differential (ψ.pullback (MvPolynomial.X i)) x) =
        ψ.linear := by
      rw [← hratPi]
      exact hrat
    have h := LinearMap.congr_fun hpiEq v
    have hj := congrFun h j
    simpa [LinearMap.pi_apply] using hj
  have hleftDiff : ∀ (z w : Point (d + d)) (j : Fin k),
      differential (leftPoly j) z w =
        (φ.linear (TrackD.productLeft w)) j := by
    intro z w j
    have hz : z = TrackD.productPoint (TrackD.productLeft z) (TrackD.productRight z) := by
      rw [TrackD.productPoint_left_right]
    have hw : w = TrackD.productPoint (TrackD.productLeft w) (TrackD.productRight w) := by
      rw [TrackD.productPoint_left_right]
    conv_lhs => rw [hz, hw]
    show differential (MvPolynomial.rename inlMap _) _ _ = _
    have hF : MvPolynomial.rename (⇑finSumFinEquiv.symm)
        (MvPolynomial.rename inlMap
          (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j))) =
        MvPolynomial.rename Sum.inl
          (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j)) := by
      have hcomp : (finSumFinEquiv.symm ∘ inlMap) = Sum.inl := by
        funext i
        show finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) = Sum.inl i
        exact Equiv.symm_apply_apply _ _
      calc MvPolynomial.rename (⇑finSumFinEquiv.symm)
            (MvPolynomial.rename inlMap _) =
          MvPolynomial.rename (finSumFinEquiv.symm ∘ inlMap) _ := by
            rw [MvPolynomial.rename_rename]
        _ = MvPolynomial.rename Sum.inl _ := by rw [hcomp]
    have hprod := TrackD.differential_product
      (MvPolynomial.rename inlMap
        (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j)))
      (TrackD.productLeft z) (TrackD.productRight z)
      (TrackD.productLeft w) (TrackD.productRight w)
    rw [hF] at hprod
    have hR : TrackD.pairFixRight
        (MvPolynomial.rename Sum.inl
          (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j)))
        (TrackD.productRight z) =
        φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j) :=
      TrackD.pairFixRight_rename_inl _ _
    have hL : TrackD.pairFixLeft
        (MvPolynomial.rename Sum.inl
          (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j)))
        (TrackD.productLeft z) =
        MvPolynomial.C (MvPolynomial.eval (TrackD.productLeft z)
          (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j))) :=
      TrackD.pairFixLeft_rename_inl _ _
    rw [hR, hL] at hprod
    have hC : differential
        (MvPolynomial.C (MvPolynomial.eval (TrackD.productLeft z)
          (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j))))
        (TrackD.productRight z) = 0 :=
      TrackD.differential_C _ _
    have hsub : differential
        (φ.pullback (MvPolynomial.X j) - MvPolynomial.C (s j))
        (TrackD.productLeft z) (TrackD.productLeft w) =
        differential (φ.pullback (MvPolynomial.X j))
          (TrackD.productLeft z) (TrackD.productLeft w) := by
      have h := TrackD.differential_sub
        (φ.pullback (MvPolynomial.X j)) (MvPolynomial.C (s j))
        (TrackD.productLeft z)
      have h0 : differential (MvPolynomial.C (s j))
          (TrackD.productLeft z) = 0 :=
        TrackD.differential_C _ _
      simp [h, h0]
    rw [hC, LinearMap.zero_apply, add_zero, hsub] at hprod
    rw [hprod]
    exact hpullφ (TrackD.productLeft z) j (TrackD.productLeft w)
  have hrightDiff : ∀ (z w : Point (d + d)) (j : Fin k),
      differential (rightPoly j) z w =
        (ψ.linear (TrackD.productRight w)) j := by
    intro z w j
    have hz : z = TrackD.productPoint (TrackD.productLeft z) (TrackD.productRight z) := by
      rw [TrackD.productPoint_left_right]
    have hw : w = TrackD.productPoint (TrackD.productLeft w) (TrackD.productRight w) := by
      rw [TrackD.productPoint_left_right]
    conv_lhs => rw [hz, hw]
    show differential (MvPolynomial.rename inrMap _) _ _ = _
    have hF : MvPolynomial.rename (⇑finSumFinEquiv.symm)
        (MvPolynomial.rename inrMap
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j))) =
        MvPolynomial.rename Sum.inr
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j)) := by
      have hcomp : (finSumFinEquiv.symm ∘ inrMap) = Sum.inr := by
        funext i
        show finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)) = Sum.inr i
        exact Equiv.symm_apply_apply _ _
      calc MvPolynomial.rename (⇑finSumFinEquiv.symm)
            (MvPolynomial.rename inrMap _) =
          MvPolynomial.rename (finSumFinEquiv.symm ∘ inrMap) _ := by
            rw [MvPolynomial.rename_rename]
        _ = MvPolynomial.rename Sum.inr _ := by rw [hcomp]
    have hprod := TrackD.differential_product
      (MvPolynomial.rename inrMap
        (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j)))
      (TrackD.productLeft z) (TrackD.productRight z)
      (TrackD.productLeft w) (TrackD.productRight w)
    rw [hF] at hprod
    have hR : TrackD.pairFixRight
        (MvPolynomial.rename Sum.inr
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j)))
        (TrackD.productRight z) =
        MvPolynomial.C (MvPolynomial.eval (TrackD.productRight z)
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j))) :=
      TrackD.pairFixRight_rename_inr _ _
    have hL : TrackD.pairFixLeft
        (MvPolynomial.rename Sum.inr
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j)))
        (TrackD.productLeft z) =
        ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j) :=
      TrackD.pairFixLeft_rename_inr _ _
    rw [hR, hL] at hprod
    have hC : differential
        (MvPolynomial.C (MvPolynomial.eval (TrackD.productRight z)
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j))))
        (TrackD.productLeft z) = 0 :=
      TrackD.differential_C _ _
    have hsub : differential
        (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j))
        (TrackD.productRight z) (TrackD.productRight w) =
        differential (ψ.pullback (MvPolynomial.X j))
          (TrackD.productRight z) (TrackD.productRight w) := by
      have h := TrackD.differential_sub
        (ψ.pullback (MvPolynomial.X j)) (MvPolynomial.C (t j))
        (TrackD.productRight z)
      have h0 : differential (MvPolynomial.C (t j))
          (TrackD.productRight z) = 0 :=
        TrackD.differential_C _ _
      simp [h, h0]
    have hCw : differential
        (MvPolynomial.C (MvPolynomial.eval (TrackD.productRight z)
          (ψ.pullback (MvPolynomial.X j) - MvPolynomial.C (t j))))
        (TrackD.productLeft z) (TrackD.productLeft w) = 0 := by
      rw [hC]
      rfl
    rw [hCw, zero_add, hsub] at hprod
    rw [hprod]
    exact hpullψ (TrackD.productRight z) j (TrackD.productRight w)
  have hblockEq : ∀ w : Point (d + d),
      commonBlockLinearMap φ.linear ψ.linear w =
        TrackD.productPoint (φ.linear (TrackD.productLeft w))
          (ψ.linear (TrackD.productRight w)) := by
    intro w
    rfl
  have hprodZero : ∀ (a b : Point k),
      TrackD.productPoint a b = 0 ↔ a = 0 ∧ b = 0 := by
    intro a b
    have hleftAB : ∀ x y : Point k,
        TrackD.productLeft (TrackD.productPoint x y) = x := by
      intro x y
      have h := TrackD.productLinearEquiv.left_inv (x, y)
      exact congrArg Prod.fst h
    have hrightAB : ∀ x y : Point k,
        TrackD.productRight (TrackD.productPoint x y) = y := by
      intro x y
      have h := TrackD.productLinearEquiv.left_inv (x, y)
      exact congrArg Prod.snd h
    have hleft0 : TrackD.productLeft (0 : Point (k + k)) = 0 := by
      funext j
      rfl
    have hright0 : TrackD.productRight (0 : Point (k + k)) = 0 := by
      funext j
      rfl
    have hprod00 : TrackD.productPoint (0 : Point k) 0 = 0 := by
      funext i
      cases hsym : finSumFinEquiv.symm i with
      | inl j =>
        have h1 : i = finSumFinEquiv (Sum.inl j) := by
          rw [← hsym]
          exact (Equiv.apply_symm_apply _ _).symm
        rw [h1, TrackD.productPoint_inl]
        rfl
      | inr j =>
        have h1 : i = finSumFinEquiv (Sum.inr j) := by
          rw [← hsym]
          exact (Equiv.apply_symm_apply _ _).symm
        rw [h1, TrackD.productPoint_inr]
        rfl
    constructor
    · intro h
      constructor
      · have h1 := congrArg TrackD.productLeft h
        rwa [hleftAB, hleft0] at h1
      · have h1 := congrArg TrackD.productRight h
        rwa [hrightAB, hright0] at h1
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      exact hprod00
  have hpiKer : ∀ (z w : Point (d + d)),
      w ∈ LinearMap.ker (LinearMap.pi (fun i => differential (E i) z)) ↔
        (∀ j, differential (leftPoly j) z w = 0) ∧
        (∀ j, differential (rightPoly j) z w = 0) := by
    intro z w
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      constructor
      · intro j
        have hj := congrFun h (e (Sum.inl j))
        simpa [LinearMap.pi_apply, hEleft] using hj
      · intro j
        have hj := congrFun h (e (Sum.inr j))
        simpa [LinearMap.pi_apply, hEright] using hj
    · rintro ⟨hl, hr⟩
      funext i
      show (LinearMap.pi (fun i => differential (E i) z)) w i = 0
      rw [LinearMap.pi_apply]
      cases hqq : e.symm i with
      | inl j =>
        have hEi : E i = leftPoly j := by
          show Sum.elim leftPoly rightPoly (e.symm i) = leftPoly j
          rw [hqq]
          rfl
        rw [hEi]
        exact hl j
      | inr j =>
        have hEi : E i = rightPoly j := by
          show Sum.elim leftPoly rightPoly (e.symm i) = rightPoly j
          rw [hqq]
          rfl
        rw [hEi]
        exact hr j
  refine ⟨E, hdeg, heval_iff, ?_⟩
  intro z
  ext w
  rw [hpiKer z w, LinearMap.mem_ker, hblockEq]
  rw [hprodZero]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · funext j
      have hj := hl j
      rw [hleftDiff z w j] at hj
      exact hj
    · funext j
      have hj := hr j
      rw [hrightDiff z w j] at hj
      exact hj
  · rintro ⟨ha, hb⟩
    constructor
    · intro j
      rw [hleftDiff z w j]
      exact congrFun ha j
    · intro j
      rw [hrightDiff z w j]
      exact congrFun hb j
theorem common_label_union_card {d : ℕ} (S : Finset (Point d))
    (T : Point d → Finset (Point d)) :
    (S.biUnion (fun p => (T p).image (TrackD.productPoint p))).card =
      ∑ p ∈ S, (T p).card := by
  classical
  have hleft : ∀ x y : Point d,
      TrackD.productLeft (TrackD.productPoint x y) = x := by
    intro x y
    have h := TrackD.productLinearEquiv.left_inv (x, y)
    exact congrArg Prod.fst h
  have hright : ∀ x y : Point d,
      TrackD.productRight (TrackD.productPoint x y) = y := by
    intro x y
    have h := TrackD.productLinearEquiv.left_inv (x, y)
    exact congrArg Prod.snd h
  have hinj : ∀ p : Point d, Function.Injective (TrackD.productPoint p) := by
    intro p v v' h
    have h2 := congrArg TrackD.productRight h
    rwa [hright, hright] at h2
  have hdisj : (↑S : Set (Point d)).PairwiseDisjoint
      (fun p => (T p).image (TrackD.productPoint p)) := by
    intro p hp p' hp' hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    rintro z hz hz'
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v', _, heq⟩ := Finset.mem_image.mp hz'
    have hpeq : p' = p := by
      have h1 := congrArg TrackD.productLeft heq
      rwa [hleft, hleft] at h1
    exact hne hpeq.symm
  rw [Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.card_image_of_injective _ (hinj p)
theorem common_radial_slice_geometry {d k : ℕ} (i₀ : Fin d)
    (Y : AffineVariety d) (hY : Y.IsIrreducible) (p : Point d)
    (hchart : ∃ y ∈ Y, (y - p) i₀ ≠ 0) (himage : (radialImage p Y).dimension = k) :
    (TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)).IsIrreducible ∧
    (TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)).dimension = k ∧
    (TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)).degree =
      (radialImage p Y).degree := by
  have hne : ∃ x ∈ Y.points, x ≠ p := by
    obtain ⟨y, hy, hi⟩ := hchart
    refine ⟨y, hy, ?_⟩
    intro heq
    subst heq
    simp at hi
  have hZ : (radialImage p Y).IsIrreducible :=
    radialImage_irreducible p Y hY hne
  have hℓnot : MvPolynomial.X i₀ ∉ (radialImage p Y).ideal :=
    common_radial_chart_coordinate_not_mem Y i₀ p hchart
  have hℓ : (MvPolynomial.X i₀ : Poly d).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ i₀
  refine ⟨TrackA.linearSlice_irreducible _ hZ _ hℓ hℓnot,
    (TrackA.linearSlice_dimension _ hZ _ hℓ hℓnot).trans himage,
    TrackA.linearSlice_degree _ hZ _ hℓ hℓnot⟩
theorem common_principal_open_of_general {d : ℕ} (V : AffineVariety d)
    (Q : Point d → Prop) (hQ : TrackD.ForGeneralPoint V Q) :
    ∃ g : Poly d, g ∉ V.ideal ∧
      ∀ p ∈ V, MvPolynomial.eval p g ≠ 0 → Q p := by
  obtain ⟨g, ⟨x, hx, hne⟩, hQ⟩ := hQ
  refine ⟨g, ?_, hQ⟩
  intro hmem
  exact hne ((TrackD.mem_ideal_iff_eval_zero V g).mp hmem x hx)
theorem common_good_source_section {d k : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hk : 1 ≤ k) (hXd : X.dimension = k) (hYd : Y.dimension = k)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (htrans : TrackD.ForGeneralPair X Y (fun p y => y - p ∉ Y.tangentSpace y))
    (Q : Point d → Prop) (hQ : TrackD.ForGeneralPoint X Q) :
    ∃ (φ : AffineProjection d k) (s : Point k) (S : Finset (Point d)),
      Function.Surjective φ.linear ∧ TrackA.FiniteAffineProjection φ X ∧
      (S.card : ℚ) = X.degree ∧
      (∀ p, p ∈ S ↔ p ∈ X ∧ φ.apply p = s) ∧
      ∀ p ∈ S, Q p ∧ commonSectionSourceCondition i₀ X Y φ s p := by
  classical
  have hkd : k ≤ d := by
    have hle := TrackA.pooling_dimension_le_ambient X hX
    omega
  have hPure : AffineFamily.IsPure ({X} : AffineFamily.Family d) k := by
    intro V hV
    have hVX : V = X := Finset.mem_singleton.mp hV
    subst hVX
    exact ⟨hX, hXd⟩
  obtain ⟨φ, hsurj, hnorm⟩ := TrackA.poly_hilbert_normalization ({X} : AffineFamily.Family d) k hkd hPure
  have hmem : X ∈ ({X} : AffineFamily.Family d) := Finset.mem_singleton_self X
  obtain ⟨hfinite, r, hrdeg, hr⟩ := hnorm X hmem
  have hInjGen : TrackD.ForGeneralPoint X
      (fun x => Function.Injective (φ.linear.domRestrict (X.tangentSpace x))) :=
    common_normalization_general_tangent_injective X hX hXd φ hfinite
  have hTanGen : TrackD.ForGeneralPoint X
      (fun p => TrackD.ForGeneralPoint Y (fun y => commonTangentPair i₀ X Y p y)) :=
    common_product_general_tangent_opens i₀ X Y hX hY hchart
  have hRad0 : TrackD.ForGeneralPoint X
      (fun x => (radialImage x Y).dimension = Y.dimension) :=
    common_product_general_radial_dimension i₀ X Y hX hY hchart htrans
  have hRad : TrackD.ForGeneralPoint X
      (fun x => (radialImage x Y).dimension = k) :=
    hRad0.mono (fun x _ hx => hx.trans hYd)
  have h12 : TrackD.ForGeneralPoint X (fun x => Q x ∧
      Function.Injective (φ.linear.domRestrict (X.tangentSpace x))) :=
    TrackD.ForGeneralPoint.and hX hQ hInjGen
  have h123 : TrackD.ForGeneralPoint X (fun x => (Q x ∧
      Function.Injective (φ.linear.domRestrict (X.tangentSpace x))) ∧
      (radialImage x Y).dimension = k) :=
    TrackD.ForGeneralPoint.and hX h12 hRad
  have hAll : TrackD.ForGeneralPoint X (fun x => ((Q x ∧
      Function.Injective (φ.linear.domRestrict (X.tangentSpace x))) ∧
      (radialImage x Y).dimension = k) ∧
      TrackD.ForGeneralPoint Y (fun y => commonTangentPair i₀ X Y x y)) :=
    TrackD.ForGeneralPoint.and hX h123 hTanGen
  obtain ⟨g, hgNotMem, hgImp⟩ := common_principal_open_of_general X _ hAll
  obtain ⟨t, _, S, hcard, hfib, hgOpen⟩ :=
    common_normalization_section_in_open X hX hXd φ hsurj hfinite r hr hrdeg g hgNotMem
  refine ⟨φ, t, S, hsurj, hfinite, hcard, hfib, ?_⟩
  intro p hpS
  have hfibP : p ∈ X ∧ φ.apply p = t := (hfib p).mp hpS
  have hne : MvPolynomial.eval p g ≠ 0 := hgOpen p hpS
  have hcomb := hgImp p hfibP.1 hne
  obtain ⟨⟨⟨hQp, hInjp⟩, hDimp⟩, hTanp⟩ := hcomb
  have hchartp : ∃ y ∈ Y, (y - p) i₀ ≠ 0 := by
    obtain ⟨y, hy, hpair⟩ := hTanp.exists
    exact ⟨y, hy, hpair.1⟩
  refine ⟨hQp, hfibP.1, hfibP.2, hInjp, hchartp, hDimp, hTanp⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonCountedIsolation
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_counted_label_isolated {d k : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hZ : (commonProductImage i₀ X Y).IsIrreducible)
    (φ ψ : AffineProjection d k) (E : Fin (2 * k) → Poly (d + d))
    (hlin : ∀ i, (E i).totalDegree ≤ 1) (p v : Point d) (hp : p ∈ X)
    (hlift : ∃ y ∈ Y, commonTangentPair i₀ X Y p y ∧
      TrackD.dirChart (LinearMap.proj i₀) (y - p) = v)
    (hsource : Function.Injective (φ.linear.domRestrict (X.tangentSpace p)))
    (hdirection : Function.Injective (ψ.linear.domRestrict
      ((TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)).tangentSpace v)))
    (hzero : ∀ i, MvPolynomial.eval (TrackD.productPoint p v) (E i) = 0)
    (hkernel : LinearMap.ker (LinearMap.pi (fun i => differential (E i)
      (TrackD.productPoint p v))) = LinearMap.ker (commonBlockLinearMap φ.linear ψ.linear)) :
    pointIdeal (TrackD.productPoint p v) ∈
      ((commonProductImage i₀ X Y).ideal ⊔ Ideal.span (Set.range E)).minimalPrimes := by
  obtain ⟨y, hy, hpair, hdir⟩ := hlift
  subst v
  have hz : TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p)) ∈
      commonProductImage i₀ X Y := common_product_label_mem i₀ X Y p y hp hy hpair.1
  have hblock := common_label_block_tangent_injective (d := d) (k := k)
    i₀ X Y p y hp hy hpair φ.linear ψ.linear hsource hdirection
  have hinj : Function.Injective ((LinearMap.pi (fun i => differential (E i)
      (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))))).domRestrict
        ((commonProductImage i₀ X Y).tangentSpace
          (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))))) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hmem : w.val ∈ LinearMap.ker (LinearMap.pi (fun i => differential (E i)
        (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))))) := hw
    have hb := (SetLike.ext_iff.mp hkernel w.val).mp hmem
    apply hblock
    simpa only [LinearMap.domRestrict_apply, map_zero, LinearMap.mem_ker] using hb
  exact Request.common_linear_section_isolated (commonProductImage i₀ X Y) hZ E hlin
    (TrackD.productPoint p (TrackD.dirChart (LinearMap.proj i₀) (y - p))) hz hzero hinj
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonSectionCounts
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_fixed_source_mixed_section_bound {d k : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hY : Y.IsIrreducible) (hkd : k ≤ d)
    (hZ : (commonProductImage i₀ X Y).IsIrreducible)
    (hZd : (commonProductImage i₀ X Y).dimension = 2 * k)
    (φ : AffineProjection d k) (s : Point k) (S : Finset (Point d))
    (hsource : ∀ p ∈ S, commonSectionSourceCondition i₀ X Y φ s p) :
    (∑ p ∈ S, (radialImage p Y).degree) ≤ (commonProductImage i₀ X Y).degree := by
  let R (p : Point d) := TrackA.projectiveLinearSlice (radialImage p Y) (MvPolynomial.X i₀)
  have hR (p : Point d) (hp : p ∈ S) : (R p).IsIrreducible ∧
      (R p).dimension = k ∧ (R p).degree = (radialImage p Y).degree := by
    rcases hsource p hp with ⟨_, _, _, hchart, hdim, _⟩
    exact common_radial_slice_geometry i₀ Y hY p hchart hdim
  let F : AffineFamily.Family d := S.image R
  have hF : AffineFamily.IsPure F k := by
    intro V hV
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨(hR p hp).1, (hR p hp).2.1⟩
  obtain ⟨ψ, hψ, hnorm⟩ := TrackA.poly_hilbert_normalization F k hkd hF
  have hnormR (p : Point d) (hp : p ∈ S) : TrackA.FiniteAffineProjection ψ (R p) ∧ ∃ r : ℕ,
      (r : ℚ) = (R p).degree ∧ ψ.GenericallyFiniteOfDegree (R p) r :=
    hnorm (R p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hopen (p : ↥S) : ∃ g : Poly d, g ∉ (R p.val).ideal ∧
      ∀ v ∈ R p.val, MvPolynomial.eval v g ≠ 0 →
        Function.Injective (ψ.linear.domRestrict ((R p.val).tangentSpace v)) ∧
          ∃ y ∈ Y, commonTangentPair i₀ X Y p.val y ∧
            TrackD.dirChart (LinearMap.proj i₀) (y - p.val) = v := by
    rcases hsource p.val p.property with ⟨_, _, _, hchart, _, htarget⟩
    obtain ⟨a, ha, hgood⟩ := common_principal_open_of_general Y
      (fun y => commonTangentPair i₀ X Y p.val y) htarget
    obtain ⟨b, hb, hlift⟩ := common_radial_slice_lifts_target_open i₀ Y hY p.val hchart a ha
    have hbgen : TrackD.ForGeneralPoint (R p.val) (fun v => MvPolynomial.eval v b ≠ 0) := by
      exact ⟨b, GenericFiber.exists_point_of_not_mem (R p.val) b hb, fun v hv h => h⟩
    have hinj := common_normalization_general_tangent_injective (R p.val)
      (hR p.val p.property).1 (hR p.val p.property).2.1 ψ (hnormR p.val p.property).1
    obtain ⟨g, hg, hall⟩ := common_principal_open_of_general (R p.val) _
      (hinj.and (hR p.val p.property).1 hbgen)
    refine ⟨g, hg, ?_⟩
    intro v hv hgv
    have hh := hall v hv hgv
    obtain ⟨y, hy, _, hya, hdir⟩ := hlift v hv hh.2
    exact ⟨hh.1, y, hy, hgood y hy hya, hdir⟩
  choose g hg hgood using hopen
  let a : Point d → Poly d := fun p => if hp : p ∈ S then g ⟨p, hp⟩ else 1
  have haproper (p : Point d) (hp : p ∈ S) : a p ∉ (R p).ideal := by
    simpa only [a, dif_pos hp] using hg ⟨p, hp⟩
  have hgoodfull (p : Point d) (hp : p ∈ S) (v : Point d) (hv : v ∈ R p)
      (hva : MvPolynomial.eval v (a p) ≠ 0) :
      Function.Injective (ψ.linear.domRestrict ((R p).tangentSpace v)) ∧
        ∃ y ∈ Y, commonTangentPair i₀ X Y p y ∧
          TrackD.dirChart (LinearMap.proj i₀) (y - p) = v := by
    apply hgood ⟨p, hp⟩ v hv
    simpa only [a, dif_pos hp] using hva
  obtain ⟨t, T, hT⟩ := common_simultaneous_normalization_sections_in_open S R
    (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩) ψ hnormR a haproper
  obtain ⟨E, hlin, heval, hkernel⟩ := common_block_affine_equations φ ψ s t
  let W : Finset (Point (d + d)) := S.biUnion (fun p => (T p).image (TrackD.productPoint p))
  have hisolated : ∀ z ∈ W, pointIdeal z ∈
      ((commonProductImage i₀ X Y).ideal ⊔ Ideal.span (Set.range E)).minimalPrimes := by
    intro z hz
    obtain ⟨p, hp, hzimage⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hzimage
    have hvR := ((hT p hp).2.1 v).mp hv
    rcases hsource p hp with ⟨hpX, hφp, hinj, _, _, _⟩
    have hh := hgoodfull p hp v hvR.1 ((hT p hp).2.2 v hv)
    apply common_counted_label_isolated i₀ X Y hZ φ ψ E hlin p v hpX hh.2 hinj hh.1
      ((heval p v).2 ⟨hφp, hvR.2⟩) (hkernel (TrackD.productPoint p v))
  have hbound : (W.card : ℚ) ≤ (commonProductImage i₀ X Y).degree := by
    have h := TrackA.relative_irreducible_point_bound (commonProductImage i₀ X Y) hZ hZd
      (Set.range E) 1 (by norm_num) (by rintro f ⟨i, rfl⟩; exact hlin i) W hisolated
    simpa only [Nat.cast_one, one_pow, mul_one] using h
  have hsum : (W.card : ℚ) = ∑ p ∈ S, (radialImage p Y).degree := by
    dsimp only [W]
    rw [common_label_union_card, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact ((hT p hp).1).trans (hR p hp).2.2
  exact hsum ▸ hbound
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageSections
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_image_mixed_section_bound {d k : ℕ} (i₀ : Fin d)
    (X Y : AffineVariety d) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hk : 1 ≤ k) (hXd : X.dimension = k) (hYd : Y.dimension = k)
    (hchart : ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (htrans : TrackD.ForGeneralPair X Y (fun p y => y - p ∉ Y.tangentSpace y))
    (Q : Point d → Prop) (hQ : TrackD.ForGeneralPoint X Q) :
    ∃ S : Finset (Point d), (S.card : ℚ) = X.degree ∧
      (∀ p ∈ S, p ∈ X ∧ Q p ∧ (∃ y ∈ Y, (y - p) i₀ ≠ 0) ∧
        (radialImage p Y).dimension = k) ∧
      (∑ p ∈ S, (radialImage p Y).degree) ≤ (commonProductImage i₀ X Y).degree := by
  obtain ⟨φ, s, S, _, _, hcard, _, hall⟩ := common_good_source_section i₀ X Y hX hY
    hk hXd hYd hchart htrans Q hQ
  obtain ⟨hZ, hZd₀⟩ := common_product_image_geometry i₀ X Y hX hY hchart htrans
  have hZd : (commonProductImage i₀ X Y).dimension = 2 * k := by
    rw [hZd₀, hXd, hYd]
    omega
  have hkd : k ≤ d := by
    simpa only [hXd] using TrackD.dimension_le_ambient X hX
  refine ⟨S, hcard, ?_, ?_⟩
  · intro p hp
    rcases hall p hp with ⟨hQp, hpX, _, _, hchartp, hdim, _⟩
    exact ⟨hpX, hQp, hchartp, hdim⟩
  · exact common_fixed_source_mixed_section_bound i₀ X Y hY hkd hZ hZd φ s S
      (fun p hp => (hall p hp).2)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageGroupInputs
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_image_group_degree_partition {d : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (F : AffineFamily.Family d)
    (J : AffineFamily.Family (d + d)) :
    (∑ Y ∈ F.filter (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ)) =
      ∑ Z ∈ (F.image (commonProductImage i₀ X)).filter (fun Z => Z ∈ J),
        ∑ Y ∈ F.filter (fun Y => commonProductImage i₀ X Y = Z),
          (Y.degree : ℝ) := by
  classical
  have hmaps : ∀ Y ∈ F.filter (fun Y => commonProductImage i₀ X Y ∈ J),
      commonProductImage i₀ X Y ∈
        (F.image (commonProductImage i₀ X)).filter (fun Z => Z ∈ J) := by
    intro Y hY
    rw [Finset.mem_filter] at hY ⊢
    constructor
    · exact Finset.mem_image.mpr ⟨Y, hY.1, rfl⟩
    · exact hY.2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun Y => (Y.degree : ℝ))
  symm
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro Z hZ
  have hZJ : Z ∈ J := (Finset.mem_filter.mp hZ).2
  apply Finset.sum_congr _ (fun Y _ => rfl)
  ext Y
  simp only [Finset.mem_filter]
  constructor
  · intro hY
    rcases hY with ⟨hYF, hYZ⟩
    refine ⟨⟨hYF, ?_⟩, hYZ⟩
    rw [hYZ]
    exact hZJ
  · intro hY
    rcases hY with ⟨⟨hYF, _⟩, hYZ⟩
    exact ⟨hYF, hYZ⟩
theorem common_source_image_families_disjoint {d : ℕ} (i₀ : Fin d)
    (A : AffineFamily.Family d) (F : AffineVariety d → AffineFamily.Family d)
    (hA : ∀ X ∈ A, X.IsIrreducible)
    (hchart : ∀ X ∈ A, ∀ Y ∈ F X, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0) :
    ∀ X ∈ A, ∀ X' ∈ A, X ≠ X' →
      Disjoint ((F X).image (commonProductImage i₀ X))
        ((F X').image (commonProductImage i₀ X')) := by
  classical
  intro X hX X' hX' hne
  rw [Finset.disjoint_left]
  intro Z hZ hZ'
  obtain ⟨Y, hYF, hYZ⟩ := Finset.mem_image.mp hZ
  obtain ⟨Y', hY'F, hYZ'⟩ := Finset.mem_image.mp hZ'
  have himage : commonProductImage i₀ X Y = commonProductImage i₀ X' Y' := by
    rw [hYZ, hYZ']
  have hXeq := common_product_source_eq_of_image_eq i₀ X Y X' Y'
    (hA X hX) (hA X' hX') (hchart X hX Y hYF) (hchart X' hX' Y' hY'F) himage
  exact hne hXeq
theorem common_source_image_degree_partition {d : ℕ} (i₀ : Fin d)
    (A : AffineFamily.Family d) (F : AffineVariety d → AffineFamily.Family d)
    (J : AffineFamily.Family (d + d))
    (hdisjoint : ∀ X ∈ A, ∀ X' ∈ A, X ≠ X' →
      Disjoint ((F X).image (commonProductImage i₀ X))
        ((F X').image (commonProductImage i₀ X'))) :
    (∑ X ∈ A, ∑ Z ∈ ((F X).image (commonProductImage i₀ X)).filter
      (fun Z => Z ∈ J), (Z.degree : ℝ)) =
        ∑ Z ∈ (A.biUnion (fun X => (F X).image (commonProductImage i₀ X))).filter
          (fun Z => Z ∈ J), (Z.degree : ℝ) := by
  classical
  have hU : (A.biUnion (fun X => (F X).image (commonProductImage i₀ X))).filter
        (fun Z => Z ∈ J) =
      A.biUnion (fun X => ((F X).image (commonProductImage i₀ X)).filter
        (fun Z => Z ∈ J)) := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro hZ
      rcases hZ with ⟨⟨X, hXA, hZX⟩, hZJ⟩
      exact ⟨X, hXA, hZX, hZJ⟩
    · intro hZ
      obtain ⟨X, hXA, hZX, hZJ⟩ := hZ
      exact ⟨⟨X, hXA, hZX⟩, hZJ⟩
  rw [hU]
  have hdisj : Set.PairwiseDisjoint (↑A : Set (AffineVariety d)) (fun X =>
      ((F X).image (commonProductImage i₀ X)).filter (fun Z => Z ∈ J)) := by
    intro X hXA X' hX'A hne
    have hX : X ∈ A := Finset.mem_coe.mp hXA
    have hX' : X' ∈ A := Finset.mem_coe.mp hX'A
    exact Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (hdisjoint X hX X' hX' hne)
  rw [Finset.sum_biUnion hdisj]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageGroups
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_original_image_group_degree_bound {d k : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (hXd : X.dimension = k)
    (F L : AffineFamily.Family d) (hFL : F ⊆ L)
    (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k) (R : ℝ)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hdepth : ∀ Y ∈ F, TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots L x y).Finite ∧
        ((TrackD.movingRoots L x y).ncard : ℝ) ≤ R))
    (Y₀ : AffineVariety d) (hY₀ : Y₀ ∈ F) :
    (X.degree : ℝ) *
      (∑ Y ∈ F.filter (fun Y => commonProductImage i₀ X Y =
        commonProductImage i₀ X Y₀), (Y.degree : ℝ)) ≤
      2 * R * ((commonProductImage i₀ X Y₀).degree : ℝ) := by
  have hbudgets := common_original_list_projection_budgets i₀ X hX hXd
    F L hFL hk hF R hchart hdepth
  have htrans : TrackD.ForGeneralPair X Y₀
      (fun p y => y - p ∉ Y₀.tangentSpace y) :=
    (hdepth Y₀ hY₀).mono (fun p hp y hy hh => hh.2.1)
  obtain ⟨S, hcard, hS, hsection⟩ := common_image_mixed_section_bound i₀ X Y₀
    hX (hF Y₀ hY₀).1 hk hXd (hF Y₀ hY₀).2 (hchart Y₀ hY₀)
    htrans _ hbudgets
  obtain ⟨x, hx, y, hy, _, _, _, hcount⟩ := (hdepth Y₀ hY₀).exists
  have hR : 0 ≤ R := (Nat.cast_nonneg (TrackD.movingRoots L x y).ncard).trans hcount
  refine mixed_fiber_degree_bound X (commonProductImage i₀ X Y₀) S
    (F.filter (fun Y => commonProductImage i₀ X Y = commonProductImage i₀ X Y₀))
    (fun p => ((radialImage p Y₀).degree : ℝ)) TrackA.radialMapDegree R hR
    ?_ ?_ ?_ ?_ ?_
  · exact_mod_cast hcard
  · intro p hp
    have hdeg := ((hS p hp).2.1.1 Y₀ hY₀).2.2.2.1
    exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1) hdeg)
  · intro p hp Y hY
    rcases Finset.mem_filter.mp hY with ⟨hYF, himage⟩
    have hQ := (hS p hp).2.1
    have heq := hQ.2.1 Y hYF Y₀ hY₀ himage
    simpa only [heq] using (hQ.1 Y hYF).2.2.2.2.2
  · intro p hp
    exact_mod_cast (hS p hp).2.1.2.2 Y₀ hY₀
  · exact_mod_cast hsection
theorem common_original_image_subfamily_degree_bound {d k : ℕ} (i₀ : Fin d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (hXd : X.dimension = k)
    (F L : AffineFamily.Family d) (hFL : F ⊆ L)
    (hk : 1 ≤ k) (hF : AffineFamily.IsPure F k) (R : ℝ)
    (hchart : ∀ Y ∈ F, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hdepth : ∀ Y ∈ F, TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots L x y).Finite ∧
        ((TrackD.movingRoots L x y).ncard : ℝ) ≤ R))
    (J : AffineFamily.Family (d + d)) :
    (X.degree : ℝ) *
      (∑ Y ∈ F.filter (fun Y => commonProductImage i₀ X Y ∈ J),
        (Y.degree : ℝ)) ≤
      2 * R * (∑ Z ∈ (F.image (commonProductImage i₀ X)).filter
        (fun Z => Z ∈ J), (Z.degree : ℝ)) := by
  rw [common_image_group_degree_partition i₀ X F J, Finset.mul_sum]
  calc
    _ ≤ ∑ Z ∈ (F.image (commonProductImage i₀ X)).filter (fun Z => Z ∈ J),
        2 * R * (Z.degree : ℝ) := by
      apply Finset.sum_le_sum
      intro Z hZ
      obtain ⟨Y₀, hY₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hZ).1
      exact common_original_image_group_degree_bound i₀ X hX hXd F L hFL
        hk hF R hchart hdepth Y₀ hY₀
    _ = _ := by rw [Finset.mul_sum]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImagePooling
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
theorem common_original_image_family_degree_bound {d k : ℕ} (i₀ : Fin d)
    (A : AffineFamily.Family d) (hA : AffineFamily.IsPure A k)
    (F L : AffineVariety d → AffineFamily.Family d)
    (hFL : ∀ X ∈ A, F X ⊆ L X) (hk : 1 ≤ k)
    (hF : ∀ X ∈ A, AffineFamily.IsPure (F X) k) (R : ℝ)
    (hchart : ∀ X ∈ A, ∀ Y ∈ F X, ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
    (hdepth : ∀ X ∈ A, ∀ Y ∈ F X, TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots (L X) x y).Finite ∧
        ((TrackD.movingRoots (L X) x y).ncard : ℝ) ≤ R))
    (J : AffineFamily.Family (d + d)) :
    (∑ X ∈ A, (X.degree : ℝ) *
      (∑ Y ∈ (F X).filter (fun Y => commonProductImage i₀ X Y ∈ J),
        (Y.degree : ℝ))) ≤
      2 * R * (∑ Z ∈ (A.biUnion
        (fun X => (F X).image (commonProductImage i₀ X))).filter
          (fun Z => Z ∈ J), (Z.degree : ℝ)) := by
  have hdisjoint := common_source_image_families_disjoint i₀ A F
    (fun X hX => (hA X hX).1) hchart
  calc
    _ ≤ ∑ X ∈ A, 2 * R *
        (∑ Z ∈ ((F X).image (commonProductImage i₀ X)).filter
          (fun Z => Z ∈ J), (Z.degree : ℝ)) := by
      apply Finset.sum_le_sum
      intro X hX
      exact common_original_image_subfamily_degree_bound i₀ X (hA X hX).1
        (hA X hX).2 (F X) (L X) (hFL X hX) hk (hF X hX) R
        (hchart X hX) (hdepth X hX) J
    _ = 2 * R * (∑ X ∈ A, ∑ Z ∈ ((F X).image (commonProductImage i₀ X)).filter
        (fun Z => Z ∈ J), (Z.degree : ℝ)) := by rw [Finset.mul_sum]
    _ = _ := by rw [common_source_image_degree_partition i₀ A F J hdisjoint]
end
end DistinctDistances.SparseCones
end
