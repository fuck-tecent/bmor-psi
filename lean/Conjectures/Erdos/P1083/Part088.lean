import Mathlib
import Conjectures.Erdos.P1083.Part086

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.MDGeoAux
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
namespace TripleGeneric
variable {d : ℕ}
theorem further_root_absent
    (p : Point 3) (Y₁ Y₂ Y₃ Y Z : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃)
    (hY₁ : IsCurve Y₁) (hY : IsCurve Y) (hZ : IsCurve Z)
    (hnl₁ : ¬ IsLine Y₁) (hnlY : ¬ IsLine Y)
    (hYm : Y ∈ ({Y₂, Y₃} : Finset _)) :
    ForGeneralPair Y₁ Y (fun v y =>
      ¬ ∃ z ∈ Z, z ≠ v ∧ z ≠ y ∧ ∃ c : ℂ, z-v = c • (y-v)) := by
  obtain h | h := ConstructibleSecants.generic_further_root_dichotomy Y₁ Y Z hY₁.1 hY.1
  · exact (curveTripleValid_not_generic_further_root p Y₁ Y₂ Y₃ Y Z hv
      hY₁ hY hZ hnl₁ hnlY hYm h).elim
  · exact h
theorem general_point_ne (p : Point d) (Y : AffineVariety d) (hY : IsCurve Y) :
    ForGeneralPoint Y (fun y => y ≠ p) := by
  obtain ⟨y, hy, hyp⟩ := GeoRadial.curve_point_off p Y hY
  obtain ⟨i, hi⟩ := GeoRadial.exists_coord (y-p) (sub_ne_zero.mpr hyp)
  refine ⟨MvPolynomial.X i - MvPolynomial.C (p i), ⟨y, hy, ?_⟩, ?_⟩
  · simpa using hi
  · intro x hx hn he
    subst x
    simpa using hn
theorem general_avoid_curve (X Y : AffineVariety d) (hX : IsCurve X) (hY : IsCurve Y)
    (hne : X ≠ Y) : ForGeneralPoint X (fun x => x ∉ Y.points) := by
  have hnot : ¬ X.points ⊆ Y.points := by
    intro hsub
    exact hne (GeoRadial.curve_eq_of_subset X Y hY.1 hX.2 hY.2 hsub)
  obtain ⟨x, hx, hxy⟩ := Set.not_subset.mp hnot
  have hex : ∃ f ∈ Y.ideal, MvPolynomial.eval x f ≠ 0 := by
    by_contra! h
    exact hxy h
  obtain ⟨f, hf, hfx⟩ := hex
  exact ⟨f, ⟨x, hx, hfx⟩, fun y hy hn hyY => hn (hyY f hf)⟩
def radialPullback (p : Point d) (g : Poly d) : Poly d :=
  MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (p j)) g
@[simp] theorem eval_radialPullback (p x : Point d) (g : Poly d) :
    MvPolynomial.eval x (radialPullback p g) = MvPolynomial.eval (x-p) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [radialPullback]
  | add f g hf hg => simp_all [radialPullback]
  | mul_X f i hf => simp_all [radialPullback]
theorem radial_nonzero_open (p : Point d) (Y : AffineVariety d) (hY : IsCurve Y)
    (g : Poly d) (D : ℕ) (hg : g.IsHomogeneous D) (hnot : g ∉ (radialImage p Y).ideal) :
    ForGeneralPoint Y (fun y => ∃ hy : y ≠ p,
      MvPolynomial.aeval (radialProjection p y hy).rep g ≠ 0) := by
  have hex : ∃ y ∈ Y, MvPolynomial.eval (y-p) g ≠ 0 := by
    by_contra! h
    apply hnot
    rintro u ⟨hu, y, hy, hyp, heq⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u (y-p) hu
      (sub_ne_zero.mpr hyp)).mp heq.symm
    change MvPolynomial.eval u g = 0
    rw [← hc, Bridges.homogeneous_eval_smul g hg, h y hy, mul_zero]
  have hopen : ForGeneralPoint Y (fun y => MvPolynomial.eval (y-p) g ≠ 0) := by
    refine ⟨radialPullback p g, ?_, ?_⟩
    · simpa only [eval_radialPullback] using hex
    · intro y hy hn
      simpa only [eval_radialPullback] using hn
  apply (hopen.and hY.1 (general_point_ne p Y hY)).mono
  intro y hy h
  refine ⟨h.2, ?_⟩
  change MvPolynomial.eval (Projectivization.mk ℂ (y-p) (sub_ne_zero.mpr h.2)).rep g ≠ 0
  exact fun hz => h.1 ((Bridges.homogeneous_eval_zero_mk_iff g hg _ _).mp hz)
theorem radial_fiber_singleton (v : Point d) (Y : AffineVariety d)
    (y : Point d) (hy : y ∈ Y.points) (hyv : y ≠ v)
    (hroot : ¬ ∃ z ∈ Y, z ≠ v ∧ z ≠ y ∧ ∃ c : ℂ, z-v = c • (y-v)) :
    radialFiber v Y (radialProjection v y hyv) = {y} := by
  ext z
  constructor
  · rintro ⟨hz, hzv, hproj⟩
    apply Set.mem_singleton_iff.mpr
    by_contra hzy
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (z-v) (y-v)
      (sub_ne_zero.mpr hzv) (sub_ne_zero.mpr hyv)).mp hproj
    exact hroot ⟨z, hz, hzv, hzy, c, hc.symm⟩
  · rintro rfl
    exact ⟨hy, hyv, rfl⟩
theorem general_radial_fiber_singleton (v : Point d) (Y : AffineVariety d) (hY : IsCurve Y)
    (hroot : ForGeneralPoint Y (fun y =>
      ¬ ∃ z ∈ Y, z ≠ v ∧ z ≠ y ∧ ∃ c : ℂ, z-v = c • (y-v))) :
    ForGeneralPoint Y (fun y => ∃ hy : y ≠ v,
      radialFiber v Y (radialProjection v y hy) = {y}) := by
  apply (hroot.and hY.1 (general_point_ne v Y hY)).mono
  intro y hy h
  exact ⟨h.2, radial_fiber_singleton v Y y hy h.2 h.1⟩
theorem radialMapDegree_eq_one (v : Point d) (Y : AffineVariety d) (hY : IsCurve Y)
    (hdim : (radialImage v Y).dimension = 1)
    (hroot : ForGeneralPoint Y (fun y =>
      ¬ ∃ z ∈ Y, z ≠ v ∧ z ≠ y ∧ ∃ c : ℂ, z-v = c • (y-v))) :
    radialMapDegree v Y = 1 := by
  have hex : ∃ r, GenericallyFiniteRadialDegree v Y r :=
    ⟨_, TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 v hdim⟩
  have hdeg : GenericallyFiniteRadialDegree v Y (radialMapDegree v Y) := by
    simpa only [radialMapDegree, dif_pos hex] using Nat.find_spec hex
  obtain ⟨hr, g, D, hg, hnot, hfib⟩ := hdeg
  obtain ⟨y, hy, ⟨hyv, hsingle⟩, hyv', hnonzero⟩ :=
    ((general_radial_fiber_singleton v Y hY hroot).and hY.1
      (radial_nonzero_open v Y hY g D hg hnot)).exists
  have hcard := (hfib (radialProjection v y hyv)
    (GeoRadial.radial_mem v Y y hy hyv) hnonzero).2
  simpa only [hsingle, Set.ncard_singleton] using hcard.symm
theorem radial_images_ne (v : Point d) (Y Z : AffineVariety d)
    (hY : IsCurve Y) (hZ : IsCurve Z) (hne : Y ≠ Z)
    (hdim : (radialImage v Z).dimension = 1)
    (hroot : ForGeneralPoint Y (fun y =>
      ¬ ∃ z ∈ Z, z ≠ v ∧ z ≠ y ∧ ∃ c : ℂ, z-v = c • (y-v))) :
    radialImage v Y ≠ radialImage v Z := by
  intro heq
  obtain ⟨hr, g, D, hg, hnot, hfib⟩ :=
    TrackA.dep_radial_degree_exists Z hZ.1 1 (by norm_num) hZ.2 v hdim
  rw [← heq] at hnot
  obtain ⟨y, hy, ⟨hrooty, hyv, hnonzero⟩, hyZ⟩ :=
    ((hroot.and hY.1 (radial_nonzero_open v Y hY g D hg hnot)).and hY.1
      (general_avoid_curve Y Z hY hZ hne)).exists
  have hdir : radialProjection v y hyv ∈ (radialImage v Z).points := by
    rw [← heq]
    exact GeoRadial.radial_mem v Y y hy hyv
  obtain ⟨hfinite, hcard⟩ := hfib _ hdir hnonzero
  have hncard : 0 < (radialFiber v Z (radialProjection v y hyv)).ncard := by
    rw [hcard]
    exact hr
  obtain ⟨z, hz, hzv, hproj⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt hncard)
  have hzy : z ≠ y := by rintro rfl; exact hyZ hz
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (z-v) (y-v)
    (sub_ne_zero.mpr hzv) (sub_ne_zero.mpr hyv)).mp hproj
  exact hrooty ⟨z, hz, hzv, hzy, c, hc.symm⟩
def coneForms (p : Point 3) : Fin 3 → Poly (3+3) := fun i =>
  MvPolynomial.X (finSumFinEquiv (Sum.inr (0 : Fin 3))) *
    (MvPolynomial.X (finSumFinEquiv (Sum.inl i)) - MvPolynomial.C (p i))
theorem coneForms_point (p y u : Point 3) :
    rationalPoint (coneForms p) 1 (productPoint y u) = u 0 • (y-p) := by
  ext i
  simp [rationalPoint, coneForms, productPoint, pairPt]
theorem radial_cone_eq_image (p : Point 3) (Y : AffineVariety 3) (hY : IsCurve Y) :
    (radialImage p Y).affineCone = rationalImage
      (productVariety Y (Bridges.complexLine 0 (Pi.single (0 : Fin 3) 1))) (coneForms p) 1 := by
  let u : Point 3 := Pi.single (0 : Fin 3) 1
  have hu : u 0 ≠ 0 := by simp [u]
  let L := Bridges.complexLine 0 u
  let S := productVariety Y L
  have hline : L.points = {z | ∃ c : ℂ, z = c • u} := by
    simpa only [zero_add] using Bridges.complexLine_points (0 : Point 3) u 0 hu
  have hmem (c : ℂ) : c • u ∈ L := by
    change c • u ∈ L.points
    rw [hline]
    exact ⟨c, rfl⟩
  apply AffineVariety.ext
  apply le_antisymm
  · intro q hq
    rintro z ⟨w, hw, hg, rfl⟩
    have hparts : productLeft w ∈ Y ∧ productRight w ∈ L := by
      change w ∈ S.points at hw
      simpa only [S, productVariety_points, Set.mem_setOf_eq] using hw
    rw [← productPoint_left_right w, coneForms_point]
    let c := productRight w 0
    let y := productLeft w
    have hzero : (0 : Point 3) ∈ (radialImage p Y).affineCone.points :=
      GeoRadial.zero_mem_cone _ (GeoRadial.radial_nonempty p Y hY)
    by_cases hc : c = 0
    · simpa only [c, hc, zero_smul] using hzero q hq
    by_cases hyp : y = p
    · simpa only [y, hyp, sub_self, smul_zero] using hzero q hq
    have hz : c • (y-p) ∈ (radialImage p Y).affineCone.points := by
      apply (ProjectiveVariety.mem_points_mk_iff _ _ (smul_ne_zero hc (sub_ne_zero.mpr hyp))).mp
      have heq : Projectivization.mk ℂ (c • (y-p)) (smul_ne_zero hc (sub_ne_zero.mpr hyp)) =
          radialProjection p y hyp :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, rfl⟩
      rw [heq]
      exact GeoRadial.radial_mem p Y y hparts.1 hyp
    exact hz q hq
  · intro q hq
    rintro z ⟨hz, y, hy, hyp, heq⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ z (y-p) hz
      (sub_ne_zero.mpr hyp)).mp heq.symm
    have hw : productPoint y (c • u) ∈ S :=
      AffineVariety.subset_closure _ ⟨y, hy, c • u, hmem c, rfl⟩
    have he : rationalPoint (coneForms p) 1 (productPoint y (c • u)) = z := by
      rw [coneForms_point]
      simpa [u] using hc
    exact hq z ⟨productPoint y (c • u), hw, by simp, he⟩
theorem radial_curve_image_dimension (p : Point 3) (Y : AffineVariety 3)
    (hY : IsCurve Y) (hnl : ¬ IsLine Y) : (radialImage p Y).dimension = 1 := by
  let u : Point 3 := Pi.single (0 : Fin 3) 1
  let L := Bridges.complexLine 0 u
  let S := productVariety Y L
  have hL : L.IsIrreducible := Bridges.complexLine_irreducible _ _
  have hS := productVariety_irreducible Y L hY.1 hL
  have hnot : (1 : Poly (3+3)) ∉ S.ideal := by
    intro h
    exact hS.ne_top (S.ideal.eq_top_of_isUnit_mem h isUnit_one)
  have hdim := rational_image_dimension_le_of_generic_rank S hS (coneForms p) 1
    (request_rational_image_generic_tangent S hS (coneForms p) 1 hnot).2
  have hLdim : L.dimension = 1 := Bridges.complexLine_dimension 0 u 0 (by simp [u])
  rw [product_dimension Y L hY.1 hL, hY.2, hLdim] at hdim
  rw [← radial_cone_eq_image p Y hY,
    (radialImage p Y).dimension_cone (GeoRadial.radial_nonempty p Y hY)] at hdim
  have hn := GeoRadial.radial_dimension_ne_zero p Y hY hnl
  omega
theorem radial_curve_image_degree_le (p : Point 3) (Y : AffineVariety 3)
    (hY : IsCurve Y) (hnl : ¬ IsLine Y) : (radialImage p Y).degree ≤ Y.degree := by
  have hdim := radial_curve_image_dimension p Y hY hnl
  have hdeg := TrackA.dep_radial_degree_exists Y hY.1 1 (by norm_num) hY.2 p hdim
  have heq := TrackA.poly_projection_radial Y hY.1 1 (by norm_num) hY.2 p hdim _ hdeg
  have hmult : 0 ≤ Y.multiplicity p := by
    by_cases hp : p ∈ Y
    · exact (Y.multiplicity_pos p hp).le
    · rw [Y.multiplicity_eq_zero_off p hp]
  have hpos := (projective_irreducible_degree_pos (radialImage p Y)
    (radialImage_irreducible p Y hY.1 (GeoRadial.curve_point_off p Y hY))).le
  have hr : (1 : ℚ) ≤ TrackA.radialMapDegree p Y := by exact_mod_cast hdeg.1
  nlinarith
theorem generic_fiber_on_equal_image (p : Point d) (X Y : AffineVariety d)
    (hX : IsCurve X) (heq : radialImage p X = radialImage p Y) (r : ℕ)
    (hdeg : GenericallyFiniteRadialDegree p Y r) :
    ForGeneralPoint X (fun v => ∃ hv : v ≠ p,
      (radialFiber p Y (radialProjection p v hv)).Finite ∧
      (radialFiber p Y (radialProjection p v hv)).ncard = r) := by
  obtain ⟨hr, g, D, hg, hnot, hfib⟩ := hdeg
  rw [← heq] at hnot
  apply (radial_nonzero_open p X hX g D hg hnot).mono
  intro v hv h
  obtain ⟨hvp, hn⟩ := h
  have hdir : radialProjection p v hvp ∈ (radialImage p Y).points := by
    rw [← heq]
    exact GeoRadial.radial_mem p X v hv hvp
  exact ⟨hvp, hfib _ hdir hn⟩
theorem generic_residual_fiber_on_equal_image (p : Point d) (X Y : AffineVariety d)
    (hX : IsCurve X) (hY : IsCurve Y) (heq : radialImage p X = radialImage p Y) (r : ℕ)
    (hdeg : GenericallyFiniteRadialDegree p Y r) :
    ForGeneralPoint X (fun v => ∃ hv : v ≠ p,
      (radialFiber p Y (radialProjection p v hv)).Finite ∧
      (radialFiber p Y (radialProjection p v hv)).ncard = r ∧
      (radialFiber p Y (radialProjection p v hv) \ {v}).ncard =
        r - (if X = Y then 1 else 0)) := by
  have hgen := generic_fiber_on_equal_image p X Y hX heq r hdeg
  by_cases hsame : X = Y
  · apply hgen.mono
    intro v hv h
    obtain ⟨hvp, hfinite, hcard⟩ := h
    have hmem : v ∈ radialFiber p Y (radialProjection p v hvp) :=
      ⟨hsame ▸ hv, hvp, rfl⟩
    exact ⟨hvp, hfinite, hcard, by rw [Set.ncard_sdiff_singleton_of_mem hmem, hcard, if_pos hsame]⟩
  · apply (hgen.and hX.1 (general_avoid_curve X Y hX hY hsame)).mono
    intro v hv h
    obtain ⟨⟨hvp, hfinite, hcard⟩, hvY⟩ := h
    have hd : radialFiber p Y (radialProjection p v hvp) \ {v} =
        radialFiber p Y (radialProjection p v hvp) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hy he
      subst y
      exact hvY hy.1
    exact ⟨hvp, hfinite, hcard, by rw [hd, hcard, if_neg hsame, Nat.sub_zero]⟩
theorem general_radial_fiber_all (p : Point d) (X Y : AffineVariety d)
    (hX : IsCurve X) (hnlX : ¬ IsLine X) (hY : IsCurve Y)
    (Q : Point d → Prop) (hQ : ForGeneralPoint Y Q) :
    ForGeneralPoint X (fun v => ∀ hv : v ≠ p,
      ∀ y ∈ radialFiber p Y (radialProjection p v hv), Q y) := by
  obtain ⟨g, hg, hgeneral⟩ := hQ
  have hnot : g ∉ Y.ideal := by
    intro h
    obtain ⟨y, hy, hny⟩ := hg
    exact hny (hy g h)
  have hbad : {y : Point d | y ∈ Y ∧ ¬ Q y}.Finite := by
    apply (proper_curve_section Y hY g hnot).1.subset
    intro y hy
    have heval : MvPolynomial.eval y g = 0 := by
      by_contra hn
      exact hy.2 (hgeneral y hy.1 hn)
    rw [AffineVariety.cut, AffineVariety.points_ofIdeal]
    have hI : Y.ideal ⊔ Ideal.span {g} ≤ MvPolynomial.vanishingIdeal ℂ {y} := by
      apply sup_le
      · intro f hf z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact hy.1 f hf
      · apply Ideal.span_le.mpr
        intro f hf z hz
        have hf' : f = g := Set.mem_singleton_iff.mp hf
        subst f
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact heval
    exact fun f hf => hI hf y (Set.mem_singleton y)
  let A := hbad.toFinset.filter (fun y => y ≠ p)
  let F (a : Point d) : AffineSubspace ℂ (Point d) :=
    AffineSubspace.mk' p (ℂ ∙ (a-p))
  have hF (a : Point d) (ha : a ≠ p) : Module.finrank ℂ (F a).direction = 1 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (sub_ne_zero.mpr ha)
  have hgen := ForGeneralPoint.finset_all hX.1 (X.points_nonempty_of_isIrreducible hX.1)
    A (fun a v => v ∉ F a) (by
      intro a ha
      apply ForGeneralPoint.avoid_flat
      exact nonlinear_curve_not_contained_in_line X hX hnlX (F a)
        (hF a (Finset.mem_filter.mp ha).2))
  apply hgen.mono
  intro v hv havoid hvp y hy
  by_contra hyQ
  have ha : y ∈ A := Finset.mem_filter.mpr
    ⟨hbad.mem_toFinset.mpr ⟨hy.1, hyQ⟩, hy.2.choose⟩
  obtain ⟨hyp, heq⟩ := hy.2
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (v-p) (y-p)
    (sub_ne_zero.mpr hvp) (sub_ne_zero.mpr hyp)).mp heq.symm
  apply havoid y ha
  apply AffineSubspace.mem_mk'.mpr
  change v-p ∈ ℂ ∙ (y-p)
  rw [← hc]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
theorem general_smooth_point (Y : AffineVariety d) (hY : IsCurve Y) :
    ForGeneralPoint Y (fun y => Y.IsSmoothAt y) := by
  apply (general_tangent_finrank Y hY.1).mono
  intro y hy hdim
  exact ⟨hy, hdim.trans (Y.localDimension_eq_dimension y hY.1 hy).symm⟩
theorem general_original_fibers_smooth
    (X Y : AffineVariety d) (hX : IsCurve X) (hnlX : ¬ IsLine X) (hY : IsCurve Y)
    (Pc : Finset (Point d)) :
    ForGeneralPoint X (fun v => ∀ p ∈ Pc, ∀ hv : v ≠ p,
      ∀ y ∈ radialFiber p Y (radialProjection p v hv), Y.IsSmoothAt y) := by
  apply ForGeneralPoint.finset_all hX.1 (X.points_nonempty_of_isIrreducible hX.1) Pc
  intro p hp
  exact general_radial_fiber_all p X Y hX hnlX hY _ (general_smooth_point Y hY)
theorem general_projection_viewpoints
    (p : Point 3) (Y₁ Y₂ Y₃ : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃)
    (hY₁ : IsCurve Y₁) (hY₂ : IsCurve Y₂) (hY₃ : IsCurve Y₃)
    (hnl₁ : ¬ IsLine Y₁) (hnl₂ : ¬ IsLine Y₂) (hnl₃ : ¬ IsLine Y₃) :
    ForGeneralPoint Y₁ (fun v =>
      radialMapDegree v Y₂ = 1 ∧ radialMapDegree v Y₃ = 1 ∧
      (Y₂ ≠ Y₃ → radialImage v Y₂ ≠ radialImage v Y₃) ∧
      ForGeneralPoint Y₂ (fun y => ∃ hy : y ≠ v,
        radialFiber v Y₂ (radialProjection v y hy) = {y}) ∧
      ForGeneralPoint Y₃ (fun y => ∃ hy : y ≠ v,
        radialFiber v Y₃ (radialProjection v y hy) = {y})) := by
  have h₂ := (further_root_absent p Y₁ Y₂ Y₃ Y₂ Y₂ hv hY₁ hY₂ hY₂
    hnl₁ hnl₂ (by simp)).swap.fiber_right
  have h₃ := (further_root_absent p Y₁ Y₂ Y₃ Y₃ Y₃ hv hY₁ hY₃ hY₃
    hnl₁ hnl₃ (by simp)).swap.fiber_right
  have h₂₃ := (further_root_absent p Y₁ Y₂ Y₃ Y₂ Y₃ hv hY₁ hY₂ hY₃
    hnl₁ hnl₂ (by simp)).swap.fiber_right
  apply ((h₂.and hY₁.1 h₃).and hY₁.1 h₂₃).mono
  intro v hvY h
  refine ⟨radialMapDegree_eq_one v Y₂ hY₂ (radial_curve_image_dimension v Y₂ hY₂ hnl₂) h.1.1,
    radialMapDegree_eq_one v Y₃ hY₃ (radial_curve_image_dimension v Y₃ hY₃ hnl₃) h.1.2,
    ?_, general_radial_fiber_singleton v Y₂ hY₂ h.1.1,
    general_radial_fiber_singleton v Y₃ hY₃ h.1.2⟩
  intro hne
  exact radial_images_ne v Y₂ Y₃ hY₂ hY₃ hne
    (radial_curve_image_dimension v Y₃ hY₃ hnl₃) h.2
theorem general_valid_residual_fibers
    (Y₁ Y₂ Y₃ Y : AffineVariety 3) (hY₁ : IsCurve Y₁) (hY : IsCurve Y)
    (hYm : Y ∈ ({Y₂, Y₃} : Finset _))
    (Pc : Finset (Point 3)) (hvalid : ∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃) :
    ForGeneralPoint Y₁ (fun v => ∀ p ∈ Pc, ∃ hv : v ≠ p,
      (radialFiber p Y (radialProjection p v hv)).Finite ∧
      (radialFiber p Y (radialProjection p v hv)).ncard = radialMapDegree p Y ∧
      (radialFiber p Y (radialProjection p v hv) \ {v}).ncard =
        radialMapDegree p Y - (if Y₁ = Y then 1 else 0)) := by
  apply ForGeneralPoint.finset_all hY₁.1 (Y₁.points_nonempty_of_isIrreducible hY₁.1) Pc
  intro p hp
  have hv := hvalid p hp
  have hYall : Y ∈ ({Y₁, Y₂, Y₃} : Finset _) := by
    have hm : Y = Y₂ ∨ Y = Y₃ := by simpa using hYm
    rcases hm with rfl | rfl <;> simp
  have heq : radialImage p Y₁ = radialImage p Y := by
    have hm : Y = Y₂ ∨ Y = Y₃ := by simpa using hYm
    rcases hm with rfl | rfl
    · exact hv.1
    · exact hv.2.1
  exact generic_residual_fiber_on_equal_image p Y₁ Y hY₁ hY heq _
    (radialMapDegree_pos_has_degree p Y (curveTripleValid_mapDegree_pos p Y₁ Y₂ Y₃ Y hv hYall))
theorem projected_center_mem_of_residual (p v : Point d) (Y : AffineVariety d)
    (hvp : v ≠ p)
    (hres : 0 < (radialFiber p Y (radialProjection p v hvp) \ {v}).ncard) :
    radialProjection v p hvp.symm ∈ (radialImage v Y).points := by
  obtain ⟨y, hy, hyv⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt hres)
  have hyv' : y ≠ v := fun h => hyv (Set.mem_singleton_iff.mpr h)
  obtain ⟨hyp, heq⟩ := hy.2
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (y-p) (v-p)
    (sub_ne_zero.mpr hyp) (sub_ne_zero.mpr hvp)).mp heq
  have hline : (1-c) • (p-v) = y-v := by
    ext i
    have hi := congrFun hc i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hproj : radialProjection v y hyv' = radialProjection v p hvp.symm :=
    (Projectivization.mk_eq_mk_iff' ℂ (y-v) (p-v)
      (sub_ne_zero.mpr hyv') (sub_ne_zero.mpr hvp.symm)).mpr ⟨1-c, hline⟩
  rw [← hproj]
  exact GeoRadial.radial_mem v Y y hy.1 hyv'
theorem valid_residual_count_pos (p : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hv : CurveTripleValid p Y₁ Y₂ Y₃) (hYm : Y ∈ ({Y₂, Y₃} : Finset _)) :
    0 < radialMapDegree p Y - (if Y₁ = Y then 1 else 0) := by
  have hr := curveTripleValid_target_removal_bound p Y₁ Y₂ Y₃ Y hv hYm
  have hYall : Y ∈ ({Y₁, Y₂, Y₃} : Finset _) := by
    have hm : Y = Y₂ ∨ Y = Y₃ := by simpa using hYm
    rcases hm with rfl | rfl <;> simp
  have ht := curveTripleValid_mapDegree_pos p Y₁ Y₂ Y₃ Y hv hYall
  split_ifs at hr ⊢ <;> omega
theorem general_valid_projected_centers
    (Y₁ Y₂ Y₃ Y : AffineVariety 3) (hY₁ : IsCurve Y₁) (hY : IsCurve Y)
    (hYm : Y ∈ ({Y₂, Y₃} : Finset _))
    (Pc : Finset (Point 3)) (hvalid : ∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃) :
    ForGeneralPoint Y₁ (fun v => ∀ p ∈ Pc, ∃ hp : p ≠ v,
      radialProjection v p hp ∈ (radialImage v Y).points) := by
  apply (general_valid_residual_fibers Y₁ Y₂ Y₃ Y hY₁ hY hYm Pc hvalid).mono
  intro v hv h p hp
  obtain ⟨hvp, hfinite, hcard, hres⟩ := h p hp
  refine ⟨hvp.symm, projected_center_mem_of_residual p v Y hvp ?_⟩
  rw [hres]
  exact valid_residual_count_pos p Y₁ Y₂ Y₃ Y (hvalid p hp) hYm
theorem projection_data_of_generic_multiplicity
    (p₀ : Point 3) (Y₁ Y₂ Y₃ : AffineVariety 3)
    (hv₀ : CurveTripleValid p₀ Y₁ Y₂ Y₃)
    (hY₁ : IsCurve Y₁) (hY₂ : IsCurve Y₂) (hY₃ : IsCurve Y₃)
    (hnl₁ : ¬ IsLine Y₁) (hnl₂ : ¬ IsLine Y₂) (hnl₃ : ¬ IsLine Y₃)
    (Pc : Finset (Point 3)) (hvalid : ∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃)
    (hm₂ : ForGeneralPoint Y₁ (fun v => ∀ p ∈ Pc, ∀ hp : p ≠ v,
      ((radialMapDegree p Y₂ - (if Y₁ = Y₂ then 1 else 0) : ℕ) : ℚ) ≤
        (radialImage v Y₂).multiplicity (radialProjection v p hp)))
    (hm₃ : ForGeneralPoint Y₁ (fun v => ∀ p ∈ Pc, ∀ hp : p ≠ v,
      ((radialMapDegree p Y₃ - (if Y₁ = Y₃ then 1 else 0) : ℕ) : ℚ) ≤
        (radialImage v Y₃).multiplicity (radialProjection v p hp))) :
    Nonempty (TripleProjectionData Y₁ Y₂ Y₃ Pc) := by
  have hproj := general_projection_viewpoints p₀ Y₁ Y₂ Y₃ hv₀
    hY₁ hY₂ hY₃ hnl₁ hnl₂ hnl₃
  have hsep := nonlinear_curve_general_viewpoint_centers_separated Y₁ hY₁ hnl₁ Pc
  have hpoints₂ := general_valid_projected_centers Y₁ Y₂ Y₃ Y₂ hY₁ hY₂ (by simp) Pc hvalid
  have hpoints₃ := general_valid_projected_centers Y₁ Y₂ Y₃ Y₃ hY₁ hY₃ (by simp) Pc hvalid
  obtain ⟨v, hv, hprojection, hseparation, hpoints, hm⟩ :=
    (hproj.and hY₁.1 (hsep.and hY₁.1
      ((hpoints₂.and hY₁.1 hpoints₃).and hY₁.1 (hm₂.and hY₁.1 hm₃)))).exists
  let u : Point 3 := Pi.single (0 : Fin 3) 1
  have hu : u ≠ 0 := by
    intro h
    have hi := congrFun h (0 : Fin 3)
    simpa [u] using hi
  let z : Point 3 → ProjectivePoint 3 := fun p =>
    if hp : p ≠ v then radialProjection v p hp else Projectivization.mk ℂ u hu
  have hz (p : Point 3) (hp : p ∈ Pc) :
      z p = radialProjection v p (hseparation.1 p hp).symm := by
    simp only [z, dif_pos (hseparation.1 p hp).symm]
  refine ⟨{
    viewpoint := v
    viewpoint_mem := hv
    z := z
    radial := fun p hp => ⟨(hseparation.1 p hp).symm, hz p hp⟩
    injective := ?_
    image₂_curve := ⟨radialImage_irreducible v Y₂ hY₂.1 (GeoRadial.curve_point_off v Y₂ hY₂),
      radial_curve_image_dimension v Y₂ hY₂ hnl₂⟩
    image₃_curve := ⟨radialImage_irreducible v Y₃ hY₃.1 (GeoRadial.curve_point_off v Y₃ hY₃),
      radial_curve_image_dimension v Y₃ hY₃ hnl₃⟩
    image₂_degree := radial_curve_image_degree_le v Y₂ hY₂ hnl₂
    image₃_degree := radial_curve_image_degree_le v Y₃ hY₃ hnl₃
    distinct := hprojection.2.2.1
    points := ?_
    branches₂ := ?_
    branches₃ := ?_ }⟩
  · intro p hp q hq heq
    by_contra hpq
    apply hseparation.2 p hp q hq hpq (hseparation.1 p hp).symm (hseparation.1 q hq).symm
    simpa only [hz p hp, hz q hq] using heq
  · intro p hp
    rw [hz p hp]
    exact ⟨(hpoints.1 p hp).choose_spec, (hpoints.2 p hp).choose_spec⟩
  · intro p hp
    rw [hz p hp]
    exact hm.1 p hp _
  · intro p hp
    rw [hz p hp]
    exact hm.2 p hp _
theorem residual_fiber_subset (p v : Point d) (Y : AffineVariety d) (hvp : v ≠ p) :
    radialFiber p Y (radialProjection p v hvp) \ {v} ⊆
      radialFiber v Y (radialProjection v p hvp.symm) := by
  intro y hy
  have hyv : y ≠ v := fun h => hy.2 (Set.mem_singleton_iff.mpr h)
  obtain ⟨hyp, heq⟩ := hy.1.2
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (y-p) (v-p)
    (sub_ne_zero.mpr hyp) (sub_ne_zero.mpr hvp)).mp heq
  have hline : (1-c) • (p-v) = y-v := by
    ext i
    have hi := congrFun hc i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  exact ⟨hy.1.1, hyv, (Projectivization.mk_eq_mk_iff' ℂ (y-v) (p-v)
    (sub_ne_zero.mpr hyv) (sub_ne_zero.mpr hvp.symm)).mpr ⟨1-c, hline⟩⟩
def SmoothRadialFiberMultiplicityBound : Prop :=
  ∀ (Y : AffineVariety 3), IsCurve Y → ∀ v : Point 3,
    (radialImage v Y).dimension = 1 → GenericallyFiniteRadialDegree v Y 1 →
    ∀ (z : ProjectivePoint 3) (S : Finset (Point 3)),
      (∀ y ∈ S, y ∈ radialFiber v Y z ∧ Y.IsSmoothAt y) →
        (S.card : ℚ) ≤ (radialImage v Y).multiplicity z
theorem general_valid_residual_multiplicity
    (hbound : SmoothRadialFiberMultiplicityBound)
    (p₀ : Point 3) (Y₁ Y₂ Y₃ Y : AffineVariety 3)
    (hv₀ : CurveTripleValid p₀ Y₁ Y₂ Y₃)
    (hY₁ : IsCurve Y₁) (hY : IsCurve Y)
    (hnl₁ : ¬ IsLine Y₁) (hnlY : ¬ IsLine Y)
    (hYm : Y ∈ ({Y₂, Y₃} : Finset _))
    (Pc : Finset (Point 3)) (hvalid : ∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃) :
    ForGeneralPoint Y₁ (fun v => ∀ p ∈ Pc, ∀ hp : p ≠ v,
      ((radialMapDegree p Y - (if Y₁ = Y then 1 else 0) : ℕ) : ℚ) ≤
        (radialImage v Y).multiplicity (radialProjection v p hp)) := by
  have habsent := (further_root_absent p₀ Y₁ Y₂ Y₃ Y Y hv₀ hY₁ hY hY hnl₁ hnlY hYm).swap.fiber_right
  have hbir : ForGeneralPoint Y₁ (fun v => radialMapDegree v Y = 1) := by
    apply habsent.mono
    intro v hv h
    exact radialMapDegree_eq_one v Y hY (radial_curve_image_dimension v Y hY hnlY) h
  have hres := general_valid_residual_fibers Y₁ Y₂ Y₃ Y hY₁ hY hYm Pc hvalid
  have hsm := general_original_fibers_smooth Y₁ Y hY₁ hnl₁ hY Pc
  apply ((hbir.and hY₁.1 hres).and hY₁.1 hsm).mono
  intro v hv h p hp hpv
  obtain ⟨hvp, hfinite, hcard, hrescard⟩ := h.1.2 p hp
  let R := radialFiber p Y (radialProjection p v hvp) \ {v}
  have hR : R.Finite := hfinite.sdiff
  let S : Finset (Point 3) := hR.toFinset
  have hGFD : GenericallyFiniteRadialDegree v Y 1 := by
    have ht : 0 < radialMapDegree v Y := by rw [h.1.1]; norm_num
    simpa only [h.1.1] using radialMapDegree_pos_has_degree v Y ht
  have hS : ∀ y ∈ S, y ∈ radialFiber v Y (radialProjection v p hpv) ∧ Y.IsSmoothAt y := by
    intro y hy
    have hyR : y ∈ R := hR.mem_toFinset.mp hy
    exact ⟨residual_fiber_subset p v Y hvp hyR, h.2 p hp hvp y hyR.1⟩
  have hmult := hbound Y hY v (radial_curve_image_dimension v Y hY hnlY) hGFD
    (radialProjection v p hpv) S hS
  have hScard : S.card = radialMapDegree p Y - (if Y₁ = Y then 1 else 0) := by
    rw [Set.ncard_eq_toFinset_card R hR] at hrescard
    exact hrescard
  rwa [hScard] at hmult
theorem terminal_triple_of_fiber_multiplicity
    (hbound : SmoothRadialFiberMultiplicityBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y₁ Y₂ Y₃ : AffineVariety 3),
      IsCurve Y₁ → IsCurve Y₂ → IsCurve Y₃ → ¬ IsLine Y₁ → ¬ IsLine Y₂ → ¬ IsLine Y₃ →
      ∀ Pc : Finset (Point 3), (∀ p ∈ Pc, CurveTripleValid p Y₁ Y₂ Y₃) →
        ∑ p ∈ Pc, (((radialImage p Y₁).degree : ℝ))⁻¹ ^ 2 ≤ C := by
  refine ⟨48, by norm_num, ?_⟩
  intro Y₁ Y₂ Y₃ hY₁ hY₂ hY₃ hnl₁ hnl₂ hnl₃ Pc hvalid
  by_cases hPc : Pc.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hPc
    have hv₀ := hvalid p₀ hp₀
    have hm₂ := general_valid_residual_multiplicity hbound p₀ Y₁ Y₂ Y₃ Y₂ hv₀
      hY₁ hY₂ hnl₁ hnl₂ (by simp) Pc hvalid
    have hm₃ := general_valid_residual_multiplicity hbound p₀ Y₁ Y₂ Y₃ Y₃ hv₀
      hY₁ hY₃ hnl₁ hnl₃ (by simp) Pc hvalid
    obtain ⟨data⟩ := projection_data_of_generic_multiplicity p₀ Y₁ Y₂ Y₃ hv₀
      hY₁ hY₂ hY₃ hnl₁ hnl₂ hnl₃ Pc hvalid hm₂ hm₃
    exact terminal_triple_bound_of_projection_data Y₁ Y₂ Y₃ hY₂ hY₃ Pc hvalid data
  · have he : Pc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPc
    simp only [he, Finset.sum_empty]
    norm_num
end TripleGeneric
namespace TripleSections
variable {d : ℕ}
def pointCarrier (x : Point d) : AffineVariety d :=
  ⟨pointIdeal x, (pointIdeal_isMaximal x).isPrime.isRadical⟩
theorem pointCarrier_irreducible (x : Point d) : (pointCarrier x).IsIrreducible :=
  (pointIdeal_isMaximal x).isPrime
theorem pointCarrier_degree (x : Point d) : (pointCarrier x).degree = 1 :=
  TrackA.affine_point_degree_one x
theorem pointCarrier_injective : Function.Injective (pointCarrier (d := d)) := by
  intro x y heq
  have hI : pointIdeal x = pointIdeal y := congrArg AffineVariety.ideal heq
  ext j
  have hf : MvPolynomial.X j - MvPolynomial.C (x j) ∈ pointIdeal x := by
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  rw [hI, pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
  simpa using (sub_eq_zero.mp (by simpa using hf : y j - x j = 0)).symm
theorem point_minimal_of_curve_cut (Y : AffineVariety d) (hY : IsCurve Y)
    (f : Poly d) (hf : f ∉ Y.ideal) (x : Point d) (hx : x ∈ Y.points)
    (hfx : MvPolynomial.eval x f = 0) :
    pointIdeal x ∈ (Y.ideal ⊔ Ideal.span {f}).minimalPrimes := by
  have hfp : f ∈ pointIdeal x := by
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hfx
  have hle : Y.ideal ⊔ Ideal.span {f} ≤ pointIdeal x := by
    apply sup_le
    · intro q hq
      rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hx q hq
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfp)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  let Z : AffineVariety d := ⟨P, hP.isPrime.isRadical⟩
  have hdim : Z.dimension = 0 :=
    TrackA.fa_bezout_proper_dimension Y Z hY.1 f hf hP 0 hY.2
  letI : P.IsPrime := hP.isPrime
  have hmax : P.IsMaximal := OAI.QuarticPowerFree.zeroDim_isMaximal P hdim
  have heq : P = pointIdeal x := hmax.eq_of_le (pointIdeal_isMaximal x).ne_top hPx
  exact heq ▸ hP
theorem curve_section_point_length_budget (Y : AffineVariety d) (hY : IsCurve Y)
    (f : Poly d) (hf : f ∉ Y.ideal) (S : Finset (Point d))
    (hS : ∀ x ∈ S, x ∈ Y.points ∧ MvPolynomial.eval x f = 0) :
    ∃ L : Point d → ℕ,
      (∀ x ∈ S, localLengthAt (Y.ideal ⊔ Ideal.span {f}) x = (L x : ℕ∞)) ∧
      (∑ x ∈ S, (L x : ℚ)) ≤ (f.totalDegree : ℚ) * Y.degree := by
  let F : AffineFamily.Family d := S.image pointCarrier
  have hF : ∀ W ∈ F, W.IsComponentOf (Y.ideal ⊔ Ideal.span {f}) := by
    intro W hW
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hW
    exact point_minimal_of_curve_cut Y hY f hf x (hS x hx).1 (hS x hx).2
  obtain ⟨m, hm, hbudget⟩ := TrackA.fa_bezout_weighted_cut Y hY.1 0 hY.2 f hf F hF
  refine ⟨fun x => m (pointCarrier x), ?_, ?_⟩
  · intro x hx
    exact hm (pointCarrier x) (Finset.mem_image_of_mem _ hx) (pointCarrier_irreducible x)
  · have hsum : (∑ W ∈ F, (m W : ℚ) * W.degree) =
        ∑ x ∈ S, (m (pointCarrier x) : ℚ) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        rw [pointCarrier_degree, mul_one]
      · intro x hx y hy heq
        exact pointCarrier_injective heq
    rwa [hsum] at hbudget
theorem localClass_square_mem (Y : AffineVariety d) (x : Point d) (f : Poly d)
    (hf : MvPolynomial.eval x f = 0) :
    TrackA.localClass Y x (f^2) ∈ TrackA.carrierMaximalIdeal Y x ^ 2 := by
  letI : CommRing (TrackA.CarrierLocalRing Y x) :=
    { __ := (inferInstance : Ring (TrackA.CarrierLocalRing Y x))
      mul_comm := fun a b => mul_comm a b }
  have hfp : f ∈ pointIdeal x := by
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hf
  have hclass : TrackA.localClass Y x f ∈ TrackA.carrierMaximalIdeal Y x :=
    Ideal.mem_map_of_mem _ hfp
  simpa only [TrackA.localClass, map_pow] using Ideal.pow_mem_pow hclass 2
theorem curve_linear_section_multiplicity_sum_le (Y : AffineVariety d) (hY : IsCurve Y)
    (f : Poly d) (hf : f ∉ Y.ideal) (hdeg : f.totalDegree ≤ 1)
    (S : Finset (Point d)) (hS : ∀ x ∈ S, x ∈ Y.points ∧ MvPolynomial.eval x f = 0) :
    (∑ x ∈ S, Y.multiplicity x) ≤ Y.degree := by
  have hg : f^2 ∉ Y.ideal := by
    intro h
    have hh : f*f ∈ Y.ideal := by simpa only [pow_two] using h
    exact (hY.1.mem_or_mem hh).elim hf hf
  have hSg : ∀ x ∈ S, x ∈ Y.points ∧ MvPolynomial.eval x (f^2) = 0 := by
    intro x hx
    exact ⟨(hS x hx).1, by rw [map_pow, (hS x hx).2]; simp⟩
  obtain ⟨L, hL, hbudget⟩ := curve_section_point_length_budget Y hY (f^2) hg S hSg
  have hpoint : ∀ x ∈ S, 2 * Y.multiplicity x ≤ (L x : ℚ) := by
    intro x hx
    obtain ⟨l, hl, hbound⟩ := TrackA.poly_curve_double_order_length Y hY.1 hY.2 x
      (hS x hx).1 (f^2) hg (localClass_square_mem Y x f (hS x hx).2)
    have heq : l = L x := WithTop.coe_inj.mp (hl.symm.trans (hL x hx))
    simpa only [heq] using hbound
  have hsum : 2 * (∑ x ∈ S, Y.multiplicity x) ≤ ∑ x ∈ S, (L x : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hpowdeg : (f^2).totalDegree ≤ 2 := by
    rw [pow_two]
    exact (MvPolynomial.totalDegree_mul f f).trans (by omega)
  have hpowdegQ : ((f^2).totalDegree : ℚ) ≤ 2 := by exact_mod_cast hpowdeg
  have hY0 : 0 ≤ Y.degree := (Y.one_le_degree hY.1.ne_top).trans' (by norm_num)
  have htotal : (∑ x ∈ S, (L x : ℚ)) ≤ 2 * Y.degree :=
    hbudget.trans (mul_le_mul_of_nonneg_right hpowdegQ hY0)
  linarith
theorem one_le_multiplicity_of_mem (Y : AffineVariety d) (x : Point d) (hx : x ∈ Y.points) :
    1 ≤ Y.multiplicity x := by
  obtain ⟨a, ha⟩ := TrackA.multiplicity_eq_nat Y x hx
  have hpos : 0 < a := by exact_mod_cast (ha ▸ Y.multiplicity_pos x hx)
  rw [ha]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hpos))
theorem curve_linear_section_card_off_center_le (v : Point d) (Y : AffineVariety d)
    (hY : IsCurve Y) (hdim : (radialImage v Y).dimension = 1)
    (hbir : GenericallyFiniteRadialDegree v Y 1)
    (f : Poly d) (hf : f ∉ Y.ideal) (hdeg : f.totalDegree ≤ 1)
    (hfv : MvPolynomial.eval v f = 0) (S : Finset (Point d))
    (hS : ∀ x ∈ S, x ∈ Y.points ∧ x ≠ v ∧ MvPolynomial.eval x f = 0) :
    (S.card : ℚ) ≤ (radialImage v Y).degree := by
  have hformula := TrackA.poly_projection_radial Y hY.1 1 (by norm_num) hY.2 v hdim 1 hbir
  norm_num only [Nat.cast_one, one_mul] at hformula
  have hcard : (S.card : ℚ) ≤ ∑ x ∈ S, Y.multiplicity x := by
    calc
      (S.card : ℚ) = ∑ x ∈ S, (1 : ℚ) := by simp
      _ ≤ ∑ x ∈ S, Y.multiplicity x :=
        Finset.sum_le_sum (fun x hx => one_le_multiplicity_of_mem Y x (hS x hx).1)
  by_cases hv : v ∈ Y.points
  · have hnot : v ∉ S := by intro h; exact (hS v h).2.1 rfl
    have hselected : ∀ x ∈ insert v S, x ∈ Y.points ∧ MvPolynomial.eval x f = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hv, hfv⟩
      · exact ⟨(hS x hx).1, (hS x hx).2.2⟩
    have hbudget := curve_linear_section_multiplicity_sum_le Y hY f hf hdeg (insert v S) hselected
    rw [Finset.sum_insert hnot] at hbudget
    linarith
  · have hbudget := curve_linear_section_multiplicity_sum_le Y hY f hf hdeg S
      (fun x hx => ⟨(hS x hx).1, (hS x hx).2.2⟩)
    rw [Y.multiplicity_eq_zero_off v hv, sub_zero] at hformula
    linarith
end TripleSections
namespace TriplePencil
variable {n : ℕ}
def chartDeletion (i : Fin (n+1)) : AffineProjection (n+1) n :=
  ⟨{ toFun := fun x j => x (i.succAbove j)
     map_add' := fun x y => rfl
     map_smul' := fun c x => rfl }, 0⟩
@[simp] theorem chartDeletion_apply (i : Fin (n+1)) (x : Point (n+1)) :
    (chartDeletion i).apply x = fun j => x (i.succAbove j) := by
  simp [chartDeletion, AffineProjection.apply]
theorem slice_coordinate (C : ProjectiveVariety (n+1)) (i : Fin (n+1))
    (x : Point (n+1)) (hx : x ∈ (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).points) :
    x i = 1 := by
  simpa using ((TrackA.linearSlice_points C (MvPolynomial.X i) x).mp hx).2
theorem insert_chart_mem (C : ProjectiveVariety (n+1)) (i : Fin (n+1))
    (y : Point n) :
    Fin.insertNth i 1 y ∈ (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).points ↔
      y ∈ (C.affineChart i).points := by
  constructor
  · intro h
    have hc := (TrackA.linearSlice_points C (MvPolynomial.X i) _).mp h
    simpa using TrackA.chart_points_from_cone C i (Fin.insertNth i 1 y) hc.1 (by simp)
  · intro h
    apply (TrackA.linearSlice_points C (MvPolynomial.X i) _).mpr
    refine ⟨?_, by simp⟩
    intro f hf
    have hm : chartPullback i f ∈ (C.affineChart i).ideal :=
      Ideal.le_radical (Ideal.mem_map_of_mem (chartPullback i).toRingHom hf)
    have hz := h (chartPullback i f) hm
    simpa only [MvPolynomial.aeval_eq_eval, TrackA.chartPullback_eval] using hz
def normalizedRepresentative (q : ProjectivePoint (n+1)) (i : Fin (n+1)) : Point (n+1) :=
  (q.rep i)⁻¹ • q.rep
theorem normalizedRepresentative_mem (C : ProjectiveVariety (n+1)) (q : ProjectivePoint (n+1))
    (hq : q ∈ C.points) (i : Fin (n+1)) (hi : q.rep i ≠ 0) :
    normalizedRepresentative q i ∈ (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).points := by
  apply (TrackA.linearSlice_points C (MvPolynomial.X i) _).mpr
  refine ⟨TrackA.cone_smul_mem C q.rep (hq q.rep q.rep_nonzero (Projectivization.mk_rep q)) _, ?_⟩
  simp [normalizedRepresentative, hi]
theorem normalizedRepresentative_projection (q : ProjectivePoint (n+1)) (i : Fin (n+1)) :
    (chartDeletion i).apply (normalizedRepresentative q i) = chartCoordinates i q := by
  ext j
  simp [normalizedRepresentative, chartCoordinates, div_eq_mul_inv, mul_comm]
theorem normalizedRepresentative_multiplicity_le (C : ProjectiveVariety (n+1))
    (hC : C.IsIrreducible) (q : ProjectivePoint (n+1)) (hq : q ∈ C.points)
    (i : Fin (n+1)) (hi : q.rep i ≠ 0) :
    (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).multiplicity (normalizedRepresentative q i) ≤
      C.multiplicity q := by
  let Z := TrackA.projectiveLinearSlice C (MvPolynomial.X i)
  let a := normalizedRepresentative q i
  let y := chartCoordinates i q
  have hai : a i = 1 := by simp [a, normalizedRepresentative, hi]
  have hya : (fun j => a (i.succAbove j)) = y := by
    have h := normalizedRepresentative_projection q i
    rw [chartDeletion_apply] at h
    exact h
  have hinsert : Fin.insertNth i 1 y = a := by
    rw [← hya]
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨b, rfl⟩ <;> simp [hai]
  have hZpoint (x : Point (n+1)) (hx : x ∈ Z.points) :
      Fin.insertNth i 1 (fun j => x (i.succAbove j)) = x := by
    have hxi := slice_coordinate C i x hx
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨b, rfl⟩ <;> simp [hxi]
  have hφa (f : Poly (n+1)) :
      MvPolynomial.eval y (chartPullback i f) = MvPolynomial.eval a f := by
    rw [TrackA.chartPullback_eval, hinsert]
  have hψy (g : Poly n) :
      MvPolynomial.eval a (MvPolynomial.rename i.succAbove g) = MvPolynomial.eval y g := by
    rw [MvPolynomial.eval_rename, ← hya]
    rfl
  have hφZ : ∀ f ∈ Z.ideal, chartPullback i f ∈ (C.affineChart i).ideal := by
    intro f hf
    rw [← AffineVariety.vanishingIdeal_points, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hxZ := (insert_chart_mem C i x).mpr hx
    change MvPolynomial.eval x (chartPullback i f) = 0
    rw [TrackA.chartPullback_eval]
    exact hxZ f hf
  have hψW : ∀ g ∈ (C.affineChart i).ideal, MvPolynomial.rename i.succAbove g ∈ Z.ideal := by
    intro g hg
    rw [← AffineVariety.vanishingIdeal_points Z, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    change MvPolynomial.eval x (MvPolynomial.rename i.succAbove g) = 0
    rw [MvPolynomial.eval_rename]
    have hxW : (fun j => x (i.succAbove j)) ∈ (C.affineChart i).points :=
      (insert_chart_mem C i _).mp ((hZpoint x hx).symm ▸ hx)
    exact hxW g hg
  have hret : ∀ f, MvPolynomial.rename i.succAbove (chartPullback i f) - f ∈ Z.ideal := by
    intro f
    rw [← AffineVariety.vanishingIdeal_points Z, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    change MvPolynomial.eval x (MvPolynomial.rename i.succAbove (chartPullback i f) - f) = 0
    rw [map_sub, MvPolynomial.eval_rename]
    change MvPolynomial.eval (fun j => x (i.succAbove j)) (chartPullback i f) -
      MvPolynomial.eval x f = 0
    rw [TrackA.chartPullback_eval, hZpoint x hx, sub_self]
  have heq : Z.multiplicity a = (C.affineChart i).multiplicity y :=
    TrackA.multiplicity_eq_of_localHilbert_eq Z a (C.affineChart i) y (fun t =>
      TrackA.localHilbert_eq_of_retraction Z (C.affineChart i) (chartPullback i)
        (MvPolynomial.rename i.succAbove) (TrackA.chartPullback_rename i) a y
        hφa hψy hφZ hψW hret t)
  rw [heq, ← C.multiplicity_chart q i hi]
end TriplePencil
namespace TriplePencil
theorem curve_degree_eq_one_of_isLine {d : ℕ} (A : AffineVariety d)
    (hA : IsCurve A) (hline : IsLine A) : A.degree = 1 := by
  obtain ⟨b, u, hu, hpoints⟩ := hline
  obtain ⟨j, hj⟩ := GeoRadial.exists_coord u hu
  have he : A = Bridges.complexLine b u :=
    GeoRadial.curve_eq_of_subset A _ (Bridges.complexLine_irreducible b u) hA.2
      (Bridges.complexLine_dimension b u j hj) (by
        rw [Bridges.complexLine_points b u j hj, hpoints])
  rw [he, Bridges.complexLine_degree b u j hj]
theorem slice_isCurve (C : ProjectiveVariety 3) (hC : C.IsIrreducible)
    (hdim : C.dimension = 1) (i : Fin 3) (hi : MvPolynomial.X i ∉ C.ideal) :
    IsCurve (TrackA.projectiveLinearSlice C (MvPolynomial.X i)) := by
  exact ⟨TrackA.linearSlice_irreducible C hC _ (MvPolynomial.isHomogeneous_X ℂ i) hi,
    (TrackA.linearSlice_dimension C hC _ (MvPolynomial.isHomogeneous_X ℂ i) hi).trans hdim⟩
theorem slice_not_line (C : ProjectiveVariety 3) (hC : C.IsIrreducible)
    (hdim : C.dimension = 1) (hdeg : 1 < C.degree)
    (i : Fin 3) (hi : MvPolynomial.X i ∉ C.ideal) :
    ¬ IsLine (TrackA.projectiveLinearSlice C (MvPolynomial.X i)) := by
  intro hline
  have hd := curve_degree_eq_one_of_isLine _ (slice_isCurve C hC hdim i hi) hline
  rw [TrackA.linearSlice_degree C hC _ (MvPolynomial.isHomogeneous_X ℂ i) hi] at hd
  exact (ne_of_gt hdeg) hd
theorem slice_radial_degree_one (C : ProjectiveVariety 3) (hC : C.IsIrreducible)
    (hdim : C.dimension = 1) (hdeg : 1 < C.degree) (i : Fin 3)
    (hi : MvPolynomial.X i ∉ C.ideal) (a : Point 3)
    (ha : a ∈ (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).points) :
    (radialImage a (TrackA.projectiveLinearSlice C (MvPolynomial.X i))).dimension = 1 ∧
    (radialImage a (TrackA.projectiveLinearSlice C (MvPolynomial.X i))).degree = 1 := by
  let A := TrackA.projectiveLinearSlice C (MvPolynomial.X i)
  have hA : IsCurve A := slice_isCurve C hC hdim i hi
  have hnl : ¬ IsLine A := slice_not_line C hC hdim hdeg i hi
  have hRdim := TripleGeneric.radial_curve_image_dimension a A hA hnl
  have hR := radialImage_irreducible a A hA.1 (GeoRadial.curve_point_off a A hA)
  have hRne := GeoRadial.radial_nonempty a A hA
  have hmem : MvPolynomial.X i ∈ (radialImage a A).ideal := by
    rintro u ⟨hu, x, hx, hxa, heq⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u (x-a) hu
      (sub_ne_zero.mpr hxa)).mp heq.symm
    simp only [MvPolynomial.aeval_X]
    rw [← hc]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      slice_coordinate C i x hx, slice_coordinate C i a ha, sub_self, mul_zero]
  have hupper := projective_plane_curve_degree_le_one_of_linear_equation _ hR hRdim hRne
    (MvPolynomial.X i) (MvPolynomial.X_ne_zero i) (by simp) hmem
  have hlower : 1 ≤ (radialImage a A).degree := by
    simpa only [ProjectiveVariety.degree_cone] using
      (radialImage a A).affineCone.one_le_degree hR.ne_top
  exact ⟨hRdim, le_antisymm hupper hlower⟩
theorem exists_good_slice_pencil (C : ProjectiveVariety 3) (hC : C.IsIrreducible)
    (hdim : C.dimension = 1) (hdeg : 1 < C.degree) (i : Fin 3)
    (hi : MvPolynomial.X i ∉ C.ideal) (a : Point 3)
    (ha : a ∈ (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).points)
    (g : Poly 3) (D : ℕ) (hg : g.IsHomogeneous D) (hnot : g ∉ C.ideal) :
    ∃ (r : ℕ) (c : Point 3), c ∈ (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).points ∧
      ∃ hc : c ≠ a,
        (radialFiber a (TrackA.projectiveLinearSlice C (MvPolynomial.X i))
          (radialProjection a c hc)).Finite ∧
        (radialFiber a (TrackA.projectiveLinearSlice C (MvPolynomial.X i))
          (radialProjection a c hc)).ncard = r ∧
        (r : ℚ) = C.degree - (TrackA.projectiveLinearSlice C (MvPolynomial.X i)).multiplicity a ∧
        ∀ x ∈ radialFiber a (TrackA.projectiveLinearSlice C (MvPolynomial.X i))
          (radialProjection a c hc), MvPolynomial.eval x g ≠ 0 := by
  let A := TrackA.projectiveLinearSlice C (MvPolynomial.X i)
  have hA : IsCurve A := slice_isCurve C hC hdim i hi
  have hnl : ¬ IsLine A := slice_not_line C hC hdim hdeg i hi
  obtain ⟨hRdim, hRdeg⟩ := slice_radial_degree_one C hC hdim hdeg i hi a ha
  let r := TrackA.radialMapDegree a A
  have hr : GenericallyFiniteRadialDegree a A r :=
    TrackA.dep_radial_degree_exists A hA.1 1 (by norm_num) hA.2 a hRdim
  have hformula := TrackA.poly_projection_radial A hA.1 1 (by norm_num) hA.2 a hRdim r hr
  rw [hRdeg, mul_one, TrackA.linearSlice_degree C hC _ (MvPolynomial.isHomogeneous_X ℂ i) hi]
    at hformula
  have hgA : g ∉ A.ideal := by
    exact fun h => hnot ((TrackA.homogeneous_mem_linearSlice_iff C hC _ g
      (MvPolynomial.isHomogeneous_X ℂ i) hi hg).mp h)
  have hopen : ForGeneralPoint A (fun x => MvPolynomial.eval x g ≠ 0) := by
    refine ⟨g, ?_, fun x hx hn => hn⟩
    by_contra! h
    exact hgA ((mem_ideal_iff_eval_zero A g).mpr h)
  have hall := TripleGeneric.general_radial_fiber_all a A A hA hnl hA _ hopen
  have hfinite := TripleGeneric.generic_fiber_on_equal_image a A A hA rfl r hr
  obtain ⟨c, hcA, ⟨hca, hf, hcard⟩, hgood⟩ := (hfinite.and hA.1 hall).exists
  exact ⟨r, c, hcA, hca, hf, hcard, hformula, hgood hca⟩
end TriplePencil
namespace TriplePencil
variable {d : ℕ}
theorem mk_eq_iff_on_unit_coordinate (i : Fin d) (x y : Point d)
    (hxi : x i = 1) (hyi : y i = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    Projectivization.mk ℂ x hx = Projectivization.mk ℂ y hy ↔ x = y := by
  constructor
  · intro he
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ x y hx hy).mp he
    have ht1 : t = 1 := by
      have hi := congrFun ht i
      simpa only [Pi.smul_apply, smul_eq_mul, hxi, hyi, mul_one] using hi
    simpa only [ht1, one_smul] using ht.symm
  · rintro rfl
    rfl
theorem normalizedRepresentative_nonzero {n : ℕ} (q : ProjectivePoint (n+1))
    (i : Fin (n+1)) (hi : q.rep i ≠ 0) : normalizedRepresentative q i ≠ 0 := by
  intro he
  have hh := congrFun he i
  have he1 : normalizedRepresentative q i i = 1 := by simp [normalizedRepresentative, hi]
  rw [he1] at hh
  exact one_ne_zero hh
theorem normalizedRepresentative_mk {n : ℕ} (q : ProjectivePoint (n+1))
    (i : Fin (n+1)) (hi : q.rep i ≠ 0) :
    Projectivization.mk ℂ (normalizedRepresentative q i) (normalizedRepresentative_nonzero q i hi) = q := by
  have he : Projectivization.mk ℂ (normalizedRepresentative q i)
      (normalizedRepresentative_nonzero q i hi) = Projectivization.mk ℂ q.rep q.rep_nonzero :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _
      (normalizedRepresentative_nonzero q i hi) q.rep_nonzero).mpr ⟨(q.rep i)⁻¹, rfl⟩
  exact he.trans (Projectivization.mk_rep q)
theorem covector_zero_of_radial_fiber (v : Point d) (Y : AffineVariety d)
    (z : ProjectivePoint d) (lam : Point d →ₗ[ℂ] ℂ) (hz : lam z.rep = 0)
    (y : Point d) (hy : y ∈ radialFiber v Y z) :
    MvPolynomial.eval y (covectorPoly lam v) = 0 := by
  obtain ⟨hym, hyv, he⟩ := hy
  have he' : Projectivization.mk ℂ (y-v) (sub_ne_zero.mpr hyv) =
      Projectivization.mk ℂ z.rep z.rep_nonzero := he.trans (Projectivization.mk_rep z).symm
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _
    (sub_ne_zero.mpr hyv) z.rep_nonzero).mp he'
  rw [eval_covectorPoly, ← ht, map_smul, hz, smul_zero]
theorem covector_zero_of_pencil_fiber (a c : Point d) (A : AffineVariety d)
    (hc : c ≠ a) (lam : Point d →ₗ[ℂ] ℂ)
    (ha : lam a = 0) (hcz : lam c = 0) (x : Point d)
    (hx : x ∈ radialFiber a A (radialProjection a c hc)) : lam x = 0 := by
  obtain ⟨hxm, hxa, he⟩ := hx
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ (x-a) (c-a)
    (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hc)).mp he
  have heval := congrArg lam ht
  simp only [map_smul, map_sub, ha, hcz, sub_zero, sub_self, smul_zero] at heval
  exact heval.symm
end TriplePencil
namespace TriplePencil
variable {d : ℕ}
theorem projective_multiplicity_nonneg {n : ℕ} (C : ProjectiveVariety (n+1))
    (z : ProjectivePoint (n+1)) : 0 ≤ C.multiplicity z := by
  rw [C.multiplicity_chart z (chartIndex z) (chartIndex_nonzero z)]
  by_cases hz : chartCoordinates (chartIndex z) z ∈ (C.affineChart (chartIndex z)).points
  · exact ((C.affineChart (chartIndex z)).multiplicity_pos _ hz).le
  · rw [(C.affineChart (chartIndex z)).multiplicity_eq_zero_off _ hz]
theorem one_le_projective_multiplicity_of_mem {n : ℕ} (C : ProjectiveVariety (n+1))
    (z : ProjectivePoint (n+1)) (hz : z ∈ C.points) : 1 ≤ C.multiplicity z := by
  rw [C.multiplicity_chart z (chartIndex z) (chartIndex_nonzero z)]
  exact TripleSections.one_le_multiplicity_of_mem _ _
    ((C.chart_mem_iff z (chartIndex z) (chartIndex_nonzero z)).mpr hz)
theorem exists_proper_ray_section (v : Point d) (Y : AffineVariety d)
    (hY : IsCurve Y) (hdim : (radialImage v Y).dimension = 1)
    (hbir : GenericallyFiniteRadialDegree v Y 1) (z : ProjectivePoint d) :
    ∃ lam : Point d →ₗ[ℂ] ℂ, lam z.rep = 0 ∧ covectorPoly lam v ∉ Y.ideal := by
  obtain ⟨j, hj⟩ := GeoRadial.exists_coord z.rep z.rep_nonzero
  have houtside : ∃ y ∈ Y.points, y-v ∉ (ℂ ∙ z.rep : Submodule ℂ (Point d)) := by
    by_contra! h
    have hsub : Y.points ⊆ (Bridges.complexLine v z.rep).points := by
      intro y hy
      rw [Bridges.complexLine_points v z.rep j hj]
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (h y hy)
      refine ⟨t, ?_⟩
      calc
        y = v+(y-v) := by abel
        _ = v+t • z.rep := by rw [ht]
    have he := GeoRadial.curve_eq_of_subset Y (Bridges.complexLine v z.rep)
      (Bridges.complexLine_irreducible _ _) hY.2
      (Bridges.complexLine_dimension v z.rep j hj) hsub
    have hdeg : Y.degree = 1 := by rw [he, Bridges.complexLine_degree v z.rep j hj]
    have hvm : v ∈ Y.points := by
      rw [he, Bridges.complexLine_points v z.rep j hj]
      exact ⟨0, by simp⟩
    have hm := TripleSections.one_le_multiplicity_of_mem Y v hvm
    have hR := radialImage_irreducible v Y hY.1 (GeoRadial.curve_point_off v Y hY)
    have hRdeg : 1 ≤ (radialImage v Y).degree := by
      simpa only [ProjectiveVariety.degree_cone] using
        (radialImage v Y).affineCone.one_le_degree hR.ne_top
    have hf := TrackA.poly_projection_radial Y hY.1 1 (by norm_num) hY.2 v hdim 1 hbir
    norm_num only [Nat.cast_one, one_mul, hdeg] at hf
    linarith
  obtain ⟨y, hy, hout⟩ := houtside
  obtain ⟨lam, hne, hmap⟩ := (ℂ ∙ z.rep : Submodule ℂ (Point d)).exists_dual_map_eq_bot_of_notMem
    hout inferInstance
  have hz : lam z.rep = 0 := by
    have hmem : lam z.rep ∈ (ℂ ∙ z.rep : Submodule ℂ (Point d)).map lam :=
      Submodule.mem_map.mpr ⟨z.rep, Submodule.mem_span_singleton_self _, rfl⟩
    simpa only [hmap, Submodule.mem_bot] using hmem
  refine ⟨lam, hz, ?_⟩
  intro hf
  have hh := hy (covectorPoly lam v) hf
  exact hne (by simpa only [MvPolynomial.aeval_eq_eval, eval_covectorPoly] using hh)
theorem radial_fiber_card_le_multiplicity_of_degree_one (v : Point 3) (Y : AffineVariety 3)
    (hY : IsCurve Y) (hdim : (radialImage v Y).dimension = 1)
    (hbir : GenericallyFiniteRadialDegree v Y 1) (hdeg : (radialImage v Y).degree = 1)
    (z : ProjectivePoint 3) (S : Finset (Point 3))
    (hS : ∀ y ∈ S, y ∈ radialFiber v Y z) :
    (S.card : ℚ) ≤ (radialImage v Y).multiplicity z := by
  by_cases hne : S.Nonempty
  · obtain ⟨lam, hlam, hf⟩ := exists_proper_ray_section v Y hY hdim hbir z
    have hb := TripleSections.curve_linear_section_card_off_center_le v Y hY hdim hbir
      (covectorPoly lam v) hf (covectorPoly_degree_le_one lam v)
      (by simp [eval_covectorPoly]) S (by
        intro y hy
        exact ⟨(hS y hy).1, (hS y hy).2.1,
          covector_zero_of_radial_fiber v Y z lam hlam y (hS y hy)⟩)
    rw [hdeg] at hb
    obtain ⟨y, hy⟩ := hne
    have hzm : z ∈ (radialImage v Y).points :=
      (hS y hy).2.2 ▸ GeoRadial.radial_mem v Y y (hS y hy).1 (hS y hy).2.1
    exact hb.trans (one_le_projective_multiplicity_of_mem _ _ hzm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa only [Finset.card_empty, Nat.cast_zero] using projective_multiplicity_nonneg (radialImage v Y) z
end TriplePencil
namespace TriplePencil
theorem exists_proper_pencil_covector (v : Point 3) (Y : AffineVariety 3)
    (hY : IsCurve Y) (hdim : (radialImage v Y).dimension = 1)
    (hdeg : 1 < (radialImage v Y).degree) (a c : Point 3) :
    ∃ lam : Point 3 →ₗ[ℂ] ℂ, lam a = 0 ∧ lam c = 0 ∧ covectorPoly lam v ∉ Y.ideal := by
  let W : Submodule ℂ (Point 3) := Submodule.span ℂ (({a,c} : Finset (Point 3)) : Set (Point 3))
  have hWdim : Module.finrank ℂ W ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℂ) ({a,c} : Finset (Point 3))
    exact h.trans ((Finset.card_insert_le a {c}).trans (by simp))
  have hW : W ≠ ⊤ := by
    intro h
    rw [h, finrank_top, GeoCommon.finrank_point] at hWdim
    omega
  obtain ⟨u, _, hu⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hW)
  obtain ⟨lam, hlam, hmap⟩ := W.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hzero : ∀ x ∈ W, lam x = 0 := by
    intro x hx
    have hmem : lam x ∈ W.map lam := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    simpa only [hmap, Submodule.mem_bot] using hmem
  have ha : lam a = 0 := hzero a (Submodule.subset_span (by simp))
  have hc : lam c = 0 := hzero c (Submodule.subset_span (by simp))
  refine ⟨lam, ha, hc, ?_⟩
  intro hf
  let F : AffineSubspace ℂ (Point 3) := AffineSubspace.mk' v (LinearMap.ker lam)
  have hproper : LinearMap.ker lam ≠ ⊤ := by
    intro h
    have hu0 : u ∈ LinearMap.ker lam := by rw [h]; trivial
    exact hlam hu0
  have hkerdim : Module.finrank ℂ (LinearMap.ker lam) ≤ 2 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hproper)
    rw [finrank_top, GeoCommon.finrank_point] at hlt
    omega
  have hYF : Y.points ⊆ F := by
    intro x hx
    apply AffineSubspace.mem_mk'.mpr
    change lam (x-v) = 0
    have hh := hx (covectorPoly lam v) hf
    simpa only [MvPolynomial.aeval_eq_eval, eval_covectorPoly] using hh
  have hpF : v ∈ F := by apply AffineSubspace.mem_mk'.mpr; simp
  have hbound := radial_curve_degree_le_one_of_plane v Y hY F
    (by
      change Module.finrank ℂ (AffineSubspace.mk' v (LinearMap.ker lam)).direction ≤ 2
      rw [AffineSubspace.direction_mk']
      exact hkerdim) hYF hpF hdim
  exact (not_le_of_gt hdeg) hbound
end TriplePencil
namespace TriplePencil
variable {d : ℕ}
theorem lift_finite_radial_directions (v : Point d) (Y : AffineVariety d)
    (R : Finset (Point d)) (dirs : Point d → ProjectivePoint d)
    (hinj : Set.InjOn dirs (R : Set (Point d)))
    (hex : ∀ x ∈ R, (radialFiber v Y (dirs x)).Nonempty)
    (q : ProjectivePoint d) (hneq : ∀ x ∈ R, dirs x ≠ q)
    (S : Finset (Point d)) (hS : ∀ y ∈ S, y ∈ radialFiber v Y q)
    (lam : Point d →ₗ[ℂ] ℂ) (hzero : ∀ x ∈ R, lam (dirs x).rep = 0) :
    ∃ T : Finset (Point d), T.card = R.card ∧ Disjoint S T ∧
      ∀ y ∈ T, y ∈ Y.points ∧ y ≠ v ∧ MvPolynomial.eval y (covectorPoly lam v) = 0 := by
  have he : ∀ x : {x // x ∈ R}, ∃ y, y ∈ radialFiber v Y (dirs x.val) := by
    intro x
    exact hex x.val x.property
  choose lift hlift using he
  have hliftinj : Function.Injective lift := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.property y.property
    have hx := (hlift x).2.2
    have hy := (hlift y).2.2
    have heproj : radialProjection v (lift x) (hlift x).2.1 =
        radialProjection v (lift y) (hlift y).2.1 := by
      apply (Projectivization.mk_eq_mk_iff' ℂ (lift x-v) (lift y-v)
        (sub_ne_zero.mpr (hlift x).2.1) (sub_ne_zero.mpr (hlift y).2.1)).mpr
      exact ⟨1, by simp only [one_smul, hxy]⟩
    exact hx.symm.trans (heproj.trans hy)
  let T := Finset.univ.image lift
  refine ⟨T, ?_, ?_, ?_⟩
  · simp only [T, Finset.card_image_of_injective _ hliftinj, Finset.card_univ, Fintype.card_coe]
  · apply Finset.disjoint_left.mpr
    intro y hyS hyT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
    have heq : dirs x.val = q := (hlift x).2.2.symm.trans (hS _ hyS).2.2
    exact hneq x.val x.property heq
  · intro y hyT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
    exact ⟨(hlift x).1, (hlift x).2.1,
      covector_zero_of_radial_fiber v Y (dirs x.val) lam (hzero x.val x.property) _ (hlift x)⟩
theorem radial_lift_of_generic_open (v : Point d) (Y : AffineVariety d)
    (g : Poly d) (D : ℕ) (hg : g.IsHomogeneous D)
    (hfib : ∀ z ∈ (radialImage v Y).points, MvPolynomial.aeval z.rep g ≠ 0 →
      (radialFiber v Y z).Finite ∧ (radialFiber v Y z).ncard = 1)
    (x : Point d) (hx : x ≠ 0) (hcone : x ∈ (radialImage v Y).affineCone.points)
    (hgood : MvPolynomial.eval x g ≠ 0) :
    (radialFiber v Y (Projectivization.mk ℂ x hx)).Nonempty := by
  have hmem := (ProjectiveVariety.mem_points_mk_iff (radialImage v Y) x hx).mpr hcone
  have hn : MvPolynomial.aeval (Projectivization.mk ℂ x hx).rep g ≠ 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using
      (fun h => hgood ((Bridges.homogeneous_eval_zero_mk_iff g hg x hx).mp h))
  have hc := (hfib _ hmem hn).2
  exact Set.nonempty_of_ncard_ne_zero (by rw [hc]; norm_num)
end TriplePencil
namespace TriplePencil
theorem radial_birational_fiber_card_le_multiplicity (v : Point 3) (Y : AffineVariety 3)
    (hY : IsCurve Y) (hdim : (radialImage v Y).dimension = 1)
    (hbir : GenericallyFiniteRadialDegree v Y 1) (q : ProjectivePoint 3)
    (S : Finset (Point 3)) (hS : ∀ y ∈ S, y ∈ radialFiber v Y q) :
    (S.card : ℚ) ≤ (radialImage v Y).multiplicity q := by
  by_cases hSne : S.Nonempty
  · let C := radialImage v Y
    have hC : C.IsIrreducible := radialImage_irreducible v Y hY.1
      (GeoRadial.curve_point_off v Y hY)
    obtain ⟨y, hy⟩ := hSne
    have hq : q ∈ C.points :=
      (hS y hy).2.2 ▸ GeoRadial.radial_mem v Y y (hS y hy).1 (hS y hy).2.1
    have hCdeg : 1 ≤ C.degree := by
      simpa only [ProjectiveVariety.degree_cone] using C.affineCone.one_le_degree hC.ne_top
    by_cases hlarge : 1 < C.degree
    · obtain ⟨i, hi⟩ := exists_nonzero_coordinate q
      let a := normalizedRepresentative q i
      let A := TrackA.projectiveLinearSlice C (MvPolynomial.X i)
      have ha : a ∈ A.points := normalizedRepresentative_mem C q hq i hi
      have hXi : MvPolynomial.X i ∉ C.ideal := by
        intro hh
        have hz := hq q.rep q.rep_nonzero (Projectivization.mk_rep q) (MvPolynomial.X i) hh
        exact hi (by simpa using hz)
      obtain ⟨hr, g, D, hg, hnot, hfib⟩ := hbir
      obtain ⟨r, c, hcA, hca, hf, hcard, hformula, hgood⟩ :=
        exists_good_slice_pencil C hC hdim hlarge i hXi a ha g D hg hnot
      let R := hf.toFinset
      have hR : ∀ x ∈ R, x ∈ radialFiber a A (radialProjection a c hca) := by
        intro x hx
        exact hf.mem_toFinset.mp hx
      have hRcard : R.card = r := by
        rw [Set.ncard_eq_toFinset_card _ hf] at hcard
        exact hcard
      have hxi : ∀ x ∈ R, x i = 1 := fun x hx => slice_coordinate C i x (hR x hx).1
      have hx0 : ∀ x ∈ R, x ≠ 0 := by
        intro x hx hz
        have hh := congrFun hz i
        rw [hxi x hx] at hh
        exact one_ne_zero hh
      let dirs : Point 3 → ProjectivePoint 3 := fun x =>
        if h : x ≠ 0 then Projectivization.mk ℂ x h else q
      have hdirections : ∀ (x : Point 3) (hx : x ∈ R), dirs x = Projectivization.mk ℂ x (hx0 x hx) := by
        intro x hx
        simp only [dirs, dif_pos (hx0 x hx)]
      obtain ⟨lam, hla, hlc, hproper⟩ := exists_proper_pencil_covector v Y hY hdim hlarge a c
      have hqzero : lam q.rep = 0 := by
        have hh : (q.rep i)⁻¹ * lam q.rep = 0 := by
          simpa only [a, normalizedRepresentative, map_smul, smul_eq_mul] using hla
        exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hi)
      have hinj : Set.InjOn dirs (R : Set (Point 3)) := by
        intro x hx x' hx' he
        rw [hdirections x hx, hdirections x' hx'] at he
        exact (mk_eq_iff_on_unit_coordinate i x x' (hxi x hx) (hxi x' hx')
          (hx0 x hx) (hx0 x' hx')).mp he
      have hex : ∀ x ∈ R, (radialFiber v Y (dirs x)).Nonempty := by
        intro x hx
        rw [hdirections x hx]
        exact radial_lift_of_generic_open v Y g D hg hfib x (hx0 x hx)
          ((TrackA.linearSlice_points C (MvPolynomial.X i) x).mp (hR x hx).1).1
          (hgood x (hR x hx))
      have hneq : ∀ x ∈ R, dirs x ≠ q := by
        intro x hx he
        rw [hdirections x hx] at he
        have ha0 := normalizedRepresentative_nonzero q i hi
        have he' := he.trans (normalizedRepresentative_mk q i hi).symm
        have hai : a i = 1 := slice_coordinate C i a ha
        have hxa := (mk_eq_iff_on_unit_coordinate i x a (hxi x hx) hai (hx0 x hx) ha0).mp he'
        exact (hR x hx).2.1 hxa
      have hzero : ∀ x ∈ R, lam (dirs x).rep = 0 := by
        intro x hx
        have hlx := covector_zero_of_pencil_fiber a c A hca lam hla hlc x (hR x hx)
        have heval : MvPolynomial.eval x (covectorPoly lam 0) = 0 := by
          rw [eval_covectorPoly, sub_zero, hlx]
        have hrep := (Bridges.homogeneous_eval_zero_mk_iff (covectorPoly lam 0)
          (covectorPoly_zero_homogeneous lam) x (hx0 x hx)).mpr heval
        rw [hdirections x hx]
        simpa only [eval_covectorPoly, sub_zero] using hrep
      obtain ⟨T, hTcard, hdisj, hT⟩ := lift_finite_radial_directions v Y R dirs hinj hex q hneq S hS lam hzero
      have hbudget := TripleSections.curve_linear_section_card_off_center_le v Y hY hdim
        (by exact ⟨hr, g, D, hg, hnot, hfib⟩) (covectorPoly lam v) hproper
        (covectorPoly_degree_le_one lam v) (by simp [eval_covectorPoly]) (S ∪ T) (by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact ⟨(hS x hx).1, (hS x hx).2.1,
              covector_zero_of_radial_fiber v Y q lam hqzero x (hS x hx)⟩
          · exact hT x hx)
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, hTcard, hRcard] at hbudget
      have hSm : (S.card : ℚ) ≤ A.multiplicity a := by linarith
      exact hSm.trans (normalizedRepresentative_multiplicity_le C hC q hq i hi)
    · have he : C.degree = 1 := le_antisymm (not_lt.mp hlarge) hCdeg
      exact radial_fiber_card_le_multiplicity_of_degree_one v Y hY hdim hbir he q S hS
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simpa only [Finset.card_empty, Nat.cast_zero] using projective_multiplicity_nonneg (radialImage v Y) q
theorem smooth_radial_fiber_multiplicity_bound : TripleGeneric.SmoothRadialFiberMultiplicityBound := by
  intro Y hY v hdim hbir q S hS
  exact radial_birational_fiber_card_le_multiplicity v Y hY hdim hbir q S (fun y hy => (hS y hy).1)
end TriplePencil
end
end DistinctDistances.TrackD
end
