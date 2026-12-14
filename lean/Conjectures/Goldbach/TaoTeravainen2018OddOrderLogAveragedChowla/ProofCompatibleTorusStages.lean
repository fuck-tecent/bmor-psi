import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofParrySkewErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofFiniteCharacterQuotient
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTowerFiniteStage

section

namespace OddLogChowla

open Function Set Module

noncomputable section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private def evaluateCharacter (x : G) : (ContinuousMonoidHom G Circle) →* Circle where
  toFun χ := χ x
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
private theorem evaluate_character_sum {ι : Type*} [Fintype ι]
    (D : Submodule ℤ (Additive (ContinuousMonoidHom G Circle))) (v : ι → D) (k : ι → ℤ) (x : G) :
    ((∑ i, k i • v i : D).val.toMul x) = ∏ i, (v i).val.toMul x ^ k i := by
  let e : D →+ Additive Circle := (evaluateCharacter x).toAdditive.comp D.subtype.toAddMonoidHom
  change (e (∑ i, k i • v i)).toMul = _
  rw [map_sum,toMul_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zsmul]; rfl

omit [IsTopologicalGroup G] in
/-- A finite list of characters from a torsion-free dual factors through a
surjective torus coordinate map. The original characters are explicit
integer monomials in a basis of their span. -/
theorem finite_free_character_coordinates
    (ht : ∀ (χ : ContinuousMonoidHom G Circle) (n : ℕ), 0 < n → χ^n = 1 → χ = 1)
    {ι : Type*} [Fintype ι] (χ : ι → ContinuousMonoidHom G Circle) :
    ∃ (n : ℕ) (b : Fin n → ContinuousMonoidHom G Circle) (k : ι → Fin n → ℤ),
      Surjective (fun x : G => fun j => b j x) ∧ ∀ i x, χ i x = ∏ j, b j x ^ k i j := by
  classical
  let A := Additive (ContinuousMonoidHom G Circle)
  let ch (i : ι) : A := Additive.ofMul (χ i)
  let D := Submodule.span ℤ (range ch)
  let : Module.IsTorsionFree ℤ A := Module.IsTorsionFree.of_smul_eq_zero (fun r v hv => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have h0 : v.toMul^r = 1 := congrArg Additive.toMul hv
      exact ht v.toMul r.natAbs (Int.natAbs_pos.mpr hr) (pow_natAbs_eq_one.mpr h0))
  let : Module.Finite ℤ D := Module.Finite.span_of_finite ℤ (finite_range ch)
  let n := Module.finrank ℤ D
  let B := Module.finBasis ℤ D
  let b (j : Fin n) := (B j).val.toMul
  let d (i : ι) : D := ⟨ch i,Submodule.subset_span (mem_range_self _)⟩
  let k (i : ι) (j : Fin n) := B.repr (d i) j
  let p : ContinuousMonoidHom G (Fin n → Circle) :=
    ⟨MonoidHom.pi (fun j => (b j).toMonoidHom),continuous_pi fun j => (b j).continuous⟩
  refine ⟨n,b,k,torus_surjective_of_no_integer_relation p ?_,?_⟩
  · intro l hl
    have he : ∑ j, l j • B j = 0 := by
      apply Subtype.ext
      apply Additive.toMul.injective
      apply ContinuousMonoidHom.ext
      intro x
      exact (evaluate_character_sum D B l x).trans (hl x)
    exact fun j => linearIndependent_iff'.mp B.linearIndependent Finset.univ l he j (Finset.mem_univ j)
  · intro i x
    have he := evaluate_character_sum D B (k i) x
    have hrepr : ∑ j, k i j • B j = d i := B.sum_repr (d i)
    rw [hrepr] at he
    exact he

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

noncomputable section

/-- A finite-order continuous circle character on a connected group is
trivial. Its complex image is connected and lies in a finite root set. -/
theorem connected_character_torsion_free {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ConnectedSpace G] (χ : ContinuousMonoidHom G Circle) (n : ℕ) (hn : 0 < n) (hχ : χ^n = 1) : χ = 1 := by
  let f (g : G) := (χ g:ℂ)
  have hc : Continuous f := continuous_subtype_val.comp χ.continuous
  have hf : (range f).Finite := (Polynomial.nthRootsFinset n (1:ℂ)).finite_toSet.subset (by
    rintro _ ⟨g,rfl⟩
    apply (Polynomial.mem_nthRootsFinset hn (1:ℂ)).mpr
    change ((χ g:ℂ))^n = 1
    rw [←Circle.coe_pow,←ContinuousMonoidHom.pow_apply,hχ]
    rfl)
  have hsub : (range f).Subsingleton := not_nontrivial_iff.mp fun h =>
    (isConnected_range hc).isPreconnected.infinite_of_nontrivial h hf
  apply ContinuousMonoidHom.ext
  intro g
  apply Subtype.ext
  have he := hsub (mem_range_self g) (mem_range_self (1:G))
  simpa [f] using he

/-- Finitely many vertical characters of a compact connected group
factor into integer monomials of one surjective full-torus coordinate. -/
theorem connected_finite_torus_coordinates {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G] {ι : Type*} [Fintype ι]
    (χ : ι → ContinuousMonoidHom G Circle) :
    ∃ (n : ℕ) (b : Fin n → ContinuousMonoidHom G Circle) (k : ι → Fin n → ℤ),
      Surjective (fun x : G => fun j => b j x) ∧ ∀ i x, χ i x = ∏ j, b j x ^ k i j :=
  finite_free_character_coordinates connected_character_torsion_free χ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

abbrev AbelianQuadraticCover.characterQuotientCocycle (A : AbelianQuadraticCover T S)
    (F : Finset (ContinuousMonoidHom A.Fiber Circle)) :=
  A.cocycle.mapHom (finiteCharacterProjection F) (finiteCharacterProjection_haar F).measurable

abbrev AbelianQuadraticCover.characterQuotientSystem (A : AbelianQuadraticCover T S)
    (F : Finset (ContinuousMonoidHom A.Fiber Circle)) :=
  (A.characterQuotientCocycle F).groupLift (compactHaarProbability (FiniteCharacterImage F))

/-- Evaluation gives a genuine probability factor for each finite set of
characters, commuting with every signed time at every point. -/
theorem AbelianQuadraticCover.characterQuotient_factor (A : AbelianQuadraticCover T S)
    (F : Finset (ContinuousMonoidHom A.Fiber Circle)) :
    let p := Prod.map (id : X → X) (finiteCharacterProjection F)
    MeasurePreserving p (μ.prod (compactHaarProbability A.Fiber)) (μ.prod (compactHaarProbability (FiniteCharacterImage F))) ∧
    ∀ k z, p ((A.cocycle.groupLift (compactHaarProbability A.Fiber)).shift k z) =
      (A.characterQuotientSystem F).shift k (p z) :=
  ⟨(MeasurePreserving.id μ).prod (finiteCharacterProjection_haar F),fun _ _ => Prod.ext rfl (map_mul _ _ _)⟩

/-- The finite-character factor retains ergodicity, order two and all three
cube edge symmetries. Its fiber is connected and closed in a finite torus. -/
theorem AbelianQuadraticCover.characterQuotient_properties (A : AbelianQuadraticCover T S)
    (F : Finset (ContinuousMonoidHom A.Fiber Circle)) :
    ConnectedSpace (FiniteCharacterImage F) ∧
    Ergodic ((A.characterQuotientSystem F).shift 1) (μ.prod (compactHaarProbability (FiniteCharacterImage F))) ∧
    cornerFactor 3 (A.characterQuotientSystem F) = (inferInstance : MeasurableSpace (X × FiniteCharacterImage F)) ∧
    HasThreePhaseEdges T (A.characterQuotientCocycle F) (compactHaarProbability (FiniteCharacterImage F)) := by
  let : ConnectedSpace A.Fiber := A.fiber_connected
  obtain ⟨hp,ht⟩ := A.characterQuotient_factor F
  have hd (k : ℤ) := ae_of_all (μ.prod (compactHaarProbability A.Fiber)) (ht k)
  refine ⟨finiteCharacterImage_connected F,ergodic_ae_factor hp A.ergodic
    ((A.characterQuotientSystem F).preserves 1).measurable (hd 1),?_,?_⟩
  · apply cornerFactor_eq_of_measurable_ae_factor _ _ 2 hp hd
    rw [A.order]
    exact hp.measurable
  · exact three_phase_edges_mapHom T A.cocycle _ _ (finiteCharacterMap F).rangeRestrict_surjective
      (finiteCharacterProjection_haar F) A.edges

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set

noncomputable section

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

def tupleCharacterMap {n : ℕ} (b : Fin n → ContinuousMonoidHom G Circle) :
    ContinuousMonoidHom G (Fin n → Circle) :=
  ⟨MonoidHom.pi (fun j => (b j).toMonoidHom),continuous_pi fun j => (b j).continuous⟩

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- Every finite coordinate quotient of the actual quadratic fiber is
parametrized by a full torus with a surjective system of independent
characters. All requested coordinates are read through a continuous homomorphism. -/
theorem AbelianQuadraticCover.full_torus_coordinates (A : AbelianQuadraticCover T S)
    (F : Finset (ContinuousMonoidHom A.Fiber Circle)) :
    ∃ (n : ℕ) (b : Fin n → ContinuousMonoidHom A.Fiber Circle)
      (σ : ContinuousMonoidHom (Fin n → Circle) (FiniteCharacterImage F)),
      Surjective (tupleCharacterMap b) ∧ ∀ v, σ (tupleCharacterMap b v) = finiteCharacterProjection F v := by
  classical
  have ht (χ : ContinuousMonoidHom A.Fiber Circle) (n : ℕ) (hn : 0 < n) (he : χ^n = 1) : χ = 1 := by
    have ht := A.finite_order_character_trivial χ.toMonoidHom χ.continuous hn
      (MonoidHom.ext (fun g => by
        rw [MonoidHom.pow_apply,MonoidHom.one_apply]
        change χ g ^ n = (1 : ContinuousMonoidHom A.Fiber Circle) g
        rw [← ContinuousMonoidHom.pow_apply,he]))
    exact ContinuousMonoidHom.ext (fun g => DFunLike.congr_fun ht g)
  obtain ⟨n,b,k,hb,hk⟩ := finite_free_character_coordinates ht (fun i : F => i.val)
  let p := tupleCharacterMap b
  let r (z : Fin n → Circle) (i : F) := ∏ j, z j ^ k i j
  have hr (v : A.Fiber) : r (p v) = finiteCharacterMap F v := funext (fun i => (hk i v).symm)
  have hm (z : Fin n → Circle) : r z ∈ (finiteCharacterMap F).range := by
    obtain ⟨v,hv⟩ := hb z
    exact ⟨v,hv ▸ (hr v).symm⟩
  let σ : ContinuousMonoidHom (Fin n → Circle) (FiniteCharacterImage F) := {
    toFun z := ⟨r z,hm z⟩
    map_one' := Subtype.ext (funext (fun i => by simp [r]))
    map_mul' := fun x y => Subtype.ext (funext (fun i => by simp [r,mul_zpow,Finset.prod_mul_distrib]))
    continuous_toFun := (continuous_pi (fun i : F => continuous_finsetProd _ (fun j _ => (continuous_apply j).zpow (k i j)))).subtype_mk _ }
  exact ⟨n,b,σ,hb,fun v => Subtype.ext (hr v)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Y W H : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  [CommGroup H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W}
  {S : StationaryIntAction X μ} {R : StationaryIntAction W ζ}

/-- An actual quotient of an adjacent structure group whose generator
descends up to gauge gives an ergodic canonical Haar layer on the lower
factor. The displayed quotient and gauge give its factor map. -/
theorem AbelianCornerCover.gauged_quotient_layer {d : ℕ} (A : AbelianCornerCover d S R)
    (B : StationaryIntAction Y η) (p : X → Y) (hp : MeasurePreserving p μ η)
    (hpt : ∀ n, p ∘ S.shift n =ᵐ[μ] B.shift n ∘ p)
    (π : ContinuousMonoidHom A.Fiber H) (hπ : Surjective π) (b : X → H) (hb : Measurable b)
    (D : StrictFactorCocycle B mY H)
    (hD : ∀ᵐ x ∂μ, π (A.cocycle.val 1 x) = D.val 1 (p x)*(b (S.shift 1 x)/b x)) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let Q := D.groupLift (compactHaarProbability H)
    let P (z : X × A.Fiber) := (p z.1,(b z.1)⁻¹*π z.2)
    MeasurePreserving P (μ.prod (compactHaarProbability A.Fiber)) (η.prod (compactHaarProbability H)) ∧
      (∀ n, P ∘ E.shift n =ᵐ[μ.prod (compactHaarProbability A.Fiber)] Q.shift n ∘ P) ∧
      Ergodic (Q.shift 1) (η.prod (compactHaarProbability H)) ∧
      cornerFactor (d+1) B = mY ∧ cornerFactor (d+2) Q = (inferInstance : MeasurableSpace (Y × H)) ∧
      ∀ j < d+1, ∀ f : UnitObservation (Y × H), ∃ g : UnitObservation Y,
        (cornerProjection (j+1) Q f).val =ᵐ[η.prod (compactHaarProbability H)] g.val ∘ Prod.fst := by
  intro E Q P
  have hP : MeasurePreserving P _ _ := gauged_projection_preserves_haar hp π hπ (fun x => (b x)⁻¹) hb.inv
  have hfst : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  have hP₁ : ∀ᵐ z ∂μ.prod (compactHaarProbability A.Fiber), P (E.shift 1 z) = Q.shift 1 (P z) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae (hpt 1),hfst.quasiMeasurePreserving.ae hD] with z h ht
    apply Prod.ext h
    change (b (S.shift 1 z.1))⁻¹*π (A.cocycle.val 1 z.1*z.2) = D.val 1 (p z.1)*((b z.1)⁻¹*π z.2)
    rw [map_mul,ht]
    calc
      _ = ((b (S.shift 1 z.1))⁻¹*b (S.shift 1 z.1))*(D.val 1 (p z.1)*((b z.1)⁻¹*π z.2)) := by
        simp only [div_eq_mul_inv]; ac_rfl
      _ = _ := by rw [inv_mul_cancel,one_mul]
  have hPt (n : ℤ) : P ∘ E.shift n =ᵐ[μ.prod (compactHaarProbability A.Fiber)] Q.shift n ∘ P :=
    (E.intertwines_all_of_one Q P hP₁).mono fun _ h => h n
  have hQ := ergodic_ae_factor hP A.ergodic (Q.preserves 1).measurable hP₁
  have hS := ergodic_ae_factor hfst A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  have hB := ergodic_ae_factor hp hS (B.preserves 1).measurable (hpt 1)
  have hbo := cornerFactor_eq_of_measurable_ae_factor S B d hp hpt (A.base_order.symm ▸ hp.measurable)
  have hqo := cornerFactor_eq_of_measurable_ae_factor E Q (d+1) hP hPt (A.order.symm ▸ hP.measurable)
  have hobs (χ : H →* Circle) (hc : Continuous χ) (hh : HasCubePhase B d (fun y => χ (D.val 1 y))) : χ = 1 := by
    have hr := hasCubePhase_pullback_ae S B d p hp hpt (fun y => χ (D.val 1 y)) hh
    have he : ∀ᵐ x ∂μ, χ (π (A.cocycle.val 1 x)) = χ (D.val 1 (p x))*(χ (b (S.shift 1 x))/χ (b x)) :=
      hD.mono fun x h => by rw [h,map_mul,map_div]
    have hχ := A.character_trivial_of_lower_type (χ.comp π.toMonoidHom) (hc.comp π.continuous)
      ((hasCubePhase_iff_of_ae_gauge S d _ _ (χ ∘ b) (hc.measurable.comp hb) he).mp hr)
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hπ y
    exact DFunLike.congr_fun hχ x
  obtain ⟨l,hl,hL⟩ := lower_skew_factor_code_on_base D hB d hbo hobs
  exact ⟨hP,hPt,hQ,hbo,hqo,lower_projections_of_skew_code D d l hl hL⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {B R : BorelStationarySystem} {d : ℕ}

/-- The full torus coordinate, its gauge on the whole base, and the lower
stage from which the adjusted multiplier can be read. -/
structure VerticalTorusStage (A : AbelianCornerCover.{0} d B.action R.action)
    (P : ToralFactorApproximation d B.action) where
  dim : ℕ
  characters : Fin dim → ContinuousMonoidHom A.Fiber Circle
  onto : Surjective (tupleCharacterMap characters)
  level : ℕ
  adjusted : B.Space → Fin dim → Circle
  adapted : Measurable[P.filtration level] adjusted
  gauge : B.Space → Fin dim → Circle
  measurable_gauge : Measurable gauge
  equation : ∀ᵐ x ∂B.law, tupleCharacterMap characters (A.cocycle.val 1 x) =
    adjusted x*(gauge (B.action.shift 1 x)/gauge x)

variable {A : AbelianCornerCover.{0} d B.action R.action} {P : ToralFactorApproximation d B.action}

def VerticalTorusStage.coordinate (L : VerticalTorusStage A P) (z : B.Space × A.Fiber) : Fin L.dim → Circle :=
  (L.gauge z.1)⁻¹*tupleCharacterMap L.characters z.2

def VerticalTorusStage.observe (L : VerticalTorusStage A P) (z : B.Space × A.Fiber) :
    (P.stage L.level).model.Space × (Fin L.dim → Circle) :=
  ((P.stage L.level).observe z.1,L.coordinate z)

theorem VerticalTorusStage.measurable_coordinate (L : VerticalTorusStage A P) : Measurable L.coordinate :=
  (L.measurable_gauge.comp measurable_fst).inv.mul ((tupleCharacterMap L.characters).continuous.measurable.comp measurable_snd)

theorem VerticalTorusStage.measurable_observe (L : VerticalTorusStage A P) : Measurable L.observe :=
  ((P.stage L.level).projects.measurable.comp measurable_fst).prodMk L.measurable_coordinate

/-- Simultaneously retain any requested finite family of original
characters in one full torus stage via explicit integer monomials. -/
theorem exists_vertical_torus_stage {k : ℕ} (A : AbelianCornerCover.{0} (k+1) B.action R.action)
    (H : CanonicalHaarTower (k+1) B) (P : ToralFactorApproximation (k+1) B.action)
    {ι : Type*} [Fintype ι] (χ : ι → ContinuousMonoidHom A.Fiber Circle) :
    ∃ (L : VerticalTorusStage A P) (e : ι → Fin L.dim → ℤ),
      ∀ i x, χ i x = ∏ j, L.characters j x ^ e i j := by
  let : ConnectedSpace A.Fiber := A.positive_fiber_connected k
  obtain ⟨n,b,e,hb,hef⟩ := connected_finite_torus_coordinates χ
  let π := tupleCharacterMap b
  let q (x : B.Space) := π (A.cocycle.val 1 x)
  have hπ : MeasurePreserving Prod.fst (B.law.prod (compactHaarProbability A.Fiber)) B.law := measurePreserving_fst
  have hB := ergodic_ae_factor hπ A.ergodic (B.action.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  have ho : cornerFactor (k+3) B.action = B.measurable := le_antisymm (cornerFactor_le _ _) (by
    conv_lhs => rw [←A.base_order]
    exact cornerFactor_le_succ (k+2) B.action)
  have ht (j : Fin n) : HasCubePhase B.action (k+2) (fun x => q x j) := by
    obtain ⟨f,hf,hft⟩ := A.character_type (b j).toMonoidHom (b j).continuous
    exact ⟨f,hf,hft.mono fun _ hh => hh 1⟩
  obtain ⟨N,s,g,hs,hg,h⟩ := tower_torus_finite_stage B H hB k ho P.filtration P.invariant P.generates_phases
    q (π.continuous.measurable.comp (A.cocycle.measurable 1)) ht
  exact ⟨⟨n,b,hb,N,s,hs,g,hg,h⟩,e,hef⟩

/-- The vertical data defines a genuine toral factor, with exactly the
completed pullback field of its displayed base and gauged coordinates. -/
theorem VerticalTorusStage.realizes (L : VerticalTorusStage A P) :
    ∃ Q : FiniteToralFactor (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber)),
      Q.field = completedFactorField (B.law.prod (compactHaarProbability A.Fiber)) L.observe := by
  let N := P.stage L.level
  obtain ⟨s,hs,he⟩ := completedFactor_version N.observe L.adjusted L.adapted
  let C (j : Fin L.dim) := circleCocycleOfGenerator N.model.action (fun y => s y j) ((measurable_pi_apply j).comp hs)
  let D : StrictFactorCocycle N.model.action N.model.measurable (Fin L.dim → Circle) := {
    val k y j := (C j).val k y
    measurable k := Measurable.of_eval (fun j => (C j).measurable k)
    add k l y := funext (fun j => (C j).add k l y) }
  have hD (y : N.model.Space) : D.val 1 y = s y := funext fun j =>
    congrFun (circleCocycleOfGenerator_one N.model.action (fun y => s y j) _) y
  let E := D.groupLift (compactHaarProbability (Fin L.dim → Circle))
  let M := BorelStationarySystem.ofAction E
  obtain ⟨hp,ht,hE,hbo,heo,hlo⟩ := A.gauged_quotient_layer N.model.action N.observe N.projects N.time
    (tupleCharacterMap L.characters) L.onto L.gauge L.measurable_gauge D (by
      filter_upwards [L.equation,he] with x hx hs'
      change L.adjusted x = s (N.observe x) at hs'
      rw [hD,←hs']; exact hx)
  let J : AbelianCornerCover.{0} d N.model.action M.action := {
    Fiber := Fin L.dim → Circle, cocycle := D, base_order := hbo, order := heo, lower_projects := hlo,
    ergodic := hE, observe := id, projects := MeasurePreserving.id _, time := fun _ => .rfl }
  let Q : FiniteToralFactor (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber)) :=
    { model := M, toral := .extend N.toral J L.dim (MulEquiv.refl _) continuous_id continuous_id,
      observe := L.observe, projects := hp, time := ht }
  exact ⟨Q,rfl⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : StationaryIntAction X μ}

/-- A finite tuple of relative eigenfunctions is captured beyond a
prescribed toral stage when its multiplier is read at that stage. -/
theorem ToralFactorApproximation.capture_after {d : ℕ} (P : ToralFactorApproximation d T)
    (hT : Ergodic (T.shift 1) μ) (i : ℕ) {ι : Type*} [Fintype ι] (f a : X → ι → Circle)
    (hf : Measurable f) (ha : Measurable[P.filtration i] a)
    (he : ∀ᵐ x ∂μ, f (T.shift 1 x) = a x*f x) :
    ∃ (N : ℕ) (r : (P.stage N).model.Space → ι → Circle), i ≤ N ∧ Measurable r ∧
      f =ᵐ[μ] r ∘ (P.stage N).observe := by
  let ℋ : Filtration ℕ mX := ⟨fun n => P.filtration (i+n),
    fun _ _ h => P.increasing (Nat.add_le_add_left h i),fun _ => inf_le_left⟩
  have hlim : (⨆ n, ℋ n) = mX := le_antisymm (iSup_le ℋ.le) (by
    calc
      mX = ⨆ n, (P.stage n).field := P.generates.symm
      _ ≤ ⨆ n, ℋ n := iSup_le fun n => (P.increasing (Nat.le_add_left n i)).trans (le_iSup ℋ n))
  let F (j : ι) (x : X) := f x j
  let A (j : ι) (x : X) := a x j
  have hF (j : ι) : Measurable (F j) := (measurable_pi_apply j).comp hf
  obtain ⟨n,u,hu,heq⟩ := finite_relative_eigenphases_captured T hT ℋ (fun n k => P.invariant (i+n) k)
    F A hF (fun j n => ((measurable_pi_apply j).comp ha).mono (P.increasing (Nat.le_add_right i n)) le_rfl)
    (fun j => he.mono fun x hx => congrFun hx j) (fun j => by
      rw [hlim]; exact (measurable_subtype_coe.comp (hF j)).aestronglyMeasurable)
  obtain ⟨r,hr,hur⟩ := completedFactor_version (P.stage (i+n)).observe u hu
  have hfu : f =ᵐ[μ] u := heq.mono fun _ h => (funext h).symm
  exact ⟨i+n,r,Nat.le_add_right i n,hr,hfu.trans hur⟩

/-- Integer monomials in full torus coordinates as a continuous homomorphism. -/
def torusMonomials {n m : ℕ} (e : Fin m → Fin n → ℤ) :
    ContinuousMonoidHom (Fin n → Circle) (Fin m → Circle) where
  toFun z i := ∏ j, z j ^ e i j
  map_one' := funext fun i => by simp
  map_mul' a b := funext fun i => by simp [mul_zpow,Finset.prod_mul_distrib]
  continuous_toFun := continuous_pi fun i => continuous_finsetProd _ fun j _ => (continuous_apply j).zpow (e i j)

/-- The ratio of two gauges has the ratio of their adjusted multipliers
as its cocycle, with the order dictated by the coordinate convention. -/
theorem gauge_ratio_from_equal_multipliers {G : Type*} [CommGroup G] {a b u v x y : G}
    (h : a*(u/x) = b*(v/y)) : v/u = (a/b)*(y/x) := by
  rw [←mul_div_assoc,←mul_div_assoc,div_eq_div_iff_mul_eq_mul] at h
  rw [div_mul_div_comm,div_eq_div_iff_mul_eq_mul]
  calc
    _ = (b*v)*x := by ac_rfl
    _ = (a*u)*y := h.symm
    _ = _ := by ac_rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {B R : BorelStationarySystem} {d : ℕ}
  {A : AbelianCornerCover.{0} d B.action R.action} {P : ToralFactorApproximation d B.action}

def VerticalTorusStage.raiseLevel (L : VerticalTorusStage A P) (N : ℕ) (h : L.level ≤ N) : VerticalTorusStage A P :=
  { L with level := N, adapted := L.adapted.mono (P.increasing h) le_rfl }

abbrev VerticalTorusStage.field (L : VerticalTorusStage A P) : MeasurableSpace (B.Space × A.Fiber) :=
  completedFactorField (B.law.prod (compactHaarProbability A.Fiber)) L.observe

/-- When a new torus projects onto the old coordinates, the defect
between the two choices of gauge is a relative eigenfunction. Enlarging
only the new base stage gives an actual inclusion of completed fields. -/
theorem VerticalTorusStage.refine_level (L J : VerticalTorusStage A P)
    (M : ContinuousMonoidHom (Fin J.dim → Circle) (Fin L.dim → Circle))
    (hM : ∀ g, tupleCharacterMap L.characters g = M (tupleCharacterMap J.characters g)) (n : ℕ) :
    ∃ (N : ℕ) (hN : J.level ≤ N), n ≤ N ∧ L.field ≤ (J.raiseLevel N hN).field := by
  let i := max n (max L.level J.level)
  have hi : n ≤ i := le_max_left _ _
  have hL : L.level ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hJ : J.level ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  let f (x : B.Space) := M (J.gauge x)/L.gauge x
  let a (x : B.Space) := L.adjusted x/M (J.adjusted x)
  have hf : Measurable f := (M.continuous.measurable.comp J.measurable_gauge).div L.measurable_gauge
  have ha : Measurable[P.filtration i] a := (L.adapted.mono (P.increasing hL) le_rfl).div
    (M.continuous.measurable.comp (J.adapted.mono (P.increasing hJ) le_rfl))
  have he : ∀ᵐ x ∂B.law, f (B.action.shift 1 x) = a x*f x := by
    filter_upwards [L.equation,J.equation] with x hx hy
    apply gauge_ratio_from_equal_multipliers
    calc
      _ = tupleCharacterMap L.characters (A.cocycle.val 1 x) := hx.symm
      _ = M (tupleCharacterMap J.characters (A.cocycle.val 1 x)) := hM _
      _ = _ := by rw [hy,map_mul,map_div]
  have hπ : MeasurePreserving Prod.fst (B.law.prod (compactHaarProbability A.Fiber)) B.law := measurePreserving_fst
  have hB := ergodic_ae_factor hπ A.ergodic (B.action.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  obtain ⟨N,r,hN,hr,heq⟩ := P.capture_after hB i f a hf ha he
  have hN' := hJ.trans hN
  let J' := J.raiseLevel N hN'
  have hv : Measurable[P.filtration N] (P.stage L.level).observe :=
    (completedFactor_observation _ (P.stage L.level).projects.measurable).mono (P.increasing (hL.trans hN)) le_rfl
  let : Nonempty (P.stage L.level).model.Space := nonempty_of_isProbabilityMeasure (P.stage L.level).model.law
  obtain ⟨u,hu,heu⟩ := completedFactor_version (P.stage N).observe _ hv
  let D (z : (P.stage N).model.Space × (Fin J.dim → Circle)) := (u z.1,r z.1*M z.2)
  have hD : Measurable D := (hu.comp measurable_fst).prodMk ((hr.comp measurable_fst).mul (M.continuous.measurable.comp measurable_snd))
  refine ⟨N,hN',hi.trans hN,completedFactor_mono D hD ?_⟩
  filter_upwards [hπ.quasiMeasurePreserving.ae heu,hπ.quasiMeasurePreserving.ae heq] with z hz hfz
  apply Prod.ext hz
  change (L.gauge z.1)⁻¹*tupleCharacterMap L.characters z.2 =
    r ((P.stage N).observe z.1)*M ((J.gauge z.1)⁻¹*tupleCharacterMap J.characters z.2)
  change M (J.gauge z.1)/L.gauge z.1 = r ((P.stage N).observe z.1) at hfz
  rw [←hfz,hM,map_mul,map_inv,div_eq_mul_inv]
  calc
    _ = (L.gauge z.1)⁻¹*(M (J.gauge z.1)*(M (J.gauge z.1))⁻¹)*M (tupleCharacterMap J.characters z.2) := by rw [mul_inv_cancel,mul_one]
    _ = _ := by ac_rfl

/-- Insert one prescribed vertical test into a compatible physical stage,
while also moving beyond a prescribed lower-factor level. -/
theorem next_vertical_torus_stage {k : ℕ} {A : AbelianCornerCover.{0} (k+1) B.action R.action}
    (H : CanonicalHaarTower (k+1) B) {P : ToralFactorApproximation (k+1) B.action}
    (L : VerticalTorusStage A P) (χ : ContinuousMonoidHom A.Fiber Circle) (n : ℕ) :
    ∃ (K : VerticalTorusStage A P) (e : Fin K.dim → ℤ), n ≤ K.level ∧ L.field ≤ K.field ∧
      ∀ g, χ g = ∏ j, K.characters j g ^ e j := by
  classical
  let v : (Fin L.dim ⊕ Unit) → ContinuousMonoidHom A.Fiber Circle := Sum.elim L.characters (fun _ => χ)
  obtain ⟨J,e,he⟩ := exists_vertical_torus_stage A H P v
  let M := torusMonomials (fun i => e (Sum.inl i))
  obtain ⟨N,hN,hn,hl⟩ := L.refine_level J M (fun g => funext fun i => he (Sum.inl i) g) n
  exact ⟨J.raiseLevel N hN,e (Sum.inr ()),hn,hl,he (Sum.inr ())⟩

end

end OddLogChowla

end
