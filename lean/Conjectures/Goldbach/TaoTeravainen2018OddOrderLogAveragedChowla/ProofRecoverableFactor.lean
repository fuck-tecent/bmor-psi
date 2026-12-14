import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests

section

namespace OddLogChowla

open Set MeasureTheory Filter
open scoped Topology MeasureTheory

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem measure_eq_of_tensor_tests {ρ σ : Measure (X × Y)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ (a : UnitObservation X) (b : UnitObservation Y),
      (∫ z, a z.1*b z.2 ∂ρ) = ∫ z, a z.1*b z.2 ∂σ) : ρ = σ := by
  apply Measure.ext_prod
  intro s t hs ht
  have he (ν : Measure (X × Y)) :
      (∫ z, (UnitObservation.indicatorOne s hs) z.1*(UnitObservation.indicatorOne t ht) z.2 ∂ν) = ν.real (s ×ˢ t) := by
    rw [←integral_indicator_one (hs.prod ht)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ t <;> simp [UnitObservation.indicatorOne,Set.indicator,Set.mem_prod,hx,hy]
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  exact (he ρ).symm.trans ((h _ _).trans (he σ))

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem tendsto_relativeSquare_product (T : StationaryIntAction X μ) (f g : UnitObservation X) :
    Tendsto (fun N => windowMean N (fun k : ℕ => ∫ x, f x * g (T.shift k x) ∂μ)) atTop
      (𝓝 (∫ z : X × X, f z.1*g z.2 ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))) := by
  let K := T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  have hf := boundedReal_memLp_two (μ := μ) f.measurable.aestronglyMeasurable f.unit
  have hg := boundedReal_memLp_two (μ := μ) g.measurable.aestronglyMeasurable g.unit
  let u := K.orthogonalProjectionOnto (hf.toLp f)
  let v := K.orthogonalProjectionOnto (hg.toLp g)
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  have hp : inner ℝ (hf.toLp f) (v : Lp ℝ 2 μ) = inner ℝ (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ) :=
    (K.inner_orthogonalProjectionOnto_eq_of_mem_right v (hf.toLp f)).symm.trans (K.coe_inner u v)
  have hfg : Integrable (fun z : X × X => f z.1*g z.2) (relativeSquare μ hm) :=
    ((f.pullback Prod.fst measurable_fst).mul (g.pullback Prod.snd measurable_snd)).integrable
  have hval : inner ℝ (hf.toLp f) (v : Lp ℝ 2 μ) = ∫ z : X × X, f z.1*g z.2 ∂relativeSquare μ hm := by
    rw [hp,L2.inner_def,integral_relativeSquare_mul μ hm f.integrable g.integrable hfg]
    apply integral_congr_ae
    have hu : ((u : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] μ[f.val | MeasurableSpace.invariants (T.shift 1)] := koopman_projection_ae_condExp T hf
    have hv : ((v : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] μ[g.val | MeasurableSpace.invariants (T.shift 1)] := koopman_projection_ae_condExp T hg
    filter_upwards [hu,hv] with x hx hy
    simp only [Real.inner_apply,hx,hy]
  rw [←hval]
  exact tendsto_crossCorrelation_projection T hf hg

/-- Almost-sure factor maps preserve the actual square over the invariant field.
Separate exceptional null sets for each iterate suffice in the ergodic averages. -/
theorem relativeSquare_map_ae_factor [StandardBorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν) (p : X → Y) (hp : MeasurePreserving p μ ν)
    (hcomm : ∀ t : ℕ, ∀ᵐ x ∂μ, p (T.shift t x) = S.shift t (p x)) :
    MeasurePreserving (Prod.map p p) (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))
      (relativeSquare ν (MeasurableSpace.invariants_le (S.shift 1))) := by
  let ρ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  let σ := relativeSquare ν (MeasurableSpace.invariants_le (S.shift 1))
  let m := Prod.map p p
  have hm : Measurable m := hp.measurable.prodMap hp.measurable
  refine ⟨hm,measure_eq_of_tensor_tests fun a b => ?_⟩
  change (∫ z : Y × Y, a z.1*b z.2 ∂ρ.map m) = ∫ z : Y × Y, a z.1*b z.2 ∂σ
  rw [integral_map (μ := ρ) (φ := m) (f := fun z : Y × Y => a z.1*b z.2) hm.aemeasurable ((a.measurable.comp measurable_fst).mul (b.measurable.comp measurable_snd)).aestronglyMeasurable]
  have he (k : ℕ) : (∫ x, a (p x) * b (p (T.shift k x)) ∂μ) = ∫ y, a y*b (S.shift k y) ∂ν := by
    have h := integral_map (μ := μ) (f := fun y => a y*b (S.shift k y)) hp.measurable.aemeasurable
      (a.measurable.mul (b.measurable.comp (S.preserves _).measurable)).aestronglyMeasurable
    rw [hp.map_eq] at h
    refine (integral_congr_ae ?_).trans h.symm
    exact (hcomm k).mono fun x hx => congrArg (fun y => a (p x) * b y) hx
  have hsource := tendsto_relativeSquare_product T (a.pullback p hp.measurable) (b.pullback p hp.measurable)
  change Tendsto (fun N => windowMean N (fun k : ℕ => ∫ x, a (p x)*b (p (T.shift k x)) ∂μ)) _
    (𝓝 (∫ z : X × X, a (p z.1)*b (p z.2) ∂ρ)) at hsource
  simp only [he] at hsource
  exact tendsto_nhds_unique hsource (tendsto_relativeSquare_product S a b)

theorem relativeSquare_map_factor [StandardBorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν) (p : X → Y) (hp : MeasurePreserving p μ ν)
    (hcomm : ∀ t : ℕ, ∀ x, p (T.shift t x) = S.shift t (p x)) :
    MeasurePreserving (Prod.map p p) (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))
      (relativeSquare ν (MeasurableSpace.invariants_le (S.shift 1))) :=
  relativeSquare_map_ae_factor T S p hp (fun t => ae_of_all _ (hcomm t))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter
open scoped MeasureTheory

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- The two coordinates of a relative square agree almost surely on each bounded
observable of the conditioning factor. -/
theorem relativeSquare_agree_on_factor (hm : m ≤ mX) (g : UnitObservation X) (hg : Measurable[m] g.val) :
    (fun z : X × X => g z.1) =ᵐ[relativeSquare μ hm] fun z => g z.2 := by
  let ρ := relativeSquare μ hm
  let a := g.pullback (Prod.fst : X × X → X) measurable_fst
  let b := g.pullback (Prod.snd : X × X → X) measurable_snd
  have hfst : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst,relativeSquare_map_fst μ hm⟩
  have hsnd : MeasurePreserving Prod.snd ρ μ := ⟨measurable_snd,relativeSquare_map_snd μ hm⟩
  have he (p : X × X → X) (hp : MeasurePreserving p ρ μ) :
      (∫ z, g (p z) * g (p z) ∂ρ) = ∫ x, g x*g x ∂μ := by
    have h := integral_map (μ := ρ) (f := (g.mul g).val) hp.measurable.aemeasurable (g.mul g).measurable.aestronglyMeasurable
    rw [hp.map_eq] at h
    exact h.symm
  have hab : (∫ z, a z*b z ∂ρ) = ∫ x, g x*g x ∂μ := by
    apply (integral_relativeSquare_mul μ hm g.integrable g.integrable ((a.mul b).integrable (μ := ρ))).trans
    rw [condExp_of_stronglyMeasurable hm hg.stronglyMeasurable g.integrable]
  let A := a.mul a
  let B := b.mul b
  let C := a.mul b
  have hA : (∫ z, A z ∂ρ) = ∫ x, g x*g x ∂μ := he _ hfst
  have hB : (∫ z, B z ∂ρ) = ∫ x, g x*g x ∂μ := he _ hsnd
  have hC : (∫ z, C z ∂ρ) = ∫ x, g x*g x ∂μ := hab
  have hi : Integrable (fun z => A z+B z-2*C z) ρ :=
    (A.integrable.add B.integrable).sub (C.integrable.const_mul 2)
  have hid : (fun z => (a z-b z)^2) = fun z => A z+B z-2*C z := by
    funext z
    change (a z-b z)^2 = a z*a z+b z*b z-2*(a z*b z)
    ring
  have hzero : (∫ z, (a z-b z)^2 ∂ρ) = 0 := by
    have hAB : Integrable (fun z => A z+B z) ρ := A.integrable.add B.integrable
    have h2C : Integrable (fun z => 2*C z) ρ := C.integrable.const_mul 2
    rw [hid,integral_sub hAB h2C,
      integral_add A.integrable B.integrable,integral_const_mul,hA,hB,hC]
    ring
  have hboth := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (a z-b z)) (hid ▸ hi)).mp hzero
  exact hboth.mono fun z hz => sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hz)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The last face transformation of the relative square moves its right coordinate. -/
def StationaryIntAction.rightFace (T : StationaryIntAction X μ) : StationaryIntAction (X × X)
    (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))) where
  shift k := Prod.map id (T.shift k)
  shift_zero z := by rcases z with ⟨x,y⟩; simp [T.shift_zero]
  shift_add a b z := by rcases z with ⟨x,y⟩; simp [T.shift_add]
  preserves k := relativeSquare_preserves _ (MeasurePreserving.id μ) (T.preserves k)
    (fun _ _ => rfl) (T.preimage_invariant k)

/-- Host's relative-product fixed-space lemma. A bounded function invariant under the
right face equals a bounded function of the left coordinate, also in the nonergodic case. -/
theorem relativeSquare_fixed_right_eq_left (T : StationaryIntAction X μ) (H : UnitObservation (X × X))
    (hH : H.val ∘ T.rightFace.shift 1 =ᵐ[relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))] H.val) :
    ∃ G : UnitObservation X, H.val =ᵐ[relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))] G.val ∘ Prod.fst := by
  let ρ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  let : Nonempty (X × X) := nonempty_of_isProbabilityMeasure ρ
  let G := H.conditionalOn ρ Prod.fst
  let r := H.halfDiff (G.pullback Prod.fst measurable_fst)
  have hfst : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst,relativeSquare_map_fst μ _⟩
  have hsnd : MeasurePreserving Prod.snd ρ μ := ⟨measurable_snd,relativeSquare_map_snd μ _⟩
  have hr : r.val ∘ T.rightFace.shift 1 =ᵐ[ρ] r.val := by
    filter_upwards [hH] with z hz
    change (H (T.rightFace.shift 1 z)-G z.1)/2 = (H z-G z.1)/2
    change H (T.rightFace.shift 1 z) = H z at hz
    rw [hz]
  have hzero := ae_zero_of_rectangle_tests ρ r (fun a b => by
    let w := r.mul (a.pullback Prod.fst measurable_fst)
    have hw : w.val ∘ T.rightFace.shift 1 =ᵐ[ρ] w.val := by
      filter_upwards [hr] with z hz
      change r (T.rightFace.shift 1 z) * a z.1 = r z*a z.1
      change r (T.rightFace.shift 1 z) = r z at hz
      rw [hz]
    let B := b.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))
    have hdiag : (fun z : X × X => B z.1) =ᵐ[ρ] fun z => B z.2 :=
      relativeSquare_agree_on_factor _ B b.measurable.stronglyMeasurable.integral_condExpKernel.measurable
    calc
      (∫ z, r z*a z.1*b z.2 ∂ρ) = ∫ z, w z * B z.2 ∂ρ :=
        integral_fixed_weight_factor T T.rightFace Prod.snd hsnd rfl w b hw
      _ = ∫ z, r z*(a.mul B) z.1 ∂ρ := by
        apply integral_congr_ae
        filter_upwards [hdiag] with z hz
        change (r z*a z.1)*B z.2 = r z*(a z.1*B z.1)
        change B z.1 = B z.2 at hz
        rw [hz,mul_assoc]
      _ = 0 := integral_residual_pullback ρ μ Prod.fst hfst H (a.mul B))
  refine ⟨G,?_⟩
  filter_upwards [hzero] with z hz
  change (H z-G z.1)/2 = 0 at hz
  change H z = G z.1
  linarith only [hz]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A commuting integer action lifts to a simultaneous action on both copies of the relative square. -/
def StationaryIntAction.liftToCube (T B : StationaryIntAction X μ)
    (hcomm : ∀ k t x, B.shift k (T.shift t x) = T.shift t (B.shift k x)) :
    StationaryIntAction (X × X) (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))) where
  shift k := Prod.map (B.shift k) (B.shift k)
  shift_zero z := by rcases z with ⟨x,y⟩; simp [B.shift_zero]
  shift_add a b z := by rcases z with ⟨x,y⟩; simp [B.shift_add]
  preserves k := relativeSquare_map_factor T T (B.shift k) (B.preserves k) (fun t x => hcomm k t x)

/-- A cube's diagonal action and its faces that fix the distinguished vertex. The fixed
space theorem is propagated together with the actual measure-preserving transformations. -/
structure CornerSystem (X : Type u) [MeasurableSpace X] (μ : Measure X) where
  Space : Type u
  [spaceMeasurable : MeasurableSpace Space]
  [standard : StandardBorelSpace Space]
  measure : Measure Space
  [probability : IsProbabilityMeasure measure]
  diagonal : StationaryIntAction Space measure
  origin : Space → X
  preserves : MeasurePreserving origin measure μ
  Face : Type
  faceAction : Face → StationaryIntAction Space measure
  commutes : ∀ i a b z, (faceAction i).shift a (diagonal.shift b z) = diagonal.shift b ((faceAction i).shift a z)
  origin_fixed : ∀ i k z, origin ((faceAction i).shift k z) = origin z
  fixed : ∀ H : UnitObservation Space, (∀ i, H.val ∘ (faceAction i).shift 1 =ᵐ[measure] H.val) →
    ∃ g : UnitObservation X, H.val =ᵐ[measure] g.val ∘ origin

instance CornerSystem.spaceMeasurableInstance.{proofLevel1} :
    {X : Type proofLevel1} → [_inst : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → (self : CornerSystem X μ) → MeasurableSpace self.Space := @CornerSystem.spaceMeasurable
instance CornerSystem.standardInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} (self : CornerSystem X μ), StandardBorelSpace self.Space := @CornerSystem.standard
instance CornerSystem.probabilityInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} (self : CornerSystem X μ), MeasureTheory.IsProbabilityMeasure self.measure := @CornerSystem.probability

def CornerSystem.base (T : StationaryIntAction X μ) : CornerSystem X μ where
  Space := X
  measure := μ
  diagonal := T
  origin := id
  preserves := .id _
  Face := Empty
  faceAction i := i.elim
  commutes i := i.elim
  origin_fixed i := i.elim
  fixed H _ := ⟨H,Filter.EventuallyEq.rfl⟩

variable (C : CornerSystem X μ)

private def CornerSystem.successorFace (i : Option C.Face) : StationaryIntAction (C.Space × C.Space)
    (relativeSquare C.measure (MeasurableSpace.invariants_le (C.diagonal.shift 1))) :=
  match i with
  | none => C.diagonal.rightFace
  | some i => C.diagonal.liftToCube (C.faceAction i) (C.commutes i)

/-- Add a cube direction. Right-face fixedness recovers the first half. Invariance under
the other faces descends to that half through its measure-preserving marginal. -/
def CornerSystem.step : CornerSystem X μ where
  Space := C.Space × C.Space
  measure := relativeSquare C.measure (MeasurableSpace.invariants_le (C.diagonal.shift 1))
  diagonal := C.diagonal.cubeStep
  origin := C.origin ∘ Prod.fst
  preserves := C.preserves.comp ⟨measurable_fst,relativeSquare_map_fst C.measure _⟩
  Face := Option C.Face
  faceAction := C.successorFace
  commutes i a b z := by
    rcases z with ⟨x,y⟩
    cases i with
    | none =>
      change (_,C.diagonal.shift a (C.diagonal.shift b y)) = (_,C.diagonal.shift b (C.diagonal.shift a y))
      rw [←C.diagonal.shift_add,←C.diagonal.shift_add,add_comm a b]
      rfl
    | some i =>
      change ( (C.faceAction i).shift a (C.diagonal.shift b x), (C.faceAction i).shift a (C.diagonal.shift b y)) = _
      rw [C.commutes,C.commutes]
      rfl
  origin_fixed i k z := by cases i with | none => rfl | some i => exact C.origin_fixed i k z.1
  fixed H hH := by
    let ρ := relativeSquare C.measure (MeasurableSpace.invariants_le (C.diagonal.shift 1))
    have hp : MeasurePreserving Prod.fst ρ C.measure := ⟨measurable_fst,relativeSquare_map_fst C.measure _⟩
    obtain ⟨g,hg⟩ := relativeSquare_fixed_right_eq_left C.diagonal H (hH none)
    have hginv (i : C.Face) : g.val ∘ (C.faceAction i).shift 1 =ᵐ[C.measure] g.val := by
      let B := (C.faceAction i).shift 1
      let U := (C.successorFace (some i)).shift 1
      have hU : MeasurePreserving U ρ ρ := (C.successorFace (some i)).preserves 1
      have h := (hU.quasiMeasurePreserving.ae_eq_comp hg).symm.trans ((hH (some i)).trans hg)
      have hm : MeasurableSet {x | g (B x) = g x} :=
        measurableSet_eq_fun (g.measurable.comp ((C.faceAction i).preserves 1).measurable) g.measurable
      change ∀ᵐ x ∂C.measure, g (B x) = g x
      rw [←hp.map_eq]
      exact (ae_map_iff hp.measurable.aemeasurable hm).mpr h
    obtain ⟨f,hf⟩ := C.fixed g hginv
    exact ⟨f,hg.trans (hp.quasiMeasurePreserving.ae_eq_comp hf)⟩

/-- In any finite dimension, the functions fixed by all non-origin faces depend only on the origin. -/
def cornerSystem (d : ℕ) (T : StationaryIntAction X μ) : CornerSystem X μ :=
  (CornerSystem.step)^[d] (CornerSystem.base T)

theorem cornerSystem_fixed_iff (d : ℕ) (T : StationaryIntAction X μ) (H : UnitObservation (cornerSystem d T).Space) :
    (∀ i, H.val ∘ ((cornerSystem d T).faceAction i).shift 1 =ᵐ[(cornerSystem d T).measure] H.val) ↔
      ∃ g : UnitObservation X, H.val =ᵐ[(cornerSystem d T).measure] g.val ∘ (cornerSystem d T).origin := by
  let A := cornerSystem d T
  refine ⟨A.fixed H,?_⟩
  rintro ⟨g,hg⟩ i
  have h := ((A.faceAction i).preserves 1).quasiMeasurePreserving.ae_eq_comp hg
  have he : (g.val ∘ A.origin) ∘ (A.faceAction i).shift 1 = g.val ∘ A.origin :=
    funext fun z => congrArg g.val (A.origin_fixed i 1 z)
  change H.val ∘ (A.faceAction i).shift 1 =ᵐ[A.measure] (g.val ∘ A.origin) ∘ (A.faceAction i).shift 1 at h
  rw [he] at h
  exact h.trans hg.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def observationPairing (μ : Measure X) (u v : UnitObservation X) : ℝ := ∫ x, u x*v x ∂μ

theorem observationPairing_comm (μ : Measure X) (u v : UnitObservation X) :
    observationPairing μ u v = observationPairing μ v u := by simp only [observationPairing,mul_comm]

theorem observationPairing_congr {μ : Measure X} {u u' v v' : UnitObservation X}
    (hu : u.val =ᵐ[μ] u'.val) (hv : v.val =ᵐ[μ] v'.val) :
    observationPairing μ u v = observationPairing μ u' v' := integral_congr_ae (hu.mul hv)

theorem observationPairing_pullback {μ : Measure X} {ν : Measure Y} {p : Y → X} (hp : MeasurePreserving p ν μ)
    (u v : UnitObservation X) : observationPairing ν (u.pullback p hp.measurable) (v.pullback p hp.measurable) =
      observationPairing μ u v := by
  have h := integral_map (μ := ν) (f := (u.mul v).val) hp.measurable.aemeasurable (u.mul v).measurable.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

theorem observationPairing_conditional [StandardBorelSpace Y] [Nonempty Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {μ : Measure X} {p : Y → X} (hp : MeasurePreserving p ν μ) (u : UnitObservation Y) (v : UnitObservation X) :
    observationPairing ν u (v.pullback p hp.measurable) = observationPairing μ (u.conditionalOn ν p) v := by
  rw [observationPairing_comm ν,observationPairing_comm μ]
  exact integral_mul_conditionalOn ν μ p hp v u

theorem observations_ae_eq_of_pairings (μ : Measure X) [IsProbabilityMeasure μ] (u v : UnitObservation X)
    (hu : observationPairing μ u u = observationPairing μ u v)
    (hv : observationPairing μ v v = observationPairing μ u v) : u.val =ᵐ[μ] v.val := by
  have hU := boundedReal_memLp_two (μ := μ) u.measurable.aestronglyMeasurable u.unit
  have hV := boundedReal_memLp_two (μ := μ) v.measurable.aestronglyMeasurable v.unit
  let U := hU.toLp u.val
  let V := hV.toLp v.val
  have hUU : ‖U‖^2 = observationPairing μ u u := (real_inner_self_eq_norm_sq U).symm.trans (realInner_toLp hU hU)
  have hVV : ‖V‖^2 = observationPairing μ v v := (real_inner_self_eq_norm_sq V).symm.trans (realInner_toLp hV hV)
  have hUV : inner ℝ U V = observationPairing μ u v := realInner_toLp hU hV
  have hzero : ‖U-V‖^2 = 0 := by rw [norm_sub_sq_real,hUU,hVV,hUV,hu,hv]; ring
  have he : U = V := sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hzero))
  have hco : (U : X → ℝ) =ᵐ[μ] u.val := hU.coeFn_toLp
  rw [he] at hco
  exact hco.symm.trans hV.coeFn_toLp

/-- If an observation on an extension is fixed, its conditional mean on an equivariant
base is fixed as well. The proof compares inner products under the two probability measures. -/
theorem conditionalOn_invariant [StandardBorelSpace Y] [Nonempty Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : Y → X} (hp : MeasurePreserving p ν μ)
    {U : Y → Y} {V : X → X} (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V μ μ)
    (hcomm : ∀ y, p (U y) = V (p y)) (H : UnitObservation Y) (hH : H.val ∘ U =ᵐ[ν] H.val) :
    (H.conditionalOn ν p).val ∘ V =ᵐ[μ] (H.conditionalOn ν p).val := by
  let g := H.conditionalOn ν p
  let g' := g.pullback V hV.measurable
  have he : g'.pullback p hp.measurable = (g.pullback p hp.measurable).pullback U hU.measurable := by
    apply UnitObservation.ext
    intro y
    exact congrArg g.val (hcomm y).symm
  have hcross : observationPairing μ g g' = observationPairing μ g g := by
    calc
      _ = observationPairing ν H (g'.pullback p hp.measurable) := (observationPairing_conditional hp H g').symm
      _ = observationPairing ν (H.pullback U hU.measurable) ((g.pullback p hp.measurable).pullback U hU.measurable) := by
        rw [he]
        exact observationPairing_congr hH.symm EventuallyEq.rfl
      _ = observationPairing ν H (g.pullback p hp.measurable) := observationPairing_pullback hU _ _
      _ = _ := observationPairing_conditional hp H g
  apply (observations_ae_eq_of_pairings μ g g' hcross.symm _).symm
  exact (observationPairing_pullback hV g g).trans hcross.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

/-- Pulling a conditional mean back to the original space preserves every pairing
with a test from the conditioning coordinate. -/
theorem pairing_with_conditional_pullback [StandardBorelSpace Y] [Nonempty Y]
    {ρ : Measure Y} [IsProbabilityMeasure ρ] {p : Y → X} (hp : MeasurePreserving p ρ μ)
    (H : UnitObservation Y) (g : UnitObservation X) :
    observationPairing ρ H (g.pullback p hp.measurable) =
      observationPairing ρ ((H.conditionalOn ρ p).pullback p hp.measurable) (g.pullback p hp.measurable) :=
  (observationPairing_conditional hp H g).trans (observationPairing_pullback hp _ _).symm

/-- A test on an equivariant puncture has a conditional mean at the origin that
can itself be read from the puncture (Host, Section 2.6, Corollary 2). -/
theorem corner_conditioned_origin_recoverable (C : CornerSystem X μ) [Nonempty C.Space]
    {η : Measure Y} [IsProbabilityMeasure η] {p : C.Space → Y} (hp : MeasurePreserving p C.measure η)
    (V : C.Face → Y → Y) (hV : ∀ i, MeasurePreserving (V i) η η)
    (hcomm : ∀ i z, p ((C.faceAction i).shift 1 z) = V i (p z)) (h : UnitObservation Y) :
    ∃ b : UnitObservation Y,
      ((h.pullback p hp.measurable).conditionalOn C.measure C.origin).val ∘ C.origin =ᵐ[C.measure] b.val ∘ p := by
  let H := h.pullback p hp.measurable
  let D := H.conditionalOn C.measure C.origin
  let u := D.pullback C.origin C.preserves.measurable
  let b := u.conditionalOn C.measure p
  let B := b.pullback p hp.measurable
  have huFix (i : C.Face) : u.val ∘ (C.faceAction i).shift 1 =ᵐ[C.measure] u.val :=
    ae_of_all _ fun z => congrArg D.val (C.origin_fixed i 1 z)
  have hBFix (i : C.Face) : B.val ∘ (C.faceAction i).shift 1 =ᵐ[C.measure] B.val := by
    have hi := conditionalOn_invariant hp ((C.faceAction i).preserves 1) (hV i) (hcomm i) u (huFix i)
    filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp hi] with z hz
    change b (p ((C.faceAction i).shift 1 z)) = b (p z)
    rw [hcomm]
    exact hz
  obtain ⟨g,hg⟩ := C.fixed B hBFix
  let G := g.pullback C.origin C.preserves.measurable
  have hG : B.val =ᵐ[C.measure] G.val := hg
  have hHu : observationPairing C.measure H u = observationPairing C.measure u u :=
    pairing_with_conditional_pullback C.preserves H D
  have hBu : observationPairing C.measure H B = observationPairing C.measure u B := by
    calc
      _ = observationPairing C.measure H G := observationPairing_congr EventuallyEq.rfl hG
      _ = observationPairing C.measure u G := pairing_with_conditional_pullback C.preserves H g
      _ = _ := observationPairing_congr EventuallyEq.rfl hG.symm
  have hHB : observationPairing C.measure H u = observationPairing C.measure H B := by
    rw [observationPairing_comm _ H u,observationPairing_comm _ H B]
    exact pairing_with_conditional_pullback hp u h
  refine ⟨b,observations_ae_eq_of_pairings C.measure u B (hHu.symm.trans (hHB.trans hBu)) ?_⟩
  exact (pairing_with_conditional_pullback hp u b).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The actual non-origin coordinates of a cube, their face and diagonal maps, and
the factorization of its pure tensor into the origin and punctured products. -/
structure CubeCoordinates (T : StationaryIntAction X μ) where
  cube : CornerSystem X μ
  Other : Type u
  [otherMeasurable : MeasurableSpace Other]
  [otherStandard : StandardBorelSpace Other]
  puncture : cube.Space → Other
  measurable : Measurable puncture
  face : cube.Face → Other → Other
  face_measurable : ∀ i, Measurable (face i)
  face_comm : ∀ i z, puncture ((cube.faceAction i).shift 1 z) = face i (puncture z)
  diagonal : ℤ → Other → Other
  diagonal_measurable : ∀ k, Measurable (diagonal k)
  diagonal_comm : ∀ k z, puncture (cube.diagonal.shift k z) = diagonal k (puncture z)
  origin_comm : ∀ k z, cube.origin (cube.diagonal.shift k z) = T.shift k (cube.origin z)
  whole : UnitObservation X → UnitObservation cube.Space
  otherProduct : UnitObservation X → UnitObservation Other
  product_eq : ∀ f z, whole f z = f (cube.origin z) * otherProduct f (puncture z)

instance CubeCoordinates.otherMeasurableInstance.{proofLevel1} :
    {X : Type proofLevel1} → [_inst : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → {T : StationaryIntAction X μ} → (self : CubeCoordinates T) → MeasurableSpace self.Other := @CubeCoordinates.otherMeasurable
instance CubeCoordinates.otherStandardInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {T : StationaryIntAction X μ} (self : CubeCoordinates T), StandardBorelSpace self.Other := @CubeCoordinates.otherStandard

def CubeCoordinates.base (T : StationaryIntAction X μ) : CubeCoordinates T where
  cube := .base T
  Other := PUnit
  puncture := fun _ => PUnit.unit
  measurable := measurable_const
  face i := i.elim
  face_measurable i := i.elim
  face_comm i := i.elim
  diagonal _ := id
  diagonal_measurable _ := measurable_id
  diagonal_comm _ _ := rfl
  origin_comm _ _ := rfl
  whole f := f
  otherProduct _ := ⟨fun _ => 1,measurable_const,fun _ => by simp⟩
  product_eq _ _ := (mul_one _).symm

variable {T : StationaryIntAction X μ} (P : CubeCoordinates T)

/-- When a cube is doubled, the new puncture consists of the old puncture on the
first half together with the entire second half. -/
def CubeCoordinates.step : CubeCoordinates T where
  cube := P.cube.step
  Other := P.Other × P.cube.Space
  puncture z := (P.puncture z.1,z.2)
  measurable := (P.measurable.comp measurable_fst).prodMk measurable_snd
  face i := match i with
    | none => Prod.map id (P.cube.diagonal.shift 1)
    | some j => Prod.map (P.face j) ((P.cube.faceAction j).shift 1)
  face_measurable i := by
    cases i with
    | none => exact measurable_id.prodMap (P.cube.diagonal.preserves 1).measurable
    | some i => exact (P.face_measurable i).prodMap ((P.cube.faceAction i).preserves 1).measurable
  face_comm i z := by
    cases i with
    | none => rfl
    | some i => exact Prod.ext (P.face_comm i z.1) rfl
  diagonal k := Prod.map (P.diagonal k) (P.cube.diagonal.shift k)
  diagonal_measurable k := (P.diagonal_measurable k).prodMap (P.cube.diagonal.preserves k).measurable
  diagonal_comm k z := Prod.ext (P.diagonal_comm k z.1) rfl
  origin_comm k z := P.origin_comm k z.1
  whole f := (P.whole f).squareTensor
  otherProduct f := ((P.otherProduct f).pullback Prod.fst measurable_fst).mul ((P.whole f).pullback Prod.snd measurable_snd)
  product_eq f z := by
    change P.whole f z.1 * P.whole f z.2 = f (P.cube.origin z.1) * (P.otherProduct f (P.puncture z.1) * P.whole f z.2)
    rw [P.product_eq f z.1,mul_assoc]

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem CubeCoordinates.face_preserves (i : P.cube.Face) : MeasurePreserving (P.face i)
    (P.cube.measure.map P.puncture) (P.cube.measure.map P.puncture) := by
  refine ⟨P.face_measurable i,?_⟩
  rw [Measure.map_map (P.face_measurable i) P.measurable]
  have he : P.face i ∘ P.puncture = P.puncture ∘ (P.cube.faceAction i).shift 1 := funext fun z => (P.face_comm i z).symm
  rw [he,←Measure.map_map P.measurable ((P.cube.faceAction i).preserves 1).measurable,((P.cube.faceAction i).preserves 1).map_eq]

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem CubeCoordinates.recoverable_mean [Nonempty P.cube.Space] (h : UnitObservation P.Other) :
    ∃ b : UnitObservation P.Other,
      ((h.pullback P.puncture P.measurable).conditionalOn P.cube.measure P.cube.origin).val ∘ P.cube.origin
        =ᵐ[P.cube.measure] b.val ∘ P.puncture := by
  let η := P.cube.measure.map P.puncture
  exact corner_conditioned_origin_recoverable P.cube (η := η) ⟨P.measurable,rfl⟩ P.face P.face_preserves P.face_comm h

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
/-- Iterating the forward coordinate construction gives the recursive Host–Kra moment,
including for arbitrary starting coordinates and arbitrary test functions. -/
theorem CubeCoordinates.integral_iterate (d : ℕ) (f : UnitObservation X) :
    cubeMoment d P.cube.diagonal (P.whole f) =
      ∫ z, ((CubeCoordinates.step^[d] P).whole f) z ∂(CubeCoordinates.step^[d] P).cube.measure := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih P.step

def fullCubeCoordinates (d : ℕ) (T : StationaryIntAction X μ) : CubeCoordinates T :=
  match d with
  | 0 => .base T
  | k+1 => (fullCubeCoordinates k T).step

theorem fullCubeCoordinates_eq_iterate (d : ℕ) (T : StationaryIntAction X μ) :
    fullCubeCoordinates d T = CubeCoordinates.step^[d] (.base T) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact congrArg CubeCoordinates.step ih

theorem cubeMoment_eq_full_coordinates (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    cubeMoment d T f = ∫ z, (fullCubeCoordinates d T).whole f z ∂(fullCubeCoordinates d T).cube.measure := by
  rw [fullCubeCoordinates_eq_iterate]
  exact (CubeCoordinates.base T).integral_iterate d f

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Set

noncomputable section

variable {X Y Ω : Type*} [mX : MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- The origin events that agree almost surely with an event on the other vertices.
This is the measurable-space form of the Host–Kra recoverable factor. -/
abbrev recoverableField (ρ : Measure Ω) (o : Ω → X) (p : Ω → Y) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet s ∧ ∃ t : Set Y, MeasurableSet t ∧ o ⁻¹' s =ᵐ[ρ] p ⁻¹' t
  measurableSet_empty := ⟨.empty,∅,.empty,by simp⟩
  measurableSet_compl s := by
    rintro ⟨hs,t,ht,h⟩
    exact ⟨hs.compl,tᶜ,ht.compl,ae_eq_set_compl_compl.mpr h⟩
  measurableSet_iUnion f h := by
    choose t ht he using fun n => (h n).2
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,⋃ n, t n,MeasurableSet.iUnion ht,?_⟩
    simp only [preimage_iUnion]
    exact Filter.EventuallyEqSet.countable_iUnion he

theorem recoverableField_le (ρ : Measure Ω) (o : Ω → X) (p : Ω → Y) : recoverableField ρ o p ≤ mX :=
  fun _ hs => hs.1

theorem measurable_recoverableField {ρ : Measure Ω} {o : Ω → X} {p : Ω → Y}
    {g : UnitObservation X} {b : UnitObservation Y} (h : g.val ∘ o =ᵐ[ρ] b.val ∘ p) :
    Measurable[recoverableField ρ o p] g.val := by
  intro s hs
  refine ⟨g.measurable hs,b.val ⁻¹' s,b.measurable hs,?_⟩
  exact h.mono fun z hz => Iff.of_eq (congrArg (fun y => y ∈ s) hz)

variable {μ : Measure X} {T : StationaryIntAction X μ}

/-- Invariance of the recoverable field under every signed diagonal time shift. -/
theorem CubeCoordinates.shift_measurable_recoverable (P : CubeCoordinates T) (k : ℤ) :
    @Measurable X X (recoverableField P.cube.measure P.cube.origin P.puncture)
      (recoverableField P.cube.measure P.cube.origin P.puncture) (T.shift k) := by
  intro s hs
  obtain ⟨hs,t,ht,h⟩ := hs
  refine ⟨(T.preserves k).measurable hs,(P.diagonal k) ⁻¹' t,(P.diagonal_measurable k) ht,?_⟩
  have he := (P.cube.diagonal.preserves k).quasiMeasurePreserving.preimage_ae_eq h
  filter_upwards [he] with z hz
  change (T.shift k (P.cube.origin z) ∈ s) ↔ (P.diagonal k (P.puncture z) ∈ t)
  rw [←P.origin_comm,←P.diagonal_comm]
  exact hz

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

abbrev cornerFactor (d : ℕ) (T : StationaryIntAction X μ) : MeasurableSpace X :=
  let P := fullCubeCoordinates d T
  recoverableField P.cube.measure P.cube.origin P.puncture

theorem cornerFactor_le (d : ℕ) (T : StationaryIntAction X μ) : cornerFactor d T ≤ mX :=
  recoverableField_le _ _ _

theorem cornerFactor_invariant (d : ℕ) (T : StationaryIntAction X μ) (k : ℤ) :
    @Measurable X X (cornerFactor d T) (cornerFactor d T) (T.shift k) :=
  (fullCubeCoordinates d T).shift_measurable_recoverable k

def cornerProjection (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) : UnitObservation X :=
  f.conditioned μ (cornerFactor_le d T)

/-- Conditioning on the true recoverable factor kills the normalized remainder
in the corresponding dynamical cube power. This holds in every positive dimension. -/
theorem cornerProjection_residual (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    realHostKraPower T (d+1) (f.halfDiff (cornerProjection (d+1) T f)) = 0 := by
  let P := fullCubeCoordinates (d+1) T
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let r := f.halfDiff (cornerProjection (d+1) T f)
  let H := (P.otherProduct r).pullback P.puncture P.measurable
  let D := H.conditionalOn P.cube.measure P.cube.origin
  obtain ⟨b,hb⟩ := P.recoverable_mean (P.otherProduct r)
  have hD : Measurable[cornerFactor (d+1) T] D.val := measurable_recoverableField (b := b) hb
  change realHostKraPower T (d+1) r = 0
  rw [realHostKraPower_eq_cubeMoment,cubeMoment_eq_full_coordinates]
  calc
    _ = ∫ z, r (P.cube.origin z) * H z ∂P.cube.measure := integral_congr_ae (ae_of_all _ (P.product_eq r))
    _ = ∫ x, r x * D x ∂μ := integral_mul_conditionalOn _ _ _ P.cube.preserves r H
    _ = 0 := integral_conditioned_halfDiff_mul μ (cornerFactor_le _ T) f D hD

theorem threeOrbitCorrelation_cornerFactor (T : StationaryIntAction X μ) (a b c : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f g h : UnitObservation X) :
    IntegerMeanNull (fun n => threeOrbitCorrelation T a b c f g h n -
      threeOrbitCorrelation T a b c (cornerProjection 3 T f) (cornerProjection 3 T g) (cornerProjection 3 T h) n) :=
  threeOrbitCorrelation_replacement T a b c hab hac hbc f g h _ _ _
    (cornerProjection_residual 2 T f) (cornerProjection_residual 2 T g) (cornerProjection_residual 2 T h)

end

end OddLogChowla

end
