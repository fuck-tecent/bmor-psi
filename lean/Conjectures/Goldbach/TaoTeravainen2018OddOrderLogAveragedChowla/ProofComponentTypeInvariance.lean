import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofFiniteCharacterQuotient
import Mathlib.MeasureTheory.Group.Prod
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofGaugedVerticalCorner
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareTypeRootInduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofParrySkewErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X Y B C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup C] [MetricSpace C] [IsTopologicalGroup C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}

/-- A surjective map of compact fibers, followed by a measurable base-dependent
translation, preserves the product of the base law and fiber Haar law. -/
theorem gauged_projection_preserves_haar {p : X → Y} (hp : MeasurePreserving p μ ν)
    (q : ContinuousMonoidHom B C) (hq : Surjective q) (h : X → C) (hh : Measurable h) :
    MeasurePreserving (fun z : X × B => (p z.1,h z.1 * q z.2)) (μ.prod (compactHaarProbability B))
      (ν.prod (compactHaarProbability C)) := by
  let η := compactHaarProbability B
  let ξ := compactHaarProbability C
  let : (η.map q).IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure η q.toMonoidHom q.continuous hq
  let : IsProbabilityMeasure (η.map q) := (Measure.isProbabilityMeasure_map_iff q.continuous.measurable.aemeasurable).mpr inferInstance
  have hq' : MeasurePreserving q η ξ := ⟨q.continuous.measurable,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  exact hp.skew_product ((hh.comp measurable_fst).mul (q.continuous.measurable.comp measurable_snd))
    (ae_of_all _ (fun x => ((measurePreserving_mul_left ξ (h x)).comp hq').map_eq))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {B V : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

/-- Changing the origin of the base and the fiber coordinates gives a
Borel isomorphism of the entire product and preserves product Haar. -/
def skewOriginChange (x₀ : B) (w : B → V) (hw : Measurable w) : (B × V) ≃ᵐ (B × V) where
  toFun r := (r.1*x₀,r.2*w r.1)
  invFun s := (s.1*x₀⁻¹,s.2/w (s.1*x₀⁻¹))
  left_inv := fun ⟨_,_⟩ => by simp
  right_inv := fun ⟨_,_⟩ => by simp
  measurable_toFun := (measurable_fst.mul measurable_const).prodMk (measurable_snd.mul (hw.comp measurable_fst))
  measurable_invFun := (measurable_fst.mul measurable_const).prodMk
    (measurable_snd.div (hw.comp (measurable_fst.mul measurable_const)))

theorem skewOriginChange_preserves (x₀ : B) (w : B → V) (hw : Measurable w) :
    let ρ := (compactHaarProbability B).prod (compactHaarProbability V)
    MeasurePreserving (skewOriginChange x₀ w hw) ρ ρ :=
  (measurePreserving_mul_right (compactHaarProbability B) x₀).skew_product
    (measurable_snd.mul (hw.comp measurable_fst)) (ae_of_all _ fun y =>
      (measurePreserving_mul_right (compactHaarProbability V) (w y)).map_eq)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- An almost-everywhere intertwining for the generator of an integer
action extends to all signed times on one common conull set. -/
theorem StationaryIntAction.intertwines_all_of_one (T : StationaryIntAction X μ)
    (U : StationaryIntAction Y ν) (φ : X → Y)
    (h : ∀ᵐ x ∂μ, φ (T.shift 1 x) = U.shift 1 (φ x)) :
    ∀ᵐ x ∂μ, ∀ k : ℤ, φ (T.shift k x) = U.shift k (φ x) := by
  let D : AddSubgroup ℤ := {
    carrier := {k | ∀ᵐ x ∂μ, φ (T.shift k x) = U.shift k (φ x)}, add_mem' := by
      intro k l hk hl
      change ∀ᵐ x ∂μ, φ (T.shift k x) = U.shift k (φ x) at hk
      change ∀ᵐ x ∂μ, φ (T.shift l x) = U.shift l (φ x) at hl
      change ∀ᵐ x ∂μ, φ (T.shift (k+l) x) = U.shift (k+l) (φ x)
      filter_upwards [(T.preserves l).quasiMeasurePreserving.ae hk,hl] with x hx hy
      change φ (T.shift k (T.shift l x)) = U.shift k (φ (T.shift l x)) at hx
      change φ (T.shift l x) = U.shift l (φ x) at hy
      rw [T.shift_add,U.shift_add,hx,hy]
    zero_mem' := ae_of_all _ fun x => by rw [T.shift_zero,U.shift_zero]
    neg_mem' := by
      intro k hk
      change ∀ᵐ x ∂μ, φ (T.shift k x) = U.shift k (φ x) at hk
      change ∀ᵐ x ∂μ, φ (T.shift (-k) x) = U.shift (-k) (φ x)
      filter_upwards [(T.preserves (-k)).quasiMeasurePreserving.ae hk] with x hx
      change φ (T.shift k (T.shift (-k) x)) = U.shift k (φ (T.shift (-k) x)) at hx
      rw [←T.shift_add,add_neg_cancel,T.shift_zero] at hx
      have h' := congrArg (U.shift (-k)) hx
      rw [←U.shift_add,neg_add_cancel,U.shift_zero] at h'
      exact h'.symm }
  apply ae_all_iff.mpr
  intro k
  have h₁ : (1 : ℤ) ∈ D := h
  change k ∈ D
  simpa using D.zsmul_mem h₁ k

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A circle cocycle of type k on an arbitrary ergodic system is
cohomologous to the pullback of a cocycle of type k on its canonical
order-k factor. The circle skew product itself need not be ergodic. -/
theorem type_cocycle_on_canonical_factor (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (k : ℕ) (q : X → Circle) (hq : Measurable q) (ht : HasCubePhase T k q) :
    let p := T.factorCode (cornerFactor (k+1) T)
    let S := T.codedBase (cornerFactor_le (k+1) T) (cornerFactor_invariant (k+1) T)
    let hp := (T.measurable_factorCode (cornerFactor_invariant (k+1) T)).mono (cornerFactor_le _ T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    ∃ (τ : LawSignal → Circle) (b : X → Circle), Measurable τ ∧ Measurable b ∧ HasCubePhase S k τ ∧
      ∀ᵐ x ∂μ, q x = τ (p x)*(b (T.shift 1 x)/b x) := by
  let D := circleCocycleOfGenerator T q hq
  have hD : D.val 1 = q := circleCocycleOfGenerator_one T q hq
  let H := compactHaarProbability Circle
  let E := D.groupLift H
  let γ := μ.prod H
  have hπ : MeasurePreserving Prod.fst γ μ := measurePreserving_fst
  have hπt (j : ℤ) : Prod.fst ∘ E.shift j =ᵐ[γ] T.shift j ∘ Prod.fst := .rfl
  obtain ⟨c,hc,hF⟩ := exists_gauged_vertical_corner T hE D k (hD.symm ▸ ht)
  let F (z : X × Circle) := c z.1*z.2
  let θ (x : X) := D.val 1 x*(c (T.shift 1 x)/c x)
  have hθ : Measurable θ := (D.measurable 1).mul ((hc.comp (T.preserves 1).measurable).div hc)
  have hh (z : X × Circle) : θ z.1 = F (E.shift 1 z)/F z := by
    change D.val 1 z.1*(c (T.shift 1 z.1)/c z.1) = (c (T.shift 1 z.1)*(D.val 1 z.1*z.2))/(c z.1*z.2)
    rw [←mul_assoc,mul_div_mul_right_eq_div]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hθC : Measurable[cornerFactor (k+1) T] θ := by
    apply measurable_cornerFactor_of_comp E T k hπ hπt hθ
    have he : θ ∘ Prod.fst = fun z => F (E.shift 1 z)/F z := funext hh
    rw [he]
    exact (hF.comp (cornerFactor_invariant (k+1) E 1)).div hF
  let p := T.factorCode (cornerFactor (k+1) T)
  let S := T.codedBase (cornerFactor_le (k+1) T) (cornerFactor_invariant (k+1) T)
  have hpC : Measurable[cornerFactor (k+1) T] p := T.measurable_factorCode (cornerFactor_invariant _ T)
  have hp : MeasurePreserving p μ (μ.map p) := ⟨hpC.mono (cornerFactor_le _ T) le_rfl,rfl⟩
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have hS := ergodic_ae_factor hp hE (S.preserves 1).measurable (ae_of_all _ (T.factorCode_shift 1))
  obtain ⟨τ,hτ,hθτ⟩ := T.exists_factorCode_version (cornerFactor_le (k+1) T) hθC
  let D' := circleCocycleOfGenerator S τ hτ
  let R := D'.groupLift H
  have hD' : D'.val 1 = τ := circleCocycleOfGenerator_one S τ hτ
  let w (z : X × Circle) := (p z.1,F z)
  have hw : MeasurePreserving w γ ((μ.map p).prod H) :=
    gauged_projection_preserves_haar hp (ContinuousMonoidHom.id Circle) surjective_id c hc
  have hw1 : ∀ᵐ z ∂γ, w (E.shift 1 z) = R.shift 1 (w z) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hθτ] with z hz
    refine Prod.ext (T.factorCode_shift 1 _) ?_
    change F (E.shift 1 z) = D'.val 1 (p z.1)*F z
    change θ z.1 = τ (p z.1) at hz
    rw [hD',←hz,hh,div_mul_cancel]
  have hwt := E.intertwines_all_of_one R w hw1
  have hwC : Measurable[cornerFactor (k+1) E] w := (hpC.comp
    (measurable_cornerFactor_map_ae (T := E) (S := T) hπ hπt (k+1))).prodMk hF
  have ho := cornerFactor_eq_of_measurable_ae_factor E R k hw (fun j => hwt.mono fun _ hx => hx j) hwC
  obtain ⟨g,hg,hgt⟩ := pure_extension_character_type D' hS k ho (MonoidHom.id Circle) continuous_id
  refine ⟨τ,fun x => (c x)⁻¹,hτ,hc.inv,⟨g,hg,?_⟩,?_⟩
  · filter_upwards [hgt] with z hz
    have h := hz 1
    change g ((fullCubeCoordinates k S).cube.diagonal.shift 1 z) = circleCubeMode S k (D'.val 1) z * g z at h
    rwa [hD'] at h
  · filter_upwards [hθτ] with x hx
    change θ x = τ (p x) at hx
    rw [←hx]
    change q x = (D.val 1 x*(c (T.shift 1 x)/c x))*((c (T.shift 1 x))⁻¹/(c x)⁻¹)
    rw [hD,show (c (T.shift 1 x))⁻¹/(c x)⁻¹ = (c (T.shift 1 x)/c x)⁻¹ by simp [div_eq_mul_inv,mul_comm],
      mul_inv_cancel_right]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {η : Measure Y} [IsProbabilityMeasure η] {S : StationaryIntAction Y η} {T : StationaryIntAction X μ}

set_option maxHeartbeats 1000000 in
/-- Transport the root implication along the actual upper factor map. -/
theorem AbelianCornerCover.type_root_to_factor {d : ℕ} (A : AbelianCornerCover d S T)
    (hE : Ergodic (T.shift 1) μ)
    (h : HasTypeRootProperty (A.cocycle.groupLift (compactHaarProbability A.Fiber)) (d+1)) :
    HasTypeRootProperty T (d+1) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  intro q hq n hn ht hp
  exact hasCubePhase_of_pure_pullback E T (d+1) A.projects A.time hE A.order q hq
    (h (q ∘ A.observe) (hq.comp A.projects.measurable) n hn
      (hasCubePhase_pullback_ae E T (d+2) A.observe A.projects A.time q ht)
      (hasCubePhase_pullback_ae E T (d+1) A.observe A.projects A.time (fun x => q x^n) hp))

private theorem pure_type_root_small (d : ℕ) :
    ∀ {W : Type} [mW : MeasurableSpace W] [StandardBorelSpace W] {ζ : Measure W} [IsProbabilityMeasure ζ]
      (R : StationaryIntAction W ζ), Ergodic (R.shift 1) ζ → cornerFactor (d+2) R = mW →
      HasTypeRootProperty R (d+1) := by
  induction d with
  | zero =>
    intro W mW _ ζ _ R he ho q hq n hn ht hp
    exact order_one_type_root R he ho q hq hn ht hp
  | succ k ih =>
    intro W mW _ ζ _ R he ho
    obtain ⟨ν,hν,B,⟨A⟩⟩ := exists_full_abelian_corner_cover (k+1) R he ho
    have hπ : MeasurePreserving Prod.fst (ν.prod (compactHaarProbability A.Fiber)) ν := measurePreserving_fst
    have hB := ergodic_ae_factor hπ A.ergodic (B.preserves 1).measurable (ae_of_all _ fun _ => rfl)
    let : ConnectedSpace A.Fiber := A.fiber_connected_of_root (ih B hB A.base_order)
    apply A.type_root_to_factor he
    apply A.type_root_of_base
    apply type_root_of_square_components B (k+1)
    filter_upwards [ae_square_components_pure B hB (k+2) A.base_order] with z hz
    obtain ⟨e,eo⟩ := hz
    exact ⟨e,ih _ e eo⟩

/-- On an arbitrary ergodic system of order at most d+1, if q has type
d+2 and a positive power has type d+1, then q has type d+1. -/
theorem pure_type_root (d : ℕ) (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (ho : cornerFactor (d+2) T = mX) : HasTypeRootProperty T (d+1) := by
  obtain ⟨ζ,hζ,R,⟨A⟩⟩ := exists_full_abelian_corner_cover d T hE ho
  exact A.type_root_to_factor hE (pure_type_root_small d _ A.ergodic A.order)

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
/-- The vertical group of every adjacent extension above a positive-order
base is connected, with no connectedness assumption on that base. -/
theorem AbelianCornerCover.positive_fiber_connected (d : ℕ) (A : AbelianCornerCover (d+1) S T) :
    ConnectedSpace A.Fiber := by
  have hπ : MeasurePreserving Prod.fst (η.prod (compactHaarProbability A.Fiber)) η := measurePreserving_fst
  have hS := ergodic_ae_factor hπ A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  exact A.fiber_connected_of_root (pure_type_root d S hS A.base_order)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem timePhase_mem_affine (a : G) {f : HaarPhase G Circle} (hf : f ∈ rotationAffinePhases a) (n : ℕ) :
    rotationTimePhase a n f ∈ rotationAffinePhases a := by
  induction n with
  | zero => exact (rotationAffinePhases a).one_mem
  | succ n ih =>
    apply (rotationAffinePhases a).mul_mem hf
    obtain ⟨c,hc⟩ := ih
    refine ⟨c,?_⟩
    change scalarPhaseHom G c = rotationPhaseDerivative a (haarPhaseAction G Circle a (rotationTimePhase a n f))
    rw [rotationPhaseDerivative_translation,←hc]
    exact (haarPhaseAction_const G Circle a c).symm

theorem exists_near_affine_of_small_class (a : G) (w : HaarPhase G Circle) {δ : ℝ}
    (h : ‖(QuotientGroup.mk' (rotationAffinePhases a)) w‖ < δ) :
    ∃ u ∈ rotationAffinePhases a, dist w u < δ := by
  obtain ⟨b,hb,hb'⟩ := QuotientGroup.norm_lt_iff.mp h
  refine ⟨w/b,QuotientGroup.eq_iff_div_mem.mp hb.symm,?_⟩
  rw [dist_eq_norm_div,div_div_self']
  exact hb'

/-- Uniformly small affine classes of all the time lifts force the
generator to be cohomologous to an affine character. After removal of
the first affine lift, the gap around the constants propagates by induction. -/
theorem rotation_time_rigidity (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (f : HaarPhase G Circle) (h : ∀ n : ℕ, ‖QuotientGroup.mk' (rotationAffinePhases a) (rotationTimePhase a n f)‖ < 1/20) :
    ∃ b ∈ rotationAffinePhases a, rotationQuasiCoboundary a (f/b : HaarPhase G Circle) := by
  obtain ⟨b,hb,hfb⟩ := exists_near_affine_of_small_class a _ (h 1)
  rw [rotationTimePhase_one] at hfb
  let g := f/b
  have hg : dist g 1 < 1/20 := by simpa only [g,←div_self' b,dist_div_right] using hfb
  have near (n : ℕ) : ∃ v ∈ rotationAffinePhases a, dist (rotationTimePhase a n g) v < 1/20 := by
    obtain ⟨w,hw,hfw⟩ := exists_near_affine_of_small_class a _ (h n)
    refine ⟨w/rotationTimePhase a n b,(rotationAffinePhases a).div_mem hw (timePhase_mem_affine a hb n),?_⟩
    simpa only [g,map_div,dist_div_right] using hfw
  refine ⟨b,hb,quasi_of_time_phases_near_constants a hE g ?_⟩
  intro n
  induction n with
  | zero => exact ⟨1,by change dist (1 : HaarPhase G Circle) 1 < 1/20; norm_num⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨w,hw,hw'⟩ := near (n+1)
    let u := haarPhaseAction G Circle a (rotationTimePhase a n g)
    let C := scalarPhaseHom G c
    have hc' : dist u C < 1/20 := by
      have he : haarPhaseAction G Circle a C = C := haarPhaseAction_const G Circle a c
      exact (by simpa only [he] using (isometry_haarPhaseAction a).dist_eq (rotationTimePhase a n g) C :
        dist u C = dist (rotationTimePhase a n g) C).symm ▸ hc
    change dist (g*u) w < 1/20 at hw'
    have hd : dist (g*u) u = dist g 1 := by simpa only [one_mul] using dist_mul_right g 1 u
    have hnear : dist w C < 1 := by
      have ht := dist_triangle w (g*u) C
      have hu := dist_triangle (g*u) u C
      rw [hd] at hu
      rw [dist_comm w (g*u)] at ht
      linarith
    obtain ⟨z,hz⟩ := affine_phase_const_of_near_scalar a hE hw c hnear
    exact ⟨z,hz ▸ hw'⟩

/-- The canonical time lift lies in the actual CL group of every
measurable rotation phase, with commutation scalar one. -/
def rotationGeneratorLift (a : G) (f : HaarPhase G Circle) : rotationLiftGroup a f :=
  ⟨(⟨f,a⟩,1),by
    change (⟨f,a⟩ : HaarPhaseMotion G Circle)*⟨f,a⟩ = verticalPhase G Circle 1*(⟨f,a⟩*⟨f,a⟩)
    rw [map_one,one_mul]⟩

theorem rotationLiftClass_time (a : G) (f : HaarPhase G Circle) (hE) (hs) (n : ℕ) :
    rotationLiftClass a f hE hs (a^n) = QuotientGroup.mk' (rotationAffinePhases a) (rotationTimePhase a n f) := by
  let t := rotationGeneratorLift a f
  have hb : liftBase a f (t^n) = a^n := map_pow _ _ _
  rw [←hb,rotationLiftClass_apply_lift]
  exact congrArg (QuotientGroup.mk' (rotationAffinePhases a)) (rotationTimePhase_motion a f n)

/-- Two nearby continuous CL class maps represent generators that
differ by an affine phase and a single scalar coboundary. -/
theorem rotation_rigidity_of_near_lift_classes (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (f g : HaarPhase G Circle) (hf : Surjective (liftBase a f)) (hg : Surjective (liftBase a g))
    (h : dist (rotationLiftClass a f hE hf) (rotationLiftClass a g hE hg) < 1/20) :
    ∃ b ∈ rotationAffinePhases a, rotationQuasiCoboundary a ((f/g)/b : HaarPhase G Circle) := by
  apply rotation_time_rigidity a hE
  intro n
  have hh : dist (rotationLiftClass a f hE hf (a^n)) (rotationLiftClass a g hE hg (a^n)) < 1/20 :=
    (ContinuousMap.dist_apply_le_dist (a^n)).trans_lt h
  rw [rotationLiftClass_time,rotationLiftClass_time,dist_eq_norm_div] at hh
  simpa only [map_div] using hh

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter TopologicalSpace

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem rotation_character_countable (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) :
    Countable (ContinuousMonoidHom G Circle) := by
  let μ := compactHaarProbability G
  let Λ := phaseEigenvalues (fun x => a*x) μ
  have : Countable Λ := (phaseEigenvalues_countable (measurePreserving_mul_left μ a)).to_subtype
  let e (χ : ContinuousMonoidHom G Circle) : Λ :=
    ⟨χ a,χ,χ.continuous.measurable,ae_of_all _ fun x => map_mul χ a x⟩
  apply Function.Injective.countable (f := e)
  intro χ ψ he
  have he' : χ a = ψ a := congrArg Subtype.val he
  have hd : DenseRange (fun n : ℤ => a^n) := (ergodic_mul_left_iff_denseRange_zpow μ).mp hE
  apply DFunLike.ext'
  apply hd.equalizer χ.continuous ψ.continuous
  exact funext fun n => (map_zpow χ a n).trans ((congrArg (· ^ n) he').trans (map_zpow ψ a n).symm)

/-- Countably many Borel representatives suffice modulo scalar
coboundaries for all circle cocycles satisfying the translation CL
equations on this rotation. -/
theorem countable_rotation_CL_classes (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) :
    ∃ D : Set (G → Circle), D.Countable ∧ (∀ r ∈ D, Measurable r) ∧
      ∀ (q : G → Circle), Measurable q → (∀ s, HasScalarDifference a q s) →
        ∃ r ∈ D, rotationQuasiCoboundary a (fun x => q x / r x) := by
  classical
  let I := {f : HaarPhase G Circle // Surjective (liftBase a f)}
  let Φ (i : I) := rotationLiftClass a i.val hE i.property
  obtain ⟨D,hcount,hsub,hdense⟩ := exists_countable_dense_subset (range Φ)
  have : Countable D := hcount.to_subtype
  have : Countable (ContinuousMonoidHom G Circle) := rotation_character_countable a hE
  choose r hr using fun d : D => hsub d.property
  let repr (i : D × ContinuousMonoidHom G Circle) (x : G) := (r i.1).val x * i.2 x
  refine ⟨range repr,countable_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (r i.1).val.measurable.mul i.2.continuous.measurable
  · intro q hq hcl
    let f : HaarPhase G Circle := AEEqFun.mk q hq.stronglyMeasurable.aestronglyMeasurable
    have hsur : Surjective (liftBase a f) := by
      intro s
      obtain ⟨c,b,hb,ht⟩ := hcl s
      exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae a s q b hq hb c ht⟩,rfl⟩
    let i : I := ⟨f,hsur⟩
    have hclosure : Φ i ∈ closure D := hdense (mem_range_self i)
    obtain ⟨v,hv,hd⟩ := (Metric.mem_closure_iff (α := C(G,RotationAffineQuotient a))).mp hclosure (1/20) (by norm_num)
    let j : D := ⟨v,hv⟩
    let g := (r j).val
    have hnear : dist (rotationLiftClass a f hE hsur) (rotationLiftClass a g hE (r j).property) < 1/20 := by
      change dist (Φ i) (Φ (r j)) < 1/20
      rw [hr j]
      exact hd
    obtain ⟨b,hb,c,t,ht,hc⟩ := rotation_rigidity_of_near_lift_classes a hE f g hsur (r j).property hnear
    obtain ⟨u,χ,hχ⟩ := rotationAffinePhases_character a hE hb
    refine ⟨repr (j,χ),mem_range_self _,c*u,t,ht,?_⟩
    filter_upwards [hc,hχ,AEEqFun.coeFn_mk q hq.stronglyMeasurable.aestronglyMeasurable,
      AEEqFun.coeFn_div f g,AEEqFun.coeFn_div (f/g) b] with x hx hu hf hg hb'
    change f x = q x at hf
    change (f/g) x = f x/g x at hg
    change ((f/g)/b) x = (f/g) x/b x at hb'
    change q x/(g x*χ x) = (c*u)*(t (a*x)/t x)
    rw [hb',hg,hf,hu] at hx
    calc
      q x/(g x*χ x) = ((q x/g x)/χ x/u)*u := by rw [div_mul_cancel,div_div]
      _ = (q x/g x/(u*χ x))*u := by rw [div_div (q x/g x) (χ x) u,mul_comm (χ x) u]
      _ = _ := by rw [hx]; ac_rfl

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- On an ergodic pure order-one system a countable list represents every
second-type circle cocycle modulo a constant and a measurable boundary. -/
theorem countable_order_one_type_two_classes (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (ho : cornerFactor 2 T = mX) :
    ∃ D : Set (X → Circle), D.Countable ∧ (∀ r ∈ D, Measurable r) ∧
      ∀ (q : X → Circle), Measurable q → HasCubePhase T 2 q →
        ∃ r ∈ D, HasCubePhase T 1 (fun x => q x/r x) := by
  obtain ⟨M⟩ := kronecker_rotation_model T hE ho
  let S := haarRotation M.generator
  have hS := M.rotation_ergodic hE
  obtain ⟨D,hD,hm,hrep⟩ := countable_rotation_CL_classes M.generator
    (by simpa only [haarRotation,zpow_one] using hS)
  refine ⟨(fun r => r ∘ M.code) '' D,hD.image _,?_,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact (hm r hr).comp M.projects.measurable
  · intro q hq ht
    let q' := q ∘ M.readout
    have hq' := hq.comp M.lifts.measurable
    have ht' := hasCubePhase_pullback_ae S T 2 M.readout M.lifts M.readout_time q ht
    obtain ⟨r,hr,c,b,hb,he⟩ := hrep q' hq' (rotation_cl_of_type_two M.generator hS q' hq' ht')
    refine ⟨r ∘ M.code,mem_image_of_mem _ hr,(hasCubePhase_one_iff_quasi T hE _
      (hq.div ((hm r hr).comp M.projects.measurable))).mpr ⟨c,b ∘ M.code,hb.comp M.projects.measurable,?_⟩⟩
    filter_upwards [M.decode,M.time,M.projects.quasiMeasurePreserving.ae he] with x hx htX hz
    change M.readout (M.code x) = x at hx
    change q (M.readout (M.code x))/r (M.code x) = c*(b (M.generator*M.code x)/b (M.code x)) at hz
    change q x/r (M.code x) = c*(b (M.code (T.shift 1 x))/b (M.code x))
    simpa only [htX 1,zpow_one,hx] using hz

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

private theorem countable_classes_of_cocycle_descent (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    {p : X → Y} (hp : MeasurePreserving p μ η) (ht : ∀ n, p ∘ T.shift n =ᵐ[μ] S.shift n ∘ p)
    (H : HasCountableTypeTwoClasses S)
    (hs : ∀ q : X → Circle, Measurable q → HasCubePhase T 2 q →
      ∃ (τ : Y → Circle) (b : X → Circle), Measurable τ ∧ Measurable b ∧ HasCubePhase S 2 τ ∧
        ∀ᵐ x ∂μ, q x = τ (p x)*(b (T.shift 1 x)/b x)) : HasCountableTypeTwoClasses T := by
  obtain ⟨D,hD,hM,hR⟩ := H
  refine ⟨(fun r => r ∘ p) '' D,hD.image _,?_,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact (hM r hr).comp hp.measurable
  · intro q hq hqt
    obtain ⟨τ,b,hτ,hb,hτt,he⟩ := hs q hq hqt
    obtain ⟨r,hr,hτr⟩ := hR τ hτ hτt
    have flow := hasCubePhase_pullback_ae T S 1 p hp ht _ hτr
    refine ⟨r ∘ p,mem_image_of_mem _ hr,(hasCubePhase_iff_of_ae_gauge T 1 ((fun y => τ y/r y) ∘ p)
      (fun x => q x/(r ∘ p) x) b hb ?_).mp flow⟩
    filter_upwards [he] with x hx
    simp only [comp_apply,hx,div_eq_mul_inv]
    ac_rfl

/-- On a system of order at most two, move type-two cocycles to the
Kronecker base of one common connected cover, then descend countability
along its measured map onto the whole original system. -/
theorem countable_pure_two_classes (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (ho : cornerFactor 3 T = mX) : HasCountableTypeTwoClasses T := by
  obtain ⟨η,hη,S,⟨A⟩⟩ := exists_full_abelian_corner_cover 1 T hE ho
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability A.Fiber)) η := measurePreserving_fst
  have hpt (n : ℤ) : Prod.fst ∘ E.shift n =ᵐ[η.prod (compactHaarProbability A.Fiber)] S.shift n ∘ Prod.fst := .rfl
  have hS := ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (hpt 1)
  let : ConnectedSpace A.Fiber := A.quadratic_fiber_connected
  apply countable_type_two_classes_of_factor E T A.projects A.time A.ergodic hE
  apply countable_classes_of_cocycle_descent E S hp hpt (countable_order_one_type_two_classes S hS A.base_order)
  intro q hq ht
  obtain ⟨τ,b,hτ,hb,he⟩ := A.relative_type_descent q hq ht
  exact ⟨τ,b,hτ,hb,hasCubePhase_of_pure_pullback E S 2 hp hpt hS A.order τ hτ
    ((hasCubePhase_iff_of_ae_gauge E 2 (τ ∘ Prod.fst) q b hb he).mpr ht),he⟩

/-- For every ergodic probability system, countably many Borel cocycles
represent the entire second type modulo quasi-coboundaries. -/
theorem countable_ergodic_type_two_classes (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    HasCountableTypeTwoClasses T := by
  let p := T.factorCode (cornerFactor 3 T)
  let S := T.codedBase (cornerFactor_le 3 T) (cornerFactor_invariant 3 T)
  have hp : MeasurePreserving p μ (μ.map p) :=
    ⟨(T.measurable_factorCode (cornerFactor_invariant 3 T)).mono (cornerFactor_le _ T) le_rfl,rfl⟩
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have hpt (n : ℤ) : p ∘ T.shift n =ᵐ[μ] S.shift n ∘ p := ae_of_all _ (T.factorCode_shift n)
  have hS := ergodic_ae_factor hp hE (S.preserves 1).measurable (hpt 1)
  exact countable_classes_of_cocycle_descent T S hp hpt
    (countable_pure_two_classes S hS (coded_cornerFactor_eq T 2)) (type_cocycle_on_canonical_factor T hE 2)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem hasCubePhase_measurableEquiv_iff (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν) (d : ℕ)
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (ht : ∀ k : ℕ, ∀ x, e (T.shift k x) = S.shift k (e x)) (q : Y → Circle) :
    HasCubePhase S d q ↔ HasCubePhase T d (q ∘ e) := by
  refine ⟨hasCubePhase_pullback T S d e he ht q,fun h => ?_⟩
  have ht' (k : ℕ) (y : Y) : e.symm (S.shift k y) = T.shift k (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,ht,e.apply_symm_apply]
  have hh := hasCubePhase_pullback S T d e.symm (he.symm e) ht' (q ∘ e) h
  simpa only [Function.comp_def,e.apply_symm_apply] using hh

/-- Transport the full ergodic-component law under a commuting integer
action, using its action on the invariant sigma algebra. -/
theorem componentKernel_commuting_shift (T F : StationaryIntAction X μ)
    (hc : ∀ k l x, F.shift k (T.shift l x) = T.shift l (F.shift k x)) (k : ℤ) :
    let J := ergodicComponentKernel μ (T.shift 1)
    ∀ᵐ x ∂μ, J (F.shift k x) = (J x).map (F.shift k) :=
  F.condExpKernel_shift (MeasurableSpace.invariants_le (T.shift 1))
    (fun n => MeasurableSpace.measurable_invariants_of_semiconj (F.preserves n).measurable (hc n 1)) k

theorem component_type_event_invariant (T F : StationaryIntAction X μ) (d : ℕ) (K : Kernel X X) [IsMarkovKernel K]
    (hk : ∀ x, MeasurePreserving (T.shift 1) (K x) (K x)) (heq : (K : X → Measure X) =ᵐ[μ] ergodicComponentKernel μ (T.shift 1))
    (hc : ∀ k l x, F.shift k (T.shift l x) = T.shift l (F.shift k x)) (k : ℤ) (q b : X → Circle) (hb : Measurable b)
    (he : ∀ x, q (F.shift k x) = q x*(b (T.shift 1 x)/b x)) :
    let E := {x | HasCubePhase (T.withInvariantMeasure (K x) (hk x)) d q}
    F.shift k ⁻¹' E =ᵐ[μ] E := by
  filter_upwards [heq,(F.preserves k).quasiMeasurePreserving.ae heq,componentKernel_commuting_shift T F hc k] with x h₁ h₂ hmap
  let V (y : X) := T.withInvariantMeasure (K y) (hk y)
  let e := F.shiftMeasurableEquiv k
  have hp : MeasurePreserving e (K x) (K (F.shift k x)) := ⟨(F.preserves k).measurable,by
    change (K x).map (F.shift k) = K (F.shift k x)
    rw [h₁,h₂,hmap]⟩
  have ht (n : ℕ) (y : X) : e ((V x).shift n y) = (V (F.shift k x)).shift n (e y) := hc k n y
  change HasCubePhase (V (F.shift k x)) d q ↔ HasCubePhase (V x) d q
  exact (hasCubePhase_measurableEquiv_iff (V x) (V (F.shift k x)) d e hp ht q).trans
    (hasCubePhase_iff_of_gauge (V x) d q (q ∘ e) b hb he).symm

end

end OddLogChowla

end
