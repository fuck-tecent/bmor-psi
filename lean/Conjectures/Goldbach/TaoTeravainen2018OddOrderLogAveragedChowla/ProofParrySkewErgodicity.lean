import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPureRotationDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Algebra.OpenSubgroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareTypeRootInduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHaarCoordinateCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- A circle eigenfunction of the extension cannot transform by a nontrivial
vertical character. Its ratio at the first two vertices is diagonal-invariant;
moving just the first column of one half of the third cube fixes this ratio. -/
theorem AbelianQuadraticCover.eigenphase_vertical_trivial (A : AbelianQuadraticCover T S) (χ : A.Fiber →* Circle)
    (e : X × A.Fiber → Circle) (hm : Measurable e) (d : Circle)
    (ht : ∀ᵐ z ∂μ.prod (compactHaarProbability A.Fiber), e ((A.cocycle.groupLift (compactHaarProbability A.Fiber)).shift 1 z) = d*e z)
    (hv : ∀ g z, e (fiberLeft g z) = χ g*e z) : χ = 1 := by
  let ξ := compactHaarProbability A.Fiber
  let γ := μ.prod ξ
  let E := A.cocycle.groupLift ξ
  let ρ := parallelogramLaw E
  let J (z : SquareVertices (X × A.Fiber)) : ℂ := ((e z.1.1/e z.1.2 : Circle) : ℂ)
  have hJ : Measurable J := measurable_subtype_coe.comp
    ((hm.comp (measurable_fst.comp measurable_fst)).div (hm.comp (measurable_snd.comp measurable_fst)))
  have hp : MeasurePreserving Prod.fst ρ (γ.prod γ) := ⟨measurable_fst,relativeSquare_map_fst _ _⟩
  have h₁ : MeasurePreserving (fun z : SquareVertices (X × A.Fiber) => z.1.1) ρ γ := measurePreserving_fst.comp hp
  have h₂ : MeasurePreserving (fun z : SquareVertices (X × A.Fiber) => z.1.2) ρ γ := measurePreserving_snd.comp hp
  have hi : J ∘ E.diagonal.cubeStep.shift 1 =ᵐ[ρ] J := by
    filter_upwards [h₁.quasiMeasurePreserving.ae ht,h₂.quasiMeasurePreserving.ae ht] with z h₁ h₂
    change ((e (E.shift 1 z.1.1)/e (E.shift 1 z.1.2) : Circle):ℂ) = ((e z.1.1/e z.1.2:Circle):ℂ)
    rw [h₁,h₂,mul_div_mul_left_eq_div]
  apply MonoidHom.ext
  intro g
  let L := fiberLeft (Y := X) g
  have hL : Measurable L := (measurePreserving_fiberLeft (η := μ) g).measurable
  have hcol := (A.edges g).1
  have hfixed := (fixed_of_preserving_half E.diagonal.cubeStep ((hL.prodMap measurable_id).prodMap (hL.prodMap measurable_id)) hcol).2 J hJ hi
  obtain ⟨z,hz⟩ := hfixed.exists
  change ((e (L z.1.1)/e z.1.2:Circle):ℂ) = ((e z.1.1/e z.1.2:Circle):ℂ) at hz
  have hle := Circle.ext hz
  rw [hv] at hle
  change χ g = 1
  exact mul_right_cancel ((div_left_inj.mp hle).trans (one_mul _).symm)

/-- A character cocycle which is cohomologous to a scalar on the base gives
such a vertical eigenphase by dividing its fiber coordinate by the transfer. -/
theorem AbelianQuadraticCover.character_quasi_trivial (A : AbelianQuadraticCover T S) (χ : A.Fiber →* Circle) (hc : Continuous χ)
    (d : Circle) (b : X → Circle) (hb : Measurable b)
    (ht : ∀ᵐ x ∂μ, χ (A.cocycle.val 1 x) = d*(b (T.shift 1 x)/b x)) : χ = 1 := by
  let ξ := compactHaarProbability A.Fiber
  let e (z : X × A.Fiber) := χ z.2 / b z.1
  apply A.eigenphase_vertical_trivial χ e ((hc.measurable.comp measurable_snd).div (hb.comp measurable_fst)) d
  · have hp : MeasurePreserving Prod.fst (μ.prod ξ) μ := measurePreserving_fst
    filter_upwards [hp.quasiMeasurePreserving.ae ht] with z hz
    change χ (A.cocycle.val 1 z.1*z.2)/b (T.shift 1 z.1) = d*(χ z.2/b z.1)
    rw [map_mul,hz]
    simp only [div_eq_mul_inv]
    calc
      _ = (b (T.shift 1 z.1)*(b (T.shift 1 z.1))⁻¹)*(d*(χ z.2*(b z.1)⁻¹)) := by ac_rfl
      _ = _ := by simp
  · intro g z
    change χ (g*z.2)/b z.1 = χ g*(χ z.2/b z.1)
    rw [map_mul,mul_div_assoc]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V}
  {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- The original cover has one common spatial rotation base. Every
continuous fiber character has a jointly measurable pair kernel there,
including on disconnected or finite compact groups. -/
theorem AbelianQuadraticCover.exists_rotation_character_pairs (A : AbelianQuadraticCover T S) :
    ∃ M : KroneckerRotationModel T, ∀ (χ : A.Fiber →* Circle) (_hc : Continuous χ),
      let H := compactHaarProbability M.Group
      let φ (x : M.Group) := χ (A.cocycle.val 1 (M.readout x))
      ∃ W : M.Group × M.Group × M.Group → Circle, Measurable W ∧
        ∀ᵐ s ∂H, ∀ᵐ z ∂H.prod H, W (s,M.generator*z.1,M.generator*z.2) =
          (rotationDifference φ s z.2 / rotationDifference φ s z.1) * W (s,z.1,z.2) := by
  let ξ := compactHaarProbability A.Fiber
  have hp : MeasurePreserving Prod.fst (μ.prod ξ) μ := measurePreserving_fst
  have hT := ergodic_ae_factor hp A.ergodic (T.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  obtain ⟨M⟩ := kronecker_rotation_model T hT A.base_order
  refine ⟨M,?_⟩
  intro χ hc
  obtain ⟨g,hg,ht⟩ := A.character_type_two χ hc
  exact M.character_pairs hT (A.cocycle.mapHom χ hc.measurable) g hg (ht.mono fun _ hz => hz 1)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- On any spatial rotation model of the actual base, each
vertical character satisfies the scalar Conze–Lesigne equation for
every spatial translation, with an almost-sure measurable transfer. -/
theorem AbelianQuadraticCover.character_conze_lesigne_on (A : AbelianQuadraticCover T S) (M : KroneckerRotationModel T) :
    ∀ (χ : A.Fiber →* Circle) (_hc : Continuous χ) (s : M.Group),
      HasScalarDifference M.generator (fun x => χ (A.cocycle.val 1 (M.readout x))) s := by
  let ξ := compactHaarProbability A.Fiber
  have hp : MeasurePreserving Prod.fst (μ.prod ξ) μ := measurePreserving_fst
  have hT := ergodic_ae_factor hp A.ergodic (T.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  let R := haarRotation M.generator
  let H := compactHaarProbability M.Group
  intro χ hc
  let f (x : M.Group) := χ (A.cocycle.val 1 (M.readout x))
  have hf : Measurable f := hc.measurable.comp ((A.cocycle.measurable 1).comp M.lifts.measurable)
  obtain ⟨g,hg,htg⟩ := A.character_type_two χ hc
  obtain ⟨W,hW,ht⟩ := M.character_pairs hT (A.cocycle.mapHom χ hc.measurable) g hg (htg.mono fun _ hz => hz 1)
  apply scalar_difference_everywhere
  filter_upwards [ht] with s hs
  let d := rotationDifference f s
  have hd : Measurable d := (hf.comp (measurable_const_mul s)).div hf
  let w (z : M.Group × M.Group) := W (s,z)
  have hw : Measurable w := hW.comp measurable_prodMk_left
  have ht' : ∀ᵐ z ∂H.prod H, w (R.shift 1 z.1,R.shift 1 z.2) = (d z.2/d z.1)*w z := by
    filter_upwards [hs] with z hz
    simpa only [w,d,f,R,haarRotation,zpow_one,rotationDifference,Function.comp_apply,StrictFactorCocycle.mapHom] using hz
  obtain ⟨c,b,hb,h⟩ := scalar_coboundary_of_circle_kernel R (M.rotation_ergodic hT) d hd w hw ht'
  refine ⟨c,b,hb,?_⟩
  simpa only [R,haarRotation,zpow_one] using h

/-- There is one spatial model supporting the equations of all characters. -/
theorem AbelianQuadraticCover.character_conze_lesigne (A : AbelianQuadraticCover T S) :
    ∃ M : KroneckerRotationModel T, ∀ (χ : A.Fiber →* Circle) (_hc : Continuous χ) (s : M.Group),
      HasScalarDifference M.generator (fun x => χ (A.cocycle.val 1 (M.readout x))) s := by
  obtain ⟨M,_⟩ := A.exists_rotation_character_pairs
  exact ⟨M,A.character_conze_lesigne_on M⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- A positive power of a nontrivial vertical character cocycle of the actual
quadratic cover cannot be cohomologous to a scalar. -/
theorem AbelianQuadraticCover.character_power_quasi_trivial (A : AbelianQuadraticCover T S) (χ : A.Fiber →* Circle)
    (hc : Continuous χ) {n : ℕ} (hn : 0 < n) (d : Circle) (b : X → Circle) (hb : Measurable b)
    (ht : ∀ᵐ x ∂μ, χ (A.cocycle.val 1 x)^n = d*(b (T.shift 1 x)/b x)) : χ = 1 := by
  obtain ⟨M,hM⟩ := A.character_conze_lesigne
  let H := compactHaarProbability M.Group
  let a := M.generator
  let f (y : M.Group) := χ (A.cocycle.val 1 (M.readout y))
  have hf : Measurable f := hc.measurable.comp ((A.cocycle.measurable 1).comp M.lifts.measurable)
  have hp : rotationQuasiCoboundary a (fun y => f y^n) := by
    refine ⟨d,b ∘ M.readout,hb.comp M.lifts.measurable,?_⟩
    filter_upwards [M.lifts.quasiMeasurePreserving.ae ht,M.readout_time 1] with y h₁ h₂
    have he : M.readout (a*y) = T.shift 1 (M.readout y) := by simpa only [a,comp_apply,haarRotation,zpow_one] using h₂
    simpa only [f,comp_apply,he] using h₁
  have hproj : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  have hT := ergodic_ae_factor hproj A.ergodic (T.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  have hE : Ergodic (fun y => a*y) H := by simpa only [a,H,haarRotation,zpow_one] using M.rotation_ergodic hT
  obtain ⟨e,v,hv,h⟩ := rotationQuasiCoboundary_of_power a hE hf (hM χ hc) hn hp
  apply A.character_quasi_trivial χ hc e (v ∘ M.code) (hv.comp M.projects.measurable)
  filter_upwards [M.projects.quasiMeasurePreserving.ae h,M.decode,M.time] with x h₁ h₂ h₃
  have ht' : M.code (T.shift 1 x) = a*M.code x := by simpa only [a,zpow_one] using h₃ 1
  change M.readout (M.code x) = x at h₂
  change χ (A.cocycle.val 1 (M.readout (M.code x))) = e*(v (a*M.code x)/v (M.code x)) at h₁
  simpa only [comp_apply,h₂,ht'] using h₁

/-- The compact abelian fiber of the actual cover has no nontrivial
continuous character of finite order. -/
theorem AbelianQuadraticCover.finite_order_character_trivial (A : AbelianQuadraticCover T S) (χ : A.Fiber →* Circle)
    (hc : Continuous χ) {n : ℕ} (hn : 0 < n) (hχ : χ^n = 1) : χ = 1 := by
  apply A.character_power_quasi_trivial χ hc hn 1 (fun _ => 1) measurable_const
  exact ae_of_all _ fun x => by simpa using congrArg (fun F : A.Fiber →* Circle => F (A.cocycle.val 1 x)) hχ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set

noncomputable section

/-- Finite-order circle characters detect disconnected compact abelian groups:
a clopen neighborhood contains an open subgroup, whose finite abelian quotient
has characters separating points. -/
theorem compact_connected_of_torsion_characters {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (ht : ∀ (χ : G →* Circle), Continuous χ → ∀ n : ℕ, 0 < n → χ^n = 1 → χ = 1) : ConnectedSpace G := by
  classical
  have hall (A : Set G) (hA : IsClopen A) (ha : 1 ∈ A) : A = univ := by
    obtain ⟨K,hK⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hA ha
    apply Set.eq_univ_of_forall
    intro x
    apply hK
    by_contra hx
    let Q := G ⧸ K.toSubgroup
    letI : Fintype Q := Fintype.ofFinite Q
    let p := QuotientGroup.mk' K.toSubgroup
    have hp : p x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
    let y : Additive Q := Additive.ofMul (p x)
    obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr (show y ≠ 0 from hp)
    let φ : Q →* Circle := (AddChar.circleEquivComplex.symm ψ).toMonoidHom
    let χ := φ.comp p
    have hc : Continuous χ := (continuous_of_discreteTopology (f := φ)).comp QuotientGroup.continuous_mk
    have hpow : χ^(Fintype.card Q) = 1 := by
      apply MonoidHom.ext
      intro g
      change (φ (p g))^(Fintype.card Q) = 1
      rw [←map_pow,pow_card_eq_one,map_one]
    have he := congrArg (fun F : G →* Circle => (F x : ℂ)) (ht χ hc _ Fintype.card_pos hpow)
    exact hψ he
  apply connectedSpace_iff_clopen.mpr
  refine ⟨inferInstance,fun A hA => ?_⟩
  by_cases h : 1 ∈ A
  · exact Or.inr (hall A hA h)
  · left
    simpa using congrArg (fun s : Set G => sᶜ) (hall Aᶜ hA.compl h)

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- Connectedness of the compact abelian fiber belonging to a genuine order-two
cover, including the degenerate trivial fiber. -/
theorem AbelianQuadraticCover.fiber_connected (A : AbelianQuadraticCover T S) : ConnectedSpace A.Fiber :=
  compact_connected_of_torsion_characters fun χ hc _ hn hpow => A.finite_order_character_trivial χ hc hn hpow

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X Y W : Type*} [MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace W] {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]
  {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

theorem fullCubeFactorMap_fixed_root (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (p : X → Y) (L : X → X) (h : ∀ x, p (L x) = p x) (d : ℕ) (z : (fullCubeCoordinates d T).cube.Space) :
    fullCubeFactorMap T S p d (singleCubeRoot T L d z) = fullCubeFactorMap T S p d z := by
  induction d with
  | zero => exact h z
  | succ d ih => exact Prod.ext (ih z.1) rfl

/-- A character of a genuine adjacent structure group cannot have the
lower type unless it is trivial. The base formula for its alternating
mode is unchanged by a single-root vertical translation. -/
theorem AbelianCornerCover.character_trivial_of_lower_type {d : ℕ} (A : AbelianCornerCover d S R)
    (χ : A.Fiber →* Circle) (hc : Continuous χ)
    (h : HasCubePhase S d (fun y => χ (A.cocycle.val 1 y))) : χ = 1 := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates (d+1) E
  let f (x : Y × A.Fiber) := χ x.2
  let q (y : Y) := χ (A.cocycle.val 1 y)
  let π := fullCubeFactorMap E S Prod.fst (d+1)
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability A.Fiber)) η := measurePreserving_fst
  obtain ⟨F,_,he⟩ := cube_mode_from_base_type E d Prod.fst hp (fun _ _ => rfl)
    f (hc.measurable.comp measurable_snd) q (fun x => map_mul χ _ _) h
  let m (z : (fullCubeCoordinates (d+1) S).cube.Space) := F z.1/F z.2
  change circleCubeMode E (d+1) f =ᵐ[P.cube.measure] m ∘ π at he
  apply MonoidHom.ext
  intro u
  let L := fiberRight (Y := Y) u
  let J := singleCubeRoot E L (d+1)
  have hJ := A.vertical_root_preserves u
  obtain ⟨z,hz,hJz⟩ := (he.and (hJ.quasiMeasurePreserving.ae he)).exists
  have hπ : π (J z) = π z := fullCubeFactorMap_fixed_root E S Prod.fst L (fun _ => rfl) _ z
  have hm : circleCubeMode E (d+1) f (J z) = circleCubeMode E (d+1) f z := hJz.trans ((congrArg m hπ).trans hz.symm)
  have hr := circleCubeMode_singleRoot_ratio E (d+1) f L z
  change circleCubeMode E (d+1) f (J z) / circleCubeMode E (d+1) f z =
    χ ((P.cube.origin z).2 * u) / χ (P.cube.origin z).2 at hr
  rw [hm,div_self',map_mul,mul_div_cancel_left] at hr
  exact hr.symm

theorem AbelianCornerCover.fiber_connected_of_root {d : ℕ} (A : AbelianCornerCover d S R)
    (hroot : HasTypeRootProperty S d) : ConnectedSpace A.Fiber := by
  apply compact_connected_of_torsion_characters
  intro χ hc n hn hχ
  let q (y : Y) := χ (A.cocycle.val 1 y)
  obtain ⟨F,hF,hFt⟩ := A.character_type χ hc
  have ht : HasCubePhase S (d+1) q := ⟨F,hF,hFt.mono fun _ hx => hx 1⟩
  apply A.character_trivial_of_lower_type χ hc
  apply hroot q (hc.measurable.comp (A.cocycle.measurable 1)) n hn ht
  have he : (fun x => q x^n) = (fun x => (fun _ : Y => (1 : Circle)) (S.shift 1 x) / 1) := by
    funext x
    have hx := congrArg (fun φ : A.Fiber →* Circle => φ (A.cocycle.val 1 x)) hχ
    change χ (A.cocycle.val 1 x)^n = 1 at hx
    simpa only [q,div_one] using hx
  rw [he]
  exact hasCubePhase_boundary S d (fun _ => 1) measurable_const

theorem AbelianCornerCover.quadratic_fiber_connected (A : AbelianCornerCover 1 S R) : ConnectedSpace A.Fiber := by
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability A.Fiber)) η := measurePreserving_fst
  have hS := ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  exact A.fiber_connected_of_root (fun q hq _ hn ht hpow => order_one_type_root S hS A.base_order q hq hn ht hpow)

/-- The second-order root theorem on the actual quadratic skew model,
including rotations with a disconnected Kronecker group. -/
theorem AbelianCornerCover.quadratic_type_root (A : AbelianCornerCover 1 S R) :
    HasTypeRootProperty (A.cocycle.groupLift (compactHaarProbability A.Fiber)) 2 := by
  let : ConnectedSpace A.Fiber := A.quadratic_fiber_connected
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability A.Fiber)) η := measurePreserving_fst
  exact A.type_root_of_base (order_one_square_type_root S
    (ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)) A.base_order)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : StationaryIntAction Y η}

/-- A compact abelian skew product over an ergodic base is ergodic if
no nontrivial continuous character of the multiplier has the indicated
type. An ergodic component with the original base marginal would otherwise
give a coboundary in a nontrivial character of its quotient. -/
theorem ergodic_abelian_lift_of_character_obstruction (C : StrictFactorCocycle S mY G)
    (hS : Ergodic (S.shift 1) η) (d : ℕ)
    (ho : ∀ χ : G →* Circle, Continuous χ → HasCubePhase S d (fun y => χ (C.val 1 y)) → χ = 1) :
    Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)) := by
  let H := compactHaarProbability G
  let E := C.groupLift H
  have hp : MeasurePreserving Prod.fst (η.prod H) η := measurePreserving_fst
  obtain ⟨ρ,hρ,hbase⟩ := exists_ergodic_lift_measure (E.preserves 1) hS hp (fun _ => rfl)
  obtain ⟨K,hK,D,b,t,hb,_,_,hD,ht⟩ := exists_haar_component_model S C ρ.toMeasure hbase hρ
  let : IsClosed (K : Set G) := hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : MetricSpace (G ⧸ K) := TopologicalSpace.metrizableSpaceMetric _
  let π := QuotientGroup.mk' K
  let ξ := closedSubgroupHaar K hK
  have hπ₁ : MeasurePreserving Prod.fst (η.prod ξ) η := measurePreserving_fst
  have hfull (g : G) : g ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    by_contra hg
    obtain ⟨ψ,hψ⟩ := compact_character_separates (g := π g) hg
    let χ := ψ.toMonoidHom.comp π
    have hχ : Continuous χ := ψ.continuous.comp QuotientGroup.continuous_mk
    have hkill (u : K) : χ u.val = 1 := by
      change ψ (π u.val) = 1
      rw [show π u.val = 1 from (QuotientGroup.eq_one_iff _).mpr u.property,map_one]
    let f (y : Y) := χ (b y)
    have hf : Measurable f := hχ.measurable.comp hb
    have hh : (fun y => χ (C.val 1 y)) =ᵐ[η] (fun y => f (S.shift 1 y)/f y) := by
      apply ae_eq_of_comp_cover hπ₁ (hχ.measurable.comp (C.measurable 1)) ((hf.comp (S.preserves 1).measurable).div hf)
      filter_upwards [ht 1] with z hz
      have he := congrArg (fun z : Y × G => χ z.2) hz
      change χ (b (S.shift 1 z.1)*((D.val 1 z.1*z.2 : K):G)*t) =
        χ (C.val 1 z.1*(b z.1*(z.2:G)*t)) at he
      simp only [map_mul,hkill,mul_one] at he
      have eq : f (S.shift 1 z.1) = χ (C.val 1 z.1)*f z.1 := mul_right_cancel
        (he.trans (mul_assoc _ _ _).symm)
      change χ (C.val 1 z.1) = f (S.shift 1 z.1)/f z.1
      rw [eq,mul_div_cancel_right]
    have hχ₀ := ho χ hχ ((hasCubePhase_congr S d hh).mpr (hasCubePhase_boundary S d f hf))
    exact hψ (congrArg (fun a : G →* Circle => a g) hχ₀)
  let v (z : Y × K) := b z.1*(z.2:G)*t
  have hv : Measurable v := ((hb.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)).mul measurable_const
  have hj : MeasurePreserving (fun z : Y × K => (z.1,v z)) (η.prod ξ) (η.prod H) := by
    apply joint_law_of_vertical_right_shifts H Prod.fst hπ₁ v hv
    intro g
    let u : K := ⟨g,hfull g⟩
    exact ⟨fiberRight u,measurePreserving_fiberRight u,fun z => ⟨rfl,by
      change b z.1*((z.2:G)*g)*t = (b z.1*(z.2:G)*t)*g; ac_rfl⟩⟩
  exact ergodic_ae_factor hj hD (E.preserves 1).measurable (ht 1)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Topology

noncomputable section

variable {N Y U : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY U)

private abbrev parrySkewLaw := η.prod (compactHaarProbability U)

/-- A central group extension in actual Haar coordinates is ergodic over
its ergodic quotient when its vertical group contains the dense image of
the terminal lower central group and horizontal time generates the
component group. The other nilpotent motions may be represented a.e. -/
theorem ergodic_of_terminal_vertical_action_of_dense
    (A : MeasuredGroupRepresentatives N (Y × U) (parrySkewLaw (η := η) (U := U)))
    (a : N) (hgen : Subgroup.closure (insert a (connectedComponent (1:N))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup N).lowerCentralSeries (n+2) = ⊥)
    (θ : (⊤ : Subgroup N).lowerCentralSeries (n+1) →* U) (hθ : DenseRange θ)
    (hc : ∀ v, Continuous fun g : N => A.phaseTranslate g v)
    (ht : A.act a⁻¹ =ᵐ[η.prod (compactHaarProbability U)] (C.groupLift (compactHaarProbability U)).shift 1)
    (hv : ∀ d : (⊤ : Subgroup N).lowerCentralSeries (n+1),
      A.act d.val⁻¹ =ᵐ[η.prod (compactHaarProbability U)] fiberLeft (θ d))
    (hS : Ergodic (S.shift 1) η) :
    Ergodic ((C.groupLift (compactHaarProbability U)).shift 1) (η.prod (compactHaarProbability U)) := by
  let H := compactHaarProbability U
  let μ := η.prod H
  let E := C.groupLift H
  let D := (⊤ : Subgroup N).lowerCentralSeries (n+1)
  have hp : MeasurePreserving Prod.fst μ η := measurePreserving_fst
  have pull_fix (g : N) (w : (Y × U) →ₘ[μ] Circle) (h : A.phaseTranslate g w = w) :
      w ∘ A.act g⁻¹ =ᵐ[μ] w :=
    (AEEqFun.coeFn_compMeasurePreserving w (A.preserves g⁻¹)).symm.trans
      (ae_of_all _ fun x => congrArg (fun v : (Y × U) →ₘ[μ] Circle => v x) h)
  have base (w : (Y × U) →ₘ[μ] Circle) (h : A.phaseTranslate a w = w)
      (v : ∀ d : D, A.phaseTranslate d.val w = w) : w ∈ constantCirclePhases μ := by
    have hfixed (u : U) : fiberPhaseAction u w = w := by
      refine hθ.induction_on (p := fun t => fiberPhaseAction t w = w) u
        (isClosed_eq (continuous_fiberPhaseAction.comp (continuous_id.prodMk (continuous_const (y := w))))
          continuous_const) ?_
      intro d
      apply AEEqFun.ext
      filter_upwards [AEEqFun.coeFn_compMeasurePreserving w (measurePreserving_fiberRight (θ d)),
        hv d,pull_fix d.val w (v d)] with z he hz hx
      refine he.trans ?_
      change w (z.1,z.2*θ d) = w z
      rw [mul_comm,←show A.act d.val⁻¹ z = (z.1,θ d*z.2) from hz]
      exact hx
    have hright (u : U) : ∀ᵐ z ∂μ, w (fiberRight u z) = w z := by
      filter_upwards [AEEqFun.coeFn_compMeasurePreserving w (measurePreserving_fiberRight u)] with z he
      exact he.symm.trans (congrArg (fun f : FiberPhase η U => f z) (hfixed u))
    obtain ⟨b,hb,he⟩ := exists_base_of_right_invariant w w.measurable hright
    have hd : b ∘ S.shift 1 =ᵐ[η] b := by
      apply ae_eq_of_comp_cover hp (hb.comp (S.preserves 1).measurable) hb
      filter_upwards [(E.preserves 1).quasiMeasurePreserving.ae he,he,ht,pull_fix a w h] with z h₁ h₂ h₃ h₄
      exact h₁.symm.trans ((congrArg w h₃).symm.trans (h₄.trans h₂))
    obtain ⟨q,hq⟩ := hS.ae_eq_const_of_ae_eq_comp₀ hb.nullMeasurable hd
    refine ⟨q,AEEqFun.ext ((AEEqFun.coeFn_const _ q).trans ?_)⟩
    filter_upwards [he,hp.quasiMeasurePreserving.ae_eq_comp hq] with z hz hz'
    exact (hz.trans hz').symm
  apply ergodic_abelian_lift_of_character_obstruction C hS 0
  intro χ hχ hboundary
  obtain ⟨b,hb,he⟩ := hboundary
  change ∀ᵐ y ∂η, b (S.shift 1 y) = χ (C.val 1 y)*b y at he
  let F (z : Y × U) := χ z.2 / b z.1
  have hF : Measurable F := (hχ.measurable.comp measurable_snd).div (hb.comp measurable_fst)
  let f : (Y × U) →ₘ[μ] Circle := AEEqFun.mk F hF.aestronglyMeasurable
  have heF : (f : (Y × U) → Circle) =ᵐ[μ] F := AEEqFun.coeFn_mk _ _
  have htime : A.phaseTranslate a f = f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving f (A.preserves a⁻¹),
      (A.preserves a⁻¹).quasiMeasurePreserving.ae_eq_comp heF,ht,heF,hp.quasiMeasurePreserving.ae he] with z h₁ h₂ h₃ h₄ h₅
    refine (h₁.trans h₂).trans (Eq.trans ?_ h₄.symm)
    change F (A.act a⁻¹ z) = F z
    rw [h₃]
    change χ (C.val 1 z.1*z.2)/b (S.shift 1 z.1) = χ z.2/b z.1
    rw [h₅,map_mul,mul_div_mul_left_eq_div]
  have hscalar (d : D) : A.phaseTranslate d.val f = AEEqFun.const (Y × U) (χ (θ d))*f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving f (A.preserves d.val⁻¹),
      (A.preserves d.val⁻¹).quasiMeasurePreserving.ae_eq_comp heF,hv d,heF,
      AEEqFun.coeFn_mul (AEEqFun.const (Y × U) (χ (θ d))) f,AEEqFun.coeFn_const (Y × U) (χ (θ d))]
      with z h₁ h₂ h₃ h₄ h₅ h₆
    refine (h₁.trans h₂).trans (Eq.trans ?_ h₅.symm)
    change F (A.act d.val⁻¹ z) = AEEqFun.const (Y × U) (χ (θ d)) z*f z
    rw [h₃,h₆,h₄]
    change χ (θ d*z.2)/b z.1 = χ (θ d)*(χ z.2/b z.1)
    rw [map_mul,mul_div_assoc]
  have hk := A.terminal_character_trivial a hgen n hn f (hc f) htime (χ.comp θ) hscalar base
  apply MonoidHom.ext
  intro u
  exact hθ.induction_on u (isClosed_eq hχ continuous_const) hk

/-- The surjective terminal-action criterion. -/
theorem ergodic_of_terminal_vertical_action
    (A : MeasuredGroupRepresentatives N (Y × U) (parrySkewLaw (η := η) (U := U)))
    (a : N) (hgen : Subgroup.closure (insert a (connectedComponent (1:N))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup N).lowerCentralSeries (n+2) = ⊥)
    (θ : (⊤ : Subgroup N).lowerCentralSeries (n+1) →* U) (hθ : Surjective θ)
    (hc : ∀ v, Continuous fun g : N => A.phaseTranslate g v)
    (ht : A.act a⁻¹ =ᵐ[η.prod (compactHaarProbability U)] (C.groupLift (compactHaarProbability U)).shift 1)
    (hv : ∀ d : (⊤ : Subgroup N).lowerCentralSeries (n+1),
      A.act d.val⁻¹ =ᵐ[η.prod (compactHaarProbability U)] fiberLeft (θ d))
    (hS : Ergodic (S.shift 1) η) :
    Ergodic ((C.groupLift (compactHaarProbability U)).shift 1) (η.prod (compactHaarProbability U)) :=
  ergodic_of_terminal_vertical_action_of_dense C A a hgen n hn θ hθ.denseRange hc ht hv hS

end

end OddLogChowla

end
