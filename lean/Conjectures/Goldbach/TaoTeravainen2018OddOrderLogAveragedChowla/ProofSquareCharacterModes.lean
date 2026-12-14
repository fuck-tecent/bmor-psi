import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofConditionalCoordinates
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Algebra.Polynomial.Roots
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.MeasureTheory.Group.Prod
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology
open scoped commutatorElement

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : MeasuredGroupRepresentatives G X μ)

namespace MeasuredGroupRepresentatives

/-- A horizontal derivative of an invariant vertical eigenphase descends
to the ergodic quotient whenever its time commutator is vertical.
A nonzero overlap then makes the derivative constant. -/
theorem projective_of_vertical_derivative (a b : G) (C : Subgroup G) (hC : C ≤ Subgroup.center G)
    (hc : ⁅a,b⁆ ∈ C) (f : X →ₘ[μ] Circle) (ht : A.phaseTranslate a f = f)
    (χ : C →* Circle) (hχ : ∀ d : C, A.phaseTranslate d.val f = AEEqFun.const X (χ d)*f)
    (hbase : ∀ w : X →ₘ[μ] Circle, A.phaseTranslate a w = w → (∀ d : C, A.phaseTranslate d.val w = w) →
      w ∈ constantCirclePhases μ)
    (hn : circlePhaseMean μ (A.phaseTranslate b f/f) ≠ 0) : b ∈ A.scalarPhaseDirections f := by
  let w := A.phaseTranslate b f/f
  let d : C := ⟨⁅a,b⁆,hc⟩
  have he : a*b = (b*a)*d.val := by
    calc
      _ = d.val*(b*a) := by simp [d,commutatorElement_def,mul_assoc]
      _ = _ := (Subgroup.mem_center_iff.mp (hC hc) (b*a)).symm
  have htime : A.phaseTranslate a w = AEEqFun.const X (χ d)*w := by
    change A.phaseTranslate a (A.phaseTranslate b f/f) = _
    rw [map_div,ht,← A.phaseTranslate_mul,he,A.phaseTranslate_mul,hχ,map_mul,A.phaseTranslate_const,
      A.phaseTranslate_mul,ht]
    simp only [w,mul_div_assoc]
  have hm := congrArg (circlePhaseMean μ) htime
  rw [A.phaseMean_translate,circlePhaseMean_const_mul] at hm
  have h1 : χ d = 1 := Circle.ext (mul_right_cancel₀ hn (hm.symm.trans (one_mul _).symm))
  rw [h1] at htime
  change A.phaseTranslate a w = 1*w at htime
  have hfix : A.phaseTranslate a w = w := htime.trans (one_mul _)
  have hv (t : C) : A.phaseTranslate t.val w = w := by
    have hcomm := Subgroup.mem_center_iff.mp (hC t.property) b
    change A.phaseTranslate t.val (A.phaseTranslate b f/f) = _
    rw [map_div,← A.phaseTranslate_mul,←hcomm,A.phaseTranslate_mul,hχ,map_mul,A.phaseTranslate_const]
    simp [w]
  obtain ⟨β,hβ⟩ := hbase w hfix hv
  exact ⟨β,div_eq_iff_eq_mul.mp hβ.symm⟩

/-- This gives the invariant-phase hypothesis in the derivative test
from an actual compact vertical action with transitive fibers and an
ergodic measured factor. -/
theorem invariant_phase_constant_of_vertical_model {U Y : Type*} [Group U] [MeasurableSpace U]
    [MeasurableMul₂ U] [MulAction U X] [MeasurableSMul₂ U X] [MeasurableSpace Y]
    (m : Measure U) [IsProbabilityMeasure m] [m.IsMulRightInvariant] (a : G) (C : Subgroup G)
    (hact : ∀ u : U, ∃ d : C, A.act d.val⁻¹ =ᵐ[μ] fun x : X => u • x)
    (p : X → Y) (hp : Measurable p) (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y)
    {S : Y → Y} (hcomm : Semiconj p (A.act a⁻¹) S) (hE : Ergodic S (μ.map p))
    (w : X →ₘ[μ] Circle) (ht : A.phaseTranslate a w = w) (hv : ∀ d : C, A.phaseTranslate d.val w = w) :
    w ∈ constantCirclePhases μ := by
  have h (g : G) (he : A.phaseTranslate g w = w) : w ∘ A.act g⁻¹ =ᵐ[μ] w :=
    (AEEqFun.coeFn_compMeasurePreserving w (A.preserves g⁻¹)).symm.trans
      (ae_of_all _ fun x => congrArg (fun v : X →ₘ[μ] Circle => v x) he)
  have hu (u : U) : ∀ᵐ x ∂μ, w (u • x) = w x := by
    obtain ⟨d,hd⟩ := hact u
    filter_upwards [hd,h d.val (hv d)] with x hx ht'
    exact (congrArg w hx).symm.trans ht'
  obtain ⟨v,hv'⟩ := invariant_phase_constant_over_ergodic_base m p hp s hs hr htrans
    (A.preserves a⁻¹) hcomm hE w w.measurable hu (h a ht)
  exact ⟨v,AEEqFun.ext ((AEEqFun.coeFn_const X v).trans hv'.symm)⟩

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology
open scoped commutatorElement

noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (A : MeasuredGroupRepresentatives G X μ)

namespace MeasuredGroupRepresentatives

/-- At every nilpotency class at least two, a time-invariant vertical
eigenphase has trivial character on the actual terminal commutator
subgroup if the vertical factor has only constant time-invariant phases.
This includes the case where the penultimate group is disconnected. -/
theorem terminal_character_trivial (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (f : X →ₘ[μ] Circle) (hf : Continuous fun g : G => A.phaseTranslate g f) (ht : A.phaseTranslate a f = f)
    (χ : (⊤ : Subgroup G).lowerCentralSeries (n+1) →* Circle)
    (hχ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries (n+1), A.phaseTranslate d.val f = AEEqFun.const X (χ d)*f)
    (hbase : ∀ w : X →ₘ[μ] Circle, A.phaseTranslate a w = w →
      (∀ d : (⊤ : Subgroup G).lowerCentralSeries (n+1), A.phaseTranslate d.val w = w) → w ∈ constantCirclePhases μ) :
    ∀ d, χ d = 1 := by
  let B := (⊤ : Subgroup G).lowerCentralSeries n
  let C := (⊤ : Subgroup G).lowerCentralSeries (n+1)
  have hc : C ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
  let L := A.scalarPhaseDirections f
  let M (g : G) := circlePhaseMean μ (A.phaseTranslate g f/f)
  have hM : Continuous M := (continuous_circlePhaseMean μ).comp (hf.div' continuous_const)
  have hone : M 1 = 1 := by
    change circlePhaseMean μ (A.phaseTranslate 1 f/f) = 1
    rw [A.phaseTranslate_one,div_self',circlePhaseMean_one]
  have hne : ∀ᶠ g in 𝓝 (1:G), M g ≠ 0 := hM.continuousAt.eventually_ne (hone ▸ one_ne_zero)
  have ha : a ∈ L := ⟨1,ht.trans (one_mul _).symm⟩
  have hlocal (b : G) (hb : b ∈ B) (hm : M b ≠ 0) : b ∈ L := by
    have hc' : ⁅a,b⁆ ∈ ⁅(⊤ : Subgroup G),B⁆ := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hb
    rw [Subgroup.commutator_comm] at hc'
    exact A.projective_of_vertical_derivative a b C hc hc' f ht χ hχ hbase hm
  have hB : B ≤ L := by
    cases n with
    | zero =>
      have ho : IsOpen (L : Set G) := L.isOpen_of_mem_nhds (g := (1:G)) (hne.mono fun b hb => hlocal b (Subgroup.mem_top b) hb)
      have hcc := (show IsClopen (L : Set G) from ⟨L.isClosed_of_isOpen ho,ho⟩).connectedComponent_subset L.one_mem
      change ⊤ ≤ L
      rw [←hg]
      exact (Subgroup.closure_le L).mpr (insert_subset ha hcc)
    | succ n =>
      let : ConnectedSpace B := connected_lowerCentral_of_component_and_time a hg n
      let L' := L.subgroupOf B
      have hm : ∀ᶠ b : B in 𝓝 1, M b.val ≠ 0 :=
        (continuous_subtype_val.continuousAt : Tendsto (Subtype.val : B → G) (𝓝 1) (𝓝 (1:G))) hne
      have ho : IsOpen (L' : Set B) := L'.isOpen_of_mem_nhds (g := (1:B)) (hm.mono fun b hb => hlocal b.val b.property hb)
      have hcc := (show IsClopen (L' : Set B) from ⟨L'.isClosed_of_isOpen ho,ho⟩).connectedComponent_subset L'.one_mem
      exact fun b hb => hcc (show (⟨b,hb⟩ : B) ∈ connectedComponent (1:B) by simp)
  have hle : C ≤ χ.ker.map C.subtype := by
    apply Subgroup.commutator_le.mpr
    intro b hb g _
    let hbr (g : G) : ⁅b,g⁆ ∈ C := Subgroup.commutator_mem_commutator hb (Subgroup.mem_top g)
    exact ⟨⟨⁅b,g⁆,hbr g⟩,A.annihilate_central_brackets a b f hg hf ht (hB hb) C hc hbr χ hχ g,rfl⟩
  intro d
  obtain ⟨z,hz,he⟩ := hle d.property
  exact (show z = d from Subtype.ext he) ▸ hz

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

section Recoverable

variable {Ω X Z V : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace V] (ρ : Measure Ω) (p : Ω → Z)

theorem puncture_measurable_recovered (hp : Measurable p) :
    Measurable[recoverableField ρ id p] p :=
  fun s hs => ⟨hp hs,s,hs,.rfl⟩

theorem origin_measurable_recovered {o : Ω → X} (ho : Measurable o) :
    @Measurable Ω X (recoverableField ρ id p) (recoverableField ρ o p) o :=
  fun _ hs => ⟨ho hs.1,hs.2⟩

theorem measurable_recovered_of_ae {f g : Ω → V} (hf : Measurable f)
    (hg : Measurable[recoverableField ρ id p] g) (he : f =ᵐ[ρ] g) :
    Measurable[recoverableField ρ id p] f := by
  intro s hs
  obtain ⟨_,t,ht,he'⟩ := hg hs
  exact ⟨hf hs,t,ht,(he.preimage s).trans he'⟩

end Recoverable

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]
  (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)

theorem fullCubeFactorMap_measurable_of_measurable (p : X → Y) (hp : Measurable p) (d : ℕ) :
    Measurable (fullCubeFactorMap T S p d) := by
  induction d with
  | zero => exact hp
  | succ d ih => exact ih.prodMap ih

/-- A measurable projected root and a measurable puncture determine the
entire projected cube over any source measurable space. -/
theorem measurable_projected_cube_of_root (p : X → Y) (hp : Measurable p)
    {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) {z : Ω → (fullCubeCoordinates d T).cube.Space}
    (hr : Measurable (fun w => p ((fullCubeCoordinates d T).cube.origin (z w))))
    (hv : Measurable (fun w => (fullCubeCoordinates d T).puncture (z w))) :
    Measurable (fun w => fullCubeFactorMap T S p d (z w)) := by
  induction d with
  | zero => exact hr
  | succ d ih =>
    let P := fullCubeCoordinates d T
    have hs : Measurable (fun w => (z w).2) :=
      (measurable_snd : Measurable (Prod.snd : P.Other × P.cube.Space → P.cube.Space)).comp hv
    exact (ih (z := fun w => (z w).1) hr (measurable_fst.comp hv)).prodMk
      ((fullCubeFactorMap_measurable_of_measurable T S p hp d).comp hs)

/-- The alternating mode and all the other vertices determine the circle
observable at the root, including on a nonergodic cube. -/
theorem measurable_root_of_cube_mode (q : X → Circle) (hq : Measurable q)
    {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) {z : Ω → (fullCubeCoordinates d T).cube.Space}
    (hm : Measurable (fun w => circleCubeMode T d q (z w)))
    (hv : Measurable (fun w => (fullCubeCoordinates d T).puncture (z w))) :
    Measurable (fun w => q ((fullCubeCoordinates d T).cube.origin (z w))) := by
  induction d with
  | zero => exact hm
  | succ d ih =>
    apply ih (z := fun w => (z w).1) _ (measurable_fst.comp hv)
    have h := hm.mul ((circleCubeMode_measurable T d hq).comp (measurable_snd.comp hv))
    change Measurable (fun w => circleCubeMode T d q (z w).1 / circleCubeMode T d q (z w).2 * circleCubeMode T d q (z w).2) at h
    simpa only [div_mul_cancel] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  {S : StationaryIntAction Y η}

/-- Over a factor, if a circle observable transforms by the pullback of a
type-k multiplier, its (k+1)-cube mode is a ratio of two base readouts. -/
theorem cube_mode_from_base_type {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (E : StationaryIntAction X μ) (k : ℕ)
    (p : X → Y) (hp : MeasurePreserving p μ η) (ht : ∀ n x, p (E.shift n x) = S.shift n (p x))
    (f : X → Circle) (hf : Measurable f) (q : Y → Circle)
    (hc : ∀ x, f (E.shift 1 x) = q (p x)*f x) (htype : HasCubePhase S k q) :
    let Q := fullCubeCoordinates k S
    let π := fullCubeFactorMap E S p k
    ∃ F : Q.cube.Space → Circle, Measurable F ∧
      circleCubeMode E (k+1) f =ᵐ[(fullCubeCoordinates (k+1) E).cube.measure] fun z => F (π z.1) / F (π z.2) := by
  let P := fullCubeCoordinates k E
  let Q := fullCubeCoordinates k S
  let V := fullCubeCoordinates (k+1) E
  let π := fullCubeFactorMap E S p k
  let Ψ := circleCubeMode E k f
  have hπ := fullCubeFactorMap_preserves E S p hp (fun n x => ht n x) k
  obtain ⟨F,hF,hFt⟩ := htype
  let g (z : P.cube.Space) := Ψ z / F (π z)
  have hg : Measurable g := (circleCubeMode_measurable E k hf).div (hF.comp hπ.measurable)
  have cov (z : P.cube.Space) : Ψ (P.cube.diagonal.shift 1 z) = circleCubeMode S k q (π z) * Ψ z := by
    change alternatingCubeHom k (fun v => f (cubeVertex E k v ((fullCubeCoordinates k E).cube.diagonal.shift 1 z))) =
      alternatingCubeHom k (fun v => q (cubeVertex S k v (fullCubeFactorMap E S p k z))) *
        alternatingCubeHom k (fun v => f (cubeVertex E k v z))
    simp only [cubeVertex_shift,fullCubeFactorMap_vertex,hc]
    exact map_mul (alternatingCubeHom k) (fun v => q (p (cubeVertex E k v z))) (fun v => f (cubeVertex E k v z))
  have inv : g ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] g := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hFt] with z hz
    change Ψ (P.cube.diagonal.shift 1 z) / F (π (P.cube.diagonal.shift 1 z)) = Ψ z / F (π z)
    have hcomm : π (P.cube.diagonal.shift 1 z) = Q.cube.diagonal.shift 1 (π z) :=
      fullCubeFactorMap_signed E S p ht k 1 z
    change F (Q.cube.diagonal.shift 1 (π z)) = circleCubeMode S k q (π z) * F (π z) at hz
    rw [cov,hcomm,hz,mul_div_mul_left_eq_div]
  have hs : ∀ᵐ z ∂V.cube.measure, g z.1 = g z.2 := relativeSquare_shared_invariant P.cube.diagonal hg inv
  refine ⟨F,hF,?_⟩
  filter_upwards [hs] with z hz
  change Ψ z.1 / F (π z.1) = Ψ z.2 / F (π z.2) at hz
  change Ψ z.1 / Ψ z.2 = F (π z.1) / F (π z.2)
  exact div_eq_div_iff_mul_eq_mul.mpr ((div_eq_div_iff_mul_eq_mul.mp hz).trans (mul_comm _ _))

/-- A type-k circle cocycle over a system of order at most k has a skew
product of order at most k. Its invariant k-cube phase agrees on both
halves of the next relative square and solves for the missing root. -/
theorem circle_extension_pure_of_type (D : StrictFactorCocycle S mY Circle) (k : ℕ)
    (hbase : cornerFactor (k+1) S = mY) (htype : HasCubePhase S k (D.val 1)) :
    cornerFactor (k+1) (D.groupLift (compactHaarProbability Circle)) = (inferInstance : MeasurableSpace (Y × Circle)) := by
  let E := D.groupLift (compactHaarProbability Circle)
  let V := fullCubeCoordinates (k+1) E
  let π := fullCubeFactorMap E S Prod.fst k
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability Circle)) η := measurePreserving_fst
  obtain ⟨F,hF,hsame⟩ := cube_mode_from_base_type E k Prod.fst hp (fun _ _ => rfl)
    (Prod.snd : Y × Circle → Circle) measurable_snd (D.val 1) (fun _ => rfl) htype
  let M := recoverableField V.cube.measure id V.puncture
  let : MeasurableSpace V.cube.Space := V.cube.spaceMeasurable
  have hv : Measurable[M] V.puncture := puncture_measurable_recovered _ _ V.measurable
  have hro : @Measurable V.cube.Space (Y × Circle) M (cornerFactor (k+1) E) V.cube.origin :=
    origin_measurable_recovered V.cube.measure V.puncture V.cube.preserves.measurable
  have hb := measurable_cornerFactor_map (T := E) (S := S) hp (fun _ _ => rfl) (k+1)
  rw [hbase] at hb
  have hr : Measurable[M] (fun w => (V.cube.origin w).1) := hb.comp hro
  have hfull : Measurable[M] (fullCubeFactorMap E S Prod.fst (k+1)) :=
    @measurable_projected_cube_of_root _ _ _ _ _ _ _ _ _ _ E S Prod.fst hp.measurable _ M (k+1) id hr hv
  have hhalf : Measurable[M] (fun z : V.cube.Space => F (π z.1) / F (π z.2)) :=
    (hF.comp (measurable_fst.comp hfull)).div (hF.comp (measurable_snd.comp hfull))
  have hm : Measurable[M] (circleCubeMode E (k+1) (Prod.snd : Y × Circle → Circle)) :=
    measurable_recovered_of_ae _ _ (circleCubeMode_measurable E (k+1) measurable_snd) hhalf hsame
  have hf : Measurable[M] (fun z => (V.cube.origin z).2) :=
    @measurable_root_of_cube_mode _ _ _ _ _ E Prod.snd measurable_snd _ M (k+1) id hm hv
  have hroot : Measurable[M] V.cube.origin := hr.prodMk hf
  refine le_antisymm (cornerFactor_le _ E) ?_
  intro a ha
  exact ⟨ha,(hroot ha).2⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

theorem hasCubePhase_congr (d : ℕ) {f g : X → Circle} (he : f =ᵐ[μ] g) :
    HasCubePhase T d f ↔ HasCubePhase T d g := by
  let P := fullCubeCoordinates d T
  have h : ∀ᵐ z ∂P.cube.measure, ∀ v, f (cubeVertex T d v z) = g (cubeVertex T d v z) :=
    ae_all_iff.mpr fun v => (cubeVertex_preserves T d v).quasiMeasurePreserving.ae he
  have hm : circleCubeMode T d f =ᵐ[P.cube.measure] circleCubeMode T d g :=
    h.mono fun _ hx => congrArg (alternatingCubeHom d) (funext hx)
  constructor
  · rintro ⟨b,hb,hbt⟩
    exact ⟨b,hb,(hbt.and hm).mono fun _ h => h.1.trans (congrArg (· * _) h.2)⟩
  · rintro ⟨b,hb,hbt⟩
    exact ⟨b,hb,(hbt.and hm).mono fun _ h => h.1.trans (congrArg (· * _) h.2.symm)⟩

theorem hasCubePhase_iff_of_ae_gauge (d : ℕ) (f g b : X → Circle) (hb : Measurable b)
    (he : ∀ᵐ x ∂μ, g x = f x*(b (T.shift 1 x)/b x)) :
    HasCubePhase T d f ↔ HasCubePhase T d g :=
  (hasCubePhase_iff_of_gauge T d f _ b hb (fun _ => rfl)).trans (hasCubePhase_congr T d (he.mono fun _ h => h.symm))

theorem hasCubePhase_succ_of_type (d : ℕ) {q : X → Circle} (h : HasCubePhase T d q) :
    HasCubePhase T (d+1) q := by
  let P := fullCubeCoordinates d T
  let V := fullCubeCoordinates (d+1) T
  have h₁ : MeasurePreserving Prod.fst V.cube.measure P.cube.measure :=
    ⟨measurable_fst,relativeSquare_map_fst P.cube.measure _⟩
  have h₂ : MeasurePreserving Prod.snd V.cube.measure P.cube.measure :=
    ⟨measurable_snd,relativeSquare_map_snd P.cube.measure _⟩
  obtain ⟨b,hb,hbt⟩ := h
  refine ⟨fun z => b z.1 / b z.2,(hb.comp measurable_fst).div (hb.comp measurable_snd),?_⟩
  filter_upwards [h₁.quasiMeasurePreserving.ae hbt,h₂.quasiMeasurePreserving.ae hbt] with z hx hy
  change b (P.cube.diagonal.shift 1 z.1) / b (P.cube.diagonal.shift 1 z.2) =
    (circleCubeMode T d q z.1 / circleCubeMode T d q z.2) * (b z.1 / b z.2)
  rw [hx,hy,mul_div_mul_comm]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace
open scoped ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem orthonormal_index_countable [SeparableSpace E] {ι : Type*} (v : ι → E) (hv : Orthonormal ℂ v) :
    Countable ι := by
  let d := denseSeq E
  let A (n : ℕ) := support (fun i => ‖inner ℂ (v i) (d n)‖^2)
  have hA (n : ℕ) : (A n).Countable := (hv.inner_products_summable (d n)).countable_support
  apply countable_univ_iff.mp
  apply (countable_iUnion hA).mono
  intro i _
  apply mem_iUnion.mpr
  by_contra! h
  have hall (n : ℕ) : inner ℂ (v i) (d n) = 0 := by
    simpa [A,Function.mem_support] using h n
  have hclosed : IsClosed {w : E | inner ℂ (v i) w = 0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hz : inner ℂ (v i) (v i) = 0 := (denseRange_denseSeq E).induction_on (p := fun w => inner ℂ (v i) w = 0) (v i) hclosed hall
  exact hv.ne_zero i (inner_self_eq_zero.mp hz)

private theorem distinct_unit_eigen_orthogonal (U : E →ₗᵢ[ℂ] E) {c d : Circle} (hne : c ≠ d)
    {v w : E} (hv : U v = (c:ℂ) • v) (hw : U w = (d:ℂ) • w) : inner ℂ v w = 0 := by
  by_contra hn
  have hi := U.inner_map_map v w
  rw [hv,hw,inner_smul_left,inner_smul_right,←mul_assoc] at hi
  have hcoef := mul_right_cancel₀ hn (hi.trans (one_mul _).symm)
  have h : c⁻¹*d = 1 := Circle.ext (by simpa only [Circle.coe_mul,Circle.coe_inv_eq_conj,Circle.coe_one] using hcoef)
  exact hne (inv_mul_eq_one.mp h)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Circle eigenvalues represented by measurable circle eigenfunctions. -/
def phaseEigenvalues (R : X → X) (μ : Measure X) : Set Circle :=
  {c | ∃ b : X → Circle, Measurable b ∧ ∀ᵐ x ∂μ, b (R x) = c*b x}

theorem phaseEigenvalues_countable [StandardBorelSpace X] {R : X → X} (hp : MeasurePreserving R μ μ) :
    (phaseEigenvalues R μ).Countable := by
  classical
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let I := phaseEigenvalues R μ
  choose b hb ht using (fun c : I => c.property)
  let q (c : I) (x : X) : ℂ := b c x
  have hq (c : I) : MemLp (q c) 2 μ := MemLp.of_bound (measurable_subtype_coe.comp (hb c)).aestronglyMeasurable 1
    (ae_of_all _ fun x => by simp [q])
  let v (c : I) := (hq c).toLp (q c)
  let U := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) R hp
  have he (c : I) : U (v c) = (c.val:ℂ) • v c := by
    apply Lp.ext
    filter_upwards [pullComplex_apply hp (v c),hp.quasiMeasurePreserving.ae (hq c).coeFn_toLp,
      (hq c).coeFn_toLp,ht c,Lp.coeFn_smul (c.val:ℂ) (v c)] with x h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₂.trans ((congrArg (fun z : Circle => (z : ℂ)) h₄).trans ((congrArg ((c.val:ℂ)*·) h₃.symm).trans h₅.symm)))
  have ho : Orthonormal ℂ v := by
    refine ⟨?_,fun i j h => distinct_unit_eigen_orthogonal U (fun e => h (Subtype.ext e)) (he i) (he j)⟩
    intro i
    have hnorm : ‖v i‖^2 = 1 := by simpa [v,q] using complex_toLp_norm_sq (hq i)
    nlinarith [norm_nonneg (v i)]
  exact orthonormal_index_countable v ho

/-- A nonzero natural power has finitely many preimages on the circle. -/
theorem countable_circle_power_preimage {A : Set Circle} (hA : A.Countable) {n : ℕ} (hn : 0 < n) :
    ((fun c : Circle => c^n) ⁻¹' A).Countable := by
  classical
  let F (d : Circle) := (fun c : Circle => (c:ℂ)) ⁻¹' ((Polynomial.nthRoots n (d:ℂ)).toFinset : Set ℂ)
  have hF (d : Circle) : (F d).Countable := (Finset.finite_toSet _).countable.preimage Subtype.val_injective
  apply (hA.biUnion fun d _ => hF d).mono
  intro c hc
  refine mem_iUnion.mpr ⟨c^n,mem_iUnion.mpr ⟨hc,?_⟩⟩
  change (c:ℂ) ∈ (Polynomial.nthRoots n ((c^n:Circle):ℂ)).toFinset
  simp [Polynomial.mem_nthRoots hn]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- With a common horizontal increment, the other two base points are
independent Haar variables. -/
def rotationSquare (z : G × G × G) : SquareVertices G := ((z.2.1,z.1*z.2.1),(z.2.2,z.1*z.2.2))

theorem haar_square_three_vertices :
    let ξ := compactHaarProbability G
    MeasurePreserving (fun z : G × G × G => (z.1*z.2.2,z.2.2,z.1*z.2.1)) (ξ.prod (ξ.prod ξ)) (ξ.prod (ξ.prod ξ)) := by
  let ξ := compactHaarProbability G
  let first (z : G × G × G) := (z.1,z.2.2,z.1*z.2.1)
  have hfirst : MeasurePreserving first (ξ.prod (ξ.prod ξ)) (ξ.prod (ξ.prod ξ)) := by
    apply (MeasurePreserving.id ξ).skew_product (g := fun s (w : G × G) => (w.2,s*w.1))
    · exact (measurable_snd.comp measurable_snd).prodMk (measurable_fst.mul (measurable_fst.comp measurable_snd))
    · apply ae_of_all
      intro s
      exact (((MeasurePreserving.id ξ).prod (measurePreserving_mul_left ξ s)).comp Measure.measurePreserving_swap).map_eq
  have hpair : MeasurePreserving (fun w : G × G => (w.1*w.2,w.2)) (ξ.prod ξ) (ξ.prod ξ) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prod_mul_swap_right ξ ξ)
  have ha := measurePreserving_prodAssoc ξ ξ ξ
  have hmiddle := ha.comp ((hpair.prod (MeasurePreserving.id ξ)).comp (ha.symm MeasurableEquiv.prodAssoc))
  exact hmiddle.comp hfirst

/-- The true Host–Kra second cube of an ergodic compact abelian
rotation is exactly the image of three independent Haar variables. -/
theorem rotationSquare_preserves (a : G) (hE : Ergodic ((haarRotation a).shift 1) (compactHaarProbability G)) :
    let ξ := compactHaarProbability G
    MeasurePreserving (rotationSquare (G := G)) (ξ.prod (ξ.prod ξ)) (fullCubeCoordinates 2 (haarRotation a)).cube.measure := by
  let ξ := compactHaarProbability G
  let T := haarRotation a
  rw [ergodic_second_cube_eq _ hE]
  let o (z : SquareVertices G) := (z.2.2,z.2.1,z.1.2)
  let q (z : G × G × G) : SquareVertices G := ((z.2.1/z.1*z.2.2,z.2.2),(z.2.1,z.1))
  let d (w : G × G) := w.1/w.2
  have hq : Measurable q :=
    (((measurable_fst.comp measurable_snd).div measurable_fst).mul (measurable_snd.comp measurable_snd) |>.prodMk
        (measurable_snd.comp measurable_snd)).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hd : Measurable d := measurable_fst.div measurable_snd
  have hi : d ∘ T.diagonal.shift 1 =ᵐ[ξ.prod ξ] d := by
    apply ae_of_all
    intro z
    change (a^ (1 : ℤ)*z.1)/(a^ (1 : ℤ)*z.2) = z.1/z.2
    rw [mul_div_mul_left_eq_div]
  have ho : MeasurePreserving o (parallelogramLaw T) (ξ.prod (ξ.prod ξ)) := parallelogram_three_vertices T hE
  have hw := relativeSquare_shared_invariant T.diagonal hd hi
  have hl : q ∘ o =ᵐ[parallelogramLaw T] id := by
    filter_upwards [hw] with z hz
    change z.1.1/z.1.2 = z.2.1/z.2.2 at hz
    exact Prod.ext (Prod.ext (div_eq_iff_eq_mul.mp hz).symm rfl) rfl
  have hp := (measurePreserving_ae_inverse ho hq hl).comp (haar_square_three_vertices (G := G))
  have he : q ∘ (fun z : G × G × G => (z.1*z.2.2,z.2.2,z.1*z.2.1)) = rotationSquare := by
    funext z
    have hx : z.2.2/(z.1*z.2.2)*(z.1*z.2.1) = z.2.1 := by
      simp [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
    exact congrArg (fun x => ((x,z.1*z.2.1),(z.2.2,z.1*z.2.2))) hx
  exact he ▸ hp

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function
open scoped ComplexConjugate

noncomputable section

def signedCircle (b : Bool) (z : Circle) : Circle := if b then z else z⁻¹

theorem signedCircle_mul (b : Bool) (w z : Circle) :
    signedCircle b (w*z) = signedCircle b w * signedCircle b z := by
  cases b <;> simp [signedCircle,mul_comm]

theorem measurable_signedCircle (b : Bool) : Measurable (signedCircle b) := by
  cases b
  · exact measurable_inv
  · exact measurable_id

variable {X : Type*} [MeasurableSpace X]

def squareCharacterMode (f : X → Circle) (a b c d : Bool) (z : SquareVertices X) : Circle :=
  signedCircle a (f z.1.1) * signedCircle b (f z.1.2) * signedCircle c (f z.2.1) * signedCircle d (f z.2.2)

theorem measurable_squareCharacterMode {f : X → Circle} (hf : Measurable f) (a b c d : Bool) :
    Measurable (squareCharacterMode f a b c d) :=
  (((((measurable_signedCircle a).comp hf).comp (measurable_fst.comp measurable_fst)).mul
    (((measurable_signedCircle b).comp hf).comp (measurable_snd.comp measurable_fst))).mul
    (((measurable_signedCircle c).comp hf).comp (measurable_fst.comp measurable_snd))).mul
    (((measurable_signedCircle d).comp hf).comp (measurable_snd.comp measurable_snd))

theorem squareCharacterMode_firstColumn {f : X → Circle} {L : X → X} {w : Circle} (h : ∀ x, f (L x) = w*f x)
    (a b c d : Bool) (z : SquareVertices X) :
    squareCharacterMode f a b c d (firstColumn L z) =
      (signedCircle a w * signedCircle c w) * squareCharacterMode f a b c d z := by
  rcases z with ⟨⟨x,y⟩,u,v⟩
  simp only [squareCharacterMode,firstColumn,Prod.map_apply,id_eq,h,signedCircle_mul]
  ac_rfl

theorem squareCharacterMode_firstRow {f : X → Circle} {L : X → X} {w : Circle} (h : ∀ x, f (L x) = w*f x)
    (a b c d : Bool) (z : SquareVertices X) :
    squareCharacterMode f a b c d (firstRow L z) =
      (signedCircle a w * signedCircle b w) * squareCharacterMode f a b c d z := by
  rcases z with ⟨⟨x,y⟩,u,v⟩
  simp only [squareCharacterMode,firstRow,Prod.map_apply,id_eq,h,signedCircle_mul]
  ac_rfl

theorem squareCharacterMode_secondColumn {f : X → Circle} {L : X → X} {w : Circle} (h : ∀ x, f (L x) = w*f x)
    (a b c d : Bool) (z : SquareVertices X) :
    squareCharacterMode f a b c d (secondColumn L z) =
      (signedCircle b w * signedCircle d w) * squareCharacterMode f a b c d z := by
  rcases z with ⟨⟨x,y⟩,u,v⟩
  simp only [squareCharacterMode,secondColumn,Prod.map_apply,id_eq,h,signedCircle_mul]
  ac_rfl

theorem signed_square_ne {w : Circle} (h : w^2 ≠ 1) (a : Bool) :
    signedCircle a w * signedCircle a w ≠ 1 := by
  cases a <;> simpa [signedCircle,pow_two,←mul_inv_rev] using h

/-- A nontrivial edge eigenmode pairs to zero against every observable
fixed by that edge. The observable can be any measurable real weight. -/
theorem weighted_mode_vanishes {μ : Measure X} {V : X → X} (hV : MeasurePreserving V μ μ)
    (J : X → ℝ) (hJ : Measurable J) (hfix : J ∘ V =ᵐ[μ] J)
    (f : X → Circle) (hf : Measurable f) (a : Circle) (ha : a ≠ 1) (he : ∀ x, f (V x) = a*f x) :
    (∫ x, (J x : ℂ)*(f x : ℂ) ∂μ) = 0 := by
  let F (x : X) := (J x : ℂ)*(f x : ℂ)
  have hm : Measurable F := (Complex.continuous_ofReal.measurable.comp hJ).mul (measurable_subtype_coe.comp hf)
  have hval : F ∘ V =ᵐ[μ] fun x => (a:ℂ)*F x := by
    filter_upwards [hfix] with x hx
    change (J (V x) : ℂ)*(f (V x) : ℂ) = (a:ℂ)*((J x : ℂ)*(f x : ℂ))
    change J (V x) = J x at hx
    rw [hx,he,Circle.coe_mul]
    ring
  have hin := integral_map (μ := μ) (f := F) hV.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hV.map_eq] at hin
  have hmul : (∫ x, F x ∂μ) = (a:ℂ) * ∫ x, F x ∂μ := hin.trans
    ((integral_congr_ae hval).trans (integral_const_mul _ _))
  by_contra hn
  apply ha
  apply Circle.ext
  exact mul_right_cancel₀ hn (hmul.symm.trans (one_mul _).symm)

end

end OddLogChowla

end
