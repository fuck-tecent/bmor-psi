import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMarkedCubeAxes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeBlockGeometry

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

/-- Constant right translation by a labelled tuple of vertical coordinates. -/
def rightCubeTuple (d : ℕ) (h : CubeAddress d → G) :=
  vertexwiseCubeMap (D.groupLift (compactHaarProbability G)) d (fun w => fiberRight (Y := Y) (h w))

theorem rightCubeTuple_one (d : ℕ) : rightCubeTuple S D d 1 = id := by
  induction d with
  | zero => funext z; exact Prod.ext rfl (mul_one _)
  | succ d ih => funext z; exact Prod.ext (congrFun ih z.1) (congrFun ih z.2)

theorem rightCubeTuple_mul (d : ℕ) (h g : CubeAddress d → G) :
    rightCubeTuple S D d (h*g) = rightCubeTuple S D d g ∘ rightCubeTuple S D d h := by
  induction d with
  | zero => funext z; exact Prod.ext rfl (mul_assoc _ _ _).symm
  | succ d ih =>
    funext z
    exact Prod.ext (congrFun (ih (fun v => h (false,v)) (fun v => g (false,v))) z.1)
      (congrFun (ih (fun v => h (true,v)) (fun v => g (true,v))) z.2)

theorem measurable_rightCubeTuple (d : ℕ) (h : CubeAddress d → G) : Measurable (rightCubeTuple S D d h) := by
  induction d with
  | zero => exact (measurePreserving_fiberRight (η := η) (h ())).measurable
  | succ d ih => exact (ih (fun v => h (false,v))).prodMap (ih (fun v => h (true,v)))

theorem rightCubeTuple_shift (d : ℕ) (h : CubeAddress d → G) (k : ℤ)
    (z : (fullCubeCoordinates d (D.groupLift (compactHaarProbability G))).cube.Space) :
    rightCubeTuple S D d h ((fullCubeCoordinates d (D.groupLift (compactHaarProbability G))).cube.diagonal.shift k z) =
      (fullCubeCoordinates d (D.groupLift (compactHaarProbability G))).cube.diagonal.shift k (rightCubeTuple S D d h z) := by
  induction d with
  | zero => exact Prod.ext rfl (mul_assoc _ _ _)
  | succ d ih => exact Prod.ext (ih (fun v => h (false,v)) z.1) (ih (fun v => h (true,v)) z.2)

/-- Constant tuple translations that preserve the genuine cube law. -/
def rightTupleMeasureSubgroup (s : ℕ) : Subgroup (CubeAddress s → G) :=
  let μ := (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.measure
  { carrier := {u | MeasurePreserving (rightCubeTuple S D s u) μ μ}
    one_mem' := by change MeasurePreserving _ μ μ; rw [rightCubeTuple_one]; exact MeasurePreserving.id _
    mul_mem' := by
      intro a b ha hb
      change MeasurePreserving (rightCubeTuple S D s (a*b)) μ μ
      rw [rightCubeTuple_mul]
      exact hb.comp ha
    inv_mem' := by
      intro a ha
      apply measurePreserving_ae_inverse ha (measurable_rightCubeTuple S D s a⁻¹)
      rw [←rightCubeTuple_mul,mul_inv_cancel,rightCubeTuple_one] }

variable {W : Type*} [MeasurableSpace W] {ζ : Measure W} {R : StationaryIntAction W ζ} {d : ℕ} {S}
  (A : AbelianCornerCover d S R)

theorem AbelianCornerCover.rightTuple_preserves (h : CubeAddress (d+1) → A.Fiber) :
    MeasurePreserving (rightCubeTuple S A.cocycle (d+1) h)
      (fullCubeCoordinates (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.measure
      (fullCubeCoordinates (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.measure :=
  vertexwiseCubeMap_preserves _ S (p := Prod.fst) measurePreserving_fst (fun _ _ => rfl) (d+1) A.lower_projects
    _ (fun w => measurePreserving_fiberRight (h w)) (fun _ _ => rfl)

/-- In the cube one dimension above the independent Haar range, every tuple
with alternating product one still preserves the true measure. -/
theorem AbelianCornerCover.parityKernel_preserves (h : CubeAddress (d+2) → A.Fiber) (hh : alternatingCubeHom (d+2) h = 1) :
    MeasurePreserving (rightCubeTuple S A.cocycle (d+2) h)
      (fullCubeCoordinates (d+2) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.measure
      (fullCubeCoordinates (d+2) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.measure := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let μ := (fullCubeCoordinates (d+2) E).cube.measure
  let K := rightTupleMeasureSubgroup S A.cocycle (d+2)
  apply parity_kernel_le_of_cube_axes (d+1) K _ hh
  intro a f
  have he : (fun w => fiberRight (Y := Y) (duplicateCubeAxis a f w)) =
      duplicateCubeAxis a (fun w => fiberRight (Y := Y) (f w)) :=
    funext fun w => duplicateCubeAxis_map (fiberRight (Y := Y)) a f w
  change MeasurePreserving (vertexwiseCubeMap E (d+2) _) μ μ
  rw [he]
  exact duplicate_axis_preserves_next_cube E a _ (A.rightTuple_preserves f)
    (fun k => rightCubeTuple_shift S A.cocycle (d+1) f k)

/-- Every diagonal invariant observable is fixed by each parity-kernel
translation on the preceding cube. The null set may depend on the translation. -/
theorem AbelianCornerCover.parityKernel_fixes_invariants {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (h : CubeAddress (d+1) → A.Fiber) (hh : alternatingCubeHom (d+1) h = 1)
    (F : (fullCubeCoordinates (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.Space → V)
    (hF : Measurable F) (hi : F ∘ (fullCubeCoordinates (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.diagonal.shift 1
      =ᵐ[(fullCubeCoordinates (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.measure] F) :
    F ∘ rightCubeTuple S A.cocycle (d+1) h =ᵐ[(fullCubeCoordinates (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube.measure] F := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates (d+1) E
  let u (w : CubeAddress (d+2)) := if w.1 then (1:A.Fiber) else h w.2
  have hu : alternatingCubeHom (d+2) u = 1 := by
    change alternatingCubeHom (d+1) h / alternatingCubeHom (d+1) 1 = 1
    rw [hh,map_one,div_one]
  have he : rightCubeTuple S A.cocycle (d+2) u = Prod.map (rightCubeTuple S A.cocycle (d+1) h) id := by
    funext z
    exact Prod.ext rfl (congrFun (rightCubeTuple_one S A.cocycle (d+1)) z.2)
  have hm := A.parityKernel_preserves u hu
  rw [he] at hm
  have hs := relativeSquare_shared_invariant P.cube.diagonal hF hi
  have hp : MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure :=
    ⟨measurable_fst,relativeSquare_map_fst _ _⟩
  apply ae_eq_of_comp_cover hp (hF.comp (measurable_rightCubeTuple S A.cocycle _ h)) hF
  filter_upwards [hm.quasiMeasurePreserving.ae hs,hs] with z h₁ h₂
  exact h₁.trans h₂.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G : Type*} [CommGroup G]

theorem continuous_alternatingCubeHom [TopologicalSpace G] [IsTopologicalGroup G] (d : ℕ) :
    Continuous (alternatingCubeHom (A := G) d) := by
  induction d with
  | zero => exact continuous_apply ()
  | succ d ih =>
    let L (f : CubeAddress (d+1) → G) (v : CubeAddress d) := f (false,v)
    let R (f : CubeAddress (d+1) → G) (v : CubeAddress d) := f (true,v)
    have hL : Continuous L := continuous_pi fun v => continuous_apply (false,v)
    have hR : Continuous R := continuous_pi fun v => continuous_apply (true,v)
    exact (ih.comp hL).div' (ih.comp hR)

theorem surjective_alternatingCubeHom (d : ℕ) : Surjective (alternatingCubeHom (A := G) d) := by
  induction d with
  | zero => exact fun g => ⟨fun _ => g,rfl⟩
  | succ d ih =>
    intro g
    obtain ⟨t,ht⟩ := ih g
    refine ⟨fun w => if w.1 then 1 else t w.2,?_⟩
    change alternatingCubeHom d t / alternatingCubeHom d 1 = g
    rw [map_one,div_one,ht]

variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

/-- Alternating product of the actual vertical coordinates. -/
def verticalCubeParity (s : ℕ) (z : (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.Space) : G :=
  alternatingCubeHom s (skewCubeGrouping S D s z).2

theorem measurable_verticalCubeParity (s : ℕ) : Measurable (verticalCubeParity S D s) :=
  (measurable_alternatingCubeHom s).comp (measurable_snd.comp (skewCubeGroupingEquiv S D s).measurable)

theorem skewGrouping_translate (s : ℕ) (h : CubeAddress s → G)
    (z : (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.Space) :
    skewCubeGrouping S D s (rightCubeTuple S D s h z) =
      ((skewCubeGrouping S D s z).1,(skewCubeGrouping S D s z).2*h) := by
  let E := D.groupLift (compactHaarProbability G)
  let f (w : CubeAddress s) := fiberRight (Y := Y) (h w)
  exact Prod.ext (fullCubeFactorMap_vertexwise E S Prod.fst s f (fun _ _ => rfl) z)
    (funext fun w => congrArg Prod.snd (vertexwiseCubeMap_vertex E s f w z))

theorem verticalCubeParity_shift (s : ℕ) (k : ℤ)
    (z : (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.Space) :
    verticalCubeParity S D s ((fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.diagonal.shift k z) =
      (D.cubeDerivative s).val k (skewCubeGrouping S D s z).1 * verticalCubeParity S D s z := by
  let E := D.groupLift (compactHaarProbability G)
  have he : (skewCubeGrouping S D s ((fullCubeCoordinates s E).cube.diagonal.shift k z)).2 =
      (fun v => D.val k (cubeVertex S s v (skewCubeGrouping S D s z).1))*(skewCubeGrouping S D s z).2 := by
    funext v
    change (cubeVertex E s v ((fullCubeCoordinates s E).cube.diagonal.shift k z)).2 =
      D.val k (cubeVertex S s v (fullCubeFactorMap E S Prod.fst s z)) * (cubeVertex E s v z).2
    rw [cubeVertex_shift,fullCubeFactorMap_vertex]
    rfl
  exact (congrArg (alternatingCubeHom s) he).trans (map_mul _ _ _)

variable {W : Type*} [MeasurableSpace W] {ζ : Measure W} {R : StationaryIntAction W ζ} {d : ℕ} {S}
  (A : AbelianCornerCover d S R)

/-- After dividing by any base transfer, the base and remaining parity have
the exact product law. No ergodicity of the diagonal cube is used. -/
theorem AbelianCornerCover.adjustedParity_preserves
    {g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber} (hg : Measurable g) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates (d+1) E
    let Q := fullCubeCoordinates (d+1) S
    let π := fullCubeFactorMap E S Prod.fst (d+1)
    MeasurePreserving (fun z => (π z,verticalCubeParity S A.cocycle (d+1) z / g (π z)))
      P.cube.measure (Q.cube.measure.prod (compactHaarProbability A.Fiber)) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let π := fullCubeFactorMap E S Prod.fst (d+1)
  have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber))
    (fun _ _ => rfl) (d+1)
  apply joint_law_of_vertical_right_shifts _ π hπ _ ((measurable_verticalCubeParity S A.cocycle _).div (hg.comp hπ.measurable))
  intro t
  obtain ⟨h,hh⟩ := surjective_alternatingCubeHom (d+1) t
  refine ⟨rightCubeTuple S A.cocycle _ h,A.rightTuple_preserves h,?_⟩
  intro z
  have e := skewGrouping_translate S A.cocycle (d+1) h z
  have eπ : π (rightCubeTuple S A.cocycle _ h z) = π z := congrArg Prod.fst e
  refine ⟨eπ,?_⟩
  change verticalCubeParity S A.cocycle _ _ / g (π _) = _ / g (π z) * t
  rw [eπ]
  unfold verticalCubeParity
  rw [congrArg Prod.snd e,map_mul,hh]
  exact mul_div_right_comm _ _ _

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

/-- Descend an observable fixed separately almost everywhere by every
vertical right translation in a closed kernel. The base and fibre may
have an arbitrary joint law. -/
theorem fiberQuotient_readout {B G H : Type*} [MeasurableSpace B] [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (π : G →* H) (hπ : Continuous π) (hsurj : Surjective π)
    (γ : Measure (B × G)) [IsProbabilityMeasure γ] (f : UnitObservation (B × G))
    (hfix : ∀ u : π.ker, ∀ᵐ z ∂γ, f (z.1,z.2*u.val) = f z) :
    ∃ q : UnitObservation (B × H), ∀ᵐ z ∂γ, f z = q (z.1,π z.2) := by
  let K := π.ker
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage hπ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let ν := compactHaarProbability K
  let F (z : (B × G) × K) := f (z.1.1,z.1.2*z.2.val)
  have hF : Measurable F := f.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)))
  let b (z : B × G) := ∫ u : K, F (z,u) ∂ν
  have hb : Measurable b := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hb1 (z : B × G) : |b z| ≤ 1 := by
    simpa only [b,Real.norm_eq_abs,show ν.real univ = 1 by simp [Measure.real],mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν) (f := fun u => F (z,u)) (ae_of_all _ fun u =>
        (Real.norm_eq_abs _).trans_le (f.unit (z.1,z.2*u.val)))
  have hswap : ∀ᵐ z ∂γ, ∀ᵐ u : K ∂ν, F (z,u) = f z :=
    (Measure.ae_ae_comm (μ := ν) (ν := γ) (p := fun u z => F (z,u) = f z)
      (measurableSet_eq_fun (hF.comp measurable_swap) (f.measurable.comp measurable_snd))).mp (ae_of_all _ hfix)
  have hfb : ∀ᵐ z ∂γ, f z = b z := by
    filter_upwards [hswap] with z hz
    change f z = ∫ u : K, F (z,u) ∂ν
    rw [integral_congr_ae hz]
    simp
  have hi (y : B) (g : G) (v : K) : b (y,g*v.val) = b (y,g) := by
    simpa only [b,F,Subgroup.coe_mul,mul_assoc] using
      integral_mul_left_eq_self (μ := ν) (fun u : K => f (y,g*u.val)) v
  obtain ⟨s,hs,hrs⟩ := exists_borel_section_of_compact hπ hsurj
  refine ⟨⟨fun z => b (z.1,s z.2),hb.comp (measurable_fst.prodMk (hs.comp measurable_snd)),fun z => hb1 _⟩,?_⟩
  filter_upwards [hfb] with z hz
  have hv : z.2⁻¹*s (π z.2) ∈ K := by
    change π (z.2⁻¹*s (π z.2)) = 1
    rw [map_mul,map_inv,hrs,inv_mul_cancel]
  exact hz.trans (by simpa only [mul_inv_cancel_left] using (hi z.1 z.2 ⟨_,hv⟩).symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

/-- Invariants of the true cube can first be read from the base cube and
the single unadjusted alternating product of the vertical coordinates. -/
theorem AbelianCornerCover.parity_readout :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates (d+1) E
    let Q := fullCubeCoordinates (d+1) S
    let π := fullCubeFactorMap E S Prod.fst (d+1)
    ∀ (F : UnitObservation P.cube.Space), F.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] F.val →
      ∃ q : UnitObservation (Q.cube.Space × A.Fiber), ∀ᵐ z ∂P.cube.measure,
        F z = q (π z,verticalCubeParity S A.cocycle (d+1) z) := by
  let s := d+1
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates s E
  let Q := fullCubeCoordinates s S
  let e := skewCubeGroupingEquiv S A.cocycle s
  let γ := P.cube.measure.map e
  have hm : MeasurePreserving e P.cube.measure γ := ⟨e.measurable,rfl⟩
  let : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  dsimp only
  intro F hF
  let f := F.pullback e.symm e.symm.measurable
  let α := alternatingCubeHom (A := A.Fiber) s
  have hfix (u : α.ker) : ∀ᵐ z ∂γ, f (z.1,z.2*u.val) = f z := by
    have hv : Measurable (fun z : Q.cube.Space × (CubeAddress s → A.Fiber) => (z.1,z.2*u.val)) :=
      measurable_fst.prodMk (measurable_snd.mul measurable_const)
    apply ae_eq_of_comp_cover hm (f.measurable.comp hv) f.measurable
    filter_upwards [A.parityKernel_fixes_invariants u.val u.property F.val F.measurable hF] with z hz
    have eq : e (rightCubeTuple S A.cocycle s u.val z) = ((e z).1,(e z).2*u.val) :=
      skewGrouping_translate S A.cocycle s u.val z
    change F (e.symm ((e z).1,(e z).2*u.val)) = F (e.symm (e z))
    rw [←eq,e.symm_apply_apply,e.symm_apply_apply]
    exact hz
  obtain ⟨q,hq⟩ := fiberQuotient_readout α (continuous_alternatingCubeHom s) (surjective_alternatingCubeHom s) γ f hfix
  refine ⟨q,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hq] with z hz
  change F (e.symm (e z)) = q ((e z).1,α (e z).2) at hz
  rw [e.symm_apply_apply] at hz
  exact hz

/-- The transfer for the group-valued type equation makes the parity
coordinate stationary, simultaneously at all signed times. -/
theorem AbelianCornerCover.adjustedParity_time :
    let s := d+1
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates s E
    let Q := fullCubeCoordinates s S
    let π := fullCubeFactorMap E S Prod.fst s
    ∀ (g : Q.cube.Space → A.Fiber),
      (∀ᵐ y ∂Q.cube.measure, ∀ k : ℤ, g (Q.cube.diagonal.shift k y) = (A.cocycle.cubeDerivative s).val k y*g y) →
      ∀ᵐ z ∂P.cube.measure, ∀ k : ℤ,
        (π (P.cube.diagonal.shift k z),verticalCubeParity S A.cocycle s (P.cube.diagonal.shift k z) / g (π (P.cube.diagonal.shift k z))) =
          (Q.cube.diagonal.shift k (π z),verticalCubeParity S A.cocycle s z / g (π z)) := by
  let s := d+1
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let π := fullCubeFactorMap E S Prod.fst s
  have hp := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber))
    (fun _ _ => rfl) s
  dsimp only
  intro g hg
  filter_upwards [hp.quasiMeasurePreserving.ae hg] with z hz
  intro k
  have ht := fullCubeFactorMap_signed E S Prod.fst (fun _ _ => rfl) s k z
  refine Prod.ext ht ?_
  change verticalCubeParity S A.cocycle s _ / g (fullCubeFactorMap E S Prod.fst s _) = _
  rw [verticalCubeParity_shift,ht,hz k]
  simp [s,E,skewCubeGrouping,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

/-- On an adjacent pure abelian extension, the invariant observables of the
true cube are exactly the bounded functions of the base invariant field and
the adjusted alternating product. The same transfer serves all observables. -/
theorem AbelianCornerCover.exact_cube_invariants_of_transfer
    (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber) (hg : Measurable g)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y) :
    let s := d+1
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates s E
    let Q := fullCubeCoordinates s S
    let π := fullCubeFactorMap E S Prod.fst s
      ∀ F : UnitObservation P.cube.Space, (F.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] F.val) ↔
        ∃ q : UnitObservation (LawSignal × A.Fiber), ∀ᵐ z ∂P.cube.measure,
          F z = q (invariantFieldCode Q.cube.diagonal (π z),verticalCubeParity S A.cocycle s z / g (π z)) := by
  let s := d+1
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates s E
  let Q := fullCubeCoordinates s S
  let π := fullCubeFactorMap E S Prod.fst s
  let ψ (z : P.cube.Space) := (π z,verticalCubeParity S A.cocycle s z / g (π z))
  let k (v : Q.cube.Space × A.Fiber) := (invariantFieldCode Q.cube.diagonal v.1,v.2)
  let D := Prod.map (Q.cube.diagonal.shift 1) (id : A.Fiber → A.Fiber)
  have hψ := A.adjustedParity_preserves hg
  have hD : Measurable D := (Q.cube.diagonal.preserves 1).measurable.prodMap measurable_id
  have ht : ∀ᵐ z ∂P.cube.measure, ψ (P.cube.diagonal.shift 1 z) = D (ψ z) :=
    (A.adjustedParity_time g hgt).mono fun _ hz => hz 1
  dsimp only
  intro F
  constructor
  · intro hi
    obtain ⟨f,hf⟩ := A.parity_readout F hi
    let b := f.pullback (fun v : Q.cube.Space × A.Fiber => (v.1,v.2*g v.1))
      (measurable_fst.prodMk (measurable_snd.mul (hg.comp measurable_fst)))
    have hF : F.val =ᵐ[P.cube.measure] b.val ∘ ψ := by
      filter_upwards [hf] with z hz
      change F z = f (π z,verticalCubeParity S A.cocycle s z / g (π z)*g (π z))
      rwa [div_mul_cancel]
    have hb : b.val ∘ D =ᵐ[Q.cube.measure.prod (compactHaarProbability A.Fiber)] b.val := by
      apply ae_eq_of_comp_cover hψ (b.measurable.comp hD) b.measurable
      filter_upwards [ht,(P.cube.diagonal.preserves 1).quasiMeasurePreserving.ae hF,hi,hF] with z hz hx hy hw
      change b (D (ψ z)) = b (ψ z)
      exact (congrArg b.val hz.symm).trans (hx.symm.trans (hy.trans hw))
    obtain ⟨q,hq⟩ := invariant_product_readout Q.cube.diagonal (compactHaarProbability A.Fiber) b hb
    refine ⟨q,hF.trans (hψ.quasiMeasurePreserving.ae hq)⟩
  · rintro ⟨q,hq⟩
    have hq' : F.val =ᵐ[P.cube.measure] q.val ∘ k ∘ ψ := hq
    filter_upwards [(P.cube.diagonal.preserves 1).quasiMeasurePreserving.ae hq',ht,hq'] with z hx hz hy
    have he : k (D (ψ z)) = k (ψ z) := Prod.ext (invariantFieldCode_shift Q.cube.diagonal 1 (π z)) rfl
    exact hx.trans ((congrArg (q.val ∘ k) hz).trans ((congrArg q.val he).trans hy.symm))

/-- On an adjacent pure abelian extension, the invariant observables of the
true cube are exactly the bounded functions of the base invariant field and
the adjusted alternating product. The same transfer serves all observables. -/
theorem AbelianCornerCover.exact_cube_invariants :
    let s := d+1
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates s E
    let Q := fullCubeCoordinates s S
    let π := fullCubeFactorMap E S Prod.fst s
    ∃ g : Q.cube.Space → A.Fiber, Measurable g ∧
      (∀ᵐ y ∂Q.cube.measure, ∀ k : ℤ, g (Q.cube.diagonal.shift k y) = (A.cocycle.cubeDerivative s).val k y*g y) ∧
      ∀ F : UnitObservation P.cube.Space, (F.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] F.val) ↔
        ∃ q : UnitObservation (LawSignal × A.Fiber), ∀ᵐ z ∂P.cube.measure,
          F z = q (invariantFieldCode Q.cube.diagonal (π z),verticalCubeParity S A.cocycle s z / g (π z)) := by
  obtain ⟨g,hg,hgt⟩ := A.cocycle_type
  exact ⟨g,hg,hgt,A.exact_cube_invariants_of_transfer g hg hgt⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

/-- A lifted transformation at each labelled vertex. Identity base maps and
unit multipliers off a face give a lift supported exactly on that face. -/
def cubeVertexLift (s : ℕ) (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → G) :=
  vertexwiseCubeMap (D.groupLift (compactHaarProbability G)) s (fun w z => (a w z.1,b w z.1*z.2))

def cubeLiftMultiplier (s : ℕ) (b : CubeAddress s → Y → G)
    (z : (fullCubeCoordinates s S).cube.Space) (w : CubeAddress s) := b w (cubeVertex S s w z)

omit [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem measurable_cubeLiftMultiplier (s : ℕ) {b : CubeAddress s → Y → G} (hb : ∀ w, Measurable (b w)) :
    Measurable (cubeLiftMultiplier S s b) :=
  Measurable.of_eval fun w => (hb w).comp (cubeVertex_preserves S s w).measurable

theorem grouped_cubeVertexLift (s : ℕ) (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → G)
    (z : (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.Space) :
    let v := skewCubeGrouping S D s z
    skewCubeGrouping S D s (cubeVertexLift S D s a b z) =
      (vertexwiseCubeMap S s a v.1,cubeLiftMultiplier S s b v.1*v.2) := by
  let E := D.groupLift (compactHaarProbability G)
  let π := fullCubeFactorMap E S Prod.fst s
  let l (w : CubeAddress s) (z : Y × G) := (a w z.1,b w z.1*z.2)
  apply Prod.ext
  · apply cubeVertex_ext S s
    intro w
    change cubeVertex S s w (fullCubeFactorMap E S Prod.fst s (vertexwiseCubeMap E s l z)) =
      cubeVertex S s w (vertexwiseCubeMap S s a (fullCubeFactorMap E S Prod.fst s z))
    simp only [fullCubeFactorMap_vertex,vertexwiseCubeMap_vertex,l]
  · funext w
    change (cubeVertex E s w (vertexwiseCubeMap E s l z)).2 =
      b w (cubeVertex S s w (fullCubeFactorMap E S Prod.fst s z))*(cubeVertex E s w z).2
    rw [vertexwiseCubeMap_vertex,fullCubeFactorMap_vertex]

/-- Exact Haar independence in this dimension makes each skew lift
measure-preserving as soon as the indicated base cube map is. -/
theorem cubeVertexLift_preserves (s : ℕ) (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → G)
    (hb : ∀ w, Measurable (b w))
    (hfactor : ∀ j < s, ∀ f : UnitObservation (Y × G), ∃ q : UnitObservation Y,
      (cornerProjection (j+1) (D.groupLift (compactHaarProbability G)) f).val =ᵐ[η.prod (compactHaarProbability G)] q.val ∘ Prod.fst)
    (ha : MeasurePreserving (vertexwiseCubeMap S s a) (fullCubeCoordinates s S).cube.measure (fullCubeCoordinates s S).cube.measure) :
    MeasurePreserving (cubeVertexLift S D s a b)
      (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.measure
      (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.measure := by
  let Q := fullCubeCoordinates s S
  let ξ := Measure.pi (fun _ : CubeAddress s => compactHaarProbability G)
  let e := skewCubeGroupingEquiv S D s
  let V (z : Q.cube.Space × (CubeAddress s → G)) := (vertexwiseCubeMap S s a z.1,cubeLiftMultiplier S s b z.1*z.2)
  have he := skewCubeGrouping_preserves S D s hfactor
  have hV : MeasurePreserving V (Q.cube.measure.prod ξ) (Q.cube.measure.prod ξ) :=
    ha.skew_product (((measurable_cubeLiftMultiplier S s hb).comp measurable_fst).mul measurable_snd)
      (ae_of_all _ fun z => (measurePreserving_mul_left ξ (cubeLiftMultiplier S s b z)).map_eq)
  have eq : cubeVertexLift S D s a b = e.symm ∘ V ∘ e :=
    funext fun z => (e.eq_symm_apply).mpr (grouped_cubeVertexLift S D s a b z)
  rw [eq]
  exact (he.symm e).comp (hV.comp he)

theorem verticalCubeParity_lift (s : ℕ) (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → G)
    (z : (fullCubeCoordinates s (D.groupLift (compactHaarProbability G))).cube.Space) :
    verticalCubeParity S D s (cubeVertexLift S D s a b z) =
      alternatingCubeHom s (cubeLiftMultiplier S s b (skewCubeGrouping S D s z).1) * verticalCubeParity S D s z :=
  (congrArg (fun v => alternatingCubeHom s (Prod.snd v)) (grouped_cubeVertexLift S D s a b z)).trans (map_mul _ _ _)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

private theorem compensated_parity_iff {G : Type*} [CommGroup G] (a u y x : G) :
    (a*u)/y = u/x ↔ y = a*x := by
  rw [div_eq_div_iff_mul_eq_mul]
  calc
    a*u*x = u*y ↔ u*(a*x) = u*y := by rw [mul_left_comm u a x,←mul_assoc]
    _ ↔ y = a*x := (mul_left_cancel_iff).trans eq_comm

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

/-- The face lifting criterion on a genuine cube. For arbitrary labelled
actions preserving the base cube law, a lift fixes every invariant iff the
base action fixes its invariant code and the signed phase equation holds.
Choosing the identity vertex action off a face specializes the same transfer
to every face. No commutation with the time transformation is assumed. -/
theorem AbelianCornerCover.cube_lift_criterion_of_transfer
    (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber) (hg : Measurable g)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y) :
    let s := d+1
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates s E
    let Q := fullCubeCoordinates s S
      ∀ (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → A.Fiber), (∀ v, Measurable (b v)) →
        MeasurePreserving (vertexwiseCubeMap S s a) Q.cube.measure Q.cube.measure →
        ((∀ f : UnitObservation P.cube.Space, f.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] f.val →
          f.val ∘ cubeVertexLift S A.cocycle s a b =ᵐ[P.cube.measure] f.val) ↔
        ∀ᵐ y ∂Q.cube.measure,
          invariantFieldCode Q.cube.diagonal (vertexwiseCubeMap S s a y) = invariantFieldCode Q.cube.diagonal y ∧
          g (vertexwiseCubeMap S s a y) = alternatingCubeHom s (cubeLiftMultiplier S s b y)*g y) := by
  let s := d+1
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates s E
  let Q := fullCubeCoordinates s S
  let π := fullCubeFactorMap E S Prod.fst s
  have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber))
    (fun _ _ => rfl) s
  have hread := A.exact_cube_invariants_of_transfer g hg hgt
  let p := invariantFieldCode Q.cube.diagonal
  have hp : Measurable p := (invariantFieldCode_measurable _).mono (MeasurableSpace.invariants_le _) le_rfl
  let v := verticalCubeParity S A.cocycle s
  let ψ (z : P.cube.Space) := (p (π z),v z / g (π z))
  have hψ : Measurable ψ := (hp.comp hπ.measurable).prodMk ((measurable_verticalCubeParity S A.cocycle s).div (hg.comp hπ.measurable))
  have ht : ψ ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] ψ := by
    filter_upwards [A.adjustedParity_time g hgt] with z hz
    have h₁ := congrArg (fun t : Q.cube.Space × A.Fiber => t.1) (hz 1)
    have h₂ := congrArg (fun t : Q.cube.Space × A.Fiber => t.2) (hz 1)
    exact Prod.ext ((congrArg p h₁).trans (invariantFieldCode_shift _ 1 _)) h₂
  dsimp only
  intro a b hb ha
  let U := cubeVertexLift S A.cocycle s a b
  let B := vertexwiseCubeMap S s a
  let M (y : Q.cube.Space) := alternatingCubeHom s (cubeLiftMultiplier S s b y)
  have hm : Measurable M := (measurable_alternatingCubeHom s).comp (measurable_cubeLiftMultiplier S s hb)
  have hU := cubeVertexLift_preserves S A.cocycle s a b hb A.lower_projects ha
  have hcrit := fix_invariants_iff_fix_code P.cube.diagonal hψ ht (fun f hf => (hread f).mp hf) hU
  rw [hcrit]
  have point (z : P.cube.Space) : ψ (U z) = ψ z ↔
      (p (B (π z)),g (B (π z))) = (p (π z),M (π z)*g (π z)) := by
    have hbase : π (U z) = B (π z) := congrArg Prod.fst (grouped_cubeVertexLift S A.cocycle s a b z)
    have hpar : v (U z) = M (π z)*v z := verticalCubeParity_lift S A.cocycle s a b z
    change (p (π (U z)),v (U z)/g (π (U z))) = (p (π z),v z/g (π z)) ↔ _
    rw [hbase,hpar,Prod.mk.injEq,Prod.mk.injEq,compensated_parity_iff]
  constructor
  · intro h
    have hpair : (fun y => (p (B y),g (B y))) =ᵐ[Q.cube.measure] (fun y => (p y,M y*g y)) := by
      apply ae_eq_of_comp_cover hπ ((hp.comp ha.measurable).prodMk (hg.comp ha.measurable)) (hp.prodMk (hm.mul hg))
      exact h.mono fun z hz => (point z).mp hz
    exact hpair.mono fun _ hz => Prod.mk.inj hz
  · intro h
    filter_upwards [hπ.quasiMeasurePreserving.ae h] with z hz
    exact (point z).mpr (Prod.ext hz.1 hz.2)

/-- The face lifting criterion on a genuine cube. For arbitrary labelled
actions preserving the base cube law, a lift fixes every invariant iff the
base action fixes its invariant code and the signed phase equation holds.
Choosing the identity vertex action off a face specializes the same transfer
to every face. No commutation with the time transformation is assumed. -/
theorem AbelianCornerCover.cube_lift_criterion :
    let s := d+1
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates s E
    let Q := fullCubeCoordinates s S
    ∃ g : Q.cube.Space → A.Fiber, Measurable g ∧
      (∀ᵐ y ∂Q.cube.measure, ∀ k : ℤ, g (Q.cube.diagonal.shift k y) = (A.cocycle.cubeDerivative s).val k y*g y) ∧
      ∀ (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → A.Fiber), (∀ v, Measurable (b v)) →
        MeasurePreserving (vertexwiseCubeMap S s a) Q.cube.measure Q.cube.measure →
        ((∀ f : UnitObservation P.cube.Space, f.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] f.val →
          f.val ∘ cubeVertexLift S A.cocycle s a b =ᵐ[P.cube.measure] f.val) ↔
        ∀ᵐ y ∂Q.cube.measure,
          invariantFieldCode Q.cube.diagonal (vertexwiseCubeMap S s a y) = invariantFieldCode Q.cube.diagonal y ∧
          g (vertexwiseCubeMap S s a y) = alternatingCubeHom s (cubeLiftMultiplier S s b y)*g y) := by
  obtain ⟨g,hg,hgt⟩ := A.cocycle_type
  exact ⟨g,hg,hgt,A.cube_lift_criterion_of_transfer g hg hgt⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] [StandardBorelSpace V] {μ : Measure X}

/-- A map pulls the invariant field back to itself if and only if the
generating stationary code stays stationary after composition with it. -/
theorem pullsBackInvariants_iff_code (T : StationaryIntAction X μ) {c : X → V} (hc : Measurable c)
    (ht : c ∘ T.shift 1 =ᵐ[μ] c) (hgen : ∀ f : UnitObservation X, f.val ∘ T.shift 1 =ᵐ[μ] f.val →
      ∃ b : UnitObservation V, f.val =ᵐ[μ] b.val ∘ c)
    {U : X → X} (hU : MeasurePreserving U μ μ) :
    PullsBackInvariants T U ↔ (c ∘ U) ∘ T.shift 1 =ᵐ[μ] c ∘ U := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := exists_injective_unitObservation V
    have he := h (q.pullback c hc) (ht.fun_comp q.val)
    exact he.mono fun _ hz => hq hz
  · intro h f hf
    obtain ⟨b,hb⟩ := hgen f hf
    filter_upwards [(hU.comp (T.preserves 1)).quasiMeasurePreserving.ae hb,h,hU.quasiMeasurePreserving.ae hb] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg b.val h₂).trans h₃.symm)

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

/-- The normalizer form of the critical face test. For any given type
transfer, stationarity of the transported base code and of the explicit
phase defect is equivalent to pulling back the true lifted invariant field. -/
theorem AbelianCornerCover.cube_lift_normalizer (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber) (hg : Measurable g)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y)
    (a : CubeAddress (d+1) → Y → Y) (b : CubeAddress (d+1) → Y → A.Fiber) (hb : ∀ v, Measurable (b v))
    (ha : MeasurePreserving (vertexwiseCubeMap S (d+1) a) (fullCubeCoordinates (d+1) S).cube.measure
      (fullCubeCoordinates (d+1) S).cube.measure) :
    let s := d+1
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let B := vertexwiseCubeMap S s a
    let Q := (fullCubeCoordinates s S).cube
    let D (y : Q.Space) := alternatingCubeHom s (cubeLiftMultiplier S s b y)*g y/g (B y)
    let L (y : Q.Space) := (invariantFieldCode Q.diagonal (B y),D y)
    PullsBackInvariants (fullCubeCoordinates s E).cube.diagonal (cubeVertexLift S A.cocycle s a b) ↔
      L ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] L := by
  let s := d+1
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := (fullCubeCoordinates s E).cube
  let Q := (fullCubeCoordinates s S).cube
  let π := fullCubeFactorMap E S Prod.fst s
  let U := cubeVertexLift S A.cocycle s a b
  let B := vertexwiseCubeMap S s a
  let p := invariantFieldCode Q.diagonal
  let M (y : Q.Space) := alternatingCubeHom s (cubeLiftMultiplier S s b y)
  let D (y : Q.Space) := M y*g y/g (B y)
  let L (y : Q.Space) := (p (B y),D y)
  let v := verticalCubeParity S A.cocycle s
  let φ (z : P.Space) := v z/g (π z)
  let ψ (z : P.Space) := (p (π z),φ z)
  have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber))
    (fun _ _ => rfl) s
  have hp : Measurable p := (invariantFieldCode_measurable _).mono (MeasurableSpace.invariants_le _) le_rfl
  have hm : Measurable M := (measurable_alternatingCubeHom s).comp (measurable_cubeLiftMultiplier S s hb)
  have hL : Measurable L := ((hp.comp ha.measurable).prodMk ((hm.mul hg).div (hg.comp ha.measurable)))
  have hψ : Measurable ψ := (hp.comp hπ.measurable).prodMk ((measurable_verticalCubeParity S A.cocycle s).div (hg.comp hπ.measurable))
  have hπt (z : P.Space) : π (P.diagonal.shift 1 z) = Q.diagonal.shift 1 (π z) :=
    fullCubeFactorMap_signed E S Prod.fst (fun _ _ => rfl) s 1 z
  have hφt : φ ∘ P.diagonal.shift 1 =ᵐ[P.measure] φ :=
    (A.adjustedParity_time g hgt).mono fun z hz => congrArg Prod.snd (hz 1)
  have ht : ψ ∘ P.diagonal.shift 1 =ᵐ[P.measure] ψ := hφt.mono fun z hz =>
    Prod.ext ((congrArg p (hπt z)).trans (invariantFieldCode_shift Q.diagonal 1 (π z))) hz
  have hU := cubeVertexLift_preserves S A.cocycle s a b hb A.lower_projects ha
  have motion (z : P.Space) : ψ (U z) = (p (B (π z)),D (π z)*φ z) := by
    have he : π (U z) = B (π z) := congrArg Prod.fst (grouped_cubeVertexLift S A.cocycle s a b z)
    have hv : v (U z) = M (π z)*v z := verticalCubeParity_lift S A.cocycle s a b z
    change (p (π (U z)),v (U z)/g (π (U z))) = (p (B (π z)),(M (π z)*g (π z)/g (B (π z)))*(v z/g (π z)))
    rw [he,hv]
    congr 1
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have point (z : P.Space) (hz : φ (P.diagonal.shift 1 z) = φ z) :
      ψ (U (P.diagonal.shift 1 z)) = ψ (U z) ↔ L (Q.diagonal.shift 1 (π z)) = L (π z) := by
    rw [motion,motion,hπt,hz]
    simp only [L,Prod.mk.injEq,mul_left_inj]
  change PullsBackInvariants P.diagonal U ↔ L ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] L
  rw [pullsBackInvariants_iff_code P.diagonal hψ ht (fun f hf => (A.exact_cube_invariants_of_transfer g hg hgt f).mp hf) hU]
  constructor
  · intro h
    apply ae_eq_of_comp_cover hπ (hL.comp (Q.diagonal.preserves 1).measurable) hL
    filter_upwards [hφt,h] with z h₁ h₂
    exact (point z h₁).mp h₂
  · intro h
    filter_upwards [hφt,hπ.quasiMeasurePreserving.ae h] with z h₁ h₂
    exact (point z h₁).mpr h₂

end

end OddLogChowla

end
