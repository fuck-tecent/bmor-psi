import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Mathlib.GroupTheory.SemidirectProduct

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X] [StandardBorelSpace X]
  {T : X → X} (hT : Measurable T) (q : I × X → Circle) (hq : Measurable q)

include hT hq

theorem measurable_parametric_phaseTestLimit (s : Finset ℕ) :
    Measurable (fun z : I × X => phaseTestLimit T (fun x => q (z.1,x)) s z.2) := by
  have hP (n : ℕ) : Measurable (fun z : I × X => phaseOrbitProduct T (fun x => q (z.1,x)) n z.2) :=
    Finset.measurable_prod _ fun j _ => hq.comp (measurable_fst.prodMk ((hT.iterate j).comp measurable_snd))
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  exact (measurable_const (a := (n:ℝ)⁻¹)).smul (Finset.measurable_sum _ fun j _ =>
    (measurable_subtype_coe.comp (hP j).inv).mul
      ((measurable_const.indicator (measurableSet_lawTest s)).comp ((hT.iterate j).comp measurable_snd)))

theorem measurableSet_joint_phaseTestDomain :
    MeasurableSet {z : I × X | z.2 ∈ phaseTestDomain T (fun x => q (z.1,x))} := by
  let U (j : ℕ) (z : I × X) := phaseTestLimit T (fun x => q (z.1,x)) (phaseTestIndex j) z.2
  have hm (j : ℕ) : Measurable (U j) := measurable_parametric_phaseTestLimit hT q hq (phaseTestIndex j)
  let R (z : I × X) := (z.1,T z.2)
  have hR : Measurable R := measurable_fst.prodMk (hT.comp measurable_snd)
  change MeasurableSet ({z | ∃ j, U j z ≠ 0} ∩ {z | ∀ j, U j (R z) = (q z:ℂ)*U j z})
  simp only [Set.ofPred_exists,Set.ofPred_forall]
  exact (MeasurableSet.iUnion fun j => (measurableSet_eq_fun (hm j) measurable_const).compl).inter
    (MeasurableSet.iInter fun j => measurableSet_eq_fun ((hm j).comp hR) ((measurable_subtype_coe.comp hq).mul (hm j)))

/-- Borel membership for a jointly measurable family of phases even when
the invariant law varies in a Markov kernel and its rows are nonergodic. -/
theorem measurableSet_kernel_phase (K : Kernel I X) [IsMarkovKernel K] (hK : ∀ i, MeasurePreserving T (K i) (K i)) :
    MeasurableSet {i | HasInvariantPhase T (fun x => q (i,x)) (K i)} := by
  let E := {z : I × X | z.2 ∈ phaseTestDomain T (fun x => q (z.1,x))}
  have hm := Kernel.measurable_kernel_prodMk_left (κ := K) (measurableSet_joint_phaseTestDomain hT q hq).compl
  have he : {i | HasInvariantPhase T (fun x => q (i,x)) (K i)} = {i | K i (Prod.mk i ⁻¹' Eᶜ) = 0} := by
    ext i
    exact (phase_iff_full_phaseTestDomain (hK i) _ (hq.comp measurable_prodMk_left)).trans ae_iff
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

omit hT hq in
theorem phase_iff_ae_kernel_phase (K : Kernel I X) [IsMarkovKernel K] {σ : Measure I}
    {μ : Measure X} [IsProbabilityMeasure μ] (hmix : (K : I → Measure X) ∘ₘ σ = μ)
    (ht : MeasurePreserving T μ μ) (hi : ∀ᵐ i ∂σ, MeasurePreserving T (K i) (K i))
    (p : X → Circle) (hp : Measurable p) :
    HasInvariantPhase T p μ ↔ ∀ᵐ i ∂σ, HasInvariantPhase T p (K i) := by
  have he (i) (h : MeasurePreserving T (K i) (K i)) := phase_iff_full_phaseTestDomain h p hp
  rw [phase_iff_full_phaseTestDomain ht p hp]
  have h := Measure.ae_comp_iff (κ := K) (μ := σ) (p := fun x => x ∈ phaseTestDomain T p) (measurableSet_phaseTestDomain ht.measurable hp)
  rw [hmix] at h
  exact h.trans (Filter.eventually_congr (hi.mono fun i h' => (he i h').symm))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def cubePairRows (T : StationaryIntAction X μ) : (d : ℕ) →
    (fullCubeCoordinates (d+1) T).cube.Space → (fullCubeCoordinates d T.cubeStep).cube.Space
  | 0 => id
  | d+1 => Prod.map (cubePairRows T d) (cubePairRows T d) ∘ interchangePairs

theorem cubePairRows_columns (T : StationaryIntAction X μ) (d : ℕ) :
    LeftInverse (cubePairRows T d) (cubePairColumns T d) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun z => Prod.ext (ih z.1) (ih z.2)

theorem cubePairColumns_rows (T : StationaryIntAction X μ) (d : ℕ) :
    RightInverse (cubePairRows T d) (cubePairColumns T d) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro z
    have h := ih (z.1.1,z.2.1)
    have h' := ih (z.1.2,z.2.2)
    change interchangePairs (cubePairColumns T d (cubePairRows T d (z.1.1,z.2.1)),
      cubePairColumns T d (cubePairRows T d (z.1.2,z.2.2))) = z
    rw [h,h']
    rfl

theorem measurable_cubePairRows (T : StationaryIntAction X μ) (d : ℕ) : Measurable (cubePairRows T d) := by
  induction d with
  | zero => exact measurable_id
  | succ d ih => exact (ih.prodMap ih).comp (outerCubeAxes_transpose_preserves T d).measurable

theorem cubePairRows_preserves (T : StationaryIntAction X μ) (d : ℕ) :
    MeasurePreserving (cubePairRows T d) (fullCubeCoordinates (d+1) T).cube.measure (fullCubeCoordinates d T.cubeStep).cube.measure := by
  let e : (fullCubeCoordinates d T.cubeStep).cube.Space ≃ᵐ (fullCubeCoordinates (d+1) T).cube.Space :=
    ⟨⟨cubePairColumns T d,cubePairRows T d,cubePairRows_columns T d,cubePairColumns_rows T d⟩,
     (cubePairColumns_preserves T d).measurable,measurable_cubePairRows T d⟩
  exact (cubePairColumns_preserves T d).symm e

theorem circleCubeMode_pairColumns (T : StationaryIntAction X μ) (q : X → Circle) (d : ℕ)
    (z : (fullCubeCoordinates d T.cubeStep).cube.Space) :
    circleCubeMode T (d+1) q (cubePairColumns T d z) =
      circleCubeMode T.cubeStep d (fun p => q p.1/q p.2) z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (circleCubeMode T d q (cubePairColumns T d z.1).1/circleCubeMode T d q (cubePairColumns T d z.2).1) /
      (circleCubeMode T d q (cubePairColumns T d z.1).2/circleCubeMode T d q (cubePairColumns T d z.2).2) =
      circleCubeMode T.cubeStep d (fun p => q p.1/q p.2) z.1/circleCubeMode T.cubeStep d (fun p => q p.1/q p.2) z.2
    rw [←ih,←ih,div_div_div_comm]
    rfl

def HasCubePhase (T : StationaryIntAction X μ) (d : ℕ) (q : X → Circle) : Prop :=
  let Q := fullCubeCoordinates d T
  HasInvariantPhase (Q.cube.diagonal.shift 1) (circleCubeMode T d q) Q.cube.measure

/-- The (d+1)-st alternating derivative is a coboundary precisely when
the one-step pair derivative has type d on the relative square, with both
directions using the actual invariant cube laws. -/
theorem hasCubePhase_succ_iff (T : StationaryIntAction X μ) (d : ℕ) (q : X → Circle) :
    HasCubePhase T (d+1) q ↔ HasCubePhase T.cubeStep d (fun p => q p.1/q p.2) := by
  let P := fullCubeCoordinates d T.cubeStep
  let Q := fullCubeCoordinates (d+1) T
  let c := cubePairColumns T d
  let r := cubePairRows T d
  constructor
  · rintro ⟨b,hb,ht⟩
    refine ⟨b ∘ c,hb.comp (cubePairColumns_preserves T d).measurable,?_⟩
    filter_upwards [(cubePairColumns_preserves T d).quasiMeasurePreserving.ae ht] with z hz
    change b (cubePairColumns T d (P.cube.diagonal.shift 1 z)) = _*b (c z)
    rw [cubePairColumns_shift]
    exact hz.trans (congrArg (· * b (c z)) (circleCubeMode_pairColumns T q d z))
  · rintro ⟨b,hb,ht⟩
    have h (z : Q.cube.Space) : r (Q.cube.diagonal.shift 1 z) = P.cube.diagonal.shift 1 (r z) := by
      apply (cubePairRows_columns T d).injective
      rw [cubePairColumns_rows, cubePairColumns_shift, cubePairColumns_rows]
    refine ⟨b ∘ r,hb.comp (measurable_cubePairRows T d),?_⟩
    filter_upwards [(cubePairRows_preserves T d).quasiMeasurePreserving.ae ht] with z hz
    change b (r (Q.cube.diagonal.shift 1 z)) = _*b (r z)
    rw [h,hz,←circleCubeMode_pairColumns,cubePairColumns_rows]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem circleCubeMode_measurable (T : StationaryIntAction X μ) (d : ℕ) {q : X → Circle} (hq : Measurable q) :
    Measurable (circleCubeMode T d q) := (measurable_alternatingCubeHom d).comp
      (Measurable.of_eval fun v => hq.comp (cubeVertex_preserves T d v).measurable)

theorem hasCubePhase_pullback (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν) (d : ℕ)
    (p : X → Y) (hp : MeasurePreserving p μ ν) (ht : ∀ k : ℕ, ∀ x, p (T.shift k x) = S.shift k (p x))
    (q : Y → Circle) (h : HasCubePhase S d q) : HasCubePhase T d (q ∘ p) := by
  let f := fullCubeFactorMap T S p d
  have hm := fullCubeFactorMap_preserves T S p hp ht d
  obtain ⟨b,hb,hbt⟩ := h
  refine ⟨b ∘ f,hb.comp hm.measurable,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hbt] with z hz
  have he : circleCubeMode S d q (f z) = circleCubeMode T d (q ∘ p) z := by
    unfold circleCubeMode f
    simp only [fullCubeFactorMap_vertex,comp_apply]
  have hc := fullCubeFactorMap_shift T S p ht d 1 z
  change b (f ((fullCubeCoordinates d T).cube.diagonal.shift 1 z)) = _*b (f z)
  exact (congrArg b hc).trans (hz.trans (congrArg (· * b (f z)) he))

theorem hasCubePhase_div (T : StationaryIntAction X μ) (d : ℕ) {f g : X → Circle}
    (hf : HasCubePhase T d f) (hg : HasCubePhase T d g) : HasCubePhase T d (fun x => f x/g x) := by
  obtain ⟨a,ha,hat⟩ := hf
  obtain ⟨b,hb,hbt⟩ := hg
  refine ⟨fun z => a z/b z,ha.div hb,?_⟩
  filter_upwards [hat,hbt] with z hx hy
  rw [hx,hy,mul_div_mul_comm]
  congr 1
  exact (map_div (alternatingCubeHom d) (fun v => f (cubeVertex T d v z)) (fun v => g (cubeVertex T d v z))).symm

theorem hasCubePhase_mul (T : StationaryIntAction X μ) (d : ℕ) {f g : X → Circle}
    (hf : HasCubePhase T d f) (hg : HasCubePhase T d g) : HasCubePhase T d (fun x => f x*g x) := by
  obtain ⟨a,ha,hat⟩ := hf
  obtain ⟨b,hb,hbt⟩ := hg
  refine ⟨fun z => a z*b z,ha.mul hb,?_⟩
  filter_upwards [hat,hbt] with z hx hy
  rw [hx,hy,mul_mul_mul_comm]
  congr 1
  exact (map_mul (alternatingCubeHom d) (fun v => f (cubeVertex T d v z)) (fun v => g (cubeVertex T d v z))).symm

theorem hasCubePhase_boundary (T : StationaryIntAction X μ) (d : ℕ) (b : X → Circle) (hb : Measurable b) :
    HasCubePhase T d (fun x => b (T.shift 1 x)/b x) := by
  refine ⟨circleCubeMode T d b,circleCubeMode_measurable T d hb,ae_of_all _ fun z => ?_⟩
  unfold circleCubeMode
  simp only [cubeVertex_shift]
  rw [←div_eq_iff_eq_mul]
  exact (map_div (alternatingCubeHom d) (fun v => b (T.shift 1 (cubeVertex T d v z))) (fun v => b (cubeVertex T d v z))).symm

theorem hasCubePhase_iff_of_gauge (T : StationaryIntAction X μ) (d : ℕ) (f g b : X → Circle) (hb : Measurable b)
    (h : ∀ x, g x = f x*(b (T.shift 1 x)/b x)) : HasCubePhase T d f ↔ HasCubePhase T d g := by
  have he := hasCubePhase_boundary T d b hb
  constructor
  · intro hf
    rw [funext h]
    exact hasCubePhase_mul T d hf he
  · intro hg
    convert hasCubePhase_div T d hg he using 1
    exact funext fun x => (mul_div_cancel_right (f x) _).symm.trans (congrArg (· / _) (h x).symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {η : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

/-- Pull back measurable circle phases across different probability spaces. -/
def phasePullAlong {p : X → Y} (hp : MeasurePreserving p μ η) : (Y →ₘ[η] Circle) →* (X →ₘ[μ] Circle) where
  toFun b := b.compMeasurePreserving p hp
  map_one' := rfl
  map_mul' b c := AEEqFun.induction_on₂ b c fun _ _ _ _ => rfl

theorem continuous_phasePullAlong {p : X → Y} (hp : MeasurePreserving p μ η) : Continuous (phasePullAlong hp) := by
  have eq (b : Y →ₘ[η] Circle) : circlePhaseVector μ (phasePullAlong hp b) = Lp.compMeasurePreserving p hp (circlePhaseVector η b) := by
    apply Lp.ext
    filter_upwards [circlePhaseVector_apply μ (phasePullAlong hp b),AEEqFun.coeFn_compMeasurePreserving b hp,
      hp.quasiMeasurePreserving.ae_eq_comp (circlePhaseVector_apply η b),Lp.coeFn_compMeasurePreserving (circlePhaseVector η b) hp]
      with x h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg Subtype.val h₂).trans (h₃.symm.trans h₄.symm))
  apply (circlePhaseVector_isometry μ).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous fun b => circlePhaseVector μ (phasePullAlong hp b)
  simp_rw [eq]
  exact (Lp.compMeasurePreservingₗᵢ ℂ p hp (p := 2)).continuous.comp (circlePhaseVector_isometry η).continuous

variable [StandardBorelSpace X] (T : StationaryIntAction X μ)

private abbrev cubeNextLaw (n : ℕ) := relativeSquare (fullCubeCoordinates n T).cube.measure
  (MeasurableSpace.invariants_le ((fullCubeCoordinates n T).cube.diagonal.shift 1))

theorem cubeFstMeasure (n : ℕ) : MeasurePreserving Prod.fst (cubeNextLaw T n)
    (fullCubeCoordinates n T).cube.measure := ⟨measurable_fst,relativeSquare_map_fst _ _⟩

theorem cubeSndMeasure (n : ℕ) : MeasurePreserving Prod.snd (cubeNextLaw T n)
    (fullCubeCoordinates n T).cube.measure := ⟨measurable_snd,relativeSquare_map_snd _ _⟩

/-- Alternating evaluation on the true cube as a homomorphism of phase groups. -/
def cubePhaseHom : (n : ℕ) → (X →ₘ[μ] Circle) →*
    ((fullCubeCoordinates n T).cube.Space →ₘ[(fullCubeCoordinates n T).cube.measure] Circle)
  | 0 => MonoidHom.id _
  | n+1 => ((phasePullAlong (cubeFstMeasure T n)).comp (cubePhaseHom n)) /
      ((phasePullAlong (cubeSndMeasure T n)).comp (cubePhaseHom n))

theorem continuous_cubePhaseHom (n : ℕ) : Continuous (cubePhaseHom T n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    exact ((continuous_phasePullAlong (cubeFstMeasure T n)).comp ih).div'
      ((continuous_phasePullAlong (cubeSndMeasure T n)).comp ih)

theorem cubePhaseHom_value (n : ℕ) (f : X →ₘ[μ] Circle) :
    (fun z => cubePhaseHom T n f z) =ᵐ[(fullCubeCoordinates n T).cube.measure] circleCubeMode T n f := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    let J := cubePhaseHom T n f
    let l := phasePullAlong (cubeFstMeasure T n) J
    let r := phasePullAlong (cubeSndMeasure T n) J
    filter_upwards [AEEqFun.coeFn_div l r,AEEqFun.coeFn_compMeasurePreserving J (cubeFstMeasure T n),
      AEEqFun.coeFn_compMeasurePreserving J (cubeSndMeasure T n),(cubeFstMeasure T n).quasiMeasurePreserving.ae ih,
      (cubeSndMeasure T n).quasiMeasurePreserving.ae ih] with z hz hl hr ha hb
    change (l/r) z = circleCubeMode T n f z.1 / circleCubeMode T n f z.2
    exact hz.trans (congrArg₂ (· / ·) (hl.trans ha) (hr.trans hb))

def cubePhaseKernel (n : ℕ) : Subgroup (X →ₘ[μ] Circle) := (cubePhaseHom T n).ker

theorem isClosed_cubePhaseKernel (n : ℕ) : IsClosed (cubePhaseKernel T n : Set (X →ₘ[μ] Circle)) :=
  isClosed_singleton.preimage (continuous_cubePhaseHom T n)

/-- Agreement on the two copies of the invariant relative square already
forces invariance, even for a nonergodic transformation. -/
theorem invariant_of_square_agreement {V : Type*} [MeasurableSpace V] [MeasurableEq V]
    (f : X → V) (hf : Measurable f)
    (h : ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)), f z.1 = f z.2) :
    f ∘ T.shift 1 =ᵐ[μ] f := by
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  have hfst : MeasurePreserving Prod.fst (relativeSquare μ hm) μ := ⟨measurable_fst,relativeSquare_map_fst _ _⟩
  have hh := relativeSquare_preserves hm (T.preserves 1) (MeasurePreserving.id μ) (T.preimage_invariant 1) (fun _ _ => rfl)
  apply ae_eq_of_comp_cover hfst (hf.comp (T.preserves 1).measurable) hf
  filter_upwards [hh.quasiMeasurePreserving.ae h,h] with z hx hy
  exact hx.trans hy.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] {η : Measure Y} [IsProbabilityMeasure η]
  {P : Type*} [TopologicalSpace P]

/-- Measured circle phases vary continuously under a jointly continuous
family of measure-preserving maps, including maps between different laws. -/
theorem continuous_family_phasePull (A : C(P × X,Y)) (hA : ∀ p, MeasurePreserving (A.curry p) μ η)
    (v : P → (Y →ₘ[η] Circle)) (hv : Continuous v) :
    Continuous fun p => phasePullAlong (hA p) (v p) := by
  let : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have hc := ((circlePhaseVector_isometry η).continuous.comp hv).compMeasurePreservingLp A.curry.continuous hA (by norm_num)
  apply (circlePhaseVector_isometry μ).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous fun p => circlePhaseVector μ (phasePullAlong (hA p) (v p))
  apply hc.congr
  intro p
  apply Lp.ext
  filter_upwards [circlePhaseVector_apply μ (phasePullAlong (hA p) (v p)),AEEqFun.coeFn_compMeasurePreserving (v p) (hA p),
    (hA p).quasiMeasurePreserving.ae_eq_comp (circlePhaseVector_apply η (v p)),
    Lp.coeFn_compMeasurePreserving (circlePhaseVector η (v p)) (hA p)] with x h₁ h₂ h₃ h₄
  exact h₄.trans (h₃.trans ((congrArg Subtype.val h₂).symm.trans h₁.symm))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
  (A : MeasuredGroupRepresentatives G X μ)

namespace MeasuredGroupRepresentatives

/-- Pullback by the inverse represents composition of base maps in the
same order as the semidirect product, also for a nonabelian base group. -/
def phaseTranslate (g : G) := phasePullAlong (A.preserves g⁻¹)

theorem phaseTranslate_one (b : X →ₘ[μ] Circle) : A.phaseTranslate 1 b = b := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_compMeasurePreserving b (A.preserves (1:G)⁻¹),A.one_ae] with x hx h₁
  exact hx.trans (congrArg b (by simpa only [inv_one,id_eq] using h₁ : A.act (1:G)⁻¹ x = x))

theorem phaseTranslate_mul (g h : G) (b : X →ₘ[μ] Circle) :
    A.phaseTranslate (g*h) b = A.phaseTranslate g (A.phaseTranslate h b) := by
  apply AEEqFun.ext
  simp only [phaseTranslate,mul_inv_rev]
  filter_upwards [AEEqFun.coeFn_compMeasurePreserving b (A.preserves (h⁻¹*g⁻¹)),
    A.mul_ae h⁻¹ g⁻¹,AEEqFun.coeFn_compMeasurePreserving (A.phaseTranslate h b) (A.preserves g⁻¹),
    (A.preserves g⁻¹).quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_compMeasurePreserving b (A.preserves h⁻¹))]
    with x h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg b h₂).trans (h₄.symm.trans h₃.symm))

def phaseAction : G →* MulAut (X →ₘ[μ] Circle) where
  toFun g := {
    toFun := A.phaseTranslate g
    invFun := A.phaseTranslate g⁻¹
    left_inv := fun b => by rw [← A.phaseTranslate_mul,inv_mul_cancel,A.phaseTranslate_one]
    right_inv := fun b => by rw [← A.phaseTranslate_mul,mul_inv_cancel,A.phaseTranslate_one]
    map_mul' := (A.phaseTranslate g).map_mul }
  map_one' := MulEquiv.ext A.phaseTranslate_one
  map_mul' g h := MulEquiv.ext (A.phaseTranslate_mul g h)

abbrev PhaseMotion := SemidirectProduct (X →ₘ[μ] Circle) G A.phaseAction

/-- A semidirect product stores its multiplier at the target point.
The associated lift equation uses the multiplier at the source. -/
def sourcePhase (m : A.PhaseMotion) : X →ₘ[μ] Circle := A.phaseTranslate m.right⁻¹ m.left

theorem sourcePhase_value (m : A.PhaseMotion) :
    (fun x => A.sourcePhase m x) =ᵐ[μ] fun x => m.left (A.act m.right x) := by
  change (fun x => phasePullAlong (A.preserves m.right⁻¹⁻¹) m.left x) =ᵐ[μ] _
  simp only [inv_inv]
  exact AEEqFun.coeFn_compMeasurePreserving m.left (A.preserves m.right)

theorem sourcePhase_mul (m n : A.PhaseMotion) :
    A.sourcePhase (m*n) = A.phaseTranslate n.right⁻¹ (A.sourcePhase m)*A.sourcePhase n := by
  change A.phaseTranslate (m.right*n.right)⁻¹ (m.left*A.phaseTranslate m.right n.left) = _
  simp only [mul_inv_rev,A.phaseTranslate_mul,map_mul]
  change A.phaseTranslate n.right⁻¹ (A.sourcePhase m)*
    A.phaseTranslate n.right⁻¹ (A.phaseTranslate m.right⁻¹ (A.phaseTranslate m.right n.left)) = _
  have hi : A.phaseTranslate m.right⁻¹ (A.phaseTranslate m.right n.left) = n.left := by
    rw [← A.phaseTranslate_mul,inv_mul_cancel,A.phaseTranslate_one]
  rw [hi]
  rfl

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G X Z : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z}
  (A : MeasuredGroupRepresentatives G X μ) (C : MeasuredGroupRepresentatives G Z ν)
  (M : (X →ₘ[μ] Circle) →* (Z →ₘ[ν] Circle))

namespace MeasuredGroupRepresentatives

/-- Transport a cube phase by a measured base motion and multiply by
the alternating phase of the fiber motion, evaluated at the target. -/
def movePhase (m : A.PhaseMotion) (F : Z →ₘ[ν] Circle) : Z →ₘ[ν] Circle :=
  M m.left * C.phaseTranslate m.right F

theorem movePhase_one (F : Z →ₘ[ν] Circle) : A.movePhase C M 1 F = F := by
  change M 1 * C.phaseTranslate 1 F = F
  rw [map_one,C.phaseTranslate_one,one_mul]

variable (hequiv : ∀ g b, M (A.phaseTranslate g b) = C.phaseTranslate g (M b))
include hequiv in
theorem movePhase_mul (m l : A.PhaseMotion) (F : Z →ₘ[ν] Circle) :
    A.movePhase C M (m*l) F = A.movePhase C M m (A.movePhase C M l F) := by
  change M (m.left*A.phaseTranslate m.right l.left) * C.phaseTranslate (m.right*l.right) F =
    M m.left * C.phaseTranslate m.right (M l.left * C.phaseTranslate l.right F)
  rw [map_mul,hequiv,C.phaseTranslate_mul,map_mul,mul_assoc]

/-- The exact lift equations form an actual subgroup of the measured
semidirect product. Its elements retain their original base parameter. -/
def phaseLiftStabilizer (F : Z →ₘ[ν] Circle) : Subgroup A.PhaseMotion where
  carrier := {m | A.movePhase C M m F = F}
  one_mem' := A.movePhase_one C M F
  mul_mem' {g h} hg hh := by
    change A.movePhase C M (g*h) F = F
    rw [A.movePhase_mul C M hequiv,show A.movePhase C M h F = F from hh]
    exact hg
  inv_mem' {g} hg := by
    change A.movePhase C M g⁻¹ F = F
    calc
      _ = A.movePhase C M g⁻¹ (A.movePhase C M g F) := congrArg _ (Eq.symm hg)
      _ = A.movePhase C M (g⁻¹*g) F := (A.movePhase_mul C M hequiv _ _ _).symm
      _ = F := by rw [inv_mul_cancel,A.movePhase_one]

theorem mem_phaseLiftStabilizer_iff (F : Z →ₘ[ν] Circle) (m : A.PhaseMotion) :
    m ∈ A.phaseLiftStabilizer C M hequiv F ↔ phasePullAlong (C.preserves m.right) F = M (A.sourcePhase m)*F := by
  have h1 (v : Z →ₘ[ν] Circle) : C.phaseTranslate m.right⁻¹ (C.phaseTranslate m.right v) = v := by
    rw [← C.phaseTranslate_mul,inv_mul_cancel,C.phaseTranslate_one]
  have h2 (v : Z →ₘ[ν] Circle) : C.phaseTranslate m.right (C.phaseTranslate m.right⁻¹ v) = v := by
    rw [← C.phaseTranslate_mul,mul_inv_cancel,C.phaseTranslate_one]
  have he : C.phaseTranslate m.right⁻¹ = phasePullAlong (C.preserves m.right) := by
    unfold phaseTranslate
    simp only [inv_inv]
  change M m.left * C.phaseTranslate m.right F = F ↔ _
  rw [←he,sourcePhase,hequiv]
  constructor
  · intro h
    have eq := congrArg (C.phaseTranslate m.right⁻¹) h.symm
    simpa only [map_mul,h1] using eq
  · intro h
    have eq := congrArg (C.phaseTranslate m.right) h.symm
    simpa only [map_mul,h2] using eq

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Topology

noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : MeasuredGroupRepresentatives G X μ)

namespace MeasuredGroupRepresentatives

instance phaseMotionTopology : TopologicalSpace A.PhaseMotion :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

def phaseMotionHomeomorph : A.PhaseMotion ≃ₜ (X →ₘ[μ] Circle) × G :=
  SemidirectProduct.equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

theorem continuous_phaseMotion_left : Continuous (SemidirectProduct.left : A.PhaseMotion → (X →ₘ[μ] Circle)) :=
  continuous_fst.comp A.phaseMotionHomeomorph.continuous

theorem continuous_phaseMotion_right : Continuous (SemidirectProduct.right : A.PhaseMotion → G) :=
  continuous_snd.comp A.phaseMotionHomeomorph.continuous

instance phaseMotionPolish [PolishSpace G] [StandardBorelSpace X] : PolishSpace A.PhaseMotion :=
  A.phaseMotionHomeomorph.isClosedEmbedding.polishSpace

variable [IsTopologicalGroup G] [TopologicalSpace X] [BorelSpace X] [R1Space X] [μ.InnerRegularCompactLTTop]
  (ha : Continuous (fun p : G × X => A.act p.1 p.2))

include ha in
theorem continuous_phaseTranslate : Continuous (fun p : G × (X →ₘ[μ] Circle) => A.phaseTranslate p.1 p.2) := by
  let D : C((G × (X →ₘ[μ] Circle)) × X,X) := ⟨fun p => A.act p.1.1⁻¹ p.2,
    ha.comp (((continuous_fst.comp continuous_fst).inv).prodMk continuous_snd)⟩
  exact continuous_family_phasePull D (fun p => A.preserves p.1⁻¹) Prod.snd continuous_snd

include ha in
theorem phaseMotion_topologicalGroup : IsTopologicalGroup A.PhaseMotion where
  continuous_mul := by
    let L := A.continuous_phaseMotion_left
    let R := A.continuous_phaseMotion_right
    apply A.phaseMotionHomeomorph.isInducing.continuous_iff.mpr
    exact ((L.comp continuous_fst).mul ((A.continuous_phaseTranslate ha).comp
      ((R.comp continuous_fst).prodMk (L.comp continuous_snd)))).prodMk ((R.comp continuous_fst).mul (R.comp continuous_snd))
  continuous_inv := by
    let L := A.continuous_phaseMotion_left
    let R := A.continuous_phaseMotion_right
    apply A.phaseMotionHomeomorph.isInducing.continuous_iff.mpr
    exact ((A.continuous_phaseTranslate ha).comp (R.inv.prodMk L.inv)).prodMk R.inv

include ha in
theorem continuous_sourcePhase : Continuous A.sourcePhase :=
  (A.continuous_phaseTranslate ha).comp (A.continuous_phaseMotion_right.inv.prodMk A.continuous_phaseMotion_left)

end MeasuredGroupRepresentatives

end

end OddLogChowla

end
