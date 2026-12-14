import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticCommutators
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeEdgeTranslation

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {A : Type*} [CommGroup A]

/-- The alternating product homomorphism, with positive exponent at the root. -/
def alternatingCubeHom : (d : ℕ) → (CubeAddress d → A) →* A
  | 0 => { toFun := fun f => f (), map_one' := rfl, map_mul' := fun _ _ => rfl }
  | d+1 =>
    let h : (CubeAddress d → A) →* A := alternatingCubeHom d
    { toFun := fun f => h (fun v => f (false,v))/h (fun v => f (true,v))
      map_one' := by change h 1 / h 1 = 1; simp
      map_mul' := by
        intro f g
        change h ((fun v => f (false,v))*(fun v => g (false,v))) /
          h ((fun v => f (true,v))*(fun v => g (true,v))) = _
        rw [map_mul,map_mul]
        exact div_mul_div_comm .. |>.symm }

theorem measurable_alternatingCubeHom [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A] (d : ℕ) :
    Measurable (alternatingCubeHom (A := A) d) := by
  induction d with
  | zero => exact measurable_pi_apply (X := fun _ : Unit => A) ()
  | succ d ih =>
    let L (f : CubeAddress (d+1) → A) (v : CubeAddress d) := f (false,v)
    let R (f : CubeAddress (d+1) → A) (v : CubeAddress d) := f (true,v)
    have hL : Measurable L := Measurable.of_eval fun v => measurable_pi_apply (false,v)
    have hR : Measurable R := Measurable.of_eval fun v => measurable_pi_apply (true,v)
    exact (ih.comp hL).div (ih.comp hR)

variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A] {S : StationaryIntAction Y η}

def StrictFactorCocycle.cubeDerivative (C : StrictFactorCocycle S mY A) (d : ℕ) :
    StrictFactorCocycle (fullCubeCoordinates d S).cube.diagonal
      (fullCubeCoordinates d S).cube.spaceMeasurable A where
  val k z := alternatingCubeHom d (fun v => C.val k (cubeVertex S d v z))
  measurable k := (measurable_alternatingCubeHom d).comp
    (Measurable.of_eval fun v => (C.measurable k).comp (cubeVertex_preserves S d v).measurable)
  add k l z := by
    let x (v : CubeAddress d) := cubeVertex S d v z
    let u (v : CubeAddress d) := C.val l (S.shift k (x v))
    let w (v : CubeAddress d) := C.val k (x v)
    have he : (fun v => C.val (k+l) (x v)) = u*w := funext fun v => C.add k l (x v)
    simp only [cubeVertex_shift]
    exact (congrArg (alternatingCubeHom d) he).trans (map_mul _ _ _)

def cubeFaceCorrection (C : StrictFactorCocycle S mY A) (d : ℕ) (a : Fin d → ℤ)
    (z : (fullCubeCoordinates d S).cube.Space) : A :=
  alternatingCubeHom d (fun v => C.val (faceTimeWeight d a v) (cubeVertex S d v z))

theorem measurable_cubeFaceCorrection (C : StrictFactorCocycle S mY A) (d : ℕ) (a : Fin d → ℤ) :
    Measurable (cubeFaceCorrection C d a) := (measurable_alternatingCubeHom d).comp
      (Measurable.of_eval fun v => (C.measurable _).comp (cubeVertex_preserves S d v).measurable)

theorem cubeDerivative_at_timeFaces (C : StrictFactorCocycle S mY A) (d : ℕ) (a : Fin d → ℤ) (k : ℤ)
    (z : (fullCubeCoordinates d S).cube.Space) :
    (C.cubeDerivative d).val k (cubeTimeFaces S d a z) =
      (cubeFaceCorrection C d a ((fullCubeCoordinates d S).cube.diagonal.shift k z)/cubeFaceCorrection C d a z) *
        (C.cubeDerivative d).val k z := by
  let x (v : CubeAddress d) := cubeVertex S d v z
  let w := faceTimeWeight d a
  let B (v : CubeAddress d) := C.val (w v) (x v)
  let U (v : CubeAddress d) := C.val (w v) (S.shift k (x v))
  let K (v : CubeAddress d) := C.val k (x v)
  have he : (fun v => C.val k (S.shift (w v) (x v))) = (U/B)*K := funext fun v => by
    rw [C.at_shift]
    change _ = (U v/B v)*K v
    dsimp only [U,B,K]
    rw [div_mul_eq_mul_div]
  simp only [StrictFactorCocycle.cubeDerivative,cubeFaceCorrection,cubeTimeFaces_vertex,cubeVertex_shift]
  exact (congrArg (alternatingCubeHom d) he).trans ((map_mul _ _ _).trans (congrArg (· * alternatingCubeHom d K) (map_div _ _ _)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

/-- A positive diagonally invariant piece meets the time-face orbit of almost
every point of the true cube of an ergodic system. -/
theorem cube_time_face_saturation (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η) (d : ℕ)
    {s : Set (fullCubeCoordinates d S).cube.Space} (hs : MeasurableSet s) (hpos : (fullCubeCoordinates d S).cube.measure s ≠ 0)
    (hdiag : (fullCubeCoordinates d S).cube.diagonal.shift 1 ⁻¹' s =ᵐ[(fullCubeCoordinates d S).cube.measure] s) :
    ∀ᵐ z ∂(fullCubeCoordinates d S).cube.measure, ∃ a : Fin d → ℤ, cubeTimeFaces S d a z ∈ s := by
  let P := fullCubeCoordinates d S
  let ρ := P.cube.measure
  let L := cubeTimeFaces S d
  let U := ⋃ a : Fin d → ℤ, L a ⁻¹' s
  have hm : MeasurableSet U := MeasurableSet.iUnion fun a => (cubeTimeFaces_preserves S d a).measurable hs
  have mem (z : P.cube.Space) : z ∈ U ↔ ∃ a, L a z ∈ s := Set.mem_iUnion
  have hsub : s ⊆ U := fun z hz => (mem z).mpr ⟨0,by simpa only [L,cubeTimeFaces_zero] using hz⟩
  have hface (i : P.cube.Face) : (P.cube.faceAction i).shift 1 ⁻¹' U =ᵐ[ρ] U := by
    obtain ⟨b,hb⟩ := cubeTimeFaces_generator S d i
    rw [←hb]
    apply ae_of_all
    intro z
    change L b z ∈ U ↔ z ∈ U
    rw [mem,mem]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a+b,by simpa only [L,cubeTimeFaces_add] using ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨a-b,by simpa only [L,cubeTimeFaces_add,sub_add_cancel] using ha⟩
  have hshift (a : Fin d → ℤ) : ∀ᵐ z ∂ρ, L a (P.cube.diagonal.shift 1 z) ∈ s ↔ L a z ∈ s := by
    filter_upwards [(cubeTimeFaces_preserves S d a).quasiMeasurePreserving.ae hdiag] with z hz
    rw [show L a (P.cube.diagonal.shift 1 z) = P.cube.diagonal.shift 1 (L a z) from cubeTimeFaces_comm S d a 1 z]
    exact hz
  have hDU : P.cube.diagonal.shift 1 ⁻¹' U =ᵐ[ρ] U :=
    (ae_all_iff.mpr hshift).mono fun z hz => (mem _).trans ((exists_congr hz).trans (mem z).symm)
  exact (cube_face_invariant_full S hE P hm (fun h => hpos (measure_mono_null hsub h)) hface hDU).mono fun z hz => (mem z).mp hz

variable {A : Type*} [CommGroup A] [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]

/-- A measurable transfer on any positive invariant piece extends to a
global transfer for the alternating cube cocycle at every signed time. -/
theorem cubeDerivative_transfer_of_local (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η)
    (C : StrictFactorCocycle S mY A) (d : ℕ) {s : Set (fullCubeCoordinates d S).cube.Space}
    (hs : MeasurableSet s) (hpos : (fullCubeCoordinates d S).cube.measure s ≠ 0)
    (hstable : (fullCubeCoordinates d S).cube.diagonal.shift 1 ⁻¹' s =ᵐ[(fullCubeCoordinates d S).cube.measure] s)
    (f : (fullCubeCoordinates d S).cube.Space → A) (hf : Measurable f)
    (hlocal : ∀ᵐ z ∂(fullCubeCoordinates d S).cube.measure, z ∈ s →
      f ((fullCubeCoordinates d S).cube.diagonal.shift 1 z) = (C.cubeDerivative d).val 1 z * f z) :
    ∃ g : (fullCubeCoordinates d S).cube.Space → A, Measurable g ∧ ∀ᵐ z ∂(fullCubeCoordinates d S).cube.measure,
      ∀ k : ℤ, g ((fullCubeCoordinates d S).cube.diagonal.shift k z) = (C.cubeDerivative d).val k z * g z := by
  let P := fullCubeCoordinates d S
  let D := P.cube.diagonal.shift 1
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin d → ℤ)
  let L (n : ℕ) := cubeTimeFaces S d (e n)
  let B (n : ℕ) := cubeFaceCorrection C d (e n)
  let t (n : ℕ) := L n ⁻¹' s
  let g (n : ℕ) (z : P.cube.Space) := f (L n z)/B n z
  have hL (n) := cubeTimeFaces_preserves S d (e n)
  have hcomm (n : ℕ) (z : P.cube.Space) : L n (D z) = D (L n z) := cubeTimeFaces_comm S d (e n) 1 z
  obtain ⟨G,hG,hGt⟩ := glue_coboundaries (T := D) ((C.cubeDerivative d).val 1) t g (fun n => (hL n).measurable hs)
    (fun n => (hf.comp (hL n).measurable).div (measurable_cubeFaceCorrection C d (e n)))
    (by
      filter_upwards [cube_time_face_saturation S hE d hs hpos hstable] with z hz
      obtain ⟨a,ha⟩ := hz
      obtain ⟨n,hn⟩ := he a
      exact ⟨n,by change cubeTimeFaces S d (e n) z ∈ s; rwa [hn]⟩)
    (fun n => ((hL n).quasiMeasurePreserving.ae hstable).mono fun z hz => by
      change L n (D z) ∈ s ↔ L n z ∈ s
      rw [hcomm]; exact hz)
    (fun n => ((hL n).quasiMeasurePreserving.ae hlocal).mono fun z hz hzn => by
      change f (L n (D z))/B n (D z) = (C.cubeDerivative d).val 1 z*(f (L n z)/B n z)
      rw [hcomm,hz hzn,cubeDerivative_at_timeFaces C d (e n) 1 z]
      change (B n (D z)/B n z*(C.cubeDerivative d).val 1 z*f (L n z))/B n (D z) = _
      apply div_eq_iff_eq_mul.mpr
      simp only [div_eq_mul_inv]
      ac_rfl)
  exact ⟨G,hG,(C.cubeDerivative d).transfer_all_times G hGt⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Regroup all first endpoints and all second endpoints of a cube of pairs. -/
def cubePairColumns (T : StationaryIntAction X μ) : (d : ℕ) →
    (fullCubeCoordinates d T.cubeStep).cube.Space → (fullCubeCoordinates (d+1) T).cube.Space
  | 0 => id
  | d+1 => interchangePairs ∘ Prod.map (cubePairColumns T d) (cubePairColumns T d)

theorem cubePairColumns_shift (T : StationaryIntAction X μ) (d : ℕ) (k : ℤ) (z : (fullCubeCoordinates d T.cubeStep).cube.Space) :
    cubePairColumns T d ((fullCubeCoordinates d T.cubeStep).cube.diagonal.shift k z) =
      (fullCubeCoordinates (d+1) T).cube.diagonal.shift k (cubePairColumns T d z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change interchangePairs (cubePairColumns T d ((fullCubeCoordinates d T.cubeStep).cube.diagonal.shift k z.1),
      cubePairColumns T d ((fullCubeCoordinates d T.cubeStep).cube.diagonal.shift k z.2)) = _
    rw [ih,ih]
    rfl

/-- Rotating the innermost pair axis to the outside preserves the actual cube
measure. In the induction step the two outer axes must be transposed. -/
theorem cubePairColumns_preserves (T : StationaryIntAction X μ) (d : ℕ) :
    MeasurePreserving (cubePairColumns T d) (fullCubeCoordinates d T.cubeStep).cube.measure
      (fullCubeCoordinates (d+1) T).cube.measure := by
  induction d with
  | zero => exact MeasurePreserving.id _
  | succ d ih =>
    have h := relativeSquare_map_factor (fullCubeCoordinates d T.cubeStep).cube.diagonal
      (fullCubeCoordinates (d+1) T).cube.diagonal _ ih (fun k => cubePairColumns_shift T d k)
    exact (outerCubeAxes_transpose_preserves T d).comp h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ProbabilityTheory MeasureTheory

noncomputable section

structure ComplexUnitObservation (X : Type*) [MeasurableSpace X] where
  val : X → ℂ
  measurable : Measurable val
  bound : ∀ x, ‖val x‖ ≤ 1

namespace ComplexUnitObservation

variable {X Y : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace Y]

instance : CoeFun (ComplexUnitObservation X) (fun _ => X → ℂ) := ⟨val⟩

def conjugate (f : ComplexUnitObservation X) : ComplexUnitObservation X where
  val x := conj (f x)
  measurable := Complex.continuous_conj.measurable.comp f.measurable
  bound x := (Complex.norm_conj _).le.trans (f.bound x)

def mul (f g : ComplexUnitObservation X) : ComplexUnitObservation X where
  val x := f x*g x
  measurable := f.measurable.mul g.measurable
  bound x := by simpa only [norm_mul,one_mul] using mul_le_mul (f.bound x) (g.bound x) (norm_nonneg _) zero_le_one

def tensor (f : ComplexUnitObservation X) (g : ComplexUnitObservation Y) : ComplexUnitObservation (X × Y) where
  val z := f z.1*g z.2
  measurable := (f.measurable.comp measurable_fst).mul (g.measurable.comp measurable_snd)
  bound z := by simpa only [norm_mul,one_mul] using mul_le_mul (f.bound z.1) (g.bound z.2) (norm_nonneg _) zero_le_one

def derivative (f : ComplexUnitObservation X) := f.tensor f.conjugate

theorem integrable (f : ComplexUnitObservation X) {μ : Measure X} [IsFiniteMeasure μ] : Integrable f.val μ :=
  (integrable_const (c := (1 : ℝ))).mono' f.measurable.aestronglyMeasurable (ae_of_all _ f.bound)

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def conditioned (f : ComplexUnitObservation X) (μ : Measure X) [IsProbabilityMeasure μ] (hm : m ≤ mX) : ComplexUnitObservation X where
  val x := ∫ y, f y ∂condExpKernel μ m x
  measurable := f.measurable.stronglyMeasurable.integral_condExpKernel.measurable.mono hm le_rfl
  bound x := by simpa using norm_integral_le_of_norm_le_const (μ := condExpKernel μ m x) (ae_of_all _ f.bound)

theorem conditioned_invariant (f : ComplexUnitObservation X) (T : StationaryIntAction X μ) (k : ℤ) (x : X) :
    let J := f.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))
    J (T.shift k x) = J x := by
  let J := f.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))
  have hm : Measurable[MeasurableSpace.invariants (T.shift 1)] J.val :=
    f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  let s := J.val ⁻¹' {J x}
  have he := T.preimage_invariant k s (hm (measurableSet_singleton (J x)))
  have hx : x ∈ T.shift k ⁻¹' s := by rw [he]; exact rfl
  exact hx

/-- Conditional independence gives the bilinear complex moment without an ergodicity assumption. -/
theorem integral_tensor (hm : m ≤ mX) (f g : ComplexUnitObservation X) :
    (∫ z, (f.tensor g) z ∂relativeSquare μ hm) = ∫ x, f.conditioned μ hm x * g.conditioned μ hm x ∂μ := by
  let K := condExpKernel μ m
  let M := μ.trim hm
  let P := K ×ₖ K
  have hi : Integrable (fun z : X × X => f z.1 * g z.2) ((P ∘ₖ Kernel.const Unit M) ()) := (f.tensor g).integrable
  have h := Kernel.integral_comp hi
  change (∫ z, (f.tensor g) z ∂relativeSquare μ hm) = ∫ x, ∫ z : X × X, f z.1 * g z.2 ∂P x ∂M at h
  rw [h]
  simp only [P,Kernel.prod_apply,integral_prod_mul]
  have hf : StronglyMeasurable[m] (f.conditioned μ hm).val := f.measurable.stronglyMeasurable.integral_condExpKernel
  have hg : StronglyMeasurable[m] (g.conditioned μ hm).val := g.measurable.stronglyMeasurable.integral_condExpKernel
  exact (integral_trim (μ := μ) hm (hf.mul hg)).symm

theorem integral_tensor_conditioned_right (hm : m ≤ mX) (f g : ComplexUnitObservation X) :
    (∫ z, (f.tensor g) z ∂relativeSquare μ hm) = ∫ x, f x * g.conditioned μ hm x ∂μ := by
  let J := g.conditioned μ hm
  have hJ : StronglyMeasurable[m] J.val := g.measurable.stronglyMeasurable.integral_condExpKernel
  rw [integral_tensor]
  symm
  rw [←integral_condExp hm (f := fun x => f x*J x)]
  apply integral_congr_ae
  have hp := condExp_bilin_of_stronglyMeasurable_right (μ := μ) (.mul ℝ ℂ) hJ ((f.mul J).integrable (μ := μ)) (f.integrable (μ := μ))
  filter_upwards [hp,condExp_ae_eq_integral_condExpKernel (μ := μ) hm f.integrable] with x hx he
  exact hx.trans (congrArg (· * J x) he)

/-- Positivity of the conditional square forces the first conjugate reflection
to have nonzero integral whenever an arbitrary mixed pair has nonzero integral. -/
theorem derivative_nonzero_of_tensor (hm : m ≤ mX) (f g : ComplexUnitObservation X)
    (hn : (∫ z, (f.tensor g) z ∂relativeSquare μ hm) ≠ 0) :
    (∫ z, f.derivative z ∂relativeSquare μ hm) ≠ 0 := by
  let b := f.conditioned μ hm
  have hconj (x : X) : f.conjugate.conditioned μ hm x = conj (b x) := integral_conj
  intro hz
  change (∫ z, (f.tensor f.conjugate) z ∂relativeSquare μ hm) = 0 at hz
  rw [integral_tensor] at hz
  simp_rw [hconj,show ∀ x, f.conditioned μ hm x = b x by intro x; rfl,Complex.mul_conj] at hz
  rw [integral_complex_ofReal] at hz
  have hi : Integrable (fun x => Complex.normSq (b x)) μ := by
    apply (integrable_const (c := (1 : ℝ))).mono' (Complex.continuous_normSq.measurable.comp b.measurable).aestronglyMeasurable
    filter_upwards with x
    change ‖Complex.normSq (b x)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),←Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) (b.bound x)
  have hb := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg (b x)) hi).mp (Complex.ofReal_eq_zero.mp hz)
  apply hn
  rw [integral_tensor]
  apply integral_eq_zero_of_ae
  filter_upwards [hb] with x hx
  change b x * _ = 0
  rw [Complex.normSq_eq_zero.mp hx,zero_mul]

end ComplexUnitObservation

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function
open scoped ComplexConjugate

noncomputable section

def originCubeAddress : (d : ℕ) → CubeAddress d
  | 0 => ()
  | d+1 => (false,originCubeAddress d)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def complexCubeRead (T : StationaryIntAction X μ) : (d : ℕ) → (CubeAddress d → ComplexUnitObservation X) →
    ComplexUnitObservation (fullCubeCoordinates d T).cube.Space
  | 0, F => F ()
  | d+1, F => (complexCubeRead T d (fun v => F (false,v))).tensor (complexCubeRead T d (fun v => F (true,v)))

def complexAlternatingRead (T : StationaryIntAction X μ) : (d : ℕ) → ComplexUnitObservation X →
    ComplexUnitObservation (fullCubeCoordinates d T).cube.Space
  | 0, f => f
  | d+1, f => (complexAlternatingRead T d f).derivative

/-- Reading paired vertical functions by rows agrees with reading their
products by columns for every mixed tensor of vertex tests. -/
theorem complexCubeRead_derivative (T : StationaryIntAction X μ) (d : ℕ) (F : CubeAddress d → ComplexUnitObservation X)
    (z : (fullCubeCoordinates d T.cubeStep).cube.Space) :
    complexCubeRead T.cubeStep d (fun v => (F v).derivative) z =
      (complexCubeRead T d F).derivative (cubePairColumns T d z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let L (v : CubeAddress d) := F (false,v)
    let R (v : CubeAddress d) := F (true,v)
    let a := cubePairColumns T d z.1
    let b := cubePairColumns T d z.2
    change complexCubeRead T.cubeStep d (fun v => (L v).derivative) z.1 *
      complexCubeRead T.cubeStep d (fun v => (R v).derivative) z.2 =
      (complexCubeRead T d L a.1 * complexCubeRead T d R b.1) *
        conj (complexCubeRead T d L a.2 * complexCubeRead T d R b.2)
    rw [ih,ih,map_mul]
    change ((complexCubeRead T d L a.1) * conj (complexCubeRead T d L a.2)) *
      ((complexCubeRead T d R b.1) * conj (complexCubeRead T d R b.2)) = _
    ac_rfl

theorem complexAlternatingRead_derivative (T : StationaryIntAction X μ) (d : ℕ) (f : ComplexUnitObservation X)
    (z : (fullCubeCoordinates d T.cubeStep).cube.Space) :
    complexAlternatingRead T.cubeStep d f.derivative z =
      complexAlternatingRead T (d+1) f (cubePairColumns T d z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let a := cubePairColumns T d z.1
    let b := cubePairColumns T d z.2
    let h := complexAlternatingRead T d f
    change complexAlternatingRead T.cubeStep d f.derivative z.1 *
      conj (complexAlternatingRead T.cubeStep d f.derivative z.2) =
      (h a.1 * conj (h b.1)) * conj (h a.2 * conj (h b.2))
    rw [ih,ih]
    change (h a.1 * conj (h a.2)) * conj (h b.1 * conj (h b.2)) = _
    simp only [map_mul,RingHomCompTriple.comp_apply]
    ring

private theorem integral_cubePairColumns (T : StationaryIntAction X μ) (d : ℕ)
    (f : ComplexUnitObservation (fullCubeCoordinates (d+1) T).cube.Space) :
    (∫ z, f (cubePairColumns T d z) ∂(fullCubeCoordinates d T.cubeStep).cube.measure) =
      ∫ z, f z ∂(fullCubeCoordinates (d+1) T).cube.measure := by
  have hp := cubePairColumns_preserves T d
  have he := integral_map (μ := (fullCubeCoordinates d T.cubeStep).cube.measure) (φ := cubePairColumns T d) (f := f.val)
    hp.measurable.aemeasurable f.measurable.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm

/-- Nonvanishing form of complex cube Cauchy–Schwarz at the origin.
It applies to the genuine Host–Kra measures of nonergodic systems as well. -/
theorem complexAlternatingRead_nonzero (d : ℕ) (T : StationaryIntAction X μ) (F : CubeAddress d → ComplexUnitObservation X)
    (hn : (∫ z, complexCubeRead T d F z ∂(fullCubeCoordinates d T).cube.measure) ≠ 0) :
    (∫ z, complexAlternatingRead T d (F (originCubeAddress d)) z ∂(fullCubeCoordinates d T).cube.measure) ≠ 0 := by
  induction d generalizing X with
  | zero => exact hn
  | succ d ih =>
    let L (v : CubeAddress d) := F (false,v)
    let R (v : CubeAddress d) := F (true,v)
    let H := complexCubeRead T d L
    let K := complexCubeRead T d R
    let P := fullCubeCoordinates d T
    have h := ComplexUnitObservation.derivative_nonzero_of_tensor (μ := P.cube.measure)
      (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1)) H K hn
    have h' : (∫ z, complexCubeRead T.cubeStep d (fun v => (L v).derivative) z ∂(fullCubeCoordinates d T.cubeStep).cube.measure) ≠ 0 := by
      simp_rw [complexCubeRead_derivative]
      exact (integral_cubePairColumns T d H.derivative).symm ▸ h
    have hh := ih T.cubeStep (fun v => (L v).derivative) h'
    simp_rw [complexAlternatingRead_derivative] at hh
    rw [integral_cubePairColumns] at hh
    exact hh

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function Matrix

noncomputable section

variable {Y G V : Type*} [mY : MeasurableSpace Y] [Group G] [MeasurableSpace G]
  [MeasurableSpace V] [MulAction G V] [MeasurableSMul₂ G V] {η : Measure Y} [IsProbabilityMeasure η]
  {S : StationaryIntAction Y η} {C : StrictFactorCocycle S mY G} {ν : Measure (Y × V)}

/-- The original joint coordinate law has its prescribed cocycle dynamics,
also when its conditional orbit law varies with the base. -/
def HaarCoordinateCover.coordinateAction (A : HaarCoordinateCover S C ν) : StationaryIntAction (Y × V) ν where
  shift k z := (S.shift k z.1,C.val k z.1 • z.2)
  shift_zero z := by simp [S.shift_zero,C.zero]
  shift_add k l z := by
    change (S.shift (k+l) z.1,C.val (k+l) z.1 • z.2) = _
    rw [S.shift_add,add_comm k l,C.add,mul_smul]
  preserves k := by
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let q (z : Y × A.Fiber) := (z.1,A.observe z)
    let U (z : Y × V) := (S.shift k z.1,C.val k z.1 • z.2)
    have hU : Measurable U := ((S.preserves k).measurable.comp measurable_fst).prodMk
      (((C.measurable k).comp measurable_fst).smul measurable_snd)
    have ht : q ∘ E.shift k =ᵐ[η.prod (compactHaarProbability A.Fiber)] U ∘ q :=
      (A.time k).mono fun _ h => Prod.ext rfl h
    refine ⟨hU,?_⟩
    calc
      ν.map U = ((η.prod (compactHaarProbability A.Fiber)).map q).map U := by rw [A.projects.map_eq]
      _ = (η.prod (compactHaarProbability A.Fiber)).map (q ∘ E.shift k) :=
        (Measure.map_map hU A.projects.measurable).trans (Measure.map_congr ht.symm)
      _ = ν := (A.projects.comp (E.preserves k)).map_eq

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A frame inside the actual upper factor has upper-measurable compact
coordinates, including the everywhere-chosen representatives of its L² vectors. -/
theorem FiniteFactorFrame.compactCoordinates_in_corner {hm : m ≤ mX}
    {M : Submodule ℂ (Lp ℂ 2 μ)} {n : ℕ} (B : FiniteFactorFrame hm M n)
    (T : StationaryIntAction X μ) (d : ℕ) (hM : M ≤ lpMeas ℂ ℂ (cornerFactor d T) 2 μ) :
    Measurable[cornerFactor d T] B.compactCoordinates := by
  have hv (i : Fin n) : Measurable[cornerFactor d T] (fun x => B.coordinates x i) := by
    have h := mem_lpMeas_iff_aestronglyMeasurable.mp (hM (B.mem i))
    exact measurable_cornerFactor_of_ae T d (Lp.stronglyMeasurable (B.vector i)).measurable
      h.stronglyMeasurable_mk.measurable h.ae_eq_mk
  let : MeasurableSpace X := cornerFactor d T
  exact measurable_intoCoordinateBall.comp (Measurable.of_eval hv)

local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance (n : ℕ) : MeasurableSMul₂ (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := by
  let : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n
  infer_instance

/-- For cuts of conditioned cube kernels the entire observed joint system
has order at most d+1. This is what allows its coordinates to return from
the same-order factor of an auxiliary ergodic group cover. -/
theorem conditioned_cut_coordinate_factor (T : StationaryIntAction X μ) (d : ℕ)
    (v : UnitObservation (fullCubeCoordinates (d+1) T).cube.Space) {t : ℝ} (ht : 0 < t)
    (hE : Ergodic (T.shift 1) μ) :
    let P := fullCubeCoordinates (d+1) T
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    let B := P.cutFrame J ht
    let p := T.factorCode (cornerFactor (d+1) T)
    let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
    let hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    let a (x : X) := (p x,B.compactCoordinates x)
    let ha : Measurable a := hp.prodMk B.measurable_compactCoordinates
    letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
    ∃ (C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (Matrix.unitaryGroup (Fin ⌊t⁻¹⌋₊) ℂ))
      (A : HaarCoordinateCover.{0} S C (μ.map a)),
      cornerFactor (d+2) A.coordinateAction = (inferInstance : MeasurableSpace (LawSignal × CoordinateBall ⌊t⁻¹⌋₊)) ∧
      (∀ k, ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (p x) • B.compactCoordinates x) := by
  dsimp only
  let P := fullCubeCoordinates (d+1) T
  let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let B := P.cutFrame J ht
  let p := T.factorCode (cornerFactor (d+1) T)
  let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
  have hp := T.measurable_factorCode (cornerFactor_invariant (d+1) T)
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff
    (hp.mono (cornerFactor_le _ T) le_rfl).aemeasurable).mpr inferInstance
  obtain ⟨_,C,he,⟨A⟩⟩ := cube_cut_ergodic_haar_cover T hE d J (fun k => ae_of_all _ (v.conditioned_invariant P.cube.diagonal k)) ht
  let a (x : X) := (p x,B.compactCoordinates x)
  have ha : Measurable[cornerFactor (d+2) T] a := (hp.mono (cornerFactor_le_succ (d+1) T) le_rfl).prodMk
    (B.compactCoordinates_in_corner T (d+2) (P.conditionedKernel_cut_le v ht))
  have hmp : MeasurePreserving a μ (μ.map a) := ⟨ha.mono (cornerFactor_le _ T) le_rfl,rfl⟩
  let : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).mpr inferInstance
  exact ⟨C,A,cornerFactor_eq_of_measurable_ae_factor T A.coordinateAction (d+1) hmp
    (fun k => (he k).mono fun x hx => Prod.ext (T.factorCode_shift k x) hx) ha,he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y G V : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- Every observable of the genuine quadratic field factors through the
Hausdorff abelianization of the compact fiber. Countably many rational
thresholds allow a single exceptional null set for each group element. -/
theorem quadratic_observable_on_abelianization [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hc : HasProductSquareComponents S D ξ)
    (f : Y × G → V) (hf : Measurable[cornerFactor 3 (D.groupLift ξ)] f) :
    ∃ b : Y × TopologicalAbelianization G → V, Measurable b ∧
      f =ᵐ[η.prod ξ] b ∘ Prod.map id (QuotientGroup.mk' (commutator G).topologicalClosure) := by
  apply exists_observable_on_quotient _ (Subgroup.isClosed_topologicalClosure _) ξ f
    (hf.mono (cornerFactor_le 3 _) le_rfl)
  intro n
  let e := embeddingReal V
  have he := measurableEmbedding_embeddingReal V
  let g := e ∘ f
  have hg : Measurable[cornerFactor 3 (D.groupLift ξ)] g := he.measurable.comp hf
  have hq (q : ℚ) : ∀ᵐ z ∂η.prod ξ, g (fiberLeft (n : G) z) < (q : ℝ) ↔ g z < (q : ℝ) :=
    closed_commutator_fixes_corner_three S D ξ hE hc n.property (hg measurableSet_Iio)
  filter_upwards [ae_all_iff.mpr hq] with z hz
  apply he.injective
  change g (fiberLeft (n : G) z) = g z
  rcases lt_trichotomy (g (fiberLeft (n : G) z)) (g z) with h|h|h
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h
    exact (not_lt_of_ge h₂.le ((hz q).mp h₁)).elim
  · exact h
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h
    exact (not_lt_of_ge h₂.le ((hz q).mpr h₁)).elim

/-- The concrete abelian quotient skew product is ergodic and maps onto
the coded quadratic factor, preserving the true measure and all signed
times. Both maps agree with the quadratic observation on the given cover. -/
theorem quadratic_factor_of_abelian_cover (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hc : HasProductSquareComponents S D ξ) :
    let N := (commutator G).topologicalClosure
    letI : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
    let π := QuotientGroup.mk' N
    let H := compactHaarProbability (TopologicalAbelianization G)
    let Q := (D.mapHom π QuotientGroup.measurable_coe).groupLift H
    let E := D.groupLift ξ
    let p := E.factorCode (cornerFactor 3 E)
    let R := E.codedBase (cornerFactor_le 3 E) (cornerFactor_invariant 3 E)
    Ergodic (Q.shift 1) (η.prod H) ∧
    ∃ b : Y × TopologicalAbelianization G → LawSignal,
      MeasurePreserving b (η.prod H) ((η.prod ξ).map p) ∧
      (∀ k, b ∘ Q.shift k =ᵐ[η.prod H] R.shift k ∘ b) ∧ p =ᵐ[η.prod ξ] b ∘ Prod.map id π := by
  dsimp only
  let N := (commutator G).topologicalClosure
  let : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let π := QuotientGroup.mk' N
  let H := compactHaarProbability (TopologicalAbelianization G)
  let Q := (D.mapHom π QuotientGroup.measurable_coe).groupLift H
  let E := D.groupLift ξ
  let p := E.factorCode (cornerFactor 3 E)
  let R := E.codedBase (cornerFactor_le 3 E) (cornerFactor_invariant 3 E)
  let q := Prod.map (id : Y → Y) π
  have hq : MeasurePreserving q (η.prod ξ) (η.prod H) := (MeasurePreserving.id η).prod (quotient_preserves_haar N ξ)
  have htq (k : ℤ) : q ∘ E.shift k =ᵐ[η.prod ξ] Q.shift k ∘ q := ae_of_all _ fun z =>
    Prod.ext rfl (map_mul π _ _)
  have hp := E.measurable_factorCode (cornerFactor_invariant 3 E)
  obtain ⟨b,hb,he⟩ := quadratic_observable_on_abelianization S D ξ hE hc p hp
  have hm : MeasurePreserving p (η.prod ξ) ((η.prod ξ).map p) := ⟨hp.mono (cornerFactor_le 3 E) le_rfl,rfl⟩
  obtain ⟨hbmp,hbt⟩ := descend_factor_through E Q R hq htq hm
    (fun k => ae_of_all _ fun z => E.factorCode_shift k z) hb he
  exact ⟨ergodic_ae_factor hq hE (Q.preserves 1).measurable (htq 1),b,hbmp,hbt,he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- Over a base of order one, the quadratic factor in the flat-square
group model is isomorphic over that base to an actual Haar skew product
by a compact abelian quotient. Its quotient cocycle is pointwise defined
for every integer. Both directions of the isomorphism preserve the laws. -/
theorem quadratic_is_abelian_extension (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hc : HasProductSquareComponents S D ξ)
    (hY : cornerFactor 2 S = mY) :
    let N := (commutator G).topologicalClosure
    letI : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
    letI : MetricSpace (TopologicalAbelianization G) := TopologicalSpace.metrizableSpaceMetric _
    let π := QuotientGroup.mk' N
    let E := D.groupLift ξ
    let p := E.factorCode (cornerFactor 3 E)
    let R := E.codedBase (cornerFactor_le 3 E) (cornerFactor_invariant 3 E)
    ∃ (K : Subgroup (TopologicalAbelianization G)) (hK : IsClosed (K : Set (TopologicalAbelianization G))),
      letI : IsClosed (K : Set (TopologicalAbelianization G)) := hK
      let π' := QuotientGroup.mk' K
      let H' := compactHaarProbability ((TopologicalAbelianization G) ⧸ K)
      let Q' := ((D.mapHom π QuotientGroup.measurable_coe).mapHom π' QuotientGroup.measurable_coe).groupLift H'
      ∃ (u : LawSignal → Y × ((TopologicalAbelianization G) ⧸ K)) (b : Y × ((TopologicalAbelianization G) ⧸ K) → LawSignal),
        MeasurePreserving u ((η.prod ξ).map p) (η.prod H') ∧ MeasurePreserving b (η.prod H') ((η.prod ξ).map p) ∧
        u ∘ b =ᵐ[η.prod H'] id ∧ b ∘ u =ᵐ[(η.prod ξ).map p] id ∧
        (∀ k, b ∘ Q'.shift k =ᵐ[η.prod H'] R.shift k ∘ b) ∧
        (∀ k, u ∘ R.shift k =ᵐ[(η.prod ξ).map p] Q'.shift k ∘ u) ∧
        u ∘ p =ᵐ[η.prod ξ] Prod.map id (π'.comp π) := by
  dsimp only
  let N := (commutator G).topologicalClosure
  let : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let : MetricSpace (TopologicalAbelianization G) := TopologicalSpace.metrizableSpaceMetric _
  let π := QuotientGroup.mk' N
  let H := compactHaarProbability (TopologicalAbelianization G)
  let C := D.mapHom π QuotientGroup.measurable_coe
  let Q := C.groupLift H
  let γ := η.prod ξ
  let E := D.groupLift ξ
  let p := E.factorCode (cornerFactor 3 E)
  let R := E.codedBase (cornerFactor_le 3 E) (cornerFactor_invariant 3 E)
  let P := Prod.map (id : Y → Y) π
  have hP : MeasurePreserving P γ (η.prod H) := (MeasurePreserving.id η).prod (quotient_preserves_haar N ξ)
  have hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant 3 E)).mono (cornerFactor_le 3 E) le_rfl
  have hpm : MeasurePreserving p γ (γ.map p) := ⟨hp,rfl⟩
  let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hpt (k : ℤ) : p ∘ E.shift k =ᵐ[γ] R.shift k ∘ p := ae_of_all _ fun z => E.factorCode_shift k z
  have hfst : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  have hf : @Measurable (Y × G) Y (cornerFactor 3 E) mY Prod.fst := by
    have hm := measurable_cornerFactor_map (T := E) (S := S) hfst (fun _ _ => rfl) 2
    rw [hY] at hm
    exact hm.mono (cornerFactor_le_succ 2 E) le_rfl
  let : Nonempty Y := nonempty_of_isProbabilityMeasure η
  obtain ⟨a,ha,hap⟩ := E.exists_factorCode_version (cornerFactor_le 3 E) hf
  obtain ⟨_,hat⟩ := descend_factor_through E R S hpm hpt hfst (fun _ => ae_of_all _ fun _ => rfl) ha hap
  obtain ⟨hQ,b,hb,hbt,hbP⟩ := quadratic_factor_of_abelian_cover S D ξ hE hc
  have hab : a ∘ b =ᵐ[η.prod H] Prod.fst := ae_eq_of_comp_cover hP (ha.comp hb.measurable) measurable_fst
    ((hbP.symm.fun_comp a).trans hap.symm)
  obtain ⟨K,hK,v,b',hu,hb',hi,hj,ht,ht',hu'⟩ := abelian_intermediate_is_quotient S R C hQ hb hbt ha hat hab
  let u (w : LawSignal) := (a w,v w)
  exact ⟨K,hK,u,b',hu,hb',hi,hj,ht,ht',(hbP.fun_comp u).trans (hP.quasiMeasurePreserving.ae hu')⟩

end

end OddLogChowla

end
