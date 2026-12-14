import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofIntegrableCorner

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

/-- A binary address with its outer split first. False selects the first half. -/
def CubeAddress : ℕ → Type
  | 0 => Unit
  | d+1 => Bool × CubeAddress d

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def CubeTest.vertex : {d : ℕ} → CubeTest X d → CubeAddress d → UnitObservation X
  | 0, .leaf f, _ => f
  | _+1, .fork l _, (false,v) => l.vertex v
  | _+1, .fork _ r, (true,v) => r.vertex v

/-- Reflect each axis on which the address is on the opposite side from the root. -/
def CubeTest.reflect : {d : ℕ} → CubeTest X d → CubeAddress d → CubeTest X d
  | 0, .leaf f, _ => .leaf f
  | _+1, .fork l r, (false,v) => .fork (l.reflect v) (r.reflect v)
  | _+1, .fork l r, (true,v) => .fork (r.reflect v) (l.reflect v)

theorem CubeTest.first_reflect {d : ℕ} (F : CubeTest X d) (v : CubeAddress d) :
    (F.reflect v).first = F.vertex v := by
  induction F with
  | leaf => rfl
  | fork _ _ hl hr => rcases v with ⟨b,v⟩; cases b <;> first | exact hl v | exact hr v

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

theorem relativeSquare_swap_preserves {Z : Type*} {m : MeasurableSpace Z} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] (hm : m ≤ mZ) :
    MeasurePreserving Prod.swap (relativeSquare ν hm) (relativeSquare ν hm) := by
  refine ⟨measurable_swap,Measure.ext_prod fun {s t} hs ht => ?_⟩
  rw [Measure.map_apply measurable_swap (hs.prod ht),preimage_swap_prod,
    relativeSquare_rectangle hm ht hs,relativeSquare_rectangle hm hs ht]
  exact lintegral_congr fun _ => mul_comm _ _

def cubeReflect (T : StationaryIntAction X μ) : (d : ℕ) → CubeAddress d →
    (fullCubeCoordinates d T).cube.Space → (fullCubeCoordinates d T).cube.Space
  | 0, _ => id
  | d+1, (false,v) => Prod.map (cubeReflect T d v) (cubeReflect T d v)
  | d+1, (true,v) => Prod.swap ∘ Prod.map (cubeReflect T d v) (cubeReflect T d v)

theorem cubeReflect_shift (T : StationaryIntAction X μ) (d : ℕ) (v : CubeAddress d) (k : ℤ)
    (z : (fullCubeCoordinates d T).cube.Space) :
    cubeReflect T d v ((fullCubeCoordinates d T).cube.diagonal.shift k z) =
      (fullCubeCoordinates d T).cube.diagonal.shift k (cubeReflect T d v z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases v with ⟨b,v⟩
    cases b <;> exact Prod.ext (ih v _) (ih v _)

theorem cubeReflect_preserves (T : StationaryIntAction X μ) (d : ℕ) (v : CubeAddress d) :
    MeasurePreserving (cubeReflect T d v) (fullCubeCoordinates d T).cube.measure (fullCubeCoordinates d T).cube.measure := by
  induction d with
  | zero => exact MeasurePreserving.id μ
  | succ d ih =>
    rcases v with ⟨b,v⟩
    let S := (fullCubeCoordinates d T).cube.diagonal
    have hd := relativeSquare_map_factor S S _ (ih v) (fun k z => cubeReflect_shift T d v k z)
    cases b
    · exact hd
    · exact (relativeSquare_swap_preserves (MeasurableSpace.invariants_le (S.shift 1))).comp hd

theorem CubeTest.read_reflect (T : StationaryIntAction X μ) {d : ℕ} (F : CubeTest X d) (v : CubeAddress d)
    (z : (fullCubeCoordinates d T).cube.Space) :
    (F.reflect v).read T z = F.read T (cubeReflect T d v z) := by
  induction F with
  | leaf => rfl
  | @fork d l r hl hr =>
    rcases v with ⟨b,v⟩
    cases b
    · exact congrArg₂ (·*·) (hl v z.1) (hr v z.2)
    · exact (congrArg₂ (·*·) (hr v z.1) (hl v z.2)).trans (mul_comm _ _)

/-- In the full, possibly nonergodic cube law every vertex gives the same
Gowers–Cauchy–Schwarz bound, with no invariance hypothesis on the test. -/
theorem mixedCube_dyadic_vertex (d : ℕ) (T : StationaryIntAction X μ) (F : CubeTest X (d+1))
    (v : CubeAddress (d+1)) :
    |∫ z, F.read T z ∂(fullCubeCoordinates (d+1) T).cube.measure|^(2^(d+1)) ≤ cubeMoment (d+1) T (F.vertex v) := by
  let P := fullCubeCoordinates (d+1) T
  have hr := cubeReflect_preserves T (d+1) v
  have hi := integral_map (μ := P.cube.measure) (φ := cubeReflect T (d+1) v) (f := (F.read T).val)
    hr.measurable.aemeasurable (F.read T).measurable.aestronglyMeasurable
  rw [hr.map_eq] at hi
  have he : (∫ z, (F.reflect v).read T z ∂P.cube.measure) = ∫ z, F.read T z ∂P.cube.measure := by
    simpa only [CubeTest.read_reflect] using hi.symm
  dsimp only [P] at he
  simpa only [he,CubeTest.first_reflect] using mixedCube_dyadic d T (F.reflect v)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Function

noncomputable section

instance cubeAddressFintype : (d : ℕ) → Fintype (CubeAddress d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := cubeAddressFintype d; inferInstanceAs (Fintype (Bool × CubeAddress d))

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

def cubeTestFrom : (d : ℕ) → (CubeAddress d → UnitObservation X) → CubeTest X d
  | 0, f => .leaf (f ())
  | d+1, f => .fork (cubeTestFrom d (fun v => f (false,v))) (cubeTestFrom d (fun v => f (true,v)))

theorem cubeTestFrom_vertex (d : ℕ) (f : CubeAddress d → UnitObservation X) (v : CubeAddress d) :
    (cubeTestFrom d f).vertex v = f v := by
  induction d with
  | zero => cases v; rfl
  | succ d ih => rcases v with ⟨b,v⟩; cases b <;> exact ih _ v

theorem CubeTest.from_vertex {d : ℕ} (F : CubeTest X d) : cubeTestFrom d F.vertex = F := by
  induction F with
  | leaf => rfl
  | fork _ _ hl hr => exact congrArg₂ CubeTest.fork hl hr

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)

def cubeVertex : (d : ℕ) → CubeAddress d → (fullCubeCoordinates d T).cube.Space → X
  | 0, _ => id
  | d+1, (false,v) => cubeVertex d v ∘ Prod.fst
  | d+1, (true,v) => cubeVertex d v ∘ Prod.snd

theorem cubeVertex_preserves (d : ℕ) (v : CubeAddress d) :
    MeasurePreserving (cubeVertex T d v) (fullCubeCoordinates d T).cube.measure μ := by
  induction d with
  | zero => exact MeasurePreserving.id μ
  | succ d ih =>
    rcases v with ⟨b,v⟩
    let P := fullCubeCoordinates d T
    let hm := MeasurableSpace.invariants_le (P.cube.diagonal.shift 1)
    cases b
    · exact (ih v).comp ⟨measurable_fst,relativeSquare_map_fst P.cube.measure hm⟩
    · exact (ih v).comp ⟨measurable_snd,relativeSquare_map_snd P.cube.measure hm⟩

theorem CubeTest.read_eq_prod {d : ℕ} (F : CubeTest X d) (z : (fullCubeCoordinates d T).cube.Space) :
    F.read T z = ∏ v, F.vertex v (cubeVertex T d v z) := by
  induction F with
  | leaf f =>
    change f z = ∏ _ : Unit, f z
    simp
  | @fork d l r hl hr =>
    change l.read T z.1 * r.read T z.2 = ∏ v : Bool × CubeAddress d, _
    rw [Fintype.prod_prod_type,Fintype.prod_bool,hl,hr]
    exact mul_comm _ _

variable [StandardBorelSpace Y] [IsProbabilityMeasure ν] (S : StationaryIntAction Y ν)

/-- Apply a factor map at each vertex in the original recursive cube coordinates. -/
def fullCubeFactorMap (p : X → Y) : (d : ℕ) →
    (fullCubeCoordinates d T).cube.Space → (fullCubeCoordinates d S).cube.Space
  | 0 => p
  | d+1 => Prod.map (fullCubeFactorMap p d) (fullCubeFactorMap p d)

theorem fullCubeFactorMap_shift (p : X → Y) (ht : ∀ k : ℕ, ∀ x, p (T.shift k x) = S.shift k (p x))
    (d : ℕ) (k : ℕ) (z : (fullCubeCoordinates d T).cube.Space) :
    fullCubeFactorMap T S p d ((fullCubeCoordinates d T).cube.diagonal.shift k z) =
      (fullCubeCoordinates d S).cube.diagonal.shift k (fullCubeFactorMap T S p d z) := by
  induction d with
  | zero => exact ht k z
  | succ d ih => exact Prod.ext (ih z.1) (ih z.2)

theorem fullCubeFactorMap_preserves (p : X → Y) (hp : MeasurePreserving p μ ν)
    (ht : ∀ k : ℕ, ∀ x, p (T.shift k x) = S.shift k (p x)) (d : ℕ) :
    MeasurePreserving (fullCubeFactorMap T S p d) (fullCubeCoordinates d T).cube.measure
      (fullCubeCoordinates d S).cube.measure := by
  induction d with
  | zero => exact hp
  | succ d ih => exact relativeSquare_map_factor _ _ _ ih (fullCubeFactorMap_shift T S p ht d)

theorem fullCubeFactorMap_vertex (p : X → Y) (d : ℕ) (v : CubeAddress d) (z : (fullCubeCoordinates d T).cube.Space) :
    cubeVertex S d v (fullCubeFactorMap T S p d z) = p (cubeVertex T d v z) := by
  induction d with
  | zero => rfl
  | succ d ih => rcases v with ⟨b,v⟩; cases b <;> exact ih v _

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A zero-uniformity vertex makes the whole tensor orthogonal to the
invariant field of the diagonal cube action. -/
theorem cubeTest_zero_invariant_projection_at (d : ℕ) (T : StationaryIntAction X μ) (F : CubeTest X d)
    (v : CubeAddress d) (hz : cubeMoment (d+1) T (F.vertex v) = 0) :
    let P := fullCubeCoordinates d T
    (cornerProjection 1 P.cube.diagonal (F.read T)).val =ᵐ[P.cube.measure] 0 := by
  let P := fullCubeCoordinates d T
  have h := mixedCube_dyadic_vertex d T (.fork F F) (false,v)
  change |cubeMoment 1 P.cube.diagonal (F.read T)|^(2^(d+1)) ≤ cubeMoment (d+1) T (F.vertex v) at h
  rw [hz] at h
  have he := (pow_eq_zero_iff (by positivity : 2^(d+1) ≠ 0)).mp (le_antisymm h (by positivity))
  exact (cubeMoment_zero_iff_cornerProjection 0 P.cube.diagonal _).mp (abs_eq_zero.mp he)

/-- Pairing a bounded diagonal-invariant function with a cube tensor vanishes
when any one vertex has zero power of the next order. -/
theorem invariant_cube_test_pairing_zero (d : ℕ) (T : StationaryIntAction X μ) (F : CubeTest X d)
    (v : CubeAddress d) (hz : cubeMoment (d+1) T (F.vertex v) = 0)
    (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val) :
    observationPairing (fullCubeCoordinates d T).cube.measure (F.read T) J = 0 := by
  let P := fullCubeCoordinates d T
  let S := P.cube.diagonal
  let γ := P.cube.measure
  let K := cornerProjection 1 S J
  have ha := (measurable_invariant_version S J.measurable hJ).mono (invariants_le_cornerFactor S 0)
  have he : J.val =ᵐ[γ] K.val := (condExp_of_aestronglyMeasurable' (cornerFactor_le 1 S) ha J.integrable).symm.trans
    (condExp_ae_eq_integral_condExpKernel (cornerFactor_le 1 S) J.integrable)
  have hK : Measurable[cornerFactor 1 S] K.val := J.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  exact (observationPairing_congr EventuallyEq.rfl he).trans
    ((observationPairing_conditioned (cornerFactor_le 1 S) (F.read T) K hK).trans
      (observationPairing_zero_left (cubeTest_zero_invariant_projection_at d T F v hz) K))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Finset Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) (d : ℕ)

private theorem cube_test_pairing_change_one (F G : CubeAddress d → UnitObservation X) (v : CubeAddress d)
    (hFG : ∀ w, w ≠ v → F w = G w) (hres : cubeMoment (d+1) T ((F v).halfDiff (G v)) = 0)
    (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val) :
    observationPairing (fullCubeCoordinates d T).cube.measure ((cubeTestFrom d F).read T) J =
      observationPairing (fullCubeCoordinates d T).cube.measure ((cubeTestFrom d G).read T) J := by
  classical
  let P := fullCubeCoordinates d T
  let R (w : CubeAddress d) := if w = v then (F v).halfDiff (G v) else F w
  let A (U : CubeAddress d → UnitObservation X) := ((cubeTestFrom d U).read T).mul J
  have hzero := invariant_cube_test_pairing_zero d T (cubeTestFrom d R) v
    (by simpa only [cubeTestFrom_vertex,R,ite_true] using hres) J hJ
  change (∫ z, A R z ∂P.cube.measure) = 0 at hzero
  have hsub (z : P.cube.Space) : A F z-A G z = 2*A R z := by
    let x := fun w => cubeVertex T d w z
    let D := fun (U : CubeAddress d → UnitObservation X) => ∏ w ∈ univ.erase v, U w (x w)
    have hD : D F = D G := prod_congr rfl fun w hw => by rw [hFG w (mem_erase.mp hw).1]
    have hR : D R = D F := prod_congr rfl fun w hw => by simp only [R,ite_eq_right (mem_erase.mp hw).1]
    have hprod (U : CubeAddress d → UnitObservation X) : A U z = U v (x v)*D U*J z := by
      change (cubeTestFrom d U).read T z*J z = _
      rw [CubeTest.read_eq_prod]
      simp only [cubeTestFrom_vertex]
      exact congrArg (· * J z) (mul_prod_erase univ (fun w => U w (x w)) (mem_univ v)).symm
    rw [hprod F,hprod G,hprod R,hR,←hD]
    simp only [R,ite_eq_left (rfl : v=v),UnitObservation.halfDiff]
    ring
  change (∫ z, A F z ∂P.cube.measure) = ∫ z, A G z ∂P.cube.measure
  apply sub_eq_zero.mp
  rw [←integral_sub (A F).integrable (A G).integrable,integral_congr_ae (ae_of_all _ hsub),integral_const_mul,hzero,mul_zero]

/-- Every invariant cube kernel tests all vertices through the original
system's next cube factor. This holds for arbitrary starting systems. -/
theorem invariant_cube_tests_project (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val)
    (F : CubeTest X d) :
    observationPairing (fullCubeCoordinates d T).cube.measure (F.read T) J =
    observationPairing (fullCubeCoordinates d T).cube.measure
      ((cubeTestFrom d (fun v => cornerProjection (d+1) T (F.vertex v))).read T) J := by
  classical
  let O := F.vertex
  let A (s : Finset (CubeAddress d)) (w : CubeAddress d) :=
    if w ∈ s then cornerProjection (d+1) T (O w) else O w
  let C (U : CubeAddress d → UnitObservation X) :=
    observationPairing (fullCubeCoordinates d T).cube.measure ((cubeTestFrom d U).read T) J
  have go (s : Finset (CubeAddress d)) : C O = C (A s) := by
    induction s using Finset.induction_on with
    | empty => simp only [A,notMem_empty,ite_false]
    | @insert v s hv ih =>
      apply ih.trans
      apply cube_test_pairing_change_one T d (A s) (A (insert v s)) v (fun w hw => by simp [A,hw]) _ J hJ
      simpa only [A,ite_eq_right hv,mem_insert_self,ite_true] using
        ((realHostKraPower_eq_cubeMoment d T _).symm.trans (cornerProjection_residual d T (O v)))
  simpa only [C,A,O,mem_univ,ite_true,CubeTest.from_vertex] using go univ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ENNReal ProbabilityTheory MeasureTheory

noncomputable section

/-- A countable array of conditional probabilities in signed time. -/
abbrev LawSignal := ℤ → Finset ℕ → ℝ≥0∞

def lawSignalShift (k : ℤ) (z : LawSignal) : LawSignal := fun j => z (j+k)

theorem measurable_lawSignalShift (k : ℤ) : Measurable (lawSignalShift k) :=
  Measurable.of_eval fun j => measurable_pi_apply (j+k)

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)

/-- The code records the conditional law on a fixed countable determining
family, together with its translates to give a pointwise factor action. -/
def StationaryIntAction.factorCode (T : StationaryIntAction X μ) (lower : MeasurableSpace X) (x : X) : LawSignal := by
  letI : MeasurableSpace X := mX
  exact fun k s => condExpKernel μ lower (T.shift k x) (lawTest X s)

theorem StationaryIntAction.measurable_factorCode
    (hT : ∀ k, @Measurable X X m m (T.shift k)) : Measurable[m] (T.factorCode m) := by
  have h (k : ℤ) (s : Finset ℕ) : Measurable[m] (fun x => T.factorCode m x k s) :=
    @Measurable.comp X X ℝ≥0∞ m m _ _ _ (measurable_condExpKernel (m := m) (μ := μ) (measurableSet_lawTest s)) (hT k)
  let : MeasurableSpace X := m
  exact Measurable.of_eval (fun k => Measurable.of_eval (h k))

theorem StationaryIntAction.factorCode_shift (k : ℤ) (x : X) :
    T.factorCode m (T.shift k x) = lawSignalShift k (T.factorCode m x) := by
  funext j s
  simp [factorCode,lawSignalShift,T.shift_add]

/-- The factor is a standard Borel stationary system with its actual pushforward measure. -/
def StationaryIntAction.codedBase (hm : m ≤ mX) (hT : ∀ k, @Measurable X X m m (T.shift k)) :
    StationaryIntAction LawSignal (μ.map (T.factorCode m)) where
  shift := lawSignalShift
  shift_zero z := by ext j s; simp [lawSignalShift]
  shift_add a b z := by ext j s; simp [lawSignalShift,add_assoc,add_comm a b]
  preserves k := by
    have hπ := (T.measurable_factorCode hT).mono hm le_rfl
    refine ⟨measurable_lawSignalShift k,?_⟩
    rw [Measure.map_map (measurable_lawSignalShift k) hπ]
    have h : lawSignalShift k ∘ T.factorCode m = T.factorCode m ∘ T.shift k :=
      funext fun x => (T.factorCode_shift k x).symm
    rw [h,←Measure.map_map hπ (T.preserves k).measurable,(T.preserves k).map_eq]

/-- The complete conditional law is measurable from the countable observation
at time zero. This holds for arbitrary subfields of the standard Borel space. -/
theorem StationaryIntAction.measurable_condExpKernel_from_code :
    Measurable[(inferInstance : MeasurableSpace LawSignal).comap (T.factorCode m)]
      (fun x => condExpKernel μ m x) := by
  have hz (s : Finset ℕ) : (fun x => T.factorCode m x 0 s) = fun x => condExpKernel μ m x (lawTest X s) := by
    funext x
    simp [factorCode,T.shift_zero]
  let m' := (inferInstance : MeasurableSpace LawSignal).comap (T.factorCode m)
  let : MeasurableSpace X := mX
  let (x : X) : IsProbabilityMeasure (condExpKernel μ m x) := inferInstance
  have hπ : Measurable[m'] (T.factorCode m) := Measurable.of_comap_le le_rfl
  apply @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure X X m' mX (fun x => condExpKernel μ m x) _
    (range (lawTest X)) generateFrom_lawTest isPiSystem_lawTest
  rintro _ ⟨s,rfl⟩
  let : MeasurableSpace X := m'
  rw [← hz s]
  exact (hπ.eval (a := (0:ℤ))).eval (a := s)

/-- Every measurable lower-field observable with a standard Borel target
descends to the coded base modulo the original probability. There is no
assumption that the lower field itself has countably many generators. -/
theorem StationaryIntAction.exists_factorCode_version {V : Type*} [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] (hm : m ≤ mX) {u : X → V} (hu : Measurable[m] u) :
    ∃ f : LawSignal → V, Measurable f ∧ u =ᵐ[μ] f ∘ T.factorCode m := by
  let m' := (inferInstance : MeasurableSpace LawSignal).comap (T.factorCode m)
  let : MeasurableSpace X := mX
  let K := @Kernel.mk X X m' mX (fun x => condExpKernel μ m x) T.measurable_condExpKernel_from_code
  let : @IsMarkovKernel X X m' mX K := ⟨fun x => (inferInstance : IsProbabilityMeasure (condExpKernel μ m x))⟩
  let e := embeddingReal V
  have he := measurableEmbedding_embeddingReal V
  let b : X → ℝ := fun x => ∫ y, e (u y) ∂K x
  have hb : Measurable[m'] b := by
    have h : StronglyMeasurable (fun y => e (u y)) := (he.measurable.comp (hu.mono hm le_rfl)).stronglyMeasurable
    exact (StronglyMeasurable.integral_kernel (κ := K) h).measurable
  obtain ⟨g,hg,heq⟩ := hb.exists_eq_measurable_comp
  obtain ⟨r,hr,hleft⟩ := he.exists_measurable_extend (measurable_id : Measurable (id : V → V)) (fun _ => inferInstance)
  refine ⟨r ∘ g,hr.comp hg,?_⟩
  have haf := condExpKernel_parameter (μ := μ) hm (he.measurable.comp hu)
  filter_upwards [haf] with x hx
  have hconst : b x = e (u x) := by
    change (∫ y, e (u y) ∂condExpKernel μ m x) = e (u x)
    calc
      _ = ∫ _y : X, e (u x) ∂condExpKernel μ m x := integral_congr_ae hx
      _ = _ := by simp
  have hleft' : r (e (u x)) = u x := congrFun hleft (u x)
  exact hleft'.symm.trans (congrArg r (hconst.symm.trans (congrFun heq x)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function

noncomputable section

variable {X Y : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem StationaryIntAction.bounded_factorCode_version (T : StationaryIntAction X μ)
    (hm : m ≤ mX) (u : UnitObservation X) (hu : Measurable[m] u.val) :
    ∃ v : UnitObservation LawSignal, u.val =ᵐ[μ] v.val ∘ T.factorCode m := by
  obtain ⟨g,hg,he⟩ := T.exists_factorCode_version hm hu
  let s := {y | |g y| ≤ 1}
  have hs : MeasurableSet s := measurableSet_le hg.abs measurable_const
  let v : UnitObservation LawSignal := ⟨s.indicator g,hg.indicator hs, fun y => by
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]
      exact hy
    · simp [indicator_of_notMem hy]⟩
  refine ⟨v,?_⟩
  filter_upwards [he] with x hx
  change u x = g (T.factorCode m x) at hx
  have hsx : T.factorCode m x ∈ s := by
    change |g (T.factorCode m x)| ≤ 1
    rw [←hx]
    exact u.unit x
  exact hx.trans (indicator_of_mem hsx g).symm

/-- An invariant bounded product kernel is a function of the two factor
coordinates as soon as the factor represents the Kronecker projections.
The descended kernel is the actual conditional mean and is itself invariant. -/
theorem invariant_product_factors_through (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (hE : Ergodic (T.shift 1) μ) {p : X → Y} (hp : MeasurePreserving p μ ν)
    (ht : ∀ x, p (T.shift 1 x) = S.shift 1 (p x))
    (hfactor : ∀ f : UnitObservation X, ∃ b : UnitObservation Y,
      (cornerProjection 2 T f).val =ᵐ[μ] b.val ∘ p)
    (J : UnitObservation (X × X)) (hJ : J.val ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] J.val) :
    ∃ K : UnitObservation (Y × Y), J.val =ᵐ[μ.prod μ] K.val ∘ Prod.map p p ∧
      K.val ∘ S.diagonal.shift 1 =ᵐ[ν.prod ν] K.val := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let π := Prod.map p p
  let hπ : MeasurePreserving π (μ.prod μ) (ν.prod ν) := hp.prod hp
  let K := J.conditionalOn (μ.prod μ) π
  let B := K.pullback π hπ.measurable
  let r := J.halfDiff B
  have htπ (z : X × X) : π (T.diagonal.shift 1 z) = S.diagonal.shift 1 (π z) :=
    Prod.ext (ht z.1) (ht z.2)
  have hK := conditionalOn_invariant hπ (T.diagonal.preserves 1) (S.diagonal.preserves 1) htπ J hJ
  refine ⟨K,?_,hK⟩
  have hr : r.val ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] r.val := by
    filter_upwards [hJ,hπ.quasiMeasurePreserving.ae hK] with z h₁ h₂
    change (J (T.diagonal.shift 1 z) - K (π (T.diagonal.shift 1 z)))/2 = (J z - K (π z))/2
    change J (T.diagonal.shift 1 z) = J z at h₁
    change K (S.diagonal.shift 1 (π z)) = K (π z) at h₂
    rw [h₁,htπ,h₂]
  have hz : r.val =ᵐ[μ.prod μ] 0 := by
    apply ae_zero_of_rectangle_tests
    intro a b
    let P := cornerProjection 2 T
    obtain ⟨A,hA⟩ := hfactor a
    obtain ⟨D,hD⟩ := hfactor b
    have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
    have hs : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
    have hpair := invariant_product_tests_project T hE r hr a b
    calc
      _ = observationPairing (μ.prod μ) (a.tensor b) r := integral_congr_ae (ae_of_all _ fun z => by
        change r z * a z.1 * b z.2 = a z.1 * b z.2 * r z
        ring)
      _ = _ := hpair
      _ = ∫ z, r z * (A.tensor D) (π z) ∂μ.prod μ := by
        apply integral_congr_ae
        filter_upwards [hf.quasiMeasurePreserving.ae hA,hs.quasiMeasurePreserving.ae hD] with z h₁ h₂
        change P a z.1 * P b z.2 * r z = r z * (A (p z.1) * D (p z.2))
        change P a z.1 = A (p z.1) at h₁
        change P b z.2 = D (p z.2) at h₂
        rw [h₁,h₂,mul_comm]
      _ = 0 := integral_residual_pullback _ _ _ hπ J (A.tensor D)
  filter_upwards [hz] with z h
  change (J z - K (π z))/2 = 0 at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))

/-- The invariant field of an ergodic square descends to the square of the
system's own coded Kronecker factor. -/
theorem invariant_product_coded_kronecker (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (J : UnitObservation (X × X)) (hJ : J.val ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] J.val) :
    let p := T.factorCode (cornerFactor 2 T)
    ∃ K : UnitObservation (LawSignal × LawSignal), J.val =ᵐ[μ.prod μ] K.val ∘ Prod.map p p ∧
      K.val ∘ Prod.map (lawSignalShift 1) (lawSignalShift 1) =ᵐ[(μ.map p).prod (μ.map p)] K.val := by
  let p := T.factorCode (cornerFactor 2 T)
  let S := T.codedBase (cornerFactor_le 2 T) (cornerFactor_invariant 2 T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant 2 T)).mono (cornerFactor_le 2 T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  exact invariant_product_factors_through T S hE ⟨hp,rfl⟩ (T.factorCode_shift 1)
    (fun f => T.bounded_factorCode_version (cornerFactor_le 2 T) (cornerProjection 2 T f)
      f.measurable.stronglyMeasurable.integral_condExpKernel.measurable) J hJ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Every diagonal-invariant observation on the true cube descends to its
vertexwise image whenever the base carries the source projections of order d+1. -/
theorem invariant_cube_factors_through (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν) (d : ℕ)
    {p : X → Y} (hp : MeasurePreserving p μ ν) (ht : ∀ k : ℕ, ∀ x, p (T.shift k x) = S.shift k (p x))
    (hfactor : ∀ f : UnitObservation X, ∃ b : UnitObservation Y, (cornerProjection (d+1) T f).val =ᵐ[μ] b.val ∘ p)
    (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val) :
    ∃ K : UnitObservation (fullCubeCoordinates d S).cube.Space,
      J.val =ᵐ[(fullCubeCoordinates d T).cube.measure] K.val ∘ fullCubeFactorMap T S p d ∧
      K.val ∘ (fullCubeCoordinates d S).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d S).cube.measure] K.val := by
  let P := fullCubeCoordinates d T
  let Q := fullCubeCoordinates d S
  let π := fullCubeFactorMap T S p d
  let hπ := fullCubeFactorMap_preserves T S p hp ht d
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let K := J.conditionalOn P.cube.measure π
  let r := J.halfDiff (K.pullback π hπ.measurable)
  have htπ (z : P.cube.Space) : π (P.cube.diagonal.shift 1 z) = Q.cube.diagonal.shift 1 (π z) := fullCubeFactorMap_shift T S p ht d 1 z
  have hK := conditionalOn_invariant hπ (P.cube.diagonal.preserves 1) (Q.cube.diagonal.preserves 1) htπ J hJ
  refine ⟨K,?_,hK⟩
  have hr : r.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] r.val := by
    filter_upwards [hJ,hπ.quasiMeasurePreserving.ae hK] with z h₁ h₂
    change (J (P.cube.diagonal.shift 1 z)-K (π (P.cube.diagonal.shift 1 z)))/2 = (J z-K (π z))/2
    change J (P.cube.diagonal.shift 1 z) = J z at h₁
    change K (Q.cube.diagonal.shift 1 (π z)) = K (π z) at h₂
    rw [h₁,htπ,h₂]
  have hz : r.val =ᵐ[P.cube.measure] 0 := by
    apply determinesTests_cube T d P.cube.measure r
    intro F
    let B (v : CubeAddress d) := cornerProjection (d+1) T (F.vertex v)
    choose b hb using fun v => hfactor (F.vertex v)
    let f := (cubeTestFrom d B).read T
    let g := (cubeTestFrom d b).read S
    have he : f.val =ᵐ[P.cube.measure] g.val ∘ π := by
      filter_upwards [ae_all_iff.mpr (fun v => (cubeVertex_preserves T d v).quasiMeasurePreserving.ae (hb v))] with z h
      change (cubeTestFrom d B).read T z = (cubeTestFrom d b).read S (π z)
      simp only [CubeTest.read_eq_prod,cubeTestFrom_vertex]
      exact Finset.prod_congr rfl fun v _ => (h v).trans (congrArg (b v).val (fullCubeFactorMap_vertex T S p d v z).symm)
    calc
      _ = observationPairing P.cube.measure (F.read T) r :=
        integral_congr_ae (ae_of_all _ fun z => mul_comm (r z) (F.read T z))
      _ = observationPairing P.cube.measure f r := invariant_cube_tests_project T d r hr F
      _ = ∫ z, r z*g (π z) ∂P.cube.measure := integral_congr_ae (he.mono fun z h =>
        (mul_comm (f z) (r z)).trans (congrArg (r z * ·) h))
      _ = 0 := integral_residual_pullback P.cube.measure Q.cube.measure π hπ J g
  filter_upwards [hz] with z h
  change (J z-K (π z))/2 = 0 at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))

/-- In particular the coded copy of the source's own factor suffices. -/
theorem invariant_cube_coded_corner (T : StationaryIntAction X μ) (d : ℕ)
    (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val) :
    let p := T.factorCode (cornerFactor (d+1) T)
    let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
    let hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    ∃ K : UnitObservation (fullCubeCoordinates d S).cube.Space,
      J.val =ᵐ[(fullCubeCoordinates d T).cube.measure] K.val ∘ fullCubeFactorMap T S p d ∧
      K.val ∘ (fullCubeCoordinates d S).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates d S).cube.measure] K.val := by
  dsimp only
  let p := T.factorCode (cornerFactor (d+1) T)
  let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  exact invariant_cube_factors_through T S d ⟨hp,rfl⟩ (fun k => T.factorCode_shift k)
    (fun f => T.bounded_factorCode_version (cornerFactor_le _ T) (cornerProjection (d+1) T f)
      f.measurable.stronglyMeasurable.integral_condExpKernel.measurable) J hJ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function ContinuousLinearMap

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The bounded product-kernel operator, paired against separate tests on
the first and second coordinates of an ordinary independent square. -/
def productKernel (μ : Measure X) [IsProbabilityMeasure μ] (J : UnitObservation (X × X)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (pullComplex (measurePreserving_fst (μ := μ) (ν := μ))).adjoint.comp <|
    (J.complexMult (μ.prod μ)).comp (pullComplex (measurePreserving_snd (μ := μ) (ν := μ)))

theorem productKernel_test (J : UnitObservation (X × X)) (a b : UnitObservation X) :
    inner ℂ (a.toComplexL2 μ) (productKernel μ J (b.toComplexL2 μ)) =
      (observationPairing (μ.prod μ) (a.tensor b) J : ℂ) := by
  simp only [productKernel,ContinuousLinearMap.comp_apply,adjoint_inner_right,pullComplex_observation,
    UnitObservation.complexMult_observation,inner_complex_observations]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change a z.1 * (J z * b z.2) = (a z.1 * b z.2) * J z
    ring

theorem complexMap_eq_of_observation_tests (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (h : ∀ a b : UnitObservation X, inner ℂ (a.toComplexL2 μ) (A (b.toComplexL2 μ)) =
      inner ℂ (a.toComplexL2 μ) (B (b.toComplexL2 μ))) : A = B := by
  have hb (b : UnitObservation X) : A (b.toComplexL2 μ) = B (b.toComplexL2 μ) :=
    complex_eq_of_observation_tests _ _ (fun a => h a b)
  have ha (w : Lp ℂ 2 μ) : A.adjoint w = B.adjoint w := by
    apply complex_eq_of_observation_tests
    intro b
    rw [adjoint_inner_right,adjoint_inner_right,hb]
  ext v : 1
  apply complex_eq_of_observation_tests
  intro a
  rw [←A.adjoint_inner_left,←B.adjoint_inner_left,ha]

/-- The operator associated with an invariant kernel commutes with Koopman
on the full complex Hilbert space. -/
theorem productKernel_time (T : StationaryIntAction X μ) (J : UnitObservation (X × X)) (k : ℤ)
    (hJ : J.val ∘ T.diagonal.shift k =ᵐ[μ.prod μ] J.val) :
    (pullComplex (T.preserves k)).comp (productKernel μ J) =
      (productKernel μ J).comp (pullComplex (T.preserves k)) := by
  let O := pullComplex (measurePreserving_fst (μ := μ) (ν := μ))
  let B := pullComplex (measurePreserving_snd (μ := μ) (ν := μ))
  let S := pullComplex (T.diagonal.preserves k)
  let U := pullComplex (T.preserves k)
  let F := J.complexMult (μ.prod μ)
  have hO : U.comp O.adjoint = O.adjoint.comp S := by
    have hm := pullComplex_square (measurePreserving_fst (μ := μ) (ν := μ))
      (T.diagonal.preserves (-k)) (T.preserves (-k)) (fun _ => rfl)
    simpa only [adjoint_comp,T.pullComplex_adjoint,T.diagonal.pullComplex_adjoint,neg_neg] using
      (congrArg ContinuousLinearMap.adjoint hm).symm
  have hM : S.comp F = F.comp S := pullComplex_mult _ J J hJ
  have hB : S.comp B = B.comp U := pullComplex_square measurePreserving_snd _ _ (fun _ => rfl)
  ext v : 1
  change U (O.adjoint (F (B v))) = O.adjoint (F (B (U v)))
  exact (DFunLike.congr_fun hO _).trans (congrArg O.adjoint ((DFunLike.congr_fun hM _).trans
    (congrArg F (DFunLike.congr_fun hB v))))

variable [StandardBorelSpace X]

/-- Complex Hilbert-space projection to the first-order cube factor. -/
def kroneckerProjection (T : StationaryIntAction X μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  letI : Fact (cornerFactor 2 T ≤ mX) := ⟨cornerFactor_le 2 T⟩
  (lpMeas ℂ ℂ (cornerFactor 2 T) 2 μ).starProjection

theorem kroneckerProjection_observation (T : StationaryIntAction X μ) (a : UnitObservation X) :
    kroneckerProjection T (a.toComplexL2 μ) = (cornerProjection 2 T a).toComplexL2 μ := by
  let hm := cornerFactor_le 2 T
  have h := condExpL2_comp_continuousLinearMap ℝ ℂ hm Complex.ofRealCLM (a.toL2 μ)
  have hR := (boundedReal_memLp_two (μ := μ) a.measurable.aestronglyMeasurable a.unit).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  have he : ((condExpL2 ℝ ℝ hm (a.toL2 μ) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] (cornerProjection 2 T a).val :=
    hR.trans (condExp_ae_eq_integral_condExpKernel hm a.integrable)
  apply Lp.ext
  exact (h.trans (Complex.ofRealCLM.coeFn_compLp _)).trans
    ((he.fun_comp Complex.ofReal).trans ((cornerProjection 2 T a).coe_toComplexL2 μ).symm)

theorem kroneckerProjection_symmetric (T : StationaryIntAction X μ) (u v : Lp ℂ 2 μ) :
    inner ℂ u (kroneckerProjection T v) = inner ℂ (kroneckerProjection T u) v :=
  (inner_condExpL2_left_eq_right (𝕜 := ℂ) (cornerFactor_le 2 T)).symm

/-- Both sides of an invariant product kernel are supported on the
Kronecker factor, including for unbounded complex inputs. -/
theorem productKernel_kronecker (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (J : UnitObservation (X × X)) (hJ : J.val ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] J.val) :
    productKernel μ J = (kroneckerProjection T).comp ((productKernel μ J).comp (kroneckerProjection T)) := by
  apply complexMap_eq_of_observation_tests
  intro a b
  simp only [ContinuousLinearMap.comp_apply,kroneckerProjection_symmetric,kroneckerProjection_observation,productKernel_test]
  exact congrArg Complex.ofReal (invariant_product_tests_project T hE J hJ a b)

end

end OddLogChowla

end
