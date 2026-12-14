import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeBlockGeometry
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSmallCentralSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticAbelianExtension
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticCommutators

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- The correction incurred by the order of time and the displacement. -/
def correctedDisplacement (g : X → X) (ψ ρ : X → Circle) (x : X) : Circle :=
  ψ (T.shift 1 (g x)) * (ρ (g x) / ρ x)

theorem block_correctedDisplacement (n j : ℕ) (g : X → X) (ψ ρ : X → Circle)
    (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    let B := cubeBlockMap T n g j
    let D := (fullCubeCoordinates (n+j) T).cube.diagonal.shift 1
    let p := cubeBlockProjection T n j
    circleCubeMode T n ψ (p (D (B z))) * (circleCubeMode T (n+j) ρ (B z)/circleCubeMode T (n+j) ρ z) =
      circleCubeMode T n (correctedDisplacement T g ψ ρ) (p z) := by
  dsimp only
  rw [circleCubeMode_block_ratio]
  unfold circleCubeMode
  simp only [block_vertex_after_time,block_vertex_after_map]
  exact (map_mul (alternatingCubeHom n)
    (fun v => ψ (T.shift 1 (g (cubeVertex T n v (cubeBlockProjection T n j z)))))
    (fun v => ρ (g (cubeVertex T n v (cubeBlockProjection T n j z)))/ρ (cubeVertex T n v (cubeBlockProjection T n j z)))).symm

/-- The actual boundary identity on the chosen face, before descending to
its marginal. This keeps the same original transfer for all displacements. -/
theorem correctedDisplacement_block_boundary (n j : ℕ) {g c : X → X}
    (hc : g ∘ T.shift 1 =ᵐ[μ] c ∘ T.shift 1 ∘ g)
    (hB : MeasurePreserving (cubeBlockMap T n g j) (fullCubeCoordinates (n+j) T).cube.measure (fullCubeCoordinates (n+j) T).cube.measure)
    (ρ ψ : X → Circle)
    (F : (fullCubeCoordinates (n+j) T).cube.Space → Circle)
    (ht : ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure,
      F ((fullCubeCoordinates (n+j) T).cube.diagonal.shift 1 z) = circleCubeMode T (n+j) ρ z*F z)
    (hC : ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure,
      F (cubeBlockMap T n c j z) = circleCubeMode T n ψ (cubeBlockProjection T n j z)*F z) :
    let D := (fullCubeCoordinates (n+j) T).cube.diagonal
    let B := cubeBlockMap T n g j
    let p := cubeBlockProjection T n j
    ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure, F (B (D.shift 1 z))/F (D.shift 1 z) =
      circleCubeMode T n (correctedDisplacement T g ψ ρ) (p z) * (F (B z)/F z) := by
  let B := cubeBlockMap T n g j
  let D := (fullCubeCoordinates (n+j) T).cube.diagonal
  let p := cubeBlockProjection T n j
  let θ := correctedDisplacement T g ψ ρ
  dsimp only
  filter_upwards [cubeBlockMap_time_commutator T n j hc,((D.preserves 1).comp hB).quasiMeasurePreserving.ae hC,
    hB.quasiMeasurePreserving.ae ht,ht] with z hz h₁ h₂ h₃
  have e : B (D.shift 1 z) = cubeBlockMap T n c j (D.shift 1 (B z)) := hz
  change F (B (D.shift 1 z))/F (D.shift 1 z) = circleCubeMode T n θ (p z) * (F (B z)/F z)
  change F (cubeBlockMap T n c j (D.shift 1 (B z))) = circleCubeMode T n ψ (p (D.shift 1 (B z))) * F (D.shift 1 (B z)) at h₁
  change F (D.shift 1 (B z)) = circleCubeMode T (n+j) ρ (B z) * F (B z) at h₂
  change F (D.shift 1 z) = circleCubeMode T (n+j) ρ z * F z at h₃
  have hm : circleCubeMode T n ψ (p (D.shift 1 (B z))) * (circleCubeMode T (n+j) ρ (B z)/circleCubeMode T (n+j) ρ z) =
      circleCubeMode T n θ (p z) := block_correctedDisplacement T n j g ψ ρ z
  rw [e,h₁,h₂,h₃,←hm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

/-- The descent step used in HK 10.10. A lift of the commutator c,
where g T = c T g, gives an actual type-n transfer for the corrected
displacement. The cube carrying the original transfer can be nonergodic. -/
theorem correctedDisplacement_type (n j : ℕ) {g c : X → X} (hg : Measurable g)
    (hc : g ∘ T.shift 1 =ᵐ[μ] c ∘ T.shift 1 ∘ g)
    (hB : MeasurePreserving (cubeBlockMap T n g j) (fullCubeCoordinates (n+j) T).cube.measure (fullCubeCoordinates (n+j) T).cube.measure)
    (ρ ψ : X → Circle) (hρ : Measurable ρ) (hψ : Measurable ψ)
    (F : (fullCubeCoordinates (n+j) T).cube.Space → Circle) (hF : Measurable F)
    (ht : ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure,
      F ((fullCubeCoordinates (n+j) T).cube.diagonal.shift 1 z) = circleCubeMode T (n+j) ρ z*F z)
    (hC : ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure,
      F (cubeBlockMap T n c j z) = circleCubeMode T n ψ (cubeBlockProjection T n j z)*F z) :
    HasCubePhase T n (correctedDisplacement T g ψ ρ) := by
  let B := cubeBlockMap T n g j
  let D := (fullCubeCoordinates (n+j) T).cube.diagonal
  let p := cubeBlockProjection T n j
  let θ := correctedDisplacement T g ψ ρ
  have hθ : Measurable θ := ((hψ.comp (T.preserves 1).measurable).comp hg).mul ((hρ.comp hg).div hρ)
  apply invariantPhase_block_descends T n j (circleCubeMode T n θ) (circleCubeMode_measurable T n hθ)
  refine ⟨fun z => F (B z)/F z,(hF.comp hB.measurable).div hF,?_⟩
  exact correctedDisplacement_block_boundary T n j hc hB ρ ψ F ht hC

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Filter Set

noncomputable section

variable {X H : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace H]
  {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)

/-- A countable code of the invariant field, stationary at every signed time. -/
def invariantFieldCode := T.factorCode (MeasurableSpace.invariants (T.shift 1))

theorem invariantFieldCode_measurable : Measurable[MeasurableSpace.invariants (T.shift 1)] (invariantFieldCode T) := by
  apply T.measurable_factorCode
  intro k s hs
  rw [T.preimage_invariant k s hs]
  exact hs

theorem invariantFieldCode_shift (k : ℤ) (x : X) : invariantFieldCode T (T.shift k x) = invariantFieldCode T x := by
  let s := invariantFieldCode T ⁻¹' {invariantFieldCode T x}
  have he := T.preimage_invariant k s (invariantFieldCode_measurable T (measurableSet_singleton _))
  have hx : x ∈ T.shift k ⁻¹' s := by rw [he]; exact rfl
  exact hx

/-- On a product with a stationary parameter, the invariant field is generated,
modulo null sets, by that parameter and the invariants on the base. Conditional
laws of the base produce one jointly measurable representative. -/
theorem invariant_product_readout (ξ : Measure H) [IsProbabilityMeasure ξ] (f : UnitObservation (X × H))
    (hi : f.val ∘ Prod.map (T.shift 1) id =ᵐ[μ.prod ξ] f.val) :
    ∃ q : UnitObservation (LawSignal × H), ∀ᵐ z ∂μ.prod ξ, f z = q (invariantFieldCode T z.1,z.2) := by
  let p := invariantFieldCode T
  have hI := MeasurableSpace.invariants_le (T.shift 1)
  have hp : Measurable p := (invariantFieldCode_measurable T).mono hI le_rfl
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let κ := condDistrib (id : X → X) p μ
  let F (z : LawSignal × H) := ∫ x, f (x,z.2) ∂κ z.1
  have hm : Measurable (fun z : (LawSignal × H) × X => f (z.2,z.1.2)) :=
    f.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hF : Measurable F := (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)).measurable
  have hF1 (z : LawSignal × H) : |F z| ≤ 1 := by
    simpa only [F,Real.norm_eq_abs,show (κ z.1).real univ = 1 by simp [Measure.real],mul_one] using
      norm_integral_le_of_norm_le_const (μ := κ z.1) (f := fun x => f (x,z.2)) (ae_of_all _ fun x =>
        (Real.norm_eq_abs _).trans_le (f.unit _))
  refine ⟨⟨F,hF,hF1⟩,?_⟩
  have hprop : MeasurableSet {z : X × H | f (T.shift 1 z.1,z.2) = f z} :=
    measurableSet_eq_fun (f.measurable.comp ((T.preserves 1).measurable.prodMap measurable_id)) f.measurable
  have hsec := (Measure.ae_ae_comm (μ := μ) (ν := ξ) hprop).mp ((Measure.ae_prod_iff_ae_ae hprop).mp hi)
  have heq : MeasurableSet {z : X × H | f z = F (p z.1,z.2)} :=
    measurableSet_eq_fun f.measurable (hF.comp (hp.prodMap measurable_id))
  apply (Measure.ae_prod_iff_ae_ae heq).mpr
  apply (Measure.ae_ae_comm (μ := μ) (ν := ξ) heq).mpr
  filter_upwards [hsec] with h hfix
  let b := f.pullback (fun x : X => (x,h)) (measurable_id.prodMk measurable_const)
  have hbi : b.val ∘ T.shift 1 =ᵐ[μ] b.val := hfix
  obtain ⟨g,hg,he⟩ := measurable_invariant_version T b.measurable hbi
  obtain ⟨u,hu,heu⟩ := T.exists_factorCode_version hI hg.measurable
  let m := (inferInstance : MeasurableSpace LawSignal).comap p
  let : MeasurableSpace X := mX
  have hc : Measurable[m] p := Measurable.of_comap_le le_rfl
  have hbm : AEStronglyMeasurable[m] b.val μ :=
    (hu.comp hc).stronglyMeasurable.aestronglyMeasurable.congr (he.trans heu).symm
  have hcond := condExp_of_aestronglyMeasurable' hp.comap_le hbm b.integrable
  exact hcond.symm.trans (condExp_ae_eq_integral_condDistrib hp measurable_id.aemeasurable b.measurable.stronglyMeasurable b.integrable)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X}

/-- A unit-bounded real observation separating all points of a standard Borel
space. The normalization lets a single test detect equality of the codes. -/
theorem exists_injective_unitObservation (V : Type*) [MeasurableSpace V] [StandardBorelSpace V] :
    ∃ f : UnitObservation V, Injective f.val := by
  let e := embeddingReal V
  have he := measurableEmbedding_embeddingReal V
  let f (v : V) := Real.arctan (e v)/Real.pi
  have hm : Measurable f := (Real.continuous_arctan.measurable.comp he.measurable).div_const _
  have hu (v : V) : |f v| ≤ 1 := by
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ Real.pi_pos).mpr
      linarith [Real.neg_pi_div_two_lt_arctan (e v),Real.pi_pos]
    · apply (div_le_iff₀ Real.pi_pos).mpr
      linarith [Real.arctan_lt_pi_div_two (e v),Real.pi_pos]
  exact ⟨⟨f,hm,hu⟩,fun _ _ h => he.injective (Real.arctan_injective ((div_left_inj₀ Real.pi_ne_zero).mp h))⟩

/-- A transformation fixes the invariant field exactly when it fixes any
stationary Borel code generating that field modulo null sets. -/
theorem fix_invariants_iff_fix_code [StandardBorelSpace V] (T : StationaryIntAction X μ)
    {c : X → V} (hc : Measurable c) (hct : c ∘ T.shift 1 =ᵐ[μ] c)
    (hgen : ∀ f : UnitObservation X, f.val ∘ T.shift 1 =ᵐ[μ] f.val →
      ∃ b : UnitObservation V, f.val =ᵐ[μ] b.val ∘ c)
    {U : X → X} (hU : MeasurePreserving U μ μ) :
    (∀ f : UnitObservation X, f.val ∘ T.shift 1 =ᵐ[μ] f.val → f.val ∘ U =ᵐ[μ] f.val) ↔ c ∘ U =ᵐ[μ] c := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := exists_injective_unitObservation V
    have e := h (q.pullback c hc) (hct.fun_comp q.val)
    exact e.mono fun z hz => hq hz
  · intro hu f hf
    obtain ⟨b,hb⟩ := hgen f hf
    filter_upwards [hU.quasiMeasurePreserving.ae hb,hu,hb] with z hz hx hy
    exact hz.trans ((congrArg b.val hx).trans hy.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

theorem cubeBlockProjection_shift (n j : ℕ) (k : ℤ) (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    cubeBlockProjection T n j ((fullCubeCoordinates (n+j) T).cube.diagonal.shift k z) =
      (fullCubeCoordinates n T).cube.diagonal.shift k (cubeBlockProjection T n j z) := by
  apply cubeVertex_ext T n
  intro v
  rw [block_vertex_after_time,cubeVertex_shift]

/-- A constant eigenvalue drops out of the alternating product on every
positive-dimensional face. One scalar transfer works on all such faces. -/
theorem mode_quasi_difference (n : ℕ) (f h b : X → Circle) (c : Circle)
    (hθ : ∀ᵐ x ∂μ, f x / h x = c*(b (T.shift 1 x)/b x)) :
    ∀ᵐ z ∂(fullCubeCoordinates (n+1) T).cube.measure,
      circleCubeMode T (n+1) f z / circleCubeMode T (n+1) h z =
      circleCubeMode T (n+1) b ((fullCubeCoordinates (n+1) T).cube.diagonal.shift 1 z) / circleCubeMode T (n+1) b z := by
  let a := alternatingCubeHom (A := Circle) (n+1)
  have hc : a (fun _ => c) = 1 := by
    change alternatingCubeHom n (fun _ => c)/alternatingCubeHom n (fun _ => c) = 1
    exact div_self' _
  have he (v : CubeAddress (n+1)) := (cubeVertex_preserves T (n+1) v).quasiMeasurePreserving.ae hθ
  filter_upwards [ae_all_iff.mpr he] with z hz
  let V (v : CubeAddress (n+1)) := cubeVertex T (n+1) v z
  have hfun : (fun v => f (V v))/(fun v => h (V v)) =
      (fun _ => c)*((fun v => b (T.shift 1 (V v)))/(fun v => b (V v))) := funext (fun v => hz v)
  unfold circleCubeMode
  simp only [cubeVertex_shift]
  change a (fun v => f (V v))/a (fun v => h (V v)) = a (fun v => b (T.shift 1 (V v)))/a (fun v => b (V v))
  rw [←map_div,hfun,map_mul,hc,one_mul,map_div]

/-- The boundary identity before taking its quotient by constants. -/
def HasFaceDisplacementBoundary (n j : ℕ) (F : (fullCubeCoordinates (n+j) T).cube.Space → Circle)
    (g : X → X) (q : X → Circle) : Prop :=
  let B := cubeBlockMap T n g j
  let D := (fullCubeCoordinates (n+j) T).cube.diagonal
  ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure, F (B (D.shift 1 z))/F (D.shift 1 z) =
    circleCubeMode T n q (cubeBlockProjection T n j z)*(F (B z)/F z)

def pairFaceDefect (n j : ℕ) (F : (fullCubeCoordinates (n+j) T).cube.Space → Circle)
    (g h : X → X) (b : X → Circle) (z : (fullCubeCoordinates (n+j) T).cube.Space) : Circle :=
  (F (cubeBlockMap T n g j z)/F (cubeBlockMap T n h j z))/circleCubeMode T n b (cubeBlockProjection T n j z)

/-- The quasi-coboundary of two corrected displacements cancels the
time change of their actual face transfer ratio. -/
theorem pairFaceDefect_invariant (n j : ℕ) (F : (fullCubeCoordinates (n+1+j) T).cube.Space → Circle)
    (g h : X → X) (q r b : X → Circle) (c : Circle) (hg : HasFaceDisplacementBoundary T (n+1) j F g q)
    (hh : HasFaceDisplacementBoundary T (n+1) j F h r) (hθ : ∀ᵐ x ∂μ, q x/r x = c*(b (T.shift 1 x)/b x)) :
    let J := pairFaceDefect T (n+1) j F g h b
    J ∘ (fullCubeCoordinates (n+1+j) T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates (n+1+j) T).cube.measure] J := by
  let D := (fullCubeCoordinates (n+1+j) T).cube.diagonal.shift 1
  let t := (fullCubeCoordinates (n+1) T).cube.diagonal.shift 1
  let p := cubeBlockProjection T (n+1) j
  let G := cubeBlockMap T (n+1) g j
  let H := cubeBlockMap T (n+1) h j
  let M := circleCubeMode T (n+1)
  have he := (cubeBlockProjection_preserves T (n+1) j).quasiMeasurePreserving.ae (mode_quasi_difference T n q r b c hθ)
  filter_upwards [hg,hh,he] with z h₁ h₂ h₃
  change F (G (D z))/F (D z) = M q (p z)*(F (G z)/F z) at h₁
  change F (H (D z))/F (D z) = M r (p z)*(F (H z)/F z) at h₂
  change M q (p z)/M r (p z) = M b (t (p z))/M b (p z) at h₃
  have hr : F (G (D z))/F (H (D z)) = (M q (p z)/M r (p z))*(F (G z)/F (H z)) := by
    calc
      _ = (F (G (D z))/F (D z))/(F (H (D z))/F (D z)) := (div_div_div_cancel_right ..).symm
      _ = _ := by rw [h₁,h₂,mul_div_mul_comm,div_div_div_cancel_right]
  change (F (G (D z))/F (H (D z)))/M b (p (D z)) = (F (G z)/F (H z))/M b (p z)
  rw [hr,h₃,show p (D z) = t (p z) from cubeBlockProjection_shift T (n+1) j 1 z]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

theorem cubeBlockMap_compose (n j : ℕ) (g h : X → X) :
    cubeBlockMap T n (g ∘ h) j = cubeBlockMap T n g j ∘ cubeBlockMap T n h j := by
  induction j with
  | zero => exact vertexwiseCubeMap_comp T n (fun _ => g) (fun _ => h)
  | succ j ih => exact funext fun z => Prod.ext (congrFun ih z.1) rfl

theorem cubeBlockMap_identity (n j : ℕ) : cubeBlockMap T n id j = id := by
  induction j with
  | zero => exact vertexwiseCubeMap_id T n
  | succ j ih => exact funext fun z => Prod.ext (congrFun ih z.1) rfl

theorem cubeBlockMap_congr_ae (n j : ℕ) {g h : X → X} (he : g =ᵐ[μ] h) :
    cubeBlockMap T n g j =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure] cubeBlockMap T n h j := by
  induction j with
  | zero => exact vertexwiseCubeMap_congr_ae T n (fun _ => he)
  | succ j ih => exact ((cubeFstMeasure T (n+j)).quasiMeasurePreserving.ae ih).mono fun z hz => Prod.ext hz rfl

theorem cubeBlockMap_measurable (n j : ℕ) {g : X → X} (hg : Measurable g) : Measurable (cubeBlockMap T n g j) := by
  induction j with
  | zero => exact vertexwiseCubeMap_measurable T n _ (fun _ => hg)
  | succ _ ih => exact ih.prodMap measurable_id

theorem block_mode_after_map (n j : ℕ) (b : X → Circle) (g : X → X) (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    circleCubeMode T n b (cubeBlockProjection T n j (cubeBlockMap T n g j z)) =
      circleCubeMode T n (b ∘ g) (cubeBlockProjection T n j z) := by
  simp only [circleCubeMode,block_vertex_after_map,comp_apply]

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem PullsBackInvariants.measurable_target {V : Type*} [MeasurableSpace V] [StandardBorelSpace V]
    {u : X → X} (hu : PullsBackInvariants T u) (f : X → V) (hf : Measurable f)
    (ht : f ∘ T.shift 1 =ᵐ[μ] f) : (f ∘ u) ∘ T.shift 1 =ᵐ[μ] f ∘ u := by
  obtain ⟨b,hi⟩ := exists_injective_unitObservation V
  exact (hu (b.pullback f hf) (ht.fun_comp b.val)).mono fun _ hz => hi hz

/-- Transport a stationary pair defect by an inverse face. This produces
the genuine phase defect of the quotient displacement and the single
pointwise multiplier b after composition with that inverse. -/
theorem quotient_face_defect_invariant (n j : ℕ) (F : (fullCubeCoordinates (n+j) T).cube.Space → Circle) (hF : Measurable F)
    (g h v : X → X) (hg : Measurable g) (hh : Measurable h) (hv : h ∘ v =ᵐ[μ] id)
    (b : X → Circle) (hb : Measurable b)
    (hI : PullsBackInvariants (fullCubeCoordinates (n+j) T).cube.diagonal (cubeBlockMap T n v j))
    (hJ : let J := pairFaceDefect T n j F g h b
      J ∘ (fullCubeCoordinates (n+j) T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure] J) :
    let D := (fullCubeCoordinates (n+j) T).cube.diagonal
    let p := cubeBlockProjection T n j
    let K (z : (fullCubeCoordinates (n+j) T).cube.Space) :=
      (F (cubeBlockMap T n (g ∘ v) j z)/F z)/circleCubeMode T n (b ∘ v) (p z)
    K ∘ D.shift 1 =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure] K := by
  let D := (fullCubeCoordinates (n+j) T).cube.diagonal
  let B := fun l => cubeBlockMap T n l j
  let p := cubeBlockProjection T n j
  let J := pairFaceDefect T n j F g h b
  let K (z : (fullCubeCoordinates (n+j) T).cube.Space) := (F (B (g ∘ v) z)/F z)/circleCubeMode T n (b ∘ v) (p z)
  have hm : Measurable J := ((hF.comp (cubeBlockMap_measurable T n j hg)).div
    (hF.comp (cubeBlockMap_measurable T n j hh))).div ((circleCubeMode_measurable T n hb).comp (cubeBlockProjection_preserves T n j).measurable)
  have hc := cubeBlockMap_congr_ae T n j hv
  rw [cubeBlockMap_compose,cubeBlockMap_identity] at hc
  have he : J ∘ B v =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure] K := by
    filter_upwards [hc] with z hz
    change (F (B g (B v z))/F (B h (B v z)))/circleCubeMode T n b (p (B v z)) = _
    change B h (B v z) = z at hz
    rw [hz,block_mode_after_map]
    exact congrArg (fun y => (F y/F z)/circleCubeMode T n (b ∘ v) (p z))
      (congrFun (cubeBlockMap_compose T n j g v) z).symm
  exact ((D.preserves 1).quasiMeasurePreserving.ae_eq_comp he).symm.trans ((hI.measurable_target D J hm hJ).trans he)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

private def exchangePairAxes {X : Type*} [MeasurableSpace X] :
    ((X × X) × X × X) ≃ᵐ ((X × X) × X × X) where
  toFun := interchangePairs
  invFun := interchangePairs
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- Move the last free axis of a standard parallel block to the outer
square, keeping the order of all other axes. -/
def splitParallelCubeBlock (n : ℕ) : (j : ℕ) → (fullCubeCoordinates (n+1+j) T).cube.Space ≃ᵐ
    (fullCubeCoordinates (n+j+1) T).cube.Space
  | 0 => MeasurableEquiv.refl _
  | j+1 => ((splitParallelCubeBlock n j).prodCongr (splitParallelCubeBlock n j)).trans exchangePairAxes

theorem splitParallelCubeBlock_shift (n j : ℕ) (k : ℤ) (z : (fullCubeCoordinates (n+1+j) T).cube.Space) :
    splitParallelCubeBlock T n j ((fullCubeCoordinates (n+1+j) T).cube.diagonal.shift k z) =
    (fullCubeCoordinates (n+j+1) T).cube.diagonal.shift k (splitParallelCubeBlock T n j z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change interchangePairs (splitParallelCubeBlock T n j ((fullCubeCoordinates (n+1+j) T).cube.diagonal.shift k z.1),
      splitParallelCubeBlock T n j ((fullCubeCoordinates (n+1+j) T).cube.diagonal.shift k z.2)) = _
    rw [ih,ih]; rfl

theorem splitParallelCubeBlock_preserves (n j : ℕ) : MeasurePreserving (splitParallelCubeBlock T n j)
    (fullCubeCoordinates (n+1+j) T).cube.measure (fullCubeCoordinates (n+j+1) T).cube.measure := by
  induction j with
  | zero => exact MeasurePreserving.id _
  | succ j ih =>
    exact (outerCubeAxes_transpose_preserves T (n+j)).comp
      (relativeSquare_map_factor (fullCubeCoordinates (n+1+j) T).cube.diagonal
        (fullCubeCoordinates (n+j+1) T).cube.diagonal _ ih (fun k => splitParallelCubeBlock_shift T n j k))

theorem splitParallelCubeBlock_motion (n j : ℕ) (f : X → X) (z : (fullCubeCoordinates (n+1+j) T).cube.Space) :
    splitParallelCubeBlock T n j (cubeBlockMap T (n+1) f j z) =
      Prod.map (cubeBlockMap T n f j) (cubeBlockMap T n f j) (splitParallelCubeBlock T n j z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change interchangePairs (splitParallelCubeBlock T n j (cubeBlockMap T (n+1) f j z.1),splitParallelCubeBlock T n j z.2) = _
    rw [ih]; rfl

/-- Conjugating a map by a law and time isomorphism transports the
condition that it preserves the law and fixes all invariant events. -/
theorem fixing_invariants_under_conjugacy {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (S : StationaryIntAction Y ν) (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) (ht : ∀ k : ℕ, ∀ x, e (T.shift k x) = S.shift k (e x))
    {u : X → X} {v : Y → Y} (hu : Measurable u) (hv : Measurable v) (hc : ∀ x, e (u x) = v (e x)) :
    (MeasurePreserving u μ μ ∧ FixesInvariants T u) ↔ (MeasurePreserving v ν ν ∧ FixesInvariants S v) := by
  rw [←half_preserves_iff_fixes T hu,←half_preserves_iff_fixes S hv]
  let E := e.prodCongr e
  have hE : MeasurePreserving E (fullCubeCoordinates 1 T).cube.measure (fullCubeCoordinates 1 S).cube.measure :=
    relativeSquare_map_factor T S e he ht
  have h (x : X × X) : E (Prod.map u id x) = Prod.map v id (E x) := Prod.ext (hc x.1) rfl
  constructor
  · intro hU
    have eq : Prod.map v id = E ∘ Prod.map u id ∘ E.symm := funext fun z => by simpa only [comp_apply,E.apply_symm_apply] using (h (E.symm z)).symm
    rw [eq]; exact hE.comp (hU.comp (hE.symm E))
  · intro hV
    have eq : Prod.map u id = E.symm ∘ Prod.map v id ∘ E := funext fun z => E.eq_symm_apply.mpr (h z)
    rw [eq]; exact (hE.symm E).comp (hV.comp hE)

/-- HK 5.3 for successive standard faces of any dimension. The same
pair of inverse motions is used on the two faces. -/
theorem cubeBlock_normalizer_iff_parallel_fix (n j : ℕ) {u v : X → X}
    (hu : Measurable u) (hv : Measurable v) (huv : u ∘ v =ᵐ[μ] id) (hvu : v ∘ u =ᵐ[μ] id) :
    let P := (fullCubeCoordinates (n+j+1) T).cube
    let Q := (fullCubeCoordinates (n+1+j) T).cube
    let N (w : X → X) := MeasurePreserving (cubeBlockMap T n w (j+1)) P.measure P.measure ∧
      PullsBackInvariants P.diagonal (cubeBlockMap T n w (j+1))
    let I (w : X → X) := MeasurePreserving (cubeBlockMap T (n+1) w j) Q.measure Q.measure ∧
      FixesInvariants Q.diagonal (cubeBlockMap T (n+1) w j)
    (N u ∧ N v) ↔ (I u ∧ I v) := by
  let R := (fullCubeCoordinates (n+j) T).cube.diagonal
  let B (w : X → X) := cubeBlockMap T n w j
  have inv {w w' : X → X} (h : w ∘ w' =ᵐ[μ] id) : B w ∘ B w' =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure] id := by
    rw [←cubeBlockMap_compose,←cubeBlockMap_identity T n j]
    exact cubeBlockMap_congr_ae T n j h
  have h := face_normalizer_iff_parallel_fix R (cubeBlockMap_measurable T n j hu) (cubeBlockMap_measurable T n j hv) (inv huv) (inv hvu)
  have htransport (w : X → X) (hw : Measurable w) := fixing_invariants_under_conjugacy
    (fullCubeCoordinates (n+1+j) T).cube.diagonal (fullCubeCoordinates (n+j+1) T).cube.diagonal
    (splitParallelCubeBlock T n j) (splitParallelCubeBlock_preserves T n j) (fun k => splitParallelCubeBlock_shift T n j k)
    (cubeBlockMap_measurable T (n+1) j hw) ((cubeBlockMap_measurable T n j hw).prodMap (cubeBlockMap_measurable T n j hw))
    (splitParallelCubeBlock_motion T n j w)
  exact h.trans (and_congr (htransport u hu).symm (htransport v hv).symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

noncomputable section

/-- An axis in a cube of dimension d+1. The step moves past the outer axis. -/
inductive MarkedCubeAxis : ℕ → Type where
  | outer {d : ℕ} : MarkedCubeAxis d
  | inner {d : ℕ} (a : MarkedCubeAxis d) : MarkedCubeAxis (d+1)

/-- Copy a tuple to both endpoints of every edge in the marked direction. -/
def duplicateCubeAxis {V : Type*} : {d : ℕ} → MarkedCubeAxis d →
    (CubeAddress d → V) → CubeAddress (d+1) → V
  | _,.outer,f,w => f w.2
  | _+1,.inner a,f,(b,w) => duplicateCubeAxis a (fun v => f (b,v)) w

theorem duplicateCubeAxis_map {V W : Type*} (g : V → W) {d : ℕ} (a : MarkedCubeAxis d)
    (f : CubeAddress d → V) (w : CubeAddress (d+1)) :
    g (duplicateCubeAxis a f w) = duplicateCubeAxis a (g ∘ f) w := by
  induction a with
  | outer => rfl
  | inner a ih => exact ih (fun v => f (w.1,v)) w.2

theorem duplicateCubeAxis_const {V : Type*} {d : ℕ} (a : MarkedCubeAxis d) (g : V) (w : CubeAddress (d+1)) :
    duplicateCubeAxis a (fun _ => g) w = g := by
  induction a with
  | outer => rfl
  | inner a ih => exact ih w.2

variable {G : Type*} [CommGroup G]

private def leftCubeTuple (d : ℕ) : (CubeAddress d → G) →* (CubeAddress (d+1) → G) where
  toFun f w := if w.1 then 1 else f w.2
  map_one' := funext fun ⟨b,_⟩ => by cases b <;> rfl
  map_mul' f g := funext fun ⟨b,_⟩ => by
    cases b with
    | false => rfl
    | true => exact (one_mul (1:G)).symm

private theorem leftCubeTuple_duplicate {d : ℕ} (a : MarkedCubeAxis d) (f : CubeAddress d → G) :
    leftCubeTuple (d+1) (duplicateCubeAxis a f) = duplicateCubeAxis (.inner a) (leftCubeTuple d f) := by
  funext w
  rcases w with ⟨b,w⟩
  cases b with
  | false => rfl
  | true => exact (duplicateCubeAxis_const a (1:G) w).symm

/-- Directionwise edge translations generate the whole kernel of the
alternating product. Recursively divide the two halves and eliminate
the difference in the first half. This is an algebraic generation result. -/
theorem parity_kernel_le_of_cube_axes (d : ℕ) (K : Subgroup (CubeAddress (d+1) → G))
    (hK : ∀ (a : MarkedCubeAxis d) (f : CubeAddress d → G), duplicateCubeAxis a f ∈ K) :
    (alternatingCubeHom (A := G) (d+1)).ker ≤ K := by
  induction d with
  | zero =>
    intro h hh
    have he : h (false,()) = h (true,()) := div_eq_one.mp hh
    have eq : h = duplicateCubeAxis (.outer (d := 0)) (fun v => h (true,v)) := by
      funext ⟨b,v⟩
      cases v
      cases b <;> first | exact he | rfl
    rw [eq]; exact hK _ _
  | succ d ih =>
    intro h hh
    let f (v : CubeAddress (d+1)) := h (false,v)
    let g (v : CubeAddress (d+1)) := h (true,v)
    have hfg : f/g ∈ (alternatingCubeHom (A := G) (d+1)).ker := by
      change alternatingCubeHom (d+1) (f/g) = 1
      rw [map_div]
      exact hh
    have hleft := ih (K.comap (leftCubeTuple (d+1))) (fun a u => by
      change leftCubeTuple (d+1) (duplicateCubeAxis a u) ∈ K
      rw [leftCubeTuple_duplicate]; exact hK _ _) hfg
    have eq : h = leftCubeTuple (d+1) (f/g)*duplicateCubeAxis .outer g := by
      funext ⟨b,v⟩
      cases b with
      | false => exact (div_mul_cancel (f v) (g v)).symm
      | true => exact (one_mul (g v)).symm
    rw [eq]; exact K.mul_mem hleft (hK _ _)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private def squareTranspose {V : Type*} [MeasurableSpace V] : ((V × V) × V × V) ≃ᵐ ((V × V) × V × V) where
  toFun := interchangePairs
  invFun := interchangePairs
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- Move a marked axis of a true cube to the outer relative-square pair. -/
def bringCubeAxisToFront (T : StationaryIntAction X μ) : {d : ℕ} → MarkedCubeAxis d →
    (fullCubeCoordinates (d+1) T).cube.Space ≃ᵐ (fullCubeCoordinates (d+1) T).cube.Space
  | _,.outer => MeasurableEquiv.refl _
  | _+1,.inner a => ((bringCubeAxisToFront T a).prodCongr (bringCubeAxisToFront T a)).trans squareTranspose

theorem bringCubeAxisToFront_shift (T : StationaryIntAction X μ) {d : ℕ} (a : MarkedCubeAxis d) (k : ℤ)
    (z : (fullCubeCoordinates (d+1) T).cube.Space) :
    bringCubeAxisToFront T a ((fullCubeCoordinates (d+1) T).cube.diagonal.shift k z) =
      (fullCubeCoordinates (d+1) T).cube.diagonal.shift k (bringCubeAxisToFront T a z) := by
  induction a with
  | outer => rfl
  | @inner j a ih =>
    change interchangePairs (bringCubeAxisToFront T a ((fullCubeCoordinates (j+1) T).cube.diagonal.shift k z.1),
      bringCubeAxisToFront T a ((fullCubeCoordinates (j+1) T).cube.diagonal.shift k z.2)) = _
    rw [ih,ih]; rfl

/-- Coordinate permutations of this form preserve the actual cube measure
even if its diagonal action is nonergodic. -/
theorem bringCubeAxisToFront_preserves (T : StationaryIntAction X μ) {d : ℕ} (a : MarkedCubeAxis d) :
    MeasurePreserving (bringCubeAxisToFront T a) (fullCubeCoordinates (d+1) T).cube.measure (fullCubeCoordinates (d+1) T).cube.measure := by
  induction a with
  | outer => exact MeasurePreserving.id _
  | @inner j a ih =>
    let S := (fullCubeCoordinates (j+1) T).cube.diagonal
    have h := relativeSquare_map_factor S S (bringCubeAxisToFront T a) ih (fun k => bringCubeAxisToFront_shift T a k)
    exact (outerCubeAxes_transpose_preserves T j).comp h

theorem bringCubeAxis_duplicate (T : StationaryIntAction X μ) {d : ℕ} (a : MarkedCubeAxis d)
    (f : CubeAddress d → X → X) (z : (fullCubeCoordinates (d+1) T).cube.Space) :
    bringCubeAxisToFront T a (vertexwiseCubeMap T (d+1) (duplicateCubeAxis a f) z) =
      Prod.map (vertexwiseCubeMap T d f) (vertexwiseCubeMap T d f) (bringCubeAxisToFront T a z) := by
  induction a with
  | outer => rfl
  | @inner j a ih =>
    change interchangePairs (bringCubeAxisToFront T a (vertexwiseCubeMap T (j+1) (duplicateCubeAxis a (fun v => f (false,v))) z.1),
      bringCubeAxisToFront T a (vertexwiseCubeMap T (j+1) (duplicateCubeAxis a (fun v => f (true,v))) z.2)) = _
    rw [ih,ih]; rfl

/-- Duplicating a time-commuting, measure-preserving vertex tuple along
any chosen direction preserves the next cube. -/
theorem duplicate_axis_preserves_next_cube (T : StationaryIntAction X μ) {d : ℕ} (a : MarkedCubeAxis d)
    (f : CubeAddress d → X → X) (hf : MeasurePreserving (vertexwiseCubeMap T d f)
      (fullCubeCoordinates d T).cube.measure (fullCubeCoordinates d T).cube.measure)
    (ht : ∀ k : ℕ, ∀ x, vertexwiseCubeMap T d f ((fullCubeCoordinates d T).cube.diagonal.shift k x) =
      (fullCubeCoordinates d T).cube.diagonal.shift k (vertexwiseCubeMap T d f x)) :
    MeasurePreserving (vertexwiseCubeMap T (d+1) (duplicateCubeAxis a f))
      (fullCubeCoordinates (d+1) T).cube.measure (fullCubeCoordinates (d+1) T).cube.measure := by
  let e := bringCubeAxisToFront T a
  let F := vertexwiseCubeMap T d f
  have he := bringCubeAxisToFront_preserves T a
  have hD := relativeSquare_map_factor (fullCubeCoordinates d T).cube.diagonal (fullCubeCoordinates d T).cube.diagonal F hf ht
  have eq : vertexwiseCubeMap T (d+1) (duplicateCubeAxis a f) = e.symm ∘ Prod.map F F ∘ e :=
    funext fun z => (e.eq_symm_apply).mpr (bringCubeAxis_duplicate T a f z)
  rw [eq]
  exact (he.symm e).comp (hD.comp he)

end

end OddLogChowla

end
