import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStrictFactorCocycles
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDyadicEntropy
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofIntegrableCorner
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Dynamics.Ergodic.Function
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactUnitaryCharacters
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance

section

namespace OddLogChowla

open Set Matrix TopologicalSpace

noncomputable section

variable {n : ℕ}

/-- The topology on finite complex matrices is the finite product topology. -/
theorem finiteMatrix_secondCountable (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

theorem unitary_entry_norm_le (A : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) : ‖A.val i j‖ ≤ 1 := by
  have he := congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D j j) A.property.1
  change (A.val.conjTranspose*A.val) j j = (1 : Matrix (Fin n) (Fin n) ℂ) j j at he
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at he
  have hsum : ∑ q, ‖A.val q j‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply,Complex.ofReal_one] using he
  have hle : ‖A.val i j‖^2 ≤ ∑ q, ‖A.val q j‖^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖A.val k j‖) (Finset.mem_univ i)
  rw [hsum] at hle
  nlinarith [norm_nonneg (A.val i j)]

/-- Closedness and the column-norm bound give compactness in the product
topology, including the zero-dimensional case. -/
theorem finiteUnitary_compact (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  apply isCompact_iff_compactSpace.mp
  let D := Metric.closedBall (0:ℂ) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  let S : Set (Matrix (Fin n) (Fin n) ℂ) := Set.univ.pi (fun _ => Set.univ.pi (fun _ => D))
  have hS : IsCompact S :=
    isCompact_univ_pi fun (_ : Fin n) => isCompact_univ_pi fun (_ : Fin n) => hD
  apply hS.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin n) (Fin n) ℂ))
  intro A hA i _ j _
  exact mem_closedBall_zero_iff.mpr (unitary_entry_norm_le ⟨A,hA⟩ i j)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} {n : ℕ}
  (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)

/-- The column of frame observables, using their measurable L² representatives. -/
def FiniteFactorFrame.coordinates (x : X) : Fin n → ℂ := fun i => B.vector i x

theorem FiniteFactorFrame.measurable_coordinates : Measurable B.coordinates :=
  Measurable.of_eval fun i => (Lp.stronglyMeasurable (B.vector i)).measurable

variable [IsProbabilityMeasure μ] [StandardBorelSpace X]
  (hT : ∀ k, @Measurable X X m m (T.shift k))
  (hM : ∀ (k : ℤ) (x : Lp ℂ 2 μ), x ∈ M → pullComplex (T.preserves k) x ∈ M)

include hM in
theorem FiniteFactorFrame.timeMatrix_coordinates (k : ℤ) :
    ∀ᵐ x ∂μ, B.coordinates (T.shift k x) = (B.timeMatrix T k x).mulVec (B.coordinates x) := by
  have he (i : Fin n) : ∀ᵐ x ∂μ, B.vector i (T.shift k x) = ∑ j, B.timeMatrix T k x i j * B.vector j x :=
    (pullComplex_apply (T.preserves k) (B.vector i)).symm.trans
      (finite_frame_expansion hm B.vector B.support B.unit B.orthogonal (B.spans.le (hM k _ (B.mem i))))
  exact (ae_all_iff.mpr he).mono fun _ hx => funext hx

include hT hM in
theorem FiniteFactorFrame.unitaryMatrix_coordinates (k : ℤ) :
    ∀ᵐ x ∂μ, B.coordinates (T.shift k x) = (B.unitaryMatrix T k x).val.mulVec (B.coordinates x) := by
  filter_upwards [B.timeMatrix_coordinates T hM k,B.timeMatrix_coordinates T hM 0,
    B.timeMatrix_zero T,B.unitaryMatrix_ae T hT hM k] with x hk hz hD hU
  rw [T.shift_zero,hD] at hz
  rw [hk,hU,paddedMatrix,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,←hz,sub_self,add_zero]

include hT hM in
/-- A finite invariant module gives an actual measurable U(n)-valued cocycle
on its lower field with the strict group law, acting on its generating tuple. -/
theorem FiniteFactorFrame.exists_unitary_coordinates :
    ∃ C : StrictFactorCocycle T m (Matrix.unitaryGroup (Fin n) ℂ),
      ∀ k, ∀ᵐ x ∂μ, B.coordinates (T.shift k x) = (C.val k x).val.mulVec (B.coordinates x) := by
  let : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := finiteMatrix_secondCountable n
  let : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨C,hC⟩ := exists_strict_factorCocycle T hT (B.unitaryMatrix T) (B.measurable_unitaryMatrix T)
    (B.unitaryMatrix_cocycle T hT hM)
  refine ⟨C,fun k => ?_⟩
  filter_upwards [hC k,B.unitaryMatrix_coordinates T hT hM k] with x hx hy
  rwa [hx]

theorem CubeCoordinates.cut_unitary_coordinates (P : CubeCoordinates T) (J : UnitObservation P.cube.Space)
    (hJ : ∀ k : ℤ, J.val ∘ P.cube.diagonal.shift k =ᵐ[P.cube.measure] J.val) {t : ℝ} (ht : 0 < t) :
    let B := P.cutFrame J ht
    ∃ C : StrictFactorCocycle T (recoverableField P.cube.measure P.cube.origin P.puncture)
      (Matrix.unitaryGroup (Fin ⌊t⁻¹⌋₊) ℂ),
      ∀ k, ∀ᵐ x ∂μ, B.coordinates (T.shift k x) = (C.val k x).val.mulVec (B.coordinates x) :=
  (P.cutFrame J ht).exists_unitary_coordinates T P.shift_measurable_recoverable
    (fun k _ hx => P.kernelCut_time J hJ t k hx)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable parameter from the lower field has the same value at a
conditional draw and at the conditioning point. -/
theorem condExpKernel_parameter_trim {G : Type*} [MeasurableSpace G] [MeasurableEq G]
    (hm : m ≤ mX) {a : X → G} (ha : Measurable[m] a) :
    ∀ᵐ x ∂μ.trim hm, ∀ᵐ y ∂condExpKernel μ m x, a y = a x := by
  let p (z : X × X) := a z.2 = a z.1
  have hp : MeasurableSet[m.prod mX] {z | p z} :=
    measurableSet_eq_fun ((ha.mono hm le_rfl).comp (@measurable_snd X X m mX))
      (ha.comp (@measurable_fst X X m mX))
  apply Measure.ae_ae_of_ae_compProd (p := p)
  rw [compProd_trim_condExpKernel hm]
  have hdiag : @Measurable X (X × X) mX (m.prod mX) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  exact (@ae_map_iff X (X × X) mX (m.prod mX) μ Function.diag
    (@Measurable.aemeasurable X (X × X) mX (m.prod mX) Function.diag μ hdiag) p hp).mpr
    (ae_of_all _ (fun _ => rfl))

theorem condExpKernel_parameter {G : Type*} [MeasurableSpace G] [MeasurableEq G]
    (hm : m ≤ mX) {a : X → G} (ha : Measurable[m] a) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, a y = a x :=
  ae_of_ae_trim hm (condExpKernel_parameter_trim hm ha)

/-- The pushforward of the genuine conditional law along an observation
satisfies the skew action on measures when the observations intertwine a.e. -/
theorem StationaryIntAction.conditionalLaw_shift {G V : Type*}
    [MeasurableSpace G] [MeasurableEq G] [MeasurableSpace V]
    (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    {u : X → V} (hu : Measurable u) (act : G → V → V) (hact : ∀ g, Measurable (act g))
    {a : ℤ → X → G} (ha : ∀ k, Measurable[m] (a k))
    (he : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) = act (a k x) (u x)) (k : ℤ) :
    ∀ᵐ x ∂μ, (condExpKernel μ m (T.shift k x)).map u =
      ((condExpKernel μ m x).map u).map (act (a k x)) := by
  have hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, u (T.shift k y) = act (a k y) (u y) := by
    apply ae_of_ae_trim hm
    apply Measure.ae_ae_of_ae_comp
    rw [condExpKernel_comp_trim hm]
    exact he k
  filter_upwards [T.condExpKernel_shift hm hT k,hd,condExpKernel_parameter hm (ha k)] with x hs hx hc
  rw [hs,Measure.map_map hu (T.preserves k).measurable,Measure.map_map (hact _) hu]
  apply Measure.map_congr
  filter_upwards [hx,hc] with y hy hcy
  exact hy.trans (congrArg (fun g => act g (u y)) hcy)

/-- The joint measure with original base and finite observation is precisely
the disintegration by the coordinate pushforwards of the conditional law. -/
theorem coordinateLaw_disintegration {V : Type*} [mV : MeasurableSpace V] (hm : m ≤ mX)
    {u : X → V} (hu : Measurable u) :
    (μ.trim hm) ⊗ₘ (condExpKernel μ m).map u =
      @Measure.map X (X × V) mX (m.prod mV) (fun x => (x,u x)) μ := by
  rw [Measure.compProd_map hu,compProd_trim_condExpKernel hm]
  have hf : @Measurable (X × X) (X × V) (m.prod mX) (m.prod mV) (Prod.map id u) :=
    (@measurable_id X m).prodMap hu
  have hg : @Measurable X (X × X) mX (m.prod mX) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  exact @Measure.map_map X (X × X) (X × V) mX (m.prod mX) (m.prod mV) μ _ _ hf hg

/-- Each actual invariant finite frame gives equivariant probability laws on
its finite coordinate space, with the strict U(n) cocycle acting on those laws. -/
theorem FiniteFactorFrame.exists_unitary_coordinateLaws {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    {n : ℕ} (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    ∃ C : StrictFactorCocycle T m (Matrix.unitaryGroup (Fin n) ℂ),
      (∀ k, ∀ᵐ x ∂μ, B.coordinates (T.shift k x) = (C.val k x).val.mulVec (B.coordinates x)) ∧
      ∀ k, ∀ᵐ x ∂μ, (condExpKernel μ m (T.shift k x)).map B.coordinates =
        ((condExpKernel μ m x).map B.coordinates).map (C.val k x).val.mulVec := by
  let : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := finiteMatrix_secondCountable n
  let : SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨C,hC⟩ := B.exists_unitary_coordinates T hT hM
  refine ⟨C,hC,T.conditionalLaw_shift hm hT B.measurable_coordinates (fun g : Matrix.unitaryGroup (Fin n) ℂ => g.val.mulVec) ?_ C.measurable hC⟩
  intro g
  apply Measurable.of_eval
  intro i
  change Measurable (fun w : Fin n → ℂ => ∑ j, g.val i j * w j)
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply (X := fun _ : Fin n => ℂ) j)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X V : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] {μ : Measure X} [IsProbabilityMeasure μ]

omit [Nonempty V] in
/-- Two conditionally independent copies have the same value of every
measurable standard Borel observable of the conditioning field. -/
theorem relativeSquare_shared_observable (hm : m ≤ mX) {a : X → V} (ha : Measurable[m] a) :
    ∀ᵐ z ∂relativeSquare μ hm, a z.1 = a z.2 := by
  have ha' := ha.mono hm le_rfl
  apply Measure.ae_comp_of_ae_ae (measurableSet_eq_fun (ha'.comp measurable_fst) (ha'.comp measurable_snd))
  filter_upwards [condExpKernel_parameter_trim (μ := μ) hm ha] with x hx
  let κ := condExpKernel μ m x
  rw [Kernel.prod_apply]
  change ∀ᵐ z ∂κ.prod κ, a z.1 = a z.2
  filter_upwards [(measurePreserving_fst (μ := κ) (ν := κ)).quasiMeasurePreserving.ae hx,
    (measurePreserving_snd (μ := κ) (ν := κ)).quasiMeasurePreserving.ae hx] with z h₁ h₂
  exact h₁.trans h₂.symm

/-- A standard Borel observable invariant modulo null sets agrees at the
two coordinates of the square over the invariant field. -/
theorem relativeSquare_shared_invariant (T : StationaryIntAction X μ) {a : X → V} (ha : Measurable a)
    (hinv : a ∘ T.shift 1 =ᵐ[μ] a) :
    ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)), a z.1 = a z.2 := by
  let I := MeasurableSpace.invariants (T.shift 1)
  let : MeasurableSpace X := mX
  have hI := MeasurableSpace.invariants_le (T.shift 1)
  let e := embeddingReal V
  have he := measurableEmbedding_embeddingReal V
  obtain ⟨g,hg,hg'⟩ := measurable_invariant_version T (he.measurable.comp ha) (hinv.fun_comp e)
  obtain ⟨r,hr,hleft⟩ := he.exists_measurable_extend (measurable_id : Measurable (id : V → V)) (fun _ => inferInstance)
  have hversion : a =ᵐ[μ] r ∘ g := hg'.mono fun x h => (congrFun hleft (a x)).symm.trans (congrArg r h)
  let ρ := relativeSquare μ hI
  have hfst : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst,relativeSquare_map_fst μ hI⟩
  have hsnd : MeasurePreserving Prod.snd ρ μ := ⟨measurable_snd,relativeSquare_map_snd μ hI⟩
  filter_upwards [hfst.quasiMeasurePreserving.ae hversion,hsnd.quasiMeasurePreserving.ae hversion,
    relativeSquare_shared_observable (μ := μ) hI (hr.comp hg.measurable)] with z h₁ h₂ h₃
  exact h₁.trans (h₃.trans h₂.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Metric

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- On an ergodic probability system every nonzero complex eigenfunction
has constant positive modulus and a measurable circle-valued phase with the
same eigenvalue. The statement uses a fixed everywhere measurable phase. -/
theorem ergodic_eigenfunction_phase {T : X → X} (hT : Ergodic T μ) (f : X → ℂ) (hf : Measurable f)
    (hn : ¬ f =ᵐ[μ] 0) (a : Circle) (he : ∀ᵐ x ∂μ, f (T x) = (a : ℂ) * f x) :
    ∃ (r : ℝ) (u : X → Circle), 0 < r ∧ Measurable u ∧
      (∀ᵐ x ∂μ, f x = (r : ℂ) * (u x : ℂ)) ∧ ∀ᵐ x ∂μ, u (T x) = a * u x := by
  have hm : Measurable (fun x => ‖f x‖) := hf.norm
  have ht : (fun x => ‖f x‖) ∘ T =ᵐ[μ] fun x => ‖f x‖ := he.mono fun x hx => by simp [comp_apply,hx]
  obtain ⟨r,hr⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hm.nullMeasurable ht
  obtain ⟨x,hx⟩ := hr.exists
  have hpos : 0 < r := by
    change ‖f x‖ = r at hx
    refine lt_of_le_of_ne (hx ▸ norm_nonneg _) ?_
    rintro rfl
    exact hn (hr.mono fun y hy => norm_eq_zero.mp hy)
  let u (x : X) := Circle.exp (Complex.arg (f x))
  have hu : Measurable u := Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp hf)
  have hfac : ∀ᵐ x ∂μ, f x = (r : ℂ) * (u x : ℂ) := hr.mono fun y hy => by
    change ‖f y‖ = r at hy
    simpa only [u,Circle.coe_exp,←hy] using (Complex.norm_mul_exp_arg_mul_I (f y)).symm
  refine ⟨r,u,hpos,hu,hfac,?_⟩
  filter_upwards [hT.toMeasurePreserving.quasiMeasurePreserving.ae hfac,hfac,he] with y h₁ h₂ h₃
  apply Circle.ext
  apply mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hpos.ne')
  rw [←h₁,h₃,h₂,Circle.coe_mul]
  ring

/-- Converts an actual nonzero L² eigenspace vector into a circle eigenphase. -/
theorem koopman_eigenvector_phase (T : StationaryIntAction X μ) (hT : Ergodic (T.shift 1) μ)
    (v : Lp ℂ 2 μ) (hv : v ≠ 0) (c : ℂ) (he : pullComplex (T.preserves 1) v = c • v) :
    ∃ (a : Circle) (r : ℝ) (u : X → Circle), (a : ℂ) = c ∧ 0 < r ∧ Measurable u ∧
      (∀ᵐ x ∂μ, v x = (r : ℂ) * (u x : ℂ)) ∧ ∀ᵐ x ∂μ, u (T.shift 1 x) = a * u x := by
  have hn : ‖c‖ = 1 := by
    have hn := congrArg norm he
    have hi : ‖pullComplex (T.preserves 1) v‖ = ‖v‖ :=
      (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (T.preserves 1)).norm_map _
    rw [hi,norm_smul] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (by simpa using hn.symm : ‖c‖ * ‖v‖ = 1 * ‖v‖)
  let a : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hn⟩
  have hnot : ¬ (v : X → ℂ) =ᵐ[μ] 0 := fun h => hv (Lp.ext (h.trans (Lp.coeFn_zero ℂ 2 μ).symm))
  have hh := pullComplex_apply (T.preserves 1) v
  rw [he] at hh
  obtain ⟨r,u,hr,hu,hv',heu⟩ := ergodic_eigenfunction_phase hT v (Lp.stronglyMeasurable v).measurable hnot a
    (hh.symm.trans (Lp.coeFn_smul c v))
  exact ⟨a,r,u,rfl,hr,hu,hv',heu⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Set Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A phase eigenfunction is recoverable at the root of the parallelogram:
the phase ratio across its first row agrees with that across its second
row. This identity holds even for a nonergodic system. -/
theorem measurable_phase_corner_two (T : StationaryIntAction X μ) {u : X → Circle} (hu : Measurable u)
    (a : Circle) (he : ∀ᵐ x ∂μ, u (T.shift 1 x) = a * u x) : Measurable[cornerFactor 2 T] u := by
  let S := T.cubeStep
  let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  let q (z : X × X) := u z.1 / u z.2
  have hq : Measurable q := (hu.comp measurable_fst).div (hu.comp measurable_snd)
  have hf : MeasurePreserving Prod.fst γ μ := ⟨measurable_fst,relativeSquare_map_fst μ _⟩
  have hs : MeasurePreserving Prod.snd γ μ := ⟨measurable_snd,relativeSquare_map_snd μ _⟩
  have hi : q ∘ S.shift 1 =ᵐ[γ] q := by
    filter_upwards [hf.quasiMeasurePreserving.ae he,hs.quasiMeasurePreserving.ae he] with z h₁ h₂
    change u (T.shift 1 z.1) / u (T.shift 1 z.2) = u z.1 / u z.2
    rw [h₁,h₂,mul_div_mul_left_eq_div]
  have h := relativeSquare_shared_invariant S hq hi
  let Q := fullCubeCoordinates 2 T
  let readout (z : Q.Other) := (u z.2.1 / u z.2.2) * u z.1.2
  have hm : Measurable readout := ((hu.comp (measurable_fst.comp measurable_snd)).div
    (hu.comp (measurable_snd.comp measurable_snd))).mul (hu.comp (measurable_snd.comp measurable_fst))
  intro s hset
  refine ⟨hu hset,readout ⁻¹' s,hm hset,?_⟩
  filter_upwards [h] with z hz
  change u z.1.1 ∈ s ↔ (u z.2.1 / u z.2.2) * u z.1.2 ∈ s
  exact Iff.of_eq (congrArg (fun v => v ∈ s) (div_eq_iff_eq_mul.mp hz))

/-- The first-order recoverable factor of an ergodic system is exactly
the closed complex span of its Koopman eigenfunctions. -/
theorem kronecker_corner_eq_eigenSpan (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    lpMeas ℂ ℂ (cornerFactor 2 T) 2 μ = koopmanEigenSpan T := by
  refine le_antisymm (kronecker_corner_le_eigenSpan T hE) ?_
  apply Submodule.topologicalClosure_minimal _ _ (isClosed_aestronglyMeasurable (cornerFactor_le 2 T))
  apply iSup_le
  intro c v hv
  by_cases hz : v = 0
  · rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨a,r,u,_,_,hu,hv',heu⟩ := koopman_eigenvector_phase T hE v hz c (Module.End.mem_eigenspace_iff.mp hv)
  have hum := measurable_phase_corner_two T hu a heu
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  have hmr : Measurable[cornerFactor 2 T] (fun x => (r : ℂ) * (u x : ℂ)) := measurable_const.mul (measurable_subtype_coe.comp hum)
  exact hmr.stronglyMeasurable.aestronglyMeasurable.congr (hv'.mono fun _ h => h.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix
open scoped Matrix

noncomputable section

/-- A unitary matrix preserves the squared length of its column vector. -/
theorem unitary_mulVec_sum_sq {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    ∑ i, ‖A.val.mulVec v i‖^2 = ∑ i, ‖v i‖^2 := by
  have hh (w : Fin n → ℂ) : ((∑ i, ‖w i‖^2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    simp only [Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,dotProduct,Pi.star_apply,starRingEnd_apply]
  have hA : A.val.conjTranspose * A.val = 1 := A.property.1
  apply Complex.ofReal_injective
  rw [hh,hh,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hA,Matrix.vecMul_one]

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
  {n : ℕ} (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)

/-- The invariant σ-algebra is contained in every positive-dimensional
recoverable field, including on nonergodic systems. -/
theorem invariants_le_cornerFactor (d : ℕ) : MeasurableSpace.invariants (T.shift 1) ≤ cornerFactor (d+1) T := by
  classical
  induction d with
  | zero =>
    intro s hs
    have hmI := MeasurableSpace.invariants_le (T.shift 1)
    let a := UnitObservation.indicatorOne s (hmI _ hs)
    have ha : Measurable[MeasurableSpace.invariants (T.shift 1)] a.val := measurable_const.indicator hs
    refine ⟨hmI _ hs,Prod.snd ⁻¹' s,measurable_snd (hmI _ hs),?_⟩
    change (Prod.fst ⁻¹' s : Set (X × X)) =ᵐ[relativeSquare μ hmI] Prod.snd ⁻¹' s
    filter_upwards [relativeSquare_agree_on_factor hmI a ha] with z hz
    change (z.1 ∈ s ↔ z.2 ∈ s)
    change s.indicator (fun _ => (1:ℝ)) z.1 = s.indicator (fun _ => (1:ℝ)) z.2 at hz
    by_cases h₁ : z.1 ∈ s <;> by_cases h₂ : z.2 ∈ s <;> simp_all
  | succ d ih => exact ih.trans (cornerFactor_le_succ _ T)

/-- If the lower field sees the invariant sets, the squared length of the
actual generating tuple is its measurable rank pointwise almost surely. -/
theorem FiniteFactorFrame.normSq_eq_rank (hI : MeasurableSpace.invariants (T.shift 1) ≤ m)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    ∀ᵐ x ∂μ, ∑ i, ‖B.vector i x‖^2 = (B.rankAt x : ℝ) := by
  classical
  let f (i : Fin n) (x : X) := ‖B.vector i x‖^2
  let s : X → ℝ := ∑ i, f i
  have hmeas : Measurable s := by
    rw [show s = fun x => ∑ i, ‖B.vector i x‖^2 from funext fun x => Finset.sum_apply _ _ _]
    exact Finset.measurable_sum Finset.univ (fun (i : Fin n) _ => (Lp.stronglyMeasurable (B.vector i)).measurable.norm.pow_const 2)
  have hint : Integrable s μ := integrable_finsetSum' _ fun i _ => condNormSq_integrable (B.vector i)
  have hinv : s ∘ T.shift 1 =ᵐ[μ] s := by
    filter_upwards [B.unitaryMatrix_coordinates T hT hM 1] with x hx
    simpa only [s,Function.comp_apply,Finset.sum_apply,f,FiniteFactorFrame.coordinates] using
      (congrArg (fun w : Fin n → ℂ => ∑ i, ‖w i‖^2) hx).trans (unitary_mulVec_sum_sq _ _)
  have hfix := condExp_of_aestronglyMeasurable' hm ((measurable_invariant_version T hmeas hinv).mono hI) hint
  have hsum := condExp_finsetSum (s := Finset.univ) (f := f) (μ := μ) (fun i _ => condNormSq_integrable (B.vector i)) m
  filter_upwards [hfix,hsum,ae_all_iff.mpr B.unit] with x hx hy hu
  change μ[s | m] x = s x at hx
  change μ[s | m] x = _ at hy
  have h : s x = ∑ i, (B.support i).indicator (fun _ => (1:ℝ)) x := by
    rw [←hx,hy,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hu i
  simpa [s,f,FiniteFactorFrame.rankAt,Set.indicator,Finset.sum_boole] using h

/-- Every coordinate in the actual tuple is essentially bounded, uniformly
over all ergodic components. -/
theorem FiniteFactorFrame.coordinate_sq_le (hI : MeasurableSpace.invariants (T.shift 1) ≤ m)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    ∀ᵐ x ∂μ, ∀ i : Fin n, ‖B.vector i x‖^2 ≤ n := by
  classical
  filter_upwards [B.normSq_eq_rank T hI hT hM] with x hx i
  have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖B.vector j x‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hx] at hle
  have hr : B.rankAt x ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  exact hle.trans (by exact_mod_cast hr)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function
open scoped MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A pure tensor on the one-dimensional cube has zero invariant projection
if the distinguished coordinate has zero order-two uniformity. The estimate
is the mixed four-vertex Gowers--Cauchy--Schwarz inequality. -/
theorem cube_tensor_zero_invariant_projection (T : StationaryIntAction X μ) (f g : UnitObservation X)
    (hf : cubeMoment 2 T f = 0) :
    (cornerProjection 1 T.cubeStep (f.tensor g)).val =ᵐ[relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))] 0 := by
  let F : CubeTest X 1 := .fork (.leaf f) (.leaf g)
  have h := mixedCube_dyadic 1 T (.fork F F)
  change |cubeMoment 1 T.cubeStep (f.tensor g)|^4 ≤ cubeMoment 2 T f at h
  rw [hf] at h
  have hzero := le_antisymm h (by positivity)
  exact (cubeMoment_zero_iff_cornerProjection 0 T.cubeStep _).mp (abs_eq_zero.mp ((pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0)).mp hzero))

/-- For an ergodic probability, every bounded invariant kernel on the
ordinary product pairs to zero with a tensor whose first coordinate is
orthogonal to the Kronecker factor. -/
theorem invariant_product_pairing_zero (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (J : UnitObservation (X × X)) (hJ : ∀ᵐ z ∂μ.prod μ, J (T.shift 1 z.1,T.shift 1 z.2) = J z)
    (f g : UnitObservation X) (hf : cubeMoment 2 T f = 0) :
    (∫ z, (f z.1 * g z.2) * J z ∂μ.prod μ) = 0 := by
  let S := T.cubeStep
  let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  let q := f.tensor g
  let K := cornerProjection 1 S J
  rw [←ergodic_relativeSquare_eq_prod T hE] at hJ ⊢
  have ha := (measurable_invariant_version S J.measurable hJ).mono (invariants_le_cornerFactor S 0)
  have he : J.val =ᵐ[γ] K.val := (condExp_of_aestronglyMeasurable' (cornerFactor_le 1 S) ha J.integrable).symm.trans
    (condExp_ae_eq_integral_condExpKernel (cornerFactor_le 1 S) J.integrable)
  have hK : Measurable[cornerFactor 1 S] K.val := J.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hz := cube_tensor_zero_invariant_projection T f g hf
  calc
    _ = observationPairing γ q K := integral_congr_ae (he.mono fun z h => congrArg (fun a : ℝ => q z * a) h)
    _ = observationPairing γ (cornerProjection 1 S q) K := observationPairing_conditioned (cornerFactor_le 1 S) q K hK
    _ = ∫ _ : X × X, (0:ℝ) ∂γ := integral_congr_ae (hz.mono fun z h => by
      change cornerProjection 1 S q z * K z = 0
      change cornerProjection 1 S q z = 0 at h
      simp [h])
    _ = 0 := by simp

/-- Pairing against a bounded invariant product kernel depends only on the
two first-order projections of the test functions. -/
theorem invariant_product_tests_project (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (J : UnitObservation (X × X)) (hJ : ∀ᵐ z ∂μ.prod μ, J (T.shift 1 z.1,T.shift 1 z.2) = J z)
    (f g : UnitObservation X) :
    observationPairing (μ.prod μ) (f.tensor g) J =
      observationPairing (μ.prod μ) ((cornerProjection 2 T f).tensor (cornerProjection 2 T g)) J := by
  let P := cornerProjection 2 T
  let μ₂ := μ.prod μ
  have hfirst (K : UnitObservation (X × X)) (hK : ∀ᵐ z ∂μ₂, K (T.shift 1 z.1,T.shift 1 z.2) = K z)
      (a b : UnitObservation X) : observationPairing μ₂ (a.tensor b) K = observationPairing μ₂ ((P a).tensor b) K := by
    let r := a.halfDiff (P a)
    have hr : cubeMoment 2 T r = 0 := (realHostKraPower_eq_cubeMoment 1 T r).symm.trans (cornerProjection_residual 1 T a)
    have hx := invariant_product_pairing_zero T hE K hK r b hr
    let F := (a.tensor b).mul K
    let H := ((P a).tensor b).mul K
    have hval : (fun z : X × X => (r z.1 * b z.2) * K z) = fun z => (2:ℝ)⁻¹ * (F z - H z) := by
      funext z
      change (a z.1 - P a z.1)/2 * b z.2 * K z = _ * (a z.1*b z.2*K z - P a z.1*b z.2*K z)
      ring
    rw [hval,integral_const_mul,integral_sub (F.integrable (μ := μ₂)) (H.integrable (μ := μ₂))] at hx
    change (∫ z, F z ∂μ₂) = ∫ z, H z ∂μ₂
    linarith
  let J' := J.pullback Prod.swap measurable_swap
  have hswap : MeasurePreserving Prod.swap μ₂ μ₂ := Measure.measurePreserving_swap
  have hs (a b : UnitObservation X) : observationPairing μ₂ (a.tensor b) J = observationPairing μ₂ (b.tensor a) J' := by
    have hm := integral_map (μ := μ₂) (φ := Prod.swap) (f := ((a.tensor b).mul J).val)
      hswap.measurable.aemeasurable ((a.tensor b).mul J).measurable.aestronglyMeasurable
    rw [hswap.map_eq] at hm
    apply hm.trans
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change a z.2 * b z.1 * J (z.2,z.1) = b z.1 * a z.2 * J (z.2,z.1)
      rw [mul_comm (a z.2)]
  have hJ' : ∀ᵐ z ∂μ₂, J' (T.shift 1 z.1,T.shift 1 z.2) = J' z := hswap.quasiMeasurePreserving.ae hJ
  exact (hfirst J hJ f g).trans ((hs (P f) g).trans ((hfirst J' hJ' g (P f)).trans (hs (P f) (P g)).symm))

end

end OddLogChowla

end
