import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeEdgeTranslation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Mathlib.GroupTheory.Commutator.Basic

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Change only the all-zero vertex of a genuine Host–Kra cube. -/
def singleCubeRoot (T : StationaryIntAction X μ) (f : X → X) : (d : ℕ) →
    (fullCubeCoordinates d T).cube.Space → (fullCubeCoordinates d T).cube.Space
  | 0 => f
  | d+1 => Prod.map (singleCubeRoot T f d) id

theorem singleCubeRoot_origin (T : StationaryIntAction X μ) (f : X → X) (d : ℕ)
    (z : (fullCubeCoordinates d T).cube.Space) :
    (fullCubeCoordinates d T).cube.origin (singleCubeRoot T f d z) = f ((fullCubeCoordinates d T).cube.origin z) := by
  induction d with
  | zero => rfl
  | succ _ ih => exact ih z.1

theorem singleCubeRoot_puncture (T : StationaryIntAction X μ) (f : X → X) (d : ℕ)
    (z : (fullCubeCoordinates d T).cube.Space) :
    (fullCubeCoordinates d T).puncture (singleCubeRoot T f d z) = (fullCubeCoordinates d T).puncture z := by
  induction d with
  | zero => rfl
  | succ _ ih => exact Prod.ext (ih z.1) rfl

theorem singleCubeRoot_comp (T : StationaryIntAction X μ) (f g : X → X) (d : ℕ)
    (z : (fullCubeCoordinates d T).cube.Space) :
    singleCubeRoot T f d (singleCubeRoot T g d z) = singleCubeRoot T (f ∘ g) d z := by
  induction d with
  | zero => rfl
  | succ _ ih => exact Prod.ext (ih z.1) rfl

theorem singleCubeRoot_id (T : StationaryIntAction X μ) (d : ℕ) (z : (fullCubeCoordinates d T).cube.Space) :
    singleCubeRoot T id d z = z := by
  induction d with
  | zero => rfl
  | succ _ ih => exact Prod.ext (ih z.1) rfl

theorem singleCubeRoot_shift (T : StationaryIntAction X μ) (f : X → X)
    (hc : ∀ k : ℕ, ∀ x, f (T.shift k x) = T.shift k (f x)) (d : ℕ) (k : ℕ)
    (z : (fullCubeCoordinates d T).cube.Space) :
    singleCubeRoot T f d ((fullCubeCoordinates d T).cube.diagonal.shift k z) =
      (fullCubeCoordinates d T).cube.diagonal.shift k (singleCubeRoot T f d z) := by
  induction d with
  | zero => exact hc k z
  | succ _ ih => exact Prod.ext (ih z.1) rfl

theorem fullCubeFactorMap_singleRoot (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (p : X → Y) (f : X → X) (h : ∀ x, p (f x) = p x) (d : ℕ) (z : (fullCubeCoordinates d T).cube.Space) :
    fullCubeFactorMap T S p d (singleCubeRoot T f d z) = fullCubeFactorMap T S p d z := by
  induction d with
  | zero => exact h z
  | succ _ ih => exact Prod.ext (ih z.1) rfl

/-- A measure-preserving change within each base fiber may act on the root
alone through level s if the base carries the source projections through level s. -/
theorem singleCubeRoot_preserves_through (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (s : ℕ) {p : X → Y} (hp : MeasurePreserving p μ ν) (ht : ∀ k : ℕ, ∀ x, p (T.shift k x) = S.shift k (p x))
    (hfactor : ∀ j < s, ∀ a : UnitObservation X, ∃ b : UnitObservation Y,
      (cornerProjection (j+1) T a).val =ᵐ[μ] b.val ∘ p)
    (f : X → X) (hf : MeasurePreserving f μ μ) (hbase : ∀ x, p (f x) = p x) :
    MeasurePreserving (singleCubeRoot T f s) (fullCubeCoordinates s T).cube.measure (fullCubeCoordinates s T).cube.measure := by
  induction s with
  | zero => exact hf
  | succ j ih =>
    let P := fullCubeCoordinates j T
    let π := fullCubeFactorMap T S p j
    let r := singleCubeRoot T f j
    have hr := ih (fun i hi => hfactor i (by omega))
    apply cube_half_preserves_of_fixing_invariants P.cube.diagonal hr
    intro J hJ
    obtain ⟨K,hK,_⟩ := invariant_cube_factors_through T S j hp ht (hfactor j (by omega)) J hJ
    filter_upwards [hr.quasiMeasurePreserving.ae hK,hK] with z he hz
    change J (r z) = J z
    change J (r z) = K (π (r z)) at he
    change J z = K (π z) at hz
    exact he.trans ((congrArg K.val (fullCubeFactorMap_singleRoot T S p f hbase j z)).trans hz.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Apply a different transformation to every vertex, with no relation
between the choices at different vertices. -/
def vertexwiseCubeMap (T : StationaryIntAction X μ) : (d : ℕ) → (CubeAddress d → X → X) →
    (fullCubeCoordinates d T).cube.Space → (fullCubeCoordinates d T).cube.Space
  | 0, f => f ()
  | d+1, f => Prod.map (vertexwiseCubeMap T d (fun v => f (false,v))) (vertexwiseCubeMap T d (fun v => f (true,v)))

theorem vertexwiseCubeMap_vertex (T : StationaryIntAction X μ) (d : ℕ) (f : CubeAddress d → X → X)
    (w : CubeAddress d) (z : (fullCubeCoordinates d T).cube.Space) :
    cubeVertex T d w (vertexwiseCubeMap T d f z) = f w (cubeVertex T d w z) := by
  induction d with
  | zero => cases w; rfl
  | succ d ih => rcases w with ⟨b,w⟩; cases b <;> exact ih _ w _

theorem fullCubeFactorMap_vertexwise (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (p : X → Y) (d : ℕ) (f : CubeAddress d → X → X) (h : ∀ w x, p (f w x) = p x)
    (z : (fullCubeCoordinates d T).cube.Space) :
    fullCubeFactorMap T S p d (vertexwiseCubeMap T d f z) = fullCubeFactorMap T S p d z := by
  induction d with
  | zero => exact h () z
  | succ d ih => exact Prod.ext (ih _ (fun w => h (false,w)) z.1) (ih _ (fun w => h (true,w)) z.2)

/-- All independent fiber transformations preserve the true cube law up to
the order carried by the base. The induction uses invariant descent at each split. -/
theorem vertexwiseCubeMap_preserves (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    {p : X → Y} (hp : MeasurePreserving p μ ν) (ht : ∀ k : ℕ, ∀ x, p (T.shift k x) = S.shift k (p x))
    (d : ℕ) (hfactor : ∀ j < d, ∀ a : UnitObservation X, ∃ b : UnitObservation Y,
      (cornerProjection (j+1) T a).val =ᵐ[μ] b.val ∘ p)
    (f : CubeAddress d → X → X) (hf : ∀ w, MeasurePreserving (f w) μ μ) (hbase : ∀ w x, p (f w x) = p x) :
    MeasurePreserving (vertexwiseCubeMap T d f) (fullCubeCoordinates d T).cube.measure (fullCubeCoordinates d T).cube.measure := by
  induction d with
  | zero => exact hf ()
  | succ j ih =>
    let P := fullCubeCoordinates j T
    let π := fullCubeFactorMap T S p j
    let m (b : Bool) := vertexwiseCubeMap T j (fun w => f (b,w))
    have hm (b : Bool) : MeasurePreserving (m b) P.cube.measure P.cube.measure :=
      ih (fun k hk => hfactor k (by omega)) _ (fun v => hf (b,v)) (fun v => hbase (b,v))
    have hhalf (b : Bool) : MeasurePreserving (Prod.map (m b) id) P.step.cube.measure P.step.cube.measure := by
      apply cube_half_preserves_of_fixing_invariants P.cube.diagonal (hm b)
      intro J hJ
      obtain ⟨K,hK,_⟩ := invariant_cube_factors_through T S j hp ht (hfactor j (by omega)) J hJ
      filter_upwards [(hm b).quasiMeasurePreserving.ae hK,hK] with z h₁ h₂
      change J (m b z) = J z
      exact h₁.trans ((congrArg K.val (fullCubeFactorMap_vertexwise T S p j _ (fun v => hbase (b,v)) z)).trans h₂.symm)
    have hswap := relativeSquare_swap_preserves (ν := P.cube.measure) (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    exact (hhalf false).comp (hswap.comp ((hhalf true).comp hswap))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def parallelogramLaw (T : StationaryIntAction X μ) : Measure ((X × X) × X × X) :=
  relativeSquare (μ.prod μ) (MeasurableSpace.invariants_le (T.diagonal.shift 1))

instance (T : StationaryIntAction X μ) : IsProbabilityMeasure (parallelogramLaw T) :=
  inferInstanceAs (IsProbabilityMeasure (relativeSquare (μ.prod μ) _))

theorem relativeSquare_congr_measure (hm : m ≤ mX)
    {ρ τ : Measure X} [IsFiniteMeasure ρ] [IsFiniteMeasure τ] (h : ρ = τ) :
    relativeSquare ρ hm = relativeSquare τ hm := by subst τ; rfl

theorem ergodic_second_cube_eq (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    (fullCubeCoordinates 2 T).cube.measure = parallelogramLaw T := by
  change relativeSquare (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))
    (MeasurableSpace.invariants_le (Prod.map (T.shift 1) (T.shift 1))) = _
  exact relativeSquare_congr_measure _ (ergodic_relativeSquare_eq_prod T hE)

/-- The three vertices other than the root of an ergodic parallelogram
are independent, even when the four-vertex law is singular. -/
theorem parallelogram_three_vertices (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    MeasurePreserving (fun z : (X × X) × X × X => (z.2.2,z.2.1,z.1.2))
      (parallelogramLaw T) (μ.prod (μ.prod μ)) := by
  let γ := μ.prod μ
  let I := MeasurableSpace.invariants (T.diagonal.shift 1)
  let : MeasurableSpace (X × X) := mX.prod mX
  let hm := MeasurableSpace.invariants_le (T.diagonal.shift 1)
  let K := condExpKernel γ I
  have hcomp := ae_ergodicComponent_projects (T.diagonal.preserves 1) hE (measurePreserving_snd (μ := μ) (ν := μ)) (fun _ => rfl)
  let p (z : (X × X) × X × X) := (z.2,z.1.2)
  have hp : Measurable p := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hpair : MeasurePreserving p (parallelogramLaw T) (γ.prod μ) := by
    refine ⟨hp,Measure.ext_prod fun {s t} hs ht => ?_⟩
    have ht' : MeasurableSet ((Prod.snd : X × X → X) ⁻¹' t) := measurable_snd ht
    have hpre : p ⁻¹' (s ×ˢ t) = (Prod.snd ⁻¹' t) ×ˢ s := by
      ext z
      exact and_comm
    rw [Measure.map_apply hp (hs.prod ht),hpre,parallelogramLaw,relativeSquare_rectangle hm ht' hs,Measure.prod_prod]
    have hK : (fun x => K x (Prod.snd ⁻¹' t)) =ᵐ[γ] fun _ => μ t := hcomp.mono fun z hz => by
      have h := congrArg (fun σ : Measure X => σ t) hz
      change ((K z).map Prod.snd) t = μ t at h
      rwa [Measure.map_apply measurable_snd ht] at h
    have hKt := ae_eq_trim_of_measurable hm (K.measurable_coe ht') measurable_const hK
    have hsum : (∫⁻ x, K x s ∂γ.trim hm) = γ s := by
      have eq := congrArg (fun σ : Measure (X × X) => σ s) (condExpKernel_comp_trim (μ := γ) hm)
      change (K ∘ₘ γ.trim hm) s = γ s at eq
      rwa [Measure.bind_apply hs K.aemeasurable] at eq
    change (∫⁻ x, K x (Prod.snd ⁻¹' t) * K x s ∂γ.trim hm) = γ s * μ t
    calc
      _ = ∫⁻ x, μ t * K x s ∂γ.trim hm := lintegral_congr_ae (hKt.mono fun x hx => congrArg (· * K x s) hx)
      _ = _ := by rw [lintegral_const_mul _ (K.measurable_coe hs),hsum,mul_comm]
  exact (measurePreserving_prodAssoc μ μ μ).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ)).comp hpair)

/-- A circle eigenfunction at the missing vertex is recovered from the
opposite vertex and the unordered pair of adjacent vertices. -/
theorem parallelogram_phase_root (T : StationaryIntAction X μ) {u : X → Circle} (hu : Measurable u) (a : Circle)
    (he : ∀ᵐ x ∂μ, u (T.shift 1 x) = a * u x) :
    ∀ᵐ z ∂parallelogramLaw T, u z.1.1 = u z.2.1 * u z.1.2 / u z.2.2 := by
  let q (w : X × X) := u w.1 / u w.2
  have hq : Measurable q := (hu.comp measurable_fst).div (hu.comp measurable_snd)
  have hi : q ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] q := by
    filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae he,
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae he] with w h₁ h₂
    change u (T.shift 1 w.1) / u (T.shift 1 w.2) = u w.1 / u w.2
    rw [h₁,h₂,mul_div_mul_left_eq_div]
  filter_upwards [relativeSquare_shared_invariant T.diagonal hq hi] with z hz
  change u z.1.1 / u z.1.2 = u z.2.1 / u z.2.2 at hz
  rw [div_eq_iff_eq_mul.mp hz]
  simp only [div_eq_mul_inv]
  ac_rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function ContinuousLinearMap

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def squareOtherTest (b c d : UnitObservation X) : UnitObservation ((X × X) × X × X) :=
  ((b.pullback (fun z => z.1.2) (measurable_snd.comp measurable_fst)).mul
    (c.pullback (fun z => z.2.1) (measurable_fst.comp measurable_snd))).mul
    (d.pullback (fun z => z.2.2) (measurable_snd.comp measurable_snd))

theorem parallelogram_root_preserves (T : StationaryIntAction X μ) :
    MeasurePreserving (fun z : (X × X) × X × X => z.1.1) (parallelogramLaw T) μ :=
  (measurePreserving_fst (μ := μ) (ν := μ)).comp
    ⟨measurable_fst,relativeSquare_map_fst (μ.prod μ) (MeasurableSpace.invariants_le (T.diagonal.shift 1))⟩

def squareRootForm (T : StationaryIntAction X μ) (b c d : UnitObservation X) : Lp ℂ 2 μ →L[ℂ] ℂ :=
  (innerSL ℂ ((squareOtherTest b c d).toComplexL2 (parallelogramLaw T))).comp (pullComplex (parallelogram_root_preserves T))

theorem squareRootForm_eq (T : StationaryIntAction X μ) (b c d : UnitObservation X) (v : Lp ℂ 2 μ) :
    squareRootForm T b c d v = ∫ z, v z.1.1 * ((b z.1.2 * c z.2.1 * d z.2.2 : ℝ) : ℂ) ∂parallelogramLaw T := by
  change inner ℂ ((squareOtherTest b c d).toComplexL2 (parallelogramLaw T)) (pullComplex (parallelogram_root_preserves T) v) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(squareOtherTest b c d).coe_toComplexL2 (parallelogramLaw T),
    pullComplex_apply (parallelogram_root_preserves T) v] with z h₁ h₂
  simp only [RCLike.inner_apply',h₁,h₂,Complex.conj_ofReal]
  exact mul_comm _ _

/-- Interchanging two adjacent vertices preserves the four-function
pairing when the root is in the Kronecker subspace. On every eigenline the
root is a symmetric function of three independent coordinates. -/
theorem squareRootForm_symm_on_kronecker (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (b c d : UnitObservation X) : lpMeas ℂ ℂ (cornerFactor 2 T) 2 μ ≤ (squareRootForm T b c d).eqLocus (squareRootForm T c b d) := by
  rw [kronecker_corner_eq_eigenSpan T hE]
  apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_eqLocus _ _)
  apply iSup_le
  intro k v hv
  by_cases hv0 : v = 0
  · rw [hv0]
    exact Submodule.zero_mem _
  obtain ⟨a,r,u,_,_,hu,hv',he⟩ := koopman_eigenvector_phase T hE v hv0 k (Module.End.mem_eigenspace_iff.mp hv)
  let ρ := parallelogramLaw T
  let σ := μ.prod (μ.prod μ)
  let p (z : (X × X) × X × X) := (z.2.2,z.2.1,z.1.2)
  let e (w : X × X × X) := (w.1,w.2.2,w.2.1)
  have hp : MeasurePreserving p ρ σ := parallelogram_three_vertices T hE
  have he' : MeasurePreserving e σ σ := (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  let H (b c : UnitObservation X) (w : X × X × X) : ℂ :=
    (r:ℂ) * ((u w.2.1 * u w.2.2 / u w.1 : Circle) : ℂ) * ((b w.2.2 * c w.2.1 * d w.1 : ℝ) : ℂ)
  have hm (b c : UnitObservation X) : Measurable (H b c) := by
    unfold H
    have hb := b.measurable
    have hc := c.measurable
    have hd := d.measurable
    fun_prop
  have calcH (b c : UnitObservation X) : squareRootForm T b c d v = ∫ w, H b c w ∂σ := by
    rw [squareRootForm_eq]
    have hint := integral_map (μ := ρ) (φ := p) hp.measurable.aemeasurable (hm b c).aestronglyMeasurable
    rw [hp.map_eq] at hint
    refine (integral_congr_ae ?_).trans hint.symm
    filter_upwards [(parallelogram_root_preserves T).quasiMeasurePreserving.ae hv',parallelogram_phase_root T hu a he]
      with z h₁ h₂
    change v z.1.1 = (r : ℂ) * (u z.1.1 : ℂ) at h₁
    change v z.1.1 * _ = (r:ℂ) * ((u z.2.1 * u z.1.2 / u z.2.2 : Circle) : ℂ) * _
    rw [h₁,h₂]
  change squareRootForm T b c d v = squareRootForm T c b d v
  rw [calcH,calcH]
  have hint := integral_map (μ := σ) (φ := e) he'.measurable.aemeasurable (hm b c).aestronglyMeasurable
  rw [he'.map_eq] at hint
  refine hint.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
  change (r:ℂ) * ((u w.2.2 * u w.2.1 / u w.1 : Circle) : ℂ) * ((b w.2.1 * c w.2.2 * d w.1 : ℝ) : ℂ) = _
  rw [mul_comm (u w.2.2),mul_comm (b w.2.1)]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def squareFourTest (a b c d : UnitObservation X) := (a.tensor b).tensor (c.tensor d)

theorem parallelogram_project_root (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (a b c d : UnitObservation X) :
    (∫ z, squareFourTest a b c d z ∂parallelogramLaw T) = ∫ z, squareFourTest (cornerProjection 2 T a) b c d z ∂parallelogramLaw T := by
  let ρ := parallelogramLaw T
  let P := cornerProjection 2 T a
  let r := a.halfDiff P
  let F : CubeTest X 2 := .fork (.fork (.leaf r) (.leaf b)) (.fork (.leaf c) (.leaf d))
  have h := mixedCube_dyadic 1 T F
  change |∫ z, squareFourTest r b c d z ∂(fullCubeCoordinates 2 T).cube.measure|^4 ≤ cubeMoment 2 T r at h
  rw [ergodic_second_cube_eq T hE,← realHostKraPower_eq_cubeMoment 1 T r,cornerProjection_residual 1 T a] at h
  have hz := abs_eq_zero.mp ((pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0)).mp (le_antisymm h (by positivity)))
  let f := squareFourTest a b c d
  let v := squareFourTest P b c d
  have he : (fun z => squareFourTest r b c d z) = fun z => (2:ℝ)⁻¹*(f z-v z) := by
    funext z
    change (a z.1.1-P z.1.1)/2 * b z.1.2 * (c z.2.1*d z.2.2) =
      _ * (a z.1.1*b z.1.2*(c z.2.1*d z.2.2) - P z.1.1*b z.1.2*(c z.2.1*d z.2.2))
    ring
  have hh : (∫ z, (2:ℝ)⁻¹ * (f z-v z) ∂ρ) = 0 :=
    (integral_congr_ae (ae_of_all ρ fun z => congrFun he z)).symm.trans hz
  rw [integral_const_mul,integral_sub (f.integrable (μ := ρ)) (v.integrable (μ := ρ))] at hh
  change (∫ z, f z ∂ρ) = ∫ z, v z ∂ρ
  linarith

theorem squareRootForm_observation (T : StationaryIntAction X μ) (a b c d : UnitObservation X) :
    squareRootForm T b c d (a.toComplexL2 μ) = ((∫ z, squareFourTest a b c d z ∂parallelogramLaw T : ℝ) : ℂ) := by
  rw [squareRootForm_eq,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(parallelogram_root_preserves T).quasiMeasurePreserving.ae (a.coe_toComplexL2 μ)] with z hz
  change a.toComplexL2 μ z.1.1 = (a z.1.1 : ℂ) at hz
  rw [hz]
  change (a z.1.1:ℂ) * ((b z.1.2*c z.2.1*d z.2.2 : ℝ):ℂ) =
    ((a z.1.1*b z.1.2*(c z.2.1*d z.2.2) : ℝ):ℂ)
  push_cast
  ring

theorem parallelogram_tensor_transpose (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (a b c d : UnitObservation X) : (∫ z, squareFourTest a b c d z ∂parallelogramLaw T) =
      ∫ z, squareFourTest a c b d z ∂parallelogramLaw T := by
  let P := cornerProjection 2 T a
  have hm : Measurable[cornerFactor 2 T] P.val := a.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hv : P.toComplexL2 μ ∈ lpMeas ℂ ℂ (cornerFactor 2 T) 2 μ := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((Complex.measurable_ofReal.comp hm).stronglyMeasurable.aestronglyMeasurable.congr (P.coe_toComplexL2 μ).symm)
  have h := squareRootForm_symm_on_kronecker T hE b c d hv
  change squareRootForm T b c d (P.toComplexL2 μ) = squareRootForm T c b d (P.toComplexL2 μ) at h
  rw [squareRootForm_observation,squareRootForm_observation] at h
  exact (parallelogram_project_root T hE a b c d).trans ((Complex.ofReal_injective h).trans (parallelogram_project_root T hE a c b d).symm)

omit [StandardBorelSpace X] in
/-- Four separate bounded vertex tests determine transposition invariance of any square law. -/
theorem transpose_preserves_of_four_tests (ρ : Measure ((X × X) × X × X)) [IsProbabilityMeasure ρ]
    (h : ∀ a b c d : UnitObservation X,
      (∫ z, squareFourTest a b c d z ∂ρ) = ∫ z, squareFourTest a c b d z ∂ρ) :
    MeasurePreserving interchangePairs ρ ρ := by
  let R := image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {s : Set X | MeasurableSet s}
  have hR : IsCountablySpanning R := isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet
  have hm : Measurable (interchangePairs : (X × X) × X × X → (X × X) × X × X) :=
    (measurable_fst.comp measurable_fst |>.prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let : IsProbabilityMeasure (ρ.map interchangePairs) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,?_⟩
  apply ext_of_generate_finite (image2 (· ×ˢ ·) R R) (generateFrom_eq_prod generateFrom_prod generateFrom_prod hR hR).symm
    (isPiSystem_prod.prod isPiSystem_prod) _ (by simp)
  rintro _ ⟨_,⟨s,hs,t,ht,rfl⟩,_,⟨u,hu,v,hv,rfl⟩,rfl⟩
  have calcMass (s t u v : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hu : MeasurableSet u) (hv : MeasurableSet v) :
      (∫ z, squareFourTest (.indicatorOne s hs) (.indicatorOne t ht) (.indicatorOne u hu) (.indicatorOne v hv) z ∂ρ) =
        ρ.real ((s ×ˢ t) ×ˢ (u ×ˢ v)) := by
    rw [←integral_indicator_one ((hs.prod ht).prod (hu.prod hv))]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases h₁ : z.1.1 ∈ s <;> by_cases h₂ : z.1.2 ∈ t <;> by_cases h₃ : z.2.1 ∈ u <;> by_cases h₄ : z.2.2 ∈ v <;>
        simp [squareFourTest,UnitObservation.tensor,UnitObservation.pullback,UnitObservation.mul,
          UnitObservation.indicatorOne,Set.indicator,Set.mem_prod,h₁,h₂,h₃,h₄]
  have eqset : interchangePairs ⁻¹' ((s ×ˢ t) ×ˢ u ×ˢ v) = (s ×ˢ u) ×ˢ (t ×ˢ v) := by
    ext z
    change ((_ ∧ _) ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _ ∧ _)
    tauto
  rw [Measure.map_apply hm ((hs.prod ht).prod (hu.prod hv)),eqset]
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [←calcMass s u t v hs hu ht hv,←calcMass s t u v hs ht hu hv]
  exact h _ _ _ _

/-- The middle transposition permutes the two axes of an ergodic
parallelogram and preserves its entire measure, including singular cubes. -/
theorem parallelogram_transpose_preserves (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    MeasurePreserving interchangePairs (parallelogramLaw T) (parallelogramLaw T) :=
  transpose_preserves_of_four_tests _ (parallelogram_tensor_transpose T hE)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private def componentAverage (T : StationaryIntAction X μ) (a : UnitObservation X) : UnitObservation X where
  val x := ∫ y, a y ∂ergodicComponentKernel μ (T.shift 1) x
  measurable := a.measurable.stronglyMeasurable.integral_kernel.measurable
  unit x := abs_fiberIntegral_le (ergodicComponentKernel μ (T.shift 1) x) (u := fun y _ => a y) (fun y _ => a.unit y) 0

private def pairLag (T : StationaryIntAction X μ) (a b : UnitObservation X) (n : ℕ) :=
  a.mul (b.pullback (T.shift n) (T.preserves _).measurable)

private def componentFour (T : StationaryIntAction X μ) (a b c d : UnitObservation X) (n : ℕ) :=
  (componentAverage T (pairLag T a c n)).mul (componentAverage T (pairLag T b d n))

private theorem componentFour_local (T : StationaryIntAction X μ) (a b c d : UnitObservation X)
    (x : X) (hE : Ergodic (T.shift 1) (ergodicComponentKernel μ (T.shift 1) x)) :
    let ν := ergodicComponentKernel μ (T.shift 1) x
    let V := T.withInvariantMeasure ν hE.toMeasurePreserving
    Tendsto (fun N => windowMean N (fun n => componentFour T a b c d n x)) atTop
      (𝓝 (∫ z, squareFourTest a b c d z ∂parallelogramLaw V)) := by
  let ν := ergodicComponentKernel μ (T.shift 1) x
  let V := T.withInvariantMeasure ν hE.toMeasurePreserving
  have he (n : ℕ) : (∫ z, (a.tensor b) z * (c.tensor d) (V.diagonal.shift n z) ∂ν.prod ν) =
      componentFour T a b c d n x := by
    change _ = (∫ y, a y*c (T.shift n y) ∂ν)*(∫ y, b y*d (T.shift n y) ∂ν)
    rw [←integral_prod_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by
      change a z.1*b z.2*(c (T.shift n z.1)*d (T.shift n z.2)) =
        a z.1*c (T.shift n z.1)*(b z.2*d (T.shift n z.2))
      ring)
  have h := tendsto_relativeSquare_product V.diagonal (a.tensor b) (c.tensor d)
  simp only [he] at h
  exact h

private theorem componentFour_global (T : StationaryIntAction X μ) (a b c d : UnitObservation X) :
    Tendsto (fun N => windowMean N (fun n => ∫ x, componentFour T a b c d n x ∂μ)) atTop
      (𝓝 (∫ z, squareFourTest a b c d z ∂(fullCubeCoordinates 2 T).cube.measure)) := by
  let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  have he (n : ℕ) : (∫ z, (a.tensor b) z*(c.tensor d) (T.cubeStep.shift n z) ∂γ) =
      ∫ x, componentFour T a b c d n x ∂μ := by
    let f := pairLag T a c n
    let g := pairLag T b d n
    calc
      _ = ∫ z, f z.1*g z.2 ∂γ := integral_congr_ae (ae_of_all _ fun z => by
        change a z.1*b z.2*(c (T.shift n z.1)*d (T.shift n z.2)) =
          a z.1*c (T.shift n z.1)*(b z.2*d (T.shift n z.2)); ring)
      _ = _ := by
        rw [integral_relativeSquare_mul μ (MeasurableSpace.invariants_le (T.shift 1)) f.integrable g.integrable
          ((f.tensor g).integrable (μ := γ))]
        apply integral_congr_ae
        exact (condExp_invariants_ae_eq_integral_ergodicComponentKernel (T.shift 1) f.integrable).mul
          (condExp_invariants_ae_eq_integral_ergodicComponentKernel (T.shift 1) g.integrable)
  have h := tendsto_relativeSquare_product T.cubeStep (a.tensor b) (c.tensor d)
  dsimp only [γ] at he
  simp only [he] at h
  exact h

omit [StandardBorelSpace X] in
private theorem windowMean_integral_zero (u : ℕ → UnitObservation X)
    (h : ∀ᵐ x ∂μ, Tendsto (fun N => windowMean N (fun n => u n x)) atTop (𝓝 0)) :
    Tendsto (fun N => windowMean N (fun n => ∫ x, u n x ∂μ)) atTop (𝓝 0) := by
  let V (N : ℕ) (x : X) := windowMean N (fun n => u n x)
  have hm (N) : AEStronglyMeasurable (V N) μ := by
    simp only [V,windowMean_real,div_eq_mul_inv]
    exact ((range N).aestronglyMeasurable_fun_sum (fun n _ => (u n).measurable.aestronglyMeasurable)).mul_const _
  have hb (N : ℕ) : ∀ᵐ x ∂μ, ‖V N x‖ ≤ 1 := ae_of_all _ fun x => by
    rcases N.eq_zero_or_pos with rfl|hN
    · simp [V,windowMean]
    · exact (windowMean_norm_le N _).trans (windowMean_le_const hN fun n _ => (Real.norm_eq_abs _).trans_le ((u n).unit x))
  have hd := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm (integrable_const 1) hb h
  simp only [integral_zero] at hd
  apply hd.congr
  intro N
  simp only [V,windowMean_real]
  rw [integral_div,integral_finsetSum _ (fun n _ => (u n).integrable)]

/-- Transpose the two axes in the actual four-vertex law of any stationary
system by disintegrating over its ergodic components before taking limits. -/
theorem secondCube_tensor_transpose (T : StationaryIntAction X μ) (a b c d : UnitObservation X) :
    (∫ z, squareFourTest a b c d z ∂(fullCubeCoordinates 2 T).cube.measure) =
      ∫ z, squareFourTest a c b d z ∂(fullCubeCoordinates 2 T).cube.measure := by
  let U := componentFour T a b c d
  let V := componentFour T a c b d
  let R (n : ℕ) := (U n).halfDiff (V n)
  have hw (N : ℕ) (u v : ℕ → ℝ) :
      windowMean N (fun n => (u n-v n)/2) = (windowMean N u-windowMean N v)/2 := by
    simp only [windowMean_real,←sum_div,sum_sub_distrib]
    ring
  have hl : ∀ᵐ x ∂μ, Tendsto (fun N => windowMean N (fun n => R n x)) atTop (𝓝 0) := by
    filter_upwards [ae_ergodic_ergodicComponentKernel (T.preserves 1)] with x hE
    let L := T.withInvariantMeasure (ergodicComponentKernel μ (T.shift 1) x) hE.toMeasurePreserving
    have h₁ := componentFour_local T a b c d x hE
    have h₂ := componentFour_local T a c b d x hE
    have he := parallelogram_tensor_transpose L hE a b c d
    have h' := (h₁.sub h₂).div_const 2
    rw [he,sub_self,zero_div] at h'
    simpa only [R,UnitObservation.halfDiff,hw,U,V] using h'
  have he (N : ℕ) : windowMean N (fun n => ∫ x, R n x ∂μ) =
      (windowMean N (fun n => ∫ x, U n x ∂μ)-windowMean N (fun n => ∫ x, V n x ∂μ))/2 := by
    simp only [R,UnitObservation.halfDiff,integral_div,integral_sub (U _).integrable (V _).integrable,hw]
  have hg := ((componentFour_global T a b c d).sub (componentFour_global T a c b d)).div_const 2
  have hz := windowMean_integral_zero R hl
  simp only [he,U,V] at hz
  have heq := tendsto_nhds_unique hg hz
  linarith only [heq]

theorem secondCube_transpose_preserves (T : StationaryIntAction X μ) :
    MeasurePreserving interchangePairs (fullCubeCoordinates 2 T).cube.measure (fullCubeCoordinates 2 T).cube.measure :=
  @transpose_preserves_of_four_tests X _ (fullCubeCoordinates 2 T).cube.measure
    (fullCubeCoordinates 2 T).cube.probability (secondCube_tensor_transpose T)

/-- At every depth, interchange the two outermost cube axes. -/
theorem outerCubeAxes_transpose_preserves (T : StationaryIntAction X μ) (d : ℕ) :
    MeasurePreserving interchangePairs (fullCubeCoordinates (d+2) T).cube.measure (fullCubeCoordinates (d+2) T).cube.measure :=
  secondCube_transpose_preserves (fullCubeCoordinates d T).cube.diagonal

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For an ergodic starting system the bottom square is ordinary, followed
by two relative squares. All maps below act on this actual cube measure. -/
def thirdCubeLaw (T : StationaryIntAction X μ) :=
  relativeSquare (parallelogramLaw T) (MeasurableSpace.invariants_le (T.diagonal.cubeStep.shift 1))

theorem ergodic_third_cube_eq (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    (fullCubeCoordinates 3 T).cube.measure = thirdCubeLaw T := by
  let ρ := relativeSquare (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))
    (MeasurableSpace.invariants_le (Prod.map (T.shift 1) (T.shift 1)))
  have h : ρ = parallelogramLaw T := ergodic_second_cube_eq T hE
  exact relativeSquare_congr_measure (ρ := ρ) (τ := parallelogramLaw T)
    (MeasurableSpace.invariants_le (T.diagonal.cubeStep.shift 1)) h

theorem thirdCube_transpose_preserves (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    MeasurePreserving (Prod.map interchangePairs interchangePairs) (thirdCubeLaw T) (thirdCubeLaw T) :=
  relativeSquare_map_factor T.diagonal.cubeStep T.diagonal.cubeStep interchangePairs
    (parallelogram_transpose_preserves T hE) (fun _ _ => rfl)

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]

def firstColumn (f : X → X) : (X × X) × X × X → (X × X) × X × X := Prod.map (Prod.map f id) (Prod.map f id)
def secondColumn (f : X → X) : (X × X) × X × X → (X × X) × X × X := Prod.map (Prod.map id f) (Prod.map id f)
def firstRow (f : X → X) : (X × X) × X × X → (X × X) × X × X := Prod.map (Prod.map f f) (id : X × X → X × X)

/-- Ungroup the base and group coordinates. A left translation on the
first copy of the group square moves exactly two endpoints in one plane
of the three-dimensional cube. -/
theorem thirdCube_columns_preserve (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hcomp : HasProductSquareComponents S D ξ) (g h : G) :
    let T := D.groupLift ξ
    let V := Prod.map (fiberLeft (Y := Y) g) (fiberLeft (Y := Y) h)
    MeasurePreserving (Prod.map (Prod.map V V) id) (thirdCubeLaw T) (thirdCubeLaw T) := by
  let T := D.groupLift ξ
  let U := D.onSquare.groupLift (ξ.prod ξ)
  let e : (Y × G) × Y × G → (Y × Y) × G × G := interchangePairs
  let r : (Y × Y) × G × G → (Y × G) × Y × G := interchangePairs
  have he := measurePreserving_interchangePairs η ξ η ξ
  have hr := measurePreserving_interchangePairs η η ξ ξ
  have he₂ := relativeSquare_map_factor T.diagonal U e he (fun _ _ => rfl)
  have hr₂ := relativeSquare_map_factor U T.diagonal r hr (fun _ _ => rfl)
  have he₃ := relativeSquare_map_factor T.diagonal.cubeStep U.cubeStep (Prod.map e e) he₂ (fun _ _ => rfl)
  have hr₃ := relativeSquare_map_factor U.cubeStep T.diagonal.cubeStep (Prod.map r r) hr₂ (fun _ _ => rfl)
  have hgh := relative_cube_edge_preserves S.diagonal D.onSquare (ξ.prod ξ) hcomp.1 (g,h)
  exact hr₃.comp (hgh.comp he₃)

theorem thirdCube_column_preserves (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hcomp : HasProductSquareComponents S D ξ) (g : G) :
    let T := D.groupLift ξ
    MeasurePreserving (Prod.map (firstColumn (fiberLeft (Y := Y) g)) id) (thirdCubeLaw T) (thirdCubeLaw T) := by
  have he : fiberLeft (Y := Y) (1 : G) = id := funext fun z => Prod.ext rfl (one_mul _)
  simpa only [he,firstColumn] using thirdCube_columns_preserve S D ξ hcomp g 1

theorem thirdCube_secondColumn_preserves (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hcomp : HasProductSquareComponents S D ξ) (g : G) :
    let T := D.groupLift ξ
    MeasurePreserving (Prod.map (secondColumn (fiberLeft (Y := Y) g)) id) (thirdCubeLaw T) (thirdCubeLaw T) := by
  have he : fiberLeft (Y := Y) (1 : G) = id := funext fun z => Prod.ext rfl (one_mul _)
  simpa only [he,secondColumn] using thirdCube_columns_preserve S D ξ hcomp 1 g

/-- Transposing the two inner axes produces a second edge meeting the
first one only at the root. -/
theorem thirdCube_row_preserves (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hcomp : HasProductSquareComponents S D ξ) (g : G) :
    let T := D.groupLift ξ
    MeasurePreserving (Prod.map (firstRow (fiberLeft (Y := Y) g)) id) (thirdCubeLaw T) (thirdCubeLaw T) := by
  let T := D.groupLift ξ
  have h := thirdCube_transpose_preserves T hE
  exact h.comp ((thirdCube_column_preserves S D ξ hcomp g).comp h)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Set Function
open scoped commutatorElement

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : StationaryIntAction X μ}

/-- A transformation of the root fixing the puncture and preserving the
cube law acts trivially on every recoverable event. -/
theorem CubeCoordinates.fix_recoverable_of_root_map (P : CubeCoordinates T) {f : X → X} (hf : Measurable f)
    {u : P.cube.Space → P.cube.Space} (hu : MeasurePreserving u P.cube.measure P.cube.measure)
    (hroot : ∀ z, P.cube.origin (u z) = f (P.cube.origin z)) (hrest : ∀ z, P.puncture (u z) = P.puncture z)
    {s : Set X} (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s) :
    f ⁻¹' s =ᵐ[μ] s := by
  obtain ⟨hm,t,_,he⟩ := hs
  rw [←P.cube.preserves.map_eq]
  apply (ae_map_iff P.cube.preserves.measurable.aemeasurable ((hf hm).iff hm)).mpr
  filter_upwards [hu.quasiMeasurePreserving.ae he,he] with z h₁ h₂
  change P.cube.origin (u z) ∈ s ↔ P.puncture (u z) ∈ t at h₁
  rw [hroot,hrest] at h₁
  exact h₁.trans h₂.symm

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]

def cubeRootMap (f : X → X) :
    ((X × X) × X × X) × (X × X) × X × X → ((X × X) × X × X) × (X × X) × X × X :=
  Prod.map (Prod.map (Prod.map f id) id) id

/-- The commutator of two edge translations is supported on their unique
common vertex. It preserves the actual third cube law. -/
theorem thirdCube_root_commutator (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hcomp : HasProductSquareComponents S D ξ) (g h : G) :
    let T := D.groupLift ξ
    MeasurePreserving (cubeRootMap (fiberLeft (Y := Y) ⁅g,h⁆)) (fullCubeCoordinates 3 T).cube.measure
      (fullCubeCoordinates 3 T).cube.measure := by
  let T := D.groupLift ξ
  let L (a : G) := thirdCube_column_preserves S D ξ hcomp a
  let R (a : G) := thirdCube_row_preserves S D ξ hE hcomp a
  have ht := (L g).comp ((R h).comp ((L g⁻¹).comp (R h⁻¹)))
  change MeasurePreserving (cubeRootMap (fiberLeft (Y := Y) ⁅g,h⁆)) ((fullCubeCoordinates 3 T).cube.measure : Measure _) (fullCubeCoordinates 3 T).cube.measure
  rw [ergodic_third_cube_eq T hE]
  have he : cubeRootMap (fiberLeft (Y := Y) ⁅g,h⁆) =
      (Prod.map (firstColumn (fiberLeft g)) id) ∘ (Prod.map (firstRow (fiberLeft h)) id) ∘
        (Prod.map (firstColumn (fiberLeft g⁻¹)) id) ∘ (Prod.map (firstRow (fiberLeft h⁻¹)) id) := by
    ext z <;> simp [cubeRootMap,firstColumn,firstRow,fiberLeft,commutatorElement_def,mul_assoc]
  rw [he]
  exact ht

/-- Every individual commutator acts trivially on the quadratic factor
of the normal group model. -/
theorem commutatorElement_fixes_corner_three (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hcomp : HasProductSquareComponents S D ξ)
    (g h : G) {s : Set (Y × G)} (hs : MeasurableSet[cornerFactor 3 (D.groupLift ξ)] s) :
    fiberLeft ⁅g,h⁆ ⁻¹' s =ᵐ[η.prod ξ] s :=
  (fullCubeCoordinates 3 (D.groupLift ξ)).fix_recoverable_of_root_map
    (measurable_fst.prodMk (measurable_const.mul measurable_snd))
    (thirdCube_root_commutator S D ξ hE hcomp g h) (fun _ => rfl) (fun _ => rfl) hs

/-- The entire derived subgroup acts trivially on the quadratic factor;
exceptional null sets may depend on the translating element and the event. -/
theorem commutator_fixes_corner_three (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hcomp : HasProductSquareComponents S D ξ)
    {g : G} (hg : g ∈ commutator G) {s : Set (Y × G)} (hs : MeasurableSet[cornerFactor 3 (D.groupLift ξ)] s) :
    fiberLeft g ⁻¹' s =ᵐ[η.prod ξ] s := by
  let γ := η.prod ξ
  have mp (g : G) : MeasurePreserving (fiberLeft (Y := Y) g) γ γ :=
    (MeasurePreserving.id η).prod (measurePreserving_mul_left ξ g)
  let K : Subgroup G := {
    carrier := {a | fiberLeft a ⁻¹' s =ᵐ[γ] s}
    one_mem' := ae_of_all _ fun z => by simp [fiberLeft]
    mul_mem' := by
      intro a b ha hb
      change fiberLeft a ⁻¹' s =ᵐ[γ] s at ha
      change fiberLeft b ⁻¹' s =ᵐ[γ] s at hb
      change fiberLeft (a*b) ⁻¹' s =ᵐ[γ] s
      filter_upwards [(mp b).quasiMeasurePreserving.ae ha,hb] with z h₁ h₂
      change (z.1,(a*b)*z.2) ∈ s ↔ z ∈ s
      change (z.1,a*(b*z.2)) ∈ s ↔ (z.1,b*z.2) ∈ s at h₁
      rw [mul_assoc]
      exact h₁.trans h₂
    inv_mem' := by
      intro a ha
      change fiberLeft a ⁻¹' s =ᵐ[γ] s at ha
      change fiberLeft a⁻¹ ⁻¹' s =ᵐ[γ] s
      filter_upwards [(mp a⁻¹).quasiMeasurePreserving.ae ha] with z hz
      change (z.1,a*(a⁻¹*z.2)) ∈ s ↔ (z.1,a⁻¹*z.2) ∈ s at hz
      simpa [fiberLeft] using hz.symm }
  have hK : commutator G ≤ K := Subgroup.commutator_le.mpr fun a _ b _ =>
    commutatorElement_fixes_corner_three S D ξ hE hcomp a b hs
  exact hK hg

end

end OddLogChowla

end
