import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeEdgeTranslation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace
open scoped Topology

noncomputable section

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Jointly measurable representatives of iterated twisted Koopman tests
on the individual fibers. -/
def phaseTestIterate (R : X → X) (q : S × X → Circle) (v : X → ℂ) : ℕ → S × X → ℂ
  | 0 => fun z => v z.2
  | k+1 => fun z => (q z:ℂ)*phaseTestIterate R q v k (z.1,R z.2)

theorem phaseTestIterate_measurable {R : X → X} (hR : Measurable R) {q : S × X → Circle} (hq : Measurable q)
    {v : X → ℂ} (hv : Measurable v) (k : ℕ) : Measurable (phaseTestIterate R q v k) := by
  induction k with
  | zero => exact hv.comp measurable_snd
  | succ k ih => exact (measurable_subtype_coe.comp hq).mul (ih.comp (measurable_fst.prodMk (hR.comp measurable_snd)))

theorem phaseTestIterate_ae {R : X → X} (hp : MeasurePreserving R μ μ) {q : S × X → Circle}
    (s : S) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ v : Lp ℂ 2 μ, (U v : X → ℂ) =ᵐ[μ] fun x => (q (s,x):ℂ)*v (R x))
    (v : Lp ℂ 2 μ) (k : ℕ) : ((U^[k] v : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => phaseTestIterate R q v k (s,x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [hU (U^[k] v),hp.quasiMeasurePreserving.ae ih] with x hx hy
    exact hx.trans (congrArg ((q (s,x):ℂ)*·) hy)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev unitaryFixedSpace (U : E ≃ₗᵢ[ℂ] E) :=
  U.toLinearIsometry.toContinuousLinearMap.eqLocus (1 : E →L[ℂ] E)

theorem unitaryMean_tendsto (U : E ≃ₗᵢ[ℂ] E) (v : E) :
    Tendsto (fun N => birkhoffAverage ℂ U id N v) atTop (𝓝 ((unitaryFixedSpace U).starProjection v)) :=
  U.toLinearIsometry.toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection U.toLinearIsometry.norm_toContinuousLinearMap_le v

/-- Every matrix coefficient of the fiber fixed-space projection is measurable
in the parameter. It is the limit of coefficients of explicit finite means. -/
theorem measurable_twisted_fixed_pair {R : X → X} (hp : MeasurePreserving R μ μ) {q : S × X → Circle} (hq : Measurable q)
    (U : S → Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ s (v : Lp ℂ 2 μ), (U s v : X → ℂ) =ᵐ[μ] fun x => (q (s,x):ℂ)*v (R x))
    (w v : Lp ℂ 2 μ) : Measurable (fun s => inner ℂ w ((unitaryFixedSpace (U s)).starProjection v)) := by
  have hmeas (k : ℕ) : Measurable (fun s => inner ℂ w ((U s)^[k] v)) := by
    let t := phaseTestIterate R q v k
    have ht := phaseTestIterate_measurable hp.measurable hq (Lp.stronglyMeasurable v).measurable k
    have hm : Measurable (fun z : S × X => inner ℂ (w z.2) (t z)) :=
      ((Lp.stronglyMeasurable w).measurable.comp measurable_snd).inner ht
    have he (s : S) : inner ℂ w ((U s)^[k] v) = ∫ x, inner ℂ (w x) (t (s,x)) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact (phaseTestIterate_ae hp s (U s) (hU s) v k).mono fun x hx => congrArg (inner ℂ (w x)) hx
    simp_rw [he]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  apply measurable_of_tendsto_metrizable (f := fun N s => inner ℂ w (birkhoffAverage ℂ (U s) id N v))
  · intro N
    simp only [birkhoffAverage,birkhoffSum,id_eq,inner_smul_right,inner_sum]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ => hmeas k)
  · exact tendsto_pi_nhds.mpr fun s => tendsto_const_nhds.inner (unitaryMean_tendsto (U s) v)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Countably many matrix coefficients detect a nontrivial fixed subspace. -/
theorem fixed_unitary_iff_dense_tests (U : E ≃ₗᵢ[ℂ] E) :
    (∃ v : E, v ≠ 0 ∧ U v = v) ↔ ∃ i j : ℕ,
      inner ℂ (denseSeq E i) ((unitaryFixedSpace U).starProjection (denseSeq E j)) ≠ 0 := by
  let D := unitaryFixedSpace U
  let P := D.starProjection
  constructor
  · rintro ⟨v,hv,ht⟩
    by_contra! h
    have hz (j : ℕ) : P (denseSeq E j) = 0 := by
      let w := P (denseSeq E j)
      have hc : IsClosed {u : E | inner ℂ u w = 0} := isClosed_eq (continuous_id.inner continuous_const) continuous_const
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      exact (denseRange_denseSeq E).induction_on (p := fun u => inner ℂ u w = 0) w hc (fun i => h i j)
    have hc : IsClosed {u : E | P u = 0} := isClosed_eq P.continuous continuous_const
    have he := (denseRange_denseSeq E).induction_on (p := fun u => P u = 0) v hc hz
    have hv' : v ∈ D := ht
    exact hv ((D.starProjection_eq_self_iff.mpr hv').symm.trans he)
  · rintro ⟨i,j,h⟩
    refine ⟨P (denseSeq E j),?_,D.starProjection_apply_mem _⟩
    intro he
    exact h (by change inner ℂ _ (P _) = _; rw [he,inner_zero_right])

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] {μ : Measure X} [IsProbabilityMeasure μ]

def HasInvariantPhase (R : X → X) (q : X → Circle) (μ : Measure X) : Prop :=
  ∃ b : X → Circle, Measurable b ∧ ∀ᵐ x ∂μ, b (R x) = q x*b x

theorem invariantPhase_iff_fixed {R : X → X} (hE : Ergodic R μ) (q : X → Circle)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (hU : ∀ v : Lp ℂ 2 μ, (U v : X → ℂ) =ᵐ[μ] fun x => ((q x)⁻¹:Circle)* (v (R x):ℂ)) :
    HasInvariantPhase R q μ ↔ ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧ U v = v := by
  constructor
  · rintro ⟨b,hb,ht⟩
    have hL : MemLp (fun x => (b x:ℂ)) 2 μ := MemLp.of_bound (measurable_subtype_coe.comp hb).aestronglyMeasurable 1 (ae_of_all _ fun x => by simp)
    let v := hL.toLp _
    refine ⟨v,?_,Lp.ext ?_⟩
    · intro he
      have hh := hL.coeFn_toLp
      change (v : X → ℂ) =ᵐ[μ] _ at hh
      rw [he] at hh
      obtain ⟨x,hx⟩ := (hh.symm.trans (Lp.coeFn_zero ℂ 2 μ)).exists
      exact Circle.coe_ne_zero _ hx
    · filter_upwards [hU v,hE.toMeasurePreserving.quasiMeasurePreserving.ae hL.coeFn_toLp,hL.coeFn_toLp,ht] with x hx hy hz h
      change v (R x) = (b (R x):ℂ) at hy
      rw [hx,hy,h,hz,Circle.coe_mul,Circle.coe_inv,←mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_mul]
  · rintro ⟨v,hv,he⟩
    have ht := hU v
    rw [he] at ht
    have hh : ∀ᵐ x ∂μ, v (R x) = (q x:ℂ)*v x := ht.mono fun x hx => by
      simpa only [Circle.coe_inv,←mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul] using (congrArg ((q x:ℂ)*·) hx).symm
    have hn : ¬ (v : X → ℂ) =ᵐ[μ] 0 := fun h => hv (Lp.ext (h.trans (Lp.coeFn_zero ℂ 2 μ).symm))
    obtain ⟨A,b,hA,hpos,hinv,hb,hb'⟩ := local_circle_of_complex_transfer q _ (Lp.stronglyMeasurable v).measurable hn hh
    have hall : ∀ᵐ x ∂μ, x ∈ A := mem_ae_iff.mpr ((hE.toPreErgodic.measure_self_or_compl_eq_zero hA.nullMeasurableSet hinv).resolve_left hpos)
    exact ⟨b,hb,hall.mp hb'⟩

/-- For a jointly measurable family of circle twists, the parameters admitting
a measurable circle coboundary form a Borel set. -/
theorem measurableSet_invariantPhase [StandardBorelSpace X] (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (q : S × X → Circle) (hq : Measurable q) : MeasurableSet {s | HasInvariantPhase (T.shift 1) (fun x => q (s,x)) μ} := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  choose U hU using fun s : S => exists_twisted_unitary T (fun x => (q (s,x))⁻¹) (hq.inv.comp measurable_prodMk_left)
  let d := denseSeq (Lp ℂ 2 μ)
  have hm (i j : ℕ) := measurable_twisted_fixed_pair (T.preserves 1) hq.inv U hU (d i) (d j)
  have he (s : S) : HasInvariantPhase (T.shift 1) (fun x => q (s,x)) μ ↔
      ∃ i j : ℕ, inner ℂ (d i) ((unitaryFixedSpace (U s)).starProjection (d j)) ≠ 0 :=
    (invariantPhase_iff_fixed hE _ (U s) (hU s)).trans (fixed_unitary_iff_dense_tests (U s))
  simp_rw [he,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => (measurableSet_eq_fun (hm i j) measurable_const).compl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Set Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- If a circle phase on the first coordinate is a coboundary on an ergodic
system's product with itself, it is already a coboundary on that system.
An eigenvector visible to the bounded kernel supplies the same scalar for
the ordinary and twisted actions, so dividing the two phases removes it. -/
theorem circle_coboundary_of_product_fst (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (q : X → Circle) (hq : Measurable q) (W : X × X → Circle) (hW : Measurable W)
    (ht : ∀ᵐ z ∂μ.prod μ, W (T.shift 1 z.1,T.shift 1 z.2) = q z.1 * W z) :
    HasInvariantPhase (T.shift 1) q μ := by
  let K := circleProductOperator μ hW
  let f (x : X) := (q x)⁻¹
  let g (_ : X) := (1 : Circle)
  obtain ⟨U,hU⟩ := exists_twisted_unitary T f hq.inv
  obtain ⟨V,hV⟩ := exists_twisted_unitary T g measurable_const
  have hcov : ∀ᵐ z ∂μ.prod μ, W (T.shift 1 z.1,T.shift 1 z.2) = (g z.2/f z.1)*W z := by simpa [g,f] using ht
  have hK := twisted_kernel_intertwines T hW hcov U V hU hV
  obtain ⟨c,v,hKv,hv⟩ := visible_eigenvector_of_bounded_kernel K V.toLinearIsometry.toContinuousLinearMap
    (circleProductOperator_ne_zero hW) (unitary_intertwiner_kernel_square U V K hK) (fun e => circleProductOperator_bessel hW e)
  have hvn : v ≠ 0 := fun h => hKv (by rw [h,map_zero])
  change V v = c • v at hv
  have hp : pullComplex (T.preserves 1) v = c • v := by
    rw [←hv]
    apply Lp.ext
    filter_upwards [pullComplex_apply (T.preserves 1) v,hV v] with x hx hy
    simpa only [g,comp_apply,Circle.coe_one,one_mul] using hx.trans (by simpa [g] using hy.symm : v (T.shift 1 x) = V v x)
  obtain ⟨a,_,ha,hs,_,hm,_,hφ⟩ := koopman_eigenvector_phase T hE v hvn c hp
  have hUK : U (K v) = c • K v := (hK v).trans (by rw [hv,map_smul])
  let b (x : X) := (K v x : ℂ)/(ha x : ℂ)
  have hb : Measurable b := (Lp.stronglyMeasurable (K v)).measurable.div (measurable_subtype_coe.comp hm)
  have hbn : ¬ b =ᵐ[μ] 0 := by
    intro h
    apply hKv
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_zero ℂ 2 μ] with x hx hz
    change K v x / (ha x : ℂ) = 0 at hx
    exact ((div_eq_zero_iff.mp hx).resolve_right (Circle.coe_ne_zero _)).trans hz.symm
  have hbt : ∀ᵐ x ∂μ, b (T.shift 1 x) = (q x:ℂ)*b x := by
    have he := hU (K v)
    rw [hUK] at he
    filter_upwards [he,Lp.coeFn_smul c (K v),hφ] with x hx hy hz
    have h : (↑((q x)⁻¹) : ℂ)*K v (T.shift 1 x) = (a:ℂ)*K v x := hx.symm.trans (hy.trans (by rw [hs]; rfl))
    change (K v (T.shift 1 x))/(ha (T.shift 1 x):ℂ) = (q x:ℂ)*(K v x/(ha x:ℂ))
    rw [hz,Circle.coe_mul]
    rw [Circle.coe_inv] at h
    field_simp [Circle.coe_ne_zero] at h ⊢
    linear_combination h
  obtain ⟨s,u,hsm,hpos,hstab,hu,he⟩ := local_circle_of_complex_transfer q b hb hbn hbt
  have hfull : ∀ᵐ x ∂μ, x ∈ s := mem_ae_iff.mpr ((hE.toPreErgodic.measure_self_or_compl_eq_zero hsm.nullMeasurableSet hstab).resolve_left hpos)
  exact ⟨u,hu,hfull.mp he⟩

/-- The same descent holds on almost every ergodic component when a transfer
is known only on the true relative square of a possibly nonergodic action. -/
theorem ae_component_phase_of_relative_fst (T : StationaryIntAction X μ) (q : X → Circle) (hq : Measurable q)
    (W : X × X → Circle) (hW : Measurable W)
    (ht : ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)), W (T.shift 1 z.1,T.shift 1 z.2) = q z.1 * W z) :
    ∀ᵐ x ∂μ, HasInvariantPhase (T.shift 1) q (ProbabilityTheory.ergodicComponentKernel μ (T.shift 1) x) := by
  have hm := (ae_relativeSquare_iff_component_squares T (measurableSet_eq_fun
    (hW.comp ((T.preserves 1).measurable.prodMap (T.preserves 1).measurable)) ((hq.comp measurable_fst).mul hW))).mp ht
  filter_upwards [hm,ProbabilityTheory.ae_ergodic_ergodicComponentKernel (T.preserves 1)] with x hx hE
  exact circle_coboundary_of_product_fst (T.withInvariantMeasure _ hE.toMeasurePreserving) hE q hq W hW hx

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem exists_lawTest_nonzero_integral (f : X → ℂ) (hf : Integrable f μ) (hn : ¬ f =ᵐ[μ] 0) :
    ∃ s : Finset ℕ, (∫ x in lawTest X s, f x ∂μ) ≠ 0 := by
  by_contra! h
  have huniv : (∫ x, f x ∂μ) = 0 := by simpa [lawTest] using h ∅
  apply hn
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  have hh : ∀ s, MeasurableSet s → (∫ x in s, f x ∂μ) = 0 :=
    MeasurableSpace.induction_on_inter (C := fun s _ => (∫ x in s, f x ∂μ) = 0)
      generateFrom_lawTest isPiSystem_lawTest (by simp) (fun _ ⟨s,hs⟩ => hs ▸ h s)
      (fun t ht he => by rw [setIntegral_compl ht hf,huniv,he,sub_zero])
      (fun t hd hm he => by rw [integral_iUnion hm hd hf.integrableOn]; simp only [he,tsum_zero])
  exact fun s hs _ => hh s hs

omit [StandardBorelSpace X] in
theorem ae_birkhoff_complex (T : X → X) (hE : Ergodic T μ) (f : X → ℂ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have hr : Integrable (Complex.reCLM ∘ f) μ := Complex.reCLM.integrable_comp hf
  have hi : Integrable (Complex.imCLM ∘ f) μ := Complex.imCLM.integrable_comp hf
  filter_upwards [hE.ae_tendsto_birkhoffAverage_integral hr,hE.ae_tendsto_birkhoffAverage_integral hi] with x h₁ h₂
  have hr' (n : ℕ) := map_birkhoffAverage ℝ ℝ Complex.reCLM T f n x
  have hi' (n : ℕ) := map_birkhoffAverage ℝ ℝ Complex.imCLM T f n x
  simp_rw [←hr'] at h₁
  simp_rw [←hi'] at h₂
  have he := h₁.ofReal.add (h₂.ofReal.mul_const Complex.I)
  have hrInt : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := integral_re hf
  have hiInt : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im hf
  simpa only [comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,hrInt,hiInt,Complex.re_add_im] using he

def phaseOrbitProduct (T : X → X) (q : X → Circle) (n : ℕ) (x : X) : Circle :=
  ∏ j ∈ Finset.range n, q (T^[j] x)

omit [StandardBorelSpace X] in
theorem measurable_phaseOrbitProduct {T : X → X} {q : X → Circle} (hT : Measurable T) (hq : Measurable q) (n : ℕ) :
    Measurable (phaseOrbitProduct T q n) :=
  Finset.measurable_prod _ (fun j _ => hq.comp (hT.iterate j))

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem ae_phaseOrbitProduct {T : X → X} (hT : MeasurePreserving T μ μ) (q b : X → Circle)
    (ht : ∀ᵐ x ∂μ, b (T x) = q x * b x) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, b (T^[n] x) = phaseOrbitProduct T q n x * b x := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (hT.iterate n).quasiMeasurePreserving.ae ht] with x hx
  intro n
  induction n with
  | zero => simp [phaseOrbitProduct]
  | succ n ih =>
    rw [Function.iterate_succ_apply',hx,ih]
    simp only [phaseOrbitProduct,Finset.prod_range_succ]
    ac_rfl

/-- A single Borel function, independent of the invariant probability law.
On a component where a transfer exists, it recovers that transfer times
one scalar Fourier coefficient. -/
def phaseTestAverage (T : X → X) (q : X → Circle) (s : Finset ℕ) (n : ℕ) (x : X) : ℂ :=
  (n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, ((phaseOrbitProduct T q j x)⁻¹ : Circle) *
    (lawTest X s).indicator (fun _ => (1:ℂ)) (T^[j] x)

def phaseTestLimit (T : X → X) (q : X → Circle) (s : Finset ℕ) (x : X) : ℂ :=
  limUnder atTop (fun n => phaseTestAverage T q s n x)

theorem measurable_phaseTestLimit {T : X → X} {q : X → Circle} (hT : Measurable T) (hq : Measurable q) (s : Finset ℕ) :
    Measurable (phaseTestLimit T q s) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  exact (measurable_const (a := (n:ℝ)⁻¹)).smul (Finset.measurable_sum _ (fun j _ =>
    (measurable_subtype_coe.comp (measurable_phaseOrbitProduct hT hq j).inv).mul
      ((measurable_const.indicator (measurableSet_lawTest s)).comp (hT.iterate j))))

theorem phaseTestLimit_on_ergodic {T : X → X} (hE : Ergodic T μ) (q b : X → Circle) (hb : Measurable b)
    (ht : ∀ᵐ x ∂μ, b (T x) = q x*b x) (s : Finset ℕ) :
    ∀ᵐ x ∂μ, phaseTestLimit T q s x = (b x : ℂ) * ∫ y in lawTest X s, (↑((b y)⁻¹) : ℂ) ∂μ := by
  let B (x : X) : ℂ := (↑((b x)⁻¹) : ℂ)
  let t := lawTest X s
  let w := t.indicator B
  have hbi : Integrable B μ := memLp_one_iff_integrable.mp (MemLp.of_bound
    (measurable_subtype_coe.comp hb.inv).aestronglyMeasurable 1 (ae_of_all _ fun x => (Circle.norm_coe _).le))
  have hwi : Integrable w μ := hbi.indicator (measurableSet_lawTest s)
  filter_upwards [ae_phaseOrbitProduct hE.toMeasurePreserving q b ht,ae_birkhoff_complex T hE w hwi] with x hx hl
  have hi (n : ℕ) : phaseTestAverage T q s n x = (b x : ℂ) * birkhoffAverage ℝ T w n x := by
    unfold phaseTestAverage birkhoffAverage birkhoffSum
    rw [mul_smul_comm,Finset.mul_sum]
    apply congrArg ((n:ℝ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hy : T^[j] x ∈ t
    · simp only [w,t,Set.indicator_of_mem hy,mul_one,B]
      rw [hx]
      have he (p a : Circle) : p⁻¹ = a*(p*a)⁻¹ := by rw [mul_inv_rev,←mul_assoc,mul_inv_cancel,one_mul]
      exact congrArg (fun u : Circle => (u : ℂ)) (he _ _)
    · simp [w,t,Set.indicator_of_notMem hy]
  have hl' := tendsto_const_nhds (x := (b x : ℂ)) |>.mul hl
  unfold phaseTestLimit
  simp_rw [hi]
  rw [hl'.limUnder_eq,integral_indicator (measurableSet_lawTest s)]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology

noncomputable section

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (σ : Measure S) [IsProbabilityMeasure σ]

def StationaryIntAction.withParameter (T : StationaryIntAction X μ) : StationaryIntAction (S × X) (σ.prod μ) where
  shift k z := (z.1,T.shift k z.2)
  shift_zero z := by simp [T.shift_zero]
  shift_add k l z := by simp [T.shift_add]
  preserves k := (MeasurePreserving.id σ).prod (T.preserves k)

private theorem unitaryMean_ae {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    (U : Lp ℂ 2 ρ ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) (v : Lp ℂ 2 ρ) (F : ℕ → Y → ℂ)
    (h : ∀ k : ℕ, ((U^[k] v : Lp ℂ 2 ρ) : Y → ℂ) =ᵐ[ρ] F k) (N : ℕ) :
    ((birkhoffAverage ℂ U id N v : Lp ℂ 2 ρ) : Y → ℂ) =ᵐ[ρ] fun y => (N:ℂ)⁻¹*∑ k ∈ Finset.range N, F k y := by
  let v' (k : ℕ) : Lp ℂ 2 ρ := U^[k] v
  filter_upwards [Lp.coeFn_smul (N:ℂ)⁻¹ (∑ k ∈ Finset.range N, v' k),Lp.coeFn_finsetSum (Finset.range N) v',
    ae_all_iff.mpr h] with y hsm hsum hy
  change ((N:ℂ)⁻¹ • (∑ k ∈ Finset.range N, v' k) : Lp ℂ 2 ρ) y = _
  rw [hsm]
  change (N:ℂ)⁻¹*((∑ k ∈ Finset.range N, v' k) y) = _
  rw [hsum]
  simp only [Finset.sum_apply]
  exact congrArg ((N:ℂ)⁻¹*·) (Finset.sum_congr rfl fun k _ => hy k)

/-- One product-space projection provides jointly measurable representatives
of the individual fiber projections for almost every parameter. Fubini on a
convergent subsequence identifies each section in probability. -/
theorem exists_measurable_fiber_projection (T : StationaryIntAction X μ) (q : S × X → Circle) (hq : Measurable q)
    (U : S → Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ s (v : Lp ℂ 2 μ), (U s v : X → ℂ) =ᵐ[μ] fun x => (q (s,x):ℂ)*v (T.shift 1 x))
    (v : Lp ℂ 2 μ) : ∃ V : S × X → ℂ, Measurable V ∧
      (∀ᵐ s ∂σ, ∀ᵐ x ∂μ, V (s,x) = (unitaryFixedSpace (U s)).starProjection v x) ∧
      ∀ᵐ z ∂σ.prod μ, V z = (q z:ℂ)*V (z.1,T.shift 1 z.2) := by
  let ρ := σ.prod μ
  let R := T.withParameter σ
  have hsnd : MeasurePreserving Prod.snd ρ μ := measurePreserving_snd
  let w := pullComplex hsnd v
  obtain ⟨L,hL⟩ := exists_twisted_unitary R q hq
  let V := (unitaryFixedSpace L).starProjection w
  have hV : L V = V := (unitaryFixedSpace L).starProjection_apply_mem _
  have hcov := hL V
  rw [hV] at hcov
  refine ⟨V,(Lp.stronglyMeasurable V).measurable,?_,hcov⟩
  let F := phaseTestIterate (T.shift 1) q (v : X → ℂ)
  have hG (k : ℕ) : ((L^[k] w : Lp ℂ 2 ρ) : S × X → ℂ) =ᵐ[ρ] F k := by
    induction k with
    | zero => exact pullComplex_apply hsnd v
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [hL (L^[k] w),(R.preserves 1).quasiMeasurePreserving.ae ih] with z hz he
      exact hz.trans (congrArg ((q z:ℂ)*·) he)
  let A (N : ℕ) (z : S × X) := (N:ℂ)⁻¹ * ∑ k ∈ Finset.range N, F k z
  have hlim : TendstoInMeasure ρ A atTop (V : S × X → ℂ) :=
    (tendstoInMeasure_of_tendsto_Lp (unitaryMean_tendsto L w)).congr_left (unitaryMean_ae L w F hG)
  obtain ⟨j,hj,hj'⟩ := hlim.exists_seq_tendsto_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hj'] with s hs
  have hloc : TendstoInMeasure μ (fun N x => A N (s,x)) atTop ((unitaryFixedSpace (U s)).starProjection v : X → ℂ) :=
    (tendstoInMeasure_of_tendsto_Lp (unitaryMean_tendsto (U s) v)).congr_left
      (unitaryMean_ae (U s) v (fun k x => F k (s,x)) (phaseTestIterate_ae (T.preserves 1) s (U s) (hU s) v))
  obtain ⟨k,hk,hk'⟩ := (hloc.comp hj.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hs,hk'] with x hx hy
  exact tendsto_nhds_unique (hx.comp hk.tendsto_atTop) hy

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace

noncomputable section

theorem circle_arg_mul (c : Circle) (u : ℂ) (hu : u ≠ 0) :
    Circle.exp (Complex.arg ((c:ℂ)*u)) = c*Circle.exp (Complex.arg u) := by
  apply Circle.ext
  apply mul_left_cancel₀ (show (‖u‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hu)
  have h := Complex.norm_mul_exp_arg_mul_I ((c:ℂ)*u)
  have h' := Complex.norm_mul_exp_arg_mul_I u
  rw [norm_mul,Circle.norm_coe,one_mul] at h
  rw [Circle.coe_mul,Circle.coe_exp,Circle.coe_exp]
  calc
    _ = (c:ℂ)*u := h
    _ = _ := by nth_rw 1 [←h']; ring

private theorem full_phase_support {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : X → X} (hE : Ergodic R μ)
    (q : X → Circle) (v : X → ℂ) (hv : Measurable v) (hn : ¬ v =ᵐ[μ] 0)
    (ht : ∀ᵐ x ∂μ, v (R x) = (q x:ℂ)*v x) : ∀ᵐ x ∂μ, v x ≠ 0 := by
  let A := {x | v x ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun hv measurable_const).compl
  have hI : R ⁻¹' A =ᵐ[μ] A := ht.mono fun x hx => by change v (R x) ≠ 0 ↔ v x ≠ 0; simp [hx]
  have hpos : μ A ≠ 0 := fun h => hn ((measure_eq_zero_iff_ae_notMem.mp h).mono fun x hx => not_not.mp hx)
  exact mem_ae_iff.mpr ((hE.toPreErgodic.measure_self_or_compl_eq_zero hA.nullMeasurableSet hI).resolve_left hpos)

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (σ : Measure S) [IsProbabilityMeasure σ]

/-- An a.e. fiberwise circle coboundary over the same ergodic transformation
has a single jointly measurable circle transfer for the product law. -/
theorem joint_circle_coboundary (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (q : S × X → Circle)
    (hq : Measurable q) (hs : ∀ᵐ s ∂σ, HasInvariantPhase (T.shift 1) (fun x => q (s,x)) μ) :
    ∃ b : S × X → Circle, Measurable b ∧ ∀ᵐ z ∂σ.prod μ, b (z.1,T.shift 1 z.2) = q z*b z := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let R (z : S × X) := (z.1,T.shift 1 z.2)
  let d := denseSeq (Lp ℂ 2 μ)
  choose U hU using fun s : S => exists_twisted_unitary T (fun x => (q (s,x))⁻¹) (hq.inv.comp measurable_prodMk_left)
  choose V hV hrow htime using fun j => exists_measurable_fiber_projection σ T (fun z => (q z)⁻¹) hq.inv U hU (d j)
  have ht (j : ℕ) : ∀ᵐ z ∂σ.prod μ, V j (R z) = (q z:ℂ)*V j z := (htime j).mono fun z hz => by
    simpa only [R,Circle.coe_inv,←mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul] using (congrArg ((q z:ℂ)*·) hz).symm
  let A (j : ℕ) := {z | V j z ≠ 0}
  have hA (j : ℕ) : MeasurableSet (A j) := (measurableSet_eq_fun (hV j) measurable_const).compl
  have hcover : ∀ᵐ z ∂σ.prod μ, ∃ j, z ∈ A j := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hs,ae_all_iff.mpr hrow,ae_all_iff.mpr fun j => Measure.ae_ae_of_ae_prod (ht j)] with s hq' hr htz
      obtain ⟨i,j,hpair⟩ := (fixed_unitary_iff_dense_tests (U s)).mp ((invariantPhase_iff_fixed hE _ _ (hU s)).mp hq')
      have hn : ¬ (fun x => V j (s,x)) =ᵐ[μ] 0 := by
        intro h
        have he : (fun x => V j (s,x)) =ᵐ[μ] ((unitaryFixedSpace (U s)).starProjection (d j) : X → ℂ) := hr j
        have hz : (unitaryFixedSpace (U s)).starProjection (d j) = 0 := Lp.ext ((he.symm.trans h).trans (Lp.coeFn_zero ℂ 2 μ).symm)
        exact hpair (by change inner ℂ (d i) ((unitaryFixedSpace (U s)).starProjection (d j)) = 0; rw [hz,inner_zero_right])
      exact (full_phase_support hE _ _ ((hV j).comp measurable_prodMk_left) hn (htz j)).mono fun x hx => ⟨j,hx⟩
    · simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion hA
  apply glue_coboundaries (T := R) q A (fun j z => Circle.exp (Complex.arg (V j z))) hA
    (fun j => Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (hV j))) hcover
  · intro j
    filter_upwards [ht j] with z hz
    change V j (R z) ≠ 0 ↔ V j z ≠ 0
    simp [hz]
  · intro j
    filter_upwards [ht j] with z hz hu
    rw [hz]
    exact circle_arg_mul (q z) _ hu

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def phaseTestIndex : ℕ → Finset ℕ := (exists_surjective_nat (Finset ℕ)).choose
private theorem phaseTestIndex_onto : Surjective phaseTestIndex := (exists_surjective_nat (Finset ℕ)).choose_spec

/-- The same countable orbit test detects a circle coboundary for every
invariant probability law, even when the law has many ergodic components. -/
def phaseTestDomain (T : X → X) (q : X → Circle) : Set X :=
  {x | (∃ j, phaseTestLimit T q (phaseTestIndex j) x ≠ 0) ∧ ∀ j,
    phaseTestLimit T q (phaseTestIndex j) (T x) = (q x : ℂ)*phaseTestLimit T q (phaseTestIndex j) x}

theorem measurableSet_phaseTestDomain {T : X → X} {q : X → Circle} (hT : Measurable T) (hq : Measurable q) :
    MeasurableSet (phaseTestDomain T q) := by
  let U j := phaseTestLimit T q (phaseTestIndex j)
  have hU (j : ℕ) : Measurable (U j) := measurable_phaseTestLimit hT hq _
  change MeasurableSet ({x | ∃ j, U j x ≠ 0} ∩ {x | ∀ j, U j (T x) = (q x : ℂ)*U j x})
  simp only [Set.ofPred_exists,Set.ofPred_forall]
  exact (MeasurableSet.iUnion fun j => (measurableSet_eq_fun (hU j) measurable_const).compl).inter
    (MeasurableSet.iInter fun j => measurableSet_eq_fun ((hU j).comp hT) ((measurable_subtype_coe.comp hq).mul (hU j)))

theorem phaseTestDomain_of_ergodic_phase {T : X → X} (hE : Ergodic T μ) (q : X → Circle)
    (h : HasInvariantPhase T q μ) : ∀ᵐ x ∂μ, x ∈ phaseTestDomain T q := by
  obtain ⟨b,hb,ht⟩ := h
  let B (x : X) : ℂ := (↑((b x)⁻¹) : ℂ)
  let c (j : ℕ) := ∫ x in lawTest X (phaseTestIndex j), B x ∂μ
  let U (j : ℕ) := phaseTestLimit T q (phaseTestIndex j)
  have hBi : Integrable B μ := memLp_one_iff_integrable.mp (MemLp.of_bound
    (measurable_subtype_coe.comp hb.inv).aestronglyMeasurable 1 (ae_of_all _ fun x => (Circle.norm_coe _).le))
  have hBn : ¬ B =ᵐ[μ] 0 := fun hh => by
    obtain ⟨x,hx⟩ := hh.exists
    exact Circle.coe_ne_zero _ hx
  obtain ⟨s,hs⟩ := exists_lawTest_nonzero_integral B hBi hBn
  obtain ⟨j,hj⟩ := phaseTestIndex_onto s
  have hcj : c j ≠ 0 := by simpa only [c,hj] using hs
  have hl : ∀ᵐ x ∂μ, ∀ i, U i x = (b x : ℂ)*c i :=
    ae_all_iff.mpr fun i => phaseTestLimit_on_ergodic hE q b hb ht _
  filter_upwards [hl,hE.toMeasurePreserving.quasiMeasurePreserving.ae hl,ht] with x hx hy htx
  change (∃ i, U i x ≠ 0) ∧ ∀ i, U i (T x) = (q x:ℂ)*U i x
  exact ⟨⟨j,hx j ▸ mul_ne_zero (Circle.coe_ne_zero _) hcj⟩,fun i => by rw [hy,hx,htx,Circle.coe_mul,mul_assoc]⟩

omit [IsProbabilityMeasure μ] in
theorem phase_of_full_phaseTestDomain {T : X → X} (hT : Measurable T) (q : X → Circle) (hq : Measurable q)
    (h : ∀ᵐ x ∂μ, x ∈ phaseTestDomain T q) : HasInvariantPhase T q μ := by
  let U (j : ℕ) := phaseTestLimit T q (phaseTestIndex j)
  let s (j : ℕ) := {x | U j x ≠ 0}
  have hU (j : ℕ) : Measurable (U j) := measurable_phaseTestLimit hT hq _
  have hs (j : ℕ) : MeasurableSet (s j) := (measurableSet_eq_fun (hU j) measurable_const).compl
  let b (j : ℕ) (x : X) := Circle.exp (Complex.arg (U j x))
  have hb (j : ℕ) : Measurable (b j) := Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (hU j))
  exact glue_coboundaries (T := T) q s b hs hb (h.mono fun _ hx => hx.1)
    (fun j => h.mono fun x hx => by
      change U j (T x) ≠ 0 ↔ U j x ≠ 0
      rw [show U j (T x) = (q x:ℂ)*U j x from hx.2 j]; simp)
    (fun j => h.mono fun x hx hu => by
      change Circle.exp (Complex.arg (U j (T x))) = q x * Circle.exp (Complex.arg (U j x))
      rw [show U j (T x) = (q x:ℂ)*U j x from hx.2 j]
      exact circle_arg_mul _ _ hu)

theorem phase_iff_full_phaseTestDomain {T : X → X} (hT : MeasurePreserving T μ μ) (q : X → Circle) (hq : Measurable q) :
    HasInvariantPhase T q μ ↔ ∀ᵐ x ∂μ, x ∈ phaseTestDomain T q := by
  refine ⟨?_,phase_of_full_phaseTestDomain hT.measurable q hq⟩
  rintro ⟨b,hb,ht⟩
  have hm := measurableSet_eq_fun (hb.comp hT.measurable) (hq.mul hb)
  nth_rw 1 [←ergodicComponentKernel_comp_self μ T]
  apply (Measure.ae_comp_iff (p := fun x => x ∈ phaseTestDomain T q) (measurableSet_phaseTestDomain hT.measurable hq)).mpr
  have htc := (Measure.ae_comp_iff (p := fun x => b (T x) = q x*b x) hm).mp (show ∀ᵐ x ∂(ergodicComponentKernel μ T) ∘ₘ μ, b (T x) = q x*b x by rw [ergodicComponentKernel_comp_self]; exact ht)
  filter_upwards [htc,ae_ergodic_ergodicComponentKernel hT] with y hy he
  exact phaseTestDomain_of_ergodic_phase he q ⟨b,hb,hy⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable circle phase which is a coboundary separately on almost
every ergodic component admits one measurable transfer on the original space.
The candidates are canonical Birkhoff limits against a countable generating
family. Thus no measurable choice of the component transfers is assumed. -/
theorem phase_of_ae_component_phase {T : X → X} (hT : MeasurePreserving T μ μ) (q : X → Circle) (hq : Measurable q)
    (hcomp : ∀ᵐ x ∂μ, HasInvariantPhase T q (ergodicComponentKernel μ T x)) : HasInvariantPhase T q μ := by
  apply phase_of_full_phaseTestDomain hT.measurable q hq
  nth_rw 1 [←ergodicComponentKernel_comp_self μ T]
  apply (Measure.ae_comp_iff (p := fun x => x ∈ phaseTestDomain T q) (measurableSet_phaseTestDomain hT.measurable hq)).mpr
  filter_upwards [hcomp,ae_ergodic_ergodicComponentKernel hT] with y hy he
  exact phaseTestDomain_of_ergodic_phase he q hy

/-- A first-coordinate coboundary on a true relative square descends to
its underlying probability system, including when the latter is nonergodic. -/
theorem relativeSquare_phase_fst (T : StationaryIntAction X μ) (q : X → Circle) (hq : Measurable q)
    (W : X × X → Circle) (hW : Measurable W)
    (ht : ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)), W (T.shift 1 z.1,T.shift 1 z.2) = q z.1 * W z) :
    HasInvariantPhase (T.shift 1) q μ :=
  phase_of_ae_component_phase (T.preserves 1) q hq (ae_component_phase_of_relative_fst T q hq W hW ht)

end

end OddLogChowla

end
