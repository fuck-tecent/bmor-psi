import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover

section

namespace OddLogChowla

open Function Set Metric Topology TopologicalSpace MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℝ E

/-- Bounded rational-linear evaluations on a dense rational subspace
determine a real functional in the compact weak-star ball. -/
theorem extend_dense_weak_test (D : Submodule ℚ E) (hd : DenseRange ((↑) : D → E)) (f : D →ₗ[ℚ] ℝ)
    (hf : ∀ d, |f d| ≤ ‖d‖) : ∃ b : WeakTestBall E, ∀ d : D, b.val d.val = f d := by
  let e := D.subtypeL
  let v := f.mkContinuous 1 (fun d => by simpa only [Real.norm_eq_abs,one_mul] using hf d)
  let w := v.extend e
  have he (d : D) : w d.val = f d := v.extend_eq (e := e) hd isUniformEmbedding_subtype_val.isUniformInducing d
  let h := w.toLinearMap.toAddMonoidHom.toRealLinearMap w.continuous
  have hh (d : D) : h d.val = f d := he d
  have hb (x : E) : ‖h x‖ ≤ ‖x‖ := isClosed_property hd (isClosed_le h.continuous.norm continuous_norm)
    (fun d => by rw [hh,Real.norm_eq_abs]; exact hf d) x
  refine ⟨⟨StrongDual.toWeakDual h,mem_closedBall_zero_iff.mpr (h.opNorm_le_bound zero_le_one
    (fun x => by simpa only [one_mul] using hb x))⟩,hh⟩

/-- A countable rational test space dense in the entire real space. -/
def countableRationalTests [SeparableSpace E] := Submodule.span ℚ (range (denseSeq E))

instance [SeparableSpace E] : Countable (countableRationalTests (E := E)) :=
  inferInstanceAs (Countable (Submodule.span ℚ (range (denseSeq E))))

theorem dense_countableRationalTests [SeparableSpace E] : DenseRange ((↑) : countableRationalTests (E := E) → E) := by
  apply (denseRange_denseSeq E).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨denseSeq E n,Submodule.subset_span (mem_range_self n)⟩,rfl⟩

/-- Countably many evaluations on a dense test space detect
measurability of a functional valued in the whole compact dual ball. -/
theorem measurable_weakTestBall_of_dense_evals {X : Type*} [MeasurableSpace X]
    [MeasurableSpace (WeakTestBall E)] [BorelSpace (WeakTestBall E)]
    (D : Submodule ℚ E) [Countable D] (hd : DenseRange ((↑) : D → E)) (b : X → WeakTestBall E)
    (he : ∀ d : D, Measurable (fun x => (b x).val d.val)) : Measurable b := by
  let i (v : WeakTestBall E) (d : D) := v.val d.val
  have hc : Continuous i := continuous_pi (fun d => (WeakDual.eval_continuous d.val).comp continuous_subtype_val)
  have hinj : Injective i := by
    intro v w h
    apply Subtype.ext
    apply DFunLike.ext'
    exact hd.equalizer v.val.continuous w.val.continuous (funext (fun d => congrFun h d))
  have hem := hc.isClosedEmbedding hinj
  apply hem.measurableEmbedding.measurable_comp_iff.mp
  change Measurable (fun x => fun d : D => (b x).val d.val)
  exact Measurable.of_eval he

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Metric Topology TopologicalSpace MeasureTheory

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [MeasurableSpace (WeakTestBall E)] [BorelSpace (WeakTestBall E)]

local instance : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℝ E

/-- An operator with an essential bound on each individual test admits
a Borel weak-star kernel. Its evaluation realizes the given L² vector
almost everywhere for each fixed test in the entire Banach space. -/
theorem measurable_weak_test_kernel (T : E →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ v, ∀ᵐ x ∂μ, |T v x| ≤ ‖v‖) :
    ∃ b : X → WeakTestBall E, Measurable b ∧ ∀ v : E, ∀ᵐ x ∂μ, (b x).val v = T v x := by
  classical
  let D := countableRationalTests (E := E)
  let _ : Countable D := inferInstanceAs (Countable (countableRationalTests (E := E)))
  have hd : DenseRange ((↑) : D → E) := dense_countableRationalTests
  let r (d : D) := (⇑(T d.val) : X → ℝ)
  have hr (d : D) : Measurable (r d) := (Lp.stronglyMeasurable (T d.val)).measurable
  have ha (d e : D) : ∀ᵐ x ∂μ, r (d+e) x = r d x+r e x := by
    change ⇑(T (d.val+e.val)) =ᵐ[μ] ⇑(T d.val)+⇑(T e.val)
    rw [map_add]
    exact Lp.coeFn_add _ _
  have hs (q : ℚ) (d : D) : ∀ᵐ x ∂μ, r (q • d) x = q • r d x := by
    change ∀ᵐ x ∂μ, T ((q:ℝ) • d.val) x = q • T d.val x
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (q:ℝ) (T d.val)] with x hx
    exact hx.trans (ratCast_smul_eq ℝ ℚ q (T d.val x))
  let P (x : X) := (∀ d e, r (d+e) x = r d x + r e x) ∧
    (∀ (q : ℚ) d, r (q • d) x = q • r d x) ∧ ∀ d : D, |r d x| ≤ ‖d‖
  have hP : ∀ᵐ x ∂μ, P x := (ae_all_iff.mpr (fun d => ae_all_iff.mpr (ha d))).and
    ((ae_all_iff.mpr (fun q => ae_all_iff.mpr (hs q))).and (ae_all_iff.mpr (fun d : D => hT d.val)))
  obtain ⟨N,hbad,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hgood {x : X} (hx : x ∉ N) : P x := not_not.mp (fun h => hx (hbad h))
  let v (x : ↥(Nᶜ)) : D →ₗ[ℚ] ℝ := {
    toFun := fun d => r d x.val
    map_add' := (hgood x.property).1
    map_smul' := (hgood x.property).2.1 }
  choose w hw using fun x : ↥(Nᶜ) => extend_dense_weak_test D hd (v x) (hgood x.property).2.2
  let zeroBall : WeakTestBall E := ⟨0,mem_closedBall_zero_iff.mpr (by change ‖(0 : StrongDual ℝ E)‖ ≤ 1; simp)⟩
  let b (x : X) := if h : x ∈ Nᶜ then w ⟨x,h⟩ else zeroBall
  have hbd (x : X) (hx : x ∈ Nᶜ) (d : D) : (b x).val d.val = r d x := by
    change (if h : x ∈ Nᶜ then w ⟨x,h⟩ else zeroBall).val d.val = _
    rw [dite_eq_left hx]
    exact hw ⟨x,hx⟩ d
  have hb (d : D) : Measurable (fun x => (b x).val d.val) := by
    have he : (fun x => (b x).val d.val) = (Nᶜ).indicator (r d) := by
      funext x
      by_cases hx : x ∈ Nᶜ
      · rw [indicator_of_mem hx,hbd x hx d]
      · simp only [b,dite_eq_right hx,indicator_of_notMem hx,zeroBall]
        rfl
    rw [he]
    exact (hr d).indicator hN.compl
  refine ⟨b,measurable_weakTestBall_of_dense_evals D hd b hb,fun z => ?_⟩
  have hdiff (d : D) : ∀ᵐ x ∂μ, |r d x-T z x| ≤ ‖d.val-z‖ := by
    have h := hT (d.val-z)
    rw [map_sub] at h
    filter_upwards [h,Lp.coeFn_sub (T d.val) (T z)] with x hx he
    simpa only [he,Pi.sub_apply] using hx
  have hNc : ∀ᵐ x ∂μ, x ∈ Nᶜ := by simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using hnull
  filter_upwards [hNc,ae_all_iff.mpr hdiff] with x hx hxD
  have hall (v : E) : |(b x).val v-T z x| ≤ ‖v-z‖ :=
    isClosed_property hd (isClosed_le (((b x).val.continuous.sub continuous_const).abs) ((continuous_id.sub continuous_const).norm))
      (fun d => by
        change |(b x).val d.val-T z x| ≤ ‖d.val-z‖
        rw [hbd x hx d]
        exact hxD d) v
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self,norm_zero] using hall z))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Topology TopologicalSpace

noncomputable section

variable {G X E : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]

/-- It suffices to check covariance separately at each test. A countable
dense family promotes it to equality of the two whole dual vectors,
on one conull set for each group element. -/
theorem weak_test_kernel_equivariant (A : MeasuredGroupRepresentatives G X μ)
    (U : G → E →ₗᵢ[ℝ] E) (T : E →L[ℝ] Lp ℝ 2 μ)
    (hcov : ∀ g v, A.realKoopman g (T v) = T (U g v))
    (b : X → WeakTestBall E) (hb : ∀ v, ∀ᵐ x ∂μ, (b x).val v = T v x) (g : G) :
    ∀ᵐ x ∂μ, b (A.act g x) = weakTestMove U g (b x) := by
  have hg (v : E) : ∀ᵐ x ∂μ, (b (A.act g x)).val v = (b x).val (U g⁻¹ v) := by
    have he : ∀ᵐ x ∂μ, (A.realKoopman g⁻¹ (T v)) x = T v (A.act g x) := by
      change ⇑(Lp.compMeasurePreserving (A.act g⁻¹⁻¹) (A.preserves g⁻¹⁻¹) (T v)) =ᵐ[μ] (⇑(T v)) ∘ A.act g
      rw [inv_inv]
      exact Lp.coeFn_compMeasurePreserving (T v) (A.preserves g)
    rw [hcov] at he
    filter_upwards [(A.preserves g).quasiMeasurePreserving.ae (hb v),he,hb (U g⁻¹ v)] with x h1 h2 h3
    exact h1.trans (h2.symm.trans h3.symm)
  filter_upwards [ae_all_iff.mpr (fun n => hg (denseSeq E n))] with x hx
  apply Subtype.ext
  apply DFunLike.ext'
  exact (denseRange_denseSeq E).equalizer (b (A.act g x)).val.continuous
    (weakTestMove U g (b x)).val.continuous (funext hx)

variable [MeasurableSpace G] [MeasurableMul G] (m : Measure G) [m.IsMulLeftInvariant]

theorem leftHaarTest_one (v : Lp ℝ 1 m) : leftHaarTest m 1 v = v := by
  apply Lp.ext
  simpa only [inv_one,one_mul] using leftHaarTest_ae m 1 v

/-- The strict action on the entire compact ball associated with Haar tests. -/
abbrev haarWeakTestAction : MulAction G (WeakTestBall (Lp ℝ 1 m)) :=
  weakTestBallAction _ (leftHaarTest_one m) (leftHaarTest_mul m)

variable [TopologicalSpace G] [SecondCountableTopology G] [BorelSpace G] [SFinite m]
  [IsFiniteMeasure μ] [MeasurableSpace (WeakTestBall (Lp ℝ 1 m))] [BorelSpace (WeakTestBall (Lp ℝ 1 m))]

/-- A bounded strongly continuous Koopman orbit has a Borel coding into
a compact ball. All tests represent the smoothed orbit, and for every
group element the coding intertwines its representative almost everywhere. -/
theorem MeasuredGroupRepresentatives.exists_weak_orbit_code (A : MeasuredGroupRepresentatives G X μ)
    (v : Lp ℝ 2 μ) (hv : ∀ᵐ x ∂μ, |v x| ≤ 1) (hc : Continuous (fun g => A.realKoopman g v)) :
    ∃ b : X → WeakTestBall (Lp ℝ 1 m), Measurable b ∧
      (∀ ψ, ∀ᵐ x ∂μ, (b x).val ψ = l2OrbitIntegral m (fun g => A.realKoopman g v) ψ x) ∧
      ∀ g, ∀ᵐ x ∂μ, b (A.act g x) = weakTestMove (leftHaarTest m) g (b x) := by
  let _ : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let T := l2OrbitIntegralCLM m (fun g => A.realKoopman g v) hc.aestronglyMeasurable ‖v‖
    (ae_of_all _ (fun g => ((A.realKoopman g).norm_map v).le))
  obtain ⟨b,hb,he⟩ := measurable_weak_test_kernel T (A.smoothing_bound m v hc hv)
  exact ⟨b,hb,he,weak_test_kernel_equivariant A _ T (fun g => A.smoothing_covariant m g v) b he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Metric Topology
open scoped ENNReal

noncomputable section

variable {G X : Type*} [MeasurableSpace X] {μ : Measure X}
  [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [IsLocallyFiniteMeasure m] [m.IsOpenPosMeasure]

/-- Normalized indicators of compact neighborhoods recover any value
of a continuous Hilbert-space-valued orbit in the L² norm. -/
theorem mem_closure_range_l2OrbitIntegral (F : G → Lp ℝ 2 μ) (hF : Continuous F) (a : G) :
    F a ∈ closure (range (l2OrbitIntegral m F)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hnear : F ⁻¹' ball (F a) (ε/2) ∈ 𝓝 a := hF.continuousAt (ball_mem_nhds _ (half_pos hε))
  obtain ⟨K,hKa,hsub,hK⟩ := local_compact_nhds hnear
  have hfin : m K < ∞ := hK.measure_lt_top
  have hpos : 0 < m.real K := ENNReal.toReal_pos (m.measure_pos_of_mem_nhds hKa).ne' hfin.ne
  let c := (m.real K)⁻¹
  let ψ : Lp ℝ 1 m := indicatorConstLp 1 hK.measurableSet hfin.ne c
  refine ⟨l2OrbitIntegral m F ψ,mem_range_self _,?_⟩
  have hψ : (⇑ψ : G → ℝ) =ᵐ[m] K.indicator (fun _ => c) := indicatorConstLp_coeFn
  have hsm : l2OrbitIntegral m F ψ = c • ∫ g in K, F g ∂m := by
    unfold l2OrbitIntegral
    rw [←integral_smul,←integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards [hψ] with g hg
    by_cases h : g ∈ K <;> simp [hg,h]
  have hsubint : l2OrbitIntegral m F ψ - F a = c • ∫ g in K, F g - F a ∂m := by
    rw [hsm,integral_sub (hF.continuousOn.integrableOn_compact hK)
      (integrableOn_const hfin.ne),setIntegral_const,smul_sub,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  have hb : ‖∫ g in K, F g - F a ∂m‖ ≤ (ε/2)*m.real K :=
    norm_setIntegral_le_of_norm_le_const hfin (fun g hg => by
      simpa only [←dist_eq_norm] using (mem_ball.mp (hsub hg)).le)
  rw [dist_comm,dist_eq_norm,hsubint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  calc
    _ ≤ c * ((ε/2)*m.real K) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = ε/2 := by dsimp only [c]; field_simp
    _ < ε := half_lt_self hε

variable [Group G]

omit [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem MeasuredGroupRepresentatives.realKoopman_one (A : MeasuredGroupRepresentatives G X μ) (v : Lp ℝ 2 μ) :
    A.realKoopman 1 v = v := by
  apply Lp.ext
  change ⇑(Lp.compMeasurePreserving (A.act (1:G)⁻¹) (A.preserves (1:G)⁻¹) v) =ᵐ[μ] ⇑v
  rw [inv_one]
  filter_upwards [Lp.coeFn_compMeasurePreserving v (A.preserves 1),A.one_ae] with x hx h
  exact hx.trans (congrArg v h)

/-- Shrinking Haar tests recover the original observable from its
smoothed orbit, even when the group action has only a.e. laws. -/
theorem MeasuredGroupRepresentatives.mem_closure_range_smoothing (A : MeasuredGroupRepresentatives G X μ)
    (v : Lp ℝ 2 μ) (hc : Continuous (fun g => A.realKoopman g v)) :
    v ∈ closure (range (l2OrbitIntegral m (fun g => A.realKoopman g v))) := by
  simpa only [A.realKoopman_one] using mem_closure_range_l2OrbitIntegral m _ hc 1

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology MeasureTheory

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace (WeakTestBall E)] [BorelSpace (WeakTestBall E)]

/-- The L² closure of the realized tests is observable on the compact
code. A single pointwise subsequence supplies a Borel real decoder. -/
theorem recover_weak_test_observable (T : E → Lp ℝ 2 μ) (b : X → WeakTestBall E)
    (he : ∀ ψ, ∀ᵐ x ∂μ, (b x).val ψ = T ψ x) (v : Lp ℝ 2 μ) (hv : v ∈ closure (range T)) :
    ∃ d : WeakTestBall E → ℝ, Measurable d ∧ d ∘ b =ᵐ[μ] ⇑v := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose ψ hψ using hs
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let d (z : WeakTestBall E) := limsup (fun n => z.val (ψ (k n))) atTop
  refine ⟨d,Measurable.limsup (fun n => ((WeakDual.eval_continuous (ψ (k n))).comp continuous_subtype_val).measurable),?_⟩
  filter_upwards [hk,ae_all_iff.mpr (fun n => he (ψ (k n)))] with x hx hxe
  change limsup (fun n => (b x).val (ψ (k n))) atTop = v x
  simpa only [hxe,hψ] using (show Tendsto (fun n => s (k n) x) atTop (𝓝 (v x)) from hx).limsup_eq

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsHaarMeasure] [SFinite m] [StandardBorelSpace X] [IsProbabilityMeasure μ]
  [MeasurableSpace (WeakTestBall (Lp ℝ 1 m))] [BorelSpace (WeakTestBall (Lp ℝ 1 m))]

/-- One bounded injective standard Borel observable suffices for a
spatial model. The map back is defined on every compact test vector and
is a left inverse of the orbit coding almost everywhere. -/
theorem MeasuredGroupRepresentatives.exists_spatial_weak_orbit_code (A : MeasuredGroupRepresentatives G X μ)
    (hc : ∀ v : Lp ℝ 2 μ, Continuous (fun g => A.realKoopman g v)) :
    ∃ b : X → WeakTestBall (Lp ℝ 1 m), Measurable b ∧
      (∀ g, ∀ᵐ x ∂μ, b (A.act g x) = weakTestMove (leftHaarTest m) g (b x)) ∧
      ∃ r : WeakTestBall (Lp ℝ 1 m) → X, Measurable r ∧ r ∘ b =ᵐ[μ] id := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let f (x : X) := Real.sigmoid (embeddingReal X x)
  have hf : MeasurableEmbedding f := (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
    (measurableEmbedding_sigmoid_comp_embeddingReal X)
  have hbound (x : X) : |f x| ≤ 1 := (abs_of_nonneg (Real.sigmoid_nonneg _)) ▸ Real.sigmoid_le_one _
  have hi : MemLp f 2 μ := MemLp.of_bound hf.measurable.aestronglyMeasurable 1 (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs]
    exact hbound x))
  let v := hi.toLp f
  have hv : ∀ᵐ x ∂μ, |v x| ≤ 1 := hi.coeFn_toLp.mono (fun x hx => hx.symm ▸ hbound x)
  obtain ⟨b,hb,he,hg⟩ := A.exists_weak_orbit_code m v hv (hc v)
  obtain ⟨d,hd,hdx⟩ := recover_weak_test_observable _ b he v (A.mem_closure_range_smoothing m v (hc v))
  obtain ⟨r,hr,hrf⟩ := hf.exists_measurable_extend (measurable_id : Measurable (id : X → X)) (fun _ => inferInstance)
  refine ⟨b,hb,hg,r ∘ d,hr.comp hd,?_⟩
  filter_upwards [hdx,hi.coeFn_toLp] with x h1 h2
  exact (congrArg r (h1.trans h2)).trans (congrFun hrf x)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A continuous projection of an actual compactly supported law carries
its support onto the entire projected support. -/
theorem compact_image_measure_support (μ : Measure X) (f : C(X,Y)) : (μ.map f).support = f '' μ.support := by
  have hc : IsClosed (f '' μ.support) := (μ.isClosed_support.isCompact.image f.continuous).isClosed
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hc
    apply (ae_map_iff f.measurable.aemeasurable hc.measurableSet).mpr
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae] with x hx
    exact mem_image_of_mem f hx
  · rintro _ ⟨x,hx,rfl⟩
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    exact ((Measure.mem_support_iff_forall _).mp hx (f ⁻¹' U) (f.continuous.continuousAt.preimage_mem_nhds hU)).trans_le
      (Measure.le_map_apply f.measurable.aemeasurable U)

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [MulAction G X]

/-- Homogeneity of the actual measure support and the projected coset
support force equality of the algebraic projected subgroup with the whole
horizontal subgroup, including all finite components. -/
theorem subgroup_image_of_homogeneous_support (μ : Measure X) (f : C(X,K)) (p : G →* K)
    (S : Subgroup G) (D : Subgroup K) (z : X)
    (he : ∀ g : G, f (g • z) = p g*f z)
    (ho : μ.support = Set.range (fun g : S => g.val • z))
    (hd : (μ.map f).support = Set.range (fun k : D => k.val*f z)) : S.map p = D := by
  have eq := (compact_image_measure_support μ f).symm.trans hd
  rw [ho] at eq
  apply SetLike.ext
  intro k
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hm : p g*f z ∈ f '' Set.range (fun g : S => g.val • z) := ⟨g • z,⟨⟨g,hg⟩,rfl⟩,he g⟩
    obtain ⟨d,hd'⟩ := eq ▸ hm
    exact (mul_right_cancel hd' : d.val = p g) ▸ d.property
  · intro hk
    have hm : k*f z ∈ Set.range (fun d : D => d.val*f z) := ⟨⟨k,hk⟩,rfl⟩
    rw [←eq] at hm
    obtain ⟨y,⟨g,rfl⟩,h⟩ := hm
    exact ⟨g.val,g.property,mul_right_cancel ((he g.val).symm.trans h)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology MeasureTheory

noncomputable section

variable {X W G : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [CompactSpace W]
  [MeasurableSpace W] [BorelSpace W]

/-- A compact-valued code can be represented inside its actual closed
support. Its law there has full support and the inclusion preserves law. -/
theorem exists_full_support_code (b : X → W) (hb : Measurable b) :
    ∃ k : X → (μ.map b).support, Measurable k ∧ (fun x => (k x).val) =ᵐ[μ] b ∧
      MeasurePreserving ((↑) : (μ.map b).support → W) (μ.map k) (μ.map b) ∧
      (μ.map k).IsOpenPosMeasure := by
  classical
  let ν := μ.map b
  have hs : MeasurableSet ν.support := ν.isClosed_support.measurableSet
  have hm : ∀ᵐ x ∂μ, b x ∈ ν.support := (ae_map_iff hb.aemeasurable hs).mp ν.support_mem_ae
  obtain ⟨x₀,h₀⟩ := hm.exists
  let f : X → W := (b ⁻¹' ν.support).piecewise b (fun _ => b x₀)
  have hf : Measurable f := hb.piecewise (hb hs) measurable_const
  have hfs (x : X) : f x ∈ ν.support := by
    by_cases hx : b x ∈ ν.support
    · simpa only [f,piecewise_eq_of_mem _ _ _ (show x ∈ b ⁻¹' ν.support from hx)] using hx
    · simpa only [f,piecewise_eq_of_notMem _ _ _ (show x ∉ b ⁻¹' ν.support from hx)] using h₀
  let k (x : X) : ν.support := ⟨f x,hfs x⟩
  have hk : Measurable k := hf.subtype_mk
  have he : (fun x => (k x).val) =ᵐ[μ] b := by
    filter_upwards [hm] with x hx
    change (b ⁻¹' ν.support).piecewise b (fun _ => b x₀) x = b x
    exact piecewise_eq_of_mem _ _ _ (show x ∈ b ⁻¹' ν.support from hx)
  have hp : MeasurePreserving ((↑) : ν.support → W) (μ.map k) ν :=
    ⟨measurable_subtype_coe,(Measure.map_map measurable_subtype_coe hk).trans (Measure.map_congr he)⟩
  let _ : CompactSpace ν.support := isCompact_iff_compactSpace.mp ν.isClosed_support.isCompact
  have him := compact_image_measure_support (μ.map k) (⟨Subtype.val,continuous_subtype_val⟩ : C(ν.support,W))
  change ((μ.map k).map Subtype.val).support = Subtype.val '' (μ.map k).support at him
  rw [hp.map_eq] at him
  refine ⟨k,hk,he,hp,⟨fun U hU hne => ?_⟩⟩
  obtain ⟨z,hz⟩ := hne
  have hzi : (z:W) ∈ Subtype.val '' (μ.map k).support := by rw [←him]; exact z.property
  obtain ⟨z',hz',heq⟩ := hzi
  have hs' : z ∈ (μ.map k).support := (Subtype.ext heq : z' = z) ▸ hz'
  exact ((Measure.mem_support_iff_forall _).mp hs' U (hU.mem_nhds hz)).ne'

variable [Group G] [TopologicalSpace G] [MulAction G W] [ContinuousSMul G W]

omit [IsProbabilityMeasure μ] [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- The law of a measurable equivariant code is invariant under every
strict group element on the target. -/
theorem preserve_code_law (A : MeasuredGroupRepresentatives G X μ) (b : X → W) (hb : Measurable b)
    (he : ∀ g, ∀ᵐ x ∂μ, b (A.act g x) = g • b x) (g : G) :
    MeasurePreserving (fun z : W => g • z) (μ.map b) (μ.map b) := by
  have hg := (continuous_const_smul g : Continuous (fun z : W => g • z)).measurable
  refine ⟨hg,?_⟩
  have hgb : (fun z : W => g • z) ∘ b =ᵐ[μ] b ∘ A.act g := (he g).mono (fun _ hx => hx.symm)
  exact (Measure.map_map hg hb).trans ((Measure.map_congr hgb).trans
    ((Measure.map_map hb (A.preserves g).measurable).symm.trans (congrArg (Measure.map b) (A.preserves g).map_eq)))

/-- Invariance of a compact law gives an actual action on its support
at every group element and every support point. -/
theorem smul_mem_support_of_preserves (ν : Measure W)
    (hv : ∀ g : G, MeasurePreserving (fun z : W => g • z) ν ν) (g : G) {z : W} (hz : z ∈ ν.support) :
    g • z ∈ ν.support := by
  have him := compact_image_measure_support ν (⟨_,continuous_const_smul g⟩ : C(W,W))
  change (ν.map (fun z : W => g • z)).support = (fun z : W => g • z) '' ν.support at him
  rw [(hv g).map_eq] at him
  rw [him]
  exact mem_image_of_mem (fun y : W => g • y) hz

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology MeasureTheory TopologicalSpace

noncomputable section

variable {G Y : Type} {X : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace X] {μ : Measure X}
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] {η : Measure Y}

/-- A compact spatial realization over the given base, with a jointly
continuous point action, full-support invariant law and measured inverse.
The projection to the original base is continuous, onto and equivariant. -/
structure RelativeCompactOrbitModel (A : MeasuredGroupRepresentatives G X μ) (p : X → Y) (η : Measure Y) where
  Space : Type
  [topology : TopologicalSpace Space]
  [metrizable : MetrizableSpace Space]
  [compact : CompactSpace Space]
  [measurable : MeasurableSpace Space]
  [borel : BorelSpace Space]
  [action : MulAction G Space]
  [continuousAction : ContinuousSMul G Space]
  law : Measure Space
  [probability : IsProbabilityMeasure law]
  [fullSupport : law.IsOpenPosMeasure]
  invariant : ∀ g : G, MeasurePreserving (fun k : Space => g • k) law law
  code : X → Space
  preserves : MeasurePreserving code μ law
  equivariant : ∀ g, ∀ᵐ x ∂μ, code (A.act g x) = g • code x
  readout : Space → X
  readout_measurable : Measurable readout
  decode : readout ∘ code =ᵐ[μ] id
  encode : code ∘ readout =ᵐ[law] id
  project : C(Space,Y)
  onto : Surjective project
  project_law : MeasurePreserving project law η
  project_equivariant : ∀ (g : G) (k : Space), project (g • k) = g • project k
  project_code : project ∘ code =ᵐ[μ] p

instance RelativeCompactOrbitModel.topologyInstance.{proofLevel1} :
    {G Y : Type} → {X : Type proofLevel1} → [_inst : Group G] → [_inst_1 : TopologicalSpace G] → [_inst_2 : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → [_inst_3 : TopologicalSpace Y] → [_inst_4 : MeasurableSpace Y] → [_inst_5 : MulAction G Y] → {A : MeasuredGroupRepresentatives G X μ} → {p : X → Y} → {η : MeasureTheory.Measure Y} → (self : RelativeCompactOrbitModel A p η) → TopologicalSpace self.Space := @RelativeCompactOrbitModel.topology
instance RelativeCompactOrbitModel.metrizableInstance.{proofLevel1} :
    ∀ {G Y : Type} {X : Type proofLevel1} [_inst : Group G] [_inst_1 : TopologicalSpace G] [_inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [_inst_3 : TopologicalSpace Y] [_inst_4 : MeasurableSpace Y] [_inst_5 : MulAction G Y] {A : MeasuredGroupRepresentatives G X μ} {p : X → Y} {η : MeasureTheory.Measure Y} (self : RelativeCompactOrbitModel A p η), TopologicalSpace.MetrizableSpace self.Space := @RelativeCompactOrbitModel.metrizable
instance RelativeCompactOrbitModel.compactInstance.{proofLevel1} :
    ∀ {G Y : Type} {X : Type proofLevel1} [_inst : Group G] [_inst_1 : TopologicalSpace G] [_inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [_inst_3 : TopologicalSpace Y] [_inst_4 : MeasurableSpace Y] [_inst_5 : MulAction G Y] {A : MeasuredGroupRepresentatives G X μ} {p : X → Y} {η : MeasureTheory.Measure Y} (self : RelativeCompactOrbitModel A p η), CompactSpace self.Space := @RelativeCompactOrbitModel.compact
instance RelativeCompactOrbitModel.measurableInstance.{proofLevel1} :
    {G Y : Type} → {X : Type proofLevel1} → [_inst : Group G] → [_inst_1 : TopologicalSpace G] → [_inst_2 : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → [_inst_3 : TopologicalSpace Y] → [_inst_4 : MeasurableSpace Y] → [_inst_5 : MulAction G Y] → {A : MeasuredGroupRepresentatives G X μ} → {p : X → Y} → {η : MeasureTheory.Measure Y} → (self : RelativeCompactOrbitModel A p η) → MeasurableSpace self.Space := @RelativeCompactOrbitModel.measurable
instance RelativeCompactOrbitModel.borelInstance.{proofLevel1} :
    ∀ {G Y : Type} {X : Type proofLevel1} [_inst : Group G] [_inst_1 : TopologicalSpace G] [_inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [_inst_3 : TopologicalSpace Y] [_inst_4 : MeasurableSpace Y] [_inst_5 : MulAction G Y] {A : MeasuredGroupRepresentatives G X μ} {p : X → Y} {η : MeasureTheory.Measure Y} (self : RelativeCompactOrbitModel A p η), BorelSpace self.Space := @RelativeCompactOrbitModel.borel
instance RelativeCompactOrbitModel.actionInstance.{proofLevel1} :
    {G Y : Type} → {X : Type proofLevel1} → [_inst : Group G] → [_inst_1 : TopologicalSpace G] → [_inst_2 : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → [_inst_3 : TopologicalSpace Y] → [_inst_4 : MeasurableSpace Y] → [_inst_5 : MulAction G Y] → {A : MeasuredGroupRepresentatives G X μ} → {p : X → Y} → {η : MeasureTheory.Measure Y} → (self : RelativeCompactOrbitModel A p η) → MulAction G self.Space := @RelativeCompactOrbitModel.action
instance RelativeCompactOrbitModel.continuousActionInstance.{proofLevel1} :
    ∀ {G Y : Type} {X : Type proofLevel1} [_inst : Group G] [_inst_1 : TopologicalSpace G] [_inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [_inst_3 : TopologicalSpace Y] [_inst_4 : MeasurableSpace Y] [_inst_5 : MulAction G Y] {A : MeasuredGroupRepresentatives G X μ} {p : X → Y} {η : MeasureTheory.Measure Y} (self : RelativeCompactOrbitModel A p η), ContinuousSMul G self.Space := @RelativeCompactOrbitModel.continuousAction
instance RelativeCompactOrbitModel.probabilityInstance.{proofLevel1} :
    ∀ {G Y : Type} {X : Type proofLevel1} [_inst : Group G] [_inst_1 : TopologicalSpace G] [_inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [_inst_3 : TopologicalSpace Y] [_inst_4 : MeasurableSpace Y] [_inst_5 : MulAction G Y] {A : MeasuredGroupRepresentatives G X μ} {p : X → Y} {η : MeasureTheory.Measure Y} (self : RelativeCompactOrbitModel A p η), MeasureTheory.IsProbabilityMeasure self.law := @RelativeCompactOrbitModel.probability
instance RelativeCompactOrbitModel.fullSupportInstance.{proofLevel1} :
    ∀ {G Y : Type} {X : Type proofLevel1} [_inst : Group G] [_inst_1 : TopologicalSpace G] [_inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} [_inst_3 : TopologicalSpace Y] [_inst_4 : MeasurableSpace Y] [_inst_5 : MulAction G Y] {A : MeasuredGroupRepresentatives G X μ} {p : X → Y} {η : MeasureTheory.Measure Y} (self : RelativeCompactOrbitModel A p η), self.law.IsOpenPosMeasure := @RelativeCompactOrbitModel.fullSupport

variable [IsProbabilityMeasure μ] [MetrizableSpace Y] [CompactSpace Y] [ContinuousSMul G Y] [η.IsOpenPosMeasure]
  {W : Type} [TopologicalSpace W] [MetrizableSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
  [MulAction G W] [ContinuousSMul G W]

/-- Taking the support of the joint base and orbit code retains the
given base and restricts the strict action to a full-support compact model. -/
theorem relative_compact_model_of_code (A : MeasuredGroupRepresentatives G X μ) (p : X → Y)
    (hp : MeasurePreserving p μ η) (hpg : ∀ g, ∀ᵐ x ∂μ, p (A.act g x) = g • p x)
    (b : X → W) (hb : Measurable b) (hbg : ∀ g, ∀ᵐ x ∂μ, b (A.act g x) = g • b x)
    (r : W → X) (hr : Measurable r) (hleft : r ∘ b =ᵐ[μ] id) : Nonempty (RelativeCompactOrbitModel A p η) := by
  let f (x : X) := (p x,b x)
  have hf : Measurable f := hp.measurable.prodMk hb
  have hfg (g : G) : ∀ᵐ x ∂μ, f (A.act g x) = g • f x := (hpg g).and (hbg g) |>.mono (fun _ h => Prod.ext h.1 h.2)
  let ν := μ.map f
  let K := ν.support
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp ν.isClosed_support.isCompact
  have hv := preserve_code_law A f hf hfg
  let act (g : G) (z : K) : K := ⟨g • z.val,smul_mem_support_of_preserves ν hv g z.property⟩
  let _ : MulAction G K := {
    smul := act
    one_smul := fun z => Subtype.ext (one_smul G z.val)
    mul_smul := fun g h z => Subtype.ext (mul_smul g h z.val) }
  let _ : ContinuousSMul G K := ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨k,hk,hke,_,hfull⟩ := exists_full_support_code (μ := μ) f hf
  let law := μ.map k
  let _ : IsProbabilityMeasure law := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr inferInstance
  let _ : law.IsOpenPosMeasure := hfull
  have hkg (g : G) : ∀ᵐ x ∂μ, k (A.act g x) = g • k x := by
    filter_upwards [(A.preserves g).quasiMeasurePreserving.ae hke,hfg g,hke] with x h1 h2 h3
    exact Subtype.ext (h1.trans (h2.trans (congrArg (fun z : Y × W => g • z) h3.symm)))
  let q : C(K,Y) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩
  let d (z : K) := r z.val.2
  have hd : Measurable d := hr.comp (measurable_snd.comp measurable_subtype_coe)
  have hkc : MeasurePreserving k μ law := ⟨hk,rfl⟩
  have hl : d ∘ k =ᵐ[μ] id := by
    filter_upwards [hke,hleft] with x h h'
    exact (congrArg (fun z : Y × W => r z.2) h).trans h'
  have hq : q ∘ k =ᵐ[μ] p := hke.mono (fun _ h => congrArg Prod.fst h)
  have hqp : MeasurePreserving q law η := ⟨q.measurable,(Measure.map_map q.measurable hk).trans ((Measure.map_congr hq).trans hp.map_eq)⟩
  have him := compact_image_measure_support law q
  rw [hqp.map_eq,show η.support = univ from Measure.support_eq_univ] at him
  have honto (y : Y) : ∃ z, q z = y := by
    have hy : y ∈ q '' law.support := by rw [←him]; exact mem_univ y
    obtain ⟨z,_,hz⟩ := hy
    exact ⟨z,hz⟩
  exact ⟨{
    Space := K
    law := law
    invariant := preserve_code_law A k hk hkg
    code := k
    preserves := hkc
    equivariant := hkg
    readout := d
    readout_measurable := hd
    decode := hl
    encode := ae_eq_of_comp_cover hkc (hk.comp hd) measurable_id (hl.fun_comp k)
    project := q
    onto := honto
    project_law := hqp
    project_equivariant := fun _ _ => rfl
    project_code := hq }⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace X]

/-- Spatial realization of a strongly continuous measured action over a
compact continuous factor. Separate almost-everywhere group laws suffice. -/
theorem MeasuredGroupRepresentatives.relative_compact_model (A : MeasuredGroupRepresentatives G X μ)
    (m : Measure G) [m.IsHaarMeasure] [SFinite m] [m.InnerRegularCompactLTTop]
    (hc : ∀ v : Lp ℝ 2 μ, Continuous (fun g => A.realKoopman g v))
    (p : X → Y) (hp : MeasurePreserving p μ η) (hpg : ∀ g, ∀ᵐ x ∂μ, p (A.act g x) = g • p x) :
    Nonempty (RelativeCompactOrbitModel A p η) := by
  let _ : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let W := WeakTestBall (Lp ℝ 1 m)
  let _ : MeasurableSpace W := borel _
  let _ : BorelSpace W := ⟨rfl⟩
  let _ : MulAction G W := haarWeakTestAction m
  let _ : ContinuousSMul G W := ⟨continuous_haar_weakTestMove m⟩
  obtain ⟨b,hb,he,r,hr,hleft⟩ := A.exists_spatial_weak_orbit_code m hc
  exact relative_compact_model_of_code A p hp hpg b hb he r hr hleft

end

end OddLogChowla

end
