import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.Angle.Bisector
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Erdos.P1087.Compactness

-- Adapted for 4.36.0 from Ghuffy1/erdos-1087, f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc.
-- Howe, Huffman, Kohlmeyer and Kruer, with earlier results and code from
-- OpenAI, ChironTheCentaur and The Formal Conjectures Authors.
-- Apache License, Version 2.0. See credits in P1087 and the linked source notices.

-- Erdos1087.FiniteObstruction
noncomputable section
namespace OAI
universe u1 u2
section
noncomputable section
open MeasureTheory Filter
namespace WeakPinned.Bounded
lemma no_finite_expanded (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (Quad ℂ)) (R : Measure (Expanded ℂ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (he : R.map Prod.fst=Q)
    (hm₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (hind : Q.map (fun q => (q.1,q.2.2))=μ.prod (Q.map (fun q => q.2.2)))
    (hac₁ : Q.map (fun q => (q.1,q.2.2.1))≪μ.prod μ)
    (hac₂ : Q.map (fun q => (q.2.1,q.2.2.2))≪ν.prod ν)
    (hz : ∀ᵐ r ∂  R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw : ∀ᵐ r ∂  R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) : False := by
  have hbd : ∀ᵐ q ∂  Q,q.2.1≠q.2.2.2 :=
    (ae_map_iff (μ:=Q) (f:=fun q => (q.2.1,q.2.2.2)) (p:=fun p : ℂ × ℂ => p.1≠p.2) (by fun_prop)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mp (hac₂.ae_le (ae_distinct_pair ν))
  have hsupp : ∀ᵐ q ∂  Q,q.2.2.1∈μ.support := by
    have hs : ∀ᵐ p ∂  μ.prod μ,p.2∈μ.support := by
      rw [Measure.ae_prod_iff_ae_ae (μ.isClosed_support.measurableSet.preimage measurable_snd)]
      exact Eventually.of_forall (fun _ => μ.support_mem_ae)
    exact (ae_map_iff (μ:=Q) (f:=fun q => (q.1,q.2.2.1)) (p:=fun p : ℂ × ℂ => p.2∈μ.support) (by fun_prop)
      (μ.isClosed_support.measurableSet.preimage measurable_snd)).mp (hac₁.ae_le hs)
  exact no_energy_law μ ν Q hind hsupp
    (expanded_energy_eq μ ν Q R hm₁ hm₂ (expanded_kernel_eq μ ν Q R he hm₁ hbd hz hw))
end WeakPinned.Bounded
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
lemma no_sphere_expanded (β₁ β₂ : ProbabilityMeasure Sphere)
    [NullSingletonClass (β₁ : Measure Sphere)] [NullSingletonClass (β₂ : Measure Sphere)]
    (Q : Measure (Quad Sphere)) (R : Measure (Expanded Sphere))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (he : R.map Prod.fst=Q)
    (hm₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod ((β₁:Measure Sphere).prod β₁))
    (hm₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Q.prod ((β₂:Measure Sphere).prod β₂))
    (hind : Q.map (fun q => (q.1,q.2.2))=(β₁:Measure Sphere).prod (Q.map (fun q => q.2.2)))
    (hac₁ : Q.map (fun q => (q.1,q.2.2.1))≪(β₁:Measure Sphere).prod β₁)
    (hac₂ : Q.map (fun q => (q.2.1,q.2.2.2))≪(β₂:Measure Sphere).prod β₂)
    (hz : ∀ᵐ r ∂ R.comap expandedCoe,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw : ∀ᵐ r ∂ R.comap expandedCoe,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) : False := by
  let μ := finitePart β₁
  let ν := finitePart β₂
  have hμ : μ.map OnePoint.some=(β₁:Measure Sphere) := finitePart_map β₁ (measure_singleton _)
  have hν : ν.map OnePoint.some=(β₂:Measure Sphere) := finitePart_map β₂ (measure_singleton _)
  let : IsProbabilityMeasure μ := finitePart_probability β₁ (measure_singleton _)
  let : IsProbabilityMeasure ν := finitePart_probability β₂ (measure_singleton _)
  let : NullSingletonClass μ := finitePart_nonatomic β₁
  let : NullSingletonClass ν := finitePart_nonatomic β₂
  have hQfin : ∀ᵐ q ∂ Q,q∈range quadCoe := sphere_quad_finite μ ν Q
    (by simpa only [hμ] using hac₁) (by simpa only [hν] using hac₂)
  let Qc := Q.comap quadCoe
  let : IsProbabilityMeasure Qc := chart_probability _ quadCoe_open.measurableEmbedding Q hQfin
  have hQ : Qc.map quadCoe=Q := chart_map_comap _ quadCoe_open.measurableEmbedding Q hQfin
  have hRfin : ∀ᵐ r ∂ R,r∈range expandedCoe := sphere_expanded_finite μ ν Qc R
    (by simpa only [hQ,hμ] using hm₁) (by simpa only [hQ,hν] using hm₂)
  let Rc := R.comap expandedCoe
  let : IsProbabilityMeasure Rc := chart_probability _ expandedCoe_open.measurableEmbedding R hRfin
  have hR : Rc.map expandedCoe=R := chart_map_comap _ expandedCoe_open.measurableEmbedding R hRfin
  have hec : Rc.map Prod.fst=Qc := by
    apply map_transport expandedCoe quadCoe expandedCoe_open.measurableEmbedding.measurable
      quadCoe_open.measurableEmbedding Prod.fst Prod.fst measurable_fst measurable_fst Rc Qc rfl
    rw [hR,hQ,he]
  have hm₁c : Rc.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Qc.prod (μ.prod μ) := by
    apply map_transport expandedCoe (Prod.map quadCoe pairCoe)
      expandedCoe_open.measurableEmbedding.measurable
      (quadCoe_open.measurableEmbedding.prodMap pairCoe_open.measurableEmbedding)
      (fun r => (r.1,(r.2.1.1,r.2.2.1))) (fun r => (r.1,(r.2.1.1,r.2.2.1)))
      (by fun_prop) (by fun_prop) Rc (Qc.prod (μ.prod μ)) rfl
    rw [hR,hm₁,← Measure.map_prod_map _ _ quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding.measurable,← Measure.map_prod_map _ _
      measurableEmbedding_sphere_coe.measurable measurableEmbedding_sphere_coe.measurable,hQ,hμ]
  have hm₂c : Rc.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Qc.prod (ν.prod ν) := by
    apply map_transport expandedCoe (Prod.map quadCoe pairCoe)
      expandedCoe_open.measurableEmbedding.measurable
      (quadCoe_open.measurableEmbedding.prodMap pairCoe_open.measurableEmbedding)
      (fun r => (r.1,(r.2.1.2,r.2.2.2))) (fun r => (r.1,(r.2.1.2,r.2.2.2)))
      (by fun_prop) (by fun_prop) Rc (Qc.prod (ν.prod ν)) rfl
    rw [hR,hm₂,← Measure.map_prod_map _ _ quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding.measurable,← Measure.map_prod_map _ _
      measurableEmbedding_sphere_coe.measurable measurableEmbedding_sphere_coe.measurable,hQ,hν]
  have htarget : (Qc.map (fun q => q.2.2)).map pairCoe=Q.map (fun q => q.2.2) := by
    rw [Measure.map_map pairCoe_open.measurableEmbedding.measurable (by fun_prop)]
    change Qc.map ((fun q : Quad Sphere => q.2.2) ∘ quadCoe)=_
    rw [← Measure.map_map (by fun_prop) quadCoe_open.measurableEmbedding.measurable,hQ]
  have hindc : Qc.map (fun q => (q.1,q.2.2))=μ.prod (Qc.map (fun q => q.2.2)) := by
    apply map_transport quadCoe (Prod.map OnePoint.some pairCoe)
      quadCoe_open.measurableEmbedding.measurable
      (measurableEmbedding_sphere_coe.prodMap pairCoe_open.measurableEmbedding)
      (fun q => (q.1,q.2.2)) (fun q => (q.1,q.2.2))
      (by fun_prop) (by fun_prop) Qc (μ.prod (Qc.map (fun q => q.2.2))) rfl
    rw [hQ,hind,← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
      pairCoe_open.measurableEmbedding.measurable,hμ,htarget]
  have hac₁c : Qc.map (fun q => (q.1,q.2.2.1))≪μ.prod μ := by
    apply map_transport_ac quadCoe pairCoe quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding (fun q => (q.1,q.2.2.1)) (fun q => (q.1,q.2.2.1))
      (by fun_prop) (by fun_prop) Qc (μ.prod μ) rfl
    rw [hQ,← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
      measurableEmbedding_sphere_coe.measurable,hμ]
    exact hac₁
  have hac₂c : Qc.map (fun q => (q.2.1,q.2.2.2))≪ν.prod ν := by
    apply map_transport_ac quadCoe pairCoe quadCoe_open.measurableEmbedding.measurable
      pairCoe_open.measurableEmbedding (fun q => (q.2.1,q.2.2.2)) (fun q => (q.2.1,q.2.2.2))
      (by fun_prop) (by fun_prop) Qc (ν.prod ν) rfl
    rw [hQ,← Measure.map_prod_map _ _ measurableEmbedding_sphere_coe.measurable
      measurableEmbedding_sphere_coe.measurable,hν]
    exact hac₂
  exact no_finite_expanded μ ν Qc Rc hec hm₁c hm₂c hindc hac₁c hac₂c hz hw
end WeakPinned.Bounded
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace WeakPinned.Bounded
open Variance
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
local instance : MeasurableSingletonClass (Quad Sphere) := inferInstance
local instance : MeasurableSingletonClass ((Sphere × Sphere) × (Sphere × Sphere)) := inferInstance
local instance : MeasurableSingletonClass (Expanded Sphere) := Prod.instMeasurableSingletonClass
variable {V : Type u1} {I : Type u2} [Fintype V] [DecidableEq V] [Fintype I]
variable (G : Erdos1087.Sampling V I)
def zEquation : Set (Expanded ℂ) := {r | (r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
    (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}
def wEquation : Set (Expanded ℂ) := {r | (r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
    (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}
lemma zEquation_closed : IsClosed zEquation := isClosed_eq (by fun_prop) (by fun_prop)
lemma wEquation_closed : IsClosed wEquation := isClosed_eq (by fun_prop) (by fun_prop)
omit [Fintype V] [Fintype I] in
lemma tripleWeight_mem {r : I × V × V × V}
    (hr : tripleWeight G.fiberWeight (fun e => prob (G.targets e)) r≠0) :
    r.2.1∈G.targets r.1 ∧ r.2.2.1∈G.targets r.1 ∧ r.2.2.2∈G.targets r.1 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    by_contra h
    simp [tripleWeight,prob,h] at hr
lemma expanded_chart_zero (U₁ U₂ : V → ℂ) (hG : G.Normalized)
    (hB : ∀ e,(G.targets e).Nonempty)
    (hrel : ∀ e y z,y∈G.targets e → z∈G.targets e →
      (U₁ y-U₁ (G.source e))*(U₂ y-U₂ (G.source e))=
      (U₁ z-U₁ (G.source e))*(U₂ z-U₂ (G.source e))) :
    (expandedProbability G (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)) hG hB :
      Measure (Expanded Sphere)) (expandedCoe '' zEquationᶜ)=0 ∧
    (expandedProbability G (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)) hG hB :
      Measure (Expanded Sphere)) (expandedCoe '' wEquationᶜ)=0 := by
  have hzero (s : Set (Expanded ℂ))
      (hs : ∀ r,tripleWeight G.fiberWeight (fun e => prob (G.targets e)) r≠0 →
        tripleValue G.source U₁ U₂ r∈s) :
      (expandedProbability G (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)) hG hB :
        Measure (Expanded Sphere)) (expandedCoe '' sᶜ)=0 := by
    have hh : ∀ᵐ r ∂  finiteLaw (tripleWeight G.fiberWeight (fun e => prob (G.targets e)))
        (tripleValue G.source (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere))),
        r∉expandedCoe '' sᶜ := by
      apply finiteLaw_ae
      intro r hr
      rintro ⟨q,hq,hqe⟩
      have he : q=tripleValue G.source U₁ U₂ r := expandedCoe_open.injective hqe
      subst q
      exact hq (hs r hr)
    change (finiteLaw (tripleWeight G.fiberWeight (fun e => prob (G.targets e)))
      (tripleValue G.source (fun x => (U₁ x:Sphere)) (fun x => (U₂ x:Sphere)))) (expandedCoe '' sᶜ)=0
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hh
  constructor
  · apply hzero
    intro r hr
    have hm := tripleWeight_mem G hr
    exact hrel r.1 r.2.2.1 r.2.1 hm.2.1 hm.1
  · apply hzero
    intro r hr
    have hm := tripleWeight_mem G hr
    exact hrel r.1 r.2.2.2 r.2.1 hm.2.2 hm.1
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.LimitObstruction
noncomputable section
namespace OAI
universe u1 u2
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {V : ℕ → Type u1} {I : ℕ → Type u2} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (I n)]
theorem graph_limit_impossible
    (G : ∀ n,Erdos1087.Sampling (V n) (I n)) (U₁ U₂ : ∀ n,V n → ℂ)
    (hG : ∀ n,(G n).Normalized) (hB : ∀ n e,((G n).targets e).Nonempty)
    (hn : ∀ n,2≤Fintype.card (V n))
    (β₁ β₂ : ProbabilityMeasure Sphere) (Q : ProbabilityMeasure (Quad Sphere))
    (R : ProbabilityMeasure (Expanded Sphere))
    [NullSingletonClass (β₁:Measure Sphere)] [NullSingletonClass (β₂:Measure Sphere)]
    (hα₁ : Tendsto (fun n => uniformProbability (fun x => (U₁ n x:Sphere)) (by have:=hn n;omega)) atTop (𝓝 β₁))
    (hα₂ : Tendsto (fun n => uniformProbability (fun x => (U₂ n x:Sphere)) (by have:=hn n;omega)) atTop (𝓝 β₂))
    (hQ : Tendsto (fun n => edgeProbability (G n) (fun x => (U₁ n x:Sphere))
      (fun x => (U₂ n x:Sphere)) (hG n) (hB n)) atTop (𝓝 Q))
    (hR : Tendsto (fun n => expandedProbability (G n) (fun x => (U₁ n x:Sphere))
      (fun x => (U₂ n x:Sphere)) (hG n) (hB n)) atTop (𝓝 R))
    (hd₁ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (U₁ n x:Sphere))) atTop (𝓝 0))
    (hd₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f (U₂ n x:Sphere))) atTop (𝓝 0))
    (hdR : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f (U₁ n x:Sphere))) atTop (𝓝 0))
    (hdR₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f (U₂ n x:Sphere))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0))
    (hrel : ∀ n e y z,y∈(G n).targets e → z∈(G n).targets e →
      (U₁ n y-U₁ n ((G n).source e))*(U₂ n y-U₂ n ((G n).source e))=
      (U₁ n z-U₁ n ((G n).source e))*(U₂ n z-U₂ n ((G n).source e))) : False := by
  let : TopologicalSpace.PseudoMetrizableSpace Sphere := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Quad Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Sphere × Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Expanded Sphere) := inferInstance
  let S₁ := fun n x => (U₁ n x:Sphere)
  let S₂ := fun n x => (U₂ n x:Sphere)
  have hm₁ := expanded_marginal_limit G S₁ S₂ hG hB hn Prod.fst continuous_fst β₁ Q R hα₁ hQ hR hd₁
  have hm₂ := expanded_marginal_limit G S₁ S₂ hG hB hn Prod.snd continuous_snd β₂ Q R hα₂ hQ hR hd₂
  have he := weak_map_eq
    (fun n => expandedProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R
    (fun n => edgeProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) Q
    Prod.fst continuous_fst hR hQ
    (fun n => expandedProbability_edge (G n) (S₁ n) (S₂ n) (hG n) (hB n))
  have hi := incoming_limit G S₁ S₂ hG hB hn β₁ Q hα₁ hQ hdR ho
  have hp₁ := edge_product_limit G S₁ S₂ hG hB hn Prod.fst continuous_fst β₁ Q hα₁ hQ hd₁ hdR ho
  have hp₂ := edge_product_limit G S₁ S₂ hG hB hn Prod.snd continuous_snd β₂ Q hα₂ hQ hd₂ hdR₂ ho
  have hz := weak_chart_closed expandedCoe expandedCoe_open
    (fun n => expandedProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R hR
    zEquation zEquation_closed
    (fun n => (expanded_chart_zero (G n) (U₁ n) (U₂ n) (hG n) (hB n) (hrel n)).1)
  have hw := weak_chart_closed expandedCoe expandedCoe_open
    (fun n => expandedProbability (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R hR
    wEquation wEquation_closed
    (fun n => (expanded_chart_zero (G n) (U₁ n) (U₂ n) (hG n) (hB n) (hrel n)).2)
  exact no_sphere_expanded β₁ β₂ Q R he hm₁ hm₂ hi (le_of_eq hp₁).absolutelyContinuous
    (le_of_eq hp₂).absolutelyContinuous hz hw
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.NormalizedGraphs
noncomputable section
namespace OAI
universe u1 u2
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace WeakPinned.Bounded
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {V : ℕ → Type u1} {I : ℕ → Type u2} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (I n)]
theorem normalized_graph_impossible
    (G : ∀ n,Erdos1087.Sampling (V n) (I n)) (u₁ u₂ : ∀ n,V n → ℂ)
    (x₁ x₂ : ∀ n,V n) (hu₁ : ∀ n,Function.Injective (u₁ n)) (hu₂ : ∀ n,Function.Injective (u₂ n))
    (hG : ∀ n,(G n).Normalized) (hB : ∀ n e,((G n).targets e).Nonempty)
    (hn : ∀ n,2≤Fintype.card (V n))
    (hcard : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (C : ℝ) (hC : 0≤C) (hlog₁ : ∀ n,logAverage (u₁ n)≤C) (hlog₂ : ∀ n,logAverage (u₂ n)≤C)
    (hx₁ : ∀ n,(∑ y,logCost (u₁ n) (x₁ n) y)≤C*(Fintype.card (V n):ℝ))
    (hx₂ : ∀ n,(∑ y,logCost (u₂ n) (x₂ n) y)≤C*(Fintype.card (V n):ℝ))
    (hd₁ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f ((u₁ n x-u₁ n (x₁ n)):Sphere))) atTop (𝓝 0))
    (hd₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep (G n).fiberWeight (G n).targets
      (fun x => f ((u₂ n x-u₂ n (x₂ n)):Sphere))) atTop (𝓝 0))
    (hdR : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f ((u₁ n x-u₁ n (x₁ n)):Sphere))) atTop (𝓝 0))
    (hdR₂ : ∀ f : C(Sphere,ℝ),Tendsto (fun n => testDiscrep ((G n).retainedWeight)
      ((G n).retainedSet) (fun x => f ((u₂ n x-u₂ n (x₂ n)):Sphere))) atTop (𝓝 0))
    (ho : Tendsto (fun n => (G n).loss) atTop (𝓝 0))
    (hrel : ∀ n e y z,y∈(G n).targets e → z∈(G n).targets e →
      (u₁ n y-u₁ n ((G n).source e))*(u₂ n y-u₂ n ((G n).source e))=
      (u₁ n z-u₁ n ((G n).source e))*(u₂ n z-u₂ n ((G n).source e))) : False := by
  let : TopologicalSpace.PseudoMetrizableSpace Sphere := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Quad Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Sphere × Sphere) := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (Expanded Sphere) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure Sphere) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure (Quad Sphere)) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure (Expanded Sphere)) := inferInstance
  let : CompactSpace (Quad Sphere) := inferInstance
  let : CompactSpace (Expanded Sphere) := inferInstance
  let : CompactSpace (ProbabilityMeasure Sphere) := inferInstance
  let : CompactSpace (ProbabilityMeasure (Quad Sphere)) := inferInstance
  let : CompactSpace (ProbabilityMeasure (Expanded Sphere)) := inferInstance
  let U₁ := fun n x => u₁ n x-u₁ n (x₁ n)
  let U₂ := fun n x => u₂ n x-u₂ n (x₂ n)
  let α₁ := fun n => uniformProbability (fun x => (U₁ n x:Sphere)) (by have:=hn n;omega)
  let α₂ := fun n => uniformProbability (fun x => (U₂ n x:Sphere)) (by have:=hn n;omega)
  let Qn := fun n => edgeProbability (G n) (fun x => (U₁ n x:Sphere))
    (fun x => (U₂ n x:Sphere)) (hG n) (hB n)
  let Rn := fun n => expandedProbability (G n) (fun x => (U₁ n x:Sphere))
    (fun x => (U₂ n x:Sphere)) (hG n) (hB n)
  let L := fun n => (α₁ n,α₂ n,Qn n,Rn n)
  obtain ⟨l,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (L n))
  have ha₁ : Tendsto (α₁ ∘ φ) atTop (𝓝 l.1) := continuous_fst.tendsto l |>.comp hl
  have ha₂ : Tendsto (α₂ ∘ φ) atTop (𝓝 l.2.1) :=
    (continuous_fst.comp continuous_snd).tendsto l |>.comp hl
  have hq : Tendsto (Qn ∘ φ) atTop (𝓝 l.2.2.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto l |>.comp hl
  have hr : Tendsto (Rn ∘ φ) atTop (𝓝 l.2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto l |>.comp hl
  let : NullSingletonClass (l.1:Measure Sphere) := normalized_empirical_nonatomic
    (fun n => u₁ (φ n)) (fun n => x₁ (φ n)) (fun n => hu₁ (φ n)) (fun n => hn (φ n))
    (hcard.comp hφ.tendsto_atTop) C hC (fun n => hlog₁ (φ n)) (fun n => hx₁ (φ n)) l.1 ha₁
  let : NullSingletonClass (l.2.1:Measure Sphere) := normalized_empirical_nonatomic
    (fun n => u₂ (φ n)) (fun n => x₂ (φ n)) (fun n => hu₂ (φ n)) (fun n => hn (φ n))
    (hcard.comp hφ.tendsto_atTop) C hC (fun n => hlog₂ (φ n)) (fun n => hx₂ (φ n)) l.2.1 ha₂
  apply graph_limit_impossible (fun n => G (φ n)) (fun n => U₁ (φ n)) (fun n => U₂ (φ n))
    (fun n => hG (φ n)) (fun n => hB (φ n)) (fun n => hn (φ n))
    l.1 l.2.1 l.2.2.1 l.2.2.2 ha₁ ha₂ hq hr
    (fun f => (hd₁ f).comp hφ.tendsto_atTop) (fun f => (hd₂ f).comp hφ.tendsto_atTop)
    (fun f => (hdR f).comp hφ.tendsto_atTop) (fun f => (hdR₂ f).comp hφ.tendsto_atTop)
    (ho.comp hφ.tendsto_atTop)
  intro n e y z hy hz
  simpa only [U₁,U₂,sub_sub_sub_cancel_right] using hrel (φ n) e y z hy hz
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.BoundedRates
noncomputable section
namespace OAI
universe u1 u2 u3 u4
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace WeakPinned.Bounded
open Hierarchy Global Variance NumberField
lemma bounded_denominator_rate (x w : ℕ → ℝ) (C : ℝ)
    (hx : ∀ n,0≤x n) (hw : ∀ n,0≤w n) (hC : ∀ n,w n≤C)
    (ht : Tendsto (fun n => x n/(w n+1)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  apply squeeze_zero hx _ (by simpa only [mul_zero] using tendsto_const_nhds.mul ht (a:=C+1))
  intro n
  have hp : 0<w n+1 := by linarith [hw n]
  calc
    x n = (w n+1)*(x n/(w n+1)) := by field_simp
    _ ≤ (C+1)*(x n/(w n+1)) :=
      mul_le_mul_of_nonneg_right (by linarith [hC n]) (div_nonneg (hx n) hp.le)
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable {K : Type u2} [Field K] [NumberField K]
lemma massEval_add (q r : Finset P → ℝ) (d d' : Depth P) :
    massEval (fun C => q C+r C) d d'=massEval q d d'+massEval r d d' := by
  simp only [massEval,weightedIntegral,mul_add,Finset.sum_add_distrib]
  ring
omit [NumberField K] in
lemma archMean_mass_add (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
    (hn : 2≤Fintype.card P) (q r : Finset P → ℝ) (v : InfinitePlace K) :
    archMean Z₁ Z₂ (massEval (fun C => q C+r C)) v=
      archMean Z₁ Z₂ (massEval q) v+archMean Z₁ Z₂ (massEval r) v := by
  unfold archMean
  simp only [massEval_add]
  exact integral_add (integrable_massEval Z₁ Z₂ h₁ h₂ hn q v)
    (integrable_massEval Z₁ Z₂ h₁ h₂ hn r v)
omit [NumberField K] in
lemma archMean_mass_swap (Z₁ Z₂ : P → K) (q : Finset P → ℝ) (v : InfinitePlace K) :
    archMean Z₂ Z₁ (massEval q) v=archMean Z₁ Z₂ (massEval q) v := by
  unfold archMean
  apply integral_congr_ae
  filter_upwards with ω
  exact add_comm _ _
omit [NumberField K] in
lemma archMean_scale_swap (Z₁ Z₂ : P → K) (v : InfinitePlace K) :
    archMean Z₂ Z₁ scaleEval v=archMean Z₁ Z₂ scaleEval v := by
  unfold archMean
  apply integral_congr_ae
  filter_upwards with ω
  simp only [scaleEval,massEval,potentialEval]
  refine congrArg₂ (· + ·) (add_comm _ _) ?_
  · apply Finset.sum_congr rfl
    intro x _
    rw [add_comm ((arch Z₂ v ω).potential x)]
omit [DecidableEq P] in
lemma weightedIntegral_add (m q r : Finset P → ℝ) :
    weightedIntegral m (fun C => q C+r C)=weightedIntegral m q+weightedIntegral m r := by
  simp only [weightedIntegral,mul_add,Finset.sum_add_distrib]
variable {V : ℕ → Type u3} {L : ℕ → Type u4} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)]
  [∀ n,Field (L n)] [∀ n,NumberField (L n)]
lemma bounded_place_selection (Z₁ Z₂ : ∀ n,V n → L n)
    (h₁ : ∀ n,Function.Injective (Z₁ n)) (h₂ : ∀ n,Function.Injective (Z₂ n))
    (hn : ∀ n,2≤Fintype.card (V n)) (q r : ∀ n,Finset (V n) → ℝ)
    (hq : ∀ n C,0≤q n C) (hr : ∀ n C,0≤r n C)
    (C : ℝ) (hC : 0≤C)
    (hscale : ∀ n,overlapScale (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)+
      potentialScale (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)≤C)
    (hqt : Tendsto (fun n => weightedIntegral (totalMass (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)) (q n)) atTop (𝓝 0))
    (hrt : Tendsto (fun n => weightedIntegral (totalMass (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)) (r n)) atTop (𝓝 0)) :
    ∃ v : ∀ n,InfinitePlace (L n),
      (∀ n,archMean (Z₁ n) (Z₂ n) scaleEval (v n)≤2*C+1) ∧
      Tendsto (fun n => archMean (Z₁ n) (Z₂ n) (massEval (q n)) (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n => archMean (Z₁ n) (Z₂ n) (massEval (r n)) (v n)) atTop (𝓝 0) := by
  let m := fun n => totalMass (Z₁ n) (Z₂ n) (h₁ n) (h₂ n)
  let ε := fun n => weightedIntegral (m n) (q n)+weightedIntegral (m n) (r n)+1/((n:ℝ)+1)
  have hq0 (n) : 0≤weightedIntegral (m n) (q n) :=
    Finset.sum_nonneg (fun D _ => mul_nonneg (totalMass_nonneg _ _ _ _ _) (hq n D))
  have hr0 (n) : 0≤weightedIntegral (m n) (r n) :=
    Finset.sum_nonneg (fun D _ => mul_nonneg (totalMass_nonneg _ _ _ _ _) (hr n D))
  have he (n) : 0<ε n := by
    have hh : 0<1/((n:ℝ)+1) := by positivity
    dsimp only [ε]
    linarith [hq0 n,hr0 n]
  have het : Tendsto ε atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using (hqt.add hrt).add hi
  have hs (n) := select_arch (Z₁ n) (Z₂ n) (h₁ n) (h₂ n) (hn n)
    (fun D => q n D+r n D) (fun D => add_nonneg (hq n D) (hr n D)) C (ε n) hC (he n) (hscale n)
    (by rw [weightedIntegral_add]; dsimp [ε,m]; linarith [show 0≤1/((n:ℝ)+1) by positivity])
  choose v hvscale hv using hs
  have hvq (n) : 0≤archMean (Z₁ n) (Z₂ n) (massEval (q n)) (v n) :=
    archMean_nonneg _ _ _ (massEval_nonneg _ (hq n)) _
  have hvr (n) : 0≤archMean (Z₁ n) (Z₂ n) (massEval (r n)) (v n) :=
    archMean_nonneg _ _ _ (massEval_nonneg _ (hr n)) _
  have hsum (n) := hv n
  simp only [archMean_mass_add _ _ (h₁ _) (h₂ _) (hn _)] at hsum
  refine ⟨v,hvscale,?_,?_⟩
  · apply squeeze_zero hvq _ (by simpa only [mul_zero] using het.const_mul 2)
    intro n
    linarith [hsum n,hvr n]
  · apply squeeze_zero hvr _ (by simpa only [mul_zero] using het.const_mul 2)
    intro n
    linarith [hsum n,hvq n]
lemma power_fraction_rate (n : ℕ → ℝ) (hn : ∀ j,0<n j)
    (ht : Tendsto n atTop atTop) (c : ℝ) (hc : 0<c) :
    Tendsto (fun j => (n j)^(1-c)/n j) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop hc).comp ht
  convert hh using 1
  funext j
  rw [show 1-c=1+(-c) by ring,Real.rpow_add (hn j),Real.rpow_one]
  simp only [Function.comp_apply]
  exact mul_div_cancel_left₀ _ (hn j).ne'
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.BoundedContradiction
noncomputable section
namespace OAI
universe u1 u2 u3
section
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace WeakPinned
open Bounded Global Variance Hierarchy NumberField
variable {V : ℕ → Type u1} {I : ℕ → Type u2} {K : ℕ → Type u3} [∀ j,Fintype (V j)] [∀ j,Fintype (I j)] [∀ j,DecidableEq (V j)]
  [∀ j,Field (K j)] [∀ j,NumberField (K j)]
variable (G : ∀ j,Erdos1087.Sampling (V j) (I j))
  (Z₁ Z₂ : ∀ j,V j → K j) (h₁ : ∀ j,Function.Injective (Z₁ j)) (h₂ : ∀ j,Function.Injective (Z₂ j))
theorem weighted_no_bounded (d M : ℝ) (hM : 0 ≤ M)
    (hn : Tendsto (fun j => (Fintype.card (V j):ℝ)) atTop atTop)
    (hpos : ∀ j, (G j).Normalized)
    (hout : ∀ j, Erdos1087.Family (G j).fiberWeight (G j).targets d M)
    (hinc : ∀ j, Erdos1087.Family (G j).retainedWeight (G j).retainedSet d M)
    (T : ℕ → ℝ) (hT : ∀ j, 1 ≤ T j)
    (hsmall : Tendsto (fun j => T j / Fintype.card (V j)) atTop (𝓝 0))
    (hft : Tendsto (fun j => weightedIntegral (totalMass (Z₁ j) (Z₂ j) (h₁ j) (h₂ j))
      (varianceCell (G j).fiberWeight (G j).targets (T j))) atTop (𝓝 0))
    (hrt : Tendsto (fun j => weightedIntegral (totalMass (Z₁ j) (Z₂ j) (h₁ j) (h₂ j))
      (varianceCell (G j).retainedWeight (G j).retainedSet (T j))) atTop (𝓝 0))
    (ho : Tendsto (fun j => (G j).loss) atTop (𝓝 0))
    (t : ∀ j,I j → K j) (ht : ∀ j e y,y∈(G j).targets e →
      (Z₁ j ((G j).source e)-Z₁ j y)*(Z₂ j ((G j).source e)-Z₂ j y)=t j e)
    (C : ℝ) (hC : 0≤C) (hscale : ∀ j,overlapScale (Z₁ j) (Z₂ j) (h₁ j) (h₂ j)+
      potentialScale (Z₁ j) (Z₂ j) (h₁ j) (h₂ j)≤C) : False := by
  let q := fun j => varianceCell (G j).fiberWeight (G j).targets (T j)
  let r := fun j => varianceCell (G j).retainedWeight (G j).retainedSet (T j)
  have hq (j D) : 0≤q j D := varianceCell_nonneg _ _ _ (hout j).nn D
  have hr (j D) : 0≤r j D := varianceCell_nonneg _ _ _ (hinc j).nn D
  have h2 (j) : 2≤Fintype.card (V j) := (hout j).population
  obtain ⟨v,hv,hvf,hvr⟩ := bounded_place_selection Z₁ Z₂ h₁ h₂ h2 q r hq hr C hC hscale hft hrt
  let z₁ := fun j x => (v j).embedding (Z₁ j x)
  let z₂ := fun j x => (v j).embedding (Z₂ j x)
  have hz₁ (j) : Function.Injective (z₁ j) := (v j).embedding.injective.comp (h₁ j)
  have hz₂ (j) : Function.Injective (z₂ j) := (v j).embedding.injective.comp (h₂ j)
  let u₁ := fun j => logNormalize (z₁ j)
  let u₂ := fun j => logNormalize (z₂ j)
  let D : ℝ := 4*(2*C+1)+8
  have hD : 0≤D := by dsimp [D]; positivity
  have hlog₁ (j) : logAverage (u₁ j)≤D := by
    rw [logNormalize_bound _ (hz₁ j) (h2 j)]
    exact (arch_log_center_bound (Z₁ j) (Z₂ j) (h₁ j) (h₂ j) (h2 j) (v j)).trans (by dsimp [D]; linarith [hv j])
  have hlog₂ (j) : logAverage (u₂ j)≤D := by
    rw [logNormalize_bound _ (hz₂ j) (h2 j)]
    have hh := arch_log_center_bound (Z₂ j) (Z₁ j) (h₂ j) (h₁ j) (h2 j) (v j)
    rw [archMean_scale_swap] at hh
    exact hh.trans (by dsimp [D]; linarith [hv j])
  choose x₁ hx₁ using (fun j => log_center (u₁ j) D (h2 j) (hlog₁ j))
  choose x₂ hx₂ using (fun j => log_center (u₂ j) D (h2 j) (hlog₂ j))
  let m₁ := fun j => pairMean (rawDepth (z₁ j))
  let m₂ := fun j => pairMean (rawDepth (z₂ j))
  have hvf₂ : Tendsto (fun j => archMean (Z₂ j) (Z₁ j) (massEval (q j)) (v j)) atTop (𝓝 0) := by
    simpa only [archMean_mass_swap] using hvf
  have hvr₂ : Tendsto (fun j => archMean (Z₂ j) (Z₁ j) (massEval (r j)) (v j)) atTop (𝓝 0) := by
    simpa only [archMean_mass_swap] using hvr
  have hd₁ := sphere_arch_test_rate Z₁ Z₂ h₁ h₂ v m₁ (fun j => -u₁ j (x₁ j))
    (fun j => (G j).fiberWeight) (fun j => (G j).targets) T M h2 hT hM
    (fun j => (hout j).nn) (fun j => (hout j).total.le) (fun j => (hout j).size)
    (fun j => (hout j).dom) hvf hsmall
  have hd₂ := sphere_arch_test_rate Z₂ Z₁ h₂ h₁ v m₂ (fun j => -u₂ j (x₂ j))
    (fun j => (G j).fiberWeight) (fun j => (G j).targets) T M h2 hT hM
    (fun j => (hout j).nn) (fun j => (hout j).total.le) (fun j => (hout j).size)
    (fun j => (hout j).dom) hvf₂ hsmall
  have hdR := sphere_arch_test_rate Z₁ Z₂ h₁ h₂ v m₁ (fun j => -u₁ j (x₁ j))
    (fun j => (G j).retainedWeight) (fun j => (G j).retainedSet) T M h2 hT hM
    (fun j => (hinc j).nn) (fun j => (hinc j).total.le) (fun j => (hinc j).size)
    (fun j => (hinc j).dom) hvr hsmall
  have hdR₂ := sphere_arch_test_rate Z₂ Z₁ h₂ h₁ v m₂ (fun j => -u₂ j (x₂ j))
    (fun j => (G j).retainedWeight) (fun j => (G j).retainedSet) T M h2 hT hM
    (fun j => (hinc j).nn) (fun j => (hinc j).total.le) (fun j => (hinc j).size)
    (fun j => (hinc j).dom) hvr₂ hsmall
  apply normalized_graph_impossible G u₁ u₂ x₁ x₂
    (fun j => logNormalize_injective _ (hz₁ j)) (fun j => logNormalize_injective _ (hz₂ j))
    hpos (fun j => (G j).nonempty) h2 hn D hD hlog₁ hlog₂ hx₁ hx₂
    (by simpa only [sub_eq_add_neg,u₁,logNormalize,z₁,m₁] using hd₁)
    (by simpa only [sub_eq_add_neg,u₂,logNormalize,z₂,m₂] using hd₂)
    (by simpa only [sub_eq_add_neg,u₁,logNormalize,z₁,m₁] using hdR)
    (by simpa only [sub_eq_add_neg,u₂,logNormalize,z₂,m₂] using hdR₂)
    ho
  intro j e y z hy hz
  have he := (ht j e y hy).trans (ht j e z hz).symm
  have hem := congrArg (v j).embedding he
  simp only [map_mul,map_sub] at hem
  dsimp only [u₁,u₂,logNormalize,z₁,z₂]
  linear_combination (Real.exp (pairMean (rawDepth (z₁ j))):ℂ)*
    (Real.exp (pairMean (rawDepth (z₂ j))):ℂ)*hem
end WeakPinned
end
end
end OAI
end

-- Erdos1087.FrameBound
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
structure Data (δ b d M : ℝ) where
  m : Model δ b
  U : Type
  J : Type
  fu : Fintype U
  fj : Fintype J
  G : @Sampling m.Q U _
  S : @ShellLaw m.Q J _ fj
  frame : @Model.Frame δ b m J U fj fu G S d M
instance sourceFintype {δ b d M : ℝ} (X : Data δ b d M) : Fintype X.U := X.fu
instance shellFintype {δ b d M : ℝ} (X : Data δ b d M) : Fintype X.J := X.fj
namespace Data
variable {δ b d M : ℝ} (D : ℕ → Data δ b d M)
def n (X : Data δ b d M) := Fintype.card X.m.Q
lemma variance_lim {C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hc : 0 < C)
    (hn : Tendsto (fun j => (D j).n) atTop atTop)
    (hscale : ∀ j, (D j).m.scale ≤ C)
    (I : ℕ → Type) [∀ j, Fintype (I j)] (w : ∀ j, I j → ℝ)
    (B : ∀ j, I j → Finset (D j).m.Q) (hf : ∀ j, Family (w j) (B j) d M) :
    Tendsto (fun j => weightedIntegral (D j).m.weight
      (varianceCell (w j) (B j) (cutoff (D j).n (d/2)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hM : 0 < M := by linarith
  have ht := hn.eventually (eventual_family δ b hd hd' hm hM (div_pos he hc))
  filter_upwards [ht] with j hj
  have hh := hj _ _ _ (D j).G.axes (D j).S (D j).frame.full rfl _ (w j) (B j) (hf j)
  have h0 : 0 ≤ weightedIntegral (D j).m.weight
      (varianceCell (w j) (B j) (cutoff (D j).n (d/2))) :=
    sum_nonneg fun C _ => mul_nonneg ((D j).m.weight_nonneg C)
      (varianceCell_nonneg _ _ _ (hf j).nn C)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have hh' := (div_lt_iff₀ (D j).m.scale_pos).mp hh
  exact hh'.trans_le ((mul_le_mul_of_nonneg_left (hscale j)
    (div_pos he hc).le).trans_eq (div_mul_cancel₀ _ hc.ne'))
theorem impossible {C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hc : 0 < C)
    (hn : Tendsto (fun j => (D j).n) atTop atTop)
    (hscale : ∀ j, (D j).m.scale ≤ C) : False := by
  let T := fun j => cutoff (D j).n (d/2)
  have hT (j) : 1 ≤ T j := by
    have hp : 0 < (D j).n := (D j).m.Npos
    unfold T
    rw [cutoff_pow hp]
    exact Real.one_le_rpow (by exact_mod_cast hp) (by linarith)
  have hsmall : Tendsto (fun j => T j / (D j).n) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ ((decay_lim (half_pos hd)).comp hn)
    refine Eventually.of_forall fun j => ?_
    exact (mul_div_cancel_right₀ _ (show ((D j).n:ℝ) ≠ 0 by
      exact_mod_cast (show 0 < (D j).n from (D j).m.Npos).ne')).symm
  have hlo : Tendsto (fun j => (D j).G.loss) atTop (𝓝 0) := by
    have hl := ((decay_lim hd).comp hn).const_mul M
    rw [mul_zero] at hl
    exact squeeze_zero (fun j => (D j).G.loss_nn) (fun j => (D j).frame.loss) hl
  have ho := variance_lim D hd hd' hm hc hn hscale (fun j => (D j).U)
    (fun j => (D j).G.fiberWeight) (fun j => (D j).G.targets) (fun j => (D j).frame.out)
  have hi := variance_lim D hd hd' hm hc hn hscale (fun j => (D j).G.Inc)
    (fun j => (D j).G.retainedWeight) (fun j => (D j).G.retainedSet) (fun j => (D j).frame.inc)
  choose t ht using (fun j => (D j).frame.radii)
  let _ : ∀ j, NumberField (D j).m.K := fun j => (D j).m.field
  refine OAI.WeakPinned.weighted_no_bounded (V := fun j => (D j).m.Q)
    (I := fun j => (D j).U) (K := fun j => (D j).m.K)
    (fun j => (D j).G) (fun j => (D j).m.Z₁) (fun j => (D j).m.Z₂)
    (fun j => (D j).m.inj₁) (fun j => (D j).m.inj₂)
    d M (by linarith) (tendsto_natCast_atTop_atTop.comp hn) (fun j => (D j).frame.norm)
    (fun j => (D j).frame.out) (fun j => (D j).frame.inc) T hT hsmall ho hi hlo t ht C hc.le ?_
  intro j
  change (D j).m.W₂ + (D j).m.meanPotential ≤ C
  have hh := hscale j
  unfold Model.scale at hh
  linarith
end Data
theorem frame_bound {d M : ℝ} (δ b : ℝ) (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) :
    ∃ N : ℕ, ∀ X : Data δ b d M, X.n ≤ N := by
  obtain ⟨C,hC,h⟩ := eventual_bounded δ b hd hd' hm
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  by_contra! hf
  choose D hD using (fun j => hf (n+j))
  have ht : Tendsto (fun j => (D j).n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => le_trans (Nat.le_add_left j n) (hD j).le)
      tendsto_id
  exact Data.impossible D hd hd' hm hC ht fun j =>
    hn (D j).n (by have := hD j; omega) _ _ _ _ _ (D j).frame rfl
end
end Erdos1087
end

-- Erdos1087.Saturation
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
lemma retain_mono {Q : Finset (EuclideanSpace ℝ (Fin 2))} {A B : Finset Axis} (h : A ⊆ B) :
    retain Q A ⊆ retain Q B :=
  fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,h (mem_filter.mp hq).2⟩
lemma Core.enlarge {P Q : Finset (EuclideanSpace ℝ (Fin 2))} {A B : Finset Axis} {t : ℕ} {b : ℝ}
    (h : Core P Q A t b) (hab : A ⊆ B) (hb : B ⊆ axes P)
    (hl : ∀ L ∈ B, t ≤ #(centers Q L) ∧ t ≤ #(ends Q L)) : Core P Q B t b := by
  refine ⟨h.sub,hb,hl,h.upper,h.sites,
    h.mass.trans (Nat.mul_le_mul_left _ (card_le_card (retain_mono hab))),?_⟩
  intro R hr
  have he : retain R B \ retain R A ⊆ retain Q B \ retain Q A := by
    intro q hq
    obtain ⟨hrb,hra⟩ := mem_sdiff.mp hq
    have hr' := (mem_filter.mp hrb).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨retain_sub hr B hrb,(mem_filter.mp hrb).2⟩,
      fun ha => hra (mem_filter.mpr ⟨hr',(mem_filter.mp ha).2⟩)⟩
  have he' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card he)
  rw [card_sdiff_of_subset (retain_mono hab),card_sdiff_of_subset (retain_mono hab),
    Nat.cast_sub (card_le_card (retain_mono hab)),
    Nat.cast_sub (card_le_card (retain_mono hab))] at he'
  linarith [h.delete R hr]
namespace Model
variable {δ b : ℝ} (m : Model δ b)
abbrev k := threshold δ #m.P
abbrev W := (#(isoTriples m.Q) : ℝ)
abbrev W₀ := (#(isoTriples m.P) : ℝ)
abbrev R := (#(retain m.Q m.A) : ℝ)
lemma k2 : 2 ≤ m.k := (by decide : 2 ≤ 256).trans m.threshold_ge
def Filled : Prop := m.W ≤ m.R + 2 * m.k * (#m.P : ℝ)^2
theorem fill : ∃ m' : Model δ b, #m.P = #m'.P ∧ m'.Filled := by
  let B := (axes m.P).filter fun L => m.k ≤ #(centers m.Q L) ∧ m.k ≤ #(bases m.Q L)
  have hs : m.A ⊆ B := by
    intro L hl
    have he := m.active.large L hl
    rw [ends_card (m.k2.trans he.1)] at he
    exact mem_filter.mpr ⟨m.active.axes_sub hl,he⟩
  have hl : ∀ L ∈ B, m.k ≤ #(centers m.Q L) ∧ m.k ≤ #(ends m.Q L) := by
    intro L hL
    have he := (mem_filter.mp hL).2
    rw [ends_card (m.k2.trans he.1)]
    exact he
  have hb : B ⊆ axes m.P := filter_subset _ _
  refine ⟨{ m with A := B, active := m.active.enlarge hs hb hl },rfl,?_⟩
  change m.W ≤ (#(retain m.Q B) : ℝ) + 2 * m.k * (#m.P : ℝ)^2
  have ht : #(isoTriples m.Q) ≤ #(retain m.Q B) + 2 * m.k * #m.P^2 := by
    rw [← retain_all m.active.sub,retain_sum,retain_sum,← sum_sdiff hb,add_comm]
    refine Nat.add_le_add_left ?_ _
    refine le_trans (sum_le_sum ?_) (le_trans
      (sum_le_sum_of_subset (sdiff_subset (s := axes m.P) (t := B))) (fee_sum m.P m.k))
    intro L hL
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hL
    apply fee_of_small m.active.sub m.k2
    by_contra! h
    exact h₂ (mem_filter.mpr ⟨h₁,h⟩)
  exact_mod_cast ht
lemma W₀_pos : 0 < m.W₀ := m.record.mass_pos
lemma original_bound : m.W₀ ≤ 2 * m.R := by
  have h := Nat.cast_le (α := ℝ) |>.mpr m.active.mass
  push_cast at h
  change 31 * m.W₀ ≤ 32 * m.R at h
  linarith [m.W₀_pos]
lemma R_pos : 0 < m.R := by linarith [m.original_bound,m.W₀_pos]
lemma R_le : m.R ≤ m.W := Nat.cast_le.mpr (card_filter_le _ _)
lemma W_pos : 0 < m.W := m.R_pos.trans_le m.R_le
lemma W_le : m.W ≤ m.W₀ := by
  have he := retain_sub m.active.sub (axes m.P)
  rw [retain_all m.active.sub] at he
  exact Nat.cast_le.mpr (card_le_card he)
lemma W₀_le : m.W₀ ≤ 2 * m.W :=
  m.original_bound.trans (by gcongr; exact m.R_le)
lemma size_le : (Fintype.card m.Q : ℝ) ≤ #m.P := by
  rw [Fintype.card_coe]
  exact_mod_cast card_le_card m.active.sub
lemma size_bound : (#m.P : ℝ) ≤ 2 * Fintype.card m.Q := by
  rw [Fintype.card_coe]
  have h := m.active.sites
  exact_mod_cast (show #m.P ≤ 2 * #m.Q by omega)
lemma n_pos : (0:ℝ) < Fintype.card m.Q := by exact_mod_cast m.Npos
lemma k_large (hd : 0 < δ) : (Fintype.card m.Q : ℝ)^(δ/4) ≤ m.k := by
  have hx := m.record.pos
  have hp := Real.rpow_pos_of_pos hx (δ/4)
  have he : ((#m.P : ℝ)^(δ/4))^2 = (#m.P:ℝ)^(δ/2) := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
    ring_nf
  have hu := m.grow
  have hg : (#m.P:ℝ)^(δ/2) < (m.k:ℝ) + 1 := Nat.lt_floor_add_one _
  refine (Real.rpow_le_rpow (by positivity) m.size_le (by positivity : 0 ≤ δ/4)).trans ?_
  nlinarith
end Model
end
end Erdos1087
end

-- Erdos1087.Sites
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
def sites (Q B : Finset (EuclideanSpace ℝ (Fin 2))) : Finset Q := univ.filter fun x => x.val ∈ B
def planeSet {Q : Finset (EuclideanSpace ℝ (Fin 2))} (C : Finset Q) := C.image Subtype.val
variable {Q B : Finset (EuclideanSpace ℝ (Fin 2))}
@[simp] lemma mem_sites {x : Q} : x ∈ sites Q B ↔ x.val ∈ B := by simp [sites]
@[simp] lemma mem_planeSet {x : Q} {C : Finset Q} : x.val ∈ planeSet C ↔ x ∈ C := by
  simp [planeSet]
lemma planeSet_sub (C : Finset Q) : planeSet C ⊆ Q := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property
@[simp] lemma planeSet_card (C : Finset Q) : #(planeSet C) = #C :=
  card_image_of_injective _ Subtype.val_injective
lemma planeSet_sites (hb : B ⊆ Q) : planeSet (sites Q B) = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_sites.mp hy
  · exact fun h => mem_image.mpr ⟨⟨x,hb h⟩,mem_sites.mpr h,rfl⟩
lemma sites_card (hb : B ⊆ Q) : #(sites Q B) = #B := by
  rw [← planeSet_card,planeSet_sites hb]
lemma sum_sites (hb : B ⊆ Q) (f : (EuclideanSpace ℝ (Fin 2)) → ℝ) : ∑ x ∈ sites Q B, f x = ∑ x ∈ B, f x := by
  conv => rhs; rw [← planeSet_sites hb, planeSet, sum_image (Subtype.val_injective.injOn)]
lemma sum_index {α : Type*} (F : Finset α) (f : α → ℝ) :
    (∑ i : F, f i) = ∑ i ∈ F, f i := by
  rw [univ_eq_attach,sum_attach]
lemma prob_sum_weight {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (f : V → ℝ) : ∑ y, prob C y * f y = (∑ y ∈ C, f y) / #C := by
  simp [prob,div_eq_mul_inv,mul_comm,sum_mul]
lemma mass_sites (x : (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (C : Finset Q) :
    OAI.WeakPinned.SmallFiber.mass (prob (sites Q (shell Q x r))) C =
      (#(shell (planeSet C) x r) : ℝ) / #(shell Q x r) := by
  have he : sites Q (shell Q x r) ∩ C = sites Q (shell (planeSet C) x r) := by
    ext y
    simp [shell,y.property,and_comm]
  rw [OAI.WeakPinned.SmallFiber.mass,sum_prob_cell,cellProb,he,
    sites_card (B:=shell (planeSet C) x r) ((filter_subset _ _).trans (planeSet_sub C)),sites_card (B:=shell Q x r) (filter_subset _ _)]
lemma ends_subset (Q : Finset (EuclideanSpace ℝ (Fin 2))) (L : Axis) : ends Q L ⊆ Q := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact (mem_offDiag.mp (mem_filter.mp hp).1).1
lemma centers_subset (Q : Finset (EuclideanSpace ℝ (Fin 2))) (L : Axis) : centers Q L ⊆ Q := filter_subset _ _
def Counts (T : Finset Triple) (q : Q → Q → ℝ) : Prop :=
  ∀ f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ, (#T : ℝ) * (∑ x, ∑ y, q x y * f x y) =
    ∑ t ∈ T, f t.2 t.1.1
namespace Counts
variable {T U : Finset Triple} {q p : Q → Q → ℝ}
lemma point (h : Counts T q) (x y : Q) : (#T : ℝ) * q x y =
    #({t ∈ T | t.2 = x.val ∧ t.1.1 = y.val}) := by
  have e := h (fun a b => if a = x.val ∧ b = y.val then 1 else 0)
  rw [sum_boole] at e
  simpa [mul_ite,ite_and] using e
lemma mono (h : Counts T q) (g : Counts U p) (hs : T ⊆ U) (x y : Q) :
    (#T : ℝ) * q x y ≤ (#U : ℝ) * p x y := by
  rw [h.point,g.point]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))
lemma square (h : Counts T q) (C : Finset Q) :
    (#T : ℝ) * box q C C = #({t ∈ T | t.2 ∈ planeSet C ∧ t.1.1 ∈ planeSet C}) := by
  have e := h (fun a b => if a ∈ planeSet C ∧ b ∈ planeSet C then 1 else 0)
  rw [sum_boole] at e
  simpa [box,mul_ite,ite_and,-univ_eq_attach] using e
lemma crossing (h : Counts T q) (C : Finset Q) :
    (#T : ℝ) * (box q C Cᶜ + box q Cᶜ C) =
      #({t ∈ T | separated (planeSet C) t.2 t.1.1}) := by
  have e := h (fun a b => if separated (planeSet C) a b then 1 else 0)
  rw [sum_boole] at e
  suffices ∀ x y : Q, q x y * (if separated (planeSet C) x y then 1 else 0) =
      (if x ∈ C then if y ∈ Cᶜ then q x y else 0 else 0) +
      (if x ∈ Cᶜ then if y ∈ C then q x y else 0 else 0) by
    rw [← e]
    simp only [this,sum_add_distrib]
    simp [box,-univ_eq_attach,-mem_compl]
  intro x y
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [separated,hx,hy]
lemma marginals (h : Counts T q) {P : Finset (EuclideanSpace ℝ (Fin 2))} (ht : T ⊆ isoTriples P)
    (x : Q) : (#T : ℝ) * ((∑ y, q x y) + ∑ y, q y x) ≤ 2 * #(hitOne P {x.val}) := by
  have h1 : (#T : ℝ) * (∑ y, q x y) = #({t ∈ T | t.2 = x.val}) := by
    have e := h (fun a _ => if a = x.val then 1 else 0)
    rw [sum_boole] at e
    simpa [mul_ite] using e
  have h2 : (#T : ℝ) * (∑ y, q y x) = #({t ∈ T | t.1.1 = x.val}) := by
    have e := h (fun _ b => if b = x.val then 1 else 0)
    rw [sum_boole] at e
    simpa [mul_ite] using e
  rw [mul_add,h1,h2,two_mul]
  apply add_le_add <;> apply Nat.cast_le.mpr <;> apply card_le_card
  · intro t ht'
    obtain ⟨hT,hx⟩ := mem_filter.mp ht'
    exact mem_filter.mpr ⟨ht hT,Or.inr (Or.inr (mem_singleton.mpr hx))⟩
  · intro t ht'
    obtain ⟨hT,hx⟩ := mem_filter.mp ht'
    exact mem_filter.mpr ⟨ht hT,Or.inl (mem_singleton.mpr hx)⟩
end Counts
end
end Erdos1087
end

-- Erdos1087.CircleCounts
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
abbrev Pin := (EuclideanSpace ℝ (Fin 2)) × ℝ
def allPins (Q : Finset (EuclideanSpace ℝ (Fin 2))) := Q ×ˢ radii Q
def ringSet (Q : Finset (EuclideanSpace ℝ (Fin 2))) (p : Pin) := shell Q p.1 p.2
def pins (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) := (allPins Q).filter fun p => k ≤ #(ringSet Q p)
def pinOf (t : Triple) : Pin := (t.2,dist t.2 t.1.1)
def wedges (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :=
  (isoTriples Q).filter fun t => k ≤ #(ringSet Q (pinOf t))
lemma ring_subset (Q : Finset (EuclideanSpace ℝ (Fin 2))) (p : Pin) : ringSet Q p ⊆ Q := filter_subset _ _
lemma wedges_two (Q : Finset (EuclideanSpace ℝ (Fin 2))) : wedges Q 2 = isoTriples Q := by
  refine filter_true_of_mem ?_
  intro t ht
  obtain ⟨hu,hn,he⟩ := mem_filter.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hu).1
  exact one_lt_card.mpr ⟨t.1.1,mem_filter.mpr ⟨ha,rfl⟩,
    t.1.2,mem_filter.mpr ⟨hb,he.symm⟩,hn⟩
lemma pin_fiber {Q : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {p : Pin} (hp : p ∈ pins Q k) :
    (wedges Q k).filter (fun q => pinOf q = p) =
      (ringSet Q p).offDiag ×ˢ {p.1} := by
  ext q
  constructor
  · intro h
    obtain ⟨h₁,rfl⟩ := mem_filter.mp h
    obtain ⟨hu,hn,he⟩ := mem_filter.mp (mem_filter.mp h₁).1
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hu).1
    exact mem_product.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨ha,rfl⟩,
      mem_filter.mpr ⟨hb,he.symm⟩,hn⟩,mem_singleton.mpr rfl⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp h₁
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    obtain ⟨hb',he'⟩ := mem_filter.mp hb
    have hx := mem_singleton.mp h₂
    have hi : pinOf q = p := Prod.ext hx (show dist q.2 q.1.1 = p.2 by rw [hx]; exact he)
    have hc : q.2 ∈ Q := hx.symm ▸ (mem_product.mp (mem_filter.mp hp).1).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ha',hb'⟩,hc⟩,hn,by rw [hx]; exact he.trans he'.symm⟩,
      by rw [hi]; exact (mem_filter.mp hp).2⟩,hi⟩
lemma offDiag_eval (S : Finset (EuclideanSpace ℝ (Fin 2))) (f : (EuclideanSpace ℝ (Fin 2)) → ℝ) :
    ∑ p ∈ S.offDiag, f p.1 = ((#S - 1 : ℕ):ℝ) * ∑ y ∈ S, f y := by
  have hh : ∀ p ∈ S.offDiag, p.1 ∈ S := fun _ h => (mem_offDiag.mp h).1
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hh,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have he : S.offDiag.filter (fun p => p.1 = y) = {y} ×ˢ S.erase y := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_offDiag,mem_product,mem_singleton,mem_erase]
    grind
  rw [he,sum_product,sum_singleton]
  simp only [sum_const,card_erase_of_mem hy,nsmul_eq_mul]
theorem pin_sum (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ) :
    ∑ t ∈ wedges Q k, f t.2 t.1.1 =
      ∑ p ∈ pins Q k, ((#(ringSet Q p) - 1 : ℕ):ℝ) * ∑ y ∈ ringSet Q p, f p.1 y := by
  have hs : ∀ t ∈ wedges Q k, pinOf t ∈ pins Q k := by
    intro t h
    obtain ⟨ht,hh⟩ := mem_filter.mp h
    obtain ⟨hab,hx⟩ := mem_product.mp (mem_filter.mp ht).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image.mpr ⟨(t.2,t.1.1),
      mem_product.mpr ⟨hx,(mem_product.mp hab).1⟩,rfl⟩⟩,hh⟩
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun p hp => ?_
  rw [pin_fiber hp,sum_product]
  simp only [sum_singleton]
  exact offDiag_eval _ _
def pinWeight (Q : Finset (EuclideanSpace ℝ (Fin 2))) (p : Pin) : ℝ :=
  ((#(ringSet Q p) - 1 : ℕ):ℝ) * #(ringSet Q p)
theorem pin_count (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    ∑ p ∈ pins Q k, pinWeight Q p = #(wedges Q k) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,pinWeight] using
    (pin_sum Q k (fun _ _ => 1)).symm
theorem thin_cost (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (#(isoTriples Q):ℝ) ≤ #(wedges Q k) + (k:ℝ) * (#Q:ℝ)^2 := by
  have h : ∑ p ∈ allPins Q, pinWeight Q p = #(isoTriples Q) := by
    unfold allPins
    rw [sum_product,← shell_count Q]
    simp only [Nat.cast_sum,Nat.cast_mul,pinWeight,ringSet,mul_comm]
  have hb : pins Q k ⊆ allPins Q := filter_subset _ _
  rw [← h,← pin_count,← sum_sdiff hb,add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ p ∈ allPins Q \ pins Q k, (k:ℝ) * #(ringSet Q p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
      have hl : #(ringSet Q p) < k := lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨ha,hh⟩)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
    _ ≤ ∑ p ∈ allPins Q, (k:ℝ) * #(ringSet Q p) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
    _ = _ := by
      rw [← mul_sum,allPins,sum_product]
      simp only [ringSet, ← Nat.cast_sum]
      rw [sum_congr rfl (shell_first (Subset.refl Q)),sum_const,smul_eq_mul]
      push_cast
      ring
end
end Erdos1087
end

-- Erdos1087.CircleLaw
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
variable {Q : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
def apex (j : pins Q k) : Q := ⟨j.val.1,(mem_product.mp (mem_filter.mp j.property).1).1⟩
def orbit (j : pins Q k) : Finset Q := sites Q (ringSet Q j.val)
lemma orbit_card (j : pins Q k) : #(orbit j) = #(ringSet Q j.val) :=
  sites_card (ring_subset _ _)
lemma orbit_large (j : pins Q k) : k ≤ #(orbit j) :=
  (mem_filter.mp j.property).2.trans_eq (orbit_card j).symm
lemma orbit_nonempty (hk : 2 ≤ k) (j : pins Q k) : (orbit j).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) (orbit_large j))
lemma apex_off (hk : 2 ≤ k) (j : pins Q k) : apex j ∉ orbit j := by
  intro h
  have he : dist j.val.1 j.val.1 = j.val.2 := (mem_filter.mp (mem_sites.mp h)).2
  rw [dist_self] at he
  have hh : orbit j ⊆ {apex j} := by
    intro y hy
    have h0 : dist j.val.1 y.val = j.val.2 := (mem_filter.mp (mem_sites.mp hy)).2
    exact mem_singleton.mpr (Subtype.ext (dist_eq_zero.mp (h0.trans he.symm)).symm)
  have ht := (hk.trans (orbit_large j)).trans (card_le_card hh)
  simp at ht
def circles (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (hk : 2 ≤ k) (hw : (0:ℝ) < #(wedges Q k)) :
    ShellLaw Q (pins Q k) where
  w j := pinWeight Q j.val / #(wedges Q k)
  p j := prob (orbit j)
  x := apex
  nn _ := by unfold pinWeight; positivity
  total := by
    rw [← sum_div,sum_index _ (pinWeight Q),pin_count,div_self hw.ne']
  pos _ _ := prob_pos _ _
  unit j := sum_prob _ (orbit_nonempty hk j)
  off j := by simp [prob,apex_off hk]
lemma circle_eval (hk : 2 ≤ k) (hw : (0:ℝ) < #(wedges Q k))
    (j : pins Q k) (f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ) :
    (#(wedges Q k):ℝ) * ((circles Q k hk hw).w j *
      ∑ y, (circles Q k hk hw).p j y * f ((circles Q k hk hw).x j) y) =
    ((#(ringSet Q j.val) - 1 : ℕ):ℝ) * ∑ y ∈ ringSet Q j.val, f j.val.1 y := by
  have hp : (0:ℝ) < #(ringSet Q j.val) := by
    rw [← orbit_card]
    exact_mod_cast card_pos.mpr (orbit_nonempty hk j)
  change (#(wedges Q k):ℝ) * (pinWeight Q j.val / #(wedges Q k) *
    ∑ y : Q, prob (orbit j) y * f j.val.1 y) = _
  rw [prob_sum_weight (orbit j) (fun y => f j.val.1 y),orbit_card,orbit,
    sum_sites (ring_subset Q j.val) (f j.val.1),pinWeight]
  field_simp
theorem circle_counts (hk : 2 ≤ k) (hw : (0:ℝ) < #(wedges Q k)) :
    Counts (wedges Q k) (circles Q k hk hw).joint := by
  intro f
  rw [ShellLaw.joint,ShellLaw.edge_expectation _ _ _ (fun x y : Q => f x y),
    mul_sum,pin_sum]
  exact (sum_congr rfl fun j _ => circle_eval hk hw j f).trans
    (sum_index (pins Q k) (fun p => ((#(ringSet Q p) - 1 : ℕ):ℝ) *
      ∑ y ∈ ringSet Q p, f p.1 y))
namespace Model
variable {δ b : ℝ} (m : Model δ b)
lemma circle_radii {k : ℕ} (hk : 2 ≤ k) :
    ∃ t : pins m.Q k → m.K, ∀ j y, y ∈ orbit j →
      (m.Z₁ (apex j)-m.Z₁ y)*(m.Z₂ (apex j)-m.Z₂ y) = t j := by
  choose a ha using (fun j : pins m.Q k => orbit_nonempty hk j)
  refine ⟨fun j => (m.Z₁ (apex j)-m.Z₁ (a j))*(m.Z₂ (apex j)-m.Z₂ (a j)),?_⟩
  intro j y hy
  apply (m.pattern _ _ _ _).mpr
  have he : dist j.val.1 y.val = j.val.2 := (mem_filter.mp (mem_sites.mp hy)).2
  exact he.trans (show dist j.val.1 (a j).val = j.val.2 from
    (mem_filter.mp (mem_sites.mp (ha j))).2).symm
lemma full_pos : (0:ℝ) < #(wedges m.Q 2) := by rw [wedges_two]; exact m.W_pos
def full : ShellLaw m.Q (pins m.Q 2) := circles m.Q 2 le_rfl m.full_pos
lemma full_counts : Counts (isoTriples m.Q) m.full.joint := by
  have he := circle_counts le_rfl m.full_pos
  change Counts (wedges m.Q 2) m.full.joint at he
  rwa [wedges_two] at he
lemma full_radial : ∃ t : pins m.Q 2 → m.K, m.full.Radial m.Z₁ m.Z₂ t := by
  obtain ⟨t,ht⟩ := m.circle_radii (k:=2) le_rfl
  refine ⟨t,fun j y hy => ht j y ?_⟩
  by_contra h
  exact hy (by simp [full,circles,prob,h])
end Model
end
end Erdos1087
end

-- Erdos1087.CircleMoment
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
namespace Model
variable {δ b : ℝ} (m : Model δ b)
def charge (B : Finset (EuclideanSpace ℝ (Fin 2))) (p : Pin) : ℝ :=
  pinWeight m.Q p * ((#(ringSet B p):ℝ) / #(ringSet m.Q p)) ^ 2
lemma charge_sum {B : Finset (EuclideanSpace ℝ (Fin 2))} (hs : B ⊆ m.Q) :
    ∑ p ∈ B ×ˢ radii m.Q, m.charge B p ≤ (#(isoTriples B):ℝ) + (#B:ℝ)^2 := by
  have he (s : ℕ) : ((s-1:ℕ):ℝ) * s = (s:ℝ)*((s:ℝ)-1) := by
    cases s <;> simp [mul_comm]
  rw [sum_product]
  simp only [charge,pinWeight,he,ringSet]
  exact weighted_shell_moment hs
lemma charge_eval (C : Finset m.Q) (j : pins m.Q 2) :
    m.W * (m.full.w j * (if m.full.x j ∈ C then
      (OAI.WeakPinned.SmallFiber.mass (m.full.p j) C)^2 else 0)) =
    if j.val.1 ∈ planeSet C then m.charge (planeSet C) j.val else 0 := by
  have he : m.full.w j = pinWeight m.Q j.val / m.W := by
    simp only [full,circles,wedges_two,W]
  have hu : j.val.1 ∈ planeSet C ↔ m.full.x j ∈ C := mem_planeSet (x:=apex j) (C:=C)
  simp only [hu]
  rw [he,← mul_assoc,mul_div_cancel₀ _ m.W_pos.ne']
  by_cases hx : m.full.x j ∈ C
  · simp only [hx,ite_true]
    exact congrArg (fun z => pinWeight m.Q j.val * z^2) (mass_sites j.val.1 j.val.2 C)
  · simp [hx]
theorem full_moment (C : Finset m.Q) :
    m.W * m.full.moment C ≤ (#(isoTriples (planeSet C)):ℝ) + (#C:ℝ)^2 := by
  have hs := m.charge_sum (planeSet_sub C)
  rw [planeSet_card] at hs
  refine le_trans ?_ hs
  unfold ShellLaw.moment
  rw [mul_sum]
  simp_rw [m.charge_eval C]
  rw [sum_index (pins m.Q 2) (fun p =>
    if p.1 ∈ planeSet C then m.charge (planeSet C) p else 0),← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
    unfold charge pinWeight; positivity
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact mem_product.mpr ⟨hb,(mem_product.mp (mem_filter.mp ha).1).2⟩
end Model
end
end Erdos1087
end

-- Erdos1087.RichAxes
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
namespace Model
variable {δ b : ℝ} (m : Model δ b)
def axisLaw : AxisFamily m.Q m.A where
  w i := (#(ends m.Q i.val) : ℝ) * #(centers m.Q i.val) / m.R
  L i := sites m.Q (centers m.Q i.val)
  R i := sites m.Q (ends m.Q i.val)
  nn _ := by have := m.R_pos; positivity
  total := by
    rw [sum_index m.A (fun L => (#(ends m.Q L) : ℝ) * #(centers m.Q L) / m.R),
      ← sum_div,div_eq_iff m.R_pos.ne',one_mul]
    unfold R
    exact_mod_cast (m.active.axis_count m.k2).symm
  L2 i := by
    rw [sites_card (centers_subset _ _)]
    exact m.k2.trans (m.active.large i.val i.property).1
  R2 i := by
    rw [sites_card (ends_subset _ _)]
    exact m.k2.trans (m.active.large i.val i.property).2
  sep i := by
    apply disjoint_left.mpr
    exact fun _ ha hb => disjoint_left.mp Core.axis_disjoint (mem_sites.mp ha) (mem_sites.mp hb)
lemma axis_large (hd : 0 < δ) (i : m.A) :
    (Fintype.card m.Q:ℝ)^(δ/4) ≤ #(m.axisLaw.L i) ∧
    (Fintype.card m.Q:ℝ)^(δ/4) ≤ #(m.axisLaw.R i) := by
  simp only [axisLaw,sites_card (centers_subset _ _),sites_card (ends_subset _ _)]
  exact ⟨(m.k_large hd).trans (Nat.cast_le.mpr (m.active.large i.val i.property).1),
    (m.k_large hd).trans (Nat.cast_le.mpr (m.active.large i.val i.property).2)⟩
lemma axis_integral (i : m.A) (f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ) :
    m.R * (m.axisLaw.w i *
      (∑ x, ∑ y, prob (m.axisLaw.L i) x * prob (m.axisLaw.R i) y * f x y)) =
      ∑ y ∈ ends m.Q i.val, ∑ x ∈ centers m.Q i.val, f x y := by
  let L := m.axisLaw.L i
  let D := m.axisLaw.R i
  have hl : (0:ℝ) < #L := by
    exact_mod_cast (by decide : 0 < 2).trans_le (m.axisLaw.L2 i)
  have hd : (0:ℝ) < #D := by
    exact_mod_cast (by decide : 0 < 2).trans_le (m.axisLaw.R2 i)
  have hw : m.axisLaw.w i = (#D:ℝ) * #L / m.R := by
    simp only [L,D,axisLaw,sites_card (centers_subset _ _),sites_card (ends_subset _ _)]
  have he (y : m.Q) : (∑ x, prob L x * prob D y * f x y) =
      prob D y * ((∑ x ∈ centers m.Q i.val, f x y) / #L) := by
    rw [← sum_sites (centers_subset m.Q i.val) (fun x => f x y)]
    change _ = prob D y * ((∑ x ∈ L, f x y) / #L)
    rw [← prob_sum_weight L (fun x => f x y),mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hw,sum_comm]
  change m.R * ((#D:ℝ) * #L / m.R * (∑ y, ∑ x, prob L x * prob D y * f x y)) = _
  simp_rw [he]
  rw [prob_sum_weight D (fun y => (∑ x ∈ centers m.Q i.val, f x y) / #L),
    ← sum_div,← sum_sites (ends_subset m.Q i.val)
      (fun y => ∑ x ∈ centers m.Q i.val, f x y)]
  change _ = ∑ y ∈ D, ∑ x ∈ centers m.Q i.val, f x y
  have := m.R_pos
  field_simp
theorem axis_counts : Counts (retain m.Q m.A) m.axisLaw.joint := by
  intro f
  rw [AxisFamily.joint, prodLaw_eval,mul_sum,
    m.active.product_sum m.k2 (fun _ x y => f x y)]
  exact (sum_congr rfl fun i _ => m.axis_integral i f).trans
    (sum_index m.A (fun L => ∑ y ∈ ends m.Q L, ∑ x ∈ centers m.Q L, f x y))
end Model
end
end Erdos1087
end

-- Erdos1087.Discard
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
lemma Counts.distance {Q : Finset (EuclideanSpace ℝ (Fin 2))} {T U : Finset Triple} {q p : Q → Q → ℝ}
    (h : Counts T q) (g : Counts U p) (hs : T ⊆ U)
    (hn : ∀ x y, 0 ≤ q x y) (hq : (∑ x, ∑ y, q x y) = 1)
    (hp : (∑ x, ∑ y, p x y) = 1) :
    (#U:ℝ) * (∑ x, ∑ y, |q x y - p x y|) ≤ 2 * ((#U:ℝ) - #T) := by
  have he : (#T:ℝ) ≤ #U := by exact_mod_cast card_le_card hs
  have hi (x y : Q) : (#U:ℝ) * |q x y - p x y| ≤
      ((#U:ℝ) - #T) * q x y + ((#U:ℝ) * p x y - #T * q x y) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) #U), ← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) #U)]
    have hh := h.mono g hs x y
    have ho := mul_nonneg (sub_nonneg.mpr he) (hn x y)
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ x, ∑ y, (((#U:ℝ) - #T) * q x y + ((#U:ℝ) * p x y - #T * q x y)) := by
      simp only [mul_sum]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => hi x y
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hq,hp]
      ring
namespace Model
variable {δ b : ℝ} (m : Model δ b)
abbrev H := (#(wedges m.Q m.k):ℝ)
lemma thin : m.W ≤ m.H + m.k * (#m.P:ℝ)^2 := by
  refine (thin_cost m.Q m.k).trans (add_le_add le_rfl ?_)
  have hs := card_le_card m.active.sub
  gcongr
lemma H_le : m.H ≤ m.W := Nat.cast_le.mpr (card_filter_le _ _)
lemma rich_lower : m.W₀ ≤ 4 * m.H := by
  have ht : 256 * (m.k:ℝ) * (#m.P:ℝ)^2 ≤ m.W₀ := m.record.threshold_cost m.grow
  linarith [m.W₀_le,m.thin,m.W₀_pos]
lemma H_pos : 0 < m.H := by linarith [m.rich_lower,m.W₀_pos]
def sample : Sampling m.Q (pins m.Q m.k) where
  source := apex
  targets := orbit
  fiberWeight := (circles m.Q m.k m.k2 m.H_pos).w
  fiberWeight_nonneg := (circles m.Q m.k m.k2 m.H_pos).nn
  no_loop := apex_off m.k2
  nonempty := orbit_nonempty m.k2
  Inc := m.A
  fin := inferInstance
  axes := m.axisLaw
lemma normalized : m.sample.Normalized := (circles m.Q m.k m.k2 m.H_pos).total
lemma sample_counts : Counts (wedges m.Q m.k) m.sample.edgeLaw :=
  circle_counts m.k2 m.H_pos
lemma total_loss (hf : m.Filled) : m.W * m.sample.loss ≤ 6 * m.k * (#m.P:ℝ)^2 := by
  have hi := m.axis_counts.distance m.full_counts (filter_subset _ _)
    m.axisLaw.joint_nn m.axisLaw.joint_total m.full.joint_total
  have ho := m.sample_counts.distance m.full_counts (filter_subset _ _)
    m.sample.edgeLaw_nonneg (m.sample.sum_edgeLaw m.normalized) m.full.joint_total
  let a : ℝ := ∑ x, ∑ y, |m.axisLaw.joint x y - m.full.joint x y|
  let c : ℝ := ∑ x, ∑ y, |m.sample.edgeLaw x y - m.full.joint x y|
  change m.W * a ≤ 2 * (m.W - m.R) at hi
  change m.W * c ≤ 2 * (m.W - m.H) at ho
  have hu : m.sample.loss ≤ c + a := by
    rw [Sampling.loss,sum_comm]
    unfold c a
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [abs_sub_comm (m.axisLaw.joint x y)]
    exact abs_sub_le _ _ _
  refine (mul_le_mul_of_nonneg_left hu m.W_pos.le).trans ?_
  unfold Filled at hf
  linarith [m.thin]
lemma threshold_decay (hd : 0 < δ) :
    (m.k:ℝ) * (#m.P:ℝ)^2 ≤ m.W₀ * decay (Fintype.card m.Q) (δ/4) := by
  have hx := m.record.pos
  have hn := m.n_pos
  rw [decay,Real.rpow_neg hn.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hk : (m.k:ℝ) ≤ (#m.P:ℝ)^(δ/2) := Nat.floor_le (by positivity)
  have hs := (m.k_large hd).trans hk
  refine le_trans ?_ m.record.above.le
  rw [scale_identity hx,mul_right_comm (m.k:ℝ)]
  gcongr
lemma loss_bound (hd : 0 < δ) (hf : m.Filled) :
    m.sample.loss ≤ 12 * decay (Fintype.card m.Q) (δ/4) := by
  apply le_of_mul_le_mul_left _ m.W_pos
  have hs := mul_le_mul_of_nonneg_right m.W₀_le (decay_pos m.Npos (δ/4)).le
  linarith [m.total_loss hf,m.threshold_decay hd]
end Model
end
end Erdos1087
end

-- Erdos1087.LegBounds
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
namespace Model
variable {δ b : ℝ} (m : Model δ b)
lemma all_sub : isoTriples m.Q ⊆ isoTriples m.P := by
  have he := retain_sub m.active.sub (axes m.P)
  rwa [retain_all m.active.sub] at he
lemma marginal_bound (hb : 0 < b) {T : Finset Triple} {q : m.Q → m.Q → ℝ}
    (h : Counts T q) (hs : T ⊆ isoTriples m.P) (hu : m.W₀ ≤ 4 * #T) (x : m.Q) :
    (∑ y, q x y) + (∑ y, q y x) ≤ (24/b) * prob univ x := by
  have ht : (0:ℝ) < #T := by linarith [m.W₀_pos]
  have hn := m.n_pos
  simp only [prob,mem_univ,ite_true,card_univ,mul_one_div]
  apply le_of_mul_le_mul_left _ ht
  refine (h.marginals hs x).trans ?_
  have hm : (#(hitOne m.P {x.val}):ℝ) * Fintype.card m.Q * b ≤ 3 * m.W₀ :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left m.size_le (by positivity)) hb.le) (m.active.upper x.val x.property)
  field_simp
  linarith
lemma record_density (C : Finset m.Q) :
    (#(planeSet C):ℝ) / #m.P ≤ dens C := by
  rw [planeSet_card,dens]
  exact div_le_div_of_nonneg_left (by positivity) m.n_pos m.size_le
lemma density_record (C : Finset m.Q) :
    dens C ≤ 2 * ((#(planeSet C):ℝ) / #m.P) := by
  rw [planeSet_card,dens,← mul_div_assoc,div_le_div_iff₀ m.n_pos m.record.pos]
  exact (mul_le_mul_of_nonneg_left m.size_bound (Nat.cast_nonneg #C)).trans_eq (by ring)
lemma record_power (C : Finset m.Q) {u v : ℝ} (hv : 0 < v) (h : v ≤ u) :
    ((#(planeSet C) : ℝ) / #m.P)^u ≤ dens C ^ v := by
  refine (Real.rpow_le_rpow (by positivity) (m.record_density C)
    (hv.le.trans h)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (dens_nonneg _) (dens_le_one _) h
    (by intro _ hu; linarith)
theorem axis_square (hd : 0 < δ) (hd' : δ < 1) (C : Finset m.Q) :
    box m.axisLaw.joint C C ≤ 32 * dens C ^ (1+δ/4) := by
  rcases Nat.eq_zero_or_pos #C with hc | hc
  · rw [card_eq_zero.mp hc]
    simp only [box,sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (dens_nonneg _) _)
  have hp : 0 < #(planeSet C) := by simpa using hc
  have he := m.leg_concentration hd hd' (planeSet_sub C) hp
  rw [m.leg_product,← m.axis_counts.square] at he
  apply le_of_mul_le_mul_left _ m.R_pos
  refine he.trans ?_
  have hh := m.record_power C (v:=1+δ/4) (u:=1+δ) (by linarith) (by linarith)
  calc
    _ ≤ 16 * (2 * m.R) * dens C ^ (1+δ/4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left m.original_bound (by norm_num)) hh
        (by positivity) (by have := m.R_pos; positivity)
    _ = _ := by ring
theorem axis_cut (hd : 0 < δ) (C : Finset m.Q) (hc : 2 * #C ≤ Fintype.card m.Q) :
    dens C ≤ 32 * (box m.axisLaw.joint C Cᶜ + box m.axisLaw.joint Cᶜ C) := by
  have hs : 2 * #(planeSet C) ≤ #m.Q := by
    simpa only [Fintype.card_coe,planeSet_card] using hc
  have he := m.leg_expansion hd (planeSet_sub C) hs
  unfold mixedLegs at he
  rw [← m.axis_counts.crossing] at he
  have h₁ := mul_le_mul_of_nonneg_left (m.density_record C) m.W₀_pos.le
  have h₂ := mul_le_mul_of_nonneg_right (m.R_le.trans m.W_le) (dens_nonneg C)
  change m.W₀ * _ / 16 ≤ m.R * _ at he
  apply le_of_mul_le_mul_left _ m.R_pos
  linarith
lemma dominated (x y : m.Q) : m.axisLaw.joint x y ≤ 2 * m.full.joint x y := by
  have hh := m.axis_counts.mono m.full_counts (filter_subset _ _) x y
  apply le_of_mul_le_mul_left _ m.R_pos
  exact hh.trans ((mul_le_mul_of_nonneg_right (m.W_le.trans m.original_bound)
    (m.full.joint_nn x y)).trans_eq (by ring))
end Model
end
end Erdos1087
end

-- Erdos1087.MomentBound
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
namespace Model
variable {δ b : ℝ} (m : Model δ b)
lemma card_squared (hd : 0 < δ) (C : Finset m.Q) :
    (#C:ℝ)^2 ≤ m.W₀ * decay (Fintype.card m.Q) (δ/4) * dens C ^ 2 := by
  have hs : 1 ≤ (m.k:ℝ) := by exact_mod_cast (by decide : 1 ≤ 2).trans m.k2
  have he := m.record_density C
  rw [planeSet_card,div_le_iff₀ m.record.pos] at he
  calc
    _ ≤ (dens C * (#m.P:ℝ))^2 := pow_le_pow_left₀ (by positivity) he 2
    _ ≤ (m.k:ℝ) * (#m.P:ℝ)^2 * dens C ^ 2 := by
      rw [mul_pow,mul_comm (dens C ^ 2)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hs) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.threshold_decay hd) (sq_nonneg _)
lemma triples_control (hd : 0 < δ) (C : Finset m.Q) (hc : 2 ≤ #C) :
    (#(isoTriples (planeSet C)):ℝ) ≤ m.W₀ * dens C ^ (δ/4) * dens C ^ 2 := by
  have hu := m.record.extremal (planeSet C) (card_le_card ((planeSet_sub C).trans m.active.sub))
  have hp : 0 < dens C := div_pos (by exact_mod_cast (by omega : 0 < #C)) m.n_pos
  refine hu.trans ?_
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (m.record_power C (by push_cast; linarith)
    (by push_cast; linarith)) m.W₀_pos.le
theorem moment_bound (hd : 0 < δ) {M : ℝ} (hm : 4 ≤ M) (C : Finset m.Q) (hc : 2 ≤ #C) :
    m.full.moment C ≤ M * (dens C ^ (δ/4) + decay (Fintype.card m.Q) (δ/4)) *
      pairCell univ C := by
  let a := dens C ^ (δ/4) + decay (Fintype.card m.Q) (δ/4)
  have ha : 0 ≤ a := add_nonneg (Real.rpow_nonneg (dens_nonneg _) _)
    (decay_pos m.Npos _).le
  have hh : 1/2 * dens C ^ 2 ≤ pairCell univ C := by
    simpa only [cellProb,univ_inter,card_univ,dens] using (uniform_pair_comparison C hc).1
  have hw := m.W_pos
  apply le_of_mul_le_mul_left _ hw
  refine (m.full_moment C).trans ?_
  calc
    _ ≤ m.W₀ * a * dens C ^ 2 := by
      unfold a
      rw [mul_add,add_mul]
      exact add_le_add (m.triples_control hd C hc) (m.card_squared hd C)
    _ ≤ 2 * m.W * a * dens C ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m.W₀_le ha) (sq_nonneg _)
    _ = m.W * (4 * a * (1/2 * dens C ^ 2)) := by ring
    _ ≤ m.W * (M * a * pairCell univ C) := by
      gcongr
end Model
end
end Erdos1087
end

-- Erdos1087.Assembly
noncomputable section
open Finset OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
namespace Model
variable {δ b : ℝ} (m : Model δ b)
lemma regular (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < b) {M : ℝ}
    (hm : 32 ≤ M) (hm' : 24/b ≤ M) : m.axisLaw.Regular (δ/4) M := by
  refine ⟨m.N2,by positivity,by linarith,by linarith,
    fun i => (m.axis_large hd i).1, fun i => (m.axis_large hd i).2,?_,?_,?_⟩
  · intro x
    have hu : m.W₀ ≤ 4 * m.R := by linarith [m.R_pos,m.original_bound]
    exact (m.marginal_bound hb m.axis_counts (retain_sub m.active.sub _) hu x).trans
      (mul_le_mul_of_nonneg_right hm' (prob_pos _ _))
  · intro C
    exact (m.axis_square hd hd' C).trans (mul_le_mul_of_nonneg_right hm
      (Real.rpow_nonneg (dens_nonneg _) _))
  · intro C hc
    have hu (C D : Finset m.Q) : 0 ≤ box m.axisLaw.joint C D :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => m.axisLaw.joint_nn x y
    exact (m.axis_cut hd C hc).trans
      (mul_le_mul_of_nonneg_right hm (add_nonneg (hu ..) (hu ..)))
lemma control (hd : 0 < δ) (hb : 0 < b) {M : ℝ}
    (hm : 32 ≤ M) (hm' : 24/b ≤ M) : m.full.Control (δ/4) M := by
  refine ⟨m.N2,by linarith,by positivity,?_,m.moment_bound hd (by linarith)⟩
  intro x
  have hu : m.W₀ ≤ 4 * m.W := by linarith [m.W_pos,m.W₀_le]
  exact (m.marginal_bound hb m.full_counts m.all_sub hu x).trans
    (mul_le_mul_of_nonneg_right hm' (prob_pos _ _))
theorem build_frame (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < b)
    (hf : m.Filled) {M : ℝ} (hm : 32 ≤ M) (hm' : 24/b ≤ M) :
    m.Frame m.sample m.full (δ/4) M := by
  have hu : m.Admissible m.axisLaw m.full (δ/4) M :=
    ⟨m.regular hd hd' hb hm hm',m.control hd hb hm hm',m.dominated,m.full_radial⟩
  refine ⟨hu,m.normalized,fun j => m.k2.trans (orbit_large j),fun j =>
    (m.k_large hd).trans (Nat.cast_le.mpr (orbit_large j)),?_,?_,m.circle_radii m.k2⟩
  · intro x
    exact (m.marginal_bound hb m.sample_counts ((filter_subset _ _).trans m.all_sub)
      m.rich_lower x).trans (mul_le_mul_of_nonneg_right hm' (prob_pos _ _))
  · exact (m.loss_bound hd hf).trans (mul_le_mul_of_nonneg_right (by linarith)
      (decay_pos m.Npos _).le)
end Model
end
end Erdos1087
end

-- Erdos1087.Statement
noncomputable section
open Filter Asymptotics Finset
open scoped EuclideanGeometry
namespace Erdos1087
namespace Correspondence
open scoped Classical
noncomputable def count (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((P.powersetCard 4).filter (fun S =>
    (S.offDiag.image (fun pair => dist pair.1 pair.2)).card < S.card.choose 2)).card
noncomputable def maximum (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ count P = m}
def statement : Prop :=
  ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (maximum n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)
theorem count_eq (P : Finset (EuclideanSpace ℝ (Fin 2))) : count P = degenerateCount P := by
  unfold count degenerateCount
  congr 1
  ext S
  simp only [mem_filter,HasRepeatedDistance,distinctDistances,distanceSet]
theorem maximum_eq : maximum = f := by
  funext n
  simp only [maximum, f, count_eq]
theorem statement_iff : statement ↔ Target := by rw [statement, maximum_eq]; rfl
theorem exact_reduction : statement ↔ NoLargeModels :=
  statement_iff.trans target_iff_noLargeModels
end Correspondence
theorem upper_ge_half (ε : ℝ) (he : 1/2 ≤ ε) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) := by
  apply erdos_1087.variants.upper.trans
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [one_mul,Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
end Erdos1087
end

-- Erdos1087.Solution
noncomputable section
open Filter Finset Asymptotics
namespace Erdos1087
theorem no_large_models : NoLargeModels := by
  intro δ b hd hd' hb h
  let M := 32 + 24/b
  have hm : 32 ≤ M := le_add_of_nonneg_right (by positivity)
  have hm' : 24/b ≤ M := le_add_of_nonneg_left (by norm_num)
  obtain ⟨N,hN⟩ := frame_bound (d:=δ/4) (M:=M) δ b (by positivity)
    (by linarith) (by linarith)
  obtain ⟨m₀,h₀⟩ := h (2*N)
  obtain ⟨m,he,hf⟩ := m₀.fill
  let X : Data δ b (δ/4) M := {
    m := m, U := pins m.Q m.k, J := pins m.Q 2, fu := inferInstance, fj := inferInstance,
    G := m.sample, S := m.full, frame := m.build_frame hd hd' hb hf hm hm' }
  have hu : Fintype.card m.Q ≤ N := hN X
  rw [Fintype.card_coe] at hu
  have hs := m.active.sites
  omega
theorem erdos_1087 :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) :=
  erdos_1087_of_noLargeModels no_large_models
theorem Correspondence.solution : Correspondence.statement :=
  Correspondence.exact_reduction.mpr no_large_models
end Erdos1087
end

-- Erdos1087.Correspondence
noncomputable section
open Finset Erdos1087
namespace ErdosPurdy
noncomputable section
open scoped Classical
def length (T : Finset Plane) : ℝ := Metric.diam (T : Set Plane)
lemma length_pair (a b : Plane) : length {a,b} = dist a b := by
  rw [length,coe_pair,Metric.diam_pair]
lemma lengths_eq (S : Finset Plane) :
    distanceSet S = (S.powersetCard 2).image length := by
  ext r
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    exact mem_image.mpr ⟨{a,b},mem_powersetCard.mpr
      ⟨by simp [insert_subset_iff,ha,hb],card_pair hne⟩,length_pair a b⟩
  · intro h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hU
    obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hc
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr
      ⟨hs (by simp),hs (by simp),hne⟩,(length_pair a b).symm⟩
theorem repeat_iff (S : Finset Plane) : repeats S ↔ HasRepeatedDistance S := by
  rw [HasRepeatedDistance,distinctDistances,lengths_eq,← card_powersetCard 2 S,
    lt_iff_le_and_ne,and_iff_right card_image_le,Ne,card_image_iff]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hn,he⟩ hi
    apply hn
    apply hi
    · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,ha,hb],card_pair hab⟩
    · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hc,hd],card_pair hcd⟩
    · rw [length_pair,length_pair,he]
  · intro hi
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨A,hA,B,hB,he,hn⟩ := hi
    obtain ⟨ha,hm⟩ := mem_powersetCard.mp hA
    obtain ⟨hb,hk⟩ := mem_powersetCard.mp hB
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hm
    obtain ⟨c,d,hcd,rfl⟩ := card_eq_two.mp hk
    rw [length_pair,length_pair] at he
    exact ⟨a,ha (by simp),b,ha (by simp),c,hb (by simp),d,hb (by simp),hab,hcd,hn,he⟩
theorem count_eq (P : Finset Plane) : count P = degenerateCount P := by
  unfold count degenerateCount
  congr 1
  ext S
  simp only [mem_filter,repeat_iff]
theorem greatest (n : ℕ) :
    IsGreatest {k : ℕ | ∃ P : Finset Plane, #P = n ∧ count P = k} (f n) := by
  simp only [count_eq]
  let T := {k : ℕ | ∃ P : Finset Plane, #P = n ∧ degenerateCount P = k}
  have ht : T.Nonempty := by
    obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq Plane n
    exact ⟨_,P,hP,rfl⟩
  have hb : BddAbove T := by
    refine ⟨n.choose 4,?_⟩
    rintro k ⟨P,hP,rfl⟩
    exact hP ▸ degenerateCount_le P
  refine ⟨Nat.sSup_mem ht hb,?_⟩
  rintro k ⟨P,hP,rfl⟩
  exact hP ▸ degenerateCount_le_f P
end
end ErdosPurdy
end

