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
import Conjectures.Erdos.P1087.Cuts

-- Adapted for 4.36.0 from Ghuffy1/erdos-1087, f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc.
-- Howe, Huffman, Kohlmeyer and Kruer, with earlier results and code from
-- OpenAI, ChironTheCentaur and The Formal Conjectures Authors.
-- Apache License, Version 2.0. See credits in P1087 and the linked source notices.

-- Erdos1087.FiberTransport
noncomputable section
namespace OAI
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators
namespace WeakPinned.Hierarchy.Depth
open MeasureTheory Cuts
open scoped BigOperators
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)
lemma cutLength_bound (f : Finset P → ℝ) (hfu : f Finset.univ=0)
    (hfs : ∀ x, f {x}=0) (C : Finset P) :
    |d.cutLength f C|≤2*d.radius*|f C| := by
  rw [← Real.norm_eq_abs,cutLength]
  apply (norm_integral_le_integral_norm _).trans
  exact integral_bound_supported d.radius_nonneg (d.integrable_cutAt f hfu hfs C).norm
    (d.cutAt_bound f C) (fun r hr => by rw [d.cutAt_vanish f hfu hfs C r hr,norm_zero])
lemma sum_cutLength_univ (f : Finset P → ℝ) (g : Finset P → ℝ) :
    (∑ C ∈ d.allCuts, d.cutLength f C*g C)=∑ C, d.cutLength f C*g C := by
  exact Finset.sum_subset (Finset.subset_univ _) (fun C _ hC => by rw [d.cutLength_outside f C hC,zero_mul])
lemma cutLength_mul (f g : Finset P → ℝ) (C : Finset P) :
    d.cutLength (fun B => f B*g B) C=d.cutLength f C*g C := by
  unfold cutLength
  rw [← integral_mul_const]
  congr 1
  funext r
  simp only [cutAt,ite_mul,zero_mul]
lemma cutLength_difference_le (f g : Finset P → ℝ)
    (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0)
    (hgu : g Finset.univ=0) (hgs : ∀ x, g {x}=0) (C : Finset P) :
    |d.cutLength f C-d.cutLength g C|≤d.cutLength (fun B => |f B-g B|) C := by
  rw [cutLength,cutLength,← integral_sub (d.integrable_cutAt f hfu hfs C) (d.integrable_cutAt g hgu hgs C)]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans_eq
  congr 1
  funext r
  simp only [cutAt,Real.norm_eq_abs]
  split_ifs <;> simp
lemma distance_cut_difference (f g : Finset P → ℝ)
    (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0)
    (hgu : g Finset.univ=0) (hgs : ∀ x, g {x}=0) (x y : P) :
    |distance d.allCuts (d.cutLength f) x y-distance d.allCuts (d.cutLength g) x y|≤
      ∑ C ∈ d.allCuts, d.cutLength (fun B => |f B-g B|) C := by
  unfold distance
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro C hC
  rw [← sub_mul,abs_mul,abs_abs]
  have hi : |ind C x-ind C y|≤1 := by unfold ind; split_ifs <;> norm_num
  have h1 := mul_le_mul_of_nonneg_right (d.cutLength_difference_le f g hfu hfs hgu hgs C) (abs_nonneg (ind C x-ind C y))
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hi (d.cutLength_nonneg _ (fun B => abs_nonneg _) C))
lemma root_cut_difference (f g : Finset P → ℝ)
    (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0)
    (hgu : g Finset.univ=0) (hgs : ∀ x, g {x}=0) (y : P) :
    |rootDistance d.allCuts (d.cutLength f) y-rootDistance d.allCuts (d.cutLength g) y|≤
      ∑ C ∈ d.allCuts, d.cutLength (fun B => |f B-g B|) C := by
  unfold rootDistance
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro C hC
  rw [← sub_mul,abs_mul]
  have hi : |ind C y|≤1 := by unfold ind; split_ifs <;> norm_num
  have h1 := mul_le_mul_of_nonneg_right (d.cutLength_difference_le f g hfu hfs hgu hgs C) (abs_nonneg (ind C y))
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hi (d.cutLength_nonneg _ (fun B => abs_nonneg _) C))
lemma cost_cut_formula (f : Finset P → ℝ) (p a : P → ℝ) :
    cost d.allCuts (d.cutLength f) p a =
      ∑ C ∈ d.allCuts, d.cutLength (fun B => f B*|Cuts.mass p B-Cuts.mass a B|) C := by
  simp only [cost,d.cutLength_mul]
variable {Ω : Type u2} [MeasurableSpace Ω] (D : Ω → Depth P)
    (hD : ∀ x y, Measurable (fun ω => (D ω).value x y))
include hD
lemma measurable_cutLength_param (f : Finset P → ℝ) (C : Finset P) :
    Measurable (fun ω => (D ω).cutLength f C) := by
  have hm : Measurable (fun p : Ω×ℝ => (D p.1).cutAt f C p.2) :=
    (measurable_of_finite (fun s : Finset (Finset P) => if C ∈ s then f C else 0)).comp
    (measurable_cells_param (P:=P) (Ω:=Ω×ℝ) (fun p : Ω×ℝ => D p.1)
      (fun x y => (hD x y).comp measurable_fst) Prod.snd measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable
lemma integrable_cutLength_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (C : Finset P) :
    Integrable (fun ω => (D ω).cutLength f C) μ := by
  apply (((integrable_radius_param D hi).const_mul 2).mul_const |f C|).mono'
    (measurable_cutLength_param D hD f C).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => (D ω).cutLength_bound f hfu hfs C)
lemma integrable_cutSum_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f g : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) :
    Integrable (fun ω => ∑ C ∈ (D ω).allCuts, (D ω).cutLength f C*g C) μ := by
  simp only [sum_cutLength_univ]
  exact integrable_finsetSum _ (fun C _ => (integrable_cutLength_param D hD hi f hfu hfs C).mul_const (g C))
lemma integrable_cutDistance_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (x y : P) :
    Integrable (fun ω => distance (D ω).allCuts ((D ω).cutLength f) x y) μ :=
  integrable_cutSum_param D hD hi f (fun B => |ind B x-ind B y|) hfu hfs
lemma integrable_rootDistance_param {μ : Measure Ω}
    (hi : ∀ x y, Integrable (fun ω => (D ω).value x y) μ)
    (f : Finset P → ℝ) (hfu : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (y : P) :
    Integrable (fun ω => rootDistance (D ω).allCuts ((D ω).cutLength f) y) μ :=
  integrable_cutSum_param D hD hi f (fun B => ind B y) hfu hfs
end WeakPinned.Hierarchy.Depth
namespace WeakPinned.Cuts
lemma tent_lipschitzWith (δ : ℝ) : LipschitzWith 1 (tent δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tent_lipschitz δ x y
end WeakPinned.Cuts
namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance Cuts
open scoped BigOperators
variable {P : Type u3} [Fintype P] [DecidableEq P]
variable {K : Type u4} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
include h₁ h₂
lemma arch_cross_defect (v : NumberField.InfinitePlace K) (x y z : P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (t : K)
    (hy : (Z₁ x-Z₁ y)*(Z₂ x-Z₂ y)=t) (hz : (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t) :
    (fun ω => (arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-
      ((arch Z₂ v ω).value y z+(Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))))) =ᵐ[Grid.fullLaw]
    (fun ω => Grid.error ω (v.embedding (Z₁ y)) (v.embedding (Z₁ z))-
      Grid.error ω (v.embedding (Z₁ x)) (v.embedding (Z₁ z))-
      Grid.error ω (v.embedding (Z₂ y)) (v.embedding (Z₂ z))) := by
  have he := Arithmetic.raw_cross_fiber Z₁ Z₂ h₁ h₂ v.val x y z hxy hxz hyz t hy hz
  filter_upwards [arch_value_ae Z₁ h₁ v hyz,arch_value_ae Z₁ h₁ v hxz,arch_value_ae Z₂ h₂ v hyz] with ω ha hb hc
  rw [ha,hb,hc]
  simp only [Grid.error,← map_sub,NumberField.InfinitePlace.norm_embedding_eq]
  change -Real.log (v (Z₂ y-Z₂ z)) = -Real.log (v (Z₁ y-Z₁ z)) -
    -Real.log (v (Z₁ x-Z₁ z)) - Real.log (v t) - -Real.log (v (Z₁ x-Z₁ y)) at he
  linarith
lemma arch_cross_defect_mean (v : NumberField.InfinitePlace K) (x y z : P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (t : K)
    (hy : (Z₁ x-Z₁ y)*(Z₂ x-Z₂ y)=t) (hz : (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t) :
    (∫ ω, |(arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-
      ((arch Z₂ v ω).value y z+(Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))))| ∂Grid.fullLaw)≤12 := by
  have hEq := arch_cross_defect Z₁ Z₂ h₁ h₂ v x y z hxy hxz hyz t hy hz
  have heq := integral_congr_ae (hEq.fun_comp (abs : ℝ → ℝ))
  dsimp only [Function.comp_def] at heq
  rw [heq]
  have ha := Grid.error_integrable_full (embedding_ne Z₁ h₁ v hyz)
  have hb := Grid.error_integrable_full (embedding_ne Z₁ h₁ v hxz)
  have hc := Grid.error_integrable_full (embedding_ne Z₂ h₂ v hyz)
  have hh := integral_mono ((ha.sub hb).sub hc).abs ((ha.abs.add hb.abs).add hc.abs) (fun ω =>
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  dsimp only [Pi.sub_apply,Pi.add_apply] at hh
  have hAdd := integral_add (ha.abs.add hb.abs) hc.abs
  have hAdd2 := integral_add ha.abs hb.abs
  dsimp only [Pi.add_apply] at hAdd hAdd2
  rw [hAdd,hAdd2] at hh
  have h1 := Grid.mean_abs_error_full (embedding_ne Z₁ h₁ v hyz)
  have h2 := Grid.mean_abs_error_full (embedding_ne Z₁ h₁ v hxz)
  have h3 := Grid.mean_abs_error_full (embedding_ne Z₂ h₂ v hyz)
  linarith
lemma arch_fiber_cut (v : NumberField.InfinitePlace K) (p : P → ℝ)
    (hp0 : ∀ z, 0≤p z) (hp : ∑ z, p z=1) (x y : P) (hpx : p x=0) (hpy : p y≠0)
    (t : K) (ht : ∀ z, p z≠0 → (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t)
    (δ : ℝ) (hδ : 0≤δ) (hps : ∀ z, p z≤δ) :
    (∫ ω, |distance (arch Z₁ v ω).allCuts ((arch Z₁ v ω).cutLength (fun C => tent δ (mass p C))) x y-
      rootDistance (arch Z₂ v ω).allCuts ((arch Z₂ v ω).cutLength (fun C => tent δ (mass p C))) y| ∂Grid.fullLaw)≤12 := by
  have hxy : x≠y := fun hh => hpy (hh ▸ hpx)
  let f : Finset P → ℝ := fun C => tent δ (mass p C)
  have hfu : f Finset.univ=0 := by simp only [f,mass,hp]; exact tent_zero_right (by linarith)
  have hfs (z) : f {z}=0 := by simp only [f,mass,Finset.sum_singleton]; exact tent_zero_left (hps z)
  have hl := Depth.integrable_cutDistance_param (arch Z₁ v) (arch_measurable Z₁ h₁ v) (arch_integrable Z₁ h₁ v) f hfu hfs x y
  have hr := Depth.integrable_rootDistance_param (arch Z₂ v) (arch_measurable Z₂ h₂ v) (arch_integrable Z₂ h₂ v) f hfu hfs y
  let c := Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))
  let E : Grid.FullSample → ℝ := fun ω => ∑ z, Tail.offTwo p x y z*
    |(arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-((arch Z₂ v ω).value y z+c)|
  have hEi (z : P) : Integrable (fun ω => Tail.offTwo p x y z*
    |(arch Z₁ v ω).value y z-(arch Z₁ v ω).value x z-((arch Z₂ v ω).value y z+c)|) Grid.fullLaw :=
    ((((arch_integrable Z₁ h₁ v y z).sub (arch_integrable Z₁ h₁ v x z)).sub
      ((arch_integrable Z₂ h₂ v y z).add (integrable_const c))).abs.const_mul _)
  have hi : Integrable E Grid.fullLaw := integrable_finsetSum _ (fun z _ => hEi z)
  have hh := integral_mono (hl.sub hr).abs hi (fun ω => by
    simpa only [f,E,Pi.sub_apply,NNReal.coe_one,one_mul] using Tail.fiber_cut_error
      (arch Z₁ v ω) (arch Z₂ v ω) p hp0 hp (tent δ) 1 (tent_lipschitzWith δ)
      (tent_zero_right (by linarith)) (fun z => tent_zero_left (hps z)) (tent_symm δ) x y hpx hxy c)
  apply hh.trans
  unfold E
  rw [integral_finsetSum Finset.univ (fun z _ => hEi z)]
  simp only [integral_const_mul]
  apply le_trans (Finset.sum_le_sum (fun z _ => show Tail.offTwo p x y z* _≤12*p z from ?_))
    (by rw [← Finset.mul_sum,hp,mul_one])
  by_cases hzx : z=x
  · subst z; simp [Tail.offTwo,hpx]
  by_cases hzy : z=y
  · subst z; simp only [Tail.offTwo,or_true,reduceIte,zero_mul]; exact mul_nonneg (by norm_num) (hp0 y)
  by_cases hpz : p z=0
  · simp [Tail.offTwo,hzx,hzy,hpz]
  · simp only [Tail.offTwo,hzx,hzy,or_self,reduceIte]
    have he := arch_cross_defect_mean Z₁ Z₂ h₁ h₂ v x y z hxy (Ne.symm hzx) (Ne.symm hzy) t (ht y hpy) (ht z hpz)
    dsimp [c]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left he (hp0 z)
end WeakPinned.Global
noncomputable section
namespace WeakPinned.Global
open Hierarchy MeasureTheory Variance Cuts
open scoped BigOperators
variable {P : Type u5} [Fintype P] [DecidableEq P]
variable {K : Type u6} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
include h₁ h₂
lemma finite_fiber_cut (v : NumberField.FinitePlace K) (p : P → ℝ)
    (hp0 : ∀ z, 0≤p z) (hp : ∑ z, p z=1) (x y : P) (hpx : p x=0) (hpy : p y≠0)
    (t : K) (ht : ∀ z, p z≠0 → (Z₁ x-Z₁ z)*(Z₂ x-Z₂ z)=t)
    (δ : ℝ) (hδ : 0≤δ) (hps : ∀ z, p z≤δ) :
    |distance (finite Z₁ h₁ v).allCuts ((finite Z₁ h₁ v).cutLength (fun C => tent δ (mass p C))) x y-
      rootDistance (finite Z₂ h₂ v).allCuts ((finite Z₂ h₂ v).cutLength (fun C => tent δ (mass p C))) y|≤0 := by
  have hxy : x≠y := fun hh => hpy (hh ▸ hpx)
  let c := Real.log (v t)-Real.log (v (Z₁ x-Z₁ y))
  have hh := Tail.fiber_cut_error (finite Z₁ h₁ v) (finite Z₂ h₂ v) p hp0 hp (tent δ) 1
    (tent_lipschitzWith δ) (tent_zero_right (by linarith)) (fun z => tent_zero_left (hps z))
    (tent_symm δ) x y hpx hxy c
  simp only [NNReal.coe_one,one_mul] at hh
  apply hh.trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro z _
  by_cases hxz : x=z
  · subst z; simp [Tail.offTwo]
  by_cases hyz : y=z
  · subst z; simp [Tail.offTwo]
  by_cases hpz : p z=0
  · simp [Tail.offTwo,hpz]
  · have he := Arithmetic.raw_cross_fiber Z₁ Z₂ h₁ h₂ v.val x y z hxy hxz hyz t (ht y hpy) (ht z hpz)
    change -Real.log (v (Z₂ y-Z₂ z)) = -Real.log (v (Z₁ y-Z₁ z)) -
      -Real.log (v (Z₁ x-Z₁ z)) - Real.log (v t) - -Real.log (v (Z₁ x-Z₁ y)) at he
    suffices (finite Z₁ h₁ v).value y z-(finite Z₁ h₁ v).value x z-
      ((finite Z₂ h₂ v).value y z+c)=0 by rw [this,abs_zero,mul_zero]
    simp only [finite,ite_eq_right hyz,ite_eq_right hxz,c]
    linarith
omit [NumberField K] in
lemma integrable_arch_cut_error (v : NumberField.InfinitePlace K) (p : P → ℝ)
    (δ : ℝ) (hpu : tent δ (mass p Finset.univ)=0) (hps : ∀ x, tent δ (mass p {x})=0)
    (x y : P) :
    Integrable (fun ω => |distance (arch Z₁ v ω).allCuts ((arch Z₁ v ω).cutLength (fun C => tent δ (mass p C))) x y-
      rootDistance (arch Z₂ v ω).allCuts ((arch Z₂ v ω).cutLength (fun C => tent δ (mass p C))) y|) Grid.fullLaw := by
  exact ((Depth.integrable_cutDistance_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) _ hpu hps x y).sub
    (Depth.integrable_rootDistance_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
      (arch_integrable Z₂ h₂ v) _ hpu hps y)).abs
variable {I : Type u7} [Fintype I]
omit Z₁ Z₂ h₁ h₂ in
def fiberCutDiscrepancy (w : I → ℝ) (p : I → P → ℝ) (src : I → P) (δ : ℝ) (d d' : Depth P) : ℝ :=
  ∑ i, w i*∑ y, p i y*|distance d.allCuts (d.cutLength (fun C => tent δ (mass (p i) C))) (src i) y-
    rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass (p i) C))) y|
omit [NumberField K] in
lemma fiber_cut_discrepancy_integrable (w : I → ℝ) (p : I → P → ℝ) (src : I → P)
    (hp : ∀ i, ∑ z, p i z=1) (δ : ℝ) (hδ : 0≤δ) (hps : ∀ i z, p i z≤δ) :
    AverageIntegrable Z₁ Z₂ (fiberCutDiscrepancy w p src δ) := by
  intro v
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro y _
  apply Integrable.const_mul
  exact integrable_arch_cut_error Z₁ Z₂ h₁ h₂ v (p i) δ
    (by simp only [mass,hp]; exact tent_zero_right (by linarith))
    (fun z => by simp only [mass,Finset.sum_singleton]; exact tent_zero_left (hps i z)) (src i) y
lemma arithmetic_fiber_cut (w : I → ℝ) (p : I → P → ℝ) (src : I → P) (t : I → K)
    (hw : ∀ i, 0≤w i) (hW : ∑ i, w i=1) (hp0 : ∀ i z, 0≤p i z)
    (hp : ∀ i, ∑ z, p i z=1) (hpx : ∀ i, p i (src i)=0)
    (ht : ∀ i z, p i z≠0 → (Z₁ (src i)-Z₁ z)*(Z₂ (src i)-Z₂ z)=t i)
    (δ : ℝ) (hδ : 0≤δ) (hps : ∀ i z, p i z≤δ) :
    average Z₁ Z₂ h₁ h₂ (fiberCutDiscrepancy w p src δ)≤12 := by
  classical
  have hi (v : NumberField.InfinitePlace K) (i : I) (y : P) :=
    integrable_arch_cut_error Z₁ Z₂ h₁ h₂ v (p i) δ
      (by simp only [mass,hp]; exact tent_zero_right (by linarith))
      (fun z => by simp only [mass,Finset.sum_singleton]; exact tent_zero_left (hps i z)) (src i) y
  have ha (v : NumberField.InfinitePlace K) :
      (∫ ω, fiberCutDiscrepancy w p src δ (arch Z₁ v ω) (arch Z₂ v ω) ∂Grid.fullLaw)≤12 := by
    unfold fiberCutDiscrepancy
    rw [integral_finsetSum _ (fun i _ => (integrable_finsetSum _ (fun y _ => (hi v i y).const_mul (p i y))).const_mul (w i))]
    simp only [integral_const_mul]
    have he (i : I) : (∫ ω, ∑ y, p i y*|distance (arch Z₁ v ω).allCuts
        ((arch Z₁ v ω).cutLength (fun C => tent δ (mass (p i) C))) (src i) y-
        rootDistance (arch Z₂ v ω).allCuts ((arch Z₂ v ω).cutLength (fun C => tent δ (mass (p i) C))) y| ∂Grid.fullLaw)≤12 := by
      rw [integral_finsetSum _ (fun y _ => (hi v i y).const_mul (p i y))]
      simp only [integral_const_mul]
      calc
        _ ≤ ∑ y, p i y*12 := Finset.sum_le_sum (fun y _ => by
          by_cases hy : p i y=0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (arch_fiber_cut Z₁ Z₂ h₁ h₂ v (p i) (hp0 i) (hp i)
              (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i)) (hp0 i y))
        _ = 12 := by rw [← Finset.sum_mul,hp,one_mul]
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (hw i))).trans_eq
      (by rw [← Finset.sum_mul,hW,one_mul])
  have hv (v : NumberField.FinitePlace K) :
      fiberCutDiscrepancy w p src δ (finite Z₁ h₁ v) (finite Z₂ h₂ v)≤0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hw i)
    apply Finset.sum_nonpos
    intro y _
    by_cases hy : p i y=0
    · simp [hy]
    · exact mul_nonpos_of_nonneg_of_nonpos (hp0 i y) (finite_fiber_cut Z₁ Z₂ h₁ h₂ v
        (p i) (hp0 i) (hp i) (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i))
  change placeAverage (placeUnion Z₁ Z₂ h₁ h₂) _ _≤12
  have hh := placeAverage_mono (placeUnion Z₁ Z₂ h₁ h₂) ha (fun v _ => hv v)
  rwa [placeAverage_arch_const] at hh
end WeakPinned.Global
noncomputable section
namespace WeakPinned.Cuts
open MeasureTheory Hierarchy Variance
open scoped BigOperators
variable {P : Type u8} [Fintype P] [DecidableEq P]
lemma mass_complement (p : P → ℝ) (hp : ∑ x, p x=1) (C : Finset P) : mass p Cᶜ=1-mass p C := by
  have hh := Finset.sum_compl_add_sum C p
  rw [hp] at hh
  exact eq_sub_of_add_eq hh
omit [Fintype P] [DecidableEq P] in
lemma mass_small (p : P → ℝ) (δ : ℝ) (hδ : 0≤δ) (hp : ∀ x, p x≤δ)
    (C : Finset P) (hC : C.card≤1) : mass p C≤δ := by
  have hh := Finset.sum_le_sum (s:=C) (fun x _ => hp x)
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  have hc : (C.card:ℝ)≤1 := by exact_mod_cast hC
  exact hh.trans (by nlinarith)
omit [Fintype P] [DecidableEq P] in
lemma cutError_small (p a : P → ℝ) (δ : ℝ) (hδ : 0≤δ)
    (hp : ∀ x, p x≤δ) (ha : ∀ x, a x≤δ) (C : Finset P) (hC : C.card≤1) :
    cutError δ (mass p C) (mass a C)=0 := by
  simp only [cutError,tent_zero_left (mass_small p δ hδ hp C hC),
    tent_zero_left (mass_small a δ hδ ha C hC),sub_self,abs_zero,zero_mul,add_zero]
lemma cutError_complement (p a : P → ℝ) (hp : ∑ x, p x=1) (ha : ∑ x, a x=1)
    (δ : ℝ) (C : Finset P) :
    cutError δ (mass p Cᶜ) (mass a Cᶜ)=cutError δ (mass p C) (mass a C) := by
  rw [mass_complement p hp,mass_complement a ha,cutError_symm]
def charge (d : Depth P) (δ : ℝ) (p a : P → ℝ) : ℝ :=
  ∑ C ∈ d.allCuts, d.cutLength (fun B => cutError δ (mass p B) (mass a B)) C
lemma charge_nonneg (d : Depth P) (δ : ℝ) (p a : P → ℝ) : 0≤charge d δ p a :=
  Finset.sum_nonneg (fun C _ => d.cutLength_nonneg _ (fun _ => cutError_nonneg _ _ _) C)
lemma charge_occurrence (d : Depth P) (hn : 2≤Fintype.card P) (δ : ℝ) (hδ : 0≤δ)
    (p a : P → ℝ) (hp : ∑ x, p x=1) (ha : ∑ x, a x=1)
    (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) :
    charge d δ p a=weightedIntegral d.mass (fun C => cutError δ (mass p C) (mass a C)) := by
  symm
  exact d.symmetric_integral_cut_sum hn _ (cutError_small p a δ hδ hps has)
    (cutError_complement p a hp ha δ)
omit [DecidableEq P] in
lemma tent_mass_univ (p : P → ℝ) (hp : ∑ x, p x=1) (δ : ℝ) (hδ : 0≤δ) :
    tent δ (mass p Finset.univ)=0 := by
  simp only [mass,hp]
  exact tent_zero_right (by linarith)
omit [Fintype P] [DecidableEq P] in
lemma tent_mass_singleton (p : P → ℝ) (δ : ℝ) (hp : ∀ x, p x≤δ) (x : P) :
    tent δ (mass p {x})=0 := by
  simp only [mass,Finset.sum_singleton]
  exact tent_zero_left (hp x)
end WeakPinned.Cuts
namespace WeakPinned.Hierarchy.Depth
open Cuts MeasureTheory
variable {P : Type u9} [Fintype P] [DecidableEq P]
lemma cutLength_mono (d : Depth P) (f g : Finset P → ℝ)
    (hf : f Finset.univ=0) (hfs : ∀ x, f {x}=0) (hg : g Finset.univ=0) (hgs : ∀ x, g {x}=0)
    (hfg : ∀ C, f C≤g C) (C : Finset P) : d.cutLength f C≤d.cutLength g C := by
  apply integral_mono (d.integrable_cutAt f hf hfs C) (d.integrable_cutAt g hg hgs C)
  intro r
  simp only [cutAt]
  split_ifs
  · exact hfg C
  · rfl
end WeakPinned.Hierarchy.Depth
namespace WeakPinned.Cuts
open MeasureTheory Hierarchy Variance
variable {P : Type u10} [Fintype P] [DecidableEq P]
lemma distance_change_charge (d : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) (x y : P) :
    |distance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) x y-
      distance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) x y|≤charge d δ p a := by
  apply (d.distance_cut_difference _ _ (tent_mass_univ p hp δ hδ) (tent_mass_singleton p δ hps)
    (tent_mass_univ a ha δ hδ) (tent_mass_singleton a δ has) x y).trans
  apply Finset.sum_le_sum
  intro C _
  apply d.cutLength_mono
  · simp only [tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero]
  · intro z; simp only [tent_mass_singleton p δ hps,tent_mass_singleton a δ has,sub_self,abs_zero]
  · simp only [cutError,tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
  · intro z; exact cutError_small p a δ hδ hps has _ (by simp)
  · intro C; exact le_add_of_nonneg_right (mul_nonneg (tent_nonneg _ _) (abs_nonneg _))
lemma root_change_charge (d : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) (y : P) :
    |rootDistance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) y-
      rootDistance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) y|≤charge d δ p a := by
  apply (d.root_cut_difference _ _ (tent_mass_univ p hp δ hδ) (tent_mass_singleton p δ hps)
    (tent_mass_univ a ha δ hδ) (tent_mass_singleton a δ has) y).trans
  apply Finset.sum_le_sum
  intro C _
  apply d.cutLength_mono
  · simp only [tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero]
  · intro z; simp only [tent_mass_singleton p δ hps,tent_mass_singleton a δ has,sub_self,abs_zero]
  · simp only [cutError,tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
  · intro z; exact cutError_small p a δ hδ hps has _ (by simp)
  · intro C; exact le_add_of_nonneg_right (mul_nonneg (tent_nonneg _ _) (abs_nonneg _))
lemma cost_le_charge (d : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) :
    cost d.allCuts (d.cutLength (fun C => tent δ (mass a C))) p a≤charge d δ p a := by
  rw [d.cost_cut_formula]
  apply Finset.sum_le_sum
  intro C _
  apply d.cutLength_mono
  · simp only [tent_mass_univ a ha δ hδ,zero_mul]
  · intro z; simp only [tent_mass_singleton a δ has,zero_mul]
  · simp only [cutError,tent_mass_univ p hp δ hδ,tent_mass_univ a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
  · intro z; exact cutError_small p a δ hδ hps has _ (by simp)
  · intro C; exact le_add_of_nonneg_left (abs_nonneg _)
end WeakPinned.Cuts
noncomputable section
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OAI
end

-- Erdos1087.TreeContradiction
noncomputable section
namespace OAI
universe u1 u2 u3 u4
section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped Topology
noncomputable section
open MeasureTheory
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
noncomputable section
noncomputable section
namespace WeakPinned.Cuts
open MeasureTheory Hierarchy Variance
open scoped BigOperators
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]
omit [Fintype P] [DecidableEq P] in
lemma cost_mixture (s : Finset (Finset P)) (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0≤l C)
    (w : I → ℝ) (p : I → P → ℝ) (a : P → ℝ) (hw : ∀ i, 0≤w i) (hW : ∑ i, w i=1) :
    cost s l (fun y => ∑ i, w i*p i y) a≤∑ i, w i*cost s l (p i) a := by
  have hm (C : Finset P) : mass (fun y => ∑ i, w i*p i y) C-mass a C=
      ∑ i, w i*(mass (p i) C-mass a C) := by
    simp only [mass,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hW,one_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  unfold cost
  simp only [hm]
  calc
    _ ≤ ∑ C ∈ s, l C*∑ i, w i*|mass (p i) C-mass a C| := by
      apply Finset.sum_le_sum
      intro C hC
      apply mul_le_mul_of_nonneg_left _ (hl C hC)
      convert Finset.abs_sum_le_sum_abs (s:=Finset.univ) (fun i => w i*(mass (p i) C-mass a C)) using 1
      simp only [abs_mul,abs_of_nonneg (hw _)]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun C _ => by ring))
omit [DecidableEq P] in
lemma mass_upper (p : P → ℝ) (hp0 : ∀ x, 0≤p x) (hp : ∑ x, p x=1) (C : Finset P) : mass p C≤1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hp0 x)).trans_eq hp
omit [DecidableEq P] in
lemma cost_bound (s : Finset (Finset P)) (l : Finset P → ℝ) (hl : ∀ C ∈ s, 0≤l C)
    (p a : P → ℝ) (hp0 : ∀ x, 0≤p x) (ha0 : ∀ x, 0≤a x)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) : cost s l p a≤∑ C ∈ s, l C := by
  apply Finset.sum_le_sum
  intro C hC
  have hh : |mass p C-mass a C|≤1 := abs_le.mpr ⟨by linarith [mass_nonneg p hp0 C,mass_upper a ha0 ha C],
    by linarith [mass_nonneg a ha0 C,mass_upper p hp0 hp C]⟩
  simpa using mul_le_mul_of_nonneg_left hh (hl C hC)
lemma projection_replacement (d d' : Depth P) (δ : ℝ) (hδ : 0≤δ) (p a : P → ℝ)
    (hp : ∑ x, p x=1) (ha : ∑ x, a x=1) (hps : ∀ x, p x≤δ) (has : ∀ x, a x≤δ) (x y : P) :
    |distance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) x y-
        rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass a C))) y|≤
      |distance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) x y-
        rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass p C))) y|+
      charge d δ p a+charge d' δ p a := by
  have h1 := distance_change_charge d δ hδ p a hp ha hps has x y
  have h2 := root_change_charge d' δ hδ p a hp ha hps has y
  let A := distance d.allCuts (d.cutLength (fun C => tent δ (mass a C))) x y
  let B := rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass a C))) y
  let C := distance d.allCuts (d.cutLength (fun C => tent δ (mass p C))) x y
  let D := rootDistance d'.allCuts (d'.cutLength (fun C => tent δ (mass p C))) y
  change |C-A|≤charge d δ p a at h1
  change |D-B|≤charge d' δ p a at h2
  change |A-B|≤|C-D|+charge d δ p a+charge d' δ p a
  have hh1 : |A-B|≤|A-C|+|C-B| := abs_sub_le A C B
  have hh2 : |C-B|≤|C-D|+|D-B| := abs_sub_le C D B
  have hh3 : |A-C|=|C-A| := abs_sub_comm A C
  rw [hh3] at hh1
  linarith only [hh1,hh2,h1,h2]
lemma family_charge_occurrence (d : Depth P) (hn : 2≤Fintype.card P) (w : I → ℝ)
    (B : I → Finset P) (hB : ∀ i, (B i).Nonempty) (δ : ℝ) (hδ : 0≤δ)
    (hp : ∀ i x, prob (B i) x≤δ) (ha : ∀ x, prob (Finset.univ : Finset P) x≤δ) :
    (∑ i, w i*charge d δ (prob (B i)) (prob Finset.univ))=
      weightedIntegral d.mass (familyCutError w B δ) := by
  have ha1 : ∑ x, prob (Finset.univ : Finset P) x=1 := sum_prob _ (by
    apply Finset.univ_nonempty_iff.mpr
    exact Fintype.card_pos_iff.mp (by omega))
  simp only [charge_occurrence d hn δ hδ _ _ (sum_prob _ (hB _)) ha1 (hp _) ha]
  simp only [weightedIntegral,Finset.mul_sum,familyCutError]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro i _
  simp only [mass,sum_prob_cell]
  ring
lemma length_upper (d d' : Depth P) (δ : ℝ) (hδ : 0≤δ)
    (a t : P → ℝ) (ρ : P → P → ℝ) (w : I → ℝ) (p : I → P → ℝ) (src : I → P)
    (ha0 : ∀ x, 0≤a x) (ht0 : ∀ y, 0≤t y) (hρ0 : ∀ y x, 0≤ρ y x) (hw : ∀ i, 0≤w i)
    (ha : ∑ x, a x=1) (ht : ∑ y, t y=1) (hρ : ∀ y, ∑ x, ρ y x=1) (hW : ∑ i, w i=1)
    (hp : ∀ i, ∑ y, p i y=1) (hp0 : ∀ i y, 0≤p i y)
    (has : ∀ x, a x≤δ) (hps : ∀ i x, p i x≤δ)
    (htm : t=fun y => ∑ i, w i*p i y)
    (hedge : ∀ F : P → P → ℝ, (∑ y, t y*∑ x, ρ y x*F x y)=∑ i, w i*∑ y, p i y*F (src i) y) :
    δ^3*(∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass a B)) C)≤
      2*Global.fiberCutDiscrepancy w p src δ d d'+
      4*(∑ i, w i*charge d δ (p i) a)+2*(∑ i, w i*charge d' δ (p i) a)+
      2*(∑ y, t y*cost d.allCuts (d.cutLength (fun B => tent δ (mass a B))) (ρ y) a) := by
  let l := d.cutLength (fun B => tent δ (mass a B))
  have hl (C) (_ : C∈d.allCuts) : 0≤l C := d.cutLength_nonneg _ (fun C => tent_nonneg _ _) C
  have hlow := d.actual_cut_fluctuation a ha0 ha (tent δ) (tent_nonneg δ) δ hδ (fun u hn => by
    apply le_antisymm _ (tent_nonneg δ u)
    by_contra hh
    have hu := tent_positive (lt_of_not_ge hh)
    exact hn ⟨hu.1.le,by linarith [hu.2]⟩)
  have hupper := iid_transfer d.allCuts d.allCuts_laminar l hl a t ρ ha0 ht0 hρ0 ha ht hρ
    (rootDistance d'.allCuts (d'.cutLength (fun B => tent δ (mass a B))))
  rw [hedge] at hupper
  have hproj : (∑ i, w i*∑ y, p i y*
      |distance d.allCuts l (src i) y-rootDistance d'.allCuts (d'.cutLength (fun B => tent δ (mass a B))) y|)≤
      Global.fiberCutDiscrepancy w p src δ d d'+∑ i, w i*charge d δ (p i) a+∑ i, w i*charge d' δ (p i) a := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left
        (projection_replacement d d' δ hδ (p i) a (hp i) ha (hps i) has (src i) y) (hp0 i y))) (hw i))
    simpa only [Global.fiberCutDiscrepancy,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul,l] using hh
  have hcost : cost d.allCuts l t a≤∑ i, w i*charge d δ (p i) a := by
    rw [htm]
    exact (cost_mixture d.allCuts l hl w p a hw hW).trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (cost_le_charge d δ hδ (p i) a (hp i) ha (hps i) has) (hw i)))
  dsimp only [l] at hupper hproj hcost
  linarith
end WeakPinned.Cuts
noncomputable section
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end OAI
end

-- Erdos1087.UnboundedContradiction
noncomputable section
namespace OAI
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
section
namespace WeakPinned.Hierarchy.Depth
open MeasureTheory
variable {P : Type u1} [Fintype P] [DecidableEq P]
variable (d : Depth P)
lemma transformed_half (r : ℝ) (C : Finset P) (hC : C ∈ d.transformed r) :
    2*C.card≤Fintype.card P := by
  rw [transformed,Multiset.mem_add] at hC
  rcases hC with hC | hC
  · exact Nat.le_of_not_gt (Finset.mem_filter.mp hC).2
  · obtain ⟨B,hB,hBC⟩ := Multiset.mem_map.mp hC
    have hh := (d.mem_giants r B).mp hB
    subst C
    rw [Finset.card_compl]
    have := Finset.card_le_univ B
    omega
lemma mass_half (C : Finset P) (hC : Fintype.card P<2*C.card) : d.mass C=0 := by
  have hz (r : ℝ) : d.count r C=0 := by
    unfold count
    have hh : C ∉ d.transformed r := fun hc => hC.not_ge (d.transformed_half r C hc)
    simp [Multiset.count_eq_zero.mpr hh]
  simp [mass,hz]
end WeakPinned.Hierarchy.Depth
namespace WeakPinned.Global
open Hierarchy
variable {P : Type u2} [Fintype P] [DecidableEq P]
variable {K : Type u3} [Field K] [NumberField K]
variable (Z : P → K) (hZ : Function.Injective Z)
lemma cellMass_half (C : Finset P) (hC : Fintype.card P<2*C.card) : cellMass Z hZ C=0 := by
  simp only [cellMass,Depth.mass_half _ C hC,MeasureTheory.integral_zero,mul_zero,Finset.sum_const_zero,add_zero]
lemma totalMass_half (Z₂ : P → K) (h₂ : Function.Injective Z₂)
    (C : Finset P) (hC : 1/2<Variance.cellProb Finset.univ C) :
    totalMass Z Z₂ hZ h₂ C=0 := by
  have hn0 : (0:ℝ)<Fintype.card P := by
    by_contra! hn
    have hz : Fintype.card P=0 := by exact_mod_cast (le_antisymm hn (Nat.cast_nonneg _))
    simp [Variance.cellProb,hz] at hC
    linarith
  have hh : Fintype.card P<2*C.card := by
    simp only [Variance.cellProb,Finset.univ_inter,Finset.card_univ] at hC
    have hl := (lt_div_iff₀ hn0).mp hC
    exact_mod_cast (show (Fintype.card P:ℝ)<2*C.card by linarith)
  simp only [totalMass,cellMass_half _ _ C hh,add_zero]
end WeakPinned.Global
noncomputable section
namespace WeakPinned.Cuts
open Hierarchy Variance
variable {P : Type u9} [Fintype P] [DecidableEq P]
lemma tent_length_occurrence (d : Depth P) (hn : 2≤Fintype.card P) (δ : ℝ) (hδ : 0≤δ)
    (has : ∀ x, prob (Finset.univ : Finset P) x≤δ) :
    (∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass (prob Finset.univ) B)) C)=
      weightedIntegral d.mass (fun C => tent δ (cellProb Finset.univ C)) := by
  have ha : ∑ x, prob (Finset.univ : Finset P) x=1 :=
    sum_prob _ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  symm
  simp only [← sum_prob_cell]
  change weightedIntegral d.mass (fun C => tent δ (mass (prob Finset.univ) C))=_
  exact d.symmetric_integral_cut_sum hn _ (fun C hC => tent_zero_left (mass_small _ δ hδ has C hC))
    (fun C => by rw [mass_complement _ ha,tent_symm])
end WeakPinned.Cuts
namespace WeakPinned.Global
open Hierarchy Variance Cuts MeasureTheory
open scoped BigOperators
variable {P : Type u10} [Fintype P] [DecidableEq P]
variable {K : Type u11} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
lemma average_swap (f : Depth P → Depth P → ℝ) :
    average Z₂ Z₁ h₂ h₁ f=average Z₁ Z₂ h₁ h₂ (fun d d' => f d' d) := by
  classical
  unfold average placeUnion
  rw [Finset.union_comm (badPlaces Z₂ h₂)]
omit [NumberField K] in
include h₁ in
lemma integrable_weighted_left (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (fun d _ => weightedIntegral d.mass f) := by
  intro v
  apply integrable_finsetSum
  intro C _
  exact (integrable_mass_left Z₁ Z₂ h₁ hn C v).mul_const (f C)
omit [NumberField K] in
include h₂ in
lemma integrable_weighted_right (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (fun _ d' => weightedIntegral d'.mass f) := by
  intro v
  apply integrable_finsetSum
  intro C _
  exact (integrable_mass_right Z₁ Z₂ h₂ hn C v).mul_const (f C)
lemma average_weighted_left (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (fun d _ => weightedIntegral d.mass f)=weightedIntegral (cellMass Z₁ h₁) f := by
  simp only [weightedIntegral,mul_comm _ (f _)]
  rw [average_sum Z₁ Z₂ h₁ h₂ _ (fun C v => (integrable_mass_left Z₁ Z₂ h₁ hn C v).const_mul (f C))]
  simp_rw [average_mul,average_mass_left Z₁ Z₂ h₁ h₂ hn]
lemma average_weighted_right (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (fun _ d' => weightedIntegral d'.mass f)=weightedIntegral (cellMass Z₂ h₂) f := by
  simp only [weightedIntegral,mul_comm _ (f _)]
  rw [average_sum Z₁ Z₂ h₁ h₂ _ (fun C v => (integrable_mass_right Z₁ Z₂ h₂ hn C v).const_mul (f C))]
  simp_rw [average_mul,average_mass_right Z₁ Z₂ h₁ h₂ hn]
def localTotalIntegral (f : Finset P → ℝ) (d d' : Depth P) : ℝ :=
  weightedIntegral d.mass f+weightedIntegral d'.mass f
omit [NumberField K] in
include h₁ h₂ in
lemma integrable_total_integral (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    AverageIntegrable Z₁ Z₂ (localTotalIntegral f) := fun v =>
  (integrable_weighted_left Z₁ Z₂ h₁ hn f v).add (integrable_weighted_right Z₁ Z₂ h₂ hn f v)
lemma average_total_integral (hn : 2≤Fintype.card P) (f : Finset P → ℝ) :
    average Z₁ Z₂ h₁ h₂ (localTotalIntegral f)=weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) f := by
  change average Z₁ Z₂ h₁ h₂ (fun d d' => weightedIntegral d.mass f+weightedIntegral d'.mass f)=_
  rw [average_add Z₁ Z₂ h₁ h₂ (integrable_weighted_left Z₁ Z₂ h₁ hn f)
    (integrable_weighted_right Z₁ Z₂ h₂ hn f),average_weighted_left Z₁ Z₂ h₁ h₂ hn,
    average_weighted_right Z₁ Z₂ h₁ h₂ hn]
  simp only [weightedIntegral,totalMass,add_mul,Finset.sum_add_distrib]
end WeakPinned.Global
end
end
end OAI
end

-- Erdos1087.Sampling
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
structure Sampling (V J : Type*) [DecidableEq V] where
  source : J → V
  targets : J → Finset V
  fiberWeight : J → ℝ
  fiberWeight_nonneg : ∀ j, 0 ≤ fiberWeight j
  no_loop : ∀ j, source j ∉ targets j
  nonempty : ∀ j, (targets j).Nonempty
  Inc : Type
  fin : Fintype Inc
  axes : @AxisFamily V Inc fin _
instance incidenceFin {V J : Type*} [DecidableEq V] (G : Sampling V J) : Fintype G.Inc := G.fin
namespace Sampling
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (G : Sampling V J)
def Normalized : Prop := (∑ j, G.fiberWeight j) = 1
omit [Fintype V] in
lemma sum_fiberWeight (h : G.Normalized) : ∑ j, G.fiberWeight j = 1 := h
def law (h : G.Normalized) : ShellLaw V J where
  w := G.fiberWeight
  p j := prob (G.targets j)
  x := G.source
  nn := G.fiberWeight_nonneg
  total := h
  pos _ _ := prob_pos _ _
  unit j := sum_prob _ (G.nonempty j)
  off j := by simp [prob,G.no_loop]
abbrev edgeLaw := OAI.WeakPinned.SmallFiber.edgeLaw G.fiberWeight
  (fun j => prob (G.targets j)) G.source
def incomingWeight (y : V) : ℝ := ∑ j, G.fiberWeight j * prob (G.targets j) y
def conditionalSource (y x : V) : ℝ :=
  if G.incomingWeight y = 0 then prob univ x else G.edgeLaw x y / G.incomingWeight y
abbrev retainedSet := G.axes.L
abbrev retainedWeight := G.axes.w
def loss : ℝ := ∑ y, ∑ x, |G.edgeLaw x y - G.axes.joint x y|
lemma loss_nn : 0 ≤ G.loss := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
omit [Fintype V] in
lemma edgeLaw_nonneg (x y : V) : 0 ≤ G.edgeLaw x y := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (G.fiberWeight_nonneg j) (prob_pos _ _)
  · exact le_rfl
lemma sum_edgeLaw (hG : G.Normalized) : ∑ x, ∑ y, G.edgeLaw x y = 1 :=
  (G.law hG).joint_total
omit [Fintype V] in
lemma edgeLaw_diag (x : V) : G.edgeLaw x x = 0 :=
  OAI.WeakPinned.SmallFiber.edgeLaw_diag _ _ _ (fun j => by simp [prob,G.no_loop]) x
omit [Fintype V] in
lemma incomingWeight_nonneg (y : V) : 0 ≤ G.incomingWeight y :=
  sum_nonneg fun j _ => mul_nonneg (G.fiberWeight_nonneg j) (prob_pos _ _)
omit [Fintype V] in
lemma incoming_repr : G.incomingWeight = fun y => ∑ j, G.fiberWeight j * prob (G.targets j) y := rfl
lemma col_sum (y : V) : ∑ x, G.edgeLaw x y = G.incomingWeight y := by
  unfold edgeLaw OAI.WeakPinned.SmallFiber.edgeLaw
  rw [sum_comm]
  simp [incomingWeight]
lemma sum_incomingWeight (hG : G.Normalized) : ∑ y, G.incomingWeight y = 1 := by
  simp_rw [← G.col_sum]
  rw [sum_comm,G.sum_edgeLaw hG]
lemma conditionalSource_nonneg (y x : V) : 0 ≤ G.conditionalSource y x := by
  rw [conditionalSource]
  split
  · exact prob_pos _ _
  · exact div_nonneg (G.edgeLaw_nonneg _ _) (G.incomingWeight_nonneg _)
lemma conditionalSource_sum (hn : 2 ≤ Fintype.card V) (y : V) :
    ∑ x, G.conditionalSource y x = 1 := by
  by_cases he : G.incomingWeight y = 0
  · simp only [conditionalSource,he,ite_true]
    exact sum_prob _ (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  · simp only [conditionalSource,he,ite_false,← sum_div,G.col_sum,div_self he]
lemma sampling_conditional (x y : V) :
    G.incomingWeight y * G.conditionalSource y x = G.edgeLaw x y := by
  rw [conditionalSource]
  split
  · rename_i h
    have hh := single_le_sum (f:=fun a => G.edgeLaw a y)
      (fun a _ => G.edgeLaw_nonneg a y) (mem_univ x)
    rw [G.col_sum,h] at hh
    rw [h,zero_mul]
    exact le_antisymm (G.edgeLaw_nonneg x y) hh
  · exact mul_div_cancel₀ _ ‹G.incomingWeight y ≠ 0›
lemma incoming_eval (F : V → V → ℝ) :
    (∑ y, G.incomingWeight y * ∑ x, G.conditionalSource y x * F x y) =
      ∑ j, G.fiberWeight j * ∑ y, prob (G.targets j) y * F (G.source j) y := by
  simp only [mul_sum,← mul_assoc,G.sampling_conditional]
  rw [sum_comm]
  simpa only [mul_sum,← mul_assoc] using
    ShellLaw.edge_expectation G.fiberWeight (fun j => prob (G.targets j)) G.source F
omit [Fintype J] in
lemma mark_eval (f : V → ℝ) (y : V) :
    ∑ x, G.axes.joint x y * f x =
      ∑ i, (G.axes.w i * prob (G.axes.R i) y) * ∑ x, prob (G.axes.L i) x * f x := by
  unfold AxisFamily.joint prodLaw
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring
omit [Fintype J] in
lemma mark_bound (f : V → ℝ) :
    (∑ y, |∑ x, G.axes.joint x y * f x|) ≤
      ∑ i, G.retainedWeight i * |∑ x, prob (G.retainedSet i) x * f x| := by
  simp_rw [G.mark_eval]
  refine (sum_le_sum fun y _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [abs_mul,abs_of_nonneg (G.axes.nn _),abs_of_nonneg (prob_pos _ _),← sum_mul,
    ← mul_sum, G.axes.right_sum,mul_one]
  exact le_rfl
lemma variation (f : V → ℝ) {H : ℝ} (hf : ∀ x, |f x| ≤ H) :
    (∑ y, G.incomingWeight y * |∑ x, G.conditionalSource y x * f x|) ≤
      (∑ i, G.retainedWeight i * |∑ x, prob (G.retainedSet i) x * f x|) + H * G.loss := by
  refine le_trans ?_ (add_le_add (G.mark_bound f) le_rfl)
  rw [loss,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have habs (a : ℝ) : G.incomingWeight y * |a| = |G.incomingWeight y * a| := by
    rw [abs_mul,abs_of_nonneg (G.incomingWeight_nonneg y)]
  rw [habs,mul_sum,add_comm,← sub_le_iff_le_add]
  simp only [← mul_assoc,G.sampling_conditional]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm H]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
lemma centered (hn : 2 ≤ Fintype.card V) (f : V → ℝ) {a H : ℝ} (hf : ∀ x, |f x-a| ≤ H) :
    (∑ y, G.incomingWeight y * |(∑ x, G.conditionalSource y x * f x)-a|) ≤
      (∑ i, G.retainedWeight i * |(∑ x, prob (G.retainedSet i) x * f x)-a|) + H * G.loss := by
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,G.conditionalSource_sum hn,
    retainedSet,G.axes.left_sum,one_mul] using G.variation (fun x => f x-a) hf
omit [Fintype V] [Fintype J] in
lemma retainedWeight_nonneg (i : G.Inc) : 0 ≤ G.retainedWeight i := G.axes.nn i
omit [Fintype V] [Fintype J] in
lemma sum_retainedWeight : ∑ i, G.retainedWeight i = 1 := G.axes.total
omit [Fintype V] [Fintype J] in
lemma retainedNonempty (i : G.Inc) : (G.retainedSet i).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (G.axes.L2 i))
end Sampling
end
end Erdos1087
end

-- Erdos1087.Transport
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
namespace Sampling
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (G : Sampling V J)
open OAI.WeakPinned OAI.WeakPinned.Hierarchy OAI.WeakPinned.Cuts OAI.WeakPinned.Global
lemma cost_approx (s : Finset (Finset V)) (l : Finset V → ℝ) (hl : ∀ C ∈ s, 0 ≤ l C)
    (hn : 2 ≤ Fintype.card V) :
    (∑ y, G.incomingWeight y * cost s l (G.conditionalSource y) (prob univ)) ≤
      (∑ i, G.retainedWeight i * cost s l (prob (G.retainedSet i)) (prob univ)) +
      G.loss*(∑ C ∈ s, l C) := by
  have h (C : Finset V) :
      (∑ y, G.incomingWeight y *
        |mass (G.conditionalSource y) C - mass (prob univ) C|) ≤
        (∑ i, G.retainedWeight i * |mass (prob (G.retainedSet i)) C - mass (prob univ) C|) +
        G.loss := by
    have h0 : 0 ≤ mass (prob univ) C := sum_nonneg fun x _ => prob_pos _ _
    have h1 : mass (prob univ) C ≤ 1 := by
      rw [mass,sum_prob_cell]
      exact cellProb_le_one _ _
    have hu := G.centered hn (bit C) (a := mass (prob univ) C)
      (show ∀ x, |bit C x - mass (prob univ) C| ≤ 1 by
        intro x
        rw [abs_le]
        constructor <;> linarith [(bit_bounds C x).1,(bit_bounds C x).2])
    simpa only [sum_bit,one_mul,mass] using hu
  have hh := sum_le_sum (s:=s) fun C hc => mul_le_mul_of_nonneg_left (h C) (hl C hc)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  simp only [cost,mul_sum,mul_left_comm (G.incomingWeight _) (l _),
    mul_left_comm (G.retainedWeight _) (l _)]
  rw [sum_comm,sum_comm (s:=univ (α:=G.Inc)),← mul_sum,mul_comm G.loss]
  simpa only [mul_sum] using hh
lemma retained_cost (D : Depth V) (δ : ℝ) (hδ : 0 ≤ δ)
    (has : ∀ x, prob (univ : Finset V) x ≤ δ)
    (hrs : ∀ i x, prob (G.retainedSet i) x ≤ δ) (hrn : ∀ i, (G.retainedSet i).Nonempty)
    (hn : 2 ≤ Fintype.card V) :
    (∑ y, G.incomingWeight y *
      cost D.allCuts (D.cutLength (fun B => tent δ (mass (prob univ) B)))
        (G.conditionalSource y) (prob univ)) ≤
      (∑ i, G.retainedWeight i * charge D δ (prob (G.retainedSet i)) (prob univ)) +
      G.loss*(∑ C ∈ D.allCuts, D.cutLength (fun B => tent δ (mass (prob univ) B)) C) := by
  have ha : ∑ x, prob (univ : Finset V) x=1 :=
    sum_prob _ (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  refine (G.cost_approx D.allCuts _ (fun C _ =>
    D.cutLength_nonneg _ (fun _ => tent_nonneg _ _) C) hn).trans ?_
  refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (cost_le_charge D δ hδ _ _ (sum_prob _ (hrn i)) ha (hrs i) has)
    (G.retainedWeight_nonneg i)
lemma graph_length_upper (d d' : Depth V) (δ : ℝ) (hδ : 0≤δ)
    (hn : 2≤Fintype.card V) (hG : G.Normalized)
    (has : ∀ x, prob (Finset.univ : Finset V) x≤δ)
    (hps : ∀ e x, prob (G.targets e) x≤δ) (hpn : ∀ e, (G.targets e).Nonempty)
    (hrs : ∀ y x, prob (G.retainedSet y) x≤δ) (hrn : ∀ y, (G.retainedSet y).Nonempty) :
    δ^3*(∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass (prob Finset.univ) B)) C)≤
      2*Global.fiberCutDiscrepancy G.fiberWeight (fun e => prob (G.targets e)) G.source δ d d'+
      4*(∑ e, G.fiberWeight e*charge d δ (prob (G.targets e)) (prob Finset.univ))+
      2*(∑ e, G.fiberWeight e*charge d' δ (prob (G.targets e)) (prob Finset.univ))+
      2*(∑ y, G.retainedWeight y*charge d δ (prob (G.retainedSet y)) (prob Finset.univ))+
      2*G.loss*(∑ C ∈ d.allCuts, d.cutLength (fun B => tent δ (mass (prob Finset.univ) B)) C) := by
  have ha : ∑ x, prob (Finset.univ : Finset V) x=1 :=
    sum_prob _ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  have hh := length_upper d d' δ hδ (prob Finset.univ) G.incomingWeight G.conditionalSource G.fiberWeight
    (fun e => prob (G.targets e)) G.source (prob_pos _) G.incomingWeight_nonneg G.conditionalSource_nonneg
    G.fiberWeight_nonneg ha (G.sum_incomingWeight hG) (G.conditionalSource_sum hn) (G.sum_fiberWeight hG)
    (fun e => sum_prob _ (hpn e)) (fun e => prob_pos _) has hps G.incoming_repr G.incoming_eval
  have hc := G.retained_cost d δ hδ has hrs hrn hn
  linarith
lemma two_length_upper (d d' : Depth V) (δ : ℝ) (hδ : 0≤δ)
    (hn : 2≤Fintype.card V) (hG : G.Normalized)
    (has : ∀ x, prob (Finset.univ : Finset V) x≤δ)
    (hps : ∀ e x, prob (G.targets e) x≤δ) (hpn : ∀ e, (G.targets e).Nonempty)
    (hrs : ∀ y x, prob (G.retainedSet y) x≤δ) (hrn : ∀ y, (G.retainedSet y).Nonempty) :
    δ^3*localTotalIntegral (fun C => tent δ (cellProb Finset.univ C)) d d'≤
      2*(fiberCutDiscrepancy G.fiberWeight (fun e => prob (G.targets e)) G.source δ d d'+
        fiberCutDiscrepancy G.fiberWeight (fun e => prob (G.targets e)) G.source δ d' d)+
      6*localTotalIntegral (familyCutError G.fiberWeight G.targets δ) d d'+
      2*localTotalIntegral (familyCutError (G.retainedWeight) (G.retainedSet) δ) d d'+
      2*G.loss*localTotalIntegral (fun C => tent δ (cellProb Finset.univ C)) d d' := by
  have h1 := G.graph_length_upper d d' δ hδ hn hG has hps hpn hrs hrn
  have h2 := G.graph_length_upper d' d δ hδ hn hG has hps hpn hrs hrn
  simp only [tent_length_occurrence _ hn δ hδ has,
    family_charge_occurrence _ hn G.fiberWeight G.targets hpn δ hδ hps has,
    family_charge_occurrence _ hn (G.retainedWeight) (G.retainedSet) hrn δ hδ hrs has] at h1 h2
  dsimp only [localTotalIntegral]
  linarith
variable {K : Type*} [Field K] [NumberField K]
variable (Z₁ Z₂ : V → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
set_option maxHeartbeats 400000 in
lemma average_bound_terms {L F R B : Depth V → Depth V → ℝ}
    (a b : ℝ)
    (hL : AverageIntegrable Z₁ Z₂ L) (hF : AverageIntegrable Z₁ Z₂ F)
    (hR : AverageIntegrable Z₁ Z₂ R)
    (hB : AverageIntegrable Z₁ Z₂ B) (hB' : AverageIntegrable Z₂ Z₁ B)
    (v : average Z₁ Z₂ h₁ h₂ B ≤ 12) (v' : average Z₂ Z₁ h₂ h₁ B ≤ 12)
    (h : ∀ x y, a*L x y ≤ 2*(B x y+B y x)+6*F x y+2*R x y+b*L x y) :
    a*average Z₁ Z₂ h₁ h₂ L ≤ 48+6*average Z₁ Z₂ h₁ h₂ F+
      2*average Z₁ Z₂ h₁ h₂ R+b*average Z₁ Z₂ h₁ h₂ L := by
  have hA : AverageIntegrable Z₁ Z₂ (fun x y => B x y + B y x) :=
    fun z => (hB z).add (hB' z)
  have step₁ : AverageIntegrable Z₁ Z₂
      (fun x y => 2*(B x y+B y x)+6*F x y) :=
    fun z => ((hA z).const_mul 2).add ((hF z).const_mul 6)
  have step₂ : AverageIntegrable Z₁ Z₂
      (fun x y => 2*(B x y+B y x)+6*F x y+2*R x y) :=
    fun z => (step₁ z).add ((hR z).const_mul 2)
  have hh := average_mono Z₁ Z₂ h₁ h₂
    (f := fun x y => a*L x y)
    (g := fun x y => 2*(B x y+B y x)+6*F x y+2*R x y+b*L x y)
    (fun z => (hL z).const_mul a) (fun z => (step₂ z).add ((hL z).const_mul b)) h
  rw [average_add Z₁ Z₂ h₁ h₂ step₂ (g := fun x y => b*L x y)
    (fun z => (hL z).const_mul b)] at hh
  rw [average_add Z₁ Z₂ h₁ h₂ step₁ (g := fun x y => 2*R x y)
    (fun z => (hR z).const_mul 2)] at hh
  rw [average_add Z₁ Z₂ h₁ h₂ (f := fun x y => 2*(B x y+B y x))
    (g := fun x y => 6*F x y) (fun z => (hA z).const_mul 2)
    (fun z => (hF z).const_mul 6)] at hh
  simp only [average_mul] at hh
  rw [average_swap] at v'
  rw [average_add Z₁ Z₂ h₁ h₂ hB (g := fun x y => B y x) (fun z => hB' z)] at hh
  linarith only [v,v',hh]
set_option maxHeartbeats 400000 in
lemma arithmetic_length_upper (t : J → K) (ht : ∀ e y, y∈G.targets e →
      (Z₁ (G.source e)-Z₁ y)*(Z₂ (G.source e)-Z₂ y)=t e)
    (δ : ℝ) (hδ : 0≤δ) (hn : 2≤Fintype.card V) (hG : G.Normalized)
    (has : ∀ x, prob (Finset.univ : Finset V) x≤δ)
    (hps : ∀ e x, prob (G.targets e) x≤δ) (hpn : ∀ e, (G.targets e).Nonempty)
    (hrs : ∀ y x, prob (G.retainedSet y) x≤δ) (hrn : ∀ y, (G.retainedSet y).Nonempty) :
    δ^3*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (fun C => tent δ (cellProb Finset.univ C))≤
      48+6*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (familyCutError G.fiberWeight G.targets δ)+
      2*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (familyCutError (G.retainedWeight) (G.retainedSet) δ)+
      2*G.loss*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (fun C => tent δ (cellProb Finset.univ C)) := by
  have hL := integrable_total_integral Z₁ Z₂ h₁ h₂ hn (fun C => tent δ (cellProb Finset.univ C))
  have hF := integrable_total_integral Z₁ Z₂ h₁ h₂ hn (familyCutError G.fiberWeight G.targets δ)
  have hR := integrable_total_integral Z₁ Z₂ h₁ h₂ hn (familyCutError (G.retainedWeight) (G.retainedSet) δ)
  have hp := fun e => sum_prob (G.targets e) (hpn e)
  have hD := fiber_cut_discrepancy_integrable Z₁ Z₂ h₁ h₂ G.fiberWeight (fun e => prob (G.targets e)) G.source hp δ hδ hps
  have hD' := fiber_cut_discrepancy_integrable Z₂ Z₁ h₂ h₁ G.fiberWeight (fun e => prob (G.targets e)) G.source hp δ hδ hps
  have hpx (e) : prob (G.targets e) (G.source e)=0 := by simp [prob,G.no_loop e]
  have hte (e) (z) (hz : prob (G.targets e) z≠0) :
      (Z₁ (G.source e)-Z₁ z)*(Z₂ (G.source e)-Z₂ z)=t e := by
    apply ht
    by_contra h
    exact hz (by simp [prob,h])
  have hd := arithmetic_fiber_cut Z₁ Z₂ h₁ h₂ G.fiberWeight (fun e => prob (G.targets e)) G.source t
    G.fiberWeight_nonneg (G.sum_fiberWeight hG) (fun e => prob_pos (G.targets e)) hp hpx hte δ hδ hps
  have hd' := arithmetic_fiber_cut Z₂ Z₁ h₂ h₁ G.fiberWeight (fun e => prob (G.targets e)) G.source t
    G.fiberWeight_nonneg (G.sum_fiberWeight hG) (fun e => prob_pos (G.targets e)) hp hpx
    (fun e z hz => by rw [mul_comm]; exact hte e z hz) δ hδ hps
  have hh := average_bound_terms Z₁ Z₂ h₁ h₂ (δ^3) (2*G.loss)
    hL hF hR hD hD' hd hd'
    (fun d d' => G.two_length_upper d d' δ hδ hn hG has hps hpn hrs hrn)
  simpa only [average_total_integral Z₁ Z₂ h₁ h₂ hn] using hh
end Sampling
end
end Erdos1087
end

-- Erdos1087.Frame
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
open OAI.WeakPinned OAI.WeakPinned.Cuts
namespace Model
variable {δ b d M : ℝ} (m : Model δ b)
structure Frame {J U : Type} [Fintype J] [Fintype U]
    (G : Sampling m.Q U) (S : ShellLaw m.Q J) (d M : ℝ) : Prop where
  full : m.Admissible G.axes S d M
  norm : G.Normalized
  size : ∀ i, 2 ≤ #(G.targets i)
  large : ∀ i, (Fintype.card m.Q:ℝ)^d ≤ #(G.targets i)
  marginal : ∀ x, (∑ y, G.edgeLaw x y) + (∑ y, G.edgeLaw y x) ≤ M * prob univ x
  loss : G.loss ≤ M * decay (Fintype.card m.Q) d
  radii : ∃ t : U → m.K, ∀ i y, y ∈ G.targets i →
    (m.Z₁ (G.source i)-m.Z₁ y)*(m.Z₂ (G.source i)-m.Z₂ y) = t i
lemma N2 : 2 ≤ Fintype.card m.Q := (by decide : 2 ≤ 256).trans m.population
lemma Npos : 0 < Fintype.card m.Q := (by decide : 0 < 2).trans_le m.N2
lemma W₂_le : m.W₂ ≤ m.scale := by unfold scale; linarith [m.mean_nonneg]
def length (r : ℝ) := weightedIntegral m.weight (fun C => tent r (cellProb univ C))
lemma length_nn (r : ℝ) : 0 ≤ m.length r :=
  sum_nonneg fun C _ => mul_nonneg (m.weight_nonneg C) (tent_nonneg _ _)
lemma half_weight (C : Finset m.Q) (h : 1/2 < cellProb univ C) : m.weight C = 0 := by
  let _ := m.field
  exact Global.totalMass_half m.Z₁ m.inj₁ m.Z₂ m.inj₂ C h
lemma balanced (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
    m.W₂ ≤ m.small (2*r*Fintype.card m.Q) + (1/r)*m.length r := by
  unfold W₂ small length weightedIntegral
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  rw [mul_left_comm (1/r),← mul_add]
  by_cases hh : 1/2 < cellProb univ C
  · rw [m.half_weight C hh,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (m.weight_nonneg C)
  dsimp only
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (tent_nonneg _ _))
  · rename_i hc
    rw [zero_add]
    have hN : 0 < (Fintype.card m.Q:ℝ) := by exact_mod_cast m.Npos
    have h1 : 2*r ≤ cellProb univ C := by
      rw [cellProb,univ_inter,card_univ,le_div_iff₀ hN]
      exact le_of_not_ge hc
    have h2 : 2 ≤ #C ∨ #C ≤ 1 := by omega
    have hl : pairCell univ C ≤ 1 := by
      rcases h2 with h2|h2
      · exact (uniform_pair_comparison _ h2).2.trans
          (pow_le_one₀ (cellProb_nonneg _ _) (cellProb_le_one _ _))
      · rw [singleton_pairCell _ _ h2]
        norm_num
    refine hl.trans ?_
    rw [one_div,inv_mul_eq_div,one_le_div hr]
    exact tent_lower h1 (by linarith)
end Model
namespace Model.Frame
variable {δ b d M : ℝ} {m : Model δ b} {J U : Type}
    [Fintype J] [Fintype U] {G : Sampling m.Q U} {S : ShellLaw m.Q J}
    (p : m.Frame G S d M)
include p
lemma out : Family G.fiberWeight G.targets d M := by
  refine ⟨G.fiberWeight_nonneg,p.norm,p.size,p.large,?_⟩
  intro x
  change G.incomingWeight x ≤ _
  rw [← G.col_sum]
  exact (le_add_of_nonneg_left (sum_nonneg fun y _ => G.edgeLaw_nonneg x y)).trans (p.marginal x)
lemma inc : Family G.retainedWeight G.retainedSet d M := by
  refine ⟨G.retainedWeight_nonneg,G.sum_retainedWeight,G.axes.L2,p.full.reg.left,?_⟩
  intro x
  have he := p.full.reg.marg x
  rw [G.axes.marginals] at he
  refine le_trans (sum_le_sum fun i _ => ?_) he
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (prob_pos _ _)) (G.axes.nn i)
lemma balance (T : ℝ) (hT : 1 ≤ T) :
    m.scale ≤ 17 + (12+2*M)*m.W₂ +
      4*weightedIntegral m.weight (varianceCell G.fiberWeight G.targets T) +
      4*decay (Fintype.card m.Q) d*M*m.meanPotential := by
  let _ := m.field
  obtain ⟨t,ht⟩ := p.radii
  have hp := decay_pos m.Npos d
  have hu := Global.arithmetic_potential_fiber_bound m.Z₁ m.Z₂ m.inj₁ m.inj₂ m.N2
    G.fiberWeight G.targets G.source t T M (2*decay (Fintype.card m.Q) d) G.fiberWeight_nonneg
    p.norm hT (by positivity) p.size p.out.atoms G.no_loop p.out.dom ht
  change (∑ y, G.incomingWeight y * m.potential y) ≤
    4*weightedIntegral m.weight (varianceCell G.fiberWeight G.targets T) +
    8*m.W₂ + 2*(2*decay (Fintype.card m.Q) d)*M*m.meanPotential +
    weightedIntegral m.weight (squares G.edgeLaw) + 16 at hu
  have hl := sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (m.point_lower y) (G.incomingWeight_nonneg y)
  rw [← sum_mul,G.sum_incomingWeight p.norm,one_mul] at hl
  have he := m.uniform_control G.edgeLaw M G.edgeLaw_diag (G.sum_edgeLaw p.norm) p.marginal
  unfold scale
  linarith
lemma length_bound {r : ℝ} (hr : 0 < r) (hk : decay (Fintype.card m.Q) d ≤ r) :
    r^3*m.length r ≤ 48 +
      6*weightedIntegral m.weight (familyCutError G.fiberWeight G.targets r) +
      2*weightedIntegral m.weight (familyCutError G.retainedWeight G.retainedSet r) +
      2*G.loss*m.length r := by
  let _ := m.field
  obtain ⟨t,ht⟩ := p.radii
  have has (x : m.Q) : prob univ x ≤ r := by
    have hn : 1 ≤ (Fintype.card m.Q:ℝ) := by exact_mod_cast m.Npos
    have hx : (Fintype.card m.Q:ℝ)^d ≤ (Fintype.card m.Q:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn p.full.reg.small).trans_eq (Real.rpow_one _)
    simp only [prob,mem_univ,ite_true,card_univ]
    exact (reciprocal_card m.Npos hx).trans hk
  exact G.arithmetic_length_upper m.Z₁ m.Z₂ m.inj₁ m.inj₂ t ht r hr.le m.N2 p.norm
    has (fun i x => (p.out.atom_prob i x).trans hk) G.nonempty
    (fun i x => (p.inc.atom_prob i x).trans hk) G.retainedNonempty
end Model.Frame
end
end Erdos1087
end

-- Erdos1087.TentRates
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
open OAI.WeakPinned.Cuts
theorem eventual_small_fixed {d M ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/4 ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      m.small (2*r*n) / m.scale < ε := by
  have hM : 0 < M := by linarith
  let z := ε / (32*M^2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨η,hη,hq⟩ := eventual_small_axis δ b hd hd' hm hz
  let r := min (η/4) (1/4)
  have hr : 2*r < η := by have ha : r ≤ η/4 := min_le_left _ _; linarith
  refine ⟨r,by unfold r; positivity,min_le_right _ _,?_⟩
  have hh := (atom_lim M).const_mul (8*M+4*M/η)
  rw [mul_zero] at hh
  filter_upwards [hq,eventual_large_test δ b hd hd' hm hη hz,
    hh.eventually (gt_mem_nhds hz),
    (atom_lim M).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h1 h2 h3 h5
  intro m I J iI iJ A S h hcard
  subst n
  have hn : 0 < (Fintype.card m.Q:ℝ) := by
    exact_mod_cast (by have := m.population; omega : 0 < Fintype.card m.Q)
  refine (m.split_small A h.reg h5.le hη
    (show 2*r*Fintype.card m.Q < η * Fintype.card m.Q by
      exact mul_lt_mul_of_pos_right hr hn)).trans_lt ?_
  have hb : 8*M^2*(z+z+z) < ε := by
    have heq : z*(32*M^2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_add
    (add_lt_add (h1 m I J A S h rfl) (h2 m I J A S h rfl)) h3) (by positivity)) hb
lemma eventual_cut_error {d M r ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      ∀ (I : Type) [Fintype I] (w : I → ℝ) (B : I → Finset m.Q), Family w B d M →
        weightedIntegral m.weight (familyCutError w B r) ≤ ε * m.scale := by
  let z := ε*r^2/16
  let K := 1/z+4/r^2
  have hz : 0 < z := by unfold z; positivity
  have hK : 0 < K := by unfold K; positivity
  have hM : 0 < M := by linarith
  have hu := eventual_family δ b hd hd' hm hM (show 0 < ε/(2*K) by positivity)
  filter_upwards [hu,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/r)),
    (decay_lim hd).eventually (gt_mem_nhds (half_pos hr)),
    (decay_lim (half_pos hd)).eventually (gt_mem_nhds (half_pos hr))]
    with n hn hg hk ht
  intro m U J iU iJ G S p hcard I iI w B f
  subst n
  have hN : 0 < (Fintype.card m.Q:ℝ) := by exact_mod_cast m.Npos
  have h1 := hn m G.Inc J G.axes S p.full rfl I w B f
  have h2 : K * weightedIntegral m.weight (varianceCell w B (cutoff (Fintype.card m.Q) (d/2))) ≤
      ε/2 * m.scale := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp h1
    rw [Model.avg,div_mul_eq_mul_div,div_lt_iff₀ m.scale_pos] at hh
    linarith
  have ht' : cutoff (Fintype.card m.Q) (d/2) < r*Fintype.card m.Q/2 := by
    rw [cutoff,show r * (Fintype.card m.Q:ℝ) / 2 = r/2*Fintype.card m.Q by ring]
    exact mul_lt_mul_of_pos_right ht hN
  have hg' : 4 ≤ r * (Fintype.card m.Q:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp hg
  have hk' : 2*decay (Fintype.card m.Q) d ≤ r := by linarith
  have hb := weighted_cut_approximation m.weight m.weight_nonneg w B _ r z f.nn f.total.le
    hr hz hg' ht' (fun i => (f.atoms i).trans hk')
  have hmul : 8*z/r^2 = ε/2 := by unfold z; field_simp; ring
  rw [hmul] at hb
  change _ ≤ ε/2*m.W₂ + K*_ at hb
  linarith [mul_le_mul_of_nonneg_left m.W₂_le he.le]
lemma eventual_length {d M r ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      r^3 * m.length r ≤ 96 + 16*ε*m.scale := by
  have hl := (decay_lim hd).const_mul M
  rw [mul_zero] at hl
  filter_upwards [eventual_cut_error δ b hd hd' hm hr he,
    (decay_lim hd).eventually (gt_mem_nhds hr),
    hl.eventually (gt_mem_nhds (show 0 < r^3/4 by positivity))] with n hc hk hs
  intro m U J iU iJ G S p hcard
  subst n
  have h1 := hc m U J G S p rfl U _ _ p.out
  have h2 := hc m U J G S p rfl G.Inc _ _ p.inc
  have h3 := p.loss.trans hs.le
  have hb := p.length_bound hr hk.le
  linarith [mul_le_mul_of_nonneg_right h3 (m.length_nn r)]
theorem eventual_overlap {d M ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      m.W₂ ≤ B + ε*m.scale := by
  obtain ⟨r,hr,hr',hs⟩ := eventual_small_fixed δ b hd hd' hm (half_pos he)
  refine ⟨96/r^4,by positivity,?_⟩
  filter_upwards [hs,eventual_length δ b hd hd' hm hr
    (show 0 < ε*r^4/32 by positivity)] with n h1 h2
  intro m U J iU iJ G S p hcard
  subst n
  have hsmall := (div_lt_iff₀ m.scale_pos).mp (h1 m G.Inc J G.axes S p.full rfl)
  have hl := h2 m U J G S p rfl
  have hpart : (1/r)*m.length r ≤ 96/r^4 + ε/2*m.scale := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr]
    have h4 : 96/r^4 * r * r^3 = 96 := by field_simp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < r^3)
    linarith
  linarith [m.balanced r hr hr']
theorem eventual_bounded {d M : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (U J : Type) [Fintype U] [Fintype J]
      (G : Sampling m.Q U) (S : ShellLaw m.Q J), m.Frame G S d M →
      Fintype.card m.Q = n →
      m.scale ≤ C := by
  let K := 12+2*M
  have hK : 0 < K := by unfold K; linarith
  have hM : 0 < M := by linarith
  obtain ⟨B,hB,ho⟩ := eventual_overlap δ b hd hd' hm (show 0 < 1/(4*K) by positivity)
  refine ⟨34+2*K*B,by positivity,?_⟩
  filter_upwards [ho,eventual_family δ b hd hd' hm hM
    (show (0:ℝ) < 1/32 by norm_num),
    (decay_lim hd).eventually (gt_mem_nhds (show 0 < 1/(32*M) by positivity)),
    (cutoff_lim (by linarith : d/2 < 1)).eventually (eventually_ge_atTop 1)] with n h1 h2 h3 h4
  intro m U J iU iJ G S p hcard
  subst n
  have hl := h1 m U J G S p rfl
  have hq := mul_le_mul_of_nonneg_left hl hK.le
  rw [mul_add,← mul_assoc K (1/(4*K)),show K*(1/(4*K)) = 1/4 by field_simp] at hq
  have hv := (div_lt_iff₀ m.scale_pos).mp (h2 m G.Inc J G.axes S p.full rfl U _ _ p.out)
  have hh := (lt_div_iff₀ (by positivity : 0 < 32*M)).mp h3
  have hu := mul_le_mul_of_nonneg_right hh.le m.mean_nonneg
  have hb := p.balance _ h4
  unfold K at hq ⊢
  linarith [m.mean_le_scale]
end
end Erdos1087
end

-- Erdos1087.FiniteLaw
noncomputable section
namespace OAI
universe u1 u2 u3
section
noncomputable section
open scoped BigOperators Topology ENNReal
open Filter MeasureTheory
namespace WeakPinned.Bounded
variable {I : Type u1} {X : Type u2} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]
def finiteLaw (w : I → ℝ) (U : I → X) : Measure X :=
  ∑ i,ENNReal.ofReal (w i) • Measure.dirac (U i)
omit [MeasurableSingletonClass X] in
lemma finiteLaw_univ (w : I → ℝ) (U : I → X) (hw : ∀ i,0≤ w i) :
    finiteLaw w U Set.univ=ENNReal.ofReal (∑ i,w i) := by
  simp [finiteLaw,Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
omit [MeasurableSingletonClass X] in
lemma finiteLaw_probability (w : I → ℝ) (U : I → X)
    (hw : ∀ i,0≤ w i) (hW : ∑ i,w i=1) : IsProbabilityMeasure (finiteLaw w U) := by
  constructor
  rw [finiteLaw_univ w U hw,hW,ENNReal.ofReal_one]
lemma integral_finiteLaw (w : I → ℝ) (U : I → X) (hw : ∀ i,0≤ w i) (f : X → ℝ) :
    ∫ x,f x ∂ finiteLaw w U=∑ i,w i*f (U i) := by
  rw [finiteLaw,integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
lemma finiteLaw_ae (w : I → ℝ) (U : I → X) {p : X → Prop}
    (hp : ∀ i,w i≠0 → p (U i)) : ∀ᵐ x ∂ finiteLaw w U,p x := by
  rw [finiteLaw,ae_finsetSum_measure_iff]
  intro i _
  by_cases h : w i=0
  · simp [h]
  · exact Measure.ae_smul_measure (by simpa only [ae_dirac_eq,Filter.eventually_pure] using hp i h) _
omit [MeasurableSingletonClass X] in
lemma finiteLaw_map {Y : Type u3} [MeasurableSpace Y] (w : I → ℝ) (U : I → X)
    (f : X → Y) (hf : Measurable f) : (finiteLaw w U).map f=finiteLaw w (f ∘ U) := by
  simp only [finiteLaw, Measure.map_finset_sum' hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Function.comp_def]
def finiteProbability (w : I → ℝ) (U : I → X) (hw : ∀ i,0≤ w i) (hW : ∑ i,w i=1) :
    ProbabilityMeasure X := ⟨finiteLaw w U,finiteLaw_probability w U hw hW⟩
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.ConditionalIntegral
noncomputable section
namespace OAI
universe u1 u2 u3 u4 u5
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakPinned.Bounded
lemma integrable_one_bound {X : Type u1} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hbound : ∀ x,‖f x‖≤1) : Integrable f μ := by
  exact (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)
variable {Ω : Type u2} {E : Type u3} {X : Type u4} {Y : Type u5} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace X] [MeasurableSpace Y]
lemma integral_fiber_indicator (Q : Measure E) (μ : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
    (f : E × X → ℝ) (hf : Measurable f) (hbound : ∀ p,‖f p‖≤1)
    (s : Set E) (hs : MeasurableSet s) :
    (∫ e in s, ∫ x,f (e,x) ∂ μ ∂ Q)=
      ∫ p,(s ×ˢ Set.univ).indicator f p ∂ Q.prod μ := by
  have hi := integrable_one_bound (Q.prod μ) f hf hbound
  rw [integral_prod _ (hi.indicator (hs.prod MeasurableSet.univ))]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with e
  by_cases he : e∈s
  · simp [Set.indicator_of_mem,he]
  · simp [Set.indicator_of_notMem,he]
lemma conditional_integral_eq
    (R : Measure Ω) (Q : Measure E) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : Ω → E) (z : Ω → X) (w : Ω → Y)
    (he : Measurable e) (hz : Measurable z) (hw : Measurable w)
    (hmz : R.map (fun r => (e r,z r))=Q.prod μ)
    (hmw : R.map (fun r => (e r,w r))=Q.prod ν)
    (f : E × X → ℝ) (g : E × Y → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ p,‖f p‖≤1) (hgb : ∀ p,‖g p‖≤1)
    (heq : ∀ᵐ r ∂ R,f (e r,z r)=g (e r,w r)) :
    ∀ᵐ a ∂ Q,(∫ x,f (a,x) ∂ μ)=(∫ y,g (a,y) ∂ ν) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact (integrable_one_bound (Q.prod μ) f hf hfb).integral_prod_left
  · exact (integrable_one_bound (Q.prod ν) g hg hgb).integral_prod_left
  · intro s hs _
    rw [integral_fiber_indicator Q μ f hf hfb s hs,
      integral_fiber_indicator Q ν g hg hgb s hs,← hmz,← hmw]
    rw [integral_map_of_stronglyMeasurable (he.prodMk hz)
      (hf.indicator (hs.prod MeasurableSet.univ)).stronglyMeasurable,
      integral_map_of_stronglyMeasurable (he.prodMk hw)
      (hg.indicator (hs.prod MeasurableSet.univ)).stronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [heq] with r hr
    by_cases h : e r∈s <;> simp [h,hr]
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.MobiusObstruction
noncomputable section
namespace OAI
section
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace WeakPinned.Bounded
def crossKernel (a c : ℂ) (zw : ℂ × ℂ) : ℝ :=
  min 1 ‖(c - a) * (zw.2 - zw.1) / ((zw.1 - a) * (c - zw.2))‖
def targetKernel (d : ℂ) (zw : ℂ × ℂ) : ℝ :=
  min 1 ‖(zw.1 - zw.2) / (zw.2 - d)‖
def crossEnergy (μ : Measure ℂ) (a c : ℂ) : ℝ :=
  ∫ zw, crossKernel a c zw ∂ μ.prod μ
def targetEnergy (ν : Measure ℂ) (d : ℂ) : ℝ :=
  ∫ zw, targetKernel d zw ∂ ν.prod ν
lemma measurable_crossKernel (a c : ℂ) : Measurable (crossKernel a c) := by
  unfold crossKernel
  fun_prop
lemma measurable_targetKernel (d : ℂ) : Measurable (targetKernel d) := by
  unfold targetKernel
  fun_prop
lemma crossKernel_nonneg (a c : ℂ) (zw : ℂ × ℂ) : 0 ≤ crossKernel a c zw := by
  exact le_min zero_le_one (norm_nonneg _)
lemma crossKernel_le_one (a c : ℂ) (zw : ℂ × ℂ) : crossKernel a c zw ≤ 1 :=
  min_le_left _ _
lemma targetKernel_nonneg (d : ℂ) (zw : ℂ × ℂ) : 0 ≤ targetKernel d zw := by
  exact le_min zero_le_one (norm_nonneg _)
lemma targetKernel_le_one (d : ℂ) (zw : ℂ × ℂ) : targetKernel d zw ≤ 1 :=
  min_le_left _ _
lemma integrable_crossKernel (μ : Measure ℂ) [IsFiniteMeasure μ] (a c : ℂ) :
    Integrable (crossKernel a c) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_crossKernel a c).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun zw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (crossKernel_nonneg a c zw)]
    exact crossKernel_le_one a c zw
lemma integrable_targetKernel (ν : Measure ℂ) [IsFiniteMeasure ν] (d : ℂ) :
    Integrable (targetKernel d) (ν.prod ν) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_targetKernel d).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun zw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (targetKernel_nonneg d zw)]
    exact targetKernel_le_one d zw
lemma crossKernel_tendsto (c : ℂ) (zw : ℂ × ℂ)
    (hz : zw.1 ≠ c) (hw : zw.2 ≠ c) :
    Tendsto (fun a => crossKernel a c zw) (nhds c) (nhds 0) := by
  have hd : (zw.1 - c) * (c - zw.2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw.symm)
  have hc : ContinuousAt (fun a : ℂ => crossKernel a c zw) c := by
    unfold crossKernel
    fun_prop
  simpa [crossKernel] using hc.tendsto
lemma ae_pair_ne (μ : Measure ℂ) [NullSingletonClass μ] [SFinite μ] (c : ℂ) :
    ∀ᵐ zw ∂ μ.prod μ, zw.1 ≠ c ∧ zw.2 ≠ c := by
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards [μ.ae_ne c] with z hz
    filter_upwards [μ.ae_ne c] with w hw
    exact ⟨hz, hw⟩
  · exact ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl)
lemma crossEnergy_tendsto (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ] (c : ℂ) :
    Tendsto (fun a => crossEnergy μ a c) (nhds c) (nhds 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ.prod μ) (l := nhds c) (F := fun a zw => crossKernel a c zw)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun a => (measurable_crossKernel a c).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall fun zw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (crossKernel_nonneg a c zw)]
      exact crossKernel_le_one a c zw)
    (integrable_const (1 : ℝ))
    ((ae_pair_ne μ c).mono fun zw hzw => crossKernel_tendsto c zw hzw.1 hzw.2)
  simpa [crossEnergy] using h
lemma ae_distinct_pair (μ : Measure ℂ) [NullSingletonClass μ] [SFinite μ] :
    ∀ᵐ zw ∂ μ.prod μ, zw.1 ≠ zw.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun zw : ℂ × ℂ => zw.1 ≠ zw.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall fun z =>
    (μ.ae_ne z).mono fun w hw => hw.symm
lemma targetEnergy_pos (ν : Measure ℂ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (d : ℂ) : 0 < targetEnergy ν d := by
  have hp : ∀ᵐ zw ∂ ν.prod ν, 0 < targetKernel d zw := by
    filter_upwards [ae_distinct_pair ν, ae_pair_ne ν d] with zw hzw hd
    exact lt_min zero_lt_one (norm_pos_iff.mpr
      (div_ne_zero (sub_ne_zero.mpr hzw) (sub_ne_zero.mpr hd.2)))
  have hn : 0 ≤ targetEnergy ν d := integral_nonneg (targetKernel_nonneg d)
  apply lt_of_le_of_ne hn
  intro he
  have hz : targetKernel d =ᵐ[ν.prod ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (targetKernel_nonneg d)
      (integrable_targetKernel ν d)).mp he.symm
  have hf : ∀ᵐ zw ∂ ν.prod ν, False := hp.and hz |>.mono fun zw h => by
    simpa [h.2] using h.1
  simpa using (ae_iff.mp hf)
lemma not_ae_energy_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (c d : ℂ) (hc : c ∈ μ.support) :
    ¬ (∀ᵐ a ∂ μ, crossEnergy μ a c = targetEnergy ν d) := by
  intro he
  have ht := targetEnergy_pos ν d
  have hn : {a | crossEnergy μ a c < targetEnergy ν d} ∈ nhds c :=
    (crossEnergy_tendsto μ c).eventually (eventually_lt_nhds ht)
  have hpos := (Measure.mem_support_iff_forall c).mp hc _ hn
  have hzero : μ {a | crossEnergy μ a c < targetEnergy ν d} = 0 := by
    have hnot : ∀ᵐ a ∂ μ, ¬ crossEnergy μ a c < targetEnergy ν d :=
      he.mono fun a ha => by simp [ha]
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot
  exact (ne_of_gt hpos) hzero
lemma measurable_crossEnergy (μ : Measure ℂ) [SFinite μ] :
    Measurable (fun ac : ℂ × ℂ => crossEnergy μ ac.1 ac.2) := by
  have hm : Measurable (fun v : (ℂ × ℂ) × (ℂ × ℂ) =>
      crossKernel v.1.1 v.1.2 v.2) := by
    unfold crossKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
lemma measurable_targetEnergy (ν : Measure ℂ) [SFinite ν] :
    Measurable (targetEnergy ν) := by
  have hm : Measurable (fun v : ℂ × (ℂ × ℂ) => targetKernel v.1 v.2) := by
    unfold targetKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
def mobius (a b c d z : ℂ) : ℂ := b + (c - a) * (d - b) / (z - a)
lemma measurable_mobius (a b c d : ℂ) : Measurable (mobius a b c d) := by
  unfold mobius
  fun_prop
lemma mobius_sub_target (a b c d z : ℂ) (hz : z ≠ a) :
    mobius a b c d z - d = (d - b) * (c - z) / (z - a) := by
  unfold mobius
  field_simp
  ring
lemma mobius_ne_target (a b c d w : ℂ) (hbd : b ≠ d)
    (hwa : w ≠ a) (hwc : w ≠ c) : mobius a b c d w ≠ d := by
  apply sub_ne_zero.mp
  rw [mobius_sub_target a b c d w hwa]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbd.symm)
    (sub_ne_zero.mpr hwc.symm)) (sub_ne_zero.mpr hwa)
lemma kernel_mobius (a b c d : ℂ) (zw : ℂ × ℂ) (hbd : b ≠ d)
    (hz : zw.1 ≠ a) (hw : zw.2 ≠ a) (hwc : zw.2 ≠ c) :
    targetKernel d (mobius a b c d zw.1, mobius a b c d zw.2) =
      crossKernel a c zw := by
  unfold targetKernel crossKernel
  congr 2
  have hma := sub_ne_zero.mpr hz
  have hwa := sub_ne_zero.mpr hw
  have hc := sub_ne_zero.mpr hwc.symm
  have hdb := sub_ne_zero.mpr hbd.symm
  rw [mobius_sub_target a b c d zw.2 hw]
  unfold mobius
  field_simp
  ring
lemma energy_of_mobius_map (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (a b c d : ℂ) (hbd : b ≠ d)
    (hmap : Measure.map (mobius a b c d) μ = ν) :
    crossEnergy μ a c = targetEnergy ν d := by
  unfold targetEnergy
  rw [← hmap, Measure.map_prod_map μ μ (measurable_mobius a b c d)
    (measurable_mobius a b c d)]
  rw [integral_map_of_stronglyMeasurable
    ((measurable_mobius a b c d).prodMap (measurable_mobius a b c d))
    (measurable_targetKernel d).stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_pair_ne μ a, ae_pair_ne μ c] with zw ha hc
  exact (kernel_mobius a b c d zw hbd ha.1 ha.2 hc.2).symm
lemma measurableSet_energy_eq (μ ν : Measure ℂ) [SFinite μ] [SFinite ν] :
    MeasurableSet {v : ℂ × (ℂ × ℂ) |
      crossEnergy μ v.1 v.2.1 = targetEnergy ν v.2.2} := by
  have hv : Measurable (fun v : ℂ × (ℂ × ℂ) => (v.1, v.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hw : Measurable (fun v : ℂ × (ℂ × ℂ) => v.2.2) :=
    measurable_snd.comp measurable_snd
  have h₁ := (measurable_crossEnergy μ).comp hv
  have h₂ := (measurable_targetEnergy ν).comp hw
  simp only [Function.comp_def] at h₁ h₂
  exact measurableSet_eq_fun h₁ h₂
theorem no_finite_law (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (ℂ × ℂ × ℂ × ℂ)) [IsProbabilityMeasure Q]
    (hlaw : Q.map (fun q => q.1) = μ)
    (hind : ProbabilityTheory.IndepFun (fun q => q.1) (fun q => q.2.2) Q)
    (hsupp : ∀ᵐ q ∂ Q, q.2.2.1 ∈ μ.support)
    (hbd : ∀ᵐ q ∂ Q, q.2.1 ≠ q.2.2.2)
    (hmap : ∀ᵐ q ∂ Q, μ.map (mobius q.1 q.2.1 q.2.2.1 q.2.2.2) = ν) : False := by
  let τ : Measure (ℂ × ℂ) := Q.map (fun q => q.2.2)
  have : IsProbabilityMeasure τ := inferInstance
  have hp : MeasurableSet {v : ℂ × (ℂ × ℂ) |
      crossEnergy μ v.1 v.2.1 = targetEnergy ν v.2.2} :=
    measurableSet_energy_eq μ ν
  have he : ∀ᵐ q ∂ Q,
      crossEnergy μ q.1 q.2.2.1 = targetEnergy ν q.2.2.2 := by
    filter_upwards [hbd, hmap] with q hd hm
    exact energy_of_mobius_map μ ν q.1 q.2.1 q.2.2.1 q.2.2.2 hd hm
  have hj : Q.map (fun q => (q.1, q.2.2)) = μ.prod τ := by
    rw [hind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hlaw]
  have he' : ∀ᵐ v ∂ μ.prod τ, crossEnergy μ v.1 v.2.1 = targetEnergy ν v.2.2 := by
    rw [← hj]
    exact (ae_map_iff (by fun_prop) hp).mpr he
  have hf : ∀ᵐ cd ∂ τ, ∀ᵐ a ∂ μ, crossEnergy μ a cd.1 = targetEnergy ν cd.2 :=
    (Measure.ae_ae_comm hp).mp ((Measure.ae_prod_iff_ae_ae hp).mp he')
  have hs : ∀ᵐ cd ∂ τ, cd.1 ∈ μ.support := by
    exact (ae_map_iff (by fun_prop)
      (μ.isClosed_support.measurableSet.preimage measurable_fst)).mpr hsupp
  obtain ⟨cd, hc, hcd⟩ := (hs.and hf).exists
  exact not_ae_energy_eq μ ν cd.1 cd.2 hc hcd
abbrev Sphere := OnePoint ℂ
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
lemma measurableEmbedding_sphere_coe : MeasurableEmbedding ((↑) : ℂ → Sphere) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding
def sphereMobius (a b c d : ℂ) : Sphere → Sphere :=
  OnePoint.rec (b : Sphere) (fun z => if z = a then OnePoint.infty
    else (mobius a b c d z : Sphere))
@[simp] lemma sphereMobius_coe (a b c d z : ℂ) (hz : z ≠ a) :
    sphereMobius a b c d (z : Sphere) = (mobius a b c d z : Sphere) := by
  simp [sphereMobius, OnePoint.rec, hz]
@[simp] lemma sphereMobius_pole (a b c d : ℂ) :
    sphereMobius a b c d (a : Sphere) = OnePoint.infty := by
  simp [sphereMobius, OnePoint.rec]
@[simp] lemma sphereMobius_infty (a b c d : ℂ) :
    sphereMobius a b c d OnePoint.infty = (b : Sphere) := rfl
lemma map_sphereMobius (μ : Measure ℂ) [NullSingletonClass μ] (a b c d : ℂ) :
    (μ.map ((↑) : ℂ → Sphere)).map (sphereMobius a b c d) =
      (μ.map (mobius a b c d)).map ((↑) : ℂ → Sphere) := by
  have he : ((fun z : ℂ => (mobius a b c d z : Sphere))) =ᵐ[μ]
      (sphereMobius a b c d ∘ ((↑) : ℂ → Sphere)) := by
    filter_upwards [μ.ae_ne a] with z hz
    exact (sphereMobius_coe a b c d z hz).symm
  have hm0 : Measurable (fun z : ℂ => (mobius a b c d z : Sphere)) :=
    measurableEmbedding_sphere_coe.measurable.comp (measurable_mobius a b c d)
  have hm : AEMeasurable (sphereMobius a b c d ∘ ((↑) : ℂ → Sphere)) μ :=
    hm0.aemeasurable.congr he
  rw [AEMeasurable.map_map_of_aemeasurable (measurableEmbedding_sphere_coe.aemeasurable_map_iff.mpr hm)
    measurableEmbedding_sphere_coe.measurable.aemeasurable]
  rw [Measure.map_map measurableEmbedding_sphere_coe.measurable (measurable_mobius a b c d)]
  exact Measure.map_congr he.symm
lemma finite_map_of_sphere_map (μ ν : Measure ℂ) [NullSingletonClass μ] (a b c d : ℂ)
    (hmap : (μ.map ((↑) : ℂ → Sphere)).map (sphereMobius a b c d) =
      ν.map ((↑) : ℂ → Sphere)) : μ.map (mobius a b c d) = ν := by
  apply measurableEmbedding_sphere_coe.map_injective
  rw [← map_sphereMobius μ a b c d]
  exact hmap
theorem bounded_mobius (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (ℂ × ℂ × ℂ × ℂ)) [IsProbabilityMeasure Q]
    (hsep : ∀ᵐ q ∂ Q, q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2)
    (hsupp : ∀ᵐ q ∂ Q, q.2.2.1 ∈ μ.support ∧ q.2.2.2 ∈ ν.support)
    (hlaw : Q.map (fun q => q.1) = μ)
    (hind : ProbabilityTheory.IndepFun (fun q => q.1) (fun q => q.2.2) Q)
    (hmap : ∀ᵐ q ∂ Q, (μ.map ((↑) : ℂ → Sphere)).map
      (sphereMobius q.1 q.2.1 q.2.2.1 q.2.2.2) = ν.map ((↑) : ℂ → Sphere)) : False := by
  apply no_finite_law μ ν Q hlaw hind (hsupp.mono fun _ h => h.1)
    (hsep.mono fun _ h => h.2)
  exact hmap.mono fun q h => finite_map_of_sphere_map μ ν q.1 q.2.1 q.2.2.1 q.2.2.2 h
end WeakPinned.Bounded
namespace WeakPinned.Bounded
open TopologicalSpace
local instance : MeasurableSpace Sphere := borel Sphere
local instance : BorelSpace Sphere := ⟨rfl⟩
instance sphereSecondCountable : SecondCountableTopology Sphere := by
  let B : Set (Set Sphere) :=
    (fun U : Set ℂ => OnePoint.some '' U) '' countableBasis ℂ ∪
      Set.range (fun n : ℕ => (OnePoint.some '' Metric.closedBall (0:ℂ) (n:ℝ))ᶜ)
  have hcount : B.Countable := (countable_countableBasis ℂ).image _ |>.union (Set.countable_range _)
  have hbase : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U hU
      rcases hU with ⟨V,hV,rfl⟩ | ⟨n,rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis ℂ).isOpen hV)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩
    · intro a U ha hU
      induction a using OnePoint.rec with
      | coe a =>
        have hp : IsOpen (OnePoint.some ⁻¹' U : Set ℂ) := hU.preimage OnePoint.continuous_coe
        obtain ⟨V,hV,haV,hVU⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (hp.mem_nhds ha)
        refine ⟨OnePoint.some '' V,Or.inl ⟨V,hV,rfl⟩,⟨a,haV,rfl⟩,?_⟩
        rintro z ⟨w,hw,rfl⟩
        exact hVU hw
      | infty =>
        have hc := ((OnePoint.isOpen_iff_of_mem ha).mp hU).2
        obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:ℂ)
        obtain ⟨n,hn⟩ := exists_nat_gt R
        refine ⟨(OnePoint.some '' Metric.closedBall (0:ℂ) (n:ℝ))ᶜ,Or.inr ⟨n,rfl⟩,?_,?_⟩
        · exact OnePoint.infty_notMem_image_coe
        · intro z hz
          induction z using OnePoint.rec with
          | infty => exact ha
          | coe z =>
            by_contra hnot
            have hzR := hR hnot
            have hzn := Metric.closedBall_subset_closedBall hn.le hzR
            exact hz ⟨z,hzn,rfl⟩
  exact hbase.secondCountableTopology hcount
lemma sphere_pair_subsequence (α : ℕ → ProbabilityMeasure Sphere × ProbabilityMeasure Sphere) :
    ∃ β : ProbabilityMeasure Sphere × ProbabilityMeasure Sphere,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (α ∘ φ) atTop (𝓝 β) := by
  obtain ⟨β,_,φ,hφ,hT⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (α n))
  exact ⟨β,φ,hφ,hT⟩
lemma weak_open_bound {α : ℕ → ProbabilityMeasure Sphere} {β : ProbabilityMeasure Sphere}
    (hT : Tendsto α atTop (𝓝 β)) {U : Set Sphere} (hU : IsOpen U) (b : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, (α n : Measure Sphere) U ≤ b) :
    (β : Measure Sphere) U ≤ b := by
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT hU
  exact hp.trans (liminf_le_of_frequently_le hbound.frequently)
lemma weak_singleton_zero {α : ℕ → ProbabilityMeasure Sphere} {β : ProbabilityMeasure Sphere}
    (hT : Tendsto α atTop (𝓝 β)) (z : Sphere)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ U : Set Sphere, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ n in atTop, (α n : Measure Sphere) U ≤ ENNReal.ofReal ε) :
    (β : Measure Sphere) {z}=0 := by
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hεtop
  have hεR : (0:ℝ) < ε := by exact_mod_cast hε
  obtain ⟨U,hU,hz,hB⟩ := hsmall (ε:ℝ) hεR
  have hb := weak_open_bound hT hU (ENNReal.ofReal (ε:ℝ)) hB
  rw [ENNReal.ofReal_coe_nnreal] at hb
  simpa only [zero_add] using (measure_mono (Set.singleton_subset_iff.mpr hz)).trans hb
theorem weak_limit_nonatomic {α : ℕ → ProbabilityMeasure Sphere} {β : ProbabilityMeasure Sphere}
    (hT : Tendsto α atTop (𝓝 β))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      (α n : Measure Sphere) (OnePoint.some '' Metric.closedBall (0:ℂ) R)ᶜ ≤ ENNReal.ofReal ε)
    (hball : ∀ z : ℂ, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      (α n : Measure Sphere) (OnePoint.some '' Metric.ball z r) ≤ ENNReal.ofReal ε) :
    NullSingletonClass (β : Measure Sphere) := by
  constructor
  intro z
  apply weak_singleton_zero hT z
  intro ε hε
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨R,hR⟩ := htail ε hε
    exact ⟨_,OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩,
      OnePoint.infty_notMem_image_coe,hR⟩
  | coe z =>
    obtain ⟨r,hr,hR⟩ := hball z ε hε
    exact ⟨_,OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball,⟨z,Metric.mem_ball_self hr,rfl⟩,hR⟩
def finitePart (β : ProbabilityMeasure Sphere) : Measure ℂ :=
  Measure.comap ((↑) : ℂ → Sphere) (β : Measure Sphere)
lemma finitePart_probability (β : ProbabilityMeasure Sphere)
    (hinfty : (β : Measure Sphere) {OnePoint.infty}=0) : IsProbabilityMeasure (finitePart β) := by
  constructor
  rw [finitePart,measurableEmbedding_sphere_coe.comap_apply,Set.image_univ]
  have hh : (β : Measure Sphere) (Set.range ((↑) : ℂ → Sphere))ᶜ=0 := by
    simpa only [OnePoint.compl_range_coe] using hinfty
  exact measure_eq_measure_of_null_sdiff (Set.subset_univ _) (by simpa only [← Set.compl_eq_univ_sdiff] using hh) |>.trans (measure_univ)
lemma finitePart_nonatomic (β : ProbabilityMeasure Sphere) [NullSingletonClass (β : Measure Sphere)] :
    NullSingletonClass (finitePart β) := by
  constructor
  intro z
  rw [finitePart,measurableEmbedding_sphere_coe.comap_apply,Set.image_singleton,measure_singleton]
lemma finitePart_map (β : ProbabilityMeasure Sphere)
    (hinfty : (β : Measure Sphere) {OnePoint.infty}=0) :
    (finitePart β).map ((↑) : ℂ → Sphere)=(β : Measure Sphere) := by
  rw [finitePart,measurableEmbedding_sphere_coe.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (β : Measure Sphere) (Set.range ((↑) : ℂ → Sphere))ᶜ=0
  simpa only [OnePoint.compl_range_coe] using hinfty
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.EnergyLaw
noncomputable section
namespace OAI
universe u1 u2
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakPinned.Bounded
abbrev Quad (X : Type u1) := X × X × X × X
abbrev Expanded (X : Type u2) := Quad X × ((X × X) × (X × X))
lemma no_energy_law (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (Q : Measure (Quad ℂ)) [IsProbabilityMeasure Q]
    (hind : Q.map (fun q => (q.1,q.2.2))=μ.prod (Q.map (fun q => q.2.2)))
    (hsupp : ∀ᵐ q ∂ Q,q.2.2.1∈μ.support)
    (he : ∀ᵐ q ∂ Q,crossEnergy μ q.1 q.2.2.1=targetEnergy ν q.2.2.2) : False := by
  let τ : Measure (ℂ × ℂ) := Q.map (fun q => q.2.2)
  have : IsProbabilityMeasure τ := inferInstance
  have hp := measurableSet_energy_eq μ ν
  have he' : ∀ᵐ v ∂ μ.prod τ,crossEnergy μ v.1 v.2.1=targetEnergy ν v.2.2 := by
    rw [← hind]
    exact (ae_map_iff (by fun_prop) hp).mpr he
  have hf : ∀ᵐ cd ∂ τ,∀ᵐ a ∂ μ,crossEnergy μ a cd.1=targetEnergy ν cd.2 :=
    (Measure.ae_ae_comm hp).mp ((Measure.ae_prod_iff_ae_ae hp).mp he')
  have hs : ∀ᵐ cd ∂ τ,cd.1∈μ.support :=
    (ae_map_iff (by fun_prop) (μ.isClosed_support.measurableSet.preimage measurable_fst)).mpr hsupp
  obtain ⟨cd,hc,hcd⟩ := (hs.and hf).exists
  exact not_ae_energy_eq μ ν cd.1 cd.2 hc hcd
lemma mobius_of_product (a b c d z v : ℂ) (hz : z≠a)
    (hp : (z-a)*(v-b)=(c-a)*(d-b)) : v=mobius a b c d z := by
  unfold mobius
  have hh : v-b=(c-a)*(d-b)/(z-a) := (eq_div_iff (sub_ne_zero.mpr hz)).mpr (by simpa [mul_comm] using hp)
  linear_combination hh
lemma expanded_kernel_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ]
    (Q : Measure (Quad ℂ)) (R : Measure (Expanded ℂ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (he : R.map Prod.fst=Q)
    (hm : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hbd : ∀ᵐ q ∂ Q,q.2.1≠q.2.2.2)
    (hz : ∀ᵐ r ∂ R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw : ∀ᵐ r ∂ R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) :
    ∀ᵐ r ∂ R,crossKernel r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
      targetKernel r.1.2.2.2 (r.2.1.2,r.2.2.2) := by
  have hpred : MeasurableSet {p : Quad ℂ × (ℂ × ℂ) |
      p.2.1≠p.1.1 ∧ p.2.2≠p.1.1 ∧ p.2.2≠p.1.2.2.1} := by
    measurability
  have hpair : ∀ᵐ p ∂ Q.prod (μ.prod μ),
      p.2.1≠p.1.1 ∧ p.2.2≠p.1.1 ∧ p.2.2≠p.1.2.2.1 := by
    rw [Measure.ae_prod_iff_ae_ae hpred]
    exact Eventually.of_forall fun e => by
      filter_upwards [ae_pair_ne μ e.1,ae_pair_ne μ e.2.2.1] with zw ha hc
      exact ⟨ha.1,ha.2,hc.2⟩
  rw [← hm] at hpair
  have hp := (ae_map_iff (by fun_prop) hpred).mp hpair
  have hd : ∀ᵐ r ∂ R,r.1.2.1≠r.1.2.2.2 := by
    rw [← he] at hbd
    exact (ae_map_iff measurable_fst.aemeasurable (by measurability)).mp hbd
  filter_upwards [hp,hd,hz,hw] with r hp hd hz hw
  have hz' := mobius_of_product r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.1 hz
  have hw' := mobius_of_product r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.2.1 hw
  have hh := (kernel_mobius r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2
    (r.2.1.1,r.2.2.1) hd hp.1 hp.2.1 hp.2.2).symm
  simpa only [← hz',← hw'] using hh
lemma expanded_energy_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (Q : Measure (Quad ℂ)) (R : Measure (Expanded ℂ))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hm₁ : R.map (fun r => (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂ : R.map (fun r => (r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (hk : ∀ᵐ r ∂ R,crossKernel r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
      targetKernel r.1.2.2.2 (r.2.1.2,r.2.2.2)) :
    ∀ᵐ q ∂ Q,crossEnergy μ q.1 q.2.2.1=targetEnergy ν q.2.2.2 := by
  apply conditional_integral_eq R Q (μ.prod μ) (ν.prod ν) Prod.fst
    (fun r => (r.2.1.1,r.2.2.1)) (fun r => (r.2.1.2,r.2.2.2))
    (by fun_prop) (by fun_prop) (by fun_prop) hm₁ hm₂
    (fun p => crossKernel p.1.1 p.1.2.2.1 p.2)
    (fun p => targetKernel p.1.2.2.2 p.2) ?_ ?_ ?_ ?_ hk
  · unfold crossKernel; fun_prop
  · unfold targetKernel; fun_prop
  · intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (crossKernel_nonneg _ _ _)]
    exact crossKernel_le_one _ _ _
  · intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (targetKernel_nonneg _ _)]
    exact targetKernel_le_one _ _
end WeakPinned.Bounded
end
end
end OAI
end

-- Erdos1087.MixtureLaw
noncomputable section
namespace OAI
universe u1 u2 u3
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace WeakPinned.Bounded
variable {I : Type u1} {V : Type u2} {X : Type u3} [Fintype I] [Fintype V]
def edgeWeight (w : I → ℝ) (p : I → V → ℝ) (r : I × V) : ℝ := w r.1*p r.1 r.2
def tripleWeight (w : I → ℝ) (p : I → V → ℝ) (r : I × V × V × V) : ℝ :=
  w r.1*p r.1 r.2.1*p r.1 r.2.2.1*p r.1 r.2.2.2
lemma sum_edgeWeight (w : I → ℝ) (p : I → V → ℝ)
    (hw : ∑ i,w i=1) (hp : ∀ i,∑ x,p i x=1) : ∑ r,edgeWeight w p r=1 := by
  simp only [edgeWeight,Fintype.sum_prod_type,← Finset.mul_sum,hp,mul_one,hw]
lemma sum_tripleWeight (w : I → ℝ) (p : I → V → ℝ)
    (hw : ∑ i,w i=1) (hp : ∀ i,∑ x,p i x=1) : ∑ r,tripleWeight w p r=1 := by
  simp only [tripleWeight,Fintype.sum_prod_type,← Finset.mul_sum,hp,mul_one,hw]
def edgeValue (s : I → V) (U₁ U₂ : V → X) (r : I × V) : Quad X :=
  (U₁ (s r.1),U₂ (s r.1),U₁ r.2,U₂ r.2)
def tripleValue (s : I → V) (U₁ U₂ : V → X) (r : I × V × V × V) : Expanded X :=
  (edgeValue s U₁ U₂ (r.1,r.2.1),((U₁ r.2.2.1,U₂ r.2.2.1),(U₁ r.2.2.2,U₂ r.2.2.2)))
lemma triple_integral (w : I → ℝ) (p : I → V → ℝ) (F : I → V → ℝ) (g h : V → ℝ) :
    (∑ r,tripleWeight w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))=
      ∑ i,w i*(∑ y,p i y*F i y)*(∑ z,p i z*g z)*(∑ z,p i z*h z) := by
  simp only [tripleWeight,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ y,∑ z,∑ t,(w i*p i y*F i y)*(p i z*g z)*(p i t*h t) := by
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro t _
      ring
    _ = (∑ y,w i*(p i y*F i y))*(∑ z,p i z*g z)*(∑ t,p i t*h t) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rw [← Finset.mul_sum]
lemma avg_abs_bound (p : V → ℝ) (f : V → ℝ) (H : ℝ)
    (hp : ∀ x,0≤p x) (hpsum : ∑ x,p x=1) (hf : ∀ x,|f x|≤H) :
    |∑ x,p x*f x|≤H := by
  calc
    _ ≤ ∑ x,|p x*f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x,p x*|f x| := by simp only [abs_mul,abs_of_nonneg (hp _)]
    _ ≤ ∑ x,p x*H := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (hp x))
    _ = H := by rw [← Finset.sum_mul,hpsum,one_mul]
lemma pair_test_error (m₁ m₂ A₁ A₂ H₁ H₂ : ℝ) (hm₂ : |m₂|≤H₂) (hA₁ : |A₁|≤H₁) :
    |m₁*m₂-A₁*A₂|≤H₂*|m₁-A₁|+H₁*|m₂-A₂| := by
  calc
    _ = |(m₁-A₁)*m₂+A₁*(m₂-A₂)| := by congr 1; ring
    _ ≤ |(m₁-A₁)*m₂|+|A₁*(m₂-A₂)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul,abs_mul]; nlinarith [abs_nonneg (m₁-A₁),abs_nonneg (m₂-A₂)]
lemma mixture_pair_test_bound (w : I → ℝ) (p : I → V → ℝ) (F : I → V → ℝ)
    (g h : V → ℝ) (A₁ A₂ C H₁ H₂ : ℝ)
    (hw : ∀ i,0≤w i) (hp : ∀ i x,0≤p i x) (hpsum : ∀ i,∑ x,p i x=1)
    (hC : 0≤C) (hF : ∀ i x,|F i x|≤C) (hh : ∀ x,|h x|≤H₂)
    (hA₁ : |A₁|≤H₁) :
    |(∑ r,tripleWeight w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))-
      (∑ r,edgeWeight w p r*F r.1 r.2)*A₁*A₂|≤
      C*(H₂*(∑ i,w i*|(∑ z,p i z*g z)-A₁|)+H₁*(∑ i,w i*|(∑ z,p i z*h z)-A₂|)) := by
  let M := fun i => ∑ y,p i y*F i y
  let G := fun i => ∑ z,p i z*g z
  let H := fun i => ∑ z,p i z*h z
  have hMC (i) : |M i|≤C := avg_abs_bound _ _ _ (hp i) (hpsum i) (hF i)
  rw [triple_integral]
  have he : (∑ r,edgeWeight w p r*F r.1 r.2)=∑ i,w i*M i := by
    simp only [edgeWeight,Fintype.sum_prod_type,M,Finset.mul_sum,mul_assoc]
  rw [he]
  change |(∑ i,w i*M i*G i*H i)-(∑ i,w i*M i)*A₁*A₂|≤_
  simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i,|w i*M i*G i*H i-w i*M i*A₁*A₂| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i,w i*|M i| *|G i*H i-A₁*A₂| := by
      apply Finset.sum_congr rfl; intro i _
      rw [show w i*M i*G i*H i-w i*M i*A₁*A₂ = w i*M i*(G i*H i-A₁*A₂) by ring]
      rw [abs_mul,abs_mul,abs_of_nonneg (hw i)]
    _ ≤ ∑ i,w i*C*(H₂*|G i-A₁|+H₁*|H i-A₂|) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hMC i) (hw i)
      · exact pair_test_error _ _ _ _ _ _ (avg_abs_bound _ _ _ (hp i) (hpsum i) hh) hA₁
      · exact abs_nonneg _
      · exact mul_nonneg (hw i) hC
    _ = _ := by simp only [Finset.mul_sum,← Finset.sum_add_distrib,G,H]; apply Finset.sum_congr rfl; intros; ring
end WeakPinned.Bounded
end
end
section
end
end OAI
end

-- Erdos1087.WeightedSelection
noncomputable section
namespace OAI
universe u1 u2 u3
section
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded
lemma weighted_select {J : Type u1} [Fintype J] (w T V : J → ℝ) (C ε : ℝ)
    (hw : ∀ j, 0 < w j) (hW : ∑ j, w j = 1)
    (hT : ∀ j, 0 ≤ T j) (hV : ∀ j, 0 ≤ V j)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hTC : ∑ j, w j * T j ≤ C) (hVE : ∑ j, w j * V j ≤ ε) :
    ∃ j, T j ≤ 2*C+1 ∧ V j ≤ 2*ε := by
  have hne : (Finset.univ : Finset J).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hW
    norm_num at hW
  have hs : ∑ j, w j*(T j+(C+1)/ε*V j) ≤ ∑ j, w j*(2*C+1) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hW, one_mul]
    have hv := mul_le_mul_of_nonneg_left hVE (show 0≤(C+1)/ε by positivity)
    have he : (∑ j, w j*((C+1)/ε*V j)) = (C+1)/ε*(∑ j,w j*V j) := by
      simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [he]
    have he' : (C+1)/ε*ε=C+1 := by field_simp
    rw [he'] at hv
    linarith
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne hs
  have hj' : T j+(C+1)/ε*V j ≤ 2*C+1 := (mul_le_mul_iff_right₀ (hw j)).mp hj
  refine ⟨j, (le_add_of_nonneg_right (mul_nonneg (by positivity) (hV j))).trans hj', ?_⟩
  have hv' : (C+1)/ε*V j ≤ 2*C+1 := by linarith [hT j]
  have he : (C+1)/ε*(2*ε) = 2*(C+1) := by field_simp
  by_contra h
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0 < (C+1)/ε by positivity)
  rw [he] at hh
  linarith
end WeakPinned.Bounded
namespace WeakPinned.Bounded
open Hierarchy Variance Global NumberField
variable {P : Type u2} [Fintype P] [DecidableEq P]
variable {K : Type u3} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
omit Z₁ Z₂ h₁ h₂ in
lemma massEval_nonneg (q : Finset P → ℝ) (hq : ∀ C, 0≤q C) (d d' : Depth P) :
    0 ≤ massEval q d d' := by
  exact add_nonneg (Finset.sum_nonneg (fun C _ => mul_nonneg (d.mass_nonneg C) (hq C)))
    (Finset.sum_nonneg (fun C _ => mul_nonneg (d'.mass_nonneg C) (hq C)))
omit Z₁ Z₂ h₁ h₂ in
def scaleEval (d d' : Depth P) : ℝ :=
  massEval (pairCell Finset.univ) d d' + potentialEval (prob Finset.univ) d d'
omit Z₁ Z₂ h₁ h₂ in
lemma scaleEval_nonneg (d d' : Depth P) : 0 ≤ scaleEval d d' := by
  apply add_nonneg (massEval_nonneg _ (fun C => pairCell_nonneg _ _) _ _)
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (add_nonneg (d.potential_nonneg x) (d'.potential_nonneg x))
  simp only [prob,Finset.mem_univ,ite_true]; positivity
omit [NumberField K] in
include h₁ h₂ in
lemma integrable_scaleEval (hn : 2≤Fintype.card P) :
    AverageIntegrable Z₁ Z₂ (scaleEval (P:=P)) := by
  intro v
  exact (integrable_massEval Z₁ Z₂ h₁ h₂ hn _ v).add
    (integrable_potentialEval Z₁ Z₂ h₁ h₂ hn _ v)
lemma average_scaleEval (hn : 2≤Fintype.card P) :
    average Z₁ Z₂ h₁ h₂ scaleEval = overlapScale Z₁ Z₂ h₁ h₂ + potentialScale Z₁ Z₂ h₁ h₂ := by
  unfold scaleEval
  rw [average_add Z₁ Z₂ h₁ h₂
    (integrable_massEval Z₁ Z₂ h₁ h₂ hn _) (integrable_potentialEval Z₁ Z₂ h₁ h₂ hn _),
    average_massEval Z₁ Z₂ h₁ h₂ hn,average_potentialEval Z₁ Z₂ h₁ h₂ hn]
  rfl
def archMean (f : Depth P → Depth P → ℝ) (v : InfinitePlace K) : ℝ :=
  ∫ ω, f (arch Z₁ v ω) (arch Z₂ v ω) ∂ Grid.fullLaw
omit [Fintype P] [NumberField K] in
lemma archMean_nonneg (f : Depth P → Depth P → ℝ) (hf : ∀ d d', 0≤f d d')
    (v : InfinitePlace K) : 0≤archMean Z₁ Z₂ f v := integral_nonneg (fun _ => hf _ _)
lemma archMean_le_average (f : Depth P → Depth P → ℝ) (hf : ∀ d d', 0≤f d d') :
    (∑ v, Arithmetic.archWeight v * archMean Z₁ Z₂ f v) ≤ average Z₁ Z₂ h₁ h₂ f := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _ => hf _ _))
omit Z₁ Z₂ h₁ h₂ in
lemma archWeight_pos (v : InfinitePlace K) : 0<Arithmetic.archWeight v := by
  unfold Arithmetic.archWeight
  apply div_pos
  · exact_mod_cast (InfinitePlace.mult_pos (w := v))
  · exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
lemma select_arch (hn : 2≤Fintype.card P) (q : Finset P → ℝ) (hq : ∀ C, 0≤q C)
    (C ε : ℝ) (hC : 0≤C) (hε : 0<ε)
    (hscale : overlapScale Z₁ Z₂ h₁ h₂ + potentialScale Z₁ Z₂ h₁ h₂ ≤ C)
    (hvar : weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) q ≤ ε) :
    ∃ v : InfinitePlace K,
      archMean Z₁ Z₂ scaleEval v ≤ 2*C+1 ∧ archMean Z₁ Z₂ (massEval q) v ≤ 2*ε := by
  apply weighted_select Arithmetic.archWeight _ _ C ε archWeight_pos Arithmetic.sum_archWeight
    (archMean_nonneg Z₁ Z₂ _ scaleEval_nonneg)
    (archMean_nonneg Z₁ Z₂ _ (massEval_nonneg q hq)) hC hε
  · exact (archMean_le_average Z₁ Z₂ h₁ h₂ _ scaleEval_nonneg).trans
      (by rw [average_scaleEval Z₁ Z₂ h₁ h₂ hn]; exact hscale)
  · exact (archMean_le_average Z₁ Z₂ h₁ h₂ _ (massEval_nonneg q hq)).trans
      (by rw [average_massEval Z₁ Z₂ h₁ h₂ hn]; exact hvar)
end WeakPinned.Bounded
end
end
end OAI
end

