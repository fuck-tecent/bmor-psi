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
import Conjectures.Erdos.P1087.Overlap

-- Adapted for 4.36.0 from Ghuffy1/erdos-1087, f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc.
-- Howe, Huffman, Kohlmeyer and Kruer, with earlier results and code from
-- OpenAI, ChironTheCentaur and The Formal Conjectures Authors.
-- Apache License, Version 2.0. See credits in P1087 and the linked source notices.

-- Erdos1087.GlobalOverlap
noncomputable section
namespace OAI
universe u1 u2 u3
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
namespace WeakPinned.Grid
open MeasureTheory
lemma truncated_error_integrable {z w : ℂ} (hne : z ≠ w) (t : ℝ) :
    Integrable (fun ω => max (|error ω z w|-t) 0) fullLaw :=
  (((error_integrable_full hne).abs.sub (integrable_const t)).sup (integrable_zero _ _ _))
lemma truncated_error_mean {z w : ℂ} (hne : z ≠ w) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, max (|error ω z w|-t) 0 ∂fullLaw) ≤ 4*Real.exp (-t) := by
  have hm : Measurable (fun ω => max (|error ω z w|-t) 0) := by
    have hme : Measurable (fun ω => |error ω z w|) := by
      simpa only [Real.norm_eq_abs] using (measurable_error hne).norm
    exact (hme.sub_const t).max measurable_const
  have hn (ω : FullSample) : 0 ≤ max (|error ω z w|-t) 0 := le_max_right _ _
  have hi := truncated_error_integrable hne t
  have he : IntegrableOn (fun u : ℝ => (4*Real.exp (-t))*Real.exp (-u)) (Set.Ioi 0) volume := by
    simpa only [neg_one_mul, IntegrableOn] using
      (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).const_mul (4*Real.exp (-t))
  have hb : (∫⁻ ω, ENNReal.ofReal (max (|error ω z w|-t) 0) ∂fullLaw) ≤
      ENNReal.ofReal (4*Real.exp (-t)) := by
    rw [lintegral_eq_lintegral_meas_lt fullLaw
      (Filter.Eventually.of_forall hn) hm.aemeasurable]
    calc
      _ ≤ ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal ((4*Real.exp (-t))*Real.exp (-u)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        have hs : {ω : FullSample | u < max (|error ω z w|-t) 0} =
            {ω : FullSample | u+t < |error ω z w|} := by
          ext ω
          simp only [Set.mem_ofPred_eq,lt_max_iff]
          constructor
          · rintro (h | h) <;> linarith
          · intro h; exact Or.inl (by linarith)
        rw [hs, ← ENNReal.ofReal_toReal (measure_ne_top fullLaw _)]
        have hh := abs_error_tail_full hne (add_nonneg hu.le ht)
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 4*Real.exp (-(u+t)) := hh
          _ = _ := by rw [neg_add,Real.exp_add]; ring
      _ = ENNReal.ofReal (4*Real.exp (-t)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal he (by filter_upwards with u; positivity)]
        congr 1
        rw [integral_const_mul]
        have hz := integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) (0:ℝ)
        simp only [neg_one_mul,mul_zero,Real.exp_zero,neg_div_neg_eq,div_one] at hz
        rw [hz,mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
lemma truncated_sum_bound (a b H : ℝ) :
    max (|a+b|-H) 0 ≤ 2*max (|a|-H/2) 0 + 2*max (|b|-H/2) 0 := by
  apply max_le
  · have ht := abs_add_le a b
    have h₁ := le_max_left (|a|-H/2) 0
    have h₂ := le_max_left (|b|-H/2) 0
    have h₃ := le_max_right (|a|-H/2) 0
    have h₄ := le_max_right (|b|-H/2) 0
    linarith
  · positivity
lemma paired_error_mean {z₁ w₁ z₂ w₂ : ℂ} (h₁ : z₁ ≠ w₁) (h₂ : z₂ ≠ w₂)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫ ω, max (|error ω z₁ w₁ + error ω z₂ w₂|-H) 0 ∂fullLaw) ≤
      16*Real.exp (-H/2) := by
  have hi : Integrable (fun ω => max (|error ω z₁ w₁ + error ω z₂ w₂|-H) 0) fullLaw := by
    exact Integrable.sup (((error_integrable_full h₁).add (error_integrable_full h₂)).abs.sub
      (integrable_const H)) (integrable_zero _ _ _)
  have hia := truncated_error_integrable h₁ (H/2)
  have hib := truncated_error_integrable h₂ (H/2)
  have hh := integral_mono hi ((hia.const_mul 2).add (hib.const_mul 2))
    (fun ω => truncated_sum_bound (error ω z₁ w₁) (error ω z₂ w₂) H)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hia.const_mul 2) (hib.const_mul 2)] at hh
  simp only [integral_const_mul] at hh
  have hta := truncated_error_mean h₁ (div_nonneg hH (by norm_num : (0:ℝ)≤2))
  have htb := truncated_error_mean h₂ (div_nonneg hH (by norm_num : (0:ℝ)≤2))
  rw [neg_div'] at hta htb
  linarith
end WeakPinned.Grid
namespace WeakPinned.Global
open Hierarchy Variance SmallFiber
variable {P : Type u1} {I : Type u2} [Fintype P] [DecidableEq P] [Fintype I]
variable {K : Type u3} [Field K] [NumberField K]
variable (Z₁ Z₂ : P → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
include h₁ h₂
lemma arch_fiber_defect (v : InfinitePlace K) (a b : P) (hab : a ≠ b) (t : K)
    (ht : (Z₁ a-Z₁ b)*(Z₂ a-Z₂ b)=t) :
    (fun ω => (arch Z₁ v ω).value a b+(arch Z₂ v ω).value a b+Real.log (v t)) =ᵐ[Grid.fullLaw]
      (fun ω => Grid.error ω (v.embedding (Z₁ a)) (v.embedding (Z₁ b))+
        Grid.error ω (v.embedding (Z₂ a)) (v.embedding (Z₂ b))) := by
  have he := Arithmetic.raw_fiber_identity v.val (Z₁ a-Z₁ b) (Z₂ a-Z₂ b)
    (sub_ne_zero.mpr (h₁.ne hab)) (sub_ne_zero.mpr (h₂.ne hab))
  rw [ht] at he
  change -Real.log (v (Z₁ a-Z₁ b)) + -Real.log (v (Z₂ a-Z₂ b)) = -Real.log (v t) at he
  filter_upwards [arch_value_ae Z₁ h₁ v hab,arch_value_ae Z₂ h₂ v hab] with ω hA hB
  rw [hA,hB]
  simp only [Grid.error,← map_sub,InfinitePlace.norm_embedding_eq]
  linarith
lemma arch_defect_mean (v : InfinitePlace K) (a b : P) (hab : a ≠ b) (t : K)
    (ht : (Z₁ a-Z₁ b)*(Z₂ a-Z₂ b)=t) (H : ℝ) (hH : 0 ≤ H) :
    (∫ ω, max (|(arch Z₁ v ω).value a b+(arch Z₂ v ω).value a b+Real.log (v t)|-H) 0 ∂Grid.fullLaw) ≤
      16*Real.exp (-H/2) := by
  have he := arch_fiber_defect Z₁ Z₂ h₁ h₂ v a b hab t ht
  have he' : (fun ω => max (|(arch Z₁ v ω).value a b+(arch Z₂ v ω).value a b+Real.log (v t)|-H) 0) =ᵐ[Grid.fullLaw]
      (fun ω => max (|Grid.error ω (v.embedding (Z₁ a)) (v.embedding (Z₁ b))+
        Grid.error ω (v.embedding (Z₂ a)) (v.embedding (Z₂ b))|-H) 0) := by
    filter_upwards [he] with ω hh
    rw [hh]
  rw [integral_congr_ae he']
  exact Grid.paired_error_mean (embedding_ne Z₁ h₁ v hab) (embedding_ne Z₂ h₂ v hab) hH
lemma arch_weighted_defect (v : InfinitePlace K) (w : I → ℝ) (p : I → P → ℝ)
    (x : I → P) (t : I → K) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1)
    (hp : ∀ i y, 0 ≤ p i y) (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (H : ℝ) (hH : 0 ≤ H) :
    (∫ ω, ∑ i, w i*∑ y, p i y*max (|(arch Z₁ v ω).value (x i) y+
      (arch Z₂ v ω).value (x i) y+Real.log (v (t i))|-H) 0 ∂Grid.fullLaw) ≤ 16*Real.exp (-H/2) := by
  have hi (i : I) (y : P) : Integrable (fun ω => max (|(arch Z₁ v ω).value (x i) y+
      (arch Z₂ v ω).value (x i) y+Real.log (v (t i))|-H) 0) Grid.fullLaw :=
    ((((arch_integrable Z₁ h₁ v _ _).add (arch_integrable Z₂ h₂ v _ _)).add (integrable_const _)).abs.sub
      (integrable_const H)).sup (integrable_zero _ _ _)
  rw [integral_finsetSum _ (fun i _ => (integrable_finsetSum (s:=Finset.univ)
    (fun y _ => (hi i y).const_mul _)).const_mul _)]
  simp_rw [integral_const_mul,integral_finsetSum _ (fun y _ => (hi _ y).const_mul _),integral_const_mul]
  calc
    _ ≤ ∑ i, w i * ∑ y, p i y*(16*Real.exp (-H/2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : p i y=0
      · simp [hy]
      · have hxy : x i ≠ y := by intro he; rw [← he,hx i] at hy; exact hy rfl
        exact mul_le_mul_of_nonneg_left (arch_defect_mean Z₁ Z₂ h₁ h₂ v _ _ hxy _ (ht i y hy) H hH) (hp i y)
    _ = _ := by simp only [← Finset.sum_mul,hp1,one_mul,hW]
lemma arch_small_fiber (hn : 2 ≤ Fintype.card P) (v : InfinitePlace K)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, (∫ ω, (arch Z₁ v ω).mass C ∂Grid.fullLaw)*slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (∫ ω, (arch Z₁ v ω).mass C ∂Grid.fullLaw)*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, ∫ ω, (arch Z₁ v ω).potential y ∂Grid.fullLaw)+
        (∑ y, ∫ ω, (arch Z₂ v ω).potential y ∂Grid.fullLaw)) +
      2*lam*B*(∑ C, (∫ ω, (arch Z₂ v ω).mass C ∂Grid.fullLaw)*pairCell Finset.univ C) + 2*lam*H +
      16*Real.exp (-H/2) := by
  have hiM₁ (C : Finset P) := Depth.integrable_mass_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn C
  have hiM₂ (C : Finset P) := Depth.integrable_mass_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn C
  have hiS₁ (y : P) := Depth.integrable_potential_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn y
  have hiS₂ (y : P) := Depth.integrable_potential_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn y
  have hiE (i : I) (y : P) : Integrable (fun ω => max (|(arch Z₁ v ω).value (x i) y+
      (arch Z₂ v ω).value (x i) y+Real.log (v (t i))|-H) 0) Grid.fullLaw := by
    have hd := ((arch_integrable Z₁ h₁ v (x i) y).add (arch_integrable Z₂ h₂ v (x i) y)).add
      (integrable_const (Real.log (v (t i))))
    exact (hd.abs.sub (integrable_const H)).sup (integrable_zero _ _ _)
  have hA := (integrable_finsetSum (s:=Finset.univ) (fun C _ => (hiM₁ C).mul_const (pairCell Finset.univ C))).const_mul (2*lam/τ^2)
  have hS := ((integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₁ y)).add
    (integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₂ y))).const_mul (B*τ/Fintype.card P)
  have hA' := (integrable_finsetSum (s:=Finset.univ) (fun C _ => (hiM₂ C).mul_const (pairCell Finset.univ C))).const_mul (2*lam*B)
  have hE := integrable_finsetSum (s:=Finset.univ) (fun i _ =>
    (integrable_finsetSum (s:=Finset.univ) (fun y _ => (hiE i y).const_mul (p i y))).const_mul (w i))
  have hb := integral_mono (integrable_finsetSum (s:=Finset.univ) (fun C _ => (hiM₁ C).mul_const (slice w p x lam C)))
    ((((hA.add hS).add hA').add (integrable_const (2*lam*H))).add hE)
    (fun ω => by
      simpa only [Pi.add_apply,sub_neg_eq_add] using
        (local_small_fiber_reduced (arch Z₁ v ω) (arch Z₂ v ω) w p x hw hW hp hp1 hx hn
          (fun i => -Real.log (v (t i))) B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom))
  have hI₁ := integral_add (((hA.add hS).add hA').add (integrable_const (2*lam*H))) hE
  have hI₂ := integral_add ((hA.add hS).add hA') (integrable_const (2*lam*H))
  have hI₃ := integral_add (hA.add hS) hA'
  have hI₄ := integral_add hA hS
  have hI₅ := integral_add (integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₁ y))
    (integrable_finsetSum (s:=Finset.univ) (fun y _ => hiS₂ y))
  simp only [Pi.add_apply] at hb hI₁ hI₂ hI₃ hI₄ hI₅
  rw [hI₁,hI₂,hI₃,hI₄] at hb
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul] at hb
  rw [hI₅] at hb
  rw [integral_finsetSum _ (fun C _ => (hiM₁ C).mul_const (slice w p x lam C)),
    integral_finsetSum _ (fun C _ => (hiM₁ C).mul_const (pairCell Finset.univ C)),
    integral_finsetSum _ (fun C _ => (hiM₂ C).mul_const (pairCell Finset.univ C)),
    integral_finsetSum _ (fun y _ => hiS₁ y),integral_finsetSum _ (fun y _ => hiS₂ y)] at hb
  simp only [integral_mul_const] at hb
  have he := arch_weighted_defect Z₁ Z₂ h₁ h₂ v w p x t hw hW hp hp1 hx ht H hH
  linarith
lemma finite_small_fiber (hn : 2 ≤ Fintype.card P) (v : FinitePlace K)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ))
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    (∑ C, (finite Z₁ h₁ v).mass C*slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (finite Z₁ h₁ v).mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, (finite Z₁ h₁ v).potential y)+(∑ y, (finite Z₂ h₂ v).potential y)) +
      2*lam*B*(∑ C, (finite Z₂ h₂ v).mass C*pairCell Finset.univ C) := by
  have hb := local_small_fiber_reduced (finite Z₁ h₁ v) (finite Z₂ h₂ v) w p x hw hW hp hp1 hx hn
    (fun i => -Real.log (v (t i))) B τ lam 0 hB hlam hlam2 hτ hτ1 hτn (le_refl _) hdom
  have he (i : I) (y : P) : p i y * max (|(finite Z₁ h₁ v).value (x i) y+
      (finite Z₂ h₂ v).value (x i) y- -Real.log (v (t i))|-0) 0=0 := by
    by_cases hy : p i y=0
    · simp [hy]
    · have hxy : x i ≠ y := by intro he; rw [← he,hx i] at hy; exact hy rfl
      have hh := Arithmetic.raw_fiber_identity v.val (Z₁ (x i)-Z₁ y) (Z₂ (x i)-Z₂ y)
        (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
      change -Real.log (v (Z₁ (x i)-Z₁ y)) + -Real.log (v (Z₂ (x i)-Z₂ y)) =
        -Real.log (v ((Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y))) at hh
      rw [ht i y hy] at hh
      simp only [finite,hxy,reduceIte,hh,sub_self,abs_zero,max_self,mul_zero]
  simpa only [he,Finset.sum_const_zero,mul_zero,add_zero] using hb
omit h₁ h₂ in
lemma finite_zero_outside {Z : P → K} (hZ : Function.Injective Z) (v : FinitePlace K)
    (hv : v ∉ badPlaces Z hZ) : ∀ a b, (finite Z hZ v).value a b=0 := by
  intro a b
  by_cases hab : a=b
  · simp [finite,hab]
  · have hunit : v (Z a-Z b)=1 := by
      by_contra h
      exact hv ((badPlaces_mem Z hZ v).mpr ⟨a,b,hab,h⟩)
    simp [finite,hab,hunit]
omit h₁ h₂ in
lemma finite_mass_zero {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (v : FinitePlace K) (hv : v ∉ badPlaces Z hZ) (C : Finset P) : (finite Z hZ v).mass C=0 := by
  have hz := (finite Z hZ v).zero_values hn (finite_zero_outside hZ v hv)
  by_cases hC : C.card ≤ 1
  · exact (finite Z hZ v).mass_singleton C hC
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1<C.card)
    have hl := (finite Z hZ v).mass_le_overlap hn C a b hab ha hb
    rw [hz.2.2 a b hab] at hl
    exact le_antisymm hl ((finite Z hZ v).mass_nonneg C)
omit h₁ h₂ in
lemma sum_finite_mass {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) (C : Finset P) :
    (∑ v ∈ V, (finite Z hZ v).mass C) = ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).mass C := by
  symm
  exact Finset.sum_subset hV (fun v _ hv => finite_mass_zero hZ hn v hv C)
omit h₁ h₂ in
lemma sum_finite_potential {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) (a : P) :
    (∑ v ∈ V, (finite Z hZ v).potential a) = ∑ v ∈ badPlaces Z hZ, (finite Z hZ v).potential a := by
  symm
  exact Finset.sum_subset hV (fun v _ hv =>
    ((finite Z hZ v).zero_values hn (finite_zero_outside hZ v hv)).2.1 a)
omit h₁ h₂ in
def placeAverage (V : Finset (FinitePlace K)) (A : InfinitePlace K → ℝ) (F : FinitePlace K → ℝ) : ℝ :=
  (∑ v, Arithmetic.archWeight v * A v) + (Module.finrank ℚ K:ℝ)⁻¹ * ∑ v ∈ V, F v
omit h₁ h₂ in
lemma placeAverage_mono (V : Finset (FinitePlace K)) {A A' : InfinitePlace K → ℝ} {F F' : FinitePlace K → ℝ}
    (hA : ∀ v, A v ≤ A' v) (hF : ∀ v ∈ V, F v ≤ F' v) : placeAverage V A F ≤ placeAverage V A' F' := by
  apply add_le_add
  · exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hA v) (Arithmetic.archWeight_nonneg v))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) (by positivity)
omit h₁ h₂ in
lemma placeAverage_add (V : Finset (FinitePlace K)) (A A' : InfinitePlace K → ℝ) (F F' : FinitePlace K → ℝ) :
    placeAverage V (fun v => A v+A' v) (fun v => F v+F' v) = placeAverage V A F + placeAverage V A' F' := by
  simp only [placeAverage,mul_add,Finset.sum_add_distrib]
  ring
omit h₁ h₂ in
lemma placeAverage_mul (V : Finset (FinitePlace K)) (a : ℝ) (A : InfinitePlace K → ℝ) (F : FinitePlace K → ℝ) :
    placeAverage V (fun v => a*A v) (fun v => a*F v) = a*placeAverage V A F := by
  simp only [placeAverage,Finset.mul_sum,mul_add]
  congr 1
  · exact Finset.sum_congr rfl (fun v _ => by ring)
  · exact Finset.sum_congr rfl (fun v _ => by ring)
omit h₁ h₂ in
lemma placeAverage_arch_const (V : Finset (FinitePlace K)) (a : ℝ) :
    placeAverage V (fun _ => a) (fun _ => 0) = a := by
  simp only [placeAverage,Finset.sum_const_zero,mul_zero,add_zero,← Finset.sum_mul,Arithmetic.sum_archWeight,one_mul]
omit h₁ h₂ in
lemma cellIntegral_placeAverage {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) (f : Finset P → ℝ) :
    weightedIntegral (cellMass Z hZ) f = placeAverage V
      (fun v => ∑ C, (∫ ω, (arch Z v ω).mass C ∂Grid.fullLaw)*f C)
      (fun v => ∑ C, (finite Z hZ v).mass C*f C) := by
  simp only [weightedIntegral,cellMass,placeAverage,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_congr rfl (fun C _ => by ring)
  · rw [Finset.sum_comm (s:=V)]
    simp_rw [← Finset.sum_mul, sum_finite_mass hZ hn V hV,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun C _ => by rw [← Finset.mul_sum]; ring)
omit h₁ h₂ in
lemma potentialIntegral_placeAverage {Z : P → K} (hZ : Function.Injective Z) (hn : 2 ≤ Fintype.card P)
    (V : Finset (FinitePlace K)) (hV : badPlaces Z hZ ⊆ V) :
    (∑ y, S Z hZ y) = placeAverage V
      (fun v => ∑ y, ∫ ω, (arch Z v ω).potential y ∂Grid.fullLaw)
      (fun v => ∑ y, (finite Z hZ v).potential y) := by
  simp only [S,placeAverage,Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm (s:=V)]
    simp_rw [sum_finite_potential hZ hn V hV,Finset.mul_sum]
lemma arithmetic_small_fiber_one (hn : 2 ≤ Fintype.card P)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    weightedIntegral (cellMass Z₁ h₁) (slice w p x lam) ≤
      (2*lam/τ^2)*weightedIntegral (cellMass Z₁ h₁) (pairCell Finset.univ) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, S Z₁ h₁ y)+(∑ y, S Z₂ h₂ y)) +
      2*lam*B*weightedIntegral (cellMass Z₂ h₂) (pairCell Finset.univ) + 2*lam*H +
      16*Real.exp (-H/2) := by
  classical
  let V := badPlaces Z₁ h₁ ∪ badPlaces Z₂ h₂
  have hV₁ : badPlaces Z₁ h₁ ⊆ V := Finset.subset_union_left
  have hV₂ : badPlaces Z₂ h₂ ⊆ V := Finset.subset_union_right
  have hf (v : FinitePlace K) : (∑ C, (finite Z₁ h₁ v).mass C*slice w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (finite Z₁ h₁ v).mass C*pairCell Finset.univ C) +
      B*τ/(Fintype.card P:ℝ)*((∑ y, (finite Z₁ h₁ v).potential y)+(∑ y, (finite Z₂ h₂ v).potential y)) +
      2*lam*B*(∑ C, (finite Z₂ h₂ v).mass C*pairCell Finset.univ C) + 0 + 0 := by
    simpa only [add_zero] using finite_small_fiber Z₁ Z₂ h₁ h₂ hn v w p x t hw hW hp hp1 hx ht B τ lam hB hlam hlam2 hτ hτ1 hτn hdom
  have hb := placeAverage_mono V
    (fun v => arch_small_fiber Z₁ Z₂ h₁ h₂ hn v w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom)
    (fun v _ => hf v)
  simp only [placeAverage_add,placeAverage_mul,placeAverage_arch_const] at hb
  rw [← cellIntegral_placeAverage h₁ hn V hV₁,← cellIntegral_placeAverage h₁ hn V hV₁,
    ← cellIntegral_placeAverage h₂ hn V hV₂,← potentialIntegral_placeAverage h₁ hn V hV₁,
    ← potentialIntegral_placeAverage h₂ hn V hV₂] at hb
  exact hb
lemma arithmetic_small_fiber (hn : 2 ≤ Fintype.card P)
    (w : I → ℝ) (p : I → P → ℝ) (x : I → P) (t : I → K)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i=1) (hp : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y=1) (hx : ∀ i, p i (x i)=0)
    (ht : ∀ i y, p i y ≠ 0 → (Z₁ (x i)-Z₁ y)*(Z₂ (x i)-Z₂ y)=t i)
    (B τ lam H : ℝ) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτn : 2 ≤ τ*(Fintype.card P:ℝ)) (hH : 0 ≤ H)
    (hdom : ∀ a b, a ≠ b → edgeLaw w p x a b ≤ B/((Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1))) :
    weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (slice w p x lam) ≤
      (2*lam/τ^2+2*lam*B)*weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (pairCell Finset.univ) +
      2*B*τ/(Fintype.card P:ℝ)*(∑ y, totalPotential Z₁ Z₂ h₁ h₂ y) + 4*lam*H +
      32*Real.exp (-H/2) := by
  have hA := arithmetic_small_fiber_one Z₁ Z₂ h₁ h₂ hn w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  have ht' : ∀ i y, p i y ≠ 0 → (Z₂ (x i)-Z₂ y)*(Z₁ (x i)-Z₁ y)=t i := by
    intro i y hy
    rw [mul_comm]
    exact ht i y hy
  have hB' := arithmetic_small_fiber_one Z₂ Z₁ h₂ h₁ hn w p x t hw hW hp hp1 hx ht' B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  simp only [weightedIntegral,totalMass,totalPotential,add_mul,Finset.sum_add_distrib] at hA hB' ⊢
  linear_combination hA+hB'
end WeakPinned.Global
noncomputable section
open Filter
open scoped Topology
end
end
end
end
end
end
end
end OAI
end

-- Erdos1087.Walk
noncomputable section
open Finset
namespace Erdos1087
noncomputable section
variable {V : Type*} [Fintype V]
def dens (S : Finset V) : ℝ := (#S : ℝ) / Fintype.card V
def box (p : V → V → ℝ) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, p x y
def row (p : V → V → ℝ) (x : V) := ∑ y, p x y
theorem dens_nonneg (S : Finset V) : 0 ≤ dens S := by unfold dens; positivity
theorem dens_le_one (S : Finset V) : dens S ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h|h
  · simp [dens,h]
  exact (div_le_one (show (0:ℝ) < Fintype.card V by exact_mod_cast h)).mpr
    (by exact_mod_cast card_le_univ S)
variable [DecidableEq V]
lemma dens_union_le (S T : Finset V) : dens (S ∪ T) ≤ dens S + dens T := by
  unfold dens
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le S T) (by positivity)
lemma dens_compl [Nonempty V] (S : Finset V) : dens Sᶜ = 1 - dens S := by
  unfold dens
  rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div,
    div_self (by exact_mod_cast (Fintype.card_pos (α:=V)).ne')]
structure Walk (V : Type*) [Fintype V] [DecidableEq V] (d M : ℝ) where
  joint : V → V → ℝ
  nonneg : ∀ x y, 0 ≤ joint x y
  symm : ∀ x y, joint x y = joint y x
  total : ∑ x, row joint x = 1
  lower : ∀ x, 1 / (Fintype.card V : ℝ) ≤ M * row joint x
  upper : ∀ x, row joint x ≤ M / Fintype.card V
  sparse : ∀ S, box joint S S ≤ M * dens S ^ (1 + d)
  expansion : ∀ S, dens S * (1 - dens S) ≤ M * box joint S Sᶜ
  dpos : 0 < d
  dsmall : d ≤ 1
  Mbig : 1 ≤ M
end
end Erdos1087
end

-- Erdos1087.WalkBasic
noncomputable section
open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)
abbrev π := row G.joint
def step (f : V → ℝ) (x : V) : ℝ :=
  (∑ y, G.joint x y * f y) / G.π x
def move (k : ℕ) (f : V → ℝ) := G.step^[k] f
def dot (f g : V → ℝ) : ℝ := ∑ x, G.π x * (f x * g x)
def norm₁ (f : V → ℝ) := ∑ x, G.π x * |f x|
def form (g f : V → ℝ) := ∑ x, ∑ y, G.joint x y * g x * (f x - f y)
include G in
lemma pos : 0 < M := zero_lt_one.trans_le G.Mbig
lemma π_nonneg (x : V) : 0 ≤ G.π x := sum_nonneg fun y _ => G.nonneg x y
lemma π_pos (x : V) : 0 < G.π x := by
  let _ : Nonempty V := ⟨x⟩
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hm := G.pos
  by_contra! h
  have : 1 / (Fintype.card V : ℝ) ≤ 0 :=
    (G.lower x).trans (mul_nonpos_of_nonneg_of_nonpos hm.le h)
  exact (not_le.mpr (by positivity)) this
lemma π_sum : ∑ x, G.π x = 1 := G.total
lemma π_upper (S : Finset V) : ∑ x ∈ S, G.π x ≤ M * dens S := by
  calc
    _ ≤ ∑ _ ∈ S, M / (Fintype.card V : ℝ) := sum_le_sum fun x _ => G.upper x
    _ = _ := by rw [sum_const,nsmul_eq_mul,dens]; ring
lemma π_lower (S : Finset V) : dens S ≤ M * ∑ x ∈ S, G.π x := by
  rw [mul_sum]
  have h := sum_le_sum (s := S) (fun x _ => G.lower x)
  simpa only [sum_const,nsmul_eq_mul,mul_one_div,dens] using h
lemma col (x : V) : ∑ y, G.joint y x = G.π x :=
  sum_congr rfl fun y _ => G.symm y x
lemma step_mul (f : V → ℝ) (x : V) :
    G.π x * G.step f x = ∑ y, G.joint x y * f y :=
  mul_div_cancel₀ _ (G.π_pos x).ne'
lemma norm₁_nonneg (f : V → ℝ) : 0 ≤ G.norm₁ f :=
  sum_nonneg fun x _ => mul_nonneg (G.π_nonneg x) (abs_nonneg _)
lemma step_abs (f : V → ℝ) (x : V) :
    G.π x * |G.step f x| ≤ ∑ y, G.joint x y * |f y| := by
  rw [← abs_of_nonneg (G.π_nonneg x),← abs_mul,G.step_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_of_nonneg (G.nonneg x y)]
lemma step_contract (f : V → ℝ) : G.norm₁ (G.step f) ≤ G.norm₁ f := by
  unfold norm₁
  refine le_trans (sum_le_sum (fun x _ => G.step_abs f x)) ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun y _ => by rw [← sum_mul,G.col])
lemma step_max {B : ℝ} {f : V → ℝ} (hf : ∀ x, |f x| ≤ B) (x : V) :
    |G.step f x| ≤ B := by
  apply le_of_mul_le_mul_left _ (G.π_pos x)
  exact (G.step_abs f x).trans (by
    rw [show G.π x = ∑ y, G.joint x y from rfl,sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (G.nonneg _ _))
lemma adjoint_step (f g : V → ℝ) : G.dot (G.step f) g = G.dot f (G.step g) := by
  unfold dot
  simp only [← mul_assoc, step_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_right_comm, G.step_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [G.symm x y]
  ring
@[simp] lemma move_zero (f : V → ℝ) : G.move 0 f = f := rfl
lemma move_succ (k : ℕ) (f : V → ℝ) :
    G.move (k+1) f = G.step (G.move k f) := Function.iterate_succ_apply' _ _ _
lemma move_add (j k : ℕ) (f : V → ℝ) :
    G.move (j+k) f = G.move j (G.move k f) := Function.iterate_add_apply _ _ _ _
lemma move_contract (k : ℕ) (f : V → ℝ) : G.norm₁ (G.move k f) ≤ G.norm₁ f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [G.move_succ]
    exact (G.step_contract _).trans ih
lemma move_max (k : ℕ) {B : ℝ} {f : V → ℝ} (hf : ∀ x, |f x| ≤ B) :
    ∀ x, |G.move k f x| ≤ B := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [G.move_succ]
    exact G.step_max ih
lemma adjoint (k : ℕ) (f g : V → ℝ) :
    G.dot (G.move k f) g = G.dot f (G.move k g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [G.move_succ, G.adjoint_step, ih]
    rfl
lemma double (k : ℕ) (f : V → ℝ) :
    G.dot f (G.move (2*k) f) = ∑ x, G.π x * (G.move k f x)^2 := by
  rw [two_mul, G.move_add, ← G.adjoint]
  simp only [dot,sq]
lemma move_linear {I : Type*} (C : Finset I) (a : I → ℝ) (f : I → V → ℝ)
    (k : ℕ) (x : V) :
    G.move k (fun y => ∑ i ∈ C, a i * f i y) x =
      ∑ i ∈ C, a i * G.move k (f i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [G.move_succ,step,ih, mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_div_assoc, mul_sum]
    exact congrArg (· / G.π x) (sum_congr rfl (fun y _ => by ring))
end
end Erdos1087.Walk
end

-- Erdos1087.Coarea
noncomputable section
open Finset
namespace Erdos1087
noncomputable section
theorem weighted_cauchy {I : Type*} (S : Finset I) (w f g : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * (f i * g i)) ^ 2 ≤
      (∑ i ∈ S, w i * (f i)^2) * (∑ i ∈ S, w i * (g i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i) * f i)
    (fun i => Real.sqrt (w i) * g i)
  have he (a b : I → ℝ) :
      (∑ i ∈ S, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)) =
      ∑ i ∈ S, w i * (a i * b i) :=
    sum_congr rfl fun i hi => by rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i hi)]
  simp only [sq] at h ⊢
  rwa [he f g, he f f, he g g] at h
theorem weighted_square {I : Type*} (S : Finset I) (w f : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, w i * (f i)^2) := by
  simpa only [one_mul,one_pow,mul_one] using weighted_cauchy S w (fun _ => 1) f hw
variable {V : Type*} [Fintype V]
def variation (p : V → V → ℝ) (f : V → ℝ) := ∑ x, ∑ y, p x y * |f x - f y|
variable [DecidableEq V]
lemma variation_layer (p : V → V → ℝ) (f g : V → ℝ) (S : Finset V) (h : ℝ)
    (he : ∀ x y, |f x - f y| =
      |g x - g y| + h * ((if x ∈ S ∧ y ∈ Sᶜ then 1 else 0) +
        (if x ∈ Sᶜ ∧ y ∈ S then 1 else 0))) :
    variation p f = variation p g + h * (box p S Sᶜ + box p Sᶜ S) := by
  have hs (A B : Finset V) :
      (∑ x, ∑ y, p x y * (h * if x ∈ A ∧ y ∈ B then 1 else 0)) = h * box p A B := by
    simp only [← sum_mul,ite_and,mul_ite,mul_zero,mul_one,
      sum_ite_irrel,sum_const_zero,sum_ite_mem,univ_inter,box]
    rw [mul_comm]
  simp only [variation,he,mul_add,sum_add_distrib,hs]
theorem variation_compare [Nonempty V] {p q : V → V → ℝ} {K : ℝ}
    (hc : ∀ S, box p S Sᶜ ≤ K * box q S Sᶜ) (f : V → ℝ) :
    variation p f ≤ K * variation q f := by
  suffices H : ∀ A : Finset ℝ, ∀ g : V → ℝ, (∀ x, g x ∈ A) → variation p g ≤ K * variation q g from
    H (univ.image f) f (fun _ => mem_image_of_mem _ (mem_univ _))
  intro A
  induction A using Finset.induction_on_max with
  | empty =>
    intro g hg
    exact False.elim (notMem_empty _ (hg (Classical.arbitrary V)))
  | insert a A hlt ih =>
    intro g hg
    rcases eq_empty_or_nonempty A with ha | ha
    · have hconst : ∀ x, g x = a := by simpa [ha] using hg
      simp [variation,hconst]
    let b := A.max' ha
    let S := univ.filter fun x => g x = a
    let u := fun x => min (g x) b
    have hb : b < a := hlt b (max'_mem A ha)
    have hx (x : V) : g x = a ∨ (g x ∈ A ∧ g x ≤ b) := by
      rcases mem_insert.mp (hg x) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h,le_max' A _ h⟩
    have hu : ∀ x, u x ∈ A := by
      intro x
      rcases hx x with h | ⟨h,h'⟩
      · simpa only [u,h,min_eq_right hb.le] using (show b ∈ A from max'_mem _ _)
      · simpa only [u,min_eq_left h'] using h
    have he : ∀ x y, |g x - g y| =
        |u x - u y| + (a-b) * ((if x ∈ S ∧ y ∈ Sᶜ then 1 else 0) +
          (if x ∈ Sᶜ ∧ y ∈ S then 1 else 0)) := by
      intro x y
      simp only [S,u,mem_compl,mem_filter,mem_univ,true_and]
      rcases hx x with h | ⟨_,h⟩ <;> rcases hx y with k | ⟨_,k⟩
      · simp [h,k]
      · simp [h, (k.trans_lt hb).ne,min_eq_right hb.le,min_eq_left k,
          abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg (sub_nonneg.mpr (k.trans hb.le))]
      · simp [k, (h.trans_lt hb).ne,min_eq_right hb.le,min_eq_left h,
          abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.trans hb.le))]
      · simp [min_eq_left h,min_eq_left k,(h.trans_lt hb).ne,(k.trans_lt hb).ne]
    have hr := hc Sᶜ
    rw [compl_compl] at hr
    rw [variation_layer p g u S _ he, variation_layer q g u S _ he]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add (hc S) hr) (sub_nonneg.mpr hb.le)
    linarith [ih u hu]
end
end Erdos1087
end

-- Erdos1087.WalkEnergy
noncomputable section
open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)
lemma independent_cuts [Nonempty V] (C : Finset V) :
    box (fun x y => G.π x * G.π y) C Cᶜ ≤ M^3 * box G.joint C Cᶜ := by
  have hm := G.pos
  have he : box (fun x y => G.π x * G.π y) C Cᶜ =
      (∑ x ∈ C, G.π x) * ∑ y ∈ Cᶜ, G.π y := by simp only [box, ← mul_sum, ← sum_mul]
  rw [he]
  calc
    _ ≤ M * dens C * (M * dens Cᶜ) := mul_le_mul (G.π_upper C) (G.π_upper _)
      (sum_nonneg (fun x _ => G.π_nonneg x)) (mul_nonneg hm.le (dens_nonneg _))
    _ = M^2 * (dens C * (1 - dens C)) := by rw [dens_compl]; ring
    _ ≤ M^2 * (M * box G.joint C Cᶜ) := mul_le_mul_of_nonneg_left (G.expansion C) (by positivity)
    _ = _ := by ring
theorem norm₁_le_variation [Nonempty V] {f : V → ℝ} (h : ∑ x, G.π x * f x = 0) :
    G.norm₁ f ≤ M^3 * variation G.joint f := by
  refine le_trans ?_ (variation_compare G.independent_cuts f)
  refine sum_le_sum fun x _ => ?_
  have hh : (∑ y, G.π y * (f x - f y)) = f x := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, G.π_sum,h,one_mul,sub_zero]
  have heq : |f x| ≤ ∑ y, G.π y * |f x - f y| := by
    refine le_trans (le_of_eq (congrArg abs hh.symm)) ((abs_sum_le_sum_abs _ _).trans ?_)
    exact le_of_eq (sum_congr rfl fun y _ => by rw [abs_mul,abs_of_nonneg (G.π_nonneg y)])
  simpa only [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left heq (G.π_nonneg x)
theorem variation_square (f : V → ℝ) : variation G.joint f ^ 2 ≤ 2 * G.form f f := by
  have hs := weighted_square (univ ×ˢ univ : Finset (V × V))
    (fun p => G.joint p.1 p.2) (fun p => |f p.1 - f p.2|) (fun p _ => G.nonneg _ _)
  have ht : ∑ x, ∑ y, G.joint x y = 1 := G.total
  simp only [sum_product, ht, one_mul,sq_abs] at hs
  refine le_trans hs ?_
  have hswap : G.form f f =
      ∑ x, ∑ y, G.joint x y * f y * (f y - f x) := by
    unfold form
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.symm y x]
  rw [two_mul,hswap]
  conv_rhs =>
    lhs
    rw [← hswap,form]
  simp only [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)
theorem norm₁_square [Nonempty V] {f : V → ℝ} (h : ∑ x, G.π x * f x = 0) :
    G.norm₁ f ^ 2 ≤ M^6 * (2 * G.form f f) := by
  have hM := G.pos
  have h1 := pow_le_pow_left₀ (G.norm₁_nonneg f) (G.norm₁_le_variation h) 2
  rw [mul_pow, ← pow_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (G.variation_square f) (by positivity))
end
end Erdos1087.Walk
end

-- Erdos1087.Spreading
noncomputable section
open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)
def above (f : V → ℝ) (u : ℝ) := univ.filter fun x => u ≤ |f x|
lemma above_bound (f : V → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    u * dens (above f u) ≤ M * G.norm₁ f := by
  have hm := G.pos
  let S := above f u
  calc
    _ ≤ u * (M * ∑ x ∈ S, G.π x) := mul_le_mul_of_nonneg_left (G.π_lower S) hu
    _ = M * ∑ x ∈ S, G.π x * u := by rw [← sum_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      refine le_trans (sum_le_sum (g := fun x => G.π x * |f x|) ?_) ?_
      · exact fun x hx => mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (G.π_nonneg x)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => mul_nonneg (G.π_nonneg x) (abs_nonneg _)
lemma above_row {B a u : ℝ} {f : V → ℝ} (hb : ∀ y, |f y| ≤ B)
    (ha : 0 ≤ a) {x : V} (hx : x ∈ above (G.step f) (a+u)) :
    u * G.π x ≤ B * ∑ y ∈ above f a, G.joint x y := by
  have h : G.π x * (a+u) ≤ G.π x * a + B * ∑ y ∈ above f a, G.joint x y := by
    refine le_trans (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (G.π_nonneg x))
      ((G.step_abs f x).trans ?_)
    rw [show G.π x = ∑ y, G.joint x y from rfl,sum_mul, above,sum_filter,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hy := G.nonneg x y
    split
    · linarith [mul_le_mul_of_nonneg_left (hb y) hy, mul_nonneg hy ha]
    · rename_i h
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hy]
  linarith
lemma box_bound (S T : Finset V) :
    box G.joint S T ≤ 4 * M * (max (dens S) (dens T)) ^ (1+d) := by
  let a := max (dens S) (dens T)
  have h0 : 0 ≤ a := le_trans (dens_nonneg S) (le_max_left _ _)
  have hu : dens (S ∪ T) ≤ 2*a :=
    (dens_union_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have hh : box G.joint S T ≤ box G.joint (S ∪ T) (S ∪ T) := by
    unfold box
    refine le_trans (sum_le_sum (g := fun x => ∑ y ∈ S ∪ T, G.joint x y) ?_) ?_
    · exact fun x _ => sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _ => G.nonneg x y
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ =>
        sum_nonneg fun y _ => G.nonneg x y
  have hm := G.pos
  have hd := G.dpos
  refine (hh.trans (G.sparse _)).trans ?_
  calc
    _ ≤ M * (2*a)^(1+d) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dens_nonneg _) hu (by positivity)) hm.le
    _ = M * ((2:ℝ)^(1+d) * a^(1+d)) := by rw [Real.mul_rpow (by norm_num) h0]
    _ ≤ M * (4 * a^(1+d)) := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show 1+d ≤ (2:ℝ) by linarith [G.dsmall])
      norm_num at h
      gcongr
    _ = _ := by unfold a; ring
lemma above_step {B a u : ℝ} {f : V → ℝ} (hb : ∀ y, |f y| ≤ B) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hu : 0 < u) :
    u * dens (above (G.step f) (a+u)) ≤
    4*M^2*B * (max (dens (above (G.step f) (a+u))) (dens (above f a))) ^ (1+d) := by
  let S := above (G.step f) (a+u)
  let T := above f a
  have hm := G.pos
  calc
    _ ≤ u * (M * ∑ x ∈ S, G.π x) := mul_le_mul_of_nonneg_left (G.π_lower S) hu.le
    _ = M * ∑ x ∈ S, u * G.π x := by rw [← mul_sum,mul_left_comm]
    _ ≤ M * ∑ x ∈ S, B * ∑ y ∈ T, G.joint x y :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ hx => G.above_row hb ha hx) hm.le
    _ = M * B * box G.joint S T := by rw [← mul_sum,box, mul_assoc]
    _ ≤ M * B * (4*M * (max (dens S) (dens T)) ^ (1+d)) :=
      mul_le_mul_of_nonneg_left (G.box_bound S T) (by positivity)
    _ = _ := by unfold S T; ring
lemma tail_recurrence {u a b z D : ℝ} (hu : 0 < u) (hd : 0 < d) (hD : 0 < D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haz : a ≤ z) (hbz : b ≤ z) (hz : z ≤ 1)
    (he : D * z^(d/2) < u)
    (h : u*b ≤ D * (max b a)^(1+d)) :
    b ≤ a^(1+d/2) := by
  have h0 : 0 ≤ max b a := hb.trans (le_max_left _ _)
  have h' : D * (max b a)^(d/2) < u :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h0 (max_le hbz haz) (by positivity)) hD.le) he
  rw [show (1:ℝ) + d = d/2 + (1+d/2) by ring,
    Real.rpow_add_of_nonneg h0 (by positivity) (by positivity),← mul_assoc] at h
  have hm : b ≤ (max b a)^(1+d/2) :=
    le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right h'.le (by positivity))) hu
  rcases le_total b a with hba | hab
  · rw [max_eq_right hba] at hm
    exact hm
  rw [max_eq_left hab] at h hm h'
  have hb' : b^(1+d/2) ≤ b := by
    calc
      _ ≤ b^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge_of_imp hb (hbz.trans hz)
        (by linarith) (by intros; linarith)
      _ = b := Real.rpow_one _
  rcases hb.eq_or_lt with heq | hpos
  · rw [← heq]
    positivity
  exact False.elim ((not_lt.mpr h) ((mul_lt_mul_of_pos_right h' (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left hb' hu.le)))
theorem spreading {B u z : ℝ} (hB : 0 < B) (hu : 0 < u)
    (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    {f : V → ℝ} (hf : ∀ y, |f y| ≤ B) (h1 : M * G.norm₁ f ≤ u*z) (k : ℕ) :
    dens (above (G.move k f) ((k+1 : ℝ)*u)) ≤ z ^ ((1+d/2)^k) := by
  have hM := G.pos
  let a (i : ℕ) := dens (above (G.move i f) ((i+1 : ℝ)*u))
  have haz (i : ℕ) : a i ≤ z := by
    have hle : u ≤ (i+1 : ℝ)*u := le_mul_of_one_le_left hu.le (by simp)
    apply le_of_mul_le_mul_left _ hu
    exact (mul_le_mul_of_nonneg_right hle (dens_nonneg _)).trans
      ((G.above_bound _ _ (hu.le.trans hle)).trans
        ((mul_le_mul_of_nonneg_left (G.move_contract i f) hM.le).trans h1))
  change a k ≤ _
  induction k with
  | zero => simpa using haz 0
  | succ k ih =>
    have hstep : u*a (k+1) ≤ 4*M^2*B*(max (a (k+1)) (a k))^(1+d) := by
      unfold a
      rw [G.move_succ,Nat.cast_add,Nat.cast_one,add_mul (_+1),one_mul]
      exact G.above_step (G.move_max k hf) hB.le (by positivity) hu
    have hd := G.dpos
    refine (tail_recurrence hu hd (by positivity) (dens_nonneg _) (dens_nonneg _)
      (haz k) (haz (k+1)) hz' he hstep).trans ?_
    rw [pow_succ, Real.rpow_mul hz.le]
    exact Real.rpow_le_rpow (dens_nonneg _) ih (by positivity)
theorem uniform_after {B u z : ℝ} (hB : 0 < B) (hu : 0 < u)
    (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    {k : ℕ} (hk : z ^ ((1+d/2)^k) < 1 / (Fintype.card V : ℝ))
    {f : V → ℝ} (hf : ∀ y, |f y| ≤ B) (h1 : M * G.norm₁ f ≤ u*z) (x : V) :
    |G.move k f x| ≤ (k+1 : ℝ)*u := by
  have ht := (G.spreading hB hu hz hz' he hf h1 k).trans_lt hk
  by_contra! h
  have hx : x ∈ above (G.move k f) ((k+1:ℝ)*u) :=
    mem_filter.mpr ⟨mem_univ _,h.le⟩
  have hc : 1 ≤ #(above (G.move k f) ((k+1:ℝ)*u)) := card_pos.mpr ⟨x,hx⟩
  exact (not_le.mpr ht) (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
end
end Erdos1087.Walk
end

-- Erdos1087.KernelTest
noncomputable section
open Finset
namespace Erdos1087
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def bit (C : Finset V) (x : V) : ℝ := if x ∈ C then 1 else 0
omit [Fintype V] in
lemma bit_bounds (C : Finset V) (x : V) : 0 ≤ bit C x ∧ bit C x ≤ 1 := by
  unfold bit
  split <;> norm_num
lemma sum_bit (C : Finset V) (f : V → ℝ) :
    ∑ x, f x * bit C x = ∑ x ∈ C, f x := by
  simp only [bit,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]
end
end Erdos1087
open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)
def center (C : Finset V) (x : V) := bit C x - ∑ z ∈ C, G.π z
def average (γ a : Finset V → ℝ) (x : V) :=
  ∑ C, (γ C * a C) * G.center C x
def Tests (γ : Finset V → ℝ) (e : ℝ) : Prop :=
  ∀ g : V → ℝ, (∀ x, |g x| ≤ 1) → ∑ C, γ C * |G.form g (bit C)| ≤ e
lemma center_bound (C : Finset V) (x : V) : |G.center C x| ≤ 1 := by
  have hlo : 0 ≤ ∑ z ∈ C, G.π z := sum_nonneg fun z _ => G.π_nonneg z
  have hhi : ∑ z ∈ C, G.π z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => G.π_nonneg z)).trans G.π_sum.le
  unfold center
  rw [abs_le]
  constructor <;> linarith [bit_bounds C x]
lemma center_zero (C : Finset V) : ∑ x, G.π x * G.center C x = 0 := by
  simp only [center,mul_sub,sum_sub_distrib,sum_bit,← sum_mul,G.π_sum,one_mul,sub_self]
variable {γ a : Finset V → ℝ} {B e : ℝ}
lemma average_bound (hw : ∀ C, 0 ≤ γ C) (hB : ∑ C, γ C ≤ B)
    (ha : ∀ C, |a C| ≤ 1) (x : V) :
    |G.average γ a x| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hB)
  intro C _
  rw [abs_mul,abs_mul,abs_of_nonneg (hw C)]
  exact (mul_le_of_le_one_right (mul_nonneg (hw C) (abs_nonneg _)) (G.center_bound C x)).trans
    (mul_le_of_le_one_right (hw C) (ha C))
lemma average_zero (γ a : Finset V → ℝ) : ∑ x, G.π x * G.average γ a x = 0 := by
  simp only [average,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun C _ => ?_
  simp_rw [mul_left_comm (G.π _) (γ C * a C),← mul_sum,G.center_zero,mul_zero]
lemma average_form (γ a : Finset V → ℝ) (g : V → ℝ) :
    G.form g (G.average γ a) = ∑ C, γ C * a C * G.form g (bit C) := by
  simp only [form,average,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := univ (α:=Finset V))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ (α:=Finset V))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun C _ => ?_
  unfold center
  ring
lemma test_bound (h : G.Tests γ e) (hb : 0 < B)
    {f : V → ℝ} (hf : ∀ x, |f x| ≤ B) :
    ∑ C, γ C * |G.form f (bit C)| ≤ B * e := by
  have ht := h (fun x => f x / B) (fun x => by
    rw [abs_div,abs_of_pos hb, div_le_iff₀ hb,one_mul]
    exact hf x)
  have he (g : V → ℝ) : G.form (fun x => f x / B) g = G.form f g / B := by
    simp only [form, sum_div]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [he,abs_div,abs_of_pos hb, ← mul_div_assoc,← sum_div] at ht
  rw [mul_comm]
  exact (div_le_iff₀ hb).mp ht
lemma average_energy (h : G.Tests γ e) (hw : ∀ C, 0 ≤ γ C)
    (hB : ∑ C, γ C ≤ B) (hb : 0 < B) (ha : ∀ C, |a C| ≤ 1) :
    G.form (G.average γ a) (G.average γ a) ≤ B * e := by
  rw [G.average_form]
  refine (sum_le_sum ?_).trans (G.test_bound h hb (G.average_bound hw hB ha))
  intro C _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw C)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha C)
theorem average_small [Nonempty V] {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    (h : G.Tests γ e) (hw : ∀ C, 0 ≤ γ C) (hB : ∑ C, γ C ≤ B)
    (hb : 0 < B) (ha : ∀ C, |a C| ≤ 1)
    (he : M^8 * (2 * B * e) ≤ (u*z)^2) :
    M * G.norm₁ (G.average γ a) ≤ u*z := by
  have hm := G.pos
  have hsq := (G.norm₁_square (G.average_zero γ a)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (G.average_energy h hw hB hb ha) (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg M)) ?_
  linarith
end
end Erdos1087.Walk
end

-- Erdos1087.WalkMoment
noncomputable section
open Finset
namespace Erdos1087.Walk
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d M : ℝ} (G : Walk V d M)
def moment (γ : Finset V → ℝ) (k : ℕ) :=
  ∑ C, γ C * G.dot (G.center C) (G.move k (G.center C))
lemma dot_one (f : V → ℝ) :
    G.dot f (G.move 1 f) = ∑ x, ∑ y, G.joint x y * (f x * f y) := by
  have h : G.move 1 f = G.step f := rfl
  rw [h,dot]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,G.step_mul,mul_sum]
  exact sum_congr rfl fun y _ => by ring
lemma dot_center (C : Finset V) :
    G.dot (G.center C) (G.move 1 (G.center C)) =
      box G.joint C C - (∑ x ∈ C, G.π x)^2 := by
  let a := ∑ x ∈ C, G.π x
  have hx : (∑ x, ∑ y, G.joint x y * bit C x) = a := by
    simp only [← sum_mul]
    exact sum_bit C G.π
  have hy : (∑ x, ∑ y, G.joint x y * bit C y) = a := by
    rw [sum_comm]
    simp only [← sum_mul, G.col,sum_bit,a]
  have hxy : (∑ x, ∑ y, G.joint x y * bit C y * bit C x) = box G.joint C C := by
    simp only [← sum_mul,sum_bit,box]
  have ht : (∑ x, ∑ y, G.joint x y) = 1 := G.total
  rw [G.dot_one]
  calc
    _ = ∑ x, ∑ y, (G.joint x y * bit C y * bit C x - (G.joint x y * bit C x) * a -
        (G.joint x y * bit C y) * a + G.joint x y * a ^ 2) :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold center a; ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul]
      simp only [← sum_mul] at hx hy hxy
      rw [hxy,hx,hy,ht]
      unfold a
      ring
lemma moment_one (γ : Finset V → ℝ) : G.moment γ 1 =
    ∑ C, γ C * (box G.joint C C - (∑ x ∈ C, G.π x)^2) := by
  simp only [moment,G.dot_center]
lemma moment_double {γ : Finset V → ℝ} (hw : ∀ C, 0 ≤ γ C) {B : ℝ}
    (hB : ∑ C, γ C ≤ B) (k : ℕ) :
    G.moment γ k ^ 2 ≤ B * G.moment γ (2*k) := by
  have hcs := weighted_cauchy (univ ×ˢ univ : Finset (Finset V × V))
    (fun q => γ q.1 * G.π q.2) (fun q => G.center q.1 q.2)
    (fun q => G.move k (G.center q.1) q.2)
    (fun q _ => mul_nonneg (hw q.1) (G.π_nonneg q.2))
  simp only [sum_product, mul_assoc, ← mul_sum] at hcs
  have h1 : (∑ C, γ C * (∑ x, G.π x * G.center C x ^ 2)) ≤ B := by
    refine le_trans (sum_le_sum ?_) hB
    intro C _
    apply mul_le_of_le_one_right (hw C)
    refine le_trans (sum_le_sum ?_) G.π_sum.le
    intro x _
    apply mul_le_of_le_one_right (G.π_nonneg x)
    simpa only [sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (G.center_bound C x) 2
  have h2 : (0:ℝ) ≤ ∑ C, γ C * (∑ x, G.π x * G.move k (G.center C) x ^ 2) :=
    sum_nonneg fun C _ => mul_nonneg (hw C)
      (sum_nonneg fun x _ => mul_nonneg (G.π_nonneg x) (sq_nonneg _))
  have h := hcs.trans (mul_le_mul_of_nonneg_right h1 h2)
  simp only [moment,G.double]
  exact h
lemma moment_growth {γ : Finset V → ℝ} (hw : ∀ C, 0 ≤ γ C) {B : ℝ}
    (hB : ∑ C, γ C ≤ B) (hb : 0 < B) {r : ℝ} (hr : 0 < r)
    (h : B * r ≤ |G.moment γ 1|) (j : ℕ) :
    B * r^(2^j : ℕ) ≤ |G.moment γ (2^j)| := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hh := pow_le_pow_left₀ (by positivity) ih 2
    rw [sq_abs] at hh
    rw [pow_succ',mul_comm 2,pow_mul]
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,← sq,← mul_pow]
    have h' := hh.trans (G.moment_double hw hB (2^j))
    rw [mul_comm (2^j : ℕ) 2]
    exact h'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le)
lemma moment_rows (γ : Finset V → ℝ) (k : ℕ) :
    G.moment γ k = ∑ x, G.π x * G.move k (G.average γ (fun C => G.center C x)) x := by
  unfold moment dot average
  simp only [G.move_linear,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun C _ => by ring
theorem mixing_bound [Nonempty V] {γ : Finset V → ℝ} {B u z e : ℝ}
    (hB : ∑ C, γ C ≤ B) (hw : ∀ C, 0 ≤ γ C)
    (hb : 0 < B) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    (ht : G.Tests γ e) (ht' : M^8 * (2 * B * e) ≤ (u*z)^2)
    {k : ℕ} (hk : z ^ ((1+d/2)^k) < 1 / (Fintype.card V : ℝ)) :
    |G.moment γ k| ≤ (k+1 : ℝ) * u := by
  rw [G.moment_rows]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, G.π x * ((k+1 : ℝ)*u) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul,abs_of_nonneg (G.π_nonneg x)]
      exact mul_le_mul_of_nonneg_left (G.uniform_after hb hu hz hz' he hk
        (G.average_bound hw hB (fun C => G.center_bound C x))
        (G.average_small hu hz ht hw hB hb (fun C => G.center_bound C x) ht') x) (G.π_nonneg x)
    _ = _ := by rw [← sum_mul,G.π_sum,one_mul]
theorem transfer [Nonempty V] {γ : Finset V → ℝ} {B u z e ε : ℝ}
    (hB : ∑ C, γ C ≤ B) (hw : ∀ C, 0 ≤ γ C)
    (hb : 0 < B) (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 1)
    (he : 4*M^2*B * z^(d/2) < u)
    (ht : G.Tests γ e) (ht' : M^8 * (2 * B * e) ≤ (u*z)^2)
    {j : ℕ} (hk : z ^ ((1+d/2)^(2^j : ℕ)) < 1 / (Fintype.card V : ℝ))
    (hε : 0 < ε) (hu' : (((2^j:ℕ) : ℝ) + 1)*u < B * (ε / B)^(2^j : ℕ)) :
    |∑ C, γ C * (box G.joint C C - (∑ x ∈ C, G.π x)^2)| < ε := by
  rw [← G.moment_one]
  by_contra! h
  have h1 : B * (ε/B) ≤ |G.moment γ 1| := by rw [mul_div_cancel₀ _ hb.ne']; exact h
  have h2 := G.moment_growth hw hB hb (by positivity) h1 j
  exact not_lt.mpr (h2.trans (G.mixing_bound hB hw hb hu hz hz' he ht ht' hk)) hu'
end
end Erdos1087.Walk
end

-- Erdos1087.WalkRate
noncomputable section
open Filter Finset
open scoped Topology
namespace Erdos1087
noncomputable section
lemma tendsto_power_decay {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
theorem eventual_walk_transfer {d B ω ε : ℝ} (M K : ℝ)
    (hd : 0 < d) (hB : 0 < B) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : Walk V d M) (γ : Finset V → ℝ), Fintype.card V = n →
        (∀ C, 0 ≤ γ C) → (∑ C, γ C) ≤ B →
        G.Tests γ (K * (n : ℝ) ^ (-ω)) →
        |∑ C, γ C * (box G.joint C C - (∑ x ∈ C, G.π x)^2)| < ε := by
  let r := ω / 4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/r) (show 1 < 1+d/2 by linarith)
  let k : ℕ := 2^j
  have hk : 1 < r * (1+d/2)^k := by
    rw [mul_comm, ← div_lt_iff₀ hr]
    exact hj.trans_le (pow_le_pow_right₀ (by linarith) Nat.lt_two_pow_self.le)
  let c := B * (ε / B)^k
  let u := c / ((k:ℝ)+1) / 2
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < u := by unfold u; positivity
  have hu' : ((k : ℝ) + 1)*u < c := by
    unfold u
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
    linarith
  let z := fun n : ℕ => (n:ℝ) ^ (-r)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_power_decay hr
  have h₁ : ∀ᶠ n in atTop, 4*M^2*B * (z n)^(d/2) < u := by
    have hh := (tendsto_power_decay (show 0 < r * (d/2) by positivity)).const_mul (4*M^2*B)
    rw [mul_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hu)] with n hn
    change 4*M^2*B * (n:ℝ)^(-(r * (d/2))) < u at hn
    rwa [← neg_mul, Real.rpow_mul (Nat.cast_nonneg _)] at hn
  have h₂ : ∀ᶠ n in atTop, M^8*(2*B*K)*(z n)^2 < u^2 := by
    have hh := (hz.pow 2).const_mul (M^8*(2*B*K))
    norm_num at hh
    exact hh.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h₁,h₂,eventually_gt_atTop 1] with n h1 h2 hn
  intro V iV iD iN G γ hcard hw hmass htest
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := zero_lt_one.trans hn1
  have hz0 : 0 < z n := by unfold z; positivity
  have hz1 : z n ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hn1.le
    (show -r ≤ 0 by linarith)).trans (Real.rpow_zero _).le
  have h3 : M^8 * (2 * B * (K * (n:ℝ)^(-ω))) ≤ (u * z n)^2 := by
    have heq : (n:ℝ)^(-ω) = z n ^ 4 := by
      unfold z
      rw [← Real.rpow_mul_natCast hn'.le]
      congr 1
      unfold r
      push_cast
      ring
    rw [heq]
    linarith [mul_le_mul_of_nonneg_right h2.le (sq_nonneg (z n))]
  have h4 : z n ^ ((1+d/2)^k) < 1 / (Fintype.card V : ℝ) := by
    unfold z
    rw [← Real.rpow_mul hn'.le, hcard,one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  exact G.transfer hmass hw hB hu hz0 hz1 h1 htest h3 (j := j) h4 hε hu'
end
end Erdos1087
end

-- Erdos1087.Classical
noncomputable section
open Filter Asymptotics
open scoped EuclideanGeometry
namespace Erdos1087
open scoped Finset
section MetricDefs
variable {X : Type*} [MetricSpace X]
noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2
noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)
end MetricDefs
def HasRepeatedDistance (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  distinctDistances S < S.card.choose 2
open scoped Classical in
noncomputable def degenerateCount (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((P.powersetCard 4).filter HasRepeatedDistance).card
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ degenerateCount P = m}
theorem degenerateCount_le (P : Finset (EuclideanSpace ℝ (Fin 2))) : degenerateCount P ≤ P.card.choose 4 := by
  classical
  unfold degenerateCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 4 P).le
theorem degenerateCount_le_f (P : Finset (EuclideanSpace ℝ (Fin 2))) : degenerateCount P ≤ f P.card := by
  refine le_csSup ⟨P.card.choose 4, ?_⟩ ⟨P, rfl, rfl⟩
  rintro m ⟨Q, hQ, rfl⟩
  exact hQ ▸ degenerateCount_le Q
section Upper
open Finset
lemma quad_count_cauchy {α : Type*} {s : Finset α} {f : α → ℕ} :
    (∑ i ∈ s, f i)^2 ≤ #s * ∑ i ∈ s, (f i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f)
lemma card_filter_product {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    #((X ×ˢ Y).filter fun p => R p.1 p.2) = ∑ x ∈ X, #(Y.filter fun y => R x y) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]
lemma kst {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] (K : ℕ)
    (hK : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → #(X.filter fun x => R x y ∧ R x y') ≤ K) :
    #((X ×ˢ Y).filter fun p => R p.1 p.2) ^ 2 ≤
      X.card * (#((X ×ˢ Y).filter fun p => R p.1 p.2) + K * #Y ^ 2) := by
  set N := #((X ×ˢ Y).filter fun p => R p.1 p.2) with hN
  have hN' : N = ∑ x ∈ X, #(Y.filter fun y => R x y) := card_filter_product X Y R
  have hsq : ∀ x ∈ X, #(Y.filter fun y => R x y) ^ 2 =
      #(Y.filter fun y => R x y) + #(Y.offDiag.filter fun q => R x q.1 ∧ R x q.2) := by
    intro x _
    have he : Y.offDiag.filter (fun q => R x q.1 ∧ R x q.2) =
        (Y.filter fun y => R x y).offDiag := by
      ext q; simp only [mem_filter, mem_offDiag]; tauto
    rw [he, offDiag_card]
    have : #(Y.filter fun y => R x y) ≤ #(Y.filter fun y => R x y) * #(Y.filter fun y => R x y) :=
      Nat.le_mul_self _
    rw [sq]; omega
  have hswap : ∑ x ∈ X, #(Y.offDiag.filter fun q => R x q.1 ∧ R x q.2) =
      ∑ q ∈ Y.offDiag, #(X.filter fun x => R x q.1 ∧ R x q.2) := by
    simp only [card_filter]
    exact sum_comm
  have hoff : ∑ q ∈ Y.offDiag, #(X.filter fun x => R x q.1 ∧ R x q.2) ≤ K * #Y ^ 2 := by
    calc _ ≤ ∑ _q ∈ Y.offDiag, K := by
          apply sum_le_sum
          intro q hq
          rw [mem_offDiag] at hq
          exact hK q.1 hq.1 q.2 hq.2.1 hq.2.2
      _ = #Y.offDiag * K := by rw [sum_const, smul_eq_mul]
      _ ≤ #Y ^ 2 * K := by
          gcongr
          rw [offDiag_card, sq]; omega
      _ = K * #Y ^ 2 := mul_comm _ _
  calc N ^ 2 = (∑ x ∈ X, #(Y.filter fun y => R x y)) ^ 2 := by rw [hN']
    _ ≤ #X * ∑ x ∈ X, #(Y.filter fun y => R x y) ^ 2 := quad_count_cauchy
    _ = #X * (N + ∑ q ∈ Y.offDiag, #(X.filter fun x => R x q.1 ∧ R x q.2)) := by
        rw [sum_congr rfl hsq, sum_add_distrib, ← hN', hswap]
    _ ≤ #X * (N + K * #Y ^ 2) := by gcongr
lemma card_le_two_of_two_circles (s : Finset (EuclideanSpace ℝ (Fin 2))) {c₁ c₂ : (EuclideanSpace ℝ (Fin 2))} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ)
    (hs : ∀ p ∈ s, dist p c₁ = r₁ ∧ dist p c₂ = r₂) : #s ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := (Finset.two_lt_card (s := s)).1 (by omega)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hab (hs a ha).1 (hs b hb).1 (hs c hc').1 (hs a ha).2 (hs b hb).2 (hs c hc').2 with h | h
  · exact hac h.symm
  · exact hbc h.symm
lemma unit_distance_sq (P : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    #((P ×ˢ P).filter fun q => dist q.1 q.2 = r) ^ 2 ≤ 3 * #P ^ 3 := by
  have h := kst P P (fun c d => dist c d = r) 2 (by
    intro d _ d' _ hdd'
    apply card_le_two_of_two_circles _ hdd' r r
    intro p hp
    simp only [mem_filter] at hp
    exact hp.2)
  have hle : #((P ×ˢ P).filter fun q => dist q.1 q.2 = r) ≤ #P * #P :=
    (card_filter_le _ _).trans (by rw [card_product])
  set N := #((P ×ˢ P).filter fun q => dist q.1 q.2 = r)
  calc N ^ 2 ≤ #P * (N + 2 * #P ^ 2) := h
    _ ≤ #P * (#P * #P + 2 * #P ^ 2) := by gcongr
    _ = 3 * #P ^ 3 := by ring
noncomputable def isoTriples (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 2))) :=
  ((P ×ˢ P) ×ˢ P).filter fun q => q.1.1 ≠ q.1.2 ∧ dist q.2 q.1.1 = dist q.2 q.1.2
lemma isoTriples_sq (P : Finset (EuclideanSpace ℝ (Fin 2))) : #(isoTriples P) ^ 2 ≤ 2 * #P ^ 5 := by
  have h := kst (P ×ˢ P) P (fun bc a => bc.1 ≠ bc.2 ∧ dist a bc.1 = dist a bc.2) #P (by
    intro a _ a' _ haa'
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
      exact hq.1.1
    · intro q hq q' hq' hqq
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq hq'
      obtain ⟨b, c⟩ := q
      obtain ⟨b', c'⟩ := q'
      simp only at hqq hq hq'
      subst hqq
      by_contra hne
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
          finrank_euclideanSpace_fin haa' hq.2.1.1 (r₁ := dist b a) (r₂ := dist b a') (p := c') rfl
          (by rw [dist_comm c a, ← hq.2.1.2, dist_comm])
          (by rw [dist_comm c' a, ← hq'.2.1.2, dist_comm])
          rfl (by rw [dist_comm c a', ← hq.2.2.2, dist_comm])
          (by rw [dist_comm c' a', ← hq'.2.2.2, dist_comm]) with h | h
      · exact hq'.2.1.1 h.symm
      · exact hcc h.symm)
  have hle : #(isoTriples P) ≤ #P * #P * #P :=
    (card_filter_le _ _).trans (by rw [card_product, card_product])
  have heq : isoTriples P =
      ((P ×ˢ P) ×ˢ P).filter fun p => p.1.1 ≠ p.1.2 ∧ dist p.2 p.1.1 = dist p.2 p.1.2 := rfl
  rw [← heq, card_product] at h
  set T := #(isoTriples P)
  calc T ^ 2 ≤ #P * #P * (T + #P * #P ^ 2) := h
    _ ≤ #P * #P * (#P * #P * #P + #P * #P ^ 2) := by gcongr
    _ = 2 * #P ^ 5 := by ring
noncomputable def eqPairs (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) × ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2
lemma eqPairs_sq (P : Finset (EuclideanSpace ℝ (Fin 2))) : #(eqPairs P) ^ 2 ≤ 3 * #P ^ 7 := by
  have h1 : #(eqPairs P) = ∑ x ∈ P ×ˢ P, #((P ×ˢ P).filter fun y => dist y.1 y.2 = dist x.1 x.2) := by
    rw [eqPairs, card_filter_product (P ×ˢ P) (P ×ˢ P)
      (fun x y => dist x.1 x.2 = dist y.1 y.2)]
    refine sum_congr rfl fun x _ => ?_
    congr 1; ext y; simp [eq_comm]
  rw [h1]
  calc _ ≤ #(P ×ˢ P) * ∑ x ∈ P ×ˢ P,
        #((P ×ˢ P).filter fun y => dist y.1 y.2 = dist x.1 x.2) ^ 2 := quad_count_cauchy
    _ ≤ #(P ×ˢ P) * ∑ _x ∈ P ×ˢ P, 3 * #P ^ 3 := by
        gcongr with x _
        exact unit_distance_sq P _
    _ = 3 * #P ^ 7 := by rw [sum_const, smul_eq_mul, card_product]; ring
noncomputable def isoQuads (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ((((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 2))) :=
  isoTriples P ×ˢ P
lemma isoQuads_sq (P : Finset (EuclideanSpace ℝ (Fin 2))) : #(isoQuads P) ^ 2 ≤ 2 * #P ^ 7 := by
  rw [isoQuads, card_product, mul_pow]
  calc _ ≤ 2 * #P ^ 5 * #P ^ 2 := by gcongr; exact isoTriples_sq P
    _ = _ := by ring
lemma card_five_le {α : Type*} [DecidableEq α] (a b c d e : α) : #({a, b, c, d, e} : Finset α) ≤ 5 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp
lemma distanceSet_four_subset (p q r s : (EuclideanSpace ℝ (Fin 2))) :
    distanceSet ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
      {dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} := by
  intro t ht
  simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton] at ht
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := ht
  simp only at hx hy hxy ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [dist_comm] <;> exact absurd rfl hxy
lemma six_le_distinctDistances (p q r s : (EuclideanSpace ℝ (Fin 2)))
    (h : ({dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} : Finset ℝ).card = 6)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    6 ≤ distinctDistances ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  rw [← h, distinctDistances]
  apply card_le_card
  intro t ht
  simp only [distanceSet, mem_image, mem_offDiag, mem_insert, mem_singleton]
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(p, q), by simp [hpq]⟩
  · exact ⟨(p, r), by simp [hpr]⟩
  · exact ⟨(p, s), by simp [hps]⟩
  · exact ⟨(q, r), by simp [hqr]⟩
  · exact ⟨(q, s), by simp [hqs]⟩
  · exact ⟨(r, s), by simp [hrs]⟩
open scoped Classical in
lemma degenerate_subset (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P.powersetCard 4).filter HasRepeatedDistance ⊆
      (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (EuclideanSpace ℝ (Fin 2)))) ∪
      (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
  intro S hS
  simp only [mem_filter, mem_powersetCard] at hS
  obtain ⟨⟨hSP, hS4⟩, hrep⟩ := hS
  obtain ⟨p, t1, hpt, rfl, ht1⟩ := card_eq_succ.1 hS4
  obtain ⟨q, t2, hqt, rfl, ht2⟩ := card_eq_succ.1 ht1
  obtain ⟨r, t3, hrt, rfl, ht3⟩ := card_eq_succ.1 ht2
  obtain ⟨s, rfl⟩ := card_eq_one.1 ht3
  simp only [mem_insert, mem_singleton, not_or] at hpt hqt hrt
  obtain ⟨hpq, hpr, hps⟩ := hpt
  obtain ⟨hqr, hqs⟩ := hqt
  have hrs := hrt
  have hP : p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ s ∈ P := by
    refine ⟨hSP ?_, hSP ?_, hSP ?_, hSP ?_⟩ <;> simp
  obtain ⟨hp, hq, hr, hs⟩ := hP
  have caseA : ∀ x y z w : (EuclideanSpace ℝ (Fin 2)), x ∈ P → y ∈ P → z ∈ P → w ∈ P → dist x y = dist z w →
      ({x, y, z, w} : Finset (EuclideanSpace ℝ (Fin 2))) = {p, q, r, s} →
      ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))) ∈
        (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (EuclideanSpace ℝ (Fin 2)))) ∪
        (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
    intro x y z w hx hy hz hw hd he
    refine mem_union_left _ (mem_image.2 ⟨((x, y), (z, w)), ?_, he⟩)
    simp [eqPairs, hx, hy, hz, hw, hd]
  have caseB : ∀ a b c e : (EuclideanSpace ℝ (Fin 2)), a ∈ P → b ∈ P → c ∈ P → e ∈ P → b ≠ c → dist a b = dist a c →
      ({a, b, c, e} : Finset (EuclideanSpace ℝ (Fin 2))) = {p, q, r, s} →
      ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))) ∈
        (eqPairs P).image (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (EuclideanSpace ℝ (Fin 2)))) ∪
        (isoQuads P).image (fun q => ({q.1.2, q.1.1.1, q.1.1.2, q.2} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
    intro a b c e ha hb hc he hbc hd hS
    refine mem_union_right _ (mem_image.2 ⟨(((b, c), a), e), ?_, hS⟩)
    simp [isoQuads, isoTriples, ha, hb, hc, he, hbc, hd]
  by_contra hG
  have n1 : dist p q ≠ dist p r := fun h =>
    hG (caseB p q r s hp hq hr hs hqr h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n2 : dist p q ≠ dist p s := fun h =>
    hG (caseB p q s r hp hq hs hr hqs h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n3 : dist p q ≠ dist q r := fun h =>
    hG (caseB q p r s hq hp hr hs hpr (by rw [dist_comm]; exact h) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n4 : dist p q ≠ dist q s := fun h =>
    hG (caseB q p s r hq hp hs hr hps (by rw [dist_comm]; exact h) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n5 : dist p q ≠ dist r s := fun h =>
    hG (caseA p q r s hp hq hr hs h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n6 : dist p r ≠ dist p s := fun h =>
    hG (caseB p r s q hp hr hs hq hrs h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n7 : dist p r ≠ dist q r := fun h =>
    hG (caseB r p q s hr hp hq hs hpq (by rw [dist_comm, h, dist_comm]) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n8 : dist p r ≠ dist q s := fun h =>
    hG (caseA p r q s hp hr hq hs h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n9 : dist p r ≠ dist r s := fun h =>
    hG (caseB r p s q hr hp hs hq hps (by rw [dist_comm]; exact h) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n10 : dist p s ≠ dist q r := fun h =>
    hG (caseA p s q r hp hs hq hr h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n11 : dist p s ≠ dist q s := fun h =>
    hG (caseB s p q r hs hp hq hr hpq (by rw [dist_comm, h, dist_comm]) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n12 : dist p s ≠ dist r s := fun h =>
    hG (caseB s p r q hs hp hr hq hpr (by rw [dist_comm, h, dist_comm]) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n13 : dist q r ≠ dist q s := fun h =>
    hG (caseB q r s p hq hr hs hp hrs h (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n14 : dist q r ≠ dist r s := fun h =>
    hG (caseB r q s p hr hq hs hp hqs (by rw [dist_comm]; exact h) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have n15 : dist q s ≠ dist r s := fun h =>
    hG (caseB s q r p hs hq hr hp hqr (by rw [dist_comm, h, dist_comm]) (by (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (constructor <;> rintro (h|h|h|h) <;> simp [h]))))
  have h6 : ({dist p q, dist p r, dist p s, dist q r, dist q s, dist r s} : Finset ℝ).card = 6 := by
    rw [card_insert_of_notMem (by simp [n1, n2, n3, n4, n5]),
      card_insert_of_notMem (by simp [n6, n7, n8, n9]),
      card_insert_of_notMem (by simp [n10, n11, n12]),
      card_insert_of_notMem (by simp [n13, n14]),
      card_insert_of_notMem (by simp [n15]), card_singleton]
  have := six_le_distinctDistances p q r s h6 hpq hpr hps hqr hqs hrs
  rw [HasRepeatedDistance, hS4] at hrep
  have h42 : Nat.choose 4 2 = 6 := by decide
  omega
open scoped Classical in
theorem degenerateCount_sq_le (P : Finset (EuclideanSpace ℝ (Fin 2))) : degenerateCount P ^ 2 ≤ 10 * #P ^ 7 := by
  classical
  have h : degenerateCount P ≤ #(eqPairs P) + #(isoQuads P) := by
    unfold degenerateCount
    refine (card_le_card (by convert degenerate_subset P)).trans ((card_union_le _ _).trans ?_)
    gcongr <;> exact card_image_le
  have hA := eqPairs_sq P
  have hB := isoQuads_sq P
  calc degenerateCount P ^ 2 ≤ (#(eqPairs P) + #(isoQuads P)) ^ 2 := by gcongr
    _ ≤ 2 * (#(eqPairs P) ^ 2 + #(isoQuads P) ^ 2) := by
        nlinarith [sq_nonneg ((#(eqPairs P) : ℤ) - #(isoQuads P))]
    _ ≤ 10 * #P ^ 7 := by omega
theorem upper_main (n : ℕ) : f n ^ 2 ≤ 10 * n ^ 7 := by
  have : f n ≤ Nat.sqrt (10 * n ^ 7) := by
    apply csSup_le'
    rintro m ⟨P, hP, rfl⟩
    rw [Nat.le_sqrt']
    exact hP ▸ degenerateCount_sq_le P
  exact Nat.le_sqrt'.1 this
end Upper
section Lower
open Finset
noncomputable def pt (z : ℤ × ℤ) : (EuclideanSpace ℝ (Fin 2)) := !₂[(z.1 : ℝ), (z.2 : ℝ)]
lemma pt_injective : Function.Injective pt := by
  intro z w h
  have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h
  have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) h
  simp [pt] at h0 h1
  exact Prod.ext h0 h1
lemma dist_pt (z w : ℤ × ℤ) :
    dist (pt z) (pt w) = Real.sqrt (((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]
lemma sum_inv_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Icc 2 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
lemma sum_inv_sq_le' (N : ℕ) : ∑ m ∈ Icc 2 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases Nat.lt_or_ge N 2 with h | h
  · rw [Finset.Icc_eq_empty (by omega)]; norm_num
  · have := sum_inv_sq_le N h
    have : (0:ℝ) ≤ 1 / N := by positivity
    linarith
def Cop (R : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 R ×ˢ Icc 1 R).filter (fun ab => Nat.Coprime ab.1 ab.2)
lemma card_Cop (R : ℕ) : (R : ℝ) ^ 2 ≤ 4 * (Cop R).card := by
  set S := Icc 1 R ×ˢ Icc 1 R with hS
  have hScard : S.card = R ^ 2 := by simp [hS, sq]
  let NC := (Icc 2 R).biUnion (fun m => S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2))
  have hsub : S ⊆ Cop R ∪ NC := by
    intro ab hab
    by_cases hc : Nat.Coprime ab.1 ab.2
    · exact mem_union_left _ (mem_filter.2 ⟨hab, hc⟩)
    · refine mem_union_right _ ?_
      have hab' := hab
      simp only [hS, mem_product, mem_Icc] at hab'
      simp only [NC, mem_biUnion, mem_filter, mem_Icc]
      refine ⟨Nat.gcd ab.1 ab.2, ⟨?_, ?_⟩, hab, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
      · by_contra hlt
        have h0 : Nat.gcd ab.1 ab.2 ≠ 0 := by
          intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
        exact hc (by unfold Nat.Coprime; omega)
      · exact (Nat.gcd_le_left _ (by omega)).trans hab'.1.2
  have hNC : 4 * (NC.card : ℝ) ≤ 3 * (R : ℝ) ^ 2 := by
    have h1 : NC.card ≤ ∑ m ∈ Icc 2 R, (S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card :=
      card_biUnion_le
    have h2 : ∀ m ∈ Icc 2 R, ((S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℝ)
        ≤ (R : ℝ) ^ 2 * (1 / (m : ℝ) ^ 2) := by
      intro m hm
      have hm2 : 2 ≤ m := (mem_Icc.1 hm).1
      have hsub : S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2) ⊆
          ((Icc 1 (R / m)) ×ˢ (Icc 1 (R / m))).image (fun xy => (m * xy.1, m * xy.2)) := by
        intro ab hab
        simp only [hS, mem_filter, mem_product, mem_Icc] at hab
        obtain ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hab
        simp only [mem_image, mem_product, mem_Icc, Prod.exists]
        refine ⟨x, y, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rcases Nat.eq_zero_or_pos x with h | h
          · subst h; simp at hx; omega
          · exact h
        · apply (Nat.le_div_iff_mul_le (by omega)).2; rw [mul_comm]; omega
        · rcases Nat.eq_zero_or_pos y with h | h
          · subst h; simp at hy; omega
          · exact h
        · apply (Nat.le_div_iff_mul_le (by omega)).2; rw [mul_comm]; omega
        · ext <;> simp [hx, hy]
      have hc := (card_le_card hsub).trans card_image_le
      simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
      have hq : ((R / m : ℕ) : ℝ) ≤ (R : ℝ) / m := Nat.cast_div_le
      have hc' : ((S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℝ) ≤
          ((R / m : ℕ) : ℝ) * ((R / m : ℕ) : ℝ) := by exact_mod_cast hc
      have h0 : (0:ℝ) ≤ ((R / m : ℕ) : ℝ) := by positivity
      calc _ ≤ ((R / m : ℕ) : ℝ) * ((R / m : ℕ) : ℝ) := hc'
        _ ≤ ((R : ℝ) / m) * ((R : ℝ) / m) := mul_le_mul hq hq h0 (by positivity)
        _ = _ := by ring
    have h3 : (NC.card : ℝ) ≤ (R : ℝ) ^ 2 * ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [mul_sum]
      calc (NC.card : ℝ) ≤ ((∑ m ∈ Icc 2 R,
            (S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℕ) : ℝ) := by exact_mod_cast h1
        _ = ∑ m ∈ Icc 2 R, ((S.filter (fun ab => m ∣ ab.1 ∧ m ∣ ab.2)).card : ℝ) := by
            push_cast; rfl
        _ ≤ _ := sum_le_sum h2
    have := sum_inv_sq_le' R
    nlinarith [sq_nonneg (R : ℝ)]
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have : (R ^ 2 : ℕ) ≤ (Cop R).card + NC.card := hScard ▸ hcard
  have : (R : ℝ) ^ 2 ≤ (Cop R).card + NC.card := by exact_mod_cast this
  linarith
def Trip (X : ℕ) : Finset (Σ _ : ℕ, (ℕ × ℕ) × ℕ) :=
  (Icc 1 X).sigma fun d => Cop (X / d) ×ˢ Icc 1 d
lemma card_Trip (X : ℕ) : (X : ℝ) ^ 2 * (harmonic X : ℝ) ≤ 16 * (Trip X).card := by
  have hc : (Trip X).card = ∑ d ∈ Icc 1 X, (Cop (X / d)).card * d := by
    simp [Trip, card_sigma, card_product]
  rw [hc, harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mem_Icc] at hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  have hq1 : 1 ≤ X / d := (Nat.one_le_div_iff (by omega)).2 hd.2
  have hlt := Nat.lt_mul_div_succ X (show 0 < d by omega)
  have h2 : X ≤ 2 * (d * (X / d)) := by nlinarith
  have h2' : (X : ℝ) ≤ 2 * (d * ((X / d : ℕ) : ℝ)) := by exact_mod_cast h2
  have hC := card_Cop (X / d)
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hsq : (X : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 * ((X / d : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ hd0]
  nlinarith
def Apex (X : ℕ) : Finset (ℤ × ℤ) := Ico (2 * (X : ℤ)) (4 * X) ×ˢ Ico (2 * (X : ℤ)) (4 * X)
def Es (X : ℕ) : Finset (ℤ × ℤ) := Ico (6 * (X : ℤ)) (7 * X) ×ˢ Ico 0 (6 * (X : ℤ))
noncomputable def Grid (X : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := (Ico 0 (7 * (X : ℤ)) ×ˢ Ico 0 (6 * (X : ℤ))).image pt
lemma card_Grid (X : ℕ) : (Grid X).card = 42 * X ^ 2 := by
  rw [Grid, card_image_of_injective _ pt_injective, card_product, Int.card_Ico, Int.card_Ico]
  simp only [sub_zero]
  have h7 : (7 * (X : ℤ)).toNat = 7 * X := by omega
  have h6 : (6 * (X : ℤ)).toNat = 6 * X := by omega
  rw [h7, h6]; ring
def bpt (a : ℤ × ℤ) (t : Σ _ : ℕ, (ℕ × ℕ) × ℕ) : ℤ × ℤ :=
  (a.1 + t.1 * t.2.1.1 - t.2.2 * t.2.1.2, a.2 + t.1 * t.2.1.2 + t.2.2 * t.2.1.1)
def cpt (a : ℤ × ℤ) (t : Σ _ : ℕ, (ℕ × ℕ) × ℕ) : ℤ × ℤ :=
  (a.1 + t.1 * t.2.1.1 + t.2.2 * t.2.1.2, a.2 + t.1 * t.2.1.2 - t.2.2 * t.2.1.1)
noncomputable def Φ (p : (ℤ × ℤ) × (Σ _ : ℕ, (ℕ × ℕ) × ℕ) × (ℤ × ℤ)) : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) :=
  (pt p.1, pt (bpt p.1 p.2.1), pt (cpt p.1 p.2.1), pt p.2.2)
def Prm (X : ℕ) : Finset ((ℤ × ℤ) × (Σ _ : ℕ, (ℕ × ℕ) × ℕ) × (ℤ × ℤ)) :=
  Apex X ×ˢ Trip X ×ˢ Es X
lemma card_Prm (X : ℕ) : (Prm X).card = 4 * X ^ 2 * ((Trip X).card * (6 * X ^ 2)) := by
  rw [Prm, card_product, card_product, Apex, Es, card_product, card_product]
  simp only [Int.card_Ico, sub_zero]
  have h2 : (4 * (X : ℤ) - 2 * X).toNat = 2 * X := by omega
  have h7 : (7 * (X : ℤ) - 6 * X).toNat = X := by omega
  have h6 : (6 * (X : ℤ)).toNat = 6 * X := by omega
  rw [h2, h7, h6]; ring
lemma mem_Trip {X : ℕ} {t : Σ _ : ℕ, (ℕ × ℕ) × ℕ} (ht : t ∈ Trip X) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1.1 ∧ 1 ≤ t.2.1.2 ∧ 1 ≤ t.2.2 ∧ Nat.Coprime t.2.1.1 t.2.1.2 ∧
      t.1 * t.2.1.1 ≤ X ∧ t.1 * t.2.1.2 ≤ X ∧ t.2.2 * t.2.1.1 ≤ X ∧ t.2.2 * t.2.1.2 ≤ X := by
  obtain ⟨d, ⟨x, y⟩, k⟩ := t
  simp only [Trip, Cop, mem_sigma, mem_Icc, mem_product, mem_filter] at ht
  obtain ⟨⟨hd1, hdX⟩, ⟨⟨⟨hx1, hx⟩, hy1, hy⟩, hcop⟩, hk1, hk⟩ := ht
  have hdx : d * x ≤ X := by
    have := (Nat.le_div_iff_mul_le (by omega)).1 hx; linarith
  have hdy : d * y ≤ X := by
    have := (Nat.le_div_iff_mul_le (by omega)).1 hy; linarith
  refine ⟨hd1, hx1, hy1, hk1, hcop, hdx, hdy, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right x hk).trans hdx
  · exact (Nat.mul_le_mul_right y hk).trans hdy
lemma Φ_injOn (X : ℕ) : Set.InjOn Φ (Prm X) := by
  rintro ⟨a, ⟨d, ⟨x, y⟩, k⟩, e⟩ hp ⟨a', ⟨d', ⟨x', y'⟩, k'⟩, e'⟩ hp' h
  simp only [Prm, coe_product, Set.mem_prod, mem_coe] at hp hp'
  obtain ⟨hd1, hx1, hy1, hk1, hcop, -⟩ := mem_Trip hp.2.1
  obtain ⟨hd1', hx1', hy1', hk1', hcop', -⟩ := mem_Trip hp'.2.1
  simp only at hd1 hx1 hy1 hk1 hcop hd1' hx1' hy1' hk1' hcop'
  simp only [Φ, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, he⟩ := h
  have ha := pt_injective ha
  have hb := pt_injective hb
  have hc := pt_injective hc
  have he := pt_injective he
  subst ha he
  simp only [bpt, cpt, Prod.mk.injEq] at hb hc
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  have e1 : ((d * x : ℕ) : ℤ) = ((d' * x' : ℕ) : ℤ) := by push_cast; linarith
  have e2 : ((d * y : ℕ) : ℤ) = ((d' * y' : ℕ) : ℤ) := by push_cast; linarith
  have e3 : ((k * x : ℕ) : ℤ) = ((k' * x' : ℕ) : ℤ) := by push_cast; linarith
  have e1 : d * x = d' * x' := by exact_mod_cast e1
  have e2 : d * y = d' * y' := by exact_mod_cast e2
  have e3 : k * x = k' * x' := by exact_mod_cast e3
  have hdd : d = d' := by
    have g1 : Nat.gcd (d * x) (d * y) = d := by rw [Nat.gcd_mul_left, hcop, mul_one]
    have g2 : Nat.gcd (d' * x') (d' * y') = d' := by rw [Nat.gcd_mul_left, hcop', mul_one]
    rw [← g1, ← g2, e1, e2]
  subst hdd
  have hxx : x = x' := Nat.eq_of_mul_eq_mul_left (by omega) e1
  have hyy : y = y' := Nat.eq_of_mul_eq_mul_left (by omega) e2
  subst hxx hyy
  have hkk : k = k' := Nat.eq_of_mul_eq_mul_right (by omega) e3
  subst hkk
  rfl
lemma card_four_le {α : Type*} [DecidableEq α] (a b c d : α) : #({a, b, c, d} : Finset α) ≤ 4 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp
lemma hasRepeatedDistance_of_iso {a b c e : (EuclideanSpace ℝ (Fin 2))} (hd : dist a b = dist a c)
    (h4 : #({a, b, c, e} : Finset (EuclideanSpace ℝ (Fin 2))) = 4) : HasRepeatedDistance {a, b, c, e} := by
  rw [HasRepeatedDistance, h4]
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42]
  have hsub := distanceSet_four_subset a b c e
  rw [hd, Finset.insert_idem] at hsub
  have := (card_le_card hsub).trans (card_five_le _ _ _ _ _)
  rw [distinctDistances]
  omega
open scoped Classical in
lemma image_subset (X : ℕ) :
    ((Prm X).image Φ).image (fun w => ({w.1, w.2.1, w.2.2.1, w.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2)))) ⊆
      ((Grid X).powersetCard 4).filter HasRepeatedDistance := by
  intro S hS
  simp only [mem_image] at hS
  obtain ⟨w, ⟨⟨a, t, e⟩, hp, rfl⟩, rfl⟩ := hS
  simp only [Prm, mem_product] at hp
  obtain ⟨ha, ht, he⟩ := hp
  obtain ⟨hd1, hx1, hy1, hk1, -, hdx, hdy, hkx, hky⟩ := mem_Trip ht
  obtain ⟨d, ⟨x, y⟩, k⟩ := t
  simp only at hd1 hx1 hy1 hk1 hdx hdy hkx hky
  simp only [Apex, Es, mem_product, mem_Ico] at ha he
  have hdx' : ((d : ℤ) * x) ≤ X := by exact_mod_cast hdx
  have hdy' : ((d : ℤ) * y) ≤ X := by exact_mod_cast hdy
  have hkx' : ((k : ℤ) * x) ≤ X := by exact_mod_cast hkx
  have hky' : ((k : ℤ) * y) ≤ X := by exact_mod_cast hky
  have hdx1 : (1 : ℤ) ≤ (d : ℤ) * x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdy1 : (1 : ℤ) ≤ (d : ℤ) * y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hkx1 : (1 : ℤ) ≤ (k : ℤ) * x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hky1 : (1 : ℤ) ≤ (k : ℤ) * y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hab : a ≠ bpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.snd h; simp [bpt] at this; linarith
  have hac : a ≠ cpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [cpt] at this; linarith
  have hbc : bpt a ⟨d, (x, y), k⟩ ≠ cpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [bpt, cpt] at this; linarith
  have hea : e ≠ a := by intro h; rw [h] at he; linarith
  have heb : e ≠ bpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [bpt] at this; linarith
  have hec : e ≠ cpt a ⟨d, (x, y), k⟩ := by
    intro h; have := congrArg Prod.fst h; simp [cpt] at this; linarith
  simp only [Φ, mem_filter, mem_powersetCard]
  have h4 : #({pt a, pt (bpt a ⟨d, (x, y), k⟩), pt (cpt a ⟨d, (x, y), k⟩), pt e} : Finset (EuclideanSpace ℝ (Fin 2)))
      = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp [pt_injective.ne hab, pt_injective.ne hac, pt_injective.ne hea.symm,
      pt_injective.ne hbc, pt_injective.ne heb.symm, pt_injective.ne hec.symm]
  refine ⟨⟨?_, h4⟩, hasRepeatedDistance_of_iso ?_ h4⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [Grid, mem_image, mem_product, mem_Ico]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨a, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
    · refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> simp only [bpt] <;> linarith
    · refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> simp only [cpt] <;> linarith
    · exact ⟨e, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  · rw [dist_pt, dist_pt]
    congr 2
    simp only [bpt, cpt]
    ring
open scoped Classical in
lemma degenerateCount_Grid (X : ℕ) :
    24 * X ^ 4 * (Trip X).card ≤ 256 * degenerateCount (Grid X) := by
  set W := (Prm X).image Φ
  have hW : W.card = (Prm X).card := card_image_of_injOn (Φ_injOn X)
  have hfib := card_le_mul_card_image (f := fun w : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) =>
      ({w.1, w.2.1, w.2.2.1, w.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2)))) W 256 (by
    intro S hS
    obtain ⟨w0, -, rfl⟩ := mem_image.1 hS
    set S0 := ({w0.1, w0.2.1, w0.2.2.1, w0.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2)))
    have hsub : W.filter (fun w => ({w.1, w.2.1, w.2.2.1, w.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2))) = S0) ⊆
        S0 ×ˢ S0 ×ˢ S0 ×ˢ S0 := by
      intro w hw
      rw [mem_filter] at hw
      rw [← hw.2]
      simp
    have h4 : S0.card ≤ 4 := card_four_le _ _ _ _
    calc _ ≤ (S0 ×ˢ S0 ×ˢ S0 ×ˢ S0).card := card_le_card hsub
      _ = S0.card * (S0.card * (S0.card * S0.card)) := by simp [card_product]
      _ ≤ 4 * (4 * (4 * 4)) := by gcongr
      _ = 256 := by norm_num)
  have hdeg := card_le_card (image_subset X)
  unfold degenerateCount
  rw [hW, card_Prm] at hfib
  calc 24 * X ^ 4 * (Trip X).card = 4 * X ^ 2 * ((Trip X).card * (6 * X ^ 2)) := by ring
    _ ≤ 256 * _ := hfib
    _ ≤ 256 * _ := by gcongr
theorem lower_main (n : ℕ) (hn : 49 * 49 ≤ n) :
    (n : ℝ) ^ 3 * Real.log n ≤ 10 ^ 10 * (f n : ℝ) := by
  set X := Nat.sqrt n / 7 with hXdef
  have hs49 : 49 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have hX7 : 7 ≤ X := by omega
  have h1 : 42 * X ^ 2 ≤ n := by
    have := Nat.sqrt_le' n
    have : 7 * X ≤ Nat.sqrt n := by omega
    nlinarith
  have h2 : n ≤ 49 * (X + 1) ^ 2 := by
    have h3 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have h4 : Nat.sqrt n + 1 ≤ 7 * (X + 1) := by omega
    calc n ≤ (Nat.sqrt n + 1) ^ 2 := h3.le
      _ ≤ (7 * (X + 1)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = 49 * (X + 1) ^ 2 := by ring
  obtain ⟨P, hGP, hPn⟩ := Infinite.exists_superset_card_eq (Grid X) n (by rw [card_Grid]; exact h1)
  have hfP : degenerateCount (Grid X) ≤ f n := by
    refine le_trans ?_ (hPn ▸ degenerateCount_le_f P)
    classical
    unfold degenerateCount
    exact card_le_card (filter_subset_filter _ (powersetCard_mono hGP))
  have hcnt := degenerateCount_Grid X
  have hT := card_Trip X
  have hH := log_add_one_le_harmonic X
  set L := Real.log ((X + 1 : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X + 1 by omega))
  have hXr : (7 : ℝ) ≤ X := by exact_mod_cast hX7
  have hTr : (24 : ℝ) * X ^ 4 * (Trip X).card ≤ 256 * f n := by
    have : ((24 * X ^ 4 * (Trip X).card : ℕ) : ℝ) ≤ ((256 * f n : ℕ) : ℝ) := by
      exact_mod_cast hcnt.trans (Nat.mul_le_mul_left _ hfP)
    push_cast at this; exact this
  have hXL : (X : ℝ) ^ 6 * L ≤ 4096 / 24 * f n := by
    have h16 : (X : ℝ) ^ 2 * L ≤ 16 * (Trip X).card :=
      le_trans (mul_le_mul_of_nonneg_left hH (by positivity)) hT
    have hX4 : (0 : ℝ) ≤ X ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left h16 hX4
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (n : ℝ) ≤ 49 * ((X : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have hlog : Real.log n ≤ 4 * L := by
    have hX1 : (49 : ℝ) ≤ ((X : ℝ) + 1) ^ 2 := by nlinarith
    have : (n : ℝ) ≤ (((X + 1 : ℕ) : ℝ)) ^ 4 := by
      push_cast; nlinarith
    calc Real.log n ≤ Real.log ((((X + 1 : ℕ) : ℝ)) ^ 4) := Real.log_le_log hn0 this
      _ = 4 * L := by rw [Real.log_pow, hL]; push_cast; ring
  have hn3 : (n : ℝ) ^ 3 ≤ 49 ^ 3 * 64 * (X : ℝ) ^ 6 := by
    have hX2 : (X : ℝ) + 1 ≤ 2 * X := by linarith
    calc (n : ℝ) ^ 3 ≤ (49 * ((X : ℝ) + 1) ^ 2) ^ 3 := by gcongr
      _ ≤ (49 * (2 * (X : ℝ)) ^ 2) ^ 3 := by gcongr
      _ = 49 ^ 3 * 64 * (X : ℝ) ^ 6 := by ring
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc (n : ℝ) ^ 3 * Real.log n ≤ (49 ^ 3 * 64 * (X : ℝ) ^ 6) * (4 * L) :=
        mul_le_mul hn3 hlog hlog0 (by positivity)
    _ = 49 ^ 3 * 256 * ((X : ℝ) ^ 6 * L) := by ring
    _ ≤ 49 ^ 3 * 256 * (4096 / 24 * f n) := by gcongr
    _ ≤ 10 ^ 10 * (f n : ℝ) := by
        have : (0 : ℝ) ≤ f n := by positivity
        nlinarith
end Lower
theorem erdos_1087.variants.lower :
    (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.log n) =O[atTop] fun n : ℕ ↦ (f n : ℝ) := by
  refine IsBigO.of_bound (10 ^ 10) ?_
  filter_upwards [eventually_ge_atTop (49 * 49)] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact lower_main n hn
theorem erdos_1087.variants.upper :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (7 / 2 : ℝ) := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (7 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg h0]
  have hsq : ((n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hm : ((f n : ℕ) : ℝ) ^ 2 ≤ 10 * (n : ℝ) ^ 7 := by exact_mod_cast upper_main n
  have h7 : (0 : ℝ) ≤ (n : ℝ) ^ 7 := by positivity
  have : ((f n : ℕ) : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, hsq]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
end Erdos1087
end

-- Erdos1087.Energy
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
theorem collision_count {α : Type*} (S : Finset α) (g : α → ℝ) (D : Finset ℝ)
    (hg : ∀ a ∈ S, g a ∈ D) :
    #((S ×ˢ S).filter fun q => g q.1 = g q.2) =
      ∑ d ∈ D, #(S.filter fun x => g x = d) ^ 2 := by
  classical
  let T := (S ×ˢ S).filter fun q => g q.1 = g q.2
  have hmap : ∀ q ∈ T, g q.1 ∈ D := fun q h =>
    hg _ (mem_product.mp (mem_filter.mp h).1).1
  have hs := sum_fiberwise_of_maps_to (g := fun q : α × α => g q.1) hmap (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hs
  refine hs.symm.trans (sum_congr rfl fun d _ => ?_)
  have he : T.filter (fun q => g q.1 = d) =
      (S.filter fun x => g x = d) ×ˢ (S.filter fun x => g x = d) := by
    ext ⟨x,y⟩
    simp only [T, mem_filter, mem_product]
    grind
  rw [he, card_product, sq]
theorem pinned_collision_count (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∑ x ∈ P, #((P ×ˢ P).filter fun q => dist x q.1 = dist x q.2)) =
      #(isoTriples P) + #P ^ 2 := by
  classical
  let A := fun x : (EuclideanSpace ℝ (Fin 2)) => (P ×ˢ P).filter fun q =>
    q.1 ≠ q.2 ∧ dist x q.1 = dist x q.2
  have hi : #(isoTriples P) = ∑ x ∈ P, #(A x) := by
    unfold isoTriples A
    simp only [card_filter]
    rw [sum_product, sum_comm]
  have hsplit (x : (EuclideanSpace ℝ (Fin 2))) :
      #((P ×ˢ P).filter fun q => dist x q.1 = dist x q.2) = #(A x) + #P := by
    let T := (P ×ˢ P).filter fun q => dist x q.1 = dist x q.2
    have hd : T.filter (fun q => ¬ q.1 ≠ q.2) = P.diag := by
      ext ⟨a,b⟩
      simp only [T, mem_filter, mem_product, mem_diag]
      grind
    have ho : T.filter (fun q => q.1 ≠ q.2) = A x := by
      ext ⟨a,b⟩
      simp only [T, A, mem_filter, mem_product]
      tauto
    have h := card_filter_add_card_filter_not (s := T) (fun q => q.1 ≠ q.2)
    rw [ho, hd, diag_card] at h
    exact h.symm
  simp only [hsplit, sum_add_distrib, sum_const, smul_eq_mul, hi, sq]
theorem eqPairs_le_pinned (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    #(eqPairs P) ≤ #P * (#(isoTriples P) + #P ^ 2) := by
  classical
  let g : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → ℝ := fun q => dist q.1 q.2
  let D := (P ×ˢ P).image g
  let r := fun (x : (EuclideanSpace ℝ (Fin 2))) (d : ℝ) => #(P.filter fun y => dist x y = d)
  have hdist : ∀ q ∈ P ×ˢ P, g q ∈ D := fun q h => mem_image_of_mem _ h
  have hsum : (∑ d ∈ D, ∑ x ∈ P, r x d ^ 2) = #(isoTriples P) + #P ^ 2 := by
    rw [sum_comm, ← pinned_collision_count]
    refine sum_congr rfl fun x hx => ?_
    exact (collision_count P (dist x) D fun y hy => hdist (x,y) (mem_product.mpr ⟨hx,hy⟩)).symm
  rw [← hsum, mul_sum]
  refine le_trans (collision_count _ g _ hdist).le (sum_le_sum fun d _ => ?_)
  have hdeg : #((P ×ˢ P).filter fun q => g q = d) = ∑ x ∈ P, r x d :=
    card_filter_product P P (fun x y => dist x y = d)
  rw [hdeg]
  simpa only [Nat.cast_id] using
    (quad_count_cauchy (s := P) (f := fun x => r x d))
theorem degenerateCount_le_pinned (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    degenerateCount P ≤ #P * (2 * #(isoTriples P) + #P ^ 2) := by
  classical
  have h : degenerateCount P ≤ #(eqPairs P) + #(isoQuads P) := by
    unfold degenerateCount
    refine (card_le_card (by convert degenerate_subset P)).trans ((card_union_le _ _).trans ?_)
    gcongr <;> exact card_image_le
  refine h.trans ((Nat.add_le_add_right (eqPairs_le_pinned P) _).trans ?_)
  rw [isoQuads, card_product]
  exact le_of_eq (by ring)
end Erdos1087
end

-- Erdos1087.Extensions
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
lemma vertices_separate {a b c : (EuclideanSpace ℝ (Fin 2))} (h : b ≠ c) (hd : dist a b = dist a c) :
    a ≠ b ∧ a ≠ c := by
  constructor
  · rintro rfl
    rw [dist_self, eq_comm, dist_eq_zero] at hd
    exact h hd
  · rintro rfl
    rw [dist_self, dist_eq_zero] at hd
    exact h hd.symm
theorem pinned_le_degenerateCount (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    #(isoTriples P) * (#P - 3) ≤ 256 * degenerateCount P := by
  classical
  let D := (P.powersetCard 4).filter HasRepeatedDistance
  let U := ((isoTriples P) ×ˢ P).filter fun q =>
    q.2 ∉ ({q.1.2, q.1.1.1, q.1.1.2} : Finset (EuclideanSpace ℝ (Fin 2)))
  let B := fun S : Finset (EuclideanSpace ℝ (Fin 2)) => ((S ×ˢ S) ×ˢ S) ×ˢ S
  have hlow : #(isoTriples P) * (#P - 3) ≤ #U := by
    unfold U
    rw [card_filter_product (isoTriples P) P
      (fun q e => e ∉ ({q.2, q.1.1, q.1.2} : Finset (EuclideanSpace ℝ (Fin 2))))]
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ⟨⟨b,c⟩,a⟩ _ => ?_
    rw [← sdiff_eq_filter]
    have h3 : #({a,b,c} : Finset (EuclideanSpace ℝ (Fin 2))) ≤ 3 := by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      rw [card_singleton]
    exact (Nat.sub_le_sub_left h3 _).trans (le_card_sdiff _ _)
  have hcover : U ⊆ D.biUnion B := by
    rintro ⟨⟨⟨b,c⟩,a⟩,e⟩ hu
    simp only [U, isoTriples, mem_filter, mem_product, mem_insert, mem_singleton] at hu
    obtain ⟨⟨⟨⟨⟨hb,hc⟩,ha⟩,hbc,hd⟩,he⟩,hne⟩ := hu
    obtain ⟨hab,hac⟩ := vertices_separate hbc hd
    have hae : a ≠ e := by grind
    have hbe : b ≠ e := by grind
    have hce : c ≠ e := by grind
    have hcard : #({a,b,c,e} : Finset (EuclideanSpace ℝ (Fin 2))) = 4 := by
      rw [card_insert_of_notMem (by simp [hab,hac,hae]),
        card_insert_of_notMem (by simp [hbc,hbe]),
        card_insert_of_notMem (by simp [hce]), card_singleton]
    refine mem_biUnion.mpr ⟨{a,b,c,e}, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨?_, hcard⟩, hasRepeatedDistance_of_iso hd hcard⟩, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp [B]
  refine hlow.trans ((card_le_card hcover).trans (card_biUnion_le.trans ?_))
  have hc : ∀ S ∈ D, #(B S) = 256 := by
    intro S hS
    have h4 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    simp [B, card_product, h4]
  rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]
  rfl
end Erdos1087
end

-- Erdos1087.Reduction
noncomputable section
open Finset Filter Asymptotics
open scoped EuclideanGeometry
namespace Erdos1087
def Target : Prop :=
  ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)
def WedgeBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ #P →
    (#(isoTriples P) : ℝ) ≤ C * (#P : ℝ) ^ (2 + ε)
lemma exponent_shift {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    x ^ (3 + ε) = x * x ^ (2 + ε) := by
  rw [show (3:ℝ) + ε = 1 + (2 + ε) by ring, Real.rpow_add hx, Real.rpow_one]
lemma f_le_of_pointwise {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), #P = n → (degenerateCount P : ℝ) ≤ a) : (f n : ℝ) ≤ a := by
  have hf : f n ≤ ⌊a⌋₊ := by
    apply csSup_le'
    rintro m ⟨P, hp, rfl⟩
    exact Nat.le_floor (h P hp)
  exact le_trans (Nat.cast_le.mpr hf) (Nat.floor_le ha)
theorem erdos_1087_of_wedgeBound (hw : WedgeBound) :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) := by
  intro ε hε
  obtain ⟨C,N,hC,h⟩ := hw ε hε
  refine IsBigO.of_bound (2 * C + 1) ?_
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0:ℝ) < n := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), exponent_shift hp]
  apply f_le_of_pointwise (by positivity)
  intro P hP
  subst n
  have hs : (#P : ℝ) ^ 2 ≤ (#P : ℝ) ^ (2 + ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith)
  have hf : (degenerateCount P : ℝ) ≤ (#P : ℝ) * (2 * #(isoTriples P) + (#P : ℝ) ^ 2) := by
    exact_mod_cast degenerateCount_le_pinned P
  refine hf.trans ?_
  calc
    _ ≤ (#P : ℝ) * (2 * (C * (#P : ℝ) ^ (2 + ε)) + (#P : ℝ) ^ (2 + ε)) := by
      have h' := h P hn
      gcongr
    _ = _ := by ring
theorem wedgeBound_of_target (ht : Target) : WedgeBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := isBigO_iff.mp (ht ε hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  refine ⟨512 * (|C| + 1), max N 6, by positivity, ?_⟩
  intro P hP
  obtain ⟨hn,h6⟩ := max_le_iff.mp hP
  have h6' : (6:ℝ) ≤ #P := by exact_mod_cast h6
  have hp : (0:ℝ) < #P := by linarith
  have hf := hN #P hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (by positivity :
    0 ≤ (#P : ℝ) ^ (3 + ε))] at hf
  have hg : (degenerateCount P : ℝ) ≤ (|C| + 1) * ((#P : ℝ) * (#P : ℝ) ^ (2 + ε)) := by
    rw [← exponent_shift hp]
    refine le_trans (Nat.cast_le.mpr (degenerateCount_le_f P)) (hf.trans ?_)
    gcongr
    linarith [le_abs_self C]
  have he := Nat.cast_le (α := ℝ) |>.mpr (pinned_le_degenerateCount P)
  rw [Nat.cast_mul, Nat.cast_sub (show 3 ≤ #P by omega), Nat.cast_mul] at he
  norm_num at he
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 2 * ((#(isoTriples P) : ℝ) * ((#P : ℝ) - 3)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h6') (Nat.cast_nonneg (α := ℝ) #(isoTriples P))]
    _ ≤ 2 * (256 * ((|C| + 1) * ((#P : ℝ) * (#P : ℝ) ^ (2 + ε)))) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hg (by norm_num))) (by norm_num)
    _ = _ := by ring
theorem target_iff_wedgeBound : Target ↔ WedgeBound :=
  ⟨wedgeBound_of_target, erdos_1087_of_wedgeBound⟩
end Erdos1087
end

-- Erdos1087.Records
noncomputable section
open Finset Filter
open scoped EuclideanGeometry
namespace Erdos1087
structure Record (δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop where
  positive : 0 < #P
  above : (#P : ℝ) ^ (2 + δ) < (#(isoTriples P) : ℝ)
  extremal : ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), #Q ≤ #P →
    (#(isoTriples Q) : ℝ) ≤ #(isoTriples P) * ((#Q : ℝ) / #P) ^ (2 + δ)
lemma triples_cubic (P : Finset (EuclideanSpace ℝ (Fin 2))) : #(isoTriples P) ≤ #P ^ 3 := by
  unfold isoTriples
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product]
  exact le_of_eq (by ring)
lemma triples_zero {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : #P = 0) : #(isoTriples P) = 0 := by
  have h' := triples_cubic P
  rw [h] at h'
  exact Nat.eq_zero_of_le_zero h'
set_option maxHeartbeats 1000000 in
theorem improve_to_record {δ C : ℝ} (hc : 1 ≤ C)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hs : 0 < #S)
    (h : C * (#S : ℝ) ^ (2 + δ) < (#(isoTriples S) : ℝ)) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), Record δ P ∧ C * (#P : ℝ) ^ (2 + δ) < (#(isoTriples P) : ℝ) := by
  classical
  let score : ℕ × ℕ → ℝ := fun q => (q.2 : ℝ) / (q.1 : ℝ) ^ (2 + δ)
  let A : Finset (ℕ × ℕ) := (Icc 1 #S ×ˢ Iic (#S ^ 3)).filter
    fun q => ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), #Q = q.1 ∧ #(isoTriples Q) = q.2
  have mem (Q : Finset (EuclideanSpace ℝ (Fin 2))) (hQ : 0 < #Q) (hq : #Q ≤ #S) :
      (#Q, #(isoTriples Q)) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hQ,hq⟩,
      mem_Iic.mpr ((triples_cubic Q).trans (Nat.pow_le_pow_left hq 3))⟩, Q,rfl,rfl⟩
  have hm := mem S hs le_rfl
  obtain ⟨⟨n,k⟩,hm',hmax⟩ := exists_max_image A score ⟨_,hm⟩
  obtain ⟨hmem, P, hP, hk⟩ := mem_filter.mp hm'
  change #P = n at hP
  change #(isoTriples P) = k at hk
  subst n k
  obtain ⟨hp, hps⟩ := mem_Icc.mp (mem_product.mp hmem).1
  change 1 ≤ #P at hp
  change #P ≤ #S at hps
  have hp' : (0 : ℝ) < #P := by exact_mod_cast (show 0 < #P from hp)
  have hs' : (0 : ℝ) < #S := by exact_mod_cast hs
  have hratio : C < (#(isoTriples P) : ℝ) / (#P : ℝ) ^ (2 + δ) :=
    lt_of_lt_of_le ((lt_div_iff₀ (by positivity : (0:ℝ) < (#S : ℝ) ^ (2 + δ))).mpr h)
      (hmax _ hm)
  have hbig := (lt_div_iff₀ (by positivity)).mp hratio
  refine ⟨P, ⟨hp, (one_mul _).symm.le.trans_lt
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_lt hbig), ?_⟩, hbig⟩
  intro Q hq
  rcases (Nat.eq_zero_or_pos #Q) with h0 | hq'
  · rw [triples_zero h0, Nat.cast_zero]
    positivity
  have hq0 : (0:ℝ) < #Q := by exact_mod_cast hq'
  have hle : (#(isoTriples Q) : ℝ) / (#Q : ℝ) ^ (2 + δ) ≤
      (#(isoTriples P) : ℝ) / (#P : ℝ) ^ (2 + δ) :=
    hmax _ (mem Q hq' (hq.trans hps))
  rw [Real.div_rpow hq0.le hp'.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
def LargeRecords (δ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), N < #P ∧ Record δ P
theorem largeRecords_of_failure (hf : ¬ Target) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ LargeRecords δ := by
  have hw := mt target_iff_wedgeBound.mpr hf
  unfold WedgeBound at hw
  push Not at hw
  obtain ⟨ε,hε,h⟩ := hw
  let δ : ℝ := min ε (1/2)
  refine ⟨δ, lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro N
  let C : ℝ := (N : ℝ)^3 + 1
  have hc : 1 ≤ C := by simp [C]
  have hc' : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨S,hs,hS⟩ := h C 1 hc'
  have hs1 : (1:ℝ) ≤ #S := by exact_mod_cast hs
  have hs2 : C * (#S : ℝ) ^ (2 + δ) < (#(isoTriples S) : ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc'.le) hS
    exact Real.rpow_le_rpow_of_exponent_le hs1 (add_le_add_right (min_le_left _ _) _)
  obtain ⟨P,hr,hp⟩ := improve_to_record hc hs hs2
  refine ⟨P, ?_, hr⟩
  by_contra! hpn
  have hp1 : (1:ℝ) ≤ #P := by exact_mod_cast (show 1 ≤ #P from hr.positive)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hle : C ≤ C * (#P : ℝ) ^ (2 + δ) :=
    le_mul_of_one_le_right hc'.le (Real.one_le_rpow hp1 (by positivity))
  have hub : (#(isoTriples P) : ℝ) ≤ (N:ℝ)^3 := by
    exact_mod_cast (triples_cubic P).trans (Nat.pow_le_pow_left hpn 3)
  exact (not_lt_of_ge (show (N:ℝ)^3 ≤ C by unfold C; linarith)) ((hle.trans_lt hp).trans_le hub)
theorem erdos_1087_of_no_largeRecords
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ¬ LargeRecords δ) : Target := by
  by_contra hf
  obtain ⟨δ,hδ,h1,hr⟩ := largeRecords_of_failure hf
  exact h δ hδ h1 hr
end Erdos1087
end

