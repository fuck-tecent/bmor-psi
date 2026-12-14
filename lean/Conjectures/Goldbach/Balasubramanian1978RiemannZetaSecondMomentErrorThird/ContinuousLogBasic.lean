import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Irreducible
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/- Derived from TauCeti.Analysis.Complex.ContinuousLog.Basic at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
namespace TauCeti
open Metric Set
open scoped Real
variable {X : Type*} [TopologicalSpace X] {g g' : X → ℂ} {S T : Set X}
def HasContinuousLogOn (g : X → ℂ) (S : Set X) : Prop :=
  ∃ h : X → ℂ, ContinuousOn h S ∧ EqOn (fun x => Complex.exp (h x)) g S
theorem hasContinuousLogOn_iff :
    HasContinuousLogOn g S ↔
      ∃ h : X → ℂ, ContinuousOn h S ∧ ∀ x ∈ S, Complex.exp (h x) = g x :=
  ⟨fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he hx⟩, fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he _ hx⟩⟩
theorem HasContinuousLogOn.continuousOn (h : HasContinuousLogOn g S) : ContinuousOn g S := by
  obtain ⟨u, hc, hu⟩ := h
  exact (Complex.continuous_exp.comp_continuousOn hc).congr fun _ hx => (hu hx).symm
theorem HasContinuousLogOn.mono (h : HasContinuousLogOn g S) (hTS : T ⊆ S) :
    HasContinuousLogOn g T :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc.mono hTS, hu.mono hTS⟩
theorem HasContinuousLogOn.congr (h : HasContinuousLogOn g S) (hg : EqOn g g' S) :
    HasContinuousLogOn g' S :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc, hu.trans hg⟩
theorem HasContinuousLogOn.mul (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x * g' x) S := by
  obtain ⟨u, hc, hu⟩ := h
  obtain ⟨u', hc', hu'⟩ := h'
  exact ⟨fun x => u x + u' x, hc.add hc', fun x hx => by
    simp only [Complex.exp_add, hu hx, hu' hx]⟩
theorem HasContinuousLogOn.inv (h : HasContinuousLogOn g S) :
    HasContinuousLogOn (fun x => (g x)⁻¹) S := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨fun x => -u x, hc.neg, fun x hx => by simp only [Complex.exp_neg, hu hx]⟩
theorem HasContinuousLogOn.div (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x / g' x) S :=
  (h.mul h'.inv).congr fun x _ => (div_eq_mul_inv (g x) (g' x)).symm
theorem HasContinuousLogOn.pow (h : HasContinuousLogOn g S) (k : ℕ) :
    HasContinuousLogOn (fun x => g x ^ k) S := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨fun x => k * u x, continuousOn_const.mul hc, fun x hx => by
    simp only [Complex.exp_nat_mul, hu hx]⟩
theorem eq_of_isPreconnected_of_forall_exp_eq_one {P : Set ℂ} (hP : IsPreconnected P)
    (h : ∀ w ∈ P, Complex.exp w = 1) {w₁ w₂ : ℂ} (h₁ : w₁ ∈ P) (h₂ : w₂ ∈ P) : w₁ = w₂ := by

  have hdisc : IsDiscrete (Complex.exp ⁻¹' {1}) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ⟨ball y π, isOpen_ball, ?_⟩
    have hy1 : Complex.exp y = 1 := Set.mem_singleton_iff.mp hy
    refine subset_antisymm (fun z hz => ?_) ?_
    · have hz1 : Complex.exp z = 1 := hz.2
      have hsub : Complex.exp (z - y) = 1 := by rw [Complex.exp_sub, hz1, hy1, div_one]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsub
      have hlt : ‖z - y‖ < π := by
        rw [← dist_eq_norm]
        exact mem_ball.mp hz.1
      have him : |(z - y).im| ≤ ‖z - y‖ := Complex.abs_im_le_norm _
      have hval : (z - y).im = 2 * π * n := by
        rw [hn]
        simp [mul_comm]
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
        rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
        nlinarith [Real.pi_pos]
      have hzy : z - y = 0 := by rw [hn, hn0]; simp
      simpa [sub_eq_zero] using hzy
    · rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨mem_ball_self Real.pi_pos, hy⟩
  exact hP.constant_of_mapsTo hdisc continuousOn_id (fun w hw => h w hw) h₁ h₂
private theorem HasContinuousLogOn.exists_continuousOn_continuousOn
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    ∃ L : X → ℂ, ContinuousOn L S ∧ ContinuousOn L T ∧
      ∀ x ∈ S ∪ T, Complex.exp (L x) = g x := by
  classical
  obtain ⟨u, hu, hue⟩ := h
  obtain ⟨v, hv, hve⟩ := h'
  
  have hdiff : ∀ x ∈ S ∩ T, Complex.exp (u x - v x) = 1 := by
    rintro x ⟨hxS, hxT⟩
    have h₁ : Complex.exp (u x) = g x := hue hxS
    have h₂ : Complex.exp (v x) = g x := hve hxT
    rw [Complex.exp_sub, h₁, h₂, div_self]
    rw [← h₂]
    exact Complex.exp_ne_zero _
  
  obtain ⟨c, hc, hc1⟩ :
      ∃ c : ℂ, (∀ x ∈ S ∩ T, u x - v x = c) ∧ Complex.exp c = 1 := by
    rcases (S ∩ T).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => absurd hx (by simp [hempty]), Complex.exp_zero⟩
    refine ⟨u x₀ - v x₀, fun x hx => ?_, hdiff x₀ hx₀⟩
    refine eq_of_isPreconnected_of_forall_exp_eq_one
      (hST.image _ ((hu.mono inter_subset_left).sub (hv.mono inter_subset_right)))
      ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hx₀)
    rintro w ⟨y, hy, rfl⟩
    exact hdiff y hy
  refine ⟨S.piecewise u fun x => v x + c, ?_, ?_, fun x hx => ?_⟩
  · exact hu.congr fun x hx => S.piecewise_eq_of_mem _ _ hx
  · have hvc : ContinuousOn (fun x => v x + c) T := hv.add continuousOn_const
    refine hvc.congr fun x hx => ?_
    by_cases hxS : x ∈ S
    · rw [S.piecewise_eq_of_mem _ _ hxS]
      have := hc x ⟨hxS, hx⟩
      linear_combination this
    · exact S.piecewise_eq_of_notMem _ _ hxS
  · rcases hx with hx | hx
    · rw [S.piecewise_eq_of_mem _ _ hx]
      exact hue hx
    · by_cases hxS : x ∈ S
      · rw [S.piecewise_eq_of_mem _ _ hxS]
        exact hue hxS
      · rw [S.piecewise_eq_of_notMem _ _ hxS, Complex.exp_add, hc1, mul_one]
        exact hve hx
theorem HasContinuousLogOn.union (hS : IsClosed S) (hT : IsClosed T)
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    HasContinuousLogOn g (S ∪ T) := by
  obtain ⟨L, hLS, hLT, hL⟩ := h.exists_continuousOn_continuousOn hST h'
  exact hasContinuousLogOn_iff.mpr ⟨L, hLS.union_of_isClosed hLT hS hT, hL⟩
variable {K : Set ℂ} {a b w w' : ℂ}
end TauCeti
end
