import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0092
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C074Vertical

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

/- Includes material adapted from OpenAI, Quasipolynomial Bounds for
Arithmetic Progressions, openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The cyclic transfer and lattice lemmas below are specialized or
restated using the verified ProgressionsPort library. -/

-- Chowla.AdaptiveStep.Refilter
/-! # Refiltration of one biased vertical test -/

noncomputable section

open OAI.Erdos3

namespace Chowla.AdaptiveStep

universe u

theorem refilter (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C :=
  refilter_of_inputs
    (exists_lattice_normalized_niltest_factorization (s+1) (Nat.succ_pos s))
    RationalFilteredNilmanifold.exists_controlled_refiltration_model

end Chowla.AdaptiveStep
end

-- Chowla.StepDrop.Native
/-! # A biased polynomial orbit factors through a rational subgroup

The middle polynomial has all logarithmic coefficients in a rational
Lie subalgebra of controlled height. No element of its realification
that is central in the ambient group can act on the observable with
a nontrivial scalar multiplier.

The proof descends the degree after freezing the two outer factors.
At each descent the new observable is a pullback identity on the whole
intermediate group. The return uses a filtered rational linear section
for both outer factors and solves the group identity for the middle.
Consequently the induction depth is independent of the dimension.
-/

noncomputable section

namespace Chowla.StepDrop

universe u

theorem criterion (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C :=
  criterion_of_inputs Chowla.Vertical.top_frequency Chowla.AdaptiveStep.refilter s

end Chowla.StepDrop
end

-- Chowla.LocalLift.Theorem
/-! # Simultaneous comparison of actual residue averages with global lifts

The base trajectory is fixed in the image of a filtered homomorphism.
The simultaneous exceptions are uniform over the admissible tests,
the residue-wise polynomial lifts and the upper bound on the global
average. The exponent depends only on the step and a bound for the
dimension of the kernel.
-/

noncomputable section

namespace Chowla.LocalLift

theorem comparison (s k : ℕ) : ∃ m, 2 ≤ m ∧ Comparison s k m :=
  comparison_of_criterion s k (StepDrop.criterion.{0} s)

end Chowla.LocalLift
end

-- Chowla.Minimax.Complete
/-! # Product comparisons at every order and precision

The geometric comparison applies with the number of witness tracks
determined by the precision of separation. Only the dimension of the
original source factor enters the kernel bound. The same statement
therefore applies both to a fixed auxiliary accuracy and to the varying
accuracy of the walk.
-/

noncomputable section

namespace Chowla.Minimax

theorem all_comparisons (s : ℕ) (q : ℝ) (hq : 0 ≤ q) : Comparisons s q :=
  comparisons LocalLift.comparison s q hq

end Chowla.Minimax
end

-- Chowla.Direct.Niltest
/-! # Direct estimate for a nilsequence on a subinterval

This is the interval-cut direct estimate of Appendix A.8 for the
rational filtered nilmanifolds in the Progressions library. It uses the
library's cyclic niltest detector, with the cut removed by the preceding
transfer theorem. The estimate is uniform in the dimension, the
polynomial orbit, and the location of the cut.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A correlation of size at least exp(−p) with an interval-cut niltest
of degree s and log-complexity at most p gives a quantitative lower
bound for the normalized Gowers norm of order s + 1. -/
theorem exists_cut_niltest_detection.{u} (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → ∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) →
      ∀ T : D.Niltest w, T.ComplexityLE p →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => T.eval (fun _ => x) * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨c, _, hdet⟩ := exists_cyclicNiltestDetection.{u} s
  obtain ⟨C, hC, htransfer⟩ := exists_cut_transfer s hs c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT
  apply htransfer p hp (fun x => T.eval (fun _ => x))
  exact hdet D (p + 8) (by linarith) w hw T (hT.mono (by linarith))

end Chowla.Direct
end

-- Chowla.Direct.NativeDetector
/-! # Cyclic and interval detectors for a frozen source -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- Uniform cyclic detection for every intrinsic word of the given degree. -/
theorem exists_cyclic_intrinsic (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u → CyclicWitness s c p u := by
  obtain ⟨c,hc,hdet⟩ := exists_cyclicNiltestDetection.{0} s
  refine ⟨c,hc,?_⟩
  intro p hp u hu
  obtain ⟨_,D,T,hT,rfl⟩ := hu.fin
  exact hdet D.model (p + 8) (by linarith) (fun _ => 1) (fun _ => by decide)
    T (hT.mono (by linarith))

theorem NativeSource.bounds {s : ℕ} {q : ℝ} {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) : SourceBounds s A := by
  obtain ⟨c,_,hcycle⟩ := exists_cyclic_intrinsic s
  exact hA.bounds_of_cycle hs hq hcycle

end Chowla.Direct
end

-- Chowla.MarkedGraph.Native
/-! # Uniform graph estimates for intrinsic orbit tests -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

theorem intrinsic_detector (s : ℕ) : NativeDetector s := by
  obtain ⟨c,_,hdet⟩ := Direct.exists_cyclic_intrinsic s
  obtain ⟨A,hA,hprod⟩ := NativeWord.exists_mul
  refine ⟨c,A,hA,?_⟩
  intro p q hp hpq u v hu hv a b x
  have hp' : 0 ≤ p := by linarith only [hp]
  exact hdet q ((show 0 ≤ (p+A)^A by positivity).trans hpq) _
    ((hprod hp _ _ (hu.affine b (b*x:ℕ)).conj (hv.affine a (a*x:ℕ))).mono hpq)

theorem intrinsic_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (rate D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) :=
  intrinsic_graph_of ha hb hB hC j s k t hs hk (intrinsic_detector s)

theorem intrinsic_graphical (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x t))) →
        D.Graphical (rate D.x k) (1 / rate D.x (k+2))
          (NativeTest G D.h (log (rate D.x t))) := by
  filter_upwards [intrinsic_graph ha hb hB hC j s k t hs hk] with D hg
  intro d G h
  exact h.graphical (hg (G:=G))

theorem intrinsic_comparisons (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k+3)*A) :=
  intrinsic_comparisons_of ha hb hB hC j s A k hs hk hc (intrinsic_detector s)

end Chowla.Terminal
end
end

-- Chowla.Terminal.Proof
/-! # The marked estimate for every intrinsic source -/

noncomputable section

namespace Chowla.Terminal
open MarkedGraph

/-- The terminal dimension induction applies simultaneously to every geometry
in the finite family defining an intrinsic source. -/
theorem terminal_estimate (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) : Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : AllDescent 1000000 := by
    refine all_descent hGRH hb ?_
    intro a B C j _ _ _
    exact {
      detector := intrinsic_detector
      vertical := Vertical.reduction
      pair := fun s => by
        obtain ⟨c,hc,h⟩ := StepDrop.criterion.{0} s
        exact Pair.comparison hc h
      scalar := fun d => Lift.Poly.lipschitz.{0} hGRH (d+1) 1
      alignment := Forbidden.aligned
      projection := fun s d _ => PrimeTwist.Spectrum.projection hGRH hb s d
      elimination := fun s d _ => Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => hd.marked hb hn

end Chowla.Terminal
end

-- OAI.Combinatorics.Progressions.Estimates.NativeModelOrbit
noncomputable section
namespace OAI
namespace Erdos3.RationalFilteredNilmanifold

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s d)

noncomputable def intrinsicModelEquivOfCoordinates
    (h : D.rationalModelCoordinates = E.rationalModelCoordinates) (B : ℕ)
    (hD : bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B)
    (hE : bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid B) : NativeModelEquiv D E where
  toLieEquiv := D.rationalModelEquiv E h
  map_basis := D.rationalModelEquiv_basis E h
  mem_layer n x := D.rationalModelGroupEquiv_mem_layer E h n ⟨x⟩
  mem_lattice := D.rationalModelGroupEquiv_mem_integral_lattice E h D.lattice E.lattice B hD hE

end Erdos3.RationalFilteredNilmanifold
end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearMapIntegralCover
noncomputable section
namespace OAI
namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_intrinsic_integral_model_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ (B : ℕ) (Λ : Subgroup D.filtration.Group) (hB : 0 < B)
        (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ)
        (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B),
        (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ ≤ D.lattice ∧
        bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B ∧
        (D.withLattice Λ B hB hin hout).GeometryComplexityLE ((p + C) ^ C) := by
  obtain ⟨c, _, hcover⟩ := exists_integral_grid_subgroup_exp s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + 1 + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  have hp1 : p ≤ p + 1 := by linarith
  have hbud : p + (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcC : (p + 1 + c) ^ c ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by
    have hn : 0 ≤ (p + 1 + c) ^ c := by positivity
    linarith
  obtain ⟨B, Λ, hB, _, hBb, hΛ, hcoords⟩ :=
    hcover D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid ⌈Real.exp p⌉₊
      (p + 1) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) D.inner_grid
      (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
      (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr hp1))
  have hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B := by
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx
  have hBC : (B : ℝ) ≤ Real.exp ((p + C) ^ C) := hBb.trans (Real.exp_le_exp.mpr hcC)
  exact ⟨B, Λ, hB, hin, hout, hBC, hΛ, hcoords,
    D.withLattice_geometry Λ B hB hin hout hD hpC hBC⟩

end Erdos3.RationalFilteredNilmanifold
end OAI
end

-- Chowla.Direct.Grid
/-! # Passing every intrinsic word to a grid lattice -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

theorem exists_grid (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p →
      let q := p + (p + c)^c
      ∀ u, NativeWord s p u → ∃ d, ∃ D : Grid s d q, ∃ a : D.base.Observable q,
        (fun n : ℤ => a.val.eval (fun _ => n)) = u := by
  obtain ⟨c,hc,hcover⟩ :=
    RationalFilteredNilmanifold.exists_intrinsic_integral_model_cover.{0} s
  refine ⟨c,hc,?_⟩
  rintro p hp q _ ⟨d,D,T,hT,hb,rfl⟩
  obtain ⟨B,Λ,hB,hin,hout,_,hΛ,he,hD⟩ := hcover D.model hp hT.1
  let E : Geometry s d := { L := D.L, model := D.model.withLattice Λ B hB hin hout }
  have hE : E.model.GeometryComplexityLE q :=
    hD.mono E.model (le_add_of_nonneg_left hp)
  let G : Grid s d q := ⟨E,hE,he⟩
  let T' := T.onSublattice Λ B hB hin hout hΛ
  have hT' : T'.ComplexityLE q := T.onSublattice_complexity Λ B hB hin hout hΛ
    (hT.mono (le_add_of_nonneg_right (by positivity))) hE
  exact ⟨d,G,⟨T',hT',hb⟩,rfl⟩

end Chowla.Direct
end

-- Chowla.Direct.Models
/-! # Representing every test on one common finite list of models

Every original word is realized exactly. The only approximation in the
eventual inverse statement comes later, from freezing the observables.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- The integral grid lets equality of the finite codes induce an
isomorphism, preserving the observable values exactly. -/
theorem Grid.Same.transport {s d : ℕ} {q r : ℝ} {D E : Grid s d q} (h : Grid.Same D E)
    (hq : 0 ≤ q) (hr : q + (q + 2)^2 ≤ r) (a : D.base.Observable q) :
    ∃ b : E.base.Observable r, ∀ n : ℤ, b.val.eval (fun _ => n) = a.val.eval (fun _ => n) := by
  have hD : bchSubgroupCoordinates D.base.model.basis D.base.model.lattice =
      scaledIntegerGrid E.base.model.grid := by rw [D.lattice,h.1]
  let e := RationalFilteredNilmanifold.intrinsicModelEquivOfCoordinates D.base.model
    E.base.model h.2 E.base.model.grid hD E.lattice
  exact ⟨⟨e.transport a.val,
    (e.transport_complexity a.val hq a.property.1 E.budget).mono hr, a.property.2⟩,
    fun n => e.transport_eval a.val (fun _ => n)⟩

/-- The same finite family works for all lengths, input words and
shifts. The complexity exponent depends only on the filtration degree. -/
theorem exists_roster (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u := by
  obtain ⟨c,_,hgrid⟩ := exists_grid s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2)^2)
  refine ⟨C,hC,?_⟩
  intro p hp
  let q := p + (p + c)^c
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q + (q + 2)^2 ≤ (p + C)^C := by
    simpa [q,Q,X,Polynomial.eval₂_pow] using hbudget p hp
  have hqr : q ≤ (p + C)^C := (le_add_of_nonneg_right (sq_nonneg _)).trans hr
  obtain ⟨B,hB⟩ := exists_grid_roster s hq hqr
  refine ⟨B,fun u hu => ?_⟩
  obtain ⟨d,D,a,rfl⟩ := hgrid p hp u hu
  obtain ⟨E,he,hE⟩ := hB d D
  obtain ⟨b,hb⟩ := he.transport hq hr a
  rw [← show (fun n : ℤ => b.val.eval (fun _ => n)) =
    (fun n : ℤ => a.val.eval (fun _ => n)) from funext hb]
  exact hE b

end Chowla.Direct
end
