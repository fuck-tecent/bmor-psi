import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C068LocalLift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Adapted.Basis
/-! # A controlled change of basis for a fixed nilmanifold

The adapted basis uses the same index type as the original basis. The
rational and real Lie groups, lattices and filtrations remain unchanged.
-/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}

/-- The index `n` allows the basis to be constructed first in the intrinsic
dimension and then taken in the original index type without transporting
the original model. -/
structure Control (D : RationalFilteredNilmanifold L s d) (p : ℝ) (n : ℕ) where
  basis : Basis (Fin n) ℚ L
  weight : Fin n → ℕ
  sorted : Monotone weight
  central : IsCentralLieBasis basis
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid
  grid_le : (grid:ℝ) ≤ exp ((p+3)^9)
  forward : ∀ i j, RationalHeightLE (D.basis.repr (basis i) j) ⌈exp p⌉₊
  backward : ∀ i j, RationalHeightLE (basis.repr (D.basis i) j)
    (rationalSolveHeight n ⌈exp p⌉₊)
  bracket : ∀ i j k, rationalLogHeight (lieStructureConstants basis i j k) ≤ (p+3)^11
  nonneg : 0 ≤ p
  original : D.GeometryComplexityLE p

theorem exists_control (D : RationalFilteredNilmanifold L s d)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    Nonempty (Control D p d) := by
  have hr : finrank ℚ L = d := by rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
  suffices Nonempty (Control D p (finrank ℚ L)) by rwa [hr] at this
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    rw [Fintype.card_fin]; linarith [hD.1]
  obtain ⟨b,w,N,hw,hc,hl,hb,hi,hs,hN,hN',hin,hout⟩ :=
    D.filtration.exists_adapted_basis_and_grid D.basis (fun i => D.layerBasis i)
      (fun i => (D.layerBasis i).span_eq) D.lattice (one_le_ceil_exp p) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid (by linarith : 0 ≤ p+1) hd (ceil_exp_le_exp_add_one hp)
      (hD.2.1.trans (exp_le_exp.mpr (by linarith)))
  have he : p+1+2 = p+3 := by ring
  rw [he] at hN' hs
  exact ⟨⟨b,w,hw,hc,hl,N,hN,hin,hout,hN',hb,hi,
    fun i j k => (rationalLogHeight_le_iff _ _).mpr (hs i j k),hp,hD⟩⟩

namespace Control

variable {D : RationalFilteredNilmanifold L s d} (A : Control D p d)

def model : RationalFilteredNilmanifold L s d :=
  D.filtration.ofAdaptedBasis A.basis A.weight A.layers D.lattice A.grid A.grid_pos A.inner A.outer

theorem model_layers (j : ℕ) :
    A.model.filtration.layer j = Submodule.span ℚ (A.model.basis '' {i | j ≤ A.weight i}) :=
  A.layers j

theorem geometry : A.model.GeometryComplexityLE ((p+3)^11) := by
  have hp := A.nonneg
  have hb : 1 ≤ p+3 := by linarith
  have h₁ : p+3 ≤ (p+3)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ 11 by decide)
  exact D.filtration.ofAdaptedBasis_geometry A.basis A.weight A.layers D.lattice
    A.grid A.grid_pos A.inner A.outer (by positivity) (by linarith [A.original.1])
    (A.grid_le.trans (exp_le_exp.mpr (pow_le_pow_right₀ hb (by decide)))) A.bracket

theorem forward_height (i j : Fin d) :
    rationalLogHeight (D.basis.repr (A.model.basis i) j) ≤ p+1 :=
  rationalLogHeight_le_of_height (A.forward i j) (ceil_exp_le_exp_add_one A.nonneg)

theorem inverse_bound (A : Control D p d) :
    (rationalSolveHeight d ⌈exp p⌉₊:ℝ) ≤ exp ((p+3)^5) := by
  rw [show p+3 = p+1+2 by ring]
  exact rationalSolveHeight_le_budget d ⌈exp p⌉₊ (by linarith [A.nonneg])
    (by linarith [A.original.1]) (ceil_exp_le_exp_add_one A.nonneg)

theorem backward_height (i j : Fin d) :
    rationalLogHeight (A.model.basis.repr (D.basis i) j) ≤ (p+3)^5 :=
  rationalLogHeight_le_of_height (A.backward i j) A.inverse_bound

end Control
end Chowla.Adapted
end

-- Chowla.Adapted.Metric
/-! # Two-sided metric comparison on the same quotient -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem comparison_cost (hp : 0 ≤ p) : ((p+3)^5 + 2)^2 ≤ (p+3)^11 := by
  have h : 1 ≤ p+3 := by linarith
  have h₁ : p+3 ≤ (p+3)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ 5 by decide)
  calc
    _ ≤ 3 * ((p+3)^5)^2 := by nlinarith [show 3 ≤ (p+3)^5 by linarith]
    _ ≤ (p+3) * ((p+3)^5)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

namespace Control

variable (A : Control D p d)

/-- A coordinate change controls both quotient distances. The arguments
are the very same cosets in both metrics. -/
theorem compare_dist (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist A.model.Space A.model.metricSpace.toDist x y ∧
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist D.Space D.metricSpace.toDist x y := by
  have hp := A.nonneg
  let B : ℝ≥0 := ⟨exp ((p+3)^5), (exp_pos _).le⟩
  have hb : p+1 ≤ (p+3)^5 := by
    have h : p+3 ≤ (p+3)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith : 1 ≤ p+3) (show 1 ≤ 5 by decide)
    linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ (p+3)^5 := by
    rw [Fintype.card_fin]
    linarith [A.original.1]
  have h₁ (i j : Fin d) :
      |(D.basis.baseChange ℝ).repr ((A.basis.baseChange ℝ) j) i| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.forward j i).abs_real_le.trans
      ((ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr hb))
  have h₂ (j i : Fin d) :
      |(A.basis.baseChange ℝ).repr ((D.basis.baseChange ℝ) i) j| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.backward i j).abs_real_le.trans A.inverse_bound
  have h := NilpotentLieBCHGroup.basisQuotientDist_exp_compare
    (A.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 B (by positivity : 0 ≤ (p+3)^5)
    hd hd le_rfl h₁ h₂ x y
  have he := exp_le_exp.mpr (comparison_cost hp)
  constructor
  · letI := A.model.metricSpace
    exact h.1.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg A.model.Space _ x y))
  letI := D.metricSpace
  exact h.2.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg D.Space _ x y))

theorem original_dist_le (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist A.model.Space A.model.metricSpace.toDist x y :=
  (A.compare_dist x y).1

theorem adapted_dist_le (x y : D.Space) :
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist D.Space D.metricSpace.toDist x y :=
  (A.compare_dist x y).2

end Control
end Chowla.Adapted
end

-- Chowla.Adapted.Niltest
/-! # Transport of niltests and their pointwise identities -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

theorem enlarged_budget {p : ℝ} (hp : 0 ≤ p) :
    p + (p+3)^11 ≤ (p+12)^12 := by
  have h1 : 1 ≤ p+3 := by linarith
  have h2 : p+3 ≤ (p+3)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 11 by decide)
  calc
    _ ≤ (p+3)^11 * 2 := by linarith
    _ ≤ (p+12)^11 * (p+12) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
        (by norm_num) (by positivity)
    _ = _ := by rw [← pow_succ]

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

namespace Control

variable (A : Control D p d) {w : σ → ℕ}

def factor (p : ℝ) : ℝ≥0 := ⟨exp ((p+3)^11), (exp_pos _).le⟩

/-- The orbit and the function on cosets are definitionally identical.
Only the metric changes. -/
def rebase (T : D.Niltest w) : A.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * factor p
  norm_le := T.norm_le
  lipschitz := by
    let := A.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ht : dist (T.observable x) (T.observable y) ≤
        (T.lipBound:ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    rw [NNReal.coe_mul, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (A.original_dist_le x y) T.lipBound.coe_nonneg)

theorem rebase_eval (T : D.Niltest w) (z : σ → ℤ) :
    (A.rebase T).eval z = T.eval z := rfl

theorem rebase_norm (T : D.Niltest w) :
    (A.rebase T).normBound = T.normBound := rfl

theorem rebase_complexity {T : D.Niltest w} (h : T.ComplexityLE p) :
    (A.rebase T).ComplexityLE ((p+12)^12) := by
  have hp := A.nonneg
  have he := enlarged_budget hp
  have hh : 1 ≤ exp ((p+3)^11) := Real.one_le_exp (by positivity)
  refine ⟨A.geometry.mono _ ((le_add_of_nonneg_left hp).trans he), ?_⟩
  change Real.log (2+(T.normBound:ℝ)+(T.lipBound:ℝ)*exp ((p+3)^11)) ≤ _
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ (2+(T.normBound:ℝ)+(T.lipBound:ℝ)) * exp ((p+3)^11) := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) hh) _
    _ ≤ exp p * exp ((p+3)^11) :=
      mul_le_mul_of_nonneg_right (RationalFilteredNilmanifold.Niltest.observable_budget h)
        (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr he

end Control
end Chowla.Adapted
end

-- Chowla.Adapted.Many
/-! # Uniform adaptation across a family of terminal windows -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

open Direct Terminal Filter Ladder

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {h u : ℕ} {p q T : ℝ}

def rebased (G : Geometry s d) (A : Control G.model p d) : Geometry s d :=
  { L := G.L, model := A.model }

theorem vertical (A : Control G.model p d) (t : Nil G) :
    VerticalTest (G := rebased G A) (A.rebase t) ↔ VerticalTest (G := G) t := Iff.rfl

theorem intrinsic (A : Control G.model p d) {t : Nil G} {f : ℕ → ℂ}
    (ht : Native G h p u f t) :
    Native (rebased G A) h ((p+12)^12) u f (A.rebase t) := by
  obtain ⟨l,r,m,hl,hr,hu,hm,hb,hw⟩ := ht.data
  have hp := A.nonneg
  have hle : p ≤ (p+12)^12 :=
    (le_add_of_nonneg_right (show 0 ≤ (p+3)^11 by positivity)).trans (enlarged_budget hp)
  exact ⟨A.rebase_complexity ht.complexity, ht.norm, l,r,m,hl,hr,hu,hm,
    hb.trans (exp_le_exp.mpr hle),hw⟩

theorem geometry_of_many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p)) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V,_,hV,hg⟩ := h.data
  have hne : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hV
    exact hy.not_ge hV
  obtain ⟨u,hu⟩ := hne
  obtain ⟨_,⟨t,ht⟩,_⟩ := hg u hu
  exact ht.complexity.1

theorem many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p))
    (hp : 0 ≤ p) (hq : (p+12)^12 ≤ q) {R : ℝ} (hR : T ≤ R) :
    ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ j,
      G'.model.filtration.layer j = Submodule.span ℚ (G'.model.basis '' {i | j ≤ w i})) ∧
      D.Many R (NativeTest G' D.h q) := by
  obtain ⟨A⟩ := exists_control G.model hp (geometry_of_many hy h)
  refine ⟨rebased G A, ⟨A.weight, A.model_layers⟩, h.transfer hR ?_⟩
  rintro u f hl ⟨t,ht⟩
  exact ⟨f,⟨A.rebase t,(intrinsic A ht).mono hq⟩,hl.mono hR⟩

/-- The common adapted geometry costs a single fixed change in the
exponent, independently of the scene, dimensions, degree or input model. -/
theorem eventually_bad (a b B C : ℝ) (j s d k : ℕ) :
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        Bad D G' ((k+1)*12) := by
  filter_upwards [window, large_x.eventually (rate_comp k 12),
    log_rad_tendsto.eventually_ge_atTop 1] with D hw hq hr
  intro G h
  have hy : 0 < D.Y := by
    have hx : 0 < D.X := Nat.ceil_pos.mpr (zero_lt_one.trans hw.1.large)
    have hp : 0 < D.Q := lt_of_lt_of_le (by decide : 0 < 2) hw.1.posQ
    have hh : 0 < D.h := (pow_pos hp 20).trans_le hw.1.length
    unfold Scene.Y MarkedGraph.height MarkedGraph.position
    positivity
  have he : log (rate D.x k) + 12 = log (rate D.x k) + (↑(12:ℕ):ℝ) := by norm_num
  exact many hy h (log_nonneg (rate_ge_one hw.1.scale k))
    (by rw [he]; exact hq) (rate_mono hr (by omega))

theorem eventually_many (a b B C : ℝ) (j s d k : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d,
      D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x k))) →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        D.Many (rate D.x k') (NativeTest G' D.h (log (rate D.x k'))) :=
  ⟨(k+1)*12, eventually_bad a b B C j s d k⟩

end Chowla.Adapted
end

-- Chowla.StepDrop.Top
/-! # A top quotient with a controlled adapted basis -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)

theorem top_model {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (f : ℕ) (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s+1)) s f),
      Q.filtration = D.filtration.quotientTop ∧
      Q.lattice = D.lattice.map
        (D.filtration.quotientStepHom (D.filtration.layerIdeal (s+1)) le_rfl) ∧
      Q.GeometryComplexityLE ((p+3)^11) ∧
      MatrixBound D Q (topProjection D.filtration).toLinearMap ((p+3)^11) ∧
      ∃ w : Fin f → ℕ, ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i}) := by
  classical
  obtain ⟨A⟩ := Chowla.Adapted.exists_control D hp hD
  let I := D.filtration.layerIdeal (s+1)
  let S := {i | s+1 ≤ A.weight i}
  have hspan : I.toSubmodule = Submodule.span ℚ (A.basis '' S) := A.layers (s+1)
  let Q := D.filtration.coordinateQuotientModel A.basis A.weight A.layers I
    (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
  refine ⟨_,Q,rfl,rfl,?_,?_,quotientFinWeight A.weight S,?_⟩
  · exact D.filtration.coordinateQuotientModel_geometry A.basis A.weight A.layers I
      (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
      (by positivity) (by simpa only [Fintype.card_fin] using A.geometry.1)
      A.geometry.2.1 A.bracket
  · intro i j
    change rationalLogHeight ((quotientFinBasis A.basis I S hspan).repr
      (I.toSubmodule.mkQ (D.basis i)) j) ≤ _
    rw [quotientFinBasis, Basis.repr_reindex_apply,
      supportedQuotientBasis_repr_mk A.basis I.toSubmodule S hspan]
    exact (A.backward_height i _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  · exact D.filtration.quotientFinBasis_layers A.basis A.weight A.layers I le_rfl S hspan

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Quotient
/-! # Produce the next biased test by projection through the top layer -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem quotient_branch (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L (s+1) d) (E : RationalFilteredNilmanifold M (s+1) e)
      (T : D.Niltest wt) (U : E.Niltest wt) (p H : ℝ),
      0 ≤ p → 0 < H → U.ComplexityLE p →
      ∀ (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap),
      Function.Injective (realificationLieHom φ) → MatrixBound E D φ.toLinearMap p →
      TopInvariant D T E.filtration φ →
      ∀ (a r : D.RealGroup) (X Z : PolyGroup D.filtration.realification)
        (Y : PolyGroup E.filtration.realification),
      (∀ x, U.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) →
      traj E U = Y →
      X * push E.filtration D.filtration φ hφ Y * Z = traj D T →
      Outer D H p X Z →
      Hit (Chowla.Freeze.sample D T.observable (push E.filtration D.filtration φ hφ Y) a r) H p →
      Nonempty (Branch D T H ((p+C)^C)) := by
  obtain ⟨b,hb,hdes⟩ := descent.{u,u} s
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + 3)^11 + Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E T U p H hp hH hU
    φ hφ hinj hm hinv a r X Z Y hobs hy hx ho hh
  obtain ⟨f,Q,hQF,hQL,hQ,hπ,w,hw⟩ := top_model E hp hU.1
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
  let π := topProjection E.filtration
  have hf : Filtered E.filtration Q.filtration π.toLinearMap := by
    rw [hQF]
    exact topProjection_filtered E.filtration
  have hcover : Q.lattice ≤ E.lattice.map (NilpotentLieBCHGroup.mapOfSteps π) := by
    rw [hQL]
    exact le_rfl
  have hkernel : ∀ z ∈ (groupMap Q E.filtration π).ker, ∀ x,
      U.observable (QuotientGroup.mk (z*x)) = U.observable (QuotientGroup.mk x) := by
    intro z hz
    apply frozen_invariant D E T U φ hφ hinv a r hobs
    apply (realification_mkQ_eq_zero_iff (E.filtration.layerIdeal (s+1)).toSubmodule z.coord).mp
    exact congrArg (fun x : Q.RealGroup => x.coord) (MonoidHom.mem_ker.mp hz)
  let v := (p+3)^11
  have hpv : p ≤ v := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hv := hp.trans hpv
  obtain ⟨S,hS,ht,hob⟩ := hdes E Q π hf (lieQuotientMap_surjective _) hcover U v hv
    (hU.mono hpv) hQ hπ hkernel
  have hcost' : (v+b)^b ≤ (p+C)^C := by
    simpa [v,Polynomial.eval₂_pow] using hcost p hp
  have hv' := (growth hb hv).trans hcost'
  have hp' := hpv.trans hv'
  have hse (x : E.RealGroup) :
      S.observable (QuotientGroup.mk (groupMap Q E.filtration π x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) :=
    (hob x).trans (hobs x)
  rw [hy] at ht
  obtain ⟨i,t,n,hi,htp,ht',hn,hn',hbias⟩ := hh.mono hH hp'
  have hsig : Bias Q S i t n ((p+C)^C) := by
    unfold Bias
    have hval (j : ℕ) : S.eval (fun _ => (i:ℤ) + (t:ℤ)*j) =
        Chowla.Freeze.sample D T.observable
          (push E.filtration D.filtration φ hφ Y) a r (i+t*j) := by
      simpa only [Nat.cast_add,Nat.cast_mul] using
        sample_descends D E Q φ π hφ hf T S a r Y ht hse (i+t*j)
    simp only [hval]
    exact hbias
  exact ⟨{
    M := M, e := e, E := E, cost := hU.1.mono E hp'
    f := f, Q := Q, top := hQF, w := w, adapted := hw
    φ := φ, filtered := hφ, inj := hinj, embedding := hm.mono E D hp'
    projection := hπ.mono E Q hv'
    S := S, complexity := hS.mono hcost'
    a := i, q := t, n := n, shift := by simpa using hi
    pos := htp, stride := ht', lower := hn, upper := hn', bias := hsig
    left := a, right := r, obs := hse
    Y := Y, curve := ht, X := X, Z := Z
    outer := ho.mono D hH hp', exactness := hx
  }⟩

end Chowla.StepDrop
end
end

-- Chowla.MarkedGraph.Branches
/-! # Putting the vertical reduction on the terminal scale -/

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

variable {s d k : ℕ} {G : Geometry s d}

/-- A nonabelian outcome cannot occur in step zero or one. -/
theorem step_two_of_nonabelian (hna : ¬ ∀ x y : G.L, ⁅x,y⁆ = 0) : 2 ≤ s := by
  by_contra! hl
  apply hna
  intro x y
  have hx : x ∈ G.model.filtration.layer 1 := by simp [G.model.filtration.one_eq_top]
  have hy : y ∈ G.model.filtration.layer 1 := by simp [G.model.filtration.one_eq_top]
  have hxy : ⁅x,y⁆ ∈ G.model.filtration.layer (1+1) := G.model.filtration.lie_mem hx hy
  have ht : ⁅x,y⁆ ∈ G.model.filtration.layer (s+1) :=
    G.model.filtration.antitone (by omega) hxy
  rw [G.model.filtration.terminal,Submodule.mem_bot] at ht
  exact ht

/-- The scalar other is stated at positive degree even in step zero. -/
def ScalarBlocks (D : Scene) (s k : ℕ) : Prop :=
  D.Many (rate D.x k)
    (fun u f => ∃ P, Abelian.Test (s+1) D.h u (rate D.x k) P f)

def VerticalBlocks (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (rate D.x k)
    (fun u f => ∃ T : Nil G, Native G D.h (log (rate D.x k)) u f T ∧ VerticalTest T)

private theorem vertical_blocks_of {p : ℝ} (hp : p ≤ log (rate D.x k))
    (h : D.Many (exp p)
      (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧ VerticalTest T)) :
    VerticalBlocks D G k := by
  have ht : exp p ≤ rate D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (rate_pos ..))
  refine h.transfer ht ?_
  rintro u f hl ⟨T,hT,hv⟩
  exact ⟨f,⟨T,hT.mono hp,hv⟩,hl.mono ht⟩

private theorem drop_of {p : ℝ} (hp : p ≤ log (rate D.x k))
    (h : ∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE p ∧
      D.Many (exp p) (NativeTest E D.h p)) : Drop D d s k := by
  obtain ⟨n,hn,E,_,hm⟩ := h
  have ht : exp p ≤ rate D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (rate_pos ..))
  refine ⟨s,n,le_rfl,hn,E,Scene.Many.transfer hm ht ?_⟩
  rintro u f hl ⟨T,hT⟩
  exact ⟨f,⟨T,hT.mono hp⟩,hl.mono ht⟩

private theorem scalar_blocks_of {p : ℝ} (hp : p ≤ log (rate D.x k))
    (h : D.Many (exp p) (fun u f => ∃ P, Abelian.Test s D.h u (exp p) P f)) :
    ScalarBlocks D s k := by
  have ht : exp p ≤ rate D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (rate_pos ..))
  refine h.transfer ht ?_
  rintro u f hl ⟨P,hP⟩
  exact ⟨f,⟨P,⟨hP.degree.trans (Nat.le_succ _),(hP.mono ht).data⟩⟩,hl.mono ht⟩

/-- Growth of the terminal rates absorbs all losses from selecting
a vertical component, with an explicit change in the exponent. -/
theorem vertical_blocks (a b B C : ℝ) (j s F k : ℕ) (hk : 1 ≤ k) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      Bad D G k →
      ScalarBlocks D s ((k+1)*F) ∨ Drop D d s ((k+1)*F) ∨
      ((¬ ∀ x y : G.L, ⁅x,y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
        G.model.GeometryComplexityLE (log (rate D.x ((k+1)*F))) ∧
        VerticalBlocks D G ((k+1)*F)) := by
  filter_upwards [window,log_rad_tendsto.eventually_ge_atTop 1,
    large_x.eventually (rate_comp k F)] with D hw hr hbound
  intro d G h
  have hy := Scene.y_pos hw.1
  have hgeom := Adapted.geometry_of_many hy
    (show D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x k))) from h)
  have hp : 1 ≤ log (rate D.x k) := by
    rw [rate,Real.log_exp]
    exact one_le_pow₀ hr
  have he : D.Many (exp (log (rate D.x k))) (NativeTest G D.h (log (rate D.x k))) := by
    rw [Real.exp_log (rate_pos ..)]
    exact h
  rcases hred hp hw.1.h_pos hy hgeom he with hab|hd|⟨hna,hcent,hvert⟩
  · exact .inl (scalar_blocks_of hbound hab)
  · exact .inr (.inl (drop_of hbound hd))
  · have hk' : k ≤ (k+1)*F := by
      have hm := Nat.mul_le_mul_left (k+1) (show 1 ≤ F by omega)
      omega
    have hg := hgeom.mono G.model (Real.log_le_log (rate_pos ..) (rate_mono hr hk'))
    exact .inr (.inr ⟨hna,hcent,hg,vertical_blocks_of hbound hvert⟩)

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Orbit
/-! # The terminal graph for periodically weighted nilsequences -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open OAI.Erdos3 Direct
open scoped TensorProduct

theorem NativeTest.piece {s d h z : ℕ} {G : Geometry s d} {p : ℝ} {f : Word}
    (ht : NativeTest G h p z f) :
    ∃ u, NativeWord s p u ∧ Piece (exp p) u f := by
  obtain ⟨T,ht⟩ := ht
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := ht.data
  exact ⟨fun n => T.eval (fun _ => n),⟨d,G,T,ht.complexity,ht.norm,rfl⟩,
    l,r,m,hm,hb,ψ,hper,hunit,he⟩

/-- Uniform bounds for a conjugated product on arbitrary affine inputs. -/
def NativeDetector (s : ℕ) : Prop :=
  ∃ c A : ℕ, 2 ≤ A ∧ ∀ {p q : ℝ}, 2 ≤ p → (p+A)^A ≤ q →
    ∀ {u v : ℤ → ℂ}, NativeWord s p u → NativeWord s p v →
    ∀ a b x : ℕ, CyclicWitness s c q (productWord u v a b x)

theorem intrinsic_graph_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (rate D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) := by
  obtain ⟨c,A,hA,hword⟩ := hdet
  let l := max (k+3) ((t+2)*A)
  have hA' : 1 ≤ A := by omega
  have hle : t+1 ≤ (t+2)*A := by
    have h₁ := Nat.mul_le_mul_left (t+2) hA'
    omega
  filter_upwards [graph ha hb hB hC j s c k l hs hk (le_max_left _ _),
    log_rad_tendsto.eventually_ge_atTop 2, large_x.eventually (rate_comp (t+1) A)]
    with D hgraph hr hc
  intro d G V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  have hr' : 1 ≤ log (R D.x) := by linarith only [hr]
  have hmon : log (rate D.x t) ≤ log (rate D.x (t+1)) :=
    Real.log_le_log (rate_pos ..) (rate_mono hr' (by omega))
  have hlow : 2 ≤ log (rate D.x (t+1)) := by
    rw [rate,Real.log_exp]
    exact hr.trans (le_self_pow₀ hr' (by omega))
  obtain ⟨u,hu,he⟩ := (hmodel i).piece
  obtain ⟨v,hv',he'⟩ := (hmodel n).piece
  apply he.allowed he'
  · apply hword hlow _ (hu.mono hmon) (hv'.mono hmon)
    apply hc.trans
    rw [rate,Real.log_exp]
    exact pow_le_pow_right₀ hr' (le_max_right _ _)
  · intro m
    rw [productWord,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.bound _)).trans (hv'.bound _)
  · rw [Real.exp_log (rate_pos ..)]
    exact (rate_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (rate_mono hr' (hle.trans (le_max_right _ _)))

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Compare
/-! # Simultaneous subgroup comparisons on the terminal graph -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open OAI.Erdos3 Direct
open scoped TensorProduct

/-- The same comparison budget works on every edge. It remains valid
after arbitrary edge deletions. -/
def Comparisons {s d : ℕ} {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Pair.Compared G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (rate D.x l))

theorem Comparisons.sub {s d l : ℕ} {ι : Type*} {G : Geometry s d}
    {z : ι → ℕ} {T : ι → Nil G} {E E' : Lift.Edges ι}
    (h : Comparisons D G z T E l) (he : E' ≤ E) :
    Comparisons D G z T E' l :=
  fun {i n _ _} h' => h (he i n h')

theorem graph_comparisons (hb : 0 < b) (j s A k : ℕ) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} {ι : Type*} [Fintype ι]
      {z : ι → ℕ} {f : ι → Word} {E : Lift.Edges ι} (T : ι → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      (∀ i, Native G D.h (log (rate D.x k)) (z i) (f i) (T i)) →
      (∀ i, VerticalTest (T i)) → Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
        Comparisons D G z T E ((k+1)*A) := by
  filter_upwards [scene_scale,comparison_budget hb A k hk] with D hs hbudget
  obtain ⟨hl,he,hw,ht⟩ := hbudget
  intro d G ι _ z f E T w hadapt hn hv hg i n p q hed
  have hq := (hg.positions.band q (hg.positions.labels hed).2).1
  have hp := hc w hadapt (hn i) (hn n) (hv i) (hv n) hs.qpos hq hl he hw (hg.large hed)
  exact hp.mono (zero_lt_one.trans_le hs.wide) ht

/-- Combine vertex extraction and the comparison on every retained edge.
The graph threshold and comparison budget are independent of dimension. -/
theorem intrinsic_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k+3)*A) := by
  filter_upwards [intrinsic_graph_of ha hb hB hC j s k k hs hk hdet,
    graph_comparisons (show 0 < b by linarith only [hb]) j s A (k+2) (by omega) hc,
    log_rad_tendsto.eventually_ge_atTop 1] with D hg ht hr
  intro d G V f T w hadapt hV hy hl hn hv
  obtain ⟨E,hE⟩ := hg (G:=G) V f hV hy hl (fun i => ⟨T i,hn i⟩)
  have hmono := Real.log_le_log (rate_pos D.x k) (rate_mono hr (show k ≤ k+2 by omega))
  exact ⟨E,hE,ht T w hadapt (fun i => (hn i).mono hmono) hv hE⟩

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Many
/-! # Passing from many vertically nontrivial tests to comparison data -/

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

/-- The subgroup comparison is simultaneous for the chosen tests.
Any additional property of the selected observables passes through unchanged. -/
theorem many_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      ∀ (P : Nil G → Prop), (∀ T, P T → VerticalTest T) →
      D.Many (rate D.x k)
        (fun u f => ∃ t : Nil G, Native G D.h (log (rate D.x k)) u f t ∧ P t) →
      ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
        Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ rate D.x k * V.card ∧
        (∀ i : V, D.Large (rate D.x k) i.val (f i)) ∧
        (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) ∧
        (∀ i, P (T i)) ∧
        Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) ∧
        Comparisons D G (fun i : V => i.val) T E ((k+3)*A) := by
  filter_upwards [intrinsic_comparisons_of ha hb hB hC j s A k hs hk hc hdet] with D h
  intro d G w hw P hv hm
  obtain ⟨V,hV,hy,ht⟩ := hm.data
  choose f hf using fun i : V => ht i.val i.property
  choose T hT using fun i => (hf i).1
  have hlarge := fun i => (hf i).2
  have hintrinsic := fun i => (hT i).1
  have hP := fun i => (hT i).2
  obtain ⟨E,hg,he⟩ := h (G:=G) V f T w hw hV hy hlarge hintrinsic (fun i => hv _ (hP i))
  exact ⟨V,f,T,E,hV,hy,hlarge,hintrinsic,hP,hg,he⟩

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Cases
/-! # The three cases for a large family of terminal orbit tests -/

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

variable {s d : ℕ}

/-- Data for the last (one-dimensional center) case. All edge
comparisons use the same observables as the original vertex scores. -/
structure VerticalGraph (D : Scene) (G : Geometry s d) (K A : ℕ) : Prop where
  step : 2 ≤ s
  nonabelian : ¬ ∀ x y : G.L, ⁅x,y⁆ = 0
  center : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1
  geometry : G.model.GeometryComplexityLE (log (rate D.x K))
  adapted : ∃ w : Fin d → ℕ, ∀ j,
    G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})
  data : ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ rate D.x K * V.card ∧
    (∀ i : V, D.Large (rate D.x K) i.val (f i)) ∧
    (∀ i : V, Native G D.h (log (rate D.x K)) i.val (f i) (T i)) ∧
    (∀ i, VerticalTest (T i)) ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (K+2)) ∧
    Comparisons D G (fun i : V => i.val) T E ((K+3)*A)

/-- On an adapted geometry the abelian, smaller-dimension and
nonabelian cases all have an explicit exponent. -/
theorem adapted_cases (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A F k : ℕ) (hk : 1 ≤ k) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Bad D G k →
      ScalarBlocks D s ((k+1)*F) ∨ Drop D d s ((k+1)*F) ∨ VerticalGraph D G ((k+1)*F) A := by
  have hbranches := vertical_blocks a b B C j s F k hk hF hred
  by_cases hs : 1 ≤ s
  · have hK : 1 ≤ (k+1)*F := Nat.mul_pos (Nat.succ_pos _) (by omega)
    filter_upwards [hbranches, many_comparisons_of ha hb hB hC j s A ((k+1)*F)
      hs hK hc hdet] with D hbranch hg
    intro d G w hw hbad
    rcases hbranch hbad with hab|hd|⟨hna,hcent,hgeom,hvert⟩
    · exact .inl hab
    · exact .inr (.inl hd)
    · exact .inr (.inr ⟨step_two_of_nonabelian (G:=G) hna,hna,hcent,hgeom,⟨w,hw⟩,
        hg (G:=G) w hw (VerticalTest (G:=G)) (fun _ h => h) hvert⟩)
  · filter_upwards [hbranches] with D hbranch
    intro d G w hw hbad
    rcases hbranch hbad with hab|hd|⟨hna,_⟩
    · exact .inl hab
    · exact .inr (.inl hd)
    · have := step_two_of_nonabelian (G:=G) hna
      omega

/-- This version first replaces the model by an adapted one, without
changing the step or dimension. -/
theorem vertical_cases (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s d A F k : ℕ) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    let K := ((k+1)*12+1)*F
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ScalarBlocks D s K ∨ Drop D d s K ∨ ∃ G' : Geometry s d, VerticalGraph D G' K A := by
  dsimp only
  filter_upwards [Adapted.eventually_bad a b B C j s d k,
    adapted_cases ha hb hB hC j s A F ((k+1)*12) (by omega) hF hred hc hdet]
    with D ht hg
  intro G h
  obtain ⟨G',⟨w,hw⟩,h'⟩ := ht G h
  exact (hg (G:=G') w hw h').imp_right (Or.imp_right (fun h => ⟨G',h⟩))

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Affine
/-! # Extending a local pair along an affine prime row -/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add add_one_le_exp)
open scoped TensorProduct
namespace Chowla.LocalLift
open Transport (Quality Slow SmallGrid affineCost progression)

private lemma wrapped_read {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (z : Transport.Orbit D.filtration.realification)
    (i : ℕ) :
    (QuotientGroup.mk (Freeze.valAt D i (Transport.wrap D.filtration z)) : D.Space) =
      OrbitNet.point D.filtration.realification D.realLattice z i := by
  simp only [Freeze.valAt,Transport.wrap,MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_ofClass,MulEquiv.symm_apply_apply,OrbitNet.point]

/-- Extend the slow factor by inverse substitution. For the rational factor only
the residual in the projection kernel is reindexed modulo its short period. -/
theorem affine_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M} {u : ℝ},
      1 ≤ u → ∀ (A : Data D B π k u) (P H p : ℕ), 0 < H → exp ((u+C)^C) < P →
      p ∈ Law.primes P → ∀ (b : Fin p) (a r : Transport.Orbit D.filtration.realification)
      (Y : ℕ), (Y:ℝ) ≤ exp u → Quality D.filtration D.basis H Y a r →
      ∀ (x y : Transport.Orbit B.filtration.realification),
      A.orbit.π a = progression B.filtration.realification p b x →
      A.orbit.π r = progression B.filtration.realification p b y →
      ∀ r₀ : Transport.Orbit D.filtration.realification, A.orbit.π r₀ = y →
      SmallGrid D.filtration D.basis u r₀ →
      ∃ a' r', A.orbit.π a' = x ∧ A.orbit.π r' = y ∧ A.affine.line b a' = a ∧
      (∀ i, A.orbit.read (A.affine.line b r') i = A.orbit.read r i) ∧ ∃ X : ℕ,
      (X:ℝ) ≤ exp ((u+C)^C) ∧ Quality D.filtration D.basis (↑(P*H):ℝ) X a' r' := by
  obtain ⟨K,hK,hgrid⟩ := Transport.period_extension s
  obtain ⟨J,hJ,hperiod⟩ := Freeze.exists_period s
  let W := (s+1)*2^s*4^s
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C K)^K + Polynomial.C J)^J +
    Polynomial.C W + Polynomial.X
  obtain ⟨C,hC,hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e k D B π u hu A P H p hH hP hp b a r Y hY hQ x y ha hr r₀ hr₀ h₀
  have hu₀ := zero_le_one.trans hu
  have hbig : ((u+K)^K + J)^J + W + u ≤ (u+C)^C := by
    simpa only [R,Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
      Nat.coe_castRingHom] using hbud u hu₀
  have hKbig : u ≤ (u+K)^K :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hJbig : (u+K)^K ≤ ((u+K)^K + J)^J :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ ((hu.trans hKbig).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hcost : ((u+K)^K + J)^J ≤ (u+C)^C := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hP' : 0 < P := Nat.cast_pos.mp ((exp_pos _).trans hP)
  obtain ⟨hs,q,hq,hqY,hg⟩ := hQ
  obtain ⟨a',hax,ha',hs'⟩ := A.affine.smooth b
    (bound := Slow D.filtration D.basis ((P:ℝ)*H) (affineCost s Y))
    ha (Transport.progression_injective B.filtration.realification p b)
    ⟨Transport.reverse D.filtration.realification p b a, Transport.progression_reverse b a,
      hs.inverse_progression (Nat.one_le_cast.mpr hH) hP' hp b⟩
  have hsmall : SmallGrid D.filtration D.basis u r :=
    ⟨q,hq,(Nat.cast_le.mpr hqY).trans hY,hg⟩
  let z := (progression D.filtration.realification p b r₀)⁻¹ * r
  obtain ⟨⟨m,hm,hmB,hmz⟩,hres⟩ := hgrid D A.source h₀ hsmall b
  obtain ⟨t,ht,htB,hcos⟩ := hperiod D ((u+K)^K) (hu.trans hKbig)
    (A.source.mono _ hKbig) m hm hmB
  have htp : t < p := Nat.cast_lt.mp <| htB.trans_lt <| (exp_le_exp.mpr hcost).trans_lt
    (hP.trans_le (Nat.cast_le.mpr (Law.mem_primes.mp hp).1.1))
  have hread : ∀ n m, n ≡ m [MOD t] → A.orbit.read z n = A.orbit.read z m := by
    intro n m hnm
    have he := hcos (Transport.wrap D.filtration z) (Transport.wrapped_grid.mp hmz) n m hnm
    rw [wrapped_read,wrapped_read] at he
    exact he
  obtain ⟨r',hry,hr',q',hq',hqB,hg'⟩ := A.affine.rational b
    (bound := SmallGrid D.filtration D.basis ((u+K)^K))
    (Law.mem_primes.mp hp).2 hr r₀ hr₀ z rfl ht htp hread (fun a _ c _ => hres a c)
  refine ⟨a',r',hax,hry,ha',hr',max (affineCost s Y) q',?_,?_,q',hq',le_max_right _ _,hg'⟩
  · rw [Nat.cast_max]
    refine max_le ?_ (hqB.trans (exp_le_exp.mpr (hJbig.trans hcost)))
    have hW : (W:ℝ) + u ≤ (u+C)^C := by linarith
    apply le_trans _ (exp_le_exp.mpr hW)
    have he : affineCost s Y = W*Y := by unfold affineCost W; rw [mul_right_comm _ Y]
    rw [he,Nat.cast_mul,exp_add]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) hY
      (Nat.cast_nonneg _) (exp_pos _).le
  · rw [Nat.cast_mul]
    exact hs'.mono (le_max_left _ _)

end Chowla.LocalLift
end
end

-- Chowla.Terminal.Linked
/-! # Automorphism comparisons for the retained edges -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

/-- A comparison where the middle subgroup identifies the two
projections through one rational Lie automorphism. -/
def Linked (G : Geometry s d) (h u v p q : ℕ) (A T : Nil G) (H r : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Split (square G) g K H r ∧ Aligned G g false b q A ∧ Aligned G g true b p T ∧
      ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8) ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r+2)^8)

def Links {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Linked G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (rate D.x l))

end Chowla.Terminal
end
end

-- Chowla.Minimax.Rebase
/-! # Starting a lift step in a basis adapted to the filtration

Changing the basis leaves the lattice and polynomial trajectories
unchanged. We estimate the new matrix of the projection in the source
coordinates and enlarge the allowed Lipschitz constant and test budget
once. The target model and the child list stay exactly the same.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add one_le_exp_iff add_one_le_exp)
open scoped TensorProduct

namespace Chowla.Minimax
open LocalLift Law
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {d e s k Q : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

private theorem adapted_height (A : Data D B π k p) (hp : 2 ≤ p)
    (R : Adapted.Control D p d) (i : Fin e) (j : Fin d) :
    rationalLogHeight (B.basis.repr (π (R.model.basis j)) i) ≤ (p+3)^14 := by
  have h : p ≤ p+1 := by linarith
  have hb := linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap
    (by linarith : 0 ≤ p+1) (by rw [Fintype.card_fin]; exact A.source.1.trans h)
    (fun j i => (A.height i j).trans h) (R.model.basis j) (R.forward_height j) i
  rw [show p+1+2 = p+3 by ring] at hb
  exact hb.trans (pow_le_pow_right₀ (by linarith) (by decide))

private theorem budget_cost (hp : 2 ≤ p) (hq : (Q:ℝ) ≤ exp p) :
    ((Q * (⌈exp ((p+3)^11)⌉₊ + 1) : ℕ):ℝ) ≤ exp ((p+3)^14) := by
  have h : 1 ≤ p+3 := by linarith
  have h₀ : 0 ≤ (p+3)^11 := by positivity
  have h₁ : 1 ≤ exp ((p+3)^11+1) := one_le_exp_iff.mpr (by linarith)
  have h₂ : (⌈exp ((p+3)^11)⌉₊:ℝ) + 1 ≤ exp ((p+3)^11+2) := by
    rw [show (p+3)^11+2 = (p+3)^11+1+1 by ring,exp_add _ 1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (exp_pos _).le)
    linarith only [h₁, ceil_exp_le_exp_add_one h₀]
  push_cast
  refine (mul_le_mul hq h₂ (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add]
  have hz : p+3 ≤ (p+3)^11 := le_self_pow₀ h (by decide)
  apply exp_le_exp.mpr
  calc
    _ ≤ 2*(p+3)^11 := by linarith
    _ ≤ (p+3)*(p+3)^11 := mul_le_mul_of_nonneg_right (by linarith) h₀
    _ = (p+3)^12 := by ring
    _ ≤ _ := pow_le_pow_right₀ h (by decide)

private theorem step_dist {G : Type*} {J : Type*} {X : Type*} [Group G] [Group J] (Z : Orbit G J X)
    (d' : X → X → ℝ) (nn : ∀ x y, 0 ≤ d' x y)
    (K : ℕ) (hd : ∀ x y, Z.d x y ≤ K * d' x y)
    (l : Transport.Action G) (g : G) (P N Q : ℕ) :
    let Z' : Orbit G J X := {Z with d := d', nonneg := nn}
    ∀ gap loss m A₁,
      (Z'.problem l g N (Q*(K+1))).Step (primes P) N gap loss m A₁ →
      (Z.problem l g N Q).Step (primes P) N gap loss m A₁ := by
  intro Z'
  rintro gap loss m A₁ ⟨E,hE,S,hS,hA,htr⟩
  refine ⟨E,hE,S,hS,hA,?_⟩
  intro q b hb F hF u hu
  have hd' : Distortion N 1 K Z.d d' (fun _ x => x) := by
    intro n _ j _ _ x y
    exact (hd x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _))
  have hK : Q ≤ Q * (K+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  have hF' : LocalSieve.Allowed N (Q * (K+1)) d' F :=
    pullback (d:=Z.d) hF (fun _ x => x) Nat.one_pos nn hd'
      ((Nat.mul_one _).trans_le hK) le_rfl
  exact htr q b hb F hF' u hu

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem rebase (A : Data D B π k p) (hp : 2 ≤ p) {g} (hg : g ∈ A.orbit.π.range)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp p) (P H : ℕ) :
    ∃ D' : RationalFilteredNilmanifold L s d, ∃ w : Fin d → ℕ,
      (∀ j, D'.filtration.layer j = Submodule.span ℚ (D'.basis '' {i | j ≤ w i})) ∧
      ∃ A' : Data D' B π k ((p+3)^14), ∃ Q' : ℕ, 1 ≤ Q' ∧
        (Q':ℝ) ≤ exp ((p+3)^14) ∧ g ∈ A'.orbit.π.range ∧
        ∀ gap loss m A₁,
          (A'.orbit.problem (Transport.progression B.filtration.realification)
            g (P*H) Q').Step (primes P) (P*H) gap loss m A₁ →
          (A.orbit.problem (Transport.progression B.filtration.realification)
            g (P*H) Q).Step (primes P) (P*H) gap loss m A₁ := by
  obtain ⟨R⟩ := Adapted.exists_control D (by linarith) A.source
  have h : 1 ≤ p+3 := by linarith
  have h₀ : p ≤ (p+3)^14 := (by linarith : p ≤ p+3).trans (le_self_pow₀ h (by decide))
  let A' : Data R.model B π k ((p+3)^14) :=
    ⟨R.geometry.mono _ (pow_le_pow_right₀ h (by decide)), A.target.mono _ h₀,
      adapted_height A hp R, A.layers, A.kernel⟩
  let K := ⌈exp ((p+3)^11)⌉₊
  have hK : Q ≤ Q * (K+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  refine ⟨R.model,R.weight,R.model_layers,A',Q * (K+1),hQ.trans hK,
    budget_cost hp hq,hg,?_⟩
  have hd (x y : D.Space) : A.orbit.d x y ≤ K * A'.orbit.d x y :=
    (R.original_dist_le x y).trans (mul_le_mul_of_nonneg_right
      (Nat.le_ceil _) (A'.orbit.nonneg x y))
  exact step_dist A.orbit A'.orbit.d A'.orbit.nonneg K hd
    (Transport.progression B.filtration.realification) g P (P*H) Q

end Chowla.Minimax
end
end

-- Chowla.Minimax.Schedule
/-! # From the finite product comparison to both scales

For fixed accuracy the reference length for the comparison theorem can
be chosen as the fifth power of the logarithm of the prime scale. At the
later levels the original base length works uniformly for all levels.
-/

noncomputable section
noncomputable section
open Finset Real Filter

namespace Chowla.Minimax
open Wave Law
open Ladder (triple)

variable {A : Source} {G : TestFamily} {allow : Geometries}

def Nested (allow : Geometries) : Prop :=
  ∀ s : ℕ, ∀ q r : ℝ, q ≤ r → ∀ B, allow s q B → allow s r B

namespace Catalogue

variable (C : Catalogue A)

def Schedule (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (d e : ℕ), 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
    let p := exp ((q+d)^d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ log P →
      exp ((p+e)^e) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, allow s q (R i)) → ∀ i,
        (Track.bundle R).Comparison (C.space i) (primes P) (P*H)
          (exp q) C.lip (1/T) (1/T)

private theorem sparse_larger {q r : ℝ} (hq : 2 ≤ q) (hr : q ≤ r) :
    (sparseSize (exp (-q)):ℝ) ≤ 5 * exp (2*r) :=
  (sparseSize_exp (by linarith : 0 ≤ q)).trans <|
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hr])) (by norm_num)

theorem small_geometry (hn : Nested allow) (h : C.Schedule allow) :
    C.SmallGeometry allow := by
  intro s hs q hq κ hκ
  obtain ⟨d,e,hd,he⟩ := h s hs
  let M := Fintype.card C.ι
  let T : ℝ := tolerance q κ M
  let r := max q T
  have hr : q ≤ r := le_max_left _ _
  have hr' := hq.trans hr
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (show 1 ≤ tolerance q κ M from tolerance_pos q hκ M)
  have hT' : T ≤ exp (exp ((r+d)^d)) := (le_max_right q T).trans <|
    (enlarge_size hd hr').trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨1,?_⟩
  filter_upwards [small_room (exp ((exp ((r+d)^d)+e)^e))] with H hH
  intro P hp hu R hR i
  obtain ⟨H₀,h₁,h₂,h₃,h₄,h₅⟩ := hH P hp hu
  exact comparison_reduce (M:=M) hκ hr
    (he hr' (sparse_larger hq hr) P H₀ H T h₁ h₂ hT hT' h₃ h₄ h₅ R
      (fun j => hn s q r hr _ (hR j)) i)

theorem large_geometry (hn : Nested allow) (h : C.Schedule allow) :
    C.LargeGeometry allow := by
  intro s hs
  obtain ⟨d,e,hd,he⟩ := h s hs
  let M := Fintype.card C.ι
  let K := 80*((M:ℝ)+1)+1
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨a,ha,ht⟩ := tower_room hd e hK
  refine ⟨a,ha,?_⟩
  filter_upwards [ht,base_square,eventually_ge_atTop 1] with H hH hbase h₀
  intro B hb hl hu j _ q hq hqa R hR i
  let r := K+3*q
  have hr : q ≤ r := by unfold r; linarith only [hq,hK]
  have hr' := hq.trans hr
  let T : ℝ := tolerance q (exp (2*q)) M
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (show 1 ≤ tolerance q (exp (2*q)) M from tolerance_pos q (exp_pos _) M)
  have hT' : T ≤ exp (exp ((r+d)^d)) :=
    (tolerance_exp (by linarith only [hq] : 0 ≤ q) M).trans (exp_le_exp.mpr (enlarge_size hd hr'))
  have hh := hu.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h₀ : (1:ℝ) ≤ H) (by norm_num : (1/10:ℝ) ≤ 1/5))
  exact comparison_reduce (M:=M) (exp_pos _) hr
    (he hr' (sparse_larger hq hr) B H (H*B^j) T (hbase _ hb hl)
      (Nat.le_mul_of_pos_right _ (pow_pos hb _)) hT hT' hh hl (hH q hq hqa) R
      (fun k => hn s q r hr _ (hR k)) i)

theorem estimates {s : ℕ} (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hm : Modeled G allow) (hn : Nested allow) (h : C.Schedule allow) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  approximations hs hA hinv hmono (C.small_lift hm (C.small_geometry hn h))
    (C.large_lift hm (C.large_geometry hn h))

end Catalogue
end Chowla.Minimax
end
end

-- Chowla.Minimax.Branches
/-! # Gathering all the branches in a single step

The prime exception cost and the list of children are both multiplied
by the number of possible rational subgroups. The quotient contributes
one more child, and does not add any prime exceptions.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Minimax
open LocalLift Law

universe u
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : Problem.{u}} {P N T c M : ℕ} {gap p : ℝ} {A : Problem.{u} → Prop}

def subgroupBudget (p : ℝ) : ℕ := ⌊exp ((p+4)^4)⌋₊

theorem subgroupBudget_le (p : ℝ) : (subgroupBudget p : ℝ) ≤ exp ((p+4)^4) :=
  Nat.floor_le (exp_pos _).le

theorem subgroup_branches (B : RationalFilteredNilmanifold L s d) (v : L)
    (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) (R : LieSubalgebra ℚ L → D.Case)
    (h : ∀ K, StepDrop.Small B K p → v ∉ K → D.Branch P N gap T c M A (R K)) :
    D.Branch P N gap T (subgroupBudget p * c) (subgroupBudget p * M) A
      (fun q b F u => ∃ K, StepDrop.Small B K p ∧ v ∉ K ∧ R K q b F u) := by
  obtain ⟨S,hS,hmem⟩ := subgroups B v hp hd
  have hcard : Fintype.card S ≤ subgroupBudget p := by
    rw [Fintype.card_coe]
    exact Nat.le_floor hS
  obtain ⟨E,hE,he,U,hU,hA,ht⟩ :=
    Problem.Branch.collect (fun K : S => R K.val) (fun K => by
      obtain ⟨hs,hv⟩ := (hmem K.val).mp K.property
      exact h K.val hs hv)
  refine ⟨E,hE,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)),
    U,hU.trans (Nat.mul_le_mul_right _ hcard),hA,?_⟩
  rintro q hq hqe b F hF u hu ⟨K,hs,hv,hr⟩
  exact ht q hq hqe b F hF u hu ⟨⟨K,(hmem K).mpr ⟨hs,hv⟩⟩,hr⟩

theorem real_step {t : ℝ} {R : D.Case} (h : D.Branch P N gap T c M A R)
    (ht : 0 < t) (hT : 0 < T) (he : 2*t*c ≤ T)
    (hall : ∀ q ∈ primes P, ∀ (b : Fin q) F, D.allowed F →
      ∀ u ∈ D.localLifts q b, R q b F u) :
    D.Step (primes P) N gap (1 / (2*t)) M A := by
  obtain ⟨E,_,hn,U,hU,hA,h⟩ := h
  refine ⟨Problem.bad (primes P) E, ?_, U, hU, hA, ?_⟩
  · refine (Problem.fraction_bad ..).trans ?_
    rcases (primes P).card.eq_zero_or_pos with hz|hz
    · simp [hz,ht.le]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity),one_mul,mul_comm]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < T by positivity)
    calc
      _ = 2*t*(T*E.card) := by ring
      _ ≤ 2*t*(c*(primes P).card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
      _ ≤ _ := by rw [← mul_assoc (2*t)]; exact mul_le_mul_of_nonneg_right he (by positivity)
  · intro q b hb F hF u hu
    have hne : q.val ∉ E := fun hin => hb (by simp [Problem.bad, hin])
    exact h _ q.property hne b F hF u hu (hall _ q.property b F hF u hu)

theorem subgroup_step (B : RationalFilteredNilmanifold L s d) (v : L)
    (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) {R₀ : D.Case} (R : LieSubalgebra ℚ L → D.Case)
    (hq : D.Branch P N gap T 0 1 A R₀)
    (h : ∀ K, StepDrop.Small B K p → v ∉ K → D.Branch P N gap T c M A (R K))
    {t : ℝ} (ht : 0 < t) (hT : 0 < T) (he : 2*t*((subgroupBudget p:ℝ) * c) ≤ T)
    (hall : ∀ q ∈ primes P, ∀ (b : Fin q) F, D.allowed F →
      ∀ u ∈ D.localLifts q b, R₀ q b F u ∨
        ∃ K, StepDrop.Small B K p ∧ v ∉ K ∧ R K q b F u) :
    D.Step (primes P) N gap (1 / (2 * (t:ℝ))) (1 + subgroupBudget p * M) A := by
  have hb := hq.pair (subgroup_branches B v hp hd R h)
  rw [zero_add] at hb
  exact real_step hb ht hT (by simpa only [Nat.cast_mul] using he) hall

end Chowla.Minimax
end
end

-- Chowla.Minimax.Factors
/-! # From the subgroup criterion to local factors

Membership of the middle polynomial in a rational subgroup is used
coefficient by coefficient. On the restricted subgroup the image of
each layer is exactly the intersection with the original layer.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Real (exp)
open scoped TensorProduct
namespace Chowla.Minimax
open LocalLift
open Transport (Quality deg wrap)
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p H u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem subgroup_layers (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :
    ∀ j, ∀ x ∈ (F.restrictLieSubalgebra K).layer j, K.incl x ∈ F.layer j :=
  fun _ _ hx => hx

abbrev subgroupOrbit (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :=
  Direct.projectOrbit (F.restrictLieSubalgebra K) F K.incl (subgroup_layers F K)

theorem inside_range {K : LieSubalgebra ℚ L}
    (y : Transport.Orbit D.filtration.realification)
    (hy : StepDrop.Inside D K (wrap D.filtration y)) :
    y ∈ (subgroupOrbit D.filtration K).range := by
  have hl (j : ℕ) :
      ((D.filtration.restrictLieSubalgebra K).layer j).map K.incl.toLinearMap =
        D.filtration.layer j ⊓ K.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx'⟩,hx,rfl⟩
  rw [subgroupOrbit,projection_range (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (subgroup_layers D.filtration K),Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ (((D.filtration.restrictLieSubalgebra K).layer
    (deg a)).map K.incl.toLinearMap).baseChange ℝ
  rw [hl,realification_inf]
  exact ⟨(D.filtration.realification.adapted_iff_coefficients _ _).mp y.adapted a,hy a⟩

theorem split_quality {K : LieSubalgebra ℚ L} (hH : 0 < H)
    {x : Transport.Orbit D.filtration.realification}
    (hs : StepDrop.Split D (wrap D.filtration x) K H u) :
    ∃ a y r, Quality D.filtration D.basis H ⌈exp u⌉₊ a r ∧
      a * subgroupOrbit D.filtration K y * r = x := by
  obtain ⟨a,y,r,m,he,ha,hm,hm',hr,hy⟩ := hs
  let W := wrap D.filtration
  obtain ⟨z,hz⟩ := inside_range (D:=D) (K:=K) (W.symm y) hy
  refine ⟨W.symm a,z,W.symm r,⟨?_,m,hm,Nat.cast_le.mp (hm'.trans (Nat.le_ceil _)),
    Transport.wrapped_grid.mpr hr⟩,?_⟩
  · exact (Transport.wrapped_slow hH).mpr
      (D.filtration.polynomialSlowBound_mono D.basis StepDrop.wt
        (fun _ => H) (fun _ => hH) (Nat.le_ceil _) a ha)
  · rw [hz,← map_mul,← map_mul,he]
    exact W.symm_apply_apply x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem factors_of_split (A : Data D B π k p) {N Q r : ℕ} (hH : 0 < H)
    {K : LieSubalgebra ℚ L} {b : Fin r} {x : Transport.Orbit D.filtration.realification}
    {g : Transport.Orbit B.filtration.realification}
    (hs : StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates
      StepDrop.wt x) K H u)
    (hx : A.orbit.π x = Transport.progression B.filtration.realification r b g)
    (F : ℕ → D.Space → ℂ) :
    (A.orbit.factors (Transport.progression B.filtration.realification) g N Q
      (subgroupOrbit D.filtration K) (Quality D.filtration D.basis H ⌈exp u⌉₊))
        r b F (A.orbit.read x) := by
  obtain ⟨a,y,z,hq,he⟩ := split_quality (D:=D) (x:=x) hH hs
  exact ⟨a,y,z,hq,(congrArg A.orbit.π he).trans hx,congrArg A.orbit.read he⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Dichotomy
/-! # The dichotomy for a local lift

Each lift either has an admissible central average or factors through
one of the small rational subgroups missing the central direction.
This is the covering hypothesis for subgroup_step.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp)
open scoped TensorProduct

namespace Chowla.Minimax
open LocalLift Vertical Law

universe u
variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k P H Q : ℕ} {u T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

set_option maxHeartbeats 600000 in
theorem dichotomy {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (a : Data D B π (k+1) u) (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    (hu : 2 ≤ u) (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q:ℝ) ≤ exp u) (hT : 1 ≤ T) (ht : T ≤ exp u)
    (hroom : exp ((verticalSize u+C)^C) ≤ H) (hH : 2 ≤ H)
    (g : Transport.Orbit B.filtration.realification) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    let Z := a.orbit.problem l g (P*H) Q
    let z := (verticalSize u+C)^C
    ∀ p ∈ primes P, ∀ (b : Fin p) F, Z.allowed F → ∀ y ∈ Z.localLifts p b,
      a.orbit.averaged l g (P*H) Q (Central.action D v hz) (1/(2*T)) p b F y ∨
        ∃ K, StepDrop.Small D K z ∧ v ∉ K ∧
          a.orbit.factors l g (P*H) Q (subgroupOrbit D.filtration K)
            (Transport.Quality D.filtration D.basis H ⌈exp z⌉₊) p b F y := by
  intro _ l Z z
  rintro p hp b F hF _ ⟨x,hx,rfl⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  unfold Orbit.averaged at h
  obtain ⟨K,hK,hvK,hs⟩ := LocalLift.split crit D w hw v hz hu a.source hv hQ hT ht hroom hH
    hp b x F hF (lt_of_not_ge h)
  have hpos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  exact ⟨K,hK,hvK,factors_of_split (N:=P*H) (Q:=Q) (b:=b) (g:=g) (x:=x) a hpos hs hx F⟩

end Chowla.Minimax
end
end

-- Chowla.Pair.Realize
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def affineExponent (s : ℕ) : ℕ := Classical.choose (affine_extension s)

lemma affineExponent_two (s : ℕ) : 2 ≤ affineExponent s :=
  (Classical.choose_spec (affine_extension s)).1

/-- A projected row can only realize a trajectory in the actual
projected image, since affine substitution on trajectories is invertible. -/
theorem Data.row_range (A : Data D B π k u) {p : ℕ} (b : Fin p)
    (a : Paths D.filtration) (x : Paths B.filtration)
    (ha : A.orbit.π a = progression B.filtration.realification p b x) :
    x ∈ A.orbit.π.range := by
  let y := Transport.reverse D.filtration.realification p b a
  refine ⟨y, Transport.progression_injective B.filtration.realification p b ?_⟩
  rw [← A.affine.proj_line]
  have hy : A.affine.line b y = a := Transport.progression_reverse b a
  rw [hy]
  exact ha

/-- Lift the global projected pair, then extend the particular local
row. The right-hand factor only needs to match the cosets rowwise. -/
theorem realizes_global {X Y : ℕ} {l x : ℝ}
    (A : Data D B π (k+1) u) (hu : 1 ≤ u) (hul : u ≤ l) (hl : liftHeight s u ≤ l)
    (ha : power (affineExponent s) l ≤ x) (hlx : l ≤ x)
    (hH : 0 < H) (hP : Real.exp x < P)
    (hX : (X:ℝ) ≤ Real.exp u) (hY : (Y:ℝ) ≤ Real.exp l)
    (z : Paths B.filtration × Paths B.filtration)
    (hz : Quality B.filtration B.basis ((P:ℝ)*H) X z.1 z.2) :
    Realizes (A.mono le_rfl (hul.trans hlx)) P H (Quality D.filtration D.basis H Y) z := by
  intro p hp b a r har h₁ h₂
  obtain ⟨_,r₀,_,hr₀,_,m,hm,hm',hg⟩ :=
    A.quality_lift (by positivity) hX (A.row_range b a z.1 h₁) (A.row_range b r z.2 h₂) hz
  have hu₀ := zero_le_one.trans hu
  have hm₁ : (m:ℝ) ≤ Real.exp (liftHeight s u) :=
    (Nat.cast_le.mpr hm').trans (Transport.cap_upper (mapExponent s)
      (hu₀.trans (sectionHeight_ge hu₀)))
  have hg₀ : Transport.SmallGrid D.filtration D.basis l r₀ :=
    ⟨m,hm,hm₁.trans (Real.exp_le_exp.mpr hl),hg⟩
  have hp' : Real.exp (power (affineExponent s) l) < P :=
    (Real.exp_le_exp.mpr ha).trans_lt hP
  obtain ⟨a',r',ha',hr',hrow,hread,Z,hZ,hquality⟩ :=
    (Classical.choose_spec (affine_extension s)).2 (hu.trans hul) (A.mono le_rfl hul)
      P H p hH hp' hp b a r Y hY har z.1 z.2 h₁ h₂ r₀ hr₀ hg₀
  exact ⟨a',r',ha',hr',hrow,hread,Z,hZ.trans (Real.exp_le_exp.mpr ha),hquality⟩

end Chowla.LocalLift
end
end
