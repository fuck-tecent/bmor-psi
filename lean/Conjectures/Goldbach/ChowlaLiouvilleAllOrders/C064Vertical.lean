import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0054
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C059Direct
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C061Transport

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Direct.Geometry
/-! # Bounded one-variable tests on a bundled rational nilmanifold

Dimensions and Lie algebras are allowed to vary across models. The
ambient topology and all instances are the ones used by the intrinsic
inverse theorem, so a test can be passed through without recoding its
orbit.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A rational filtered nilmanifold with its own ambient Lie algebra. -/
structure Geometry (s d : ℕ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L s d

instance instGeometryLie {s d : ℕ} (B : Geometry s d) :
    LieRing B.L := B.lie

instance instGeometryAlgebra {s d : ℕ} (B : Geometry s d) :
    LieAlgebra ℚ B.L := B.algebra

instance instGeometryTopology {s d : ℕ} (B : Geometry s d) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

instance instGeometryTopologicaladd {s d : ℕ} (B : Geometry s d) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

instance instGeometryContinuoussmul {s d : ℕ} (B : Geometry s d) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

instance instGeometryHausdorff {s d : ℕ} (B : Geometry s d) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

/-- A one-variable polynomial orbit tested against a function of
supremum norm at most one and prescribed log-complexity budget. -/
def NativeWord (s : ℕ) (q : ℝ) (u : ℤ → ℂ) : Prop :=
  ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Unit => 1),
    T.ComplexityLE q ∧ T.normBound ≤ 1 ∧ (fun x : ℤ => T.eval (fun _ => x)) = u

namespace NativeWord

variable {s : ℕ} {q q' : ℝ} {u : ℤ → ℂ}

theorem bound (hu : NativeWord s q u) (x : ℤ) : ‖u x‖ ≤ 1 := by
  obtain ⟨_,_,T,_,hT,rfl⟩ := hu
  exact (T.norm_eval_le _).trans (by exact_mod_cast hT)

theorem mono (hu : NativeWord s q u) (hq : q ≤ q') : NativeWord s q' u := by
  obtain ⟨d,D,T,hT,hb,he⟩ := hu
  exact ⟨d,D,T,hT.mono hq,hb,he⟩

end NativeWord

namespace Geometry

variable {s d : ℕ} (D : Geometry s d)

/-- The original orbit stored in the observable is immaterial. It is
kept only to make the complexity predicate literal. -/
abbrev Observable (q : ℝ) :=
  {T : D.model.Niltest (fun _ : Unit => 1) // T.ComplexityLE q ∧ T.normBound ≤ 1}

abbrev Orbit := D.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)

variable {D} {q : ℝ}

def retest (a : D.Observable q) (g : D.Orbit) :
    D.model.Niltest (fun _ : Unit => 1) :=
  {a.val with orbit := g}

noncomputable def word (a : D.Observable q) (g : D.Orbit) (n : ℤ) : ℂ :=
  (retest a g).eval (fun _ => n)

theorem intrinsic_word (a : D.Observable q) (g : D.Orbit) :
    NativeWord s q (word a g) :=
  ⟨d,D,retest a g,a.property.1,a.property.2,rfl⟩

theorem word_bound (a : D.Observable q) (g : D.Orbit) (n : ℤ) :
    ‖word a g n‖ ≤ 1 := (intrinsic_word a g).bound n

end Geometry
end Chowla.Direct
end

-- Chowla.Direct.Roster
/-! # A finite list of models with controlled geometry -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A grid lattice makes the lattice itself recoverable from its scale
and the rational coordinate arrays of the space. -/
structure Grid (s d : ℕ) (q : ℝ) where
  base : Geometry s d
  budget : base.model.GeometryComplexityLE q
  lattice : bchSubgroupCoordinates base.model.basis base.model.lattice =
    scaledIntegerGrid base.model.grid

/-- The grid lattice is recorded explicitly because the rational
bracket and layer arrays alone would not determine it. -/
structure Roster (s : ℕ) (q : ℝ) where
  I : Type 1
  [fin : Fintype I]
  dim : I → ℕ
  space : ∀ i, Geometry s (dim i)
  bound : ∀ i, (space i).model.GeometryComplexityLE q
  grid : ∀ i, bchSubgroupCoordinates (space i).model.basis (space i).model.lattice =
    scaledIntegerGrid (space i).model.grid

instance instRosterFin {s : ℕ} {q : ℝ} (B : Roster s q) : Fintype B.I := B.fin

namespace Roster

variable {s : ℕ} {q : ℝ} (B : Roster s q)

/-- Exact realization on a member of the list, before any observables
are frozen. -/
def Realizes (u : ℤ → ℂ) : Prop :=
  ∃ i : B.I, ∃ a : (B.space i).Observable q, ∃ g : (B.space i).Orbit,
    Geometry.word a g = u

theorem Realizes.intrinsicWord {B : Roster s q} {u : ℤ → ℂ}
    (hu : B.Realizes u) : NativeWord s q u := by
  obtain ⟨i,a,g,rfl⟩ := hu
  exact Geometry.intrinsic_word a g

end Roster
end Chowla.Direct
end

-- Chowla.Direct.GeometricFreeze
/-! # Freezing the observable on one intrinsic model -/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct.Geometry

variable {s d : ℕ} (D : Geometry s d) (q : ℝ)

/-- The finite set of actual observables approximates uniformly at
every group point, hence along every polynomial orbit simultaneously. -/
theorem freeze (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset (D.Observable q),
      ∀ a : D.Observable q, ∃ b ∈ S, ∀ g n, ‖word a g n - word b g n‖ ≤ ε := by
  let := D.model.metricSpace
  let F (a : D.Observable q) := a.val.observable
  have hunit (a : D.Observable q) (x : D.model.Space) : ‖F a x‖ ≤ 1 :=
    (a.val.norm_le x).trans (by exact_mod_cast a.property.2)
  have hlip (a : D.Observable q) (x y : D.model.Space) :
      ‖F a x - F a y‖ ≤ exp q * dist x y := by
    rw [← dist_eq_norm]
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    have hK : (a.val.lipBound : ℝ) ≤ exp q :=
      (le_add_of_nonneg_left (by positivity)).trans hb
    exact (a.val.lipschitz.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  obtain ⟨S,hS⟩ := @finite_observables D.model.Space (D.Observable q)
    D.model.metricSpace.toPseudoMetricSpace D.model.space_compact F (exp q)
    (exp_pos _).le hunit hlip ε hε hε1
  refine ⟨S, fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hS a
  exact ⟨b,hb,fun g n => he (QuotientGroup.mk
    (D.model.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) g))⟩

end Chowla.Direct.Geometry
end

-- Chowla.Direct.Operations
/-! # Elementary operations preserving the intrinsic word budget -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct.NativeWord

variable {s : ℕ} {p : ℝ} {u : ℤ → ℂ}

theorem conj (hu : NativeWord s p u) : NativeWord s p (fun x => star (u x)) := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  exact ⟨d,D,T.conjugate,hT,hb,rfl⟩

/-- On the progression where the input is integral, the rational
affine substitution agrees with the original integer word. -/
theorem rationalAffine (hu : NativeWord s p u) (a b c : ℤ) (hc : c ≠ 0) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∀ x y : ℤ, c*y = a*x+b → v x = u y := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C ((b:ℚ) / c) + MvPolynomial.C ((a:ℚ) / c) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 ((a:ℚ)/c)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  let g := F.polynomialOrbitSubstitute f hf T.orbit
  let A : D.Observable p := ⟨T,hT,hb⟩
  refine ⟨Geometry.word A g,Geometry.intrinsic_word A g,?_⟩
  intro x y he
  refine congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => x) (fun _ => y) ?_)
  intro i
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have h : (c:ℚ)*y = (a:ℚ)*x+b := by exact_mod_cast he
  simp only [f, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_add, map_mul]
  change (b:ℚ) / c + (a:ℚ) / c * x = y
  field_simp
  linarith

theorem affine (hu : NativeWord s p u) (a b : ℤ) :
    NativeWord s p (fun x => u (a*x+b)) := by
  obtain ⟨v,hv,e⟩ := hu.rationalAffine a b 1 one_ne_zero
  have h : v = fun x => u (a*x+b) := funext fun x => e x _ (one_mul _)
  exact h ▸ hv

theorem phase (hu : NativeWord s p u) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun x => z * u x) := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let S : D.model.Niltest (fun _ : Unit => 1) := {
    T with
    observable := fun x => z * T.observable x
    norm_le := fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (T.norm_le x)
    lipschitz := by
      let := D.model.metricSpace
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hz).trans (T.lipschitz.dist_le_mul x y) }
  exact ⟨d,D,S,hT,hb,rfl⟩

end Chowla.Direct.NativeWord
end
end

-- Chowla.Direct.Classes
/-! # Finite coding of the grid models at fixed complexity

The code records the lattice scale, all bracket coefficients and all
the filtration layers. Labels are finite because every entry has bounded
rational height. The representatives are actual admissible models.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct Classical

namespace Chowla.Direct

namespace Grid

variable {s d : ℕ} {q : ℝ}

def Same (D E : Grid s d q) : Prop :=
  D.base.model.grid = E.base.model.grid ∧
    D.base.model.rationalModelCoordinates = E.base.model.rationalModelCoordinates

theorem exists_representatives (s d : ℕ) (hq : 0 ≤ q) :
    ∃ S : Finset (Grid s d q), ∀ D, ∃ E ∈ S, Same D E := by
  let T : Set (RationalModelCoordinateIndex s d → ℚ) :=
    {c | ∀ z, rationalLogHeight (c z) ≤ q}
  obtain ⟨hfin,_⟩ := finite_card_bounded_height_arrays T ⌈Real.exp q⌉₊
    (fun _ hc z => rationalHeightLE_ceil_exp (hc z))
  let : Fintype T := hfin.fintype
  let code (D : Grid s d q) : Fin (⌈Real.exp q⌉₊ + 1) × T :=
    (⟨D.base.model.grid, Nat.lt_succ_of_le
      (Nat.cast_le.mp (D.budget.2.1.trans (Nat.le_ceil _)))⟩,
      ⟨D.base.model.rationalModelCoordinates,
        D.base.model.rationalModelCoordinates_height hq D.budget⟩)
  obtain ⟨S,_,hS⟩ := finite_representatives code
  refine ⟨S, fun D => ?_⟩
  obtain ⟨E,hE,he⟩ := hS D
  exact ⟨E,hE,congrArg Fin.val (congrArg Prod.fst he.symm),
    congrArg Subtype.val (congrArg Prod.snd he.symm)⟩

end Grid

/-- The dimension is itself bounded by the budget, so the lists in all
dimensions combine to give a single finite list. -/
theorem exists_grid_roster (s : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) :
    ∃ B : Roster s r, ∀ d (D : Grid s d q),
      ∃ E : Grid s d q, Grid.Same D E ∧
        ∀ a : E.base.Observable r, B.Realizes (fun n => a.val.eval (fun _ => n)) := by
  choose S hS using fun d => Grid.exists_representatives s d hq
  let I := Σ d : Fin (⌈q⌉₊ + 1), ↥(S d.val)
  let B : Roster s r := {
    I := I
    dim := fun i => i.1.val
    space := fun i => i.2.val.base
    bound := fun i => i.2.val.budget.mono i.2.val.base.model hr
    grid := fun i => i.2.val.lattice }
  refine ⟨B, fun d D => ?_⟩
  obtain ⟨E,hE,he⟩ := hS d D
  have hd : d ≤ ⌈q⌉₊ := Nat.cast_le.mp (D.budget.1.trans (Nat.le_ceil _))
  let i : I := ⟨⟨d,Nat.lt_succ_of_le hd⟩,⟨E,hE⟩⟩
  exact ⟨E,he,fun a => ⟨i,a,a.val.orbit,rfl⟩⟩

end Chowla.Direct
end

-- Chowla.Direct.Projection
/-! # Orbit homomorphism induced by a filtered Lie homomorphism -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

open Transport (Orbit progression)
open NilpotentLieBCHGroup (realificationMap)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

include hπ in
theorem project_layer (j : ℕ) (x : ℝ ⊗[ℚ] L) (hx : x ∈ F.realification.layer j) :
    realificationLieHom π x ∈ B.realification.layer j := by
  have h : (F.layer j).baseChange ℝ ≤
      ((B.layer j).baseChange ℝ).comap (realificationLieHom π).toLinearMap := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hπ j y hy)
  exact h hx

/-- Project every coefficient of the polynomial logarithm. -/
def projectOrbit : Orbit F.realification →* Orbit B.realification where
  toFun g :=
    NilpotentLieFiltration.polynomialOrbitOfLog
      (VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log)
      (F.realification.adapted_map B.realification _
        (project_layer F B π hπ) _ g.adapted)
  map_one' := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_zero (VectorPolynomial.map (σ := Unit)
      ((realificationLieHom π).toLinearMap.restrictScalars ℚ))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (NilpotentLieBCHGroup.mapOfSteps
      (hL := VectorPolynomial.lowerCentralSeries_eq_bot F.realification.lowerCentralSeries_eq_bot)
      (hM := VectorPolynomial.lowerCentralSeries_eq_bot B.realification.lowerCentralSeries_eq_bot)
      (VectorPolynomial.mapLie (σ := Unit) (realLieHomToRat (realificationLieHom π)))) g.val h.val

theorem projectOrbit_log (g : Orbit F.realification) :
    (projectOrbit F B π hπ g).log =
      VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log := rfl

theorem projectOrbit_eval (g : Orbit F.realification) (x : Unit → ℤ) :
    B.realification.polynomialOrbitEval (fun _ => 1) x (projectOrbit F B π hπ g) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := B.lowerCentralSeries_eq_bot)
        π (F.realification.polynomialOrbitEval (fun _ => 1) x g) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log

theorem projectOrbit_progression (p : ℕ) (b : Fin p) (g : Orbit F.realification) :
    projectOrbit F B π hπ (progression F.realification p b g) =
      progression B.realification p b (projectOrbit F B π hπ g) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hπ (progression F.realification p b g)).log =
    (progression B.realification p b (projectOrbit F B π hπ g)).log
  rw [projectOrbit_log,progression,F.realification.polynomialOrbitSubstitute_log,
    progression,B.realification.polynomialOrbitSubstitute_log,projectOrbit_log]
  exact VectorPolynomial.map_substitute _ _ _

end Chowla.Direct
end
end

-- Chowla.Direct.Tuple
/-! # The filtered product manifold and its projections -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct

namespace Chowla.Direct

namespace Joint

open NilpotentLieFiltration (piRealOrbit piRealOrbit_project_log)

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

abbrev factors (i : ι) := (D i).model

def space : Geometry s (Fintype.card (Σ i, Fin (d i))) := by
  let : FiniteDimensional ℚ (∀ i, (D i).L) :=
    (productFinBasis (factors D)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    realification_moduleTopology_t2 (productFinBasis (factors D))
  exact { L := ∀ i, (D i).L, model := pi (factors D) }

def projection (i : ι) : (space D).L →ₗ⁅ℚ⁆ (D i).L :=
  liePiEval (M := fun j => (D j).L) i

theorem layers (i : ι) (j : ℕ) (x : (space D).L)
    (hx : x ∈ (space D).model.filtration.layer j) :
    projection D i x ∈ (D i).model.filtration.layer j :=
  (NilpotentLieFiltration.mem_pi_layer (fun a => (D a).model.filtration) j x).mp hx i

def project (i : ι) : (space D).Orbit →* (D i).Orbit :=
  projectOrbit (space D).model.filtration (D i).model.filtration (projection D i) (layers D i)

def combine (g : ∀ i, (D i).Orbit) : (space D).Orbit :=
  piRealOrbit (fun i => (D i).model.filtration) g

theorem project_combine (i : ι) (g : ∀ i, (D i).Orbit) :
    project D i (combine D g) = g i := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact piRealOrbit_project_log (fun a => (D a).model.filtration) g i

end Joint
end Chowla.Direct
end
end

-- Chowla.Terminal.Native
/-! # Polynomial orbit tests with a periodic multiplier -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p p' : ℝ} {f : Word}

abbrev Nil (G : Geometry s d) := G.model.Niltest (fun _ : Unit => 1)

/-- A bounded periodic multiple of an orbit, restricted to a
subinterval of the block. The complexity parameter is logarithmic. -/
structure Native (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word)
    (T : Nil G) : Prop where
  complexity : T.ComplexityLE p
  norm : T.normBound ≤ 1
  data : ∃ l r m : ℕ, u ≤ l ∧ l ≤ r ∧ r ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp p ∧
    ∃ ψ : Word, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0

def NativeTest (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word) : Prop :=
  ∃ T : Nil G, Native G h p u f T

variable {T : Nil G}

theorem Native.mono (hf : Native G h p u f T) (hp : p ≤ p') :
    Native G h p' u f T := by
  obtain ⟨l,r,m,hl,hr,ht,hm,hb,hw⟩ := hf.data
  exact ⟨hf.complexity.mono hp,hf.norm,l,r,m,hl,hr,ht,hm,hb.trans (exp_le_exp.mpr hp),hw⟩
end Chowla.Terminal
end
end

-- Chowla.Terminal.Descent
/-! # Descent in dimension with variable degree and complexity -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

/-- A single common geometry, with potentially different orbits, periods,
cutoffs and observables at different vertices. -/
def Bad (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x k)))

variable {k l S K : ℕ} {a b B C : ℝ} {j : ℕ}

theorem Bad.mono (h : Bad D G k) (hx : 1 ≤ log (R D.x)) (hk : k ≤ l) :
    Bad D G l := by
  have hr := rate_mono hx hk
  refine Scene.Many.transfer h hr ?_
  rintro u f hl ⟨T,hT⟩
  exact ⟨f,⟨T,hT.mono (log_le_log (rate_pos ..) hr)⟩,hl.mono hr⟩

/-- Each possible new dimension is smaller. The degree and the
exponent of the loss range over a fixed finite set. -/
def Drop (D : Scene) (d S K : ℕ) : Prop :=
  ∃ (s' d' : ℕ), s' ≤ S ∧ d' < d ∧ ∃ G' : Geometry s' d', Bad D G' K

theorem Drop.mono (h : Drop D d S K) {S' K' : ℕ}
    (hx : 1 ≤ log (R D.x)) (hs : S ≤ S') (hk : K ≤ K') :
    Drop D d S' K' := by
  obtain ⟨s',d',h₁,h₂,G',hG⟩ := h
  exact ⟨s',d',h₁.trans hs,h₂,G',hG.mono hx hk⟩

def Descent (f : Filter Scene) : Prop :=
  ∀ s d k : ℕ, 1 ≤ k → ∃ S K : ℕ, 1 ≤ K ∧
    ∀ᶠ D in f, ∀ G : Geometry s d, Bad D G k → Drop D d S K

theorem Descent.exclude {f : Filter Scene} (h : Descent f)
    (s d k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in f, ∀ G : Geometry s d, ¬ Bad D G k := by
  induction d using Nat.strong_induction_on generalizing s k with
  | ind d ih =>
    obtain ⟨S,K,hK,he⟩ := h s d k hk
    have hall : ∀ᶠ D in f, ∀ e ∈ range d, ∀ t ∈ range (S+1),
        ∀ G : Geometry t e, ¬ Bad D G K := by
      refine (eventually_all_finset _).mpr fun e he =>
        (eventually_all_finset _).mpr fun t _ => ?_
      exact ih e (mem_range.mp he) t K hK
    filter_upwards [hall,he] with D hsmall hstep
    intro G hG
    obtain ⟨t,e,ht,he,G',hG'⟩ := hstep G hG
    exact hsmall e (mem_range.mpr he) t (mem_range.mpr (by omega)) G' hG'

end Chowla.Terminal
end
end

-- Chowla.Terminal.Initial
/-! # From a selected wave to a single bounded polynomial test -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

def intrinsicFamily (G : Geometry s d) (q : ℝ) : Family :=
  {w | ∃ T : Nil G, T.ComplexityLE q ∧ T.normBound ≤ 1 ∧
    (fun n : ℤ => T.eval (fun _ => n)) = w}

def conjugate (T : Nil G) : Nil G where
  observable x := conj (T.observable x)
  orbit := T.orbit
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le x := by simpa using T.norm_le x
  lipschitz := by
    let _ := G.model.metricSpace
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Complex.dist_conj_conj]
    exact T.lipschitz.dist_le_mul x y

theorem Scene.Large.ne_zero {B : ℝ} (hl : D.Large B u f) (hh : 0 < D.h) :
    f ≠ 0 := by
  intro hf
  have h₀ : 0 < (D.h:ℝ) := by exact_mod_cast hh
  have h := hl.corr
  rw [hf] at h
  exact h₀.not_ge (by simpa [Scene.sizeAt,score] using h)

theorem Test.intrinsic (hf : Test (intrinsicFamily G q) h u f) (hn : f ≠ 0)
    (hp : 0 ≤ p) (hq : q ≤ p) :
    NativeTest G h p u f := by
  obtain ⟨w,⟨T,hT,hb,rfl⟩,c,hc,I,hI,he⟩ := hf.shape.resolve_left hn
  let A := fun n : ℕ => (n:ℤ) ∈ I
  obtain ⟨l,r,hl,hr,hi⟩ := Abelian.clip h (fun n => A (u+n)) (by
    intro i j k hij hjk hi hk
    exact hI.out hi hk ⟨by exact_mod_cast Nat.add_le_add_left hij u,
      by exact_mod_cast Nat.add_le_add_left hjk u⟩)

  refine ⟨conjugate T,hT.mono hq,hb,u+l,u+r,1,by omega,by omega,by omega,
    one_pos,by simpa using Real.one_le_exp_iff.mpr hp,
    fun _ => c,fun _ => rfl,fun _ => hc.le,?_⟩
  intro n
  by_cases hm : u ≤ n ∧ n < u+h
  · have hn' : n ∈ Ico (u+l) (u+r) ↔ (n:ℤ) ∈ I := by
      have h₁ := hi (n-u)
      rw [show u + (n-u) = n by omega, and_iff_right (by omega : n-u < h)] at h₁
      rw [← show (n-u) ∈ Ico l r ↔ (n:ℤ) ∈ I from h₁]
      simp only [mem_Ico]
      omega
    rw [he]
    by_cases h : (n:ℤ) ∈ I
    · rw [if_pos h,if_pos (hn'.mpr h)]
      rfl
    · rw [if_neg h,if_neg (mt hn'.mp h)]
  · have hn' : n ∉ Ico (u+l) (u+r) := by simp only [mem_Ico]; omega
    rw [if_neg hn']
    exact by_contra (fun hn => hm (hf.support n hn))

end Chowla.Terminal
end
end

-- Chowla.Terminal.Model
/-! # Reduction of the terminal bound to the descent of polynomial tests -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

variable {a b B C : ℝ} {j : ℕ}

/-- Exclusion at just one loss exponent suffices. The selected
observables can have any fixed complexity. -/
theorem localSum_of_descent
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (hj : 1 ≤ j)
    (hd : Descent (scenes a b B C j)) (G : Geometry s d) (q : ℝ) :
    ∀ᶠ D in scenes a b B C j,
      LocalSum (intrinsicFamily G q) D.S D.U D.j D.h D.X (1/(R D.x)^2) := by
  filter_upwards [window,MarkedArithmetic.massError ha hb hB hC hj,
    hd.exclude s d 2 (by decide),rad_tendsto.eventually_ge_atTop 4,
    log_rad_tendsto.eventually_ge_atTop 3, log_rad_tendsto.eventually_ge_atTop q]
    with D hw hm he hr hq hq'
  have hr' : 0 < R D.x := by linarith
  have ht : 4*(R D.x)^2 ≤ rate D.x 2 := calc
    _ ≤ (R D.x)^3 := by
      rw [pow_succ (R D.x) 2, mul_comm]
      exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = rate D.x 1 ^ 3 := by rw [rate_one hr']
    _ ≤ _ := rate_nat_pow (A:=3) (by simpa using hq) (by linarith) 1
  have hp : 0 ≤ log (rate D.x 2) := log_nonneg (rate_ge_one hw.1.scale 2)
  have hpq : q ≤ log (rate D.x 2) := by
    rw [rate,log_exp]
    nlinarith
  by_contra h
  have hh : 0 < D.h := (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  apply he G
  exact ((Scene.many_of_large hh hw.1.scale hm h).mono ht).map
    (fun _ _ hl hf => hf.intrinsic (hl.ne_zero hh) hp hpq)

def AllDescent (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C → Descent (scenes a b B C j)

theorem AllDescent.estimate (hb : 1000000 ≤ b) (h : AllDescent b)
    (G : Geometry s d) (q : ℝ) :
    ModelEstimate (intrinsicFamily G q) b := by
  intro a B ha hB
  filter_upwards [h a B ha hB,eventually_ge_atTop 1] with j hj hj'
  intro C hC
  have hd := localSum_of_descent ha hb hB hC hj' (hj C hC) G q
  exact along_iff.mp hd

end Chowla.Terminal
end
end

-- Chowla.Terminal.Line
/-! # A bounded integral line in the kernel of a frequency -/

noncomputable section

open OAI.Erdos3 Module Real Finset
open scoped BigOperators Classical
noncomputable section
namespace Chowla.Terminal.Center

variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem relation (u v : ℤ) {p : ℝ} (hp : 1 ≤ p)
    (hu : |(u:ℝ)| ≤ exp p) (hv : |(v:ℝ)| ≤ exp p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a*u + b*v = 0 ∧
      |(a:ℝ)| ≤ exp p ∧ |(b:ℝ)| ≤ exp p := by
  by_cases h : u = 0
  · exact ⟨1,0,Or.inl one_ne_zero, by simp [h],by simpa using
      (Real.one_le_exp_iff.mpr (show 0 ≤ p by linarith)), by simp [(exp_pos p).le]⟩
  · exact ⟨v,-u,Or.inr (neg_ne_zero.mpr h),by ring,hv,by simpa using hu⟩

theorem int_height (a : ℤ) {p : ℝ} (ha : |(a:ℝ)| ≤ exp p) :
    RationalHeightLE (a:ℚ) ⌈exp p⌉₊ := by
  have ht : ((a.natAbs):ℝ) ≤ exp p := by simpa using ha
  exact ⟨by simpa using (Nat.cast_le.mp (ht.trans (Nat.le_ceil _)) :
    a.natAbs ≤ ⌈exp p⌉₊), by simpa using one_le_ceil_exp p⟩

theorem cost {p : ℝ} (hp : 1 ≤ p) :
    let H := ⌈exp p⌉₊
    ((2 * (H * (H * H)) * (H * (H * H)) : ℕ):ℝ) ≤ exp ((p+4)^4) := by
  have hn : 0 ≤ p := by linarith
  have he := ceil_exp_le_exp_add_one hn
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  dsimp only
  push_cast
  calc
    _ ≤ exp 1 * (exp (p+1) * (exp (p+1) * exp (p+1))) *
        (exp (p+1) * (exp (p+1) * exp (p+1))) := by gcongr
    _ ≤ _ := by
      simp only [← exp_add,exp_le_exp]
      nlinarith [show 0 ≤ p^4 + 16*p^3 + 96*p^2 + 250*p + 249 by positivity]

theorem line (e : Basis (Fin d) ℚ L) {p : ℝ} (hp : 1 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    (v : Fin r → L) (hc : ∀ i (w : L), ⁅v i,w⁆ = 0)
    (hv : ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hl : LinearIndependent ℚ v) (k : Fin r → ℤ) (hk : ∀ i, |(k i : ℝ)| ≤ exp p)
    (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (hm' : ∀ i, (m i : ℝ) ≤ exp p) :
    ∃ z : L, z ≠ 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      (∀ j, rationalLogHeight (e.repr z j) ≤ (p+4)^4) ∧
      ∃ c : Fin r → ℤ, z = ∑ i, (c i:ℚ) • ((m i:ℚ) • v i) ∧
        (∑ i, c i*k i) = 0 := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨a,b,hne,hab,ha,hb⟩ := relation _ _ hp (hk i) (hk j)
  let c (t : Fin r) : ℤ := (if i = t then a else 0) + (if j = t then b else 0)
  let z : L := ∑ t, (c t:ℚ) • ((m t:ℚ) • v t)
  have eq : z = (a:ℚ) • ((m i:ℚ) • v i) + (b:ℚ) • ((m j:ℚ) • v j) := by
    simp [z,c,add_smul,Finset.sum_add_distrib,ite_smul]
  refine ⟨z,?_,?_,?_,c,rfl,?_⟩

  · intro hz
    have h : ∑ t, (c t * (m t:ℚ)) • v t = 0 := by
      simp only [z,← mul_smul] at hz
      exact hz
    have h₀ (t : Fin r) : c t = 0 := by
      have h₁ := Fintype.linearIndependent_iff.mp hl _ h t
      have ht : (m t:ℚ) ≠ 0 := by exact_mod_cast (hm t).ne'
      exact_mod_cast (mul_eq_zero.mp h₁).resolve_right ht
    exact hne.elim (fun hn => hn (by simpa [c,hij.symm] using h₀ i))
      (fun hn => hn (by simpa [c,hij] using h₀ j))
  · intro y
    rw [eq]
    simp only [add_lie,smul_lie,hc,smul_zero,add_zero]
  · intro t
    have hM (i : Fin r) : RationalHeightLE (m i:ℚ) ⌈exp p⌉₊ := by
      simpa using int_height (m i) (p:=p) (by simpa using hm' i)
    rw [eq,map_add,map_smul,map_smul,map_smul,map_smul]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact rationalLogHeight_le_of_height
      (((int_height a ha).mul ((hM i).mul (rationalHeightLE_ceil_exp (hv i t)))).add
        ((int_height b hb).mul ((hM j).mul (rationalHeightLE_ceil_exp (hv j t)))))
      (cost hp)
  · simpa [c,add_mul,Finset.sum_add_distrib,ite_mul] using hab

end Chowla.Terminal.Center
end
end

-- Chowla.Terminal.Center
/-! # A bounded basis of the center and a line in the kernel of a frequency -/

noncomputable section

open OAI.Erdos3 Module Real Finset
open scoped BigOperators Classical
noncomputable section
namespace Chowla.Terminal.Center

variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def adjoint (e : Basis (Fin d) ℚ L) : Matrix (Fin d × Fin d) (Fin d) ℚ :=
  Matrix.of fun jk i => lieStructureConstants e i jk.1 jk.2

theorem adjoint_apply (e : Basis (Fin d) ℚ L) (x : L) (j k : Fin d) :
    (adjoint e).mulVecLin (e.equivFun x) (j,k) = e.repr ⁅x,e j⁆ k := by
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  conv_rhs => rw [← e.sum_repr x, sum_lie, map_sum]
  simp only [adjoint,Matrix.of_apply,lieStructureConstants, Basis.equivFun_apply,
    smul_lie,map_smul,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul,mul_comm]

theorem adjoint_ker (e : Basis (Fin d) ℚ L) (x : L) :
    e.equivFun x ∈ LinearMap.ker (adjoint e).mulVecLin ↔ ∀ y : L, ⁅x,y⁆ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h y
    have he (j : Fin d) : ⁅x,e j⁆ = 0 := by
      apply e.repr.injective
      ext k
      rw [map_zero,← adjoint_apply,h]
      rfl
    rw [← e.sum_repr y, lie_sum]
    simp only [lie_smul,he,smul_zero,sum_const_zero]
  · intro h
    funext ⟨j,k⟩
    rw [adjoint_apply,h,map_zero]
    rfl

/-- The kernel of the adjoint representation is computed in the supplied
basis, so the bound is independent of the parameterization of the center. -/
theorem basis (D : RationalFilteredNilmanifold L s d) {p : ℝ} (hp : 1 ≤ p)
    (hD : D.GeometryComplexityLE p) :
    ∃ (r : ℕ) (v : Fin r → L), r ≤ d ∧ (∀ i (w : L), ⁅v i,w⁆ = 0) ∧
      (∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ (p+4)^14) ∧
      (∀ w : L, (∀ y : L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) ∧
      LinearIndependent ℚ v := by
  let e := D.basis
  let A := adjoint e
  let K := LinearMap.ker A.mulVecLin
  have hp' : 0 ≤ p := by linarith
  have h₁ : ∀ i j, RationalHeightLE (A i j) ⌈exp p⌉₊ :=
    fun i j => rationalHeightLE_ceil_exp (hD.2.2.1 j i.1 i.2)
  have h₂ : (Fintype.card (Fin d × Fin d) : ℝ) ≤ (p+1)^2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hD.1]) _
  have h₃ : (⌈exp p⌉₊ : ℝ) ≤ exp ((p+1)^2) :=
    (ceil_exp_le_exp_add_one hp').trans (exp_le_exp.mpr (by nlinarith))
  obtain ⟨b,hb⟩ := exists_rational_kernel_basis_exp_height A
    (one_le_ceil_exp p) h₁ (by positivity) h₂ h₃
  let f := e.equivFun.symm.toLinearMap.comp K.subtype
  have he (x : K) : e.equivFun (f x) = x.val := e.equivFun.apply_symm_apply _
  have hin : Function.Injective f := e.equivFun.symm.injective.comp K.subtype_injective
  refine ⟨Module.finrank ℚ K, f ∘ b, ?_, ?_, ?_, ?_, b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr hin)⟩

  · simpa only [Module.finrank_pi,Fintype.card_fin] using K.finrank_le
  · intro i
    apply (adjoint_ker e _).mp
    rw [Function.comp_apply,he]
    exact (b i).property
  · intro i j
    change rationalLogHeight (e.equivFun (f (b i)) j) ≤ _
    rw [he]
    refine ((rationalLogHeight_le_iff _ _).mpr (hb i j)).trans ?_
    rw [show 14 = 2*7 by decide, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  · intro w hw
    let x : K := ⟨e.equivFun w,(adjoint_ker e w).mpr hw⟩
    rw [Set.range_comp,← Submodule.map_span,b.span_eq]
    exact ⟨x,Submodule.mem_top,e.equivFun.symm_apply_apply w⟩
end Chowla.Terminal.Center
end
end

-- Chowla.Vertical.Test
/-! # A central character visible in a terminal niltest -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Terminal
open Direct

/-- The central action is nontrivial on the observable. No chosen
presentation of the character is required in subsequent steps. -/
def VerticalTest {s d : ℕ} {G : Geometry s d} (T : Nil G) : Prop :=
  ∃ z : G.model.RealGroup,
    z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ∧
    (∀ x, Commute z x) ∧ ∃ c : ℂ, c ≠ 1 ∧
      ∀ x, T.observable (z • x) = c * T.observable x

end Chowla.Terminal
end
end

-- Chowla.Vertical.Selection
/-! # Selecting a common component of intrinsic interval tests -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {u : ℕ}
  {p q T U M : ℝ} {f : Word} {J : Type*} [Fintype J]

theorem mass_bound (D : Scene) (u : ℕ) :
    (∑ n ∈ Ico u (u+D.h), ‖(Band.F D.S (Band.mark D.U) D.j n : ℂ)‖) ≤ D.massAt u := by
  apply sum_le_sum
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, Band.F, mul_assoc, mul_comm (Band.mark D.U n),
    abs_mul, ← weight, abs_of_nonneg (weight_nonneg D.S D.U D.j n)]
  exact mul_le_of_le_one_left (weight_nonneg ..) (Law.abs_L n)

theorem large_component (hd : 0 < D.h) (ht : 1 ≤ T) (hm : 0 < M)
    (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2 * T * M ≤ U)
    (hl : D.Large T u f) (g : J → Word)
    (he : ∀ n, ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2)
    (hs : ∀ j, Supported u D.h (g j)) (hb : ∀ j, UnitTest (g j)) :
    ∃ j, D.Large U u (g j) := by
  have ht' := zero_lt_one.trans_le ht
  have hδ : 0 < 1/(2*T) := by positivity
  have hB : 0 < 2*(D.h:ℝ) := by positivity
  have heq : 1/(2*T) * (2*D.h) = (D.h:ℝ)/T := by field_simp
  have h₁ : 1/(2*T) * (2*D.h) ≤ D.sizeAt u f := by
    rw [heq, div_le_iff₀ ht',mul_comm]
    exact hl.corr
  obtain ⟨j,hj'⟩ := weighted_component (Ico u (u+D.h))
    (fun n => (Band.F D.S (Band.mark D.U) D.j n : ℂ)) f g hδ hB hm hj
      ((mass_bound D u).trans hl.mass) (fun n _ => he n) h₁
  refine ⟨j,hs j,hb j,hl.mass,?_⟩
  rw [heq, div_div, div_le_iff₀ (by positivity), mul_comm, show T * (2*M) = 2*T*M by ring] at hj'
  exact hj'.trans (mul_le_mul_of_nonneg_right hu (Scene.size_nonneg D u (g j)))

/-- Keep all cutoffs and periodic multipliers unchanged. The only
pigeonhole step is over the common list of frequencies. -/
theorem many_component (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many T (NativeTest G D.h p)) (hTU : T ≤ U) (hpq : p ≤ q)
    (hm : 0 < M) (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2*T*M ≤ U)
    (P : J → Nil G → Prop)
    (hv : ∀ t : Nil G, t.ComplexityLE p → t.normBound ≤ 1 →
      ∃ V : J → Nil G, (∀ j, (V j).ComplexityLE q ∧ (V j).normBound ≤ 1 ∧ P j (V j)) ∧
        ∀ x, ‖(∑ j, (V j).eval x) - t.eval x‖ ≤ 1/(2*T)/2) :
    ∃ j : J, D.Many U (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t) := by
  classical
  have hT := zero_lt_one.trans_le h.one
  have hA : T * (univ : Finset J).card ≤ U := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_left hj hT.le).trans
      ((by nlinarith only [mul_pos hT hm] : T*M ≤ 2*T*M).trans hu)
  have hm' := h.partition (F:=fun j u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t)
    hy hTU hA
  suffices H : ∀ u, D.X ≤ u → u < 2*D.X → ∀ f, D.Large T u f → NativeTest G D.h p u f →
      ∃ j ∈ (univ:Finset J), ∃ g, (∃ t : Nil G, Native G D.h q u g t ∧ P j t) ∧
        D.Large U u g by
    obtain ⟨j,_,h'⟩ := hm' H
    exact ⟨j,h'⟩
  rintro u _ _ f hl ⟨t,ht⟩
  obtain ⟨V,hV,herr⟩ := hv t ht.complexity ht.norm
  obtain ⟨a,b,m,ha,hab,hb,hm₀,hmp,ψ,hψ,hψ',hf⟩ := ht.data
  let g (j : J) (n : ℕ) : ℂ := if n ∈ Ico a b then ψ n * (V j).eval (fun _ => n) else 0
  have hnorm (j : J) (n : ℕ) : ‖ψ n * (V j).eval (fun _ => n)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (((V j).norm_eval_le _).trans
      (by simpa using NNReal.coe_le_coe.mpr (hV j).2.1))
  have hs (j : J) : Supported u D.h (g j) := by
    intro n hn
    have h₁ : n ∈ Ico a b := by by_contra h₁; exact hn (ite_eq_right h₁)
    exact ⟨ha.trans (mem_Ico.mp h₁).1,(mem_Ico.mp h₁).2.trans_le hb⟩
  have hunit (j : J) : UnitTest (g j) := by
    intro n
    simp only [g]
    split
    · exact hnorm _ _
    · simp
  have he (n : ℕ) : ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2 := by
    by_cases hn : n ∈ Ico a b
    · simp only [g,hf n,ite_eq_left hn,← mul_sum, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (herr _)
    · simp only [g,hf n,ite_eq_right hn, sum_const_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨j,hj'⟩ := large_component hd h.one hm hj hu hl g he hs hunit
  exact ⟨j,mem_univ _,g j,⟨V j,⟨(hV j).1,(hV j).2.1,a,b,m,ha,hab,hb,hm₀,
    hmp.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun _ => rfl⟩,(hV j).2.2⟩,hj'⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Statement
/-! # The three outcomes of vertical frequency extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

/-- The original model is retained in the third branch. The smaller
model in the second branch is common to all retained locations. -/
def Reduction (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {D : Scene} {p : ℝ},
    1 ≤ p → 0 < D.h → 0 < D.Y → G.model.GeometryComplexityLE p →
    D.Many (exp p) (NativeTest G D.h p) →
    let q := (p+C)^C
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) ∨
    (∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE q ∧
      D.Many (exp q) (NativeTest E D.h q)) ∨
    (¬(∀ x y : G.L, ⁅x,y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t))

end Chowla.Vertical
end
end

-- Chowla.Vertical.Top
/-! # Quantitative top-layer selection with a prescribed transformation law -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

theorem top_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
    p + 1 + verticalDecompositionBudget (p + 1) ≤ (p+C)^C := by
  obtain ⟨a,_,ha⟩ := exists_verticalDecompositionBudget_bound
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + (Polynomial.X + 1 + Polynomial.C a)^a)
  refine ⟨C,hC,fun p hp => ?_⟩
  exact (add_le_add le_rfl (ha (p+1) (by linarith))).trans
    (by simpa [Polynomial.eval₂_pow] using hcost p hp)

theorem half_inv_budget (p : ℝ) :
    (Real.exp (-p)/2)⁻¹ ≤ Real.exp (p+1) := by
  rw [inv_div,Real.exp_neg,div_inv_eq_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

theorem select_top {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : p + 1 + q ≤ r)
    (S : Finset (Unit → ℤ)) (hs : S.Nonempty) (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖)
    {J : Type*} [Fintype J] (η : J → L →ₗ[ℚ] ℚ) (V : J → D.Niltest (fun _ : Unit => 1))
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp q)
    (hh : ∀ j i, rationalLogHeight (η j (D.basis i)) ≤ q)
    (hV : ∀ j, (V j).ComplexityLE (p+1) ∧ (V j).orbit = T.orbit)
    (hη : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) =
        character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (hz : ∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
      ∀ j x, (V j).observable (z • x) = c*(V j).observable x)
    (herr : ∀ x, ‖(∑ j, (V j).eval x) - T.eval x‖ ≤ Real.exp (-p)/2) :
    ∃ (U : D.Niltest (fun _ : Unit => 1)) (ξ : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE r ∧
      (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ r) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
        ∀ x, U.observable (z • x) = c*U.observable x) ∧
      Real.exp (-r) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨j,hj⟩ := biased_summand hs T.eval (fun j => (V j).eval) (Real.exp_pos (-p))
    (Real.exp_pos q) hcard (fun x _ => herr x) hbias
  refine ⟨V j, η j, (hV j).2, (hV j).1.mono (by linarith),
    (fun i => (hh j i).trans (show q ≤ _ by linarith)), hη j, fun z c h => hz z c h j, ?_⟩
  refine le_trans ?_ hj
  rw [le_div_iff₀ (by positivity)]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-r) * (Real.exp 1 * Real.exp q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

end Chowla.Vertical
end
end

-- Chowla.Vertical.Native
/-! # Top-layer frequency extraction preserving every existing equivariance -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

/-- A biased test on any nonempty finite set of integers admits a biased
top-layer component with the same orbit. Every existing transformation
law, in particular the character on a designated central line, survives. -/
theorem top_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
      Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
      ∃ (U : D.Niltest (fun _ : Unit => 1)) (η : L →ₗ[ℚ] ℚ),
        U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
          U.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
          ∀ x, U.observable (z • x) = c*U.observable x) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨C,hC,hcost⟩ := top_budget
  refine ⟨C,hC,?_⟩
  intro L _ _ s d _ _ _ _ D T p hp ht S hs hbias
  obtain ⟨J,inst,η,V,hcard,hh,hV,hη,_,hz,_,herr⟩ :=
    T.exists_controlled_vertical_decomposition (by linarith : 0 ≤ p+1)
      (ht.mono (by linarith)) (Real.exp (-p)/2) (by positivity) (half_inv_budget p)
  exact select_top D T hp (verticalDecompositionBudget_nonneg (by linarith : 0 ≤ p+1))
    (hcost p hp) S hs hbias η V hcard hh hV hη hz herr

end Chowla.Vertical
end
end

-- Chowla.Vertical.Central
/-! # Isometric circle translation by an arbitrary rational central direction

The central vector may lie outside the top layer. Clearing the denominators
in its coordinates and multiplying by the lattice grid gives a usable
period, whether or not that period is primitive.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Central
open Module NilpotentLieBCHGroup Real
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (v : L)

def period := D.grid * arrayDenominator (D.basis.equivFun v)

theorem period_pos : 0 < period D v :=
  Nat.mul_pos D.grid_pos (arrayDenominator_pos _)

def direction : ℝ ⊗[ℚ] L :=
  rationalLieInclusion ((period D v : ℚ) • v)

theorem direction_eq :
    direction D v = (period D v : ℝ) • rationalLieInclusion v := by
  simp only [direction, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem direction_ne (hv : v ≠ 0) : direction D v ≠ 0 := by
  rw [direction_eq]
  refine smul_ne_zero (Nat.cast_ne_zero.mpr (period_pos D v).ne') ?_
  intro h
  exact hv (rationalLieInclusion_injective D.basis (h.trans (map_zero _).symm))

theorem direction_lattice : (⟨direction D v⟩ : D.RealGroup) ∈ D.realLattice := by
  refine Subgroup.mem_map.mpr ⟨⟨(period D v : ℚ) • v⟩,?_,rfl⟩
  have he : D.basis.equivFun ((period D v : ℚ) • v) ∈ scaledIntegerGrid D.grid := by
    refine ⟨clearedArray (D.basis.equivFun v),?_⟩
    rw [map_smul]
    ext i
    change (period D v : ℚ) * D.basis.equivFun v i =
      (D.grid : ℚ) * (clearedArray (D.basis.equivFun v) i : ℚ)
    rw [clearedArray_cast, period, Nat.cast_mul, mul_assoc]
  have h := D.inner_grid he
  change (⟨D.basis.equivFun.symm (D.basis.equivFun
    ((period D v : ℚ) • v))⟩ : D.filtration.Group) ∈ D.lattice at h
  rwa [LinearEquiv.symm_apply_apply] at h

theorem direction_central (hz : ∀ w : L, ⁅v,w⁆ = 0) (x : ℝ ⊗[ℚ] L) :
    ⁅direction D v, x⁆ = 0 := by
  rw [direction_eq, smul_lie, rationalLieInclusion_central v hz, smul_zero]

theorem period_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    (period D v : ℝ) ≤ exp (p + d*p) := by
  rw [period, Nat.cast_mul, exp_add, Real.exp_nat_mul, arrayDenominator, Nat.cast_prod]
  refine mul_le_mul hD.2.1 ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _) (exp_nonneg _)
  calc
    _ ≤ ∏ _i : Fin d, exp p := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
      ((rationalLogHeight_le_iff _ _).mp (hv i)).2
    _ = _ := by simp

theorem norm_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    coordinateL2Norm ((D.basis.baseChange ℝ).equivFun (direction D v)) ≤ exp (p^2+3*p) := by
  have hp := (Nat.cast_nonneg _).trans hD.1
  have ha (q : ℚ) (hq : rationalLogHeight q ≤ p) : |(q:ℝ)| ≤ exp p := by
    have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
    have hnum : |(q.num:ℝ)| ≤ exp p := by
      simpa using ((rationalLogHeight_le_iff _ _).mp hq).1
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  refine (coordinateL2Norm_le_card_bound _
    (mul_nonneg (Nat.cast_nonneg (period D v)) (exp_nonneg p)) ?_).trans ?_
  · intro i
    change |(D.basis.baseChange ℝ).repr (direction D v) i| ≤ _
    rw [direction_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), rationalLieInclusion_coordinates]
    exact mul_le_mul_of_nonneg_left (ha _ (hv i)) (Nat.cast_nonneg _)
  · rw [Fintype.card_fin]
    have h₁ : (d:ℝ) + 1 ≤ exp p := (add_le_add hD.1 le_rfl).trans (Real.add_one_le_exp _)
    refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right (period_bound D v hD hv)
      (exp_nonneg _)) (by positivity) (exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hD.1 hp]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (hz : ∀ w : L, ⁅v,w⁆ = 0)

def action : let := D.metricSpace
    IsometricCircleAction D.Space := by
  let := D.metricSpace
  exact centralBCHCircleAction (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v)

theorem action_coe (r : ℝ) (x : D.Space) :
    let := D.metricSpace
    (action D v hz).act (r : Angle) x =
      realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (direction D v) r • x := by
  let := D.metricSpace
  exact centralBCHCircleAction_act_coe (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) r x

theorem displacement {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) (t : Angle) (x : D.Space) :
    let := D.metricSpace
    dist ((action D v hz).act t x) x ≤ exp (p^2 + 3*p) * ‖t‖ := by
  let := D.metricSpace
  exact (centralBCHCircleAction_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) t x).trans
    (mul_le_mul_of_nonneg_right (norm_bound D v hD hv) (norm_nonneg _))

theorem commutes (w : L) (hw : ∀ y : L, ⁅w,y⁆ = 0) :
    let := D.metricSpace
    (action D v hz).Commutes (action D w hw) := by
  let := D.metricSpace
  exact centralBCHCircleAction_commutes (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v) (direction D w)
    (direction_central D v hz) (direction_central D w hw)
    (direction_lattice D v) (direction_lattice D w)

end Central
end Chowla.Vertical
end
end

-- Chowla.Vertical.Twist
/-! # A half-turn in a nonzero central mode -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem half_turn {k : ℤ} (hk : k ≠ 0) :
    character (k • ((1 / 2 / (k : ℝ) : ℝ) : Angle)) = -1 := by
  have h := fourier_add_half_inv_index hk (by norm_num : (0:ℝ) < 1) (0 : Angle)
  simpa [fourier_apply,character] using h

theorem exists_twist {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) {k : ℤ} (hk : k ≠ 0) (f : D.Space → ℂ)
    (hf : let := D.metricSpace
      ∀ t x, f ((Central.action D v hz).act t x) = character (k • t) * f x) :
    ∃ z : D.RealGroup, z.coord ∈ (LieAlgebra.center ℚ L).toSubmodule.baseChange ℝ ∧
      (∀ x, Commute z x) ∧ ∀ x, f (z • x) = (-1:ℂ) * f x := by
  let := D.metricSpace
  let r := 1 / 2 / (k : ℝ)
  refine ⟨realBCHLine (Central.direction D v) r, ?_,
    realBCHLine_commute _ (Central.direction_central D v hz) _, ?_⟩
  · have hv : v ∈ (LieAlgebra.center ℚ L).toSubmodule := by
      intro y
      rw [← lie_skew,hz,neg_zero]
    change r • ((1:ℝ) ⊗ₜ[ℚ] ((Central.period D v:ℚ) • v)) ∈ _
    exact Submodule.smul_mem _ r
      (Submodule.tmul_mem_baseChange_of_mem 1
        (Submodule.smul_mem _ (Central.period D v:ℚ) hv))
  · intro x
    have h := hf (r : Angle) x
    rw [Central.action_coe,show character (k • (r : Angle)) = -1 from half_turn hk] at h
    exact h

end Chowla.Vertical
end
end

-- Chowla.Vertical.Descent
/-! # Descending the invariant part through a rational central quotient -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open Module NilpotentLieBCHGroup Real LocalSieve
open scoped TensorProduct

def quotientExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_rationalReconstructionLipschitzBound_exp s)

theorem quotientExponent_two (s : ℕ) : 2 ≤ quotientExponent s :=
  (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).1

section

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v})

include hI in
theorem central_representative (z : D.RealGroup) (h : z.coord ∈ I.toSubmodule.baseChange ℝ) :
    let := D.metricSpace
    ∃ t : Angle, ∀ x, (Central.action D v hz).act t x = z • x := by
  let := D.metricSpace
  rw [hI, Submodule.baseChange_span, Set.image_singleton] at h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  have hm : (Central.period D v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos D v).ne'
  refine ⟨((a / Central.period D v : ℝ) : Angle),?_⟩
  intro x
  rw [Central.action_coe]
  congr 1
  apply NilpotentLieBCHGroup.ext
  change (a / Central.period D v : ℝ) • Central.direction D v = z.coord
  rw [Central.direction_eq, smul_smul, div_mul_cancel₀ _ hm]
  exact ha

variable [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s e)

abbrev lineMap := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
  (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))] in
theorem lineMap_surjective (y : E.Space) :
    ∃ x : D.RealGroup, QuotientGroup.mk (lineMap D I E x) = y := by
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) y.coord
    exact ⟨⟨x⟩,congrArg QuotientGroup.mk (NilpotentLieBCHGroup.ext hx)⟩

variable {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p)

set_option maxHeartbeats 650000 in
include hI hp hD hE hΓ he in
theorem descend_one {Q Q' : ℕ} (hQ : (Q:ℝ) ≤ exp p)
    (hQ' : exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (f : D.Space → ℂ)
    (hf : let := D.metricSpace; LipschitzWith (Q:ℝ≥0) f)
    (hb : ∀ y, ‖f y‖ ≤ 1) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ g : E.Space → ℂ, LipschitzWith (Q':ℝ≥0) g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x : D.RealGroup, g (QuotientGroup.mk (lineMap D I E x)) =
        avg (Central.action D v hz) f (QuotientGroup.mk x) := by
  let := D.metricSpace
  let := E.metricSpace
  let A := Central.action D v hz
  let H := ⌈exp p⌉₊
  have hker (k : D.RealGroup) (hk : k ∈ (lineMap D I E).ker) (x : D.RealGroup) :
      avg A f (QuotientGroup.mk (k * x)) = avg A f (QuotientGroup.mk x) := by
    have hm := (realification_mkQ_eq_zero_iff I.toSubmodule k.coord).mp
      (congrArg (fun z : E.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
    obtain ⟨t,ht⟩ := central_representative D v hz I hI k hm
    have hact := congrArg (avg A f) (ht (QuotientGroup.mk x))
    exact hact.symm.trans (avg_invariant A f t _)
  have hl : LipschitzWith (Q:ℝ≥0) (avg A f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    refine avg_sub_le A hf.continuous hf.continuous fun t => ?_
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(A.isometry_act t).dist_eq])
  have hu : ∀ y, ‖avg A f y‖ ≤ ((1:ℝ≥0):ℝ) := by simpa using avg_norm A hb
  let : MetricSpace (D.RealGroup ⧸ D.lattice.map realificationHom) := D.metricSpace
  let : MetricSpace (E.RealGroup ⧸ E.lattice.map realificationHom) := E.metricSpace
  obtain ⟨g,hg,hgl,hgu⟩ := exists_lipschitz_realification_reconstruction
    D.basis E.basis (lieQuotientMap I) (lieQuotientMap_surjective I) D.lattice E.lattice hΓ
    D.grid E.grid H D.grid_pos E.grid_pos (one_le_ceil_exp p) D.outer_grid E.outer_grid
    (fun i j => rationalHeightLE_ceil_exp (he i j))
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (avg A f) hker Q 1 hl hu
  refine ⟨g,hgl.weaken ?_,fun y => (hgu y).trans_eq NNReal.coe_one,hg⟩
  rw [Fintype.card_fin,Fintype.card_fin,← NNReal.coe_le_coe,NNReal.coe_natCast]
  refine le_trans ?_ hQ'
  exact (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).2
    d e H Q 1 (p+1) (by linarith) (hD.1.trans (by linarith))
    (hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    (by simpa using hQ.trans (exp_le_exp.mpr (show p ≤ p+1 by linarith)))
    (by simpa using Real.one_le_exp (show 0 ≤ p+1 by linarith))

include hI hp hD hE hΓ he in
theorem descend_allowed {N Q Q' : ℕ} (hQ : (Q:ℝ) ≤ exp p)
    (hQ' : exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    (F : ℕ → D.Space → ℂ) (hf : let := D.metricSpace; Allowed N Q dist F) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ G : ℕ → E.Space → ℂ, Allowed N Q' dist G ∧ ∀ n < N, ∀ x : D.RealGroup,
      G n (QuotientGroup.mk (lineMap D I E x)) =
        family (Central.action D v hz) F n (QuotientGroup.mk x) := by
  classical
  let := D.metricSpace
  let := E.metricSpace
  have h₀ (n : ℕ) (hn : n < N) := descend_one D v hz I hI E hp hD hE hΓ he hQ hQ'
    (F n) (allowed_lip hf hn) (hf.1 n hn)
  choose! G hl hu hg using h₀
  refine ⟨G,?_,hg⟩
  have ha := LocalLift.enlarge (allowed (Central.action D v hz) hf)
    (fun _ _ => dist_nonneg) hqq
  obtain ⟨_,q,hq,hq',c,hc,h⟩ := ha
  refine ⟨hu,q,hq,hq',c,hc,?_⟩
  intro n hn m hm he₁ he₂ x y
  have ht : ‖G n x - G m x‖ ≤ Q' * |(n:ℝ)/N-(m:ℝ)/N| := by
    obtain ⟨z,rfl⟩ := lineMap_surjective D I E x
    rw [hg n hn,hg m hm]
    have hr := h n hn m hm he₁ he₂ (QuotientGroup.mk z) (QuotientGroup.mk z)
    rw [dist_self,add_zero] at hr
    exact hr
  have hs := (hl m hm).dist_le_mul x y
  rw [dist_eq_norm, NNReal.coe_natCast] at hs
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub (G n x) (G m x) (G m y)).trans
    (add_le_add ht hs)

end
end Chowla.Vertical
end
end

-- Chowla.Vertical.Modes
/-! # Simultaneous central frequency extraction for separated blocks -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open NilpotentLieBCHGroup

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

/-- The character coordinates refer to actual periods of rational central
lines. They need not be primitive periods. -/
def Mode (G : Geometry s d) (v : Fin r → G.L) (k : Fin r → ℤ) (T : Nil G) : Prop :=
  ∀ i (t : ℝ) y,
    T.observable (realBCHLine
      (hnil := G.model.filtration.realification.lowerCentralSeries_eq_bot)
      (Central.direction G.model (v i)) t • y) =
        character (k i • (t : Angle)) * T.observable y

def modeCost (p : ℝ) : ℝ :=
  let b := p^2 + 3*p + 4
  p + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4

theorem modeCost_ge (hp : 0 ≤ p) : p ≤ modeCost p := by
  unfold modeCost
  exact ((le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))

theorem modeCost_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → modeCost p ≤ (p+C)^C := by
  let b : Polynomial ℕ := Polynomial.X ^ 2 + 3 * Polynomial.X + 4
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4)
  exact ⟨C,hC,fun p hp => by simpa [modeCost,b,Polynomial.eval₂_pow] using h p hp⟩

theorem many_mono (h : D.Many (exp p) (NativeTest G D.h p)) (hpq : p ≤ q) :
    D.Many (exp q) (NativeTest G D.h q) := by
  refine (h.mono (exp_le_exp.mpr hpq)).map ?_
  rintro u f _ ⟨T,hT⟩
  exact ⟨T,hT.mono hpq⟩

/-- Every retained block uses the original geometry. All blocks use one
frequency, and the cutoff and periodic multiplier on each are untouched. -/
theorem many_modes (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p)
    (hr : r ≤ d) (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p)
    (hq : modeCost p ≤ q) :
    ∃ k : Fin r → ℤ, (∀ i, |(k i:ℝ)| ≤ exp q) ∧ D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v k t) := by
  classical
  let := G.model.metricSpace
  let A i := Central.action G.model (v i) (hz i)
  let b := p^2 + 3*p + 4
  let B : ℝ≥0 := ⟨exp (p^2 + 3*p), exp_nonneg _⟩
  have hp₀ := zero_le_one.trans hp
  have hpb : p+3 ≤ b := by dsimp [b]; nlinarith [sq_nonneg p]
  have hb : 0 ≤ b := by linarith
  have hr' : (Fintype.card (Fin r):ℝ) ≤ b := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hr).trans (hG.1.trans (by linarith))
  have hδ : (1/(2*exp p)/2)⁻¹ ≤ exp b := by
    rw [inv_div, div_div_eq_mul_div, div_one]
    refine le_trans ?_ (exp_le_exp.mpr hpb)
    rw [exp_add, show 2 * (2 * exp p) = exp p * 4 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (exp_nonneg _)
  have hB : (B:ℝ) ≤ exp b := exp_le_exp.mpr (by dsimp [b]; linarith)
  obtain ⟨J,inst,ν,V,hcard,hheight,_,hops⟩ := exists_uniform_controlled_commuting_circle_operators
    A (fun i j => Central.commutes G.model (v i) (hz i) (v j) (hz j)) B
      (fun i => Central.displacement G.model (v i) (hz i) hG (hv i))
    _ b (by positivity) hb hr' hB hδ
  have hpq := (modeCost_ge hp₀).trans hq
  have hcost : p + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4 ≤ q := hq
  have hbig : 2 * exp p * exp (2*b*(2*b+2)^4) ≤ exp q := by
    refine le_trans ?_ (exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (2*b+2)^4)).trans hcost))
    rw [exp_add,exp_add,mul_comm (2:ℝ) (exp p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 1]) (exp_nonneg _)) (exp_nonneg _)
  suffices h' : ∃ j, D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v (ν j) t) by
    obtain ⟨j,hj⟩ := h'
    refine ⟨ν j,fun i => (hheight j i).trans (exp_le_exp.mpr ?_),hj⟩
    exact (le_add_of_nonneg_left (by positivity)).trans hcost
  apply many_component hd hy h (exp_le_exp.mpr hpq) hpq (exp_pos _) hcard hbig
    (fun j => Mode G v (ν j))
  intro t ht ht₁
  have hlip : (t.lipBound:ℝ) ≤ exp b := by
    refine le_trans ?_ (exp_le_exp.mpr (show p ≤ b by linarith))
    exact (le_add_of_nonneg_left (by positivity)).trans
      (RationalFilteredNilmanifold.Niltest.observable_budget ht)
  obtain ⟨hU,hchar,_,herr⟩ := hops t.observable t.lipBound t.normBound t.lipschitz t.norm_le hlip
  let U (j : J) : Nil G := {t with
    observable := V j t.observable
    lipschitz := (hU j).1
    norm_le := (hU j).2}
  refine ⟨U, fun j => ⟨ht.mono hpq,ht₁,?_⟩,fun x => herr (QuotientGroup.mk
    (G.model.filtration.realification.polynomialOrbitEval _ x t.orbit))⟩
  intro i a y
  have h₁ := hchar j i (a : Angle) y
  unfold A at h₁
  rw [Central.action_coe] at h₁
  exact h₁

end Chowla.Vertical
end
end

-- Chowla.Vertical.Combination
/-! # The character on sums of central directions -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open NilpotentLieBCHGroup Module

variable {s d r : ℕ} {G : Geometry s d} {v : Fin r → G.L}
  {k : Fin r → ℤ} {T : Nil G}

def Invariant (G : Geometry s d) (z : G.L) (T : Nil G) : Prop :=
  ∀ a : G.model.RealGroup, a.coord ∈ (Submodule.span ℚ {z}).baseChange ℝ →
    ∀ x, T.observable (a • x) = T.observable x

theorem Mode.sum_character (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (a : Fin r → ℝ) (S : Finset (Fin r)) (x : G.model.Space) :
    T.observable ((⟨∑ i ∈ S, a i • Central.direction G.model (v i)⟩ : G.model.RealGroup) • x) =
      character ((∑ i ∈ S, (k i:ℝ) * a i : ℝ) : Angle) * T.observable x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,AddCircle.coe_zero,character_zero,one_mul]
    exact congrArg _ (one_smul G.model.RealGroup x)
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have he : (⟨a i • Central.direction G.model (v i) +
                  ∑ j ∈ S, a j • Central.direction G.model (v j)⟩ : G.model.RealGroup) =
        realBCHLine (Central.direction G.model (v i)) (a i) *
          (⟨∑ j ∈ S, a j • Central.direction G.model (v j)⟩ : G.model.RealGroup) := by
      apply NilpotentLieBCHGroup.ext
      exact (lieBCH_eq_add_of_lie_eq_zero
        G.model.filtration.realification.lowerCentralSeries_eq_bot
        (a := a i • Central.direction G.model (v i))
        (b := ∑ j ∈ S, a j • Central.direction G.model (v j))
        (by rw [smul_lie,Central.direction_central _ _ (hv i),smul_zero])).symm
    rw [he,mul_smul,h i,ih,← AddCircle.coe_zsmul,zsmul_eq_mul,AddCircle.coe_add,
      character_add,mul_assoc]

theorem Mode.invariant_combination (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    {z : G.L} {c : Fin r → ℤ}
    (hz : z = ∑ i, (c i:ℚ) • ((Central.period G.model (v i):ℚ) • v i))
    (hc : (∑ i, c i*k i) = 0) : Invariant G z T := by
  intro g hg x
  rw [Submodule.baseChange_span,Set.image_singleton] at hg
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hg
  let a i := t * (c i:ℝ)
  have he : g =
      (⟨∑ i, a i • Central.direction G.model (v i)⟩ : G.model.RealGroup) := by
    apply NilpotentLieBCHGroup.ext
    change g.coord = ∑ i, a i • Central.direction G.model (v i)
    change t • rationalLieInclusion z = g.coord at ht
    rw [← ht,hz,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a i = t * (c i:ℝ) from rfl,mul_smul]
    simp only [Int.cast_smul_eq_zsmul,map_zsmul,Central.direction]
  have hzero : (∑ i, (k i:ℝ)*a i) = 0 := by
    have hcr : (∑ i, (c i:ℝ)*(k i:ℝ)) = 0 := by exact_mod_cast hc
    calc
      _ = t * (∑ i, (c i:ℝ)*(k i:ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold a; ring
      _ = 0 := by rw [hcr,mul_zero]
  rw [he,h.sum_character hv,hzero,AddCircle.coe_zero,character_zero,one_mul]

theorem Mode.invariant_of_zero (h : Mode G v k T) {i : Fin r} (hk : k i = 0) :
    Invariant G (v i) T := by
  intro g hg x
  rw [Submodule.baseChange_span,Set.image_singleton] at hg
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hg
  have hm : (Central.period G.model (v i):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos G.model (v i)).ne'
  have he : g = realBCHLine (Central.direction G.model (v i)) (t / Central.period G.model (v i)) := by
    apply NilpotentLieBCHGroup.ext
    change g.coord = (t / Central.period G.model (v i)) • Central.direction G.model (v i)
    rw [Central.direction_eq,smul_smul,div_mul_cancel₀ _ hm]
    exact ht.symm
  rw [he,h i,hk,zero_smul,character_zero,one_mul]

theorem Mode.vertical (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    {i : Fin r} (hk : k i ≠ 0) : Terminal.VerticalTest T := by
  let := G.model.metricSpace
  have he (t : Angle) (x : G.model.Space) :
      T.observable ((Central.action G.model (v i) (hv i)).act t x) =
        character (k i • t) * T.observable x := by
    induction t using QuotientAddGroup.induction_on with
    | H t =>
      exact (congrArg T.observable (Central.action_coe G.model (v i) (hv i) t x)).trans (h i t x)
  obtain ⟨z,hz,hcomm,hf⟩ := exists_twist G.model (v i) (hv i) hk T.observable he
  exact ⟨z,hz,hcomm,-1,by norm_num,hf⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Dichotomy
/-! # A rational central kernel or a one-dimensional vertical character -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open Module RationalFilteredNilmanifold

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem center_rank (v : Fin r → G.L) (hc : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hspan : ∀ w : G.L, (∀ y : G.L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v))
    (hl : LinearIndependent ℚ v) :
    finrank ℚ (LieAlgebra.center ℚ G.L) = r := by
  have he : (LieAlgebra.center ℚ G.L).toSubmodule = Submodule.span ℚ (Set.range v) := by
    apply le_antisymm
    · intro w hw
      exact hspan w (fun y => by rw [← lie_skew,show ⁅y,w⁆ = 0 from hw y,neg_zero])
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩ y
      rw [← lie_skew,hc,neg_zero]
  change finrank ℚ (LieAlgebra.center ℚ G.L).toSubmodule = r
  rw [he,finrank_span_eq_card hl,Fintype.card_fin]

theorem center_pos (hcomm : ¬(∀ x y : G.L, ⁅x,y⁆ = 0)) (v : Fin r → G.L)
    (hspan : ∀ w : G.L, (∀ y : G.L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) :
    0 < r := by
  by_contra! hr
  have h₀ : r = 0 := by omega
  subst r
  obtain ⟨x,hx⟩ := not_forall.mp hcomm
  obtain ⟨y,hy⟩ := not_forall.mp hx
  obtain ⟨z,hz,_,hc⟩ := LocalLift.central_in_kernel G.model.filtration
    (0 : G.L →ₗ⁅ℚ⁆ G.L) ⟨⁅x,y⁆,hy,rfl⟩
  have he := hspan z hc
  have hem : Set.range v = ∅ := Set.range_eq_empty v
  rw [hem,Submodule.span_empty] at he
  exact hz he

def frequencyCost (p : ℝ) := modeCost p + p + p^2

theorem many_central (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ¬(∀ x y : G.L, ⁅x,y⁆ = 0))
    (hq : (frequencyCost ((p+4)^14) + 4)^4 ≤ q) :
    (∃ v : G.L, v ≠ 0 ∧ (∀ w : G.L, ⁅v,w⁆ = 0) ∧
      (∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ q) ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G v t)) ∨
    (finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t)) := by
  classical
  let a := (p+4)^14
  let b := frequencyCost a
  have hpa : p ≤ a := by
    have hp' : 1 ≤ p+4 := by linarith
    exact (show p ≤ p+4 by linarith).trans (le_self_pow₀ hp' (by decide))
  have ha := hp.trans hpa
  have ha₀ := zero_le_one.trans ha
  have hmb : modeCost a ≤ b := (le_add_of_nonneg_right ha₀).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hab := (modeCost_ge ha₀).trans hmb
  have hb := ha.trans hab
  have hbq : b ≤ q := (show b ≤ b+4 by linarith).trans
    ((le_self_pow₀ (by linarith : 1 ≤ b+4) (by decide : 4 ≠ (0:ℕ))).trans hq)
  have hGa := GeometryComplexityLE.mono G.model hG hpa
  obtain ⟨r,v,hr,hc,hv,hs,hl⟩ := Terminal.Center.basis G.model hp hG
  have hr₀ := center_pos (G:=G) hcomm v hs
  obtain ⟨k,hk,hm⟩ := many_modes hd hy (many_mono h hpa) ha hGa hr v hc hv hmb
  have hchoose (z : G.L) (hz : z ≠ 0) (hz' : ∀ w : G.L, ⁅z,w⁆ = 0)
      (hheight : ∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q)
      (hi : ∀ t : Nil G, Mode G v k t → Invariant G z t) :
      z ≠ 0 ∧ (∀ w : G.L, ⁅z,w⁆ = 0) ∧
        (∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q) ∧
        D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G z t) := by
    refine ⟨hz,hz',hheight,(hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hbq,hi t ht'⟩
  by_cases hr' : 2 ≤ r
  · let m i := Central.period G.model (v i)
    have hmb' (i : Fin r) : (m i:ℝ) ≤ exp b := by
      refine (Central.period_bound G.model (v i) hGa (hv i)).trans (exp_le_exp.mpr ?_)
      have h₁ : 0 ≤ modeCost a := ha₀.trans (modeCost_ge ha₀)
      have h₂ := mul_le_mul_of_nonneg_right hGa.1 ha₀
      exact add_le_add (le_add_of_nonneg_left h₁) (h₂.trans_eq (sq a).symm)
    obtain ⟨z,hz,hc',hh,c,he,hz'⟩ := Terminal.Center.line G.model.basis hb hr' v hc
      (fun i j => (hv i j).trans hab) hl k hk m
      (fun i => Central.period_pos G.model (v i)) hmb'
    exact Or.inl ⟨z,hchoose z hz hc' (fun i => (hh i).trans hq)
      (fun _ ht => ht.invariant_combination hc he hz')⟩
  let i : Fin r := ⟨0,hr₀⟩
  by_cases hk₀ : k i = 0
  · exact Or.inl ⟨v i,hchoose _ (hl.ne_zero i) (hc i)
      (fun j => (hv i j).trans (hab.trans hbq)) (fun _ ht => ht.invariant_of_zero hk₀)⟩
  refine Or.inr ⟨(center_rank (G:=G) v hc hs hl).trans (by omega),
    (hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
  rintro u f _ ⟨t,ht,ht'⟩
  exact ⟨t,ht.mono hbq,ht'.vertical hc hk₀⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Abelian
/-! # The scalar polynomial in an abelian central mode -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open Module NilpotentLieBCHGroup

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem abelian_mode (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0) (k : Fin d → ℤ)
    {t : Nil G} (ht : Mode G G.model.basis k t) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℤ,
      t.eval (fun _ => n) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (P.eval (n:ℝ)) := by
  classical
  let m i := Central.period G.model (G.model.basis i)
  let e := G.model.basis.baseChange ℝ
  let L : (ℝ ⊗[ℚ] G.L) →ₗ[ℝ] ℝ := ∑ i, ((k i:ℝ) / m i) • e.coord i
  have hL (v : ℝ ⊗[ℚ] G.L) : L v = ∑ i, (k i:ℝ) * (e.repr v i / m i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hobs (g : G.model.RealGroup) :
      t.observable (QuotientGroup.mk g) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (L g.coord) := by
    let a (i : Fin d) := e.repr g.coord i / m i
    have hcoord : (∑ i, a i • Central.direction G.model (G.model.basis i)) = g.coord := by
      refine (sum_congr rfl (fun i _ => ?_)).trans (e.sum_repr _)
      have hm : (m i : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Central.period_pos G.model (G.model.basis i)).ne'
      rw [Central.direction_eq,smul_smul,show a i = e.repr g.coord i / m i from rfl,
        div_mul_cancel₀ _ hm]
      exact congrArg (fun w => e.repr g.coord i • w) (Basis.baseChange_apply ℝ G.model.basis i).symm
    have hh := ht.sum_character (fun i => hcomm (G.model.basis i)) a univ
      (QuotientGroup.mk (1 : G.model.RealGroup))
    rw [hcoord,show (⟨g.coord⟩ : G.model.RealGroup) = g from rfl,
      MulAction.Quotient.smul_mk,smul_eq_mul,mul_one] at hh
    rw [hh,hL,mul_comm]
    exact rfl
  obtain ⟨P,hP,he⟩ := scalar_orbit (L.restrictScalars ℚ) t.orbit.log t.orbit.degreeLE
  refine ⟨P,hP,fun n => ?_⟩
  rw [RationalFilteredNilmanifold.Niltest.eval,hobs,
    NilpotentLieFiltration.polynomialOrbitEval_coord,← he]
  rfl

theorem many_abelian (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0)
    (hq : modeCost p ≤ q) :
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) := by
  have hv (i j : Fin d) : rationalLogHeight (G.model.basis.repr (G.model.basis i) j) ≤ p := by
    rw [Basis.repr_self_apply]
    split <;> simpa [rationalLogHeight] using (zero_le_one.trans hp)
  obtain ⟨k,_,hk⟩ := many_modes hd hy h hp hG le_rfl G.model.basis
    (fun i => hcomm (G.model.basis i)) hv hq
  apply hk.map
  rintro u f _ ⟨t,ht,hm⟩
  obtain ⟨P,hP,he⟩ := abelian_mode hcomm k hm
  obtain ⟨l,r,m,hl,hr,ht',hpos,hb,ψ,hper,hunit,hf⟩ := ht.data
  let z := t.observable (QuotientGroup.mk (1:G.model.RealGroup))
  have hz : ‖z‖ ≤ 1 := (t.norm_le _).trans (by exact_mod_cast ht.norm)
  refine ⟨P,hP,l,r,m,hl,hr,ht',hpos,hb,fun n => ψ n * z,?_,?_,?_⟩
  · intro n
    exact congrArg (fun w => w*z) (hper n)
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hunit n)
  · intro n
    simp only [hf n,he,Int.cast_natCast,z,mul_assoc]

end Chowla.Vertical
end
end
