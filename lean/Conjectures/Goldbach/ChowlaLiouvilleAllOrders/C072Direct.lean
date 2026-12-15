import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C060Waves
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C069MarkedGraph

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.OrbitNet.Metric
/-! # Passing from the quotient metric to the polynomial coordinates -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem translated_bound (Γ : Subgroup G.realification.Group)
    (hΓ : IsClosed (Γ : Set G.realification.Group)) (F : G.realification.Group ⧸ Γ → ℂ)
    {K : ℝ≥0} (hF : letI := quotientMetricSpace (e.baseChange ℝ) Γ hΓ; LipschitzWith K F)
    (a b : G.realification.Group) :
    ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ (K:ℝ)*relativeSize G e a b := by
  let := rightMetricSpace (hnil := G.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  let := quotientMetricSpace (e.baseChange ℝ) Γ hΓ
  have hmk := quotientMetricSpace_lipschitz_mk (e.baseChange ℝ) Γ hΓ
  have hl : LipschitzWith K (fun x : G.realification.Group => F (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hF.comp hmk
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left
    (dist_le_coordinateL2Norm_mul_inv (e.baseChange ℝ) a b) K.coe_nonneg)

variable (Λ : Subgroup G.Group)

theorem metric_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (hout : bchSubgroupCoordinates e Λ ⊆ denominatorGrid l)
    (F : G.realification.Group ⧸ (Λ.map NilpotentLieBCHGroup.realificationHom) → ℂ) {K : ℝ≥0}
    (hF : letI := realificationQuotientMetricSpace e Λ l hl hout; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) x t) - F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) y t)‖ ≤ η :=
  grid_labels G e Λ hl hin F K.coe_nonneg
    (translated_bound G e (Λ.map NilpotentLieBCHGroup.realificationHom) (realification_subgroup_closed_discrete e Λ l hl hout).1 F hF)

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Native
/-! # Entropy of the univariate orbits on a fixed rational nilmanifold -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- One Lipschitz observable on the fixed space gives a family over all
polynomial orbits, with a logarithmic bound on the number of bits needed
to specify any initial segment up to uniform error η. -/
theorem orbit_labels (D : RationalFilteredNilmanifold L s d)
    (F : D.Space → ℂ) {K : ℝ≥0} (hF : letI := D.metricSpace; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit D.filtration.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point D.filtration.realification D.realLattice x t) -
              F (point D.filtration.realification D.realLattice y t)‖ ≤ η :=
  metric_labels D.filtration D.basis D.lattice D.grid_pos D.inner_grid D.outer_grid F hF

end Chowla.OrbitNet
end
end

-- Chowla.Direct.NativeSource
/-! # A fixed source of polynomial nilsequences

One uses all polynomial orbits on the listed spaces but only finitely
many observables, chosen once for the inverse theorem. Reading a word
on a subprogression does not change its observable.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct Classical

namespace Chowla.Direct

variable {s d : ℕ} {q : ℝ}

namespace Geometry

variable {D : Geometry s d}

theorem word_affine (a : D.Observable q) (g : D.Orbit)
    (u : ℤ) (p : ℕ) :
    ∃ g' : D.Orbit, ∀ n, word a g' n = word a g (u + p * n) := by
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C (u:ℚ) + MvPolynomial.C (p:ℚ) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 (p:ℚ)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  refine ⟨F.polynomialOrbitSubstitute f hf g, fun n => ?_⟩
  exact congrArg (fun y : F.Group => a.val.observable (QuotientGroup.mk y))
    (F.polynomialOrbitSubstitute_eval f hf g (fun _ => n)
      (fun _ => u + p * n) (fun _ => by simp [f]))

theorem word_codes (a : D.Observable q) : LogCodes (word a) :=
  OrbitNet.orbit_labels D.model a.val.observable a.val.lipschitz

def family (D : Geometry s d) (q : ℝ) : ModelFamily where
  Observable := D.Observable q
  Param := D.Orbit
  word := word
  bounded := word_bound
  affine a g u p _ := word_affine a g u p
  freeze := D.freeze q

end Geometry

namespace Roster

variable (B : Roster s q)

def families (i : B.I) : ModelFamily := (B.space i).family q

abbrev Selection := ModelFamily.Selection B.families

def source (S : B.Selection) : Wave.Source := ModelFamily.source B.families S

theorem source_mem_iff (S : B.Selection) (u : ℤ → ℂ) :
    u ∈ (B.source S).tests ↔ u = 0 ∨
      ∃ i : B.I, ∃ a ∈ S i, ∃ g : (B.space i).Orbit, Geometry.word a g = u := by
  constructor
  · rintro ⟨_ | ⟨⟨i,a⟩,g⟩,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,a.val,a.property,g,rfl⟩
  · rintro (rfl | ⟨i,a,ha,g,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨⟨i,⟨a,ha⟩⟩,g⟩,rfl⟩

theorem source_codes (S : B.Selection) :
    LogCodes (Family.value (ModelFamily.picked B.families S)) :=
  ModelFamily.source_codes S (fun _ a => Geometry.word_codes a)

end Roster

/-- Concrete presentation of a source by a fixed finite list and a
finite set of frozen observables on each model. -/
def NativeSource (s : ℕ) (q : ℝ) (A : Wave.Source) : Prop :=
  ∃ B : Roster s q, ∃ S : B.Selection, A = B.source S

theorem NativeSource.mem {A : Wave.Source} (hA : NativeSource s q A)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : u = 0 ∨ NativeWord s q u := by
  obtain ⟨B,S,rfl⟩ := hA
  rcases (B.source_mem_iff S u).mp hu with h | ⟨i,a,_,g,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Geometry.intrinsic_word a g)

end Chowla.Direct
end
end

-- Chowla.Direct.Frozen
/-! # Inverse witnesses with a finite number of frozen observables -/

noncomputable section

open OAI.Erdos3 Real

namespace Chowla.Direct

variable {s : ℕ} {p q : ℝ}

/-- Uniform approximation on all integers, before the input or its
length has been chosen. The complexity stays independent of the mesh. -/
theorem Roster.exists_frozen (B : Roster s q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : B.Selection,
      ∀ u, B.Realizes u → ∃ w ∈ (B.source S).tests, ∀ n, ‖u n - w n‖ ≤ ε :=
  ModelFamily.exists_selection B.families hε hε1

/-- A single list and a single set of observables suffice for all
positive interval lengths. The factor of two is paid only once. -/
theorem Roster.exists_frozen_inverse (B : Roster s q) (hp : 0 ≤ p)
    (hB : ∀ u, NativeWord s p u → B.Realizes u) (δ : ℝ)
    (hinv : ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p)) (NativeWord s p)) :
    ∃ A : Wave.Source, NativeSource s q A ∧
      ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p) / 2) (fun u => u ∈ A.tests) := by
  have he : exp (-p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  obtain ⟨S,hS⟩ := ModelFamily.exists_selection B.families
    (show 0 < exp (-p) / 2 by positivity) (by linarith)
  refine ⟨B.source S,⟨B,S,rfl⟩,fun M hM => ?_⟩
  rw [show exp (-p) / 2 = exp (-p) - exp (-p) / 2 by ring]
  apply hS.inverseOn (s+1) M hM
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv M hM f hf hG
  exact ⟨u,hB u hu,hc⟩

theorem NativeSource.bounds_of_cycle {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) {c : ℕ}
    (hcycle : ∀ r : ℝ, 0 ≤ r → ∀ u, NativeWord s r u → CyclicWitness s c r u) :
    SourceBounds s A := by
  obtain ⟨B,S,rfl⟩ := hA
  refine ModelFamily.source_bounds (c := c) (T := B.families) hs S
    (fun _ a => Geometry.word_codes a) q ?_
  intro r hr i a x
  exact hcycle r (hq.trans hr) _ ((Geometry.intrinsic_word a x).mono hr)

end Chowla.Direct
end

-- Chowla.Direct.Builder
/-! # Assembling a single fixed source from the intrinsic inputs

The direct estimate and the inverse need only agree on the degree.
Their complexity exponents, as well as the cost of passing to a finite
list of models, can be chosen independently.
-/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

/-- The cyclic detector uses a single input indexed by Fin 1. The
inverse uses Unit. The relabeling incurs no loss. -/
theorem NativeWord.fin {s : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u) :
    ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Fin 1 => 1),
      T.ComplexityLE p ∧ (fun n : ℤ => T.eval (fun _ => n)) = u := by
  obtain ⟨d,D,T,hT,_,rfl⟩ := hu
  let f := fun _ : Unit => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Fin 1 => 1) 1 :=
    weightedSupportLE_X (fun _ : Fin 1 => 1) 0
  let F := D.model.filtration.realification
  let S : D.model.Niltest (fun _ : Fin 1 => 1) :=
    {T with orbit := F.polynomialOrbitSubstitute f hf T.orbit}
  refine ⟨d,D,S,hT,funext fun n => ?_⟩
  exact congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => n) (fun _ => n)
      (fun _ => MvPolynomial.aeval_X _ _))

theorem source_of_intrinsic (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ)
    (hinverse : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)))
    (hfinite : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u)
    (hdirect : ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u →
      CyclicWitness s c p u) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A := by
  obtain ⟨C,_,hinv⟩ := hinverse
  obtain ⟨D,_,hroster⟩ := hfinite
  obtain ⟨c,_,hcycle⟩ := hdirect
  let p := max 2 (-log δ)
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 ≤ p := by linarith
  have hδ' : exp (-p) ≤ δ := by
    rw [← exp_log hδ,exp_le_exp]
    linarith [show -log δ ≤ p from le_max_right _ _]
  let r := (p + C)^C
  have hr : 0 ≤ r := by unfold r; positivity
  have hi (M : ℕ) (hM : 0 < M) :
      Sieve.InverseOn (s+1) M δ (exp (-r)) (NativeWord s r) :=
    fun f hf hG => hinv p hp M hM f hf (hδ'.trans_lt hG)
  obtain ⟨B,hB⟩ := hroster r hr
  obtain ⟨A,hA,hI⟩ := B.exists_frozen_inverse hr hB δ hi
  have hq : 0 ≤ (r + D)^D := by positivity
  exact ⟨A,exp (-r) / 2,by positivity,hI,hA.bounds_of_cycle hs hq hcycle,_,hq,hA⟩

end Chowla.Direct
end

-- Chowla.Direct.Target
/-! # Required comparison for the bundle of sparse witnesses -/

noncomputable section
noncomputable section

open Real
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track admitted track)

/-- At the indicated input precision, the base can contain exponentially
many factors. The extra fiber has bounded dimension independently of
that precision. -/
def BundleComparison (s s₀ k C : ℕ) (q₀ : ℝ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
    let p := exp ((q+d)^d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ log P →
      exp ((p+C)^C) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, admitted s q (R i)) →
      ∀ {k' : ℕ}, k' ≤ k → ∀ F : Geometry s₀ k', F.model.GeometryComplexityLE q₀ →
        (Track.bundle R).Comparison (track F) (Law.primes P) (P*H)
          (exp q) (exp q₀) (1/T) (1/T)

end Chowla.Direct
end
end

-- Chowla.Direct.Joint
/-! # Product manifold for a finite tuple of tracks

The product lifts tuples of polynomial trajectories simultaneously.
Each coordinate projection is a filtered Lie map and its value agrees
before as well as after passage to the lattice quotient.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Real (exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (track)
open NilpotentLieFiltration (piRealOrbit_eval)

namespace Joint

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

theorem bound {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) :
    (space D).model.GeometryComplexityLE ((p+2)^2) :=
  pi_geometry (factors D) hp hι hD

def view (i : ι) : (space D).model.Space → (D i).model.Space :=
  productProjection (factors D) i

theorem height (i : ι) {p : ℝ} (hp : 0 ≤ p) (k : Fin (d i))
    (j : Fin (Fintype.card (Σ i, Fin (d i)))) :
    rationalLogHeight ((D i).model.basis.repr (projection D i ((space D).model.basis j)) k) ≤ p :=
  rationalLogHeight_le_of_height (productProjection_matrix_height (factors D) i j k)
    (by simpa using Real.one_le_exp_iff.mpr hp)

theorem view_read (i : ι) (g : (space D).Orbit) (n : ℕ) :
    view D i ((track (space D)).read g n) = (track (D i)).read (project D i g) n :=
  congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
    (projectOrbit_eval (space D).model.filtration (D i).model.filtration
      (projection D i) (layers D i) g (fun _ => n)).symm

theorem view_combine (i : ι) (g : ∀ i, (D i).Orbit) (n : ℕ) :
    view D i ((track (space D)).read (combine D g) n) = (track (D i)).read (g i) n := by
  rw [view_read,project_combine]

theorem lip {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) (i : ι)
    (x y : (space D).model.Space) :
    (track (D i)).d (view D i x) (view D i y) ≤
      exp ((p^2+p+3)^2) * (track (space D)).d x y := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let := (pi (factors D)).metricSpace
  let := (D i).model.metricSpace
  exact ((productProjection_lipschitz (factors D) i).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (productProjection_lipschitz_bound (factors D) hp hι hD i)
      ((track (space D)).nonneg x y))

/-- Product observable evaluated along the simultaneous trajectory. -/
def test {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) : (space D).Observable (productNiltestBudget p) := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let T := fun i => (a i).val
  have hc (i : ι) : (T i).ComplexityLE p := (a i).property.1
  have hb (i : ι) : (T i).normBound ≤ 1 := (a i).property.2
  exact ⟨unitBoundedPiNiltest (factors D) T hp hι hc hb,
    unitBoundedPiNiltest_complexity (factors D) T hp hι hc hb,le_rfl⟩

theorem test_orbit {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) :
    (test D hp hι a).val.orbit = combine D (fun i => (a i).val.orbit) := rfl

theorem test_observable {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (z : (space D).model.Space) :
    (test D hp hι a).val.observable z = ∏ i, (a i).val.observable (view D i z) := rfl

theorem test_eval {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (x : Unit → ℤ) :
    (test D hp hι a).val.eval x = ∏ i, (a i).val.eval x := by
  rw [Niltest.eval,test_observable,test_orbit]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (a i).val.observable
    (congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
      (piRealOrbit_eval (fun j => (D j).model.filtration) (fun j => (a j).val.orbit) x i))

end Joint
end Chowla.Direct
end
end

-- Chowla.Direct.Product
/-! # Products and constants as intrinsic words on the product nilmanifold -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

namespace Chowla.Direct.NativeWord

/-- The unit observable bound is retained, even when the number of
factors grows with the budget. -/
theorem prod {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ} (hι : (Fintype.card ι : ℝ) ≤ p)
    (u : ι → ℤ → ℂ) (hu : ∀ i, NativeWord s p (u i)) :
    NativeWord s (productNiltestBudget p) (fun x => ∏ i, u i x) := by
  classical
  have hp := (Nat.cast_nonneg _).trans hι
  unfold NativeWord at hu
  choose d D T hT using hu
  let a : ∀ i, (D i).Observable p := fun i => ⟨T i,(hT i).1,(hT i).2.1⟩
  let S := Joint.test D hp hι a
  refine ⟨_,Joint.space D,S.val,S.property.1,S.property.2,?_⟩
  funext x
  refine (Joint.test_eval D hp hι a (fun _ => x)).trans ?_
  exact Finset.prod_congr rfl (fun i _ => congrFun (hT i).2.2 x)

theorem exists_prod :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ},
      (Fintype.card ι : ℝ) ≤ p → ∀ u : ι → ℤ → ℂ, (∀ i, NativeWord s p (u i)) →
        NativeWord s ((p+C)^C) (fun x => ∏ i, u i x) := by
  obtain ⟨C,hC,hbound⟩ := exists_productNiltestBudget_bound
  refine ⟨C,hC,?_⟩
  intro ι _ s p hι u hu
  exact (prod hι u hu).mono (hbound p ((Nat.cast_nonneg _).trans hι))

theorem exists_mul :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s : ℕ} {p : ℝ}, 2 ≤ p → ∀ u v : ℤ → ℂ,
      NativeWord s p u → NativeWord s p v →
        NativeWord s ((p+C)^C) (fun x => u x * v x) := by
  obtain ⟨C,hC,hprod⟩ := exists_prod
  refine ⟨C,hC,?_⟩
  intro s p hp u v hu hv
  have h : ∀ i : Fin 2, NativeWord s p (![u,v] i) := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  simpa [Fin.prod_univ_two] using hprod (by simpa using hp) ![u,v] h

/-- The empty product of model spaces realizes constant tests, so the
zero word in the source requires no nonemptiness hypothesis. -/
theorem const (s : ℕ) {p : ℝ} (hp : 4 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun _ => z) := by
  let d := fun _ : Empty => 0
  let D : ∀ i, Geometry s (d i) := fun i => nomatch i
  let G := Joint.space D
  have hgeom : G.model.GeometryComplexityLE p :=
    (Joint.bound D (p := 0) le_rfl (by simp) (fun i => nomatch i)).mono G.model
      (by norm_num; exact hp)
  let T := RationalFilteredNilmanifold.Niltest.const G.model (fun _ : Unit => 1) z
  have hb : T.normBound ≤ 1 := by
    change ‖z‖₊ ≤ 1
    exact_mod_cast hz
  refine ⟨_,G,T,⟨hgeom,?_⟩,hb,rfl⟩
  change Real.log (2 + ‖z‖ + 0) ≤ p
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + ‖z‖ + 0)]

end Chowla.Direct.NativeWord
end
end

-- Chowla.Direct.Cross
/-! # A test on the product with its conjugate partner -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct.Joint

theorem exists_cross {s d : ℕ} (G : Geometry s d) {p : ℝ} (hp : 2 ≤ p)
    (A B : G.model.Niltest (fun _ : Unit => 1))
    (hA : A.ComplexityLE p) (hB : B.ComplexityLE p)
    (hA' : A.normBound ≤ 1) (hB' : B.normBound ≤ 1) :
    ∃ T : (space (fun _ : Bool => G)).model.Niltest (fun _ : Unit => 1),
      T.ComplexityLE (productNiltestBudget p) ∧ T.normBound ≤ 1 ∧
      T.orbit = combine (fun _ : Bool => G) (fun i => if i then B.orbit else A.orbit) ∧
      (∀ x, T.eval x = A.eval x * star (B.eval x)) ∧
      (∀ z, T.observable z = A.observable (view (fun _ : Bool => G) false z) *
        star (B.observable (view (fun _ : Bool => G) true z))) := by
  let D := fun _ : Bool => G
  let a : Bool → G.Observable p
    | false => ⟨A,hA,hA'⟩
    | true => ⟨B.conjugate,hB,hB'⟩
  have h₀ : 0 ≤ p := by linarith
  have hι : (Fintype.card Bool:ℝ) ≤ p := by simpa using hp
  let S := test D h₀ hι a
  refine ⟨S.val,S.property.1,S.property.2,?_,?_,?_⟩
  · refine (test_orbit D h₀ hι a).trans (congrArg (combine D) ?_)
    funext i
    cases i <;> rfl
  · intro x
    dsimp only [S]
    rw [test_eval D h₀ hι a,Fintype.prod_bool]
    exact mul_comm _ _
  · intro z
    dsimp only [S]
    rw [test_observable D h₀ hι a,Fintype.prod_bool]
    exact mul_comm _ _

end Chowla.Direct.Joint
end
end

-- Chowla.Direct.Piece
/-! # Native tests for interval pieces of a source -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped Classical

namespace Chowla.Direct.NativeSource

variable {s : ℕ} {q p : ℝ} {A : Wave.Source}

theorem intrinsic (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : NativeWord s p u := by
  rcases hA.mem hu with rfl | h
  · exact NativeWord.const s hp (z := 0) (by simp)
  · exact h.mono hqp

theorem piece (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.integer.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℤ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,z,hz,I,hI,h⟩ := hu
  exact ⟨_,(hA.intrinsic hp hqp hw).phase hz.le,I,hI,h⟩

theorem atom (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℕ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  have hm : Monotone (fun x : ℕ => (x:ℤ)) := fun _ _ he => Int.ofNat_le.mpr he
  refine ⟨v,hv,_,hI.preimage_mono hm,fun x => ?_⟩
  simpa using h x

theorem atom_on_window (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) (M : ℕ) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      ∀ x : ℕ, x < M → u x =
        v x * finiteIndicator (Finset.Ico (a:ℤ) (b:ℤ)) (x:ℤ) := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  obtain ⟨a,b,hab,hb,he⟩ := cut_on_window M I hI
  refine ⟨v,hv,a,b,hab,hb,fun x hx => ?_⟩
  change w (x:ℤ) = _
  rw [h,he (x:ℤ) (Finset.mem_Ico.mpr (by omega))]
  simp [finiteIndicator,mul_ite]

end Chowla.Direct.NativeSource
end
end

-- Chowla.Direct.Degree
/-! # Putting products of different degrees under one detector -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Direct.NativeWord

theorem raiseStep {s t : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u)
    (hst : s ≤ t) : NativeWord t (raisedNiltestBudget p) u := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let E : Geometry t d := { L := D.L, model := D.model.raiseStep hst }
  have hp := (Nat.cast_nonneg d).trans hT.1.1
  exact ⟨d,E,T.raiseStep hst,T.raiseStep_complexity hst hp hT,hb,
    funext fun x => T.raiseStep_eval hst (fun _ => x)⟩

theorem exists_mixed_prod :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ},
      (Fintype.card ι : ℝ) ≤ p → ∀ u : ι → ℤ → ℂ,
      (∀ i, ∃ d ≤ s, NativeWord d p (u i)) →
      NativeWord s ((p+C)^C) (fun x => ∏ i, u i x) := by
  obtain ⟨c,_,hprod⟩ := exists_prod
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + 2)^2 + 3
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c)^c)
  refine ⟨C,hC,?_⟩
  intro ι _ s p hι u hu
  have hp := (Nat.cast_nonneg _).trans hι
  have h (i : ι) : NativeWord s (raisedNiltestBudget p) (u i) := by
    obtain ⟨d,hd,hi⟩ := hu i
    exact hi.raiseStep hd
  refine (hprod (hι.trans (le_raisedNiltestBudget p)) u h).mono ?_
  simpa [Q,X,raisedNiltestBudget,Polynomial.eval₂_pow] using hbudget p hp

end Chowla.Direct.NativeWord
end

-- Chowla.Direct.Readout
/-! # Transporting a lift comparison to products of tracks

Only comparison of the observations is used. Parameterizations of
the two trajectory groups may differ and no coordinates need be
selected in the quotient.
-/

noncomputable section

noncomputable section
open Real (exp exp_add exp_pos exp_le_exp)
open Finset
open scoped BigOperators

namespace Chowla.Direct

open Minimax (Track)
open LocalLift

/-- Every trajectory on one side reads as a trajectory on the other
side, and conversely. -/
structure Readout (D A : Track) (p : ℝ) where
  view : D.X → A.X
  lip : ∀ x y, A.d (view x) (view y) ≤ exp p * D.d x y
  lift : ∀ a : A.G, ∃ g : D.G, ∀ n, view (D.read g n) = A.read a n
  down : ∀ g : D.G, ∃ a : A.G, ∀ n, view (D.read g n) = A.read a n

namespace Readout

variable {D E A : Track} {p r : ℝ}

def mono (R : Readout D A p) (h : p ≤ r) : Readout D A r :=
  { R with lip := fun x y =>
    (R.lip x y).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (D.nonneg _ _)) }

def comp (R : Readout D A p) (S : Readout E D r) : Readout E A (p + r) where
  view := R.view ∘ S.view
  lip x y := by
    rw [exp_add,mul_assoc]
    exact (R.lip _ _).trans (mul_le_mul_of_nonneg_left (S.lip _ _) (exp_pos _).le)
  lift a := by
    obtain ⟨g,hg⟩ := R.lift a
    obtain ⟨j,hj⟩ := S.lift g
    exact ⟨j,fun n => (congrArg _ (hj n)).trans (hg n)⟩
  down j := by
    obtain ⟨g,hg⟩ := S.down j
    obtain ⟨a,ha⟩ := R.down g
    exact ⟨a,fun n => (congrArg _ (hg n)).trans (ha n)⟩

end Readout

/-- The readout for a genuine two-factor product, with the first
projection marked. It supplies exactly the two directions needed to
compare the fibers. -/
structure ProductReadout (J D E : Track) (π : J.G →* D.G) (p : ℝ) where
  view : J.X → D.X × E.X
  lip : ∀ x y, (D.product E).d (view x) (view y) ≤ exp p * J.d x y
  lift : ∀ g h, ∃ j, π j = g ∧ ∀ n, view (J.read j n) = (D.read g n,E.read h n)
  down : ∀ j, ∃ h, ∀ n, view (J.read j n) = (D.read (π j) n,E.read h n)

def trackOrbit (J D : Track) (π : J.G →* D.G) : Orbit D.G J.G J.X where
  π := π
  read := J.read
  d := J.d
  nonneg := J.nonneg

namespace ProductReadout

variable {J D E A B : Track} {π : J.G →* D.G} {p r : ℝ}

theorem surjective (V : ProductReadout J D E π p) : Function.Surjective π := by
  intro g
  obtain ⟨j,hj,_⟩ := V.lift g 1
  exact ⟨j,hj⟩

def observe (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    (x : J.X) : A.X × B.X :=
  (R.view (V.view x).1,S.view (V.view x).2)

theorem observe_lip (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    (x y : J.X) :
    (A.product B).d (V.observe R S x) (V.observe R S y) ≤ exp (r+p) * J.d x y := by
  rw [exp_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (V.lip x y) (exp_pos r).le)
  exact max_le ((R.lip _ _).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (exp_pos r).le))
    ((S.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos r).le))

/-- The enlarged comparison must hold only over the image of the
projection. A global lift supplies that membership automatically. -/
theorem transfer (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    {N Q K : ℕ} {P : Finset ℕ} {ε δ : ℝ}
    (hK : Q * (⌈exp (r+p)⌉₊ + 1) ≤ K)
    (h : ∀ g ∈ π.range, ((trackOrbit J D π).problem D.L g N K).Holds P N ε δ)
    (a : A.G) : ((A.product B).problem A.L a N Q).Holds P N ε δ := by
  obtain ⟨g,hg⟩ := R.lift a
  obtain ⟨j,hj⟩ := V.surjective g
  obtain ⟨X,hX,hgood⟩ := h g ⟨j,hj⟩
  refine ⟨X,hX,?_⟩
  rintro ℓ b hb F hF - ⟨⟨a',b'⟩,ha',rfl⟩ U hU
  change a' = A.L ℓ.val b a at ha'
  subst a'
  obtain ⟨y,hy⟩ := S.lift b'
  obtain ⟨j',hπj,hj'⟩ := V.lift (D.L ℓ.val b g) y
  let φ := V.observe R S
  have hd : Distortion N 1 ⌈exp (r+p)⌉₊ (A.product B).d J.d (fun _ => φ) := by
    intro n _ m _ _ x y
    exact (V.observe_lip R S x y).trans
      (mul_le_mul (Nat.le_ceil _) (le_add_of_nonneg_left (abs_nonneg _))
        (J.nonneg _ _) (Nat.cast_nonneg _))
  have hQ : Q * 1 ≤ K := (Nat.mul_le_mul_left Q (Nat.le_add_left _ _)).trans hK
  have hF' := pullback hF (fun _ => φ) (by decide : 0 < 1) J.nonneg hd hQ hK
  have hh : ∀ i, φ (J.read j' i) = (A.read (A.L ℓ.val b a) i,B.read b' i) := by
    intro i
    change (R.view (V.view _).1,S.view (V.view _).2) = _
    rw [hj']
    simp only [D.sample,A.sample,hg,hy]
  have he : ∀ t ∈ ((trackOrbit J D π).problem D.L g N K).globalLifts,
      (𝔼 n ∈ range N, (F n (φ (t n))).re) ≤ U := by
    rintro _ ⟨z,hz,rfl⟩
    change π z = g at hz
    obtain ⟨w,hw⟩ := V.down z
    obtain ⟨l,hl⟩ := S.down w
    refine le_trans (le_of_eq ?_) (hU _ ⟨(a,l),rfl,rfl⟩)
    refine expect_congr rfl (fun i _ => ?_)
    change (F i (φ (J.read z i))).re = (F i (A.read a i,B.read l i)).re
    unfold φ observe
    rw [hw,hz]
    simp only [hg,hl]
  refine le_trans (le_of_eq ?_)
    (hgood ℓ b hb _ hF' _ ⟨j',hπj,rfl⟩ U he)
  apply expect_congr rfl
  intro i _
  change _ = (F _ (φ (J.read j' i))).re
  rw [hh]
  rfl

end ProductReadout
end Chowla.Direct
end
end

-- Chowla.Direct.ProductScale
/-! # Complexity of a product of exponentially many factors

One application of growth covers the product geometry and the Lipschitz
loss of taking the coordinate observations. The second application
adjoins the fixed fiber. All these quantities are *logarithmic* budgets.
-/

noncomputable section

noncomputable section
open Real OAI.Erdos3

namespace Chowla.Direct.ProductScale

def growth (x : ℝ) : ℝ := x + (x+2)^2 + (x^2+x+3)^2

theorem le_growth (x : ℝ) : x ≤ growth x :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem geometry {x : ℝ} (hx : 0 ≤ x) : (x+2)^2 ≤ growth x :=
  (le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem readout {x : ℝ} (hx : 0 ≤ x) : (x+2)^2 + (x^2+x+3)^2 ≤ growth x := by
  unfold growth
  rw [add_assoc x]
  exact le_add_of_nonneg_left hx

theorem projection {x : ℝ} (hx : 0 ≤ x) : (x^2+x+3)^2 ≤ growth x :=
  le_add_of_nonneg_left (add_nonneg hx (sq_nonneg _))

def initial (q q₀ : ℝ) (m : ℕ) := q + q₀ + m + 2

def total (x : ℝ) := x + growth x + growth (growth x) + 10

def liftedSize (q q₀ x : ℝ) : ℕ :=
  Minimax.testSize q (exp q₀) * (⌈exp (growth x + growth (growth x))⌉₊ + 1)

theorem initial_bounds {q q₀ : ℝ} (hq : 2 ≤ q) (h₀ : 0 ≤ q₀) (m : ℕ) :
    let x := initial q q₀ m
    2 ≤ x ∧ q ≤ x ∧ q₀ ≤ x ∧ (m:ℝ) ≤ x := by
  dsimp only [initial]
  have hm := Nat.cast_nonneg (α := ℝ) m
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem total_bounds {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ total x ∧ growth (growth x) ≤ total x := by
  have h := le_growth x
  have h' := le_growth (growth x)
  unfold total
  exact ⟨by linarith,by linarith⟩

theorem liftedSize_bounds {x q q₀ : ℝ} (hx : 0 ≤ x) (hq : q ≤ x) (h₀ : q₀ ≤ x) :
    1 ≤ liftedSize q q₀ x ∧ (liftedSize q q₀ x:ℝ) ≤ exp (total x) := by
  obtain ⟨hQ,_,hu⟩ := Minimax.testSize_bounds q (exp_pos q₀).le
  unfold liftedSize
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
  let y := growth x + growth (growth x)
  have h₁ : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have h₂ : 1 ≤ exp y := one_le_exp_iff.mpr
    (add_nonneg (hx.trans (le_growth x)) (hx.trans ((le_growth x).trans (le_growth _))))
  have hQ' : (Minimax.testSize q (exp q₀):ℝ) ≤ exp (x+6) := by
    rw [exp_add x 6]
    have h6 : (6:ℝ) ≤ exp 6 := by linarith [add_one_le_exp (6:ℝ)]
    linarith only [hu,exp_le_exp.mpr hq,exp_le_exp.mpr h₀,h₁,
      mul_le_mul_of_nonneg_left h6 (exp_pos x).le]
  have hR : (⌈exp y⌉₊:ℝ) + 1 ≤ exp (y+4) := by
    rw [exp_add y 4]
    have h4 : (4:ℝ) ≤ exp 4 := by linarith [add_one_le_exp (4:ℝ)]
    linarith only [h₂,Nat.ceil_lt_add_one (exp_pos y).le,
      mul_le_mul_of_nonneg_left h4 (exp_pos y).le]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hQ' hR (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  unfold y total
  ring

/-- One exponent depending only on the original precision q₀ covers
both the model parameters and the enlarged testing size. -/
theorem bound (q₀ : ℝ) (h₀ : 0 ≤ q₀) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ}, 2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
      total (initial q q₀ m) ≤ exp ((q+d)^d) := by
  let X : Polynomial ℕ := Polynomial.X
  let G (Y : Polynomial ℕ) := Y + (Y+2)^2 + (Y^2+Y+3)^2
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (X + G X + G (G X) + 10)
  let d := 3*C + ⌈q₀⌉₊ + 10
  have hd : 2 ≤ d := by unfold d; omega
  refine ⟨d,hd,?_⟩
  intro q m hq hm
  let x := initial q q₀ m
  have hx : 0 ≤ x := by unfold x initial; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ : total x ≤ (x + C)^C := by
    simpa [total,growth,X,G,Polynomial.eval₂_pow] using hbudget x hx
  have h₂ : x + C ≤ exp (3*q+q₀+C+7) := by
    have he : 1 ≤ exp (2*q) := one_le_exp_iff.mpr (by linarith)
    have hQ : 0 ≤ q + q₀ + C + 2 := by linarith [Nat.cast_nonneg (α:=ℝ) C]
    rw [show 3*q+q₀+C+7 = q+q₀+C+7 + 2*q by ring,exp_add]
    unfold x initial
    linarith only [hm,le_mul_of_one_le_right hQ he,
      mul_le_mul_of_nonneg_right (add_one_le_exp (q+q₀+C+7)) (exp_pos (2*q)).le,
      exp_pos (2*q)]
  have h₃ : (C:ℝ)*(3*q+q₀+C+7) ≤ (q+d)^d := by
    have hd' : 3*(C:ℝ) + q₀ + 10 ≤ d := by
      unfold d
      push_cast
      linarith [Nat.le_ceil q₀]
    have hc : 0 ≤ (C:ℝ) := Nat.cast_nonneg _
    have hy : 1 ≤ q + d := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ hy hd)
    calc
      _ ≤ (C:ℝ)*(3*(q+d)) := mul_le_mul_of_nonneg_left (by linarith) hc
      _ = (3*C)*(q+d) := by ring
      _ ≤ (q+d)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ C).trans ?_)
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr h₃

end Chowla.Direct.ProductScale
end
end

-- Chowla.Direct.Fiber
/-! # The projection with a fixed-dimensional fiber

The two factors are a single base model for all the sparse witnesses
and the original source model. The kernel dimension is controlled by
the latter alone. Boolean product indexing keeps both coordinate
projections on the original rational bases.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Module
open Real (exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct.Fiber

open Minimax (track)
open ProductScale

variable {s d e : ℕ} (D : Geometry s d) (E : Geometry s e)

def dim (d e : ℕ) : Bool → ℕ
  | false => d
  | true => e

def pair : ∀ i, Geometry s (dim d e i)
  | false => D
  | true => E

abbrev space := Joint.space (pair D E)

abbrev projection : (space D E).L →ₗ⁅ℚ⁆ D.L :=
  Joint.projection (pair D E) false

/-- An element in the kernel is determined entirely by its fiber
coordinate. -/
theorem kernel :
    finrank ℚ (LinearMap.ker (projection D E).toLinearMap) ≤ e := by
  let K := LinearMap.ker (projection D E).toLinearMap
  let j : K →ₗ[ℚ] E.L :=
    (Joint.projection (pair D E) true).toLinearMap.comp K.subtype
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    funext b
    cases b with
    | false =>
      exact (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
    | true => exact h
  let : FiniteDimensional ℚ E.L := E.model.basis.finiteDimensional_of_finite
  simpa only [finrank_eq_card_basis E.model.basis,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hj

theorem pair_bound {r : ℝ} (hD : D.model.GeometryComplexityLE r)
    (hE : E.model.GeometryComplexityLE r) (i : Bool) :
    (pair D E i).model.GeometryComplexityLE r := by
  cases i
  · exact hD
  · exact hE

theorem data {r p : ℝ} {k : ℕ} (hr : 2 ≤ r) (hp : growth r ≤ p) (hk : e ≤ k)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    LocalLift.Data (space D E).model D.model (projection D E) k p := by
  have hr0 : 0 ≤ r := by linarith
  have hrp := (le_growth r).trans hp
  refine ⟨?_,hD.mono D.model hrp,?_,Joint.layers (pair D E) false,(kernel D E).trans hk⟩
  · exact (Joint.bound (pair D E) hr0 (by simpa using hr) (pair_bound D E hD hE)).mono _
      ((geometry hr0).trans hp)
  · exact Joint.height (pair D E) false (hr0.trans hrp)

def combine (g : D.Orbit) (h : E.Orbit) : ∀ i, (pair D E i).Orbit
  | false => g
  | true => h

/-- Every prescribed pair lifts, and every possible global lift reads
as the same base trajectory with an arbitrary fiber trajectory. -/
def productReadout {r : ℝ} (hr : 2 ≤ r)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    ProductReadout (track (space D E)) (track D) (track E)
      (Joint.project (pair D E) false) (growth r) where
  view x := (Joint.view (pair D E) false x,Joint.view (pair D E) true x)
  lip x y := by
    have hr0 : 0 ≤ r := by linarith
    have hι : (Fintype.card Bool:ℝ) ≤ r := by simpa using hr
    have h (i : Bool) := (Joint.lip (pair D E) hr0 hι (pair_bound D E hD hE) i x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ProductScale.projection hr0))
        ((track (space D E)).nonneg x y))
    exact max_le (h false) (h true)
  lift g h := by
    let u := combine D E g h
    exact ⟨Joint.combine (pair D E) u,Joint.project_combine _ false u,fun n =>
      Prod.ext (Joint.view_combine _ false u n) (Joint.view_combine _ true u n)⟩
  down j := ⟨Joint.project (pair D E) true j,fun n =>
    Prod.ext (Joint.view_read _ false j n) (Joint.view_read _ true j n)⟩

end Chowla.Direct.Fiber
end
end

-- Chowla.Direct.Assemble
/-! # A common degree and one model for a bundle of intrinsic tracks -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp exp_add exp_pos)
open scoped TensorProduct Classical

namespace Chowla.Direct

open Minimax (Track track admitted)
open ProductScale

namespace Geometry

variable {s t d : ℕ} (D : Geometry s d) (hst : s ≤ t)

def raise : Geometry t d := { L := D.L, model := D.model.raiseStep hst }

theorem raise_bound {x : ℝ} (hD : D.model.GeometryComplexityLE x) :
    (D.raise hst).model.GeometryComplexityLE x :=
  D.model.raiseStep_geometry hst hD

/-- The higher layers are already zero. Every trajectory in the
raised group still reads as a trajectory of the original degree. -/
def raisedReadout {x : ℝ} (hx : 0 ≤ x) (hD : D.model.GeometryComplexityLE x) :
    Readout (track (D.raise hst)) (track D) ((x+2)^2) where
  view := D.model.raiseStepProjection hst
  lip a b := by
    let := (D.model.raiseStep hst).metricSpace
    let := D.model.metricSpace
    have hle := coordinateLipschitzBound_le_exp d d 1 hx hD.1 hD.1
      (by simpa using Real.one_le_exp_iff.mpr hx)
    exact ((D.model.raiseStepProjection_lipschitz hst).dist_le_mul a b).trans
      (mul_le_mul_of_nonneg_right hle ((track (D.raise hst)).nonneg a b))
  lift g := ⟨D.model.raiseStepRealOrbit hst g,
    fun n => D.model.raiseStepProjection_orbit hst g (fun _ => n)⟩
  down g := by
    change (D.raise hst).Orbit at g
    let h : D.Orbit := NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted
    exact ⟨h,fun n => D.model.raiseStepProjection_orbit hst h (fun _ => n)⟩

end Geometry

/-- Taking the sup of the coordinate distances introduces no factor
depending on the number of coordinates, even for an empty product. -/
def jointReadout {m s : ℕ} {d : Fin m → ℕ} (D : ∀ i, Geometry s (d i))
    (A : Fin m → Track) {x : ℝ} (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x)
    (hD : ∀ i, (D i).model.GeometryComplexityLE x)
    (R : ∀ i, Readout (track (D i)) (A i) ((x+2)^2)) :
    Readout (track (Joint.space D)) (Track.bundle A) (growth x) where
  view z i := (R i).view (Joint.view D i z)
  lip a b := by
    refine Real.iSup_le ?_ (mul_nonneg (exp_pos _).le ((track (Joint.space D)).nonneg a b))
    intro i
    have hι : (Fintype.card (Fin m):ℝ) ≤ x := by simpa using hm
    refine ((R i).lip _ _).trans
      ((mul_le_mul_of_nonneg_left (Joint.lip D hx hι hD i a b) (exp_pos _).le).trans ?_)
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (readout hx))
      ((track (Joint.space D)).nonneg _ _)
  lift a := by
    choose g hg using fun i => (R i).lift (a i)
    refine ⟨Joint.combine D g, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_combine D i g n)).trans (hg i n)
  down g := by
    choose a ha using fun i => (R i).down (Joint.project D i g)
    refine ⟨a, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_read D i g n)).trans (ha i n)

/-- The bundle of all witness tracks can be represented on one intrinsic
base manifold of any larger prescribed degree. -/
theorem assemble {m s t : ℕ} (hst : s ≤ t) {q x : ℝ}
    (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x) (hq : q ≤ x)
    (A : Fin m → Track) (hA : ∀ i, admitted s q (A i)) :
    ∃ d, ∃ D : Geometry t d, D.model.GeometryComplexityLE (growth x) ∧
      Nonempty (Readout (track D) (Track.bundle A) (growth x)) := by
  unfold Minimax.admitted at hA
  choose d D hD hEq using hA
  let E := fun i => (D i).raise hst
  have hc (i) := (hD i).mono (D i).model hq
  have he (i) : (E i).model.GeometryComplexityLE x :=
    (D i).raise_bound hst (hc i)
  have R (i) : Nonempty (Readout (track (E i)) (A i) ((x+2)^2)) := by
    rw [hEq i]
    exact ⟨(D i).raisedReadout hst hx (hc i)⟩
  refine ⟨_,Joint.space E,?_,⟨jointReadout E A hx hm he (fun i => (R i).some)⟩⟩
  exact (Joint.bound E hx (by simpa using hm) he).mono _ (geometry hx)

end Chowla.Direct
end
end

-- Chowla.Direct.Comparison
/-! # Local comparison for the complete bundle of sparse witnesses -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (log exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track track testSize testSize_bounds)
open ProductScale

/-- The intrinsic local comparison for fixed degree and kernel dimension
controls the product tracks with an explicit logarithmic budget. -/
theorem bundle_comparison {s s₀ k C : ℕ}
    (hc : LocalLift.Comparison (max s s₀) k C) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) :
    BundleComparison s s₀ k C q₀ := by
  obtain ⟨d,hd,hbudget⟩ := ProductScale.bound q₀ hq₀
  refine ⟨d,hd,?_⟩
  intro q m hq hm p P H₀ H T hP hH hT hTp hL hL' hscale R hR k' hk F hF
  let x := initial q q₀ m
  let r := growth x
  have hb : total x ≤ p := hbudget hq hm
  obtain ⟨hx,hqx,h₀x,hmx⟩ := initial_bounds hq hq₀ m
  have hx0 : 0 ≤ x := by change 2 ≤ x at hx; linarith
  have hr : 2 ≤ r := hx.trans (le_growth x)
  obtain ⟨ht,hg⟩ := total_bounds hx
  have hp : 2 ≤ p := ht.trans hb
  obtain ⟨e,D,hD,⟨V⟩⟩ := assemble (le_max_left s s₀) hx0 hmx hqx R hR
  let E := F.raise (le_max_right s s₀)
  have hFx := hF.mono F.model h₀x
  have hE : E.model.GeometryComplexityLE r :=
    (F.raise_bound (le_max_right s s₀) hFx).mono _ (le_growth x)
  let W : Readout (track E) (track F) r :=
    (F.raisedReadout (le_max_right s s₀) hx0 hFx).mono (geometry hx0)
  let data := Fiber.data D E hr (hg.trans hb) hk hD hE
  let U := Fiber.productReadout D E hr hD hE
  obtain ⟨hK,hK'⟩ := liftedSize_bounds hx0 hqx h₀x
  have hprobe := hc (Fiber.space D E).model D.model (Fiber.projection D E) p hp data
    P H₀ H (liftedSize q q₀ x) T hP hH hK hT (hK'.trans (exp_le_exp.mpr hb))
    hTp hL hL' hscale
  obtain ⟨hQ,hQ',_⟩ := testSize_bounds q (exp_pos q₀).le
  intro g
  exact ⟨testSize q (exp q₀),hQ,hQ',
    U.transfer V W (K := liftedSize q q₀ x) le_rfl hprobe g⟩

end Chowla.Direct
end
end

-- Chowla.Terminal.Roster
/-! # The terminal estimate for an arbitrary finite roster -/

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

theorem roster_covers (B : Roster s q) (S : B.Selection) :
    Covers (B.source S).tests (fun i => intrinsicFamily (B.space i) q) := by
  intro w hw
  rcases (B.source_mem_iff S w).mp hw with hz|⟨i,a,_,g,rfl⟩
  · exact Or.inl hz
  exact Or.inr ⟨i,Geometry.retest a g,a.property.1,a.property.2,rfl⟩

theorem AllDescent.marked {b : ℝ} (hb : 1000000 ≤ b) (h : AllDescent b)
    {A : Wave.Source} (hn : NativeSource s q A) :
    Ladder.Marked A.system := by
  obtain ⟨B,S,rfl⟩ := hn
  exact Terminal.marked (roster_covers B S) (show 2 ≤ b by linarith)
    (fun i => h.estimate hb (B.space i) q)

end Chowla.Terminal
end
end

-- Chowla.Minimax.Catalogue
/-! # The catalogue from a fixed roster of intrinsic models

A source uses the indicated roster if every nonzero word on it comes
from an observable whose entire orbit family is also in the source.
The witness class itself may use any geometry within the complexity bound.
-/

noncomputable section
noncomputable section

namespace Chowla.Minimax
open Direct Wave

variable {s : ℕ} {q : ℝ} (B : Roster s q) (A : Source)

def listed (i : B.I) : Set (ℤ → ℂ) :=
  {u | ∃ a : (B.space i).Observable q, (∀ t, Geometry.word a t ∈ A.tests) ∧
    ∃ g : (B.space i).Orbit, Geometry.word a g = u}

theorem listed_model (i : B.I) :
    (track (B.space i)).SourceModel A (Real.exp q) (listed B A i) := by
  rintro _ ⟨a,ha,g,rfl⟩
  refine ⟨a.val.observable,track_regular _ a,⟨g,track_word _ a g⟩,?_⟩
  intro t
  exact ⟨Geometry.word a t,ha t,track_word _ a t⟩

def Uses : Prop := ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ listed B A i

def catalogue (hu : Uses B A) : Catalogue A where
  ι := B.I
  space i := track (B.space i)
  words := listed B A
  lip := Real.exp q
  nonneg := (Real.exp_pos _).le
  cover := hu
  represents := listed_model B A

theorem modeled : Modeled NativeWord admitted := track_tests

theorem admitted_nested : Nested admitted := by
  rintro k p r h _ ⟨d,D,hD,rfl⟩
  exact ⟨d,D,hD.mono _ h,rfl⟩

/-- Product comparisons are needed only for a fixed number of extra
dimensions. The dimension of the witness product is unrestricted. -/
def Comparisons (s : ℕ) (q : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, BundleComparison k s ⌈q⌉₊ C q

theorem schedule (hu : Uses B A) (h : Comparisons s q) :
    (catalogue B A hu).Schedule admitted := by
  intro k hk
  obtain ⟨C,d,hd,hc⟩ := h k hk
  refine ⟨d,C,hd,?_⟩
  intro r m hr hm p P H₀ H T h₁ h₂ h₃ h₄ h₅ h₆ h₇ R hR i
  have hi : B.dim i ≤ ⌈q⌉₊ := Nat.cast_le.mp ((B.bound i).1.trans (Nat.le_ceil _))
  exact hc hr hm P H₀ H T h₁ h₂ h₃ h₄ h₅ h₆ h₇ R hR hi (B.space i) (B.bound i)

theorem lifts_of_roster (hu : Uses B A) (h : Comparisons s q) :
    SmallLift A.system NativeWord ∧ LargeLift A.system NativeWord := by
  let C := catalogue B A hu
  have hc := schedule B A hu h
  exact ⟨C.small_lift modeled (C.small_geometry admitted_nested hc),
    C.large_lift modeled (C.large_geometry admitted_nested hc)⟩

theorem estimates_of_roster (hs : 1 ≤ s) (hA : Direct.SourceBounds s A) (hu : Uses B A)
    (hi : InverseFamily NativeWord) (h : Comparisons s q) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  (catalogue B A hu).estimates hs hA hi (by
    intro k p r _ hpr f hf
    exact hf.mono hpr)
    modeled admitted_nested (schedule B A hu h)

end Chowla.Minimax
end
end

-- Chowla.Minimax.Source
/-! # Both approximation estimates for the intrinsic source -/

noncomputable section
namespace Chowla.Minimax
open Direct Wave

variable {A : Source} {s : ℕ} {q : ℝ}

theorem uses_source (B : Roster s q) (S : B.Selection) : Uses B (B.source S) := by
  intro u hu hn
  obtain ⟨i,a,ha,g,hg⟩ := ((B.source_mem_iff S u).mp hu).resolve_left hn
  exact ⟨i,a,fun t => (B.source_mem_iff S _).mpr (Or.inr ⟨i,a,ha,t,rfl⟩),g,hg⟩

theorem lifts_of_intrinsic_source (hu : NativeSource s q A) (h : Comparisons s q) :
    SmallLift A.system NativeWord ∧ LargeLift A.system NativeWord := by
  obtain ⟨B,S,rfl⟩ := hu
  exact lifts_of_roster B _ (uses_source B S) h

theorem estimates_of_intrinsic_source (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hu : NativeSource s q A) (hi : InverseFamily NativeWord) (h : Comparisons s q) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c := by
  obtain ⟨B,S,rfl⟩ := hu
  exact estimates_of_roster B _ hs hA (uses_source B S) hi h

end Chowla.Minimax
end

-- Chowla.Minimax.Endpoint
/-! # From intrinsic sources to all ordinary shift correlations

The sources at the input order are fixed after choosing a correlation
threshold. In contrast the inverse theorem for the sparse witnesses
is used at the higher orders and with varying accuracy.
-/

noncomputable section

namespace Chowla.Minimax
open Direct Wave Real

def TerminalBound : Prop :=
  ∀ (s : ℕ) (q : ℝ) (A : Source),
    1 ≤ s → 0 ≤ q → NativeSource s q A → Ladder.Marked A.system

/-- The two inverse inputs have exactly the signatures of
'Direct.exists_source' and 'Direct.exists_intrinsic_inverse'. -/
theorem ordinary_of_intrinsic (hθ : Ladder.Theta) (hm : TerminalBound)
    (hc : ∀ s : ℕ, ∀ q : ℝ, 0 ≤ q → Comparisons s q)
    (hsrc : ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      ∃ (A : Source) (κ : ℝ), 0 < κ ∧
        (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
        SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A)
    (hi : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s+1) M (exp (-p)) (exp (-((p+C)^C))) (NativeWord s ((p+C)^C))) :
    ShiftChowla := by
  have hI : InverseFamily NativeWord := ⟨fun _ _ _ h => h.bound, hi⟩
  refine Wave.ordinary hθ hI ?_ ?_
  · intro _ _ _ _ h _ ht
    exact ht.mono h
  intro s hs δ hδ
  obtain ⟨A,κ,hκ,hinv,hA,q,hq,hN⟩ := hsrc s hs δ hδ
  obtain ⟨hS,hL⟩ := lifts_of_intrinsic_source hN (hc s q hq)
  exact ⟨A,κ,hκ,hinv,hA,hS,hL,hm s q A hs hq hN⟩

end Chowla.Minimax
end

-- Chowla.Minimax.Comparison
/-! # Native local comparison gives the two uniform raising estimates -/

noncomputable section

namespace Chowla.Minimax
open Direct Wave

def ComparisonBound : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, 2 ≤ C ∧ LocalLift.Comparison s k C

theorem comparisons (h : ComparisonBound) (s : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Comparisons s q := by
  intro k _
  obtain ⟨C,_,hc⟩ := h (max k s) ⌈q⌉₊
  exact ⟨C,bundle_comparison (s:=k) (s₀:=s) hc hq⟩

theorem intrinsic_estimates (h : ComparisonBound) {s : ℕ} {q : ℝ} {A : Source}
    (hs : 1 ≤ s) (hq : 0 ≤ q) (hA : SourceBounds s A) (hu : NativeSource s q A)
    (hi : InverseFamily NativeWord) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  estimates_of_intrinsic_source hs hA hu hi (comparisons h s q hq)

end Chowla.Minimax
end
