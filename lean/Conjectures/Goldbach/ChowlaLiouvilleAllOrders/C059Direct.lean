import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C056Vertical
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C058Abelian

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.OrbitNet.Coefficient
/-! # The real coordinate array of a vector polynomial -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped BigOperators Classical

namespace Chowla.OrbitNet

variable {V ι X : Type*} [AddCommGroup V] [Module ℚ V] {s : ℕ}

private theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem univariate_sum (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) :
    p = ∑ j : Fin (s+1), monomial (R := ℚ) (Finsupp.single () j.val)
      (coefficients p (Finsupp.single () j.val)) := by
  apply coefficients.injective
  rw [map_sum]
  ext α
  simp only [coefficients_monomial, Finsupp.finsetSum_apply]
  have hne (j : Fin (s+1)) (hj : j.val ≠ α ()) : Finsupp.single () j.val ≠ α := by
    intro h
    exact hj (by simpa using DFunLike.congr_fun h ())
  by_cases h : α () ≤ s
  · let i : Fin (s+1) := ⟨α (),by omega⟩
    rw [sum_eq_single i]
    · change coefficients p α = Finsupp.single (Finsupp.single () (α ()))
        (coefficients p (Finsupp.single () (α ()))) α
      rw [unit_single, Finsupp.single_eq_same]
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hne j (fun e => hj (Fin.ext e))).symm
    · simp
  · have hw : s < Finsupp.weight (fun _ : Unit => 1) α := by
      conv_rhs => rw [← unit_single α, Finsupp.weight_single]
      simpa using lt_of_not_ge h
    rw [hp _ hw]
    symm
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne j (by omega)).symm

variable [Module ℝ V]

def coeffArray (s : ℕ) (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (j : Fin (s+1) × ι) : ℝ :=
  e.repr (coefficients p (Finsupp.single () j.1.val)) j.2

theorem eval_coordinates (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) (t : ℕ) (i : ι) :
    e.repr (eval (fun _ => ((t:ℤ):ℚ)) p) i = trajectory (coeffArray s e p) t i := by
  conv_lhs => rw [univariate_sum p hp]
  simp only [map_sum,Finsupp.finsetSum_apply,trajectory,coeffArray]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_single_index (by simp), map_rat_smul, Finsupp.smul_apply,
    Rat.smul_def, Rat.cast_pow, Rat.cast_intCast, Int.cast_natCast]

/-- Sequence families represented by one polynomially Lipschitz
observable and uniformly bounded univariate vector polynomials. The
representatives can be chosen separately for every parameter. -/
theorem labels_of_representatives [Fintype ι] (e : Module.Basis ι ℝ V)
    (v : X → ℤ → ℂ) (F : V → ℂ) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) → ‖F x - F y‖ ≤ A * B^r * ε)
    {M : ℝ} (hM : 0 < M)
    (hp : ∀ x : X, ∃ p : VectorPolynomial Unit ℚ V,
      DegreeLE (fun _ => 1) s p ∧ (∀ t : ℤ, v x t = F (eval (fun _ => (t:ℚ)) p)) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients p α) i| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  choose p hdeg hval hcoeff using hp
  refine trajectory_labels v (fun x => coeffArray s e (p x)) hM
    (fun x j => hcoeff x _ _) hA r ?_
  intro x y t B ε hB hε hx hy hxy
  rw [hval, hval]
  refine hF _ _ _ _ hB hε ?_ ?_ ?_
  · intro i
    rw [eval_coordinates _ _ (hdeg x)]
    exact hx i
  · intro i
    rw [eval_coordinates _ _ (hdeg y)]
    exact hy i
  · intro i
    rw [eval_coordinates _ _ (hdeg x), eval_coordinates _ _ (hdeg y)]
    exact hxy i

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Orbit
/-! # Polynomial sequences on an arbitrary fixed filtered quotient -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.OrbitNet

variable {V ι : Type*} [LieRing V] [LieAlgebra ℚ V] [Module ℝ V] {s : ℕ}
  (G : NilpotentLieFiltration V s) (Γ : Subgroup G.Group)

abbrev Orbit := G.PolynomialOrbit (fun _ : Unit => 1)

def point (g : Orbit G) (t : ℤ) : G.Group ⧸ Γ :=
  QuotientGroup.mk (G.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => t) g)

/-- The quotient has a bounded representative in polynomial coefficient
coordinates, with the same values at all integer times. -/
def Reduction (e : Module.Basis ι ℝ V) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ g : Orbit G, ∃ g' : Orbit G,
      (∀ t : ℤ, point G Γ g' t = point G Γ g t) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients g'.log α) i| ≤ M

/-- Pullback of the observable along the exponential chart followed by
the quotient projection. -/
def chart (F : G.Group ⧸ Γ → ℂ) (x : V) : ℂ :=
  F (QuotientGroup.mk (⟨x⟩ : G.Group))

theorem chart_labels [Fintype ι] (e : Module.Basis ι ℝ V) (F : G.Group ⧸ Γ → ℂ)
    (hr : Reduction G Γ e) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) →
      ‖chart G Γ F x - chart G Γ F y‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖F (point G Γ x t) - F (point G Γ y t)‖ ≤ η := by
  obtain ⟨M,hM,hrep⟩ := hr
  refine labels_of_representatives (s := s) e (fun g t => F (point G Γ g t))
    (chart G Γ F) hA r hF hM ?_
  intro g
  obtain ⟨g',he,hcoeff⟩ := hrep g
  refine ⟨g'.log,g'.degreeLE,?_,hcoeff⟩
  intro t
  exact congrArg F (he t).symm

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Coordinates
/-! # Polynomial sensitivity on a rational BCH quotient

Right translation reduces the distance estimate to the group identity.
The degree of the bound in the size of the coordinate box is fixed, so
it contributes linearly to the logarithm of the number of labels. -/

noncomputable section

noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct Classical

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

private lemma finite_height (c : ι → ι → ι → ℚ) :
    ∃ H : ℕ, ∀ i j k, RationalHeightLE (c i j k) H := by
  let h (a : ι × ι × ι) := max (c a.1 a.2.1 a.2.2).num.natAbs (c a.1 a.2.1 a.2.2).den
  refine ⟨univ.sup h,?_⟩
  intro i j k
  exact max_le_iff.mp (le_sup (f := h) (mem_univ (i,j,k)))

variable (G : NilpotentLieFiltration L s) (Γ : Subgroup G.realification.Group)
  (e : Module.Basis ι ℚ L)

def relativeSize (a b : G.realification.Group) : ℝ :=
  coordinateL2Norm ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)

private theorem size_control :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : G.realification.Group, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |(e.baseChange ℝ).repr a.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr b.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr a.coord i - (e.baseChange ℝ).repr b.coord i| ≤ ε) →
      relativeSize G e a b ≤ C * B^(s*(2*Fintype.card ι+1)) * ε := by
  obtain ⟨H,hH⟩ := finite_height (lieStructureConstants e)
  let d := Fintype.card ι
  refine ⟨(d + 1:ℝ) * bchBoxCoordinateBound s d H 1,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg _ _ _ zero_le_one),?_⟩
  intro a b B ε hB hε ha hb hab
  have hcoord := lieBCH_sub_coordinates_bound (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hH
    G.realification.lowerCentralSeries_eq_bot a.coord b.coord hB hε.le ha hb hab
  refine (coordinateL2Norm_le_card_bound ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)
    (mul_nonneg (bchBoxCoordinateBound_nonneg s d H (zero_le_one.trans hB)) hε.le)
    hcoord).trans_eq ?_
  simp only [bchBoxCoordinateBound, one_pow, mul_one, mul_assoc, d]

/-- The only metric input is the bound at the identity for the
right-translated difference of two points. -/
theorem coordinate_labels (F : G.realification.Group ⧸ Γ → ℂ)
    (hr : Reduction G.realification Γ (e.baseChange ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η := by
  obtain ⟨C,hC,hbound⟩ := size_control G e
  refine chart_labels G.realification Γ (e.baseChange ℝ) F hr
    (mul_nonneg hK hC) (s*(2*Fintype.card ι+1)) ?_
  intro x y B ε hB hε hx hy hxy
  refine (hF ⟨x⟩ ⟨y⟩).trans ?_
  rw [mul_assoc K C, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hbound _ _ _ _ hB hε hx hy hxy) hK

end Chowla.OrbitNet
end
end

-- Chowla.OrbitReduction.Net
/-! # The coefficient reduction input for polynomial wave nets -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

theorem reduction (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    OrbitNet.Reduction F.realification (Γ.map NilpotentLieBCHGroup.realificationHom)
      (e.baseChange ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_bounded_representative F e Γ hl hin
  refine ⟨C,hC,?_⟩
  intro g
  obtain ⟨g',hg',hb⟩ := h (fun _ : Unit => 1) g
  exact ⟨g',fun t => hg' (fun _ => t),hb⟩

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitNet.Reduced
/-! # Entropy for a fixed rational polynomial-orbit family

A single inner lattice grid is enough to bound the coefficients.
The dimensions, basis, and observable remain fixed. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L) (Λ : Subgroup G.Group)

/-- A logarithmic bound in the word length and reciprocal accuracy, for
the right-translation estimate on a fixed quotient. -/
theorem grid_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (F : G.realification.Group ⧸ (Λ.map NilpotentLieBCHGroup.realificationHom) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) x t) - F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) y t)‖ ≤ η :=
  coordinate_labels G (Λ.map NilpotentLieBCHGroup.realificationHom) e F (OrbitReduction.reduction G e Λ hl hin) hK hF

end Chowla.OrbitNet
end
end

-- Chowla.LocalSieve.Cover
/-! # Quantitative covers from a bounded chart

A Lipschitz surjection from a bounded coordinate box yields a single
code for all points. The code can be used on any trajectory.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped NNReal
namespace Chowla.LocalSieve

variable {X ι : Type*} {C r : ℝ}

/-- A code of prescribed cardinality and diameter. -/
def Code (d : X → X → ℝ) (C r : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : X → Fin n, ∀ x x', y x = y x' → d x x' ≤ r

theorem Code.cover {d : X → X → ℝ} (c : Code d C r) (N : ℕ) (traj : ℕ → X) :
    ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : ℕ → Fin n, Cover N d traj y r := by
  obtain ⟨n,hn,y,hy⟩ := c
  exact ⟨n,hn,y ∘ traj,fun _ _ _ _ he => hy _ _ he⟩

theorem code_of_centers [PseudoMetricSpace X] [Fintype ι] (centers : ι → X)
    (h : ∀ x, ∃ i, dist x (centers i) ≤ r) (hc : (Fintype.card ι : ℝ) ≤ C) :
    Code (dist : X → X → ℝ) C (2*r) := by
  choose idx hi using h
  refine ⟨Fintype.card ι,hc,Fintype.equivFin ι ∘ idx,?_⟩
  intro x y he
  have hij : idx x = idx y := (Fintype.equivFin ι).injective he
  have hx := hi x
  rw [hij] at hx
  rw [two_mul]
  exact (dist_triangle_right x y (centers (idx y))).trans (add_le_add hx (hi y))

theorem code_of_box [PseudoMetricSpace X] [Fintype ι]
    (f : (ι → ℝ) → X) {K : ℝ≥0} {B u : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hc : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) {D : ℕ} (hD : 2 ≤ D)
    (hu : 0 ≤ u) (hι : (Fintype.card ι : ℝ) ≤ u)
    (hb : B ≤ Real.exp ((u + D)^D)) (hk : (K : ℝ) ≤ Real.exp ((u + D)^D))
    (hi : 1/r ≤ Real.exp ((u + D)^D)) :
    Code (dist : X → X → ℝ) (Real.exp ((u + (D+5 : ℕ))^(D+5))) (2*r) := by
  classical
  obtain ⟨centers, h⟩ := exists_finite_metric_cover_of_box f hB hr hf hc
  apply code_of_centers centers h
  rw [Fintype.card_fun, Fintype.card_fin]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    boxCoverCount_le_exp D _ hD K hB.le hr hu hι hb hk hi

theorem uniform_of_code {P H H₀ Q : ℕ} {T : ℝ} {d : X → X → ℝ}
    (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code d C (2*(1/(8*(Q : ℝ)*T)))) (traj : ℕ → X) :
    Uniform P (P*H) Q T d traj := by
  rw [show 2*(1/(8*(Q : ℝ)*T)) = 1/(4*(Q : ℝ)*T) by ring] at c
  obtain ⟨n,hn,y,hy⟩ := c.cover (P*H) traj
  rw [← Fintype.card_fin n] at hn
  exact uniform_of_cover hP h₀ hp hh hQ hT hn hs hy

end Chowla.LocalSieve
end
end

-- Chowla.LocalLift.Growth
/-! # Composing bounds on the logarithmic scale -/

noncomputable section
noncomputable section

open OAI.Erdos3 Polynomial
namespace Chowla.LocalLift

def Cost (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ u : ℝ, f u = P.eval₂ (Nat.castRingHom ℝ) u

namespace Cost
variable {f g : ℝ → ℝ}

theorem var : Cost (fun u => u) :=
  ⟨X,fun _ => by simp⟩
theorem nat (a : ℕ) : Cost (fun _ => (a:ℝ)) :=
  ⟨C a,fun _ => by simp⟩
theorem one : Cost (fun _ => (1:ℝ)) := by simpa using nat 1
theorem two : Cost (fun _ => (2:ℝ)) := by simpa using nat 2
theorem three : Cost (fun _ => (3:ℝ)) := by simpa using nat 3
theorem four : Cost (fun _ => (4:ℝ)) := by simpa using nat 4
theorem fortyThree : Cost (fun _ => (43:ℝ)) := by simpa using nat 43

theorem add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun u => by simp only [hP,hQ,eval₂_add]⟩

theorem mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun u => by simp only [hP,hQ,eval₂_mul]⟩

theorem pow (hf : Cost f) (a : ℕ) : Cost (fun u => (f u)^a) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P^a,fun u => by simp only [hP,eval₂_pow]⟩

theorem bound (hf : Cost f) : ∃ C : ℕ, 2 ≤ C ∧ ∀ u, 0 ≤ u → f u ≤ (u+C)^C := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨C,hC,hc⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C,hC,fun u hu => ?_⟩
  rw [hP]
  exact hc u hu

end Cost
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Kernel
/-! # A bounded central rational direction in a nonzero kernel

The filtration produces a nonzero central vector. For the height
bound, impose the projection equations and centrality equations in
a single rational matrix. This avoids any height loss from iterating
brackets or extracting bases.
-/

noncomputable section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e H : ℕ}

theorem central_in_kernel (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ M)
    (hker : ∃ x ≠ (0:L), π x = 0) :
    ∃ z ≠ (0:L), π z = 0 ∧ ∀ y : L, ⁅z,y⁆ = 0 := by
  classical
  by_contra h
  have hx (i : ℕ) : ∃ x ≠ (0:L), π x = 0 ∧ x ∈ F.layer (i+1) := by
    induction i with
    | zero =>
      obtain ⟨x,hne,hx⟩ := hker
      exact ⟨x,hne,hx,by simp [F.one_eq_top]⟩
    | succ i ih =>
      obtain ⟨x,hne,hx,hmem⟩ := ih
      have hh : ¬ ∀ y : L, ⁅x,y⁆ = 0 := fun h' => h ⟨x,hne,hx,h'⟩
      obtain ⟨y,hy⟩ := not_forall.mp hh
      have hym : y ∈ F.layer 1 := by simp [F.one_eq_top]
      exact ⟨⁅x,y⁆,hy,by rw [LieHom.map_lie,hx,zero_lie],F.lie_mem hmem hym⟩
  obtain ⟨x,hne,_,hx⟩ := hx s
  exact hne (by simpa [F.terminal] using hx)

section Equations
variable (b : Basis (Fin d) ℚ L) (c : Basis (Fin e) ℚ M) (π : L →ₗ⁅ℚ⁆ M)

private def equations : L →ₗ[ℚ] ((Fin e ⊕ Fin d × Fin d) → ℚ) where
  toFun x := Sum.elim (fun i => c.repr (π x) i) (fun jk => b.repr ⁅x,b jk.1⁆ jk.2)
  map_add' x y := by
    ext i
    cases i <;> simp [add_lie]
  map_smul' a x := by
    ext i
    cases i <;> simp [smul_lie]

private theorem equations_eq (x : L) :
    equations b c π x = 0 ↔ π x = 0 ∧ ∀ y : L, ⁅x,y⁆ = 0 := by
  constructor
  · intro h
    have h₁ : π x = 0 := by
      apply c.repr.injective
      rw [map_zero]
      ext i
      exact congrFun h (.inl i)
    have h₂ (i : Fin d) : ⁅x,b i⁆ = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext j
      exact congrFun h (.inr (i,j))
    refine ⟨h₁,fun y => ?_⟩
    rw [← b.sum_repr y,lie_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [lie_smul,h₂,smul_zero]
  · rintro ⟨hp,hz⟩
    ext i
    cases i <;> simp [equations,hp,hz]

private theorem bounded_equations {H : ℕ}
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∀ i j, RationalHeightLE
      (LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap) i j) H := by
  intro i j
  have h : b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext k
    simp [Pi.single_apply,Basis.equivFun_self,eq_comm]
  rw [LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,h]
  cases i with
  | inl i => exact hπ _ _
  | inr ik => exact hb j ik.1 ik.2

theorem bounded_central_in_kernel (F : NilpotentLieFiltration L s)
    (hker : ∃ x ≠ (0:L), π x = 0) (hH : 1 ≤ H)
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∃ r ≤ e+d*d, ∃ z ≠ (0:L), π z = 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      ∀ i, RationalHeightLE (b.repr z i) (rationalKernelHeight r H) := by
  classical
  let A := LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap)
  have he (u : Fin d → ℚ) :
      u ∈ LinearMap.ker A.mulVecLin ↔
        π (b.equivFun.symm u) = 0 ∧ ∀ y : L, ⁅b.equivFun.symm u,y⁆ = 0 := by
    rw [← equations_eq b c π,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    simp only [A,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearEquiv.coe_coe]
  obtain ⟨x,hx,hπx,hz⟩ := central_in_kernel F π hker
  obtain ⟨r,hr,v,_,hv,hh⟩ := exists_bounded_rational_kernel_family A hH
    (bounded_equations b c π hπ hb)
  have exists_ne : ∃ i, v i ≠ 0 := by
    by_contra hn
    have hzero : Submodule.span ℚ (Set.range v) ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      have h : v i = 0 := Classical.byContradiction fun hn' => hn ⟨i,hn'⟩
      simp [h]
    rw [hv] at hzero
    have hmem : b.equivFun x ∈ LinearMap.ker A.mulVecLin :=
      (he _).mpr (by rw [LinearEquiv.symm_apply_apply]; exact ⟨hπx,hz⟩)
    exact hx (b.equivFun.map_eq_zero_iff.mp (by simpa using hzero hmem))
  obtain ⟨i,hi⟩ := exists_ne
  have hm : v i ∈ LinearMap.ker A.mulVecLin := by
    rw [← hv]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨hp,hz'⟩ := (he _).mp hm
  refine ⟨r,by simpa using hr,b.equivFun.symm (v i),?_,hp,hz',fun j => ?_⟩
  · exact fun h => hi (b.equivFun.symm.map_eq_zero_iff.mp h)
  · rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
    exact hh i j

end Equations
end Chowla.LocalLift
end
end

-- Chowla.Direct.Dictionary
/-! # A dictionary for interval cuts with arbitrary unit phases -/

noncomputable section

open Finset Real
open Chowla.Levels Chowla.Raise
open scoped Classical

namespace Chowla.Direct

private theorem log_card_dictionary {n m h : ℕ} (hn : 0 < n) (hm : 0 < m)
    {η C : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C)
    (hn' : log n ≤ C * size h (η / 2)) (hm' : (m : ℝ) ≤ 9 / η) :
    log ((n : ℝ) * (m * m * ((h + 1 : ℝ) * (h + 1)))) ≤
      (3 * C + 26) * size h η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hr := one_le_size hh hη hη1
  have he := log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη1) : 1 ≤ 1 / η)
  have hl := log_nonneg hh1
  have h2 : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have h9 : log 9 ≤ 9 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)).trans (by norm_num)
  have hu : size h (η / 2) ≤ 3 * size h η := by
    unfold size
    rw [show 1 / (η / 2) = 2 * (1 / η) by ring,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    linarith
  have hv : log m ≤ 10 * size h η := by
    refine (log_le_log hm0 hm').trans ?_
    unfold size
    rw [show 9 / η = 9 * (1 / η) by ring, log_mul (by norm_num) (by positivity)]
    linarith
  have ht : log ((h : ℝ) + 1) ≤ 3 * size h η := by
    refine (log_le_log (by positivity) (by linarith : (h : ℝ) + 1 ≤ 2 * h)).trans ?_
    rw [log_mul (by norm_num) hh0.ne']
    unfold size
    linarith
  rw [log_mul hn0.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul hm0.ne' hm0.ne', log_mul (by positivity) (by positivity)]
  linarith only [hn', hv, ht, mul_le_mul_of_nonneg_left hu hC.le]

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- Record an uncut orbit, a unit phase, and two cut endpoints. -/
private theorem piece_parameters (hA : A.tests = Set.range v) (h : ℕ)
    (a : A.system.atoms) :
    ∃ x : X, ∃ z : {z : ℂ // ‖z‖ ≤ 1}, ∃ l r : Fin (h + 1),
      ∀ t : ℕ, t < h → a.val t = if l.val ≤ t ∧ t < r.val then z.val * v x t else 0 := by
  obtain ⟨a, U, ⟨u,hu,z,hz,I,hI,he⟩, rfl⟩ := a
  rw [hA] at hu
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨l,r,hlr,hr,hmem⟩ := cut_on_window h I hI
  refine ⟨x, ⟨z,hz.le⟩, ⟨l,by omega⟩, ⟨r,by omega⟩, ?_⟩
  intro t ht
  change U (t : ℤ) = if l ≤ t ∧ t < r then z * v x t else 0
  rw [he, hmem t (mem_Ico.mpr (by omega))]
  simp

private theorem mul_error {a b x y : ℂ} {η : ℝ}
    (ha : ‖a‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hab : ‖a - b‖ ≤ η / 2) (hxy : ‖x - y‖ ≤ η / 2) :
    ‖a * x - b * y‖ ≤ η := by
  rw [show a * x - b * y = a * (x-y) + (a-b) * y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (x-y)) ha,
    mul_le_of_le_one_right (norm_nonneg (a-b)) hy]

/-- A logarithmic bound for the orbit labels gives a logarithmic
dictionary of genuine atoms with all the cuts and phases allowed. -/
theorem LogCodes.atomNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      AtomNet A.system h η (C * size h η) := by
  obtain ⟨C,hC,hcode⟩ := hc
  refine ⟨3 * C + 26, by positivity, ?_⟩
  intro h hh η hη hη1
  choose x z l r hx using piece_parameters hA h
  obtain ⟨n,hn,label,hlabel⟩ := hcode h hh (η/2) (by positivity) (by linarith)
  obtain ⟨m,hm,hm',phase,hphase⟩ := disk_labels hη hη1
  let Y := Fin n × (Fin m × Fin m) × (Fin (h+1) × Fin (h+1))
  let tag (a : A.system.atoms) : Y := (label (x a), phase (z a), l a, r a)
  obtain ⟨S,hS,hrep⟩ := finite_representatives tag
  let D := S.image (fun a : A.system.atoms => a.val)
  let a₀ : A.system.atoms := ⟨0, A.system.zero⟩
  have hD : D.Nonempty := by
    obtain ⟨b,hb,_⟩ := hrep a₀
    exact ⟨b.val, mem_image_of_mem _ hb⟩
  refine ⟨D,hD,?_,?_,?_⟩
  · have hcard : D.card ≤ Fintype.card Y := card_image_le.trans hS
    have hn0 := (label (x a₀)).isLt
    have hlog := log_card_dictionary (by omega : 0 < n) hm hh hη hη1 hC hn hm'
    have hD0 : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
    exact (log_le_log hD0 (Nat.cast_le.mpr hcard)).trans (by simpa [Y] using hlog)
  · rintro _ hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact a.property
  · intro a ha
    let a' : A.system.atoms := ⟨a,ha⟩
    obtain ⟨b,hb,he⟩ := hrep a'
    refine ⟨b.val, mem_image_of_mem _ hb, fun t ht => ?_⟩
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    obtain ⟨he₃,he₄⟩ := Prod.mk.inj he₂
    obtain ⟨he₅,he₆⟩ := Prod.mk.inj he₄
    change ‖b.val t - a'.val t‖ ≤ η
    rw [hx b t ht, hx a' t ht, he₅, he₆]
    split
    · have hu : v (x a') ∈ A.tests := hA.symm ▸ Set.mem_range_self _
      exact mul_error (z b).property (A.bound hu _) (hphase _ _ he₃) (hlabel _ _ he₁ t ht)
    · simpa using hη.le

end Chowla.Direct
end

-- Chowla.Direct.Net
/-! # Orbit labels give the dictionaries for the two prime bands -/

noncomputable section

open Real Filter
open Chowla.Levels Chowla.Raise

namespace Chowla.Direct

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- One can take the exponent two at every fixed positive mesh. -/
theorem LogCodes.polyNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Gram.PolyNet A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨A.relative, fun η hη => ⟨2, ?_⟩⟩
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * C),
    hlog.eventually_ge_atTop (1 + log (1/ε))] with h hh hL hE
  obtain ⟨D,hD,hn,hm,ha⟩ := hnet h hh ε hε (min_le_right _ _)
  refine ⟨D,hD,hn.trans ?_,hm,?_⟩
  · have hsize : size h ε ≤ 2 * log h := by unfold size; linarith
    have hpos : 0 ≤ log (h : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left hsize hC.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hL hpos]
  · intro a h
    obtain ⟨b,hb,hclose⟩ := ha a h
    exact ⟨b,hb,fun i hi => (hclose i hi).trans (min_le_left _ _)⟩

/-- The mesh can also shrink as the reciprocal of any permitted entropy
budget R. The single explicit condition describes the required room. -/
theorem LogCodes.smallNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (R : ℝ), 2 ≤ h → 1 ≤ R →
      C * (1 + log h + log R) ≤ R → Gram.SmallNet A.system h R := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 2*C, by positivity, ?_⟩
  intro h R hh hR hhR
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hε : 0 < 1 / R := by positivity
  have hε1 : 1 / R ≤ 1 := by rw [div_le_iff₀ hr]; simpa
  refine Gram.small_of_atom A.relative (hnet h hh _ hε hε1) hε.le ?_ le_rfl
  have hu := one_le_size hh hε hε1
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  simp only [size, one_div, inv_inv] at hu ⊢
  linarith only [hu, hl, hhR]

theorem Family.polyNet {ι : Type*} [Fintype ι] (W : ι → Family)
    (hc : ∀ i, LogCodes (W i).word) : Gram.PolyNet (Family.source W).system :=
  (Family.logCodes W hc).polyNet rfl

end Chowla.Direct
end

-- Chowla.Direct.Freeze
/-! # Freezing observables before choosing the witness class

The retained observable on each model can be tested along every orbit.
The approximation in the inverse theorem is paid just once, at the
choice of the family. The entropy estimates for this family can later
be used at arbitrarily fine meshes.
-/

noncomputable section

open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Direct

/-- A model of polynomial orbits with a variable observable. -/
structure ModelFamily where
  Observable : Type
  Param : Type
  word : Observable → Param → ℤ → ℂ
  bounded : ∀ a x t, ‖word a x t‖ ≤ 1
  affine : ∀ a x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word a y n = word a x (u + p * n)
  freeze : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ D : Finset Observable, ∀ a, ∃ b ∈ D, ∀ x n, ‖word a x n - word b x n‖ ≤ ε

namespace ModelFamily

def fixed (T : ModelFamily) (a : T.Observable) : Family where
  Param := T.Param
  word := T.word a
  bounded := T.bounded a
  affine := T.affine a

variable {ι : Type*} (T : ι → ModelFamily)

/-- Availability of one of the original tests, before freezing. -/
def Represents (u : ℤ → ℂ) : Prop :=
  ∃ i, ∃ a : (T i).Observable, ∃ x : (T i).Param, (T i).word a x = u

abbrev Selection := ∀ i, Finset (T i).Observable

def picked (D : Selection T) (i : Σ i, ↥(D i)) : Family :=
  (T i.1).fixed i.2.val

def source (D : Selection T) : Wave.Source := Family.source (picked T D)

def Covers (D : Selection T) (ε : ℝ) : Prop :=
  ∀ u, Represents T u → ∃ w ∈ (source T D).tests, ∀ n, ‖u n - w n‖ ≤ ε

theorem exists_selection {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Selection T, Covers T D ε := by
  choose D hD using fun i => (T i).freeze ε hε hε1
  refine ⟨D, ?_⟩
  rintro _ ⟨i,a,x,rfl⟩
  obtain ⟨b,hb,he⟩ := hD i a
  exact ⟨_, Family.mem_source (picked T D) ⟨i,⟨b,hb⟩⟩ x, he x⟩

variable {T} {D : Selection T}

/-- No additional cost in the correlation other than the original
uniform approximation. -/
theorem Covers.inverseOn {ε δ κ : ℝ} (h : Covers T D ε) (s M : ℕ) (hM : 0 < M)
    (hinv : Sieve.InverseOn s M δ κ (Represents T)) :
    Sieve.InverseOn s M δ (κ - ε) (fun w => w ∈ (source T D).tests) := by
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv f hf hG
  obtain ⟨w,hw,hclose⟩ := h u hu
  refine ⟨w,hw,?_⟩
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have herr := norm_finiteCorrelation_sub_le hQ f u w hf (fun n _ => hclose n)
  have hsub := (norm_sub_norm_le _ _).trans herr
  linarith

theorem source_codes [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    LogCodes (Family.value (picked T D)) :=
  Family.logCodes _ (fun i => hc i.1 i.2.val)

theorem source_net [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    Gram.PolyNet (source T D).system :=
  (source_codes D hc).polyNet rfl

theorem source_direct {d c : ℕ} {p : ℝ} (D : Selection T) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (h : ∀ i, ∀ a : (T i).Observable, ∀ x, CyclicWitness d c p ((T i).word a x)) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ M : ℕ, 0 < M → Extract.Direct (source T D).integer (d + 1) M
      (exp (-p)) (exp (-((p + C) ^ C))) := by
  obtain ⟨C,hC,hdet⟩ := exists_source_direct d hd c
  refine ⟨C,hC,hdet p hp _ ?_⟩
  rintro _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact h i a.val x

end ModelFamily
end Chowla.Direct
end

-- Chowla.Direct.Source
/-! # Simultaneous quantitative estimates for a fixed source -/

noncomputable section

open OAI.Erdos3 Real Filter
open scoped Classical

namespace Chowla.Direct

/-- Both kinds of prime bands and the detector can use the same source.
Only the precision in the last estimate is allowed to grow. -/
structure SourceBounds (s : ℕ) (A : Wave.Source) : Prop where
  atomNet : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Raise.AtomNet A.system h η (C * size h η)
  gram : Gram.PolyNet A.system
  ladder : Ladder.Nets A.system
  direct : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, (C:ℝ) ≤ p → ∀ M : ℕ, 0 < M →
    Extract.Direct A.integer (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))

theorem LogCodes.ladderNets {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Ladder.Nets A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 6*C, by positivity, ?_⟩
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1] with m hm hl
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1
  have hη : 0 < 1 / (m:ℝ) := by positivity
  have hη1 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_iff₀ hm0, one_mul]; exact hm1
  refine Gram.loose_of_atom A.relative (hnet m hm _ hη hη1) hη.le ?_
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  simp only [size, one_div, inv_inv]
  nlinarith

/-- All uncut tests have a single complexity budget. The direct
estimate is therefore uniform at every sufficiently high precision. -/
theorem source_bounds_of_codes {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    {s c : ℕ} (hs : 1 ≤ s) (hc : LogCodes v) (hA : A.tests = Set.range v)
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ u ∈ A.tests, CyclicWitness s c p u) :
    SourceBounds s A := by
  refine ⟨hc.atomNet hA, hc.polyNet hA, hc.ladderNets hA, ?_⟩
  obtain ⟨B,hB,hd⟩ := exists_source_direct s hs c
  let C := max B ⌈q⌉₊
  have hBC : B ≤ C := le_max_left _ _
  have hqC : q ≤ (C : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨C,hB.trans hBC,?_⟩
  intro p hp M hM F U hF hU hcor
  have hp0 : 0 ≤ p := (Nat.cast_nonneg C).trans hp
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans
    (hd p hp0 A (hw p (hqC.trans hp)) M hM F U hF hU hcor)
  have h1 : 1 ≤ p + (B:ℝ) :=
    (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega)).trans
      (le_add_of_nonneg_left hp0)
  exact (pow_le_pow_right₀ h1 hBC).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hBC) _) _)

theorem ModelFamily.source_bounds {ι : Type*} [Fintype ι] {T : ι → ModelFamily}
    {s c : ℕ} (hs : 1 ≤ s) (D : ModelFamily.Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a))
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ i, ∀ a : (T i).Observable, ∀ x,
      CyclicWitness s c p ((T i).word a x)) :
    SourceBounds s (ModelFamily.source T D) := by
  apply source_bounds_of_codes (c := c) hs (ModelFamily.source_codes D hc) rfl q
  rintro p hp _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact hw p hp i a.val x

end Chowla.Direct
end

-- Chowla.Minimax.Small
/-! # The long-row regime with a small prime scale

Here the constants may depend on a fixed target accuracy and density cap.
The input length only has to be large relative to the prime scale. The
order of the witness is independent of the requested accuracy.
-/

noncomputable section
noncomputable section
open Finset Filter Real
open scoped Topology

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Wave Law Ladder

abbrev TestFamily := ℕ → ℝ → (ℤ → ℂ) → Prop

/-- The interval inverse theorem in the convention used by intrinsic niltests. -/
structure InverseFamily (G : TestFamily) : Prop where
  bound : ∀ s q u, G s q u → ∀ i, ‖u i‖ ≤ 1
  inverse : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p →
    ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s+1) M (exp (-p)) (exp (-((p+C)^C))) (G s ((p+C)^C))

/-- Geometric comparison at fixed complexity. These hypotheses only
involve complete dyadic prime bands, independently of the strip weights. -/
def SmallLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D:ℝ) →
      (↑(2*D):ℝ) ≤ root H →
      LiftPairing W (primes D) (D*H) (tests (D*H) (G s q))
        (sparseSize (exp (-q))) (exp (-q)/20) (exp (-q)/(40*κ))

variable {A : Source} {s D H : ℕ} {P : Finset ℕ} {δ κ ρ η : ℝ} {G : TestFamily}

theorem strip_sub (hδ : Small δ) (h : Strip D H P δ κ) : P ⊆ primes D := by
  intro p hp
  obtain ⟨hl,hu⟩ := h.range _ hp
  refine mem_primes.mpr ⟨⟨hl.le,?_⟩,h.prime _ hp⟩
  have hh := hu.trans_le (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hδ.width_one)
    (Nat.cast_nonneg D))
  rw [Real.rpow_one, mul_comm] at hh
  exact_mod_cast hh

theorem strip_length (h : Strip D H P δ κ) : D^2 ≤ H := by
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast h.pos
  have h' : (D:ℝ) ≤ root H :=
    (Nat.cast_le.mpr (show D ≤ 2*D by omega)).trans h.small
  have he := (pow_le_pow_left₀ (Nat.cast_nonneg D) h' 2).trans
    (pow_le_pow_right₀ (hD.trans h') (by decide : 2 ≤ 100))
  rw [root_pow] at he
  exact_mod_cast he

theorem fixed_direct (hA : Direct.SourceBounds s A) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 0 < m →
      Extract.Direct A.integer (s+1) m (η^2/(16*κ)) t := by
  obtain ⟨C,_,hd⟩ := hA.direct
  let d := η^2/(16*κ)
  let p := max (C:ℝ) (-log d)
  have he : exp (-p) ≤ d :=
    (exp_le_exp.mpr (neg_le.mp (le_max_right (C:ℝ) (-log d)))).trans_eq
      (exp_log (by unfold d; positivity))
  exact ⟨_, exp_pos _, fun m hm F U hF hU hc =>
    hd p (le_max_left _ _) m hm F U hF hU (he.trans hc)⟩

theorem InverseFamily.fixed (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) (hρ : 0 < ρ) :
    ∃ q : ℝ, 2 ≤ q ∧ ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (ρ/2) (exp (-q)) (G (k-1) q) := by
  obtain ⟨C,hC,hi⟩ := h.inverse (k-1) (by omega)
  let p := max 2 (-log (ρ/2))
  have hp : 2 ≤ p := le_max_left _ _
  have hq : 2 ≤ (p+C)^C :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg C))).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by omega))
  have he : exp (-p) ≤ ρ/2 := by
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log (by positivity))
    have hh : -log (ρ/2) ≤ p := le_max_right _ _
    linarith
  refine ⟨_,hq,?_⟩
  intro N hN f hf hg
  have hu := hi p hp N hN
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  exact hu f hf (he.trans_lt hg)

/-- The uniform threshold for D from high-order extraction is absorbed
by increasing the logarithmic exponent by one. -/
theorem small_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G) (hlift : SmallLift A.system G) :
    SmallApprox A.system := by
  intro δ hδ κ hκ
  let η := exp (-z δ)
  have hη : 0 < η := exp_pos _
  obtain ⟨t,ht,hd⟩ := fixed_direct hA hκ hη
  obtain ⟨ρ,C,hρ,hC,hhigh⟩ := Chowla.Witness.eventual_long (Nat.succ_pos s) hκ hη ht
  have hk := Chowla.Witness.joinOrder_ge_two (show 2 ≤ s + 1 by omega)
  obtain ⟨q,hq,hi⟩ := hinv.fixed hk hρ
  obtain ⟨L,hl⟩ := hlift (Chowla.Witness.joinOrder (s+1)-1) (by omega) q hq κ hκ
  refine ⟨L+1,?_⟩
  have htend : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hl,htend.eventually_ge_atTop C] with H hH hh hlog
  intro D hD P hP
  have hC' : (1:ℝ) ≤ log H := (show 1 ≤ (C:ℝ) by exact_mod_cast hC).trans hlog
  have hp : C ≤ D := Nat.cast_le.mp <|
    hlog.trans ((le_self_pow₀ hC' (Nat.succ_ne_zero L)).trans hD)
  have hsub := strip_sub hδ hP
  have hcap (p : P) : ((primes D).card:ℝ) * reciprocal P p ≤ κ :=
    (mul_comm _ _).trans_le (hP.cap p p.property)
  have hhigh' := hhigh D H hp (strip_length hP) A.integer hd P hsub (reciprocal P)
    (fun _ => Band.weight_nonneg _ _) hcap
  have hN : 0 < D*H := Nat.mul_pos hP.pos (by omega)
  intro K hK
  refine calibrated hP.nonempty hsub hP.prime ?_ A.relative hcap hκ (exp_pos (-q))
    (tests_bound (hinv.bound (Chowla.Witness.joinOrder (s+1)-1) q)) (hhigh'.witness ?_) ?_ hK
  · intro p hp
    exact (mem_primes.mp (hsub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  · exact fun f hf hg => hi _ hN f hf ((half_lt_self hρ).trans_le hg)
  · exact hh D ((pow_le_pow_right₀ hC' (Nat.le_succ L)).trans hD) hP.small

end Chowla.Minimax
end
end

-- Chowla.Minimax.Large
/-! # The large-prime approximation at every level of the walk

Only two distinct orders of the inverse theorem occur. Their geometric
bounds can therefore be imposed at the same base length. The admissible
triple-logarithm exponent is chosen before the prime band and the level.
-/

noncomputable section
noncomputable section
open Finset Filter Real

namespace Chowla.Minimax
open Levels Wave Law Raise
open Ladder (triple)
open Chowla.Witness (stageOrder stageOrder_ge_two)

/-- The two numerical tolerances required of the geometric comparison. -/
def StageLift (W : Waves) (G : TestFamily) (s H B j : ℕ) (q : ℝ) : Prop :=
  let N := B*(H*B^j)
  LiftPairing W (primes B) N (tests N (G s q))
    (sparseSize (exp (-q))) (exp (-q)/20) (exp (-q)/(40*exp (2*q)))

/-- Geometry is independent of the center, narrow prime subband and weights. -/
def LargeLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (H:ℝ)^(1/20:ℝ) ≤ log B → log B ≤ (H:ℝ)^(1/10:ℝ) →
      ∀ j : ℕ, (j:ℝ)+4 ≤ Raise.scale H →
      ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a → StageLift W G s H B j q

variable {A : Source} {s C H B j : ℕ} {P : Finset ℕ}
  {Z ξ z q : ℝ} {G : TestFamily}

/-- Combining a witness at a fixed precision with the comparison at that precision. -/
theorem large_stage (h : Large H B P Z ξ z) (hH : 2 ≤ H)
    (hq : z ≤ q) (hb : ∀ u, G s q u → ∀ i, ‖u i‖ ≤ 1)
    (hw : Witness A.system P (B*(H*B^j)) (reciprocal P)
      (tests (B*(H*B^j)) (G s q)) (exp (-z)) (exp (-q)))
    (hl : StageLift A.system G s H B j q) :
    Approximation A.system P (H*B^(j+1)) (exp (-z)) := by
  have hh (p : P) : ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*q) :=
    (h.cap p).trans (exp_le_exp.mpr (by linarith only [hq]))
  have hn (p : ℕ) (hp : p ∈ P) : p ≤ B*(H*B^j) :=
    (mem_primes.mp (h.sub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (hH.trans (h.length_large j))))
  rw [show H * B^(j+1) = B*(H*B^j) by ring]
  intro K hK
  exact calibrated h.nonempty h.sub h.prime hn A.relative hh (exp_pos _)
    (exp_pos _) (tests_bound hb) hw hl hK

/-- A uniform power bound on the complexity of the detected nilsequence. -/
def StageWitness (A : Source) (G : TestFamily) (s C : ℕ) : Prop :=
  ∀ {B H j : ℕ} {P : Finset ℕ} {z : ℝ}, 100 ≤ z →
    exp ((z+C)^C) ≤ H → H^2 ≤ B → P ⊆ primes B →
    (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
    Witness A.system P (B*(H*B^j)) (reciprocal P)
      (tests (B*(H*B^j)) (G (stageOrder s j - 1) ((z+C)^C)))
      (exp (-z)) (exp (-((z+C)^C)))

theorem large_approx_of_witness (hs : 2 ≤ s) (hC : 2 ≤ C)
    (hb : ∀ k q u, G k q u → ∀ i, ‖u i‖ ≤ 1)
    (hw : StageWitness A G s C) (hl : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  have hk (i : ℕ) : 1 ≤ stageOrder s i - 1 :=
    Nat.sub_le_sub_right (stageOrder_ge_two hs i) 1
  obtain ⟨a₀,ha₀,h₀⟩ := hl _ (hk 0)
  obtain ⟨a₁,ha₁,h₁⟩ := hl _ (hk 1)
  obtain ⟨t,ht,ht'⟩ := inverse_room hC ha₀ ha₁
  refine ⟨t,ht,?_⟩
  intro c hc hc'
  filter_upwards [eventually_ge_atTop 2,base_square,h₀,h₁,ht' c hc hc']
    with H hH hB h₀' h₁' hh
  intro B P Z ξ h j hj
  let z := triple H ^ c
  let q := (z + C)^C
  have hz : 100 ≤ z := h.height
  have hzq : z ≤ q :=
    (le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by omega))
  have hq : 2 ≤ q := (by norm_num : (2:ℝ) ≤ 100).trans (hz.trans hzq)
  have hstage : StageLift A.system G (stageOrder s j - 1) H B j q := by
    cases j with
    | zero => exact h₀' _ h.base h.lower h.upper _ hj q hq hh.1
    | succ j =>
      have he : stageOrder s (j+1) = stageOrder s 1 := by simp [stageOrder]
      rw [he]
      exact h₁' _ h.base h.lower h.upper _ hj q hq hh.2.1
  have hw' := hw (j := j) hz hh.2.2 (hB B h.base h.lower) h.sub h.cap
  intro K hK
  exact large_stage h hH hzq (hb _ _) hw' hstage hK

end Chowla.Minimax
end
end

-- Chowla.Witness.Source
/-! # Full-interval witnesses with a fixed source of local tests

Both detection orders are selected before the stage. The resulting
complexity bound is uniform in the number of completed stages.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s : ℕ} {A : Wave.Source} {G : TestFamily}

private theorem inverse_order (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (exp (-t)) (exp (-((t+b)^b))) (G (k-1) ((t+b)^b)) := by
  obtain ⟨b,hb,hi⟩ := h.inverse (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  exact ⟨b,hb,hi⟩

private theorem inverse_stages (hs : 1 ≤ s) (h : InverseFamily G) :
    ∃ b : ℕ, ∀ j : ℕ, ∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧
      ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
        Sieve.InverseOn (stageOrder (s+1) j) N (exp (-t)) (exp (-((t+d)^d)))
          (G (stageOrder (s+1) j-1) ((t+d)^d)) := by
  obtain ⟨b₀,h₀,i₀⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 0)
  obtain ⟨b₁,h₁,i₁⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 1)
  refine ⟨b₀+b₁,?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    exact ⟨b₀,h₀,by omega,i₀⟩
  · refine ⟨b₁,h₁,by omega,?_⟩
    have he : stageOrder (s+1) j = stageOrder (s+1) 1 := by simp [stageOrder,hj]
    rw [he]
    exact i₁

/-- A full-interval witness of bounded complexity, with an arbitrary positive
    stage count or the first stage, for the reciprocal weights. -/
theorem source (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      ∃ q : ℝ, 2 ≤ q ∧ q ≤ (z+C)^C ∧
        Minimax.Witness A.system P (B*H) (reciprocal P)
          (tests (B*H) (G (stageOrder (s+1) j - 1) q)) (exp (-z)) (exp (-q)) := by
  obtain ⟨c,hc,hd⟩ := hA.direct
  obtain ⟨a,ha,hf⟩ := high_family (Nat.succ_pos s) hc
  obtain ⟨b,hb⟩ := inverse_stages hs hi
  obtain ⟨C,hC,hscale⟩ := source_scale c b ha
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh h₀ hB hP hcap
  obtain ⟨d,hd₀,hdb,hinv⟩ := hb j
  obtain ⟨ht,ht',hq,hq'⟩ := hscale hz hd₀ hdb
  let p := 5*z+c
  let t := (p+a)^a
  let q := (t+1+d)^d
  have hp : (c:ℝ) ≤ p := by unfold p; linarith
  have hp' : 0 ≤ p := (Nat.cast_nonneg c).trans hp
  have he : exp t ≤ H₀ := (exp_le_exp.mpr ht').trans h₀
  have hhigh : High A.integer P (B*H) (reciprocal P) (stageOrder (s+1) j)
      (exp (-z)) (exp (-t)) :=
    hf hp' hh he hB hP (exp_pos (2*z)) (fun _ => Levels.Band.weight_nonneg _ _)
      hcap (hd p hp) (exp_pairing_budget c hz)
  have hH₀ : 0 < H₀ := Nat.cast_pos.mp ((exp_pos t).trans_le he)
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN : 0 < B*H := by rw [hh]; positivity
  refine ⟨q,hq,hq', hhigh.witness ?_⟩
  intro f hfu hn
  refine hinv (t+1) (by change 2 ≤ t at ht; linarith) (B*H) hN f hfu ?_
  exact lt_of_lt_of_le (exp_lt_exp.mpr (by linarith : -(t+1) < -t)) hn

/-- When the test family is nested in its complexity parameter, a single
    prescribed complexity suffices. -/
theorem source_mono (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      Minimax.Witness A.system P (B*H) (reciprocal P)
        (tests (B*H) (G (stageOrder (s+1) j - 1) ((z+C)^C))) (exp (-z)) (exp (-((z+C)^C))) := by
  obtain ⟨C,hC,h⟩ := source hA hs hi
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh hh₀ hB hP hcap
  obtain ⟨q,hq,hq',hw⟩ := h hz hh hh₀ hB hP hcap
  intro v hv f hfu hp
  obtain ⟨g,⟨u,hu,hgu⟩,hg⟩ := hw v hv f hfu hp
  exact ⟨g,⟨u,hmono _ hq hq' u hu,hgu⟩, (exp_le_exp.mpr (neg_le_neg hq')).trans hg⟩

end Chowla.Witness
end
end

-- Chowla.Minimax.Main
/-! # The two cost-preserving approximations for a fixed source

The geometric inputs concern only the sparse test class. The wave
family used for the answer is the original one, at the original cost.
-/

noncomputable section
noncomputable section

namespace Chowla.Minimax
open Wave Raise

variable {s : ℕ} {A : Source} {G : TestFamily}

/-- Control the whole walk at any sufficiently small power of log log log H. -/
theorem large_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hlift : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  obtain ⟨C,hC,hw⟩ := Chowla.Witness.source_mono hA hs hinv hmono
  refine large_approx_of_witness (s := s+1) (by omega) hC hinv.bound ?_ hlift
  intro B H j P z hz he hb hP hcap
  exact hw (j := j) hz rfl he hb hP hcap

theorem approximations (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hsmall : SmallLift A.system G) (hlarge : LargeLift A.system G) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c :=
  ⟨small_approx hs hA hinv hsmall, large_approx hs hA hinv hmono hlarge⟩

end Chowla.Minimax
end
end

-- Chowla.Raising.Source
/-! # The inverse-length dictionaries of a fixed source -/

noncomputable section
noncomputable section
open Filter
open Real (log)

namespace Chowla.Direct

theorem SourceBounds.waveNets {s : ℕ} {A : Wave.Source} (h : SourceBounds s A) :
    Raise.WaveNets A.system := by
  obtain ⟨C,hC,hnet⟩ := h.atomNet
  refine ⟨A.relative,3*C,by positivity,?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with n hn hl
  have hm : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hm
  obtain ⟨D,hD,hd,hw,hcov⟩ := hnet n hn (n:ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ hm)
  refine ⟨D,hD,hd.trans ?_,hw,hcov⟩
  rw [size, one_div, inv_inv, Real.log_mul (by norm_num) hp.ne']
  have hl' := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_nonneg hC.le hl']

end Chowla.Direct
end
end
