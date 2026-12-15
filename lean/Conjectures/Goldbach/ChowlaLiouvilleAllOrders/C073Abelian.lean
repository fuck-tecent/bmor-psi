import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C071Horizontal

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Subdirect.Orbit
/-! # The projected logarithm of a polynomial orbit -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Chowla.StepDrop Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module ℝ M]
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m N : ℕ}

theorem coeffEval_apply (χ : M →ₗ[ℝ] ℝ) (g : VectorPolynomial Unit ℚ M)
    (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (fun n => χ (coefficients g (Finsupp.single () n))) t =
      χ (eval (fun _ => t) g) := by
  conv_rhs => rw [Chowla.OrbitNet.univariate_sum _ hd]
  rw [coeffEval, ← Fin.sum_univ_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial,Finsupp.prod_single_index (by simp),map_rat_smul,
    Rat.smul_def,Rat.cast_pow,mul_comm]

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L) (g : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

def orbitV (n : ℕ) : Fin F.k → ℝ :=
  F.realHorizontal (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

def orbitZ (n : ℕ) : ℝ :=
  F.realScalar (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

theorem orbitV_eval (hd : DegreeLE wt N g) (t : ℚ) :
    vectorEval N (orbitV F φ g) t =
      F.realHorizontal (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) := by
  funext i
  exact coeffEval_apply
    (((LinearMap.proj i).comp F.realHorizontal).comp (realificationLieHom φ.toLieHom).toLinearMap)
    g hd t

theorem orbitZ_eval (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (orbitZ F φ g) t =
      F.realScalar (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) :=
  coeffEval_apply (F.realScalar.comp (realificationLieHom φ.toLieHom).toLinearMap) g hd t

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Projected
/-! # Projected two-step edge before choosing a common automorphism -/

noncomputable section

noncomputable section

namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Subdirect
open scoped TensorProduct Classical

variable {s d : ℕ} {G : Geometry s d}

def horiz (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → Fin F.k → ℝ :=
  orbitV F φ A.orbit.log

def vertical (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → ℝ :=
  orbitZ F φ A.orbit.log

/-- This is a single edge. The frame is fixed before selecting the edge. -/
def Projected (F : Frame G.L d) (h u p q : ℕ) (A T : Nil G) (Q r : ℝ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r+2)^8) ∧
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀:ℝ) ≤ exp ((r+2)^120) ∧ ∃ c D,
      Nonempty (Lift.Poly.RawEdge F.bracket (2*s) b₀ (horiz F .refl A) (horiz F φ T)
        (vertical F .refl A) (vertical F φ T) p q c D
        (exp ((r+2)^120)) ((u:ℝ)/q) ((h:ℝ)/Q))

end Chowla.Terminal
end
end

-- Chowla.Subdirect.QEval
/-! # Evaluation at a rational cofactor -/

noncomputable section

noncomputable section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

variable {s d b q : ℕ} {G : Geometry s d}

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {M : Type*}
  [LieRing M] [LieAlgebra ℚ M] {A : NilpotentLieFiltration L s}

def qval (g : PolyGroup A) (t : ℚ) : L := eval (fun _ => t) g.coord.val

theorem qval_mul (g h : PolyGroup A) (t : ℚ) :
    qval (g*h) t = lieBCH s (qval g t) (qval h t) := by
  let f := (evalLie (fun _ : Unit => t) (L := L)).comp (A.adaptedLieSubalgebra wt).incl
  exact map_lieBCH f s g.coord h.coord

theorem qval_pull (g : PolyGroup A) (b q : ℕ) (t : ℚ) :
    qval (pull A (↑(q*b) : ℚ) q g) (t-b) = qval g (q*t) := by
  rw [qval, pull_log, eval_substitute, qval]
  have he (i : Unit) :
      MvPolynomial.aeval (R := ℚ) (fun _ : Unit => t-b) (lin (q*b) q i) = (q:ℚ)*t := by
    simp [lin]
    ring
  push_cast
  simp_rw [he]

theorem qval_degree (g : PolyGroup A) :
    DegreeLE wt s g.coord.val :=
  ((A.polynomialOrbitCoordinates wt).symm g).degreeLE

variable (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- The first projection is unchanged and the second is postcomposed with φ. -/
def select (i : Bool) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ⁅ℝ⁆ (ℝ ⊗[ℚ] G.L) :=
  (realificationLieHom (transport φ i).toLieHom).comp (realificationLieHom (evaluate G.L i))

def atTime (i : Bool) (g : JointPath G) (t : ℚ) := select φ i (qval g t)

theorem atTime_mul (i : Bool) (g h : JointPath G) (t : ℚ) :
    atTime φ i (g*h) t = lieBCH s (atTime φ i g t) (atTime φ i h t) := by
  rw [atTime,qval_mul]
  exact map_lieBCH (realLieHomToRat (select φ i)) s _ _

theorem atTime_middle {K : LieSubalgebra ℚ (Bool → G.L)} (hid : Identifies K φ)
    {g : JointPath G} (hg : Inside (square G) K g) (t : ℚ) :
    atTime φ false g t = atTime φ true g t := by
  have hx : qval g t ∈ realificationLieSubalgebra K := by
    rw [qval,Chowla.OrbitNet.univariate_sum _ (qval_degree g), map_sum]
    apply (realificationLieSubalgebra K).toSubmodule.sum_mem
    intro j _
    rw [eval_monomial, ← Rat.cast_smul_eq_qsmul ℝ]
    exact (realificationLieSubalgebra K).smul_mem _ (hg _)
  have hi (x : ℝ ⊗[ℚ] G.L) :
      realificationLieHom (transport φ false).toLieHom x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul t x => rfl
    | add x y hx hy => rw [map_add,hx,hy]
  exact (hi _).trans (hid _ hx)

theorem atTime_aligned {g : JointPath G} {i : Bool} {T : Nil G}
    (ha : Aligned G g i b q T) (t : ℚ) :
    atTime φ i g (t-b) =
      realificationLieHom (transport φ i).toLieHom
        (eval (fun _ => q*t) T.orbit.log) := by
  have he := congrArg (eval (fun _ : Unit => t-b)) ha
  rw [eval_map] at he
  exact congrArg (realificationLieHom (transport φ i).toLieHom)
    (he.trans (qval_pull (traj G.model T) b q t))

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Factors
/-! # Polynomial left and right factors of a linked comparison -/

noncomputable section

noncomputable section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

variable {s d b m : ℕ} {G : Geometry s d} {H r : ℝ}
  (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- Each row is evaluated on the untransformed endpoint. Its rational
matrix already incorporates the selected automorphism. -/
def observation (i : Bool) (j : Option (Fin F.k)) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ[ℝ] ℝ :=
  (realForm (F.probe (transport φ i) j)).comp (realificationLieHom (evaluate G.L i)).toLinearMap

def values (i : Bool) (g : JointPath G) (j : Option (Fin F.k)) (n : ℕ) :=
  observation F φ i j (coefficients g.coord.val (Finsupp.single () n))

def block {ι R : Type*} [CommRing R] (s b : ℕ) (v : Option ι → ℕ → R) : Factors ι R s where
  u j := shifted s b (v (some j))
  z := shifted s b (v none)
  hu _ := shifted_degree _ _ _
  hz := shifted_degree _ _ _

theorem eval_some (i : Bool) (g : JointPath G) (j : Fin F.k) (t : ℚ) :
    coeffEval s (values F φ i g (some j)) t = F.realHorizontal (atTime φ i g t) j := by
  exact (coeffEval_apply (observation F φ i (some j)) _ (qval_degree g) t).trans
    (F.real_probe_some (transport φ i) j (realificationLieHom (evaluate G.L i) (qval g t)))

theorem eval_none (i : Bool) (g : JointPath G) (t : ℚ) :
    coeffEval s (values F φ i g none) t = F.realScalar (atTime φ i g t) := by
  exact (coeffEval_apply (observation F φ i none) _ (qval_degree g) t).trans
    (F.real_probe_none (transport φ i) (realificationLieHom (evaluate G.L i) (qval g t)))

def slow (i : Bool) (g : JointPath G) (b : ℕ) :=
  block s b (values F φ i g)

theorem slow_v (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).v t = F.realHorizontal (atTime φ i g (t-b)) := by
  funext j
  refine (shifted_eval s b (values F φ i g (some j)) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_some F φ i g j (t-b)

theorem slow_w (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).w t = F.realScalar (atTime φ i g (t-b)) := by
  refine (shifted_eval s b (values F φ i g none) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_none F φ i g (t-b)

variable {F φ}

theorem slow_bounded {g : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp r) g) (hr : 0 ≤ r) (hd : (d:ℝ) ≤ r) (hF : F.Bounds G.model.basis r)
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8)
    (i : Bool) {t : ℝ} (ht : |t-b| ≤ 2*H) :
    (slow F φ i g b).SmallAt t (windowCost s d r) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      |values F φ i g j n| * H^n ≤ slowCost d r :=
    realForm_scaled _ (F.probe_bound _ hr hd hF (transport_bound hr hφ i) j) (by positivity)
      (fun a => proj_slow hH hE i a n)
  have hv (j) : |(shifted s b (values F φ i g j)).eval t| ≤ windowCost s d r := by
    rw [show (shifted s b (values F φ i g j)).eval t = _ from
      shifted_eval _ _ _ (RingHom.id ℝ) _]
    exact shifted_value_bound hH (slowCost_nonneg _ _) (h j) ht
  exact ⟨fun j => hv (some j),hv none⟩

theorem integer_eval {v : ℕ → ℝ} {z : ℕ → ℤ} (hz : ∀ n, v n = (z n:ℝ)/m) (t : ℚ) :
    (shifted s b z).eval₂ (Int.castRingHom ℝ) (t:ℝ) / m = coeffEval s v ((t-b:ℚ):ℝ) := by
  rw [shifted_eval, Rat.cast_sub, Rat.cast_natCast, coeffEval, coeffEval, Finset.sum_div]
  simp only [hz, div_mul_eq_mul_div, Int.coe_castRingHom]

variable (F φ)

/-- Shift by an integer before multiplying the rational factors. This
preserves the common denominator of the projected coefficients. -/
theorem right_factors (b : ℕ) (i : Bool) {g : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m g) :
    ∃ P : Factors (Fin F.k) ℤ s, ∀ t : ℚ,
      P.rv (m*F.common φ G.model.basis) t = F.realHorizontal (atTime φ i g (t-b)) ∧
      P.rwz (m*F.common φ G.model.basis) t = F.realScalar (atTime φ i g (t-b)) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      ∃ a : ℤ, values F φ i g j n = (a:ℝ)/(m*F.common φ G.model.basis : ℕ) :=
    F.probe_grid φ i j hm (fun a => proj_grid hm hV i a n)
  choose z hz using h
  refine ⟨block s b z, fun t => ⟨?_,?_⟩⟩
  · funext j
    exact (integer_eval (s := s) (b := b) (hz (some j)) t).trans
      (eval_some F φ i g j (t-b))
  · exact (integer_eval (s := s) (b := b) (hz none) t).trans
      (eval_none F φ i g (t-b))

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Linked
/-! # Projection of a linked comparison to an explicit two-step edge -/

noncomputable section

noncomputable section

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Chowla.Direct Chowla.StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

namespace Chowla.Subdirect

variable {s d b m q : ℕ} {G : Geometry s d} {E g R : JointPath G}
  {F : Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L} {T : Nil G} {i : Bool}

/-- Read a factorized orbit from one endpoint at a rational cofactor.
The shift b sits inside the affine pullback. The resulting endpoint
therefore uses the original time q t in both projected coordinates. -/
theorem endpoint (hs : 2 ≤ s) (ha : Aligned G (E*g*R) i b q T)
    {P : Factors (Fin F.k) ℤ s}
    (hP : ∀ t : ℚ, P.rv m t = F.realHorizontal (atTime φ i R (t-b)) ∧
      P.rwz m t = F.realScalar (atTime φ i R (t-b))) (t : ℚ) :
    let X := slow F φ i E b
    let u := F.realHorizontal (atTime φ i g (t-b))
    let a := F.realScalar (atTime φ i g (t-b))
    vectorEval (2*s) (horiz F (transport φ i) T) (q*(t:ℝ)) = X.v t + u + P.rv m t ∧
    coeffEval (2*s) (vertical F (transport φ i) T) (q*(t:ℝ)) =
      X.w t + a + F.bracket.apply (X.v t) u + P.rwz m t +
      F.bracket.apply (X.v t + u) (P.rv m t) := by
  have hd : DegreeLE wt (2*s) T.orbit.log :=
    fun α h => T.orbit.degreeLE α ((show s ≤ 2*s by omega).trans_lt h)
  have he : realificationLieHom (transport φ i).toLieHom
      (eval (fun _ => q*t) T.orbit.log) =
      lieBCH s (lieBCH s (atTime φ i E (t-b)) (atTime φ i g (t-b)))
        (atTime φ i R (t-b)) := by
    rw [← atTime_aligned φ ha,atTime_mul,atTime_mul]
  dsimp only
  rw [horiz, vertical, show (q:ℝ)*t = ((q*t:ℚ):ℝ) by simp,
    orbitV_eval _ _ _ hd,orbitZ_eval _ _ _ hd,he]
  simp only [F.realHorizontal_BCH (show 1 ≤ s by omega), F.realScalar_BCH hs,
    (hP t).1,(hP t).2,slow_v,slow_w, and_self]

end Chowla.Subdirect

namespace Chowla.Terminal
open Subdirect

variable {s d h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ}

/-- The automorphism and the single right denominator are the only
    parameters left to select before the graph partition. -/
theorem Linked.raw (hl : Linked G h u v p q A T (MarkedGraph.width h Q) r)
    (F : Frame G.L d) (hF : F.Bounds G.model.basis r)
    (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) (hs : 2 ≤ s)
    (hsr : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) : Projected F h u p q A T Q r := by
  obtain ⟨b,hb,hb',_,_,K,g,hsplit,hA,hT,φ,hid,hφ,hψ⟩ := hl
  obtain ⟨E,w,R,m,rfl,hE,hm,hm',hR,hw⟩ := hsplit
  have hr := (Nat.cast_nonneg s).trans hsr
  have hH : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  let n := m * F.common φ G.model.basis
  have hn : 0 < n := Nat.mul_pos hm (F.common_pos _ _)
  refine ⟨φ,hφ,hψ,n^2,pow_pos hn _,denom_bound hr hm' (F.common_bound φ hr hd hF hφ),?_⟩
  obtain ⟨P,hP⟩ := right_factors F φ b false hm hR
  obtain ⟨P',hP'⟩ := right_factors F φ b true hm hR
  -- Project before cancelling the middle element. This keeps each
  -- error of degree at most s until a single pair of factors is multiplied.
  have he : Matches F.bracket s n (horiz F .refl A) (horiz F φ T)
      (vertical F .refl A) (vertical F φ T) p q
      (slow F φ false E b) (slow F φ true E b) P P' := by
    intro t
    have h₁ := endpoint (φ := φ) hs hA hP t
    have h₂ := endpoint (φ := φ) hs hT hP' t
    dsimp only at h₁ h₂
    rw [atTime_middle φ hid hw] at h₁
    exact ⟨_,_,h₁.1,h₂.1,h₁.2,h₂.2⟩
  refine he.raw hn ?_
  intro t ht
  have ht' : |t-b| ≤ 2 * MarkedGraph.width h Q :=
    shifted_near hQ hq hb hb' ht
  have h₁ := slow_bounded hH hE hr hd hF hφ false ht'
  have h₂ := slow_bounded hH hE hr hd hF hφ true ht'
  have h₃ := Factors.smooth_small F.bracket _ _ hF.bracket
    (windowCost_nonneg s d r) h₁ h₂
  have hbnd := final_bound hr hsr hd F.hk.le
  exact ⟨fun i => (h₃.1 i).trans hbnd,h₃.2.trans hbnd⟩

end Chowla.Terminal
end
end

-- Chowla.Bipartition.Symmetric
/-! # A symmetric comparison graph with a fixed automorphism -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Levels Direct MarkedGraph OAI.Erdos3 Real

/-- Absorb projection, conversion to the graph scale, and the directed cut. -/
def projectionCost (k l : ℕ) : ℕ := max k ((l+1)*120) + 2

/-- The full vertex family is retained. The choice of side only
affects which automorphism is applied to its polynomial. -/
def Symmetric {s d : ℕ} {α : Type*} [Fintype α] (D : Scene) (G : Geometry s d)
    (z : α → ℕ) (f : α → Word) (T : α → Nil G) (E : Lift.Edges α)
    (F : Subdirect.Frame G.L d) (k : ℕ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ log (rate D.x k)) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ log (rate D.x k)) ∧
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ rate D.x k ∧
      ∃ σ : α → Bool, ∃ E' : Lift.Edges α, E' ≤ E ∧
        Graph E' z f D.U D.X D.h D.Q (1/rate D.x k) ∧
        Lift.Poly.Raw F.bracket (2*s) b E' (fun i => position D.h (z i))
          (fun i => horiz F (if σ i then φ else .refl) (T i))
          (fun i => vertical F (if σ i then φ else .refl) (T i))
          D.Q (100*(D.h:ℝ)) (rate D.x k)

end Chowla.Terminal
end
end

-- Chowla.Bipartition.Palette
/-! # Counting rational automorphisms and common denominators -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Chowla.Subdirect
open scoped Classical

namespace Chowla.Bipartition
open Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def maps (e : Basis (Fin m) ℚ L) (p : ℝ) : Set (L ≃ₗ⁅ℚ⁆ L) :=
  {φ | (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)}

theorem count_maps (e : Basis (Fin m) ℚ L) (p : ℝ) :
    (maps e p).Finite ∧ (maps e p).ncard ≤ formBound (m*m) ⌊Real.exp p⌋₊ := by
  let T : Set (Fin m × Fin m → ℚ) := {c | ∀ x, rationalLogHeight (c x) ≤ p}
  obtain ⟨ht,hc⟩ := finite_card_bounded_height_arrays T ⌊Real.exp p⌋₊
    (fun _ h x => (Subdirect.height_floor_exp _ _).mpr (h x))
  let f (φ : L ≃ₗ⁅ℚ⁆ L) := fun x : Fin m × Fin m => e.repr (φ (e x.1)) x.2
  have hf : Function.Injective f := by
    intro φ ψ he
    have hl : φ.toLinearEquiv.toLinearMap = ψ.toLinearEquiv.toLinearMap := by
      apply e.ext
      intro i
      apply e.repr.injective
      ext j
      exact congrFun he (i,j)
    ext x
    exact DFunLike.congr_fun hl x
  have hm : Set.MapsTo f (maps e p) T := fun _ h x => h.1 x.1 x.2
  refine ⟨Set.Finite.of_injOn hm hf.injOn ht,?_⟩
  exact (Set.ncard_le_ncard_of_injOn f hm hf.injOn ht).trans
    (by simpa only [formBound,Fintype.card_prod,Fintype.card_fin] using hc)

/-- The palette also controls the inverse, which is needed when
returning a horizontal obstruction to the original vertex. -/
def palette (e : Basis (Fin m) ℚ L) (p : ℝ) : Finset ((L ≃ₗ⁅ℚ⁆ L) × ℕ) :=
  (count_maps e p).1.toFinset ×ˢ Ioc 0 ⌊Real.exp p⌋₊

theorem mem_palette {e : Basis (Fin m) ℚ L} {p : ℝ} {φ : L ≃ₗ⁅ℚ⁆ L} {b : ℕ} :
    (φ,b) ∈ palette e p ↔
      ((∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)) ∧
        0 < b ∧ (b:ℝ) ≤ Real.exp p := by
  rw [palette,mem_product,Set.Finite.mem_toFinset,mem_Ioc,
    Nat.le_floor_iff (Real.exp_pos _).le]
  rfl

/-- The factor 2 pays for the subsequent directed cut and its mirror. -/
theorem palette_cost (e : Basis (Fin m) ℚ L) {p T : ℝ}
    (hT : 6 ≤ T) (hp : Real.exp p ≤ T) :
    2*((palette e p).card:ℝ) ≤ T^(3*(m*m)+2) := by
  have hu : 2*(palette e p).card ≤ labelBound (m*m) ⌊Real.exp p⌋₊ := by
    rw [palette,card_product,← Set.ncard_eq_toFinset_card _ (count_maps e p).1,
      Nat.card_Ioc,Nat.sub_zero,labelBound]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (count_maps e p).2)
  have h₁ := labelBound_le (m := m*m) hT
    ((Nat.floor_le (Real.exp_pos _).le).trans hp)
  exact le_trans (by exact_mod_cast hu) h₁

theorem palette_exp (e : Basis (Fin m) ℚ L) {p : ℝ}
    (hp : 0 ≤ p) :
    2*((palette e p).card:ℝ) ≤ Real.exp (((3*(m*m)+2:ℕ):ℝ)*(p+5)) := by
  have hm : 6 ≤ Real.exp (p+5) := by linarith [Real.add_one_le_exp (p+5)]
  rw [Real.exp_nat_mul]
  exact palette_cost e hm (Real.exp_le_exp.mpr (by linarith))

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Budget
/-! # Uniform costs of the directed cut and the common automorphism -/

noncomputable section
noncomputable section
open Finset Module Filter

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph Terminal Ladder

/-- One increase of the exponent pays both for the palette and for
the interpolation on the reversed edges. -/
structure Room (x : ℝ) (m d k : ℕ) : Prop where
  lower : 6 ≤ rate x k
  large : 1 ≤ Real.log (R x)
  width : ((3*(m*m)+3:ℕ):ℝ) ≤ Real.log (R x)
  inverse : reverseCost d 1 ≤ rate x k

variable {x p : ℝ} {m d k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem eventually_room (m d : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, Room x m d k := by
  filter_upwards [(rate_atTop k hk).eventually_ge_atTop 6,
    tendsto_log_R.eventually_ge_atTop 1,
    tendsto_log_R.eventually_ge_atTop ((3*(m*m)+3:ℕ):ℝ),
    (rate_atTop k hk).eventually_ge_atTop (reverseCost d 1)] with x h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Room.period (h : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (rate x k)) :
    2*((palette e p).card:ℝ)*rate x k ≤ rate x (k+1) := by
  have hc := palette_cost e h.lower
    ((Real.exp_le_exp.mpr hp).trans_eq (Real.exp_log (rate_pos ..)))
  refine (mul_le_mul_of_nonneg_right hc (rate_pos ..).le).trans ?_
  rw [← pow_succ]
  exact rate_nat_pow h.width (by linarith [h.large]) k

theorem Room.reverse (h : Room x m d k) :
    reverseCost d (rate x k) ≤ rate x (k+1) := by
  have hu := mul_le_mul_of_nonneg_right h.inverse (rate_pos x k).le
  have hq : (2:ℝ) ≤ Real.log (R x) := by
    have hw := h.width
    push_cast at hw
    linarith [sq_nonneg (m:ℝ)]
  exact le_trans (b := rate x k ^ 2) (by unfold reverseCost at *; linarith)
    (rate_nat_pow (by simpa using hq) (by linarith) k)

variable {α ι : Type*} [Fintype α] [Fintype ι] {E : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q H : ℝ} {B : Bracket ι}
    {v : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ι → ℝ}
    {w : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ℝ}

theorem Room.select (u : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (rate x k))
    (hg : Graph E z f U X h Q (1/rate x k)) (hU : 0 < U.card) (hh : 0 < H)
    (hedge : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ φ b, (φ,b) ∈ palette e p ∧
      DirectedEdge B d b (v φ) (w φ) (fun i => position h (z i)) Q H (rate x k) i l r s) :
    ∃ φ b, (φ,b) ∈ palette e p ∧ ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (1/rate x (k+1)) ∧
      Raw B d b D (fun i => position h (z i))
        (fun i => v φ (σ i) i) (fun i => w φ (σ i) i) Q H (rate x (k+1)) := by
  let T := rate x (k+1) / rate x k
  have ht := rate_mono u.large (Nat.le_succ k)
  have hc : 2*((palette e p).card:ℝ) ≤ T :=
    (le_div_iff₀ (rate_pos ..)).mpr (u.period e hp)
  have ht' : 1 ≤ T := (one_le_div (rate_pos ..)).mpr ht
  have he : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ a ∈ palette e p,
      DirectedEdge B d a.2 (v a.1) (w a.1) (fun i => position h (z i)) Q H (rate x k)
      i l r s := by
    intro i l r s he
    obtain ⟨φ,b,hb,hw⟩ := hedge he
    exact ⟨(φ,b),hb,hw⟩
  obtain ⟨⟨φ,b⟩,ha,σ,D,hs,hd,hr⟩ := selectGraph (b := Prod.snd)
    (v := fun a => v a.1) (w := fun a => w a.1) hg
    (one_div_pos.mpr (rate_pos ..)) hU ht' hc hh (rate_pos ..).le ht u.reverse he
  have heq : 1 / rate x k / T = 1 / rate x (k+1) := by
    have hk := rate_pos x k
    have hk' := rate_pos x (k+1)
    unfold T
    field_simp
  rw [heq] at hd
  exact ⟨φ,b,ha,σ,D,hs,hd,hr⟩

end Chowla.Bipartition
end
end

-- Chowla.Bipartition.Projected
/-! # A symmetric graph from the projected edge identities -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Levels Direct MarkedGraph OAI.Erdos3 Real Ladder Bipartition

def projectionIndex (k l : ℕ) := max k ((l+1)*120) + 1

/-- The two additional rate increases are independent of the number
of vertices, the graph density exponent and the prime ranges. -/
structure ProjectionSpace (x : ℝ) (s d k l : ℕ) : Prop where
  room : Bipartition.Room x d (2*s) (projectionIndex k l)
  large : 2 ≤ log (R x)
  rank : (d:ℝ) ≤ log (rate x l)
  step : (s:ℝ) ≤ log (rate x l)
  cost : (log (rate x l)+2)^120 ≤ log (rate x (projectionIndex k l))
  smooth : dilationCost (2*s)*exp ((log (rate x l)+2)^120) ≤ rate x (projectionIndex k l)

variable {s d k l : ℕ} {x : ℝ}

theorem projection_space (s d k : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ x : ℝ in atTop, ProjectionSpace x s d k l := by
  let J := max k ((l+1)*120)
  have hj : 0 < J := lt_of_lt_of_le (by positivity) (le_max_right ..)
  have ht := Real.tendsto_log_atTop.comp (rate_atTop l hl)
  filter_upwards [eventually_room d (2*s) (show 0 < J+1 by omega),
    tendsto_log_R.eventually_ge_atTop 2,ht.eventually_ge_atTop d,ht.eventually_ge_atTop s,
    rate_comp l 120,(rate_atTop J hj).eventually_ge_atTop (dilationCost (2*s))]
    with x hu h₁ h₂ h₃ h₄ h₅
  change (d:ℝ) ≤ log (rate x l) at h₂
  change (s:ℝ) ≤ log (rate x l) at h₃
  have hr : 1 ≤ log (R x) := by linarith
  have hp : 0 ≤ log (rate x l) := (Nat.cast_nonneg _).trans h₂
  have he : (log (rate x l)+2)^120 ≤ log (rate x J) := by
    refine le_trans ?_ (h₄.trans (Real.log_le_log (rate_pos ..)
      (rate_mono hr (le_max_right ..))))
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 120
  refine ⟨hu,h₁,h₂,h₃,he.trans (Real.log_le_log (rate_pos ..)
    (rate_mono hr (Nat.le_succ J))),?_⟩
  have hq := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (rate_pos ..))
  exact (mul_le_mul h₅ hq (exp_pos _).le (rate_pos ..).le).trans
    (by rw [← sq]; exact rate_nat_pow (by simpa using h₁) (by linarith) J)

variable {D : Scene} {G : Geometry s d} {α : Type*} [Fintype α]
    {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G}

theorem ProjectionSpace.combine (h : ProjectionSpace D.x s d k l)
    (F : Subdirect.Frame G.L d)
    (hg : Graph E z f D.U D.X D.h D.Q (1/rate D.x k)) (hU : 0 < D.U.card)
    (hh : 0 < D.h)
    (he : ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
      Projected F D.h (z i) p q (T i) (T n) D.Q (log (rate D.x l))) :
    Symmetric D G z f T E F (projectionCost k l) := by
  let r := log (rate D.x l)
  let J := projectionIndex k l
  let t := rate D.x J
  let vx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    horiz F (if u then φ else .refl) (T i)
  let zx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    vertical F (if u then φ else .refl) (T i)
  have hr : 0 ≤ r := (Nat.cast_nonneg _).trans h.rank
  have h₁ : (r+2)^8 ≤ log t :=
    (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 120)).trans h.cost
  have h₂ : ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
      ∃ φ b, (φ,b) ∈ palette G.model.basis (log t) ∧
        DirectedEdge F.bracket (2*s) b (vx φ) (zx φ) (fun i => position D.h (z i))
          D.Q (100*(D.h:ℝ)) t i n p q := by
    intro i n p q hpq
    obtain ⟨φ,hφ,hψ,b,hb,hb',c,W,⟨e⟩⟩ := he hpq
    have hmem : (φ,b) ∈ palette G.model.basis (log t) :=
      mem_palette.mpr ⟨⟨fun i j => (hφ i j).trans h₁,fun i j => (hψ i j).trans h₁⟩,hb,
        hb'.trans (exp_le_exp.mpr h.cost)⟩
    exact ⟨φ,b,hmem,c,W,⟨widen (h := D.h) (u := z i) (Q := (D.Q:ℝ)) e hh hg.positions.qpos (exp_pos _).le h.smooth⟩⟩
  have hm : rate D.x k ≤ t := rate_mono (by linarith [h.large])
    ((le_max_left _ _).trans (Nat.le_succ _))
  have hg' := graph_mono hg (one_div_le_one_div_of_le (rate_pos _ _) hm)
  obtain ⟨φ,b,hb,σ,E',hs,hg'',hr'⟩ :=
    h.room.select (v := vx) (w := zx) G.model.basis le_rfl hg' hU
      (by positivity : 0 < 100*(D.h:ℝ)) h₂
  obtain ⟨⟨hφ,hψ⟩,hb,hb'⟩ := mem_palette.mp hb
  have hu : t ≤ rate D.x (projectionCost k l) :=
    rate_mono (by linarith [h.large]) (Nat.le_succ J)
  have hl := log_le_log (rate_pos ..) hu
  refine ⟨φ,fun i j => (hφ i j).trans hl,fun i j => (hψ i j).trans hl,b,hb,
    hb'.trans ((exp_log (rate_pos ..)).le.trans hu),σ,E',hs,hg'',?_⟩
  intro i n p q pq
  exact hr' pq

/-- Projection of a single linked edge, before the color is fixed. -/
def LocalProjection (s d : ℕ) : Prop :=
  ∀ {h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ},
  Linked G h u v p q A T (MarkedGraph.width h Q) r →
  ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis r →
  0 < h → 0 < Q → Q ≤ q → 2 ≤ s → (s:ℝ) ≤ r → (d:ℝ) ≤ r →
  Projected F h u p q A T Q r

theorem projected_of_local {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) (hlocal : LocalProjection s d) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (rate D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1/rate D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) := by
  filter_upwards [window,large_x.eventually (projection_space s d k hl)] with D hw h
  intro G α _ E z f T F hF hg he hU
  have hh : 0 < D.h :=
    (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  refine h.combine F hg hU hh ?_
  intro i n p q pq
  exact hlocal (he pq) F hF hh hg.positions.qpos
    (hg.positions.band q (hg.positions.labels pq).2).1 hs h.step h.rank

/-- Subsequent rate enlargements preserve both sides of the comparison. -/
theorem Symmetric.mono {F : Subdirect.Frame G.L d}
    (h : Symmetric D G z f T E F k) (ht : rate D.x k ≤ rate D.x l) :
    Symmetric D G z f T E F l := by
  obtain ⟨φ,h₁,h₂,b,hb,hb',σ,E',hs,hg,hr⟩ := h
  have hl := log_le_log (rate_pos ..) ht
  refine ⟨φ,fun i j => (h₁ i j).trans hl,fun i j => (h₂ i j).trans hl,b,hb,hb'.trans ht,
    σ,E',hs,graph_mono hg (one_div_le_one_div_of_le (rate_pos ..) ht),?_⟩
  intro i n p q he
  obtain ⟨c,W,⟨e⟩⟩ := hr he
  exact ⟨c,W,⟨e.weaken ht⟩⟩

end Chowla.Terminal
end
end

-- Chowla.Bipartition.Final
/-! # The common two-step graph from linked edges -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Terminal
open Levels Direct MarkedGraph Real

theorem localProjection (s d : ℕ) : LocalProjection s d := by
  intro h u v p q G A T Q r he F hF hh hq hp hs hsr hd
  exact he.raw F hF hh hq hp hs hsr hd

theorem eventually_projected {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (rate D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1/rate D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) :=
  projected_of_local s d k l hs hl (localProjection s d)

end Chowla.Terminal
end
end

-- Chowla.PrimeTwist.FrameRates
/-!
# Rates for the two-step projection and the common form

A single increase in the logarithmic complexity exponent covers both
choices of side in the directed cut.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Terminal Chowla.Ladder Chowla.Direct Chowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k l s d : ℕ}
  {G : Geometry s d} {x p q : ℝ}

theorem frame_increase {F : Chowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
    (hF : F.Bounds e p) (hp : 0 ≤ p) (hpq : p ≤ q) : F.Bounds e q := by
  have h (n : ℕ) : (p+2)^n ≤ (q+2)^n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  exact ⟨fun i j => (hF.basis i j).trans (h _), fun i j => (hF.inverse i j).trans (h _),
    fun i j => (hF.horizontal i j).trans (h _), fun i => (hF.scalar i).trans (h _),
    hF.denominator.trans (exp_le_exp.mpr (h _)),
    fun i j => (hF.bracket i j).trans (exp_le_exp.mpr (h _))⟩

theorem nonabelian_step (h : ∃ x y : G.L, ⁅x,y⁆ ≠ 0) : 2 ≤ s := by
  by_contra! hs
  obtain ⟨x,y,hxy⟩ := h
  have hh : ⁅x,y⁆ ∈ Chowla.Subdirect.layer G.L s :=
    LieModule.antitone_lowerCentralSeries ℚ G.L G.L (show s ≤ 1 by omega)
      (Chowla.Subdirect.mem_comm x y)
  rw [Chowla.Subdirect.layer,G.model.filtration.lowerCentralSeries_eq_bot] at hh
  exact hxy hh

theorem links_increase {D : Scene} {z : ι → ℕ} {T : ι → Nil G} {E : Chowla.Lift.Edges ι}
    (h : Links D G z T E l) (hw : 0 < width D.h D.Q)
    (hp : 0 ≤ log (rate D.x l)) (hl : log (rate D.x l) ≤ log (rate D.x k)) :
    Links D G z T E k := by
  have hpow : (log (rate D.x l)+2)^8 ≤ (log (rate D.x k)+2)^8 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  intro i j p q he
  obtain ⟨b,h₁,h₂,h₃,h₄,S,g,hg,hi,hj,φ,hφ,ha,hb⟩ := h he
  exact ⟨b,h₁,h₂,h₃,h₄,S,g,hg.mono _ hw hl,hi,hj,φ,hφ,
    fun i j => (ha i j).trans hpow,fun i j => (hb i j).trans hpow⟩

def obstructionIndex (k : ℕ) := (k+2)*109

structure FrameRates (x : ℝ) (l k : ℕ) : Prop where
  nonneg : 0 ≤ log (rate x l)
  compare : log (rate x l) ≤ log (rate x (k+1))
  height : (log (rate x l) + 2)^101 ≤ log (rate x k)
  inverse : log (rate x k) ≤ log (rate x (k+1))
  form : (log (rate x (k+1)) + 2)^109 ≤ log (rate x (obstructionIndex k))
  cut : 2 * rate x (k+1) ≤ rate x (obstructionIndex k)

theorem eventually_frame_rates (l k : ℕ) (hk : (l+1)*101 ≤ k) :
    ∀ᶠ x : ℝ in atTop, FrameRates x l k := by
  filter_upwards [rate_comp l 101, rate_comp (k+1) 109,
    tendsto_log_R.eventually_ge_atTop 2, R_tendsto.eventually_ge_atTop 1,
    (rate_atTop (k+1) (Nat.succ_pos _)).eventually_ge_atTop 2]
    with x hl hf hx hR ht
  have hx₁ : 1 ≤ log (R x) := by linarith
  have hn (u : ℕ) := log_nonneg (rate_ge_one hR u)
  have hm {u v : ℕ} (huv : u ≤ v) := log_le_log (rate_pos x u) (rate_mono hx₁ huv)
  refine ⟨hn _,hm (by omega),?_,hm (Nat.le_succ _),?_,?_⟩
  · refine le_trans ?_ (hl.trans (hm hk))
    exact pow_le_pow_left₀ (by linarith [hn l]) (by norm_num) _
  · refine le_trans ?_ hf
    exact pow_le_pow_left₀ (by linarith [hn (k+1)]) (by norm_num) _
  · have hs := rate_nat_pow (A := 2) (by simpa using hx) (by linarith) (k+1)
    exact (show 2 * rate x (k+1) ≤ rate x (k+1)^2 by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ht (rate_pos ..).le).trans
      (hs.trans (rate_mono hx₁ (by unfold obstructionIndex; omega)))

theorem FrameRates.bracket (h : FrameRates x l k)
    {F : Chowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
    (hF : F.Bounds e (log (rate x l))) : F.bracket.Bounded (rate x k) := by
  intro i j
  exact (hF.bracket i j).trans ((exp_le_exp.mpr h.height).trans_eq (exp_log (rate_pos ..)))

theorem FrameRates.bound (h : FrameRates x l k) : rate x (k+1) ≤ rate x (obstructionIndex k) :=
  (le_mul_of_one_le_left (rate_pos ..).le (by norm_num : (1:ℝ) ≤ 2)).trans h.cut

theorem cut_choice (S : Finset ι) (σ : ι → Bool) :
    ∃ o : Bool, ∃ V : Finset ι, V ⊆ S ∧ S.card ≤ 2 * V.card ∧ ∀ i ∈ V, σ i = o := by
  let U := S.filter fun i => σ i = true
  let W := S.filter fun i => ¬σ i = true
  have hc : U.card + W.card = S.card := card_filter_add_card_filter_not _
  rcases le_total W.card U.card with h|h
  · exact ⟨true,U,filter_subset ..,by omega,fun _ hi => (mem_filter.mp hi).2⟩
  refine ⟨false,W,filter_subset ..,by omega,?_⟩
  intro i hi
  have h := (mem_filter.mp hi).2
  cases hi' : σ i
  · rfl
  exact (h hi').elim

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ObstructionPull
/-!
# Pulling a common form back to the original rational Lie algebra

The automorphism is fixed on one side of the cut. Selecting a side
containing at least half the successful vertices therefore gives a
single horizontal character for all the original blocks selected.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Terminal Chowla.Ladder Chowla.Direct Chowla.Levels
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct

variable {s d k l : ℕ} {G : Geometry s d}
  {F : Chowla.Subdirect.Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L}

theorem pull_vertex (T : Nil G) (m : Fin F.k → ℤ) {a u h : ℕ} {P : ℕ → ℤ}
    {U : ℝ} (ha : 0 < a) (ha' : (a:ℝ) ≤ U)
    (he : ∀ t : ℝ, |t-u| ≤ 100*(h:ℝ) →
      |(a:ℝ) * (∑ q, (m q : ℝ) * vectorEval (2*s) (horiz F φ T) t q) -
        rightEval (2*s) P t| ≤ U) :
    Chowla.Horizontal.Approx (F.pullAlong m φ) T (2*s) u h U := by
  refine ⟨P,a,ha,ha',?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
  have h₁ : (u:ℝ) ≤ n := by exact_mod_cast hn₁
  have h₂ : (n:ℝ) < u+h := by exact_mod_cast hn₂
  have hd : DegreeLE Chowla.StepDrop.wt (2*s) T.orbit.log :=
    fun i hi => T.orbit.degreeLE i (lt_of_le_of_lt (by omega) hi)
  have h₃ := Chowla.Subdirect.orbitV_eval F φ T.orbit.log hd (n:ℚ)
  rw [Rat.cast_natCast] at h₃
  have ht := he n (by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith)
  unfold horiz at ht
  rw [h₃] at ht
  rw [F.pullAlong_real, NilpotentLieFiltration.polynomialOrbitEval_coord]
  simpa only [Int.cast_natCast] using ht

theorem FrameRates.pull {x : ℝ} (hr : FrameRates x l k)
    (hd : (d:ℝ) ≤ log (rate x l)) (hF : F.Bounds G.model.basis (log (rate x l)))
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j)
      ≤ log (rate x k))
    (m : Fin F.k → ℤ) (hm : ∀ t, |(m t:ℝ)| ≤ rate x (k+1)) (o : Bool) (j : Fin d) :
    rationalLogHeight (F.pullAlong m (if o then φ else .refl) (G.model.basis j))
      ≤ log (rate x (obstructionIndex k)) := by
  have hp := hr.nonneg.trans hr.compare
  have h₀ := frame_increase hF hr.nonneg hr.compare
  have ha : ∀ i j, rationalLogHeight (G.model.basis.repr
      ((if o then φ else .refl) (G.model.basis i)) j) ≤ (log (rate x (k+1))+2)^8 := by
    cases o
    · exact Chowla.Subdirect.refl_bound _ hp
    intro i j
    exact (hφ i j).trans (hr.inverse.trans
      (by linarith [Chowla.Subdirect.poly_ge hp (by decide : 1 ≤ 8)]))
  have hb : ∀ t, |(m t:ℝ)| ≤ exp ((log (rate x (k+1))+2)^106) := by
    intro t
    refine (hm t).trans ?_
    rw [← log_le_iff_le_exp (rate_pos ..)]
    exact le_trans (by linarith : log (rate x (k+1)) ≤ log (rate x (k+1))+2)
      (Chowla.Subdirect.poly_ge hp (by decide))
  exact (F.pullAlong_bound m _ hp (hd.trans hr.compare) h₀ ha le_rfl hb j).trans hr.form

universe u

variable {ι : Type u} [Fintype ι] {D : Scene} {E : Chowla.Lift.Edges ι}
  {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}

theorem obstruction_of_symmetric
    (hr : FrameRates D.x l k) (hd : (d:ℝ) ≤ log (rate D.x l))
    (hF : F.Bounds G.model.basis (log (rate D.x l)))
    (hg : SceneGeometry.{u,0} D F.k (2*s) k)
    (hs : Chowla.Terminal.Symmetric D G z f T E F k) :
    Obstructed D G z T (2*s) (obstructionIndex k) := by
  obtain ⟨φ,hφ,_,b,hb,hb',σ,E',_,hgraph,he⟩ := hs
  obtain ⟨S,a,m,hS,ha,ha',hm,hm',hE⟩ :=
    hg (Fintype.card_fin F.k) hgraph hb hb' (hr.bracket hF) he
  obtain ⟨o,V,hV,hcard,hside⟩ := cut_choice S σ
  let ψ : G.L ≃ₗ⁅ℚ⁆ G.L := if o then φ else .refl
  refine ⟨F.pullAlong m ψ,F.pullAlong_ne m ψ hm,F.pullAlong_horizontal m ψ,
    hr.pull hd hF hφ m hm' o,V,?_,?_⟩
  · have h₁ : (S.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hcard
    refine hS.trans ((mul_le_mul_of_nonneg_left h₁ (rate_pos ..).le).trans ?_)
    rw [← mul_assoc, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right hr.cut (Nat.cast_nonneg _)
  · intro i hi
    obtain ⟨P,hP⟩ := hE i (hV hi)
    rw [hside i hi] at hP
    exact (pull_vertex (φ := ψ) (T i) m ha ha' hP).mono hr.bound

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LinksObstruction
/-!
# Horizontal obstruction from a graph of linked orbits

The input comparison complexity and the density of the input graph
have independent exponents. The output is simultaneous on the original
vertex type and has degree at most twice the original step.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Terminal Chowla.Direct Chowla.MarkedGraph Chowla.Ladder Chowla.Levels
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct

universe u

variable {a b B C : ℝ} {j : ℕ}

def LinksObstruction (s d k l : ℕ) (D : Scene) : Prop :=
  ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
    {E : Chowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
    (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (rate D.x l)) →
    Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) → Links D G z T E l →
    Obstructed D G z T (2*s) (obstructionIndex (projectionCost k (l+1)))

theorem eventually_links_obstructed_of (hb : 1000000 ≤ b) (s d k l : ℕ)
    (hp : LocalProjection s d) (hf : ∀ r ≤ d, Frequent.{u,0} r (2*s)) :
    ∀ᶠ D in scenes a b B C j, LinksObstruction.{u} s d k l D := by
  have hb' : 0 < b := by linarith
  by_cases hs : 2 ≤ s
  · let n := projectionCost k (l+1)
    have hn : (l+1+1)*101 ≤ n := by unfold n projectionCost; omega
    have hn' : 1 ≤ n := by omega
    filter_upwards [projected_of_local.{u} s d k (l+1) hs (by omega) hp,
      eventually_scene_geometries hb d (2*s) n hn' hf,
      large_x.eventually (eventually_frame_rates (l+1) n hn), scene_scale,
      rate_pow_card hb' 1 1, log_rad_tendsto.eventually_ge_atTop 1,
      rad_tendsto.eventually_ge_atTop 1] with D hproj hg hr hscale hN hlog hR
    intro G ι _ E z f T hna hgeom graph links
    have hmono := log_le_log (rate_pos ..) (rate_mono hlog (Nat.le_succ l))
    have hgeom' := GeometryComplexityLE.mono G.model hgeom hmono
    have hwidth : 0 < width D.h D.Q := zero_lt_one.trans_le hscale.wide
    have hlinks := links_increase links hwidth (log_nonneg (rate_ge_one hR _)) hmono
    have hu : 0 < D.U.card := Nat.cast_pos.mp ((pow_pos (rate_pos ..) _).trans_le hN)
    obtain ⟨F,hF⟩ := Chowla.Subdirect.two_step G.model.filtration.lowerCentralSeries_eq_bot
      hna hr.nonneg hgeom'.1 hgeom'.2.2.1
    have hsym := hproj F hF graph hlinks hu
    exact obstruction_of_symmetric hr hgeom'.1 hF (hg F.k F.hk.le) hsym
  filter_upwards [] with D
  intro G ι _ E z f T hna
  exact (hs (nonabelian_step hna)).elim

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SceneObstruction
/-!
# The nonabelian horizontal obstruction

The bound on the degree and the rate exponent are independent of the
scene, the graph, the two-step coordinates and the nilmanifold.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum
open Chowla.Terminal Chowla.Direct Chowla.MarkedGraph Chowla.Levels
open OAI.Erdos3 Real ErdosGRH
open scoped TensorProduct

universe u

variable {a b B C : ℝ} {j : ℕ}

/-- A common horizontal obstruction on an arbitrary finite vertex type.
Each selected vertex admits a rational approximating polynomial. -/
theorem eventually_links_obstructed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (s d k l : ℕ) :
    ∃ A k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
        {E : Chowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
        (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (rate D.x l)) →
        Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) → Links D G z T E l →
        Obstructed D G z T A k' := by
  refine ⟨2*s,obstructionIndex (projectionCost k (l+1)),?_⟩
  exact eventually_links_obstructed_of.{u} hb s d k l (localProjection s d)
    (fun r _ => eventually_frequent.{u,0} hGRH r (2*s)
      (Chowla.Lift.Poly.normalization.{u,0} hGRH r (2*s) _))

/-- The two-step projection input to terminal dimension reduction. -/
theorem projection (hGRH : DirichletLNonvanishingRightOfHalf) (hb : 1000000 ≤ b)
    (s d : ℕ) : Chowla.Terminal.Projection (scenes a b B C j) s d :=
  fun k l _ _ => eventually_links_obstructed.{0} hGRH hb s d k l

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Abelian.Leading
/-! # Inverse Weyl for the leading term against a periodic weight

Choosing one residue leaves an unweighted progression. Its step raises
the denominator by at most a fixed power of the original period.
-/

noncomputable section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k d : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

def phaseSum (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ range N, ψ n * ePhase (P.eval n)

/-- Only the inverse bias and the period enter the power saving. -/
structure Bias (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) (B : ℝ) : Prop where
  unit : ∀ n, ‖ψ n‖ ≤ 1
  period : ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B ∧ Function.Periodic ψ d
  large : (N:ℝ) ≤ B * ‖phaseSum P ψ N‖

lemma phaseSum_le (h : ∀ n, ‖ψ n‖ ≤ 1) (P : ℝ[X]) (N : ℕ) : ‖phaseSum P ψ N‖ ≤ N :=
  norm_unit_sum (f := fun n => ψ n * ePhase (P.eval n))
    (fun i => by rw [norm_mul,norm_ePhase,mul_one]; exact h i) N

lemma progression_sum (P : ℝ[X]) (a d L : ℕ) :
    polynomialExponentialSum (P.comp (C (d:ℝ) * X + C (a:ℝ))) L =
      ∑ j ∈ range L, ePhase (P.eval (↑(a+d*j:ℕ))) := by
  unfold polynomialExponentialSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_range.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro _ _ _ _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,Int.cast_natCast,Nat.cast_add,
      Nat.cast_mul,add_comm (a:ℝ),ePhase]

lemma constant_le_pow (hB : 2 ≤ B) (C : ℕ) : (C:ℝ) ≤ B^C :=
  (show (C:ℝ) ≤ 2^C by exact_mod_cast (@Nat.lt_two_pow_self C).le).trans
    (pow_le_pow_left₀ (by norm_num) hB C)

private lemma lead_plain (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (B : ℝ) (L : ℕ) (P : ℝ[X]), 2 ≤ B → B^A ≤ L →
      P.natDegree ≤ k+1 → (L:ℝ) ≤ B^2 * ‖polynomialExponentialSum P L‖ →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(L:ℝ)^(k+1)) := by
  obtain ⟨C,r,hC,hr,hw⟩ := polynomial_weyl_inverse_power_bound k
  refine ⟨C+2*r,by omega,?_⟩
  intro B L P hB hL hp hs
  have hb : 0 < B := by linarith
  have hδ : 0 < (B^2)⁻¹ := by positivity
  have hδ₁ : (B^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hl : 0 < L := Nat.cast_pos.mp ((by positivity : 0 < B^(C+2*r)).trans_le hL)
  have hm : (C:ℝ) / ((B^2)⁻¹)^r ≤ B^(C+2*r) := by
    rw [inv_pow,div_inv_eq_mul,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (constant_le_pow hB C) (by positivity)
  have h₁ : (C:ℝ) ≤ ((B^2)⁻¹)^r * L := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hm.trans hL)
  have h₂ : (B^2)⁻¹ * L ≤ ‖polynomialExponentialSum P L‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀' (by positivity)).mpr hs
  obtain ⟨q,hq,hq',a,ha⟩ := hw P L _ hp hl hδ hδ₁ h₁ h₂
  refine ⟨q,hq,hq'.trans hm,a,ha.trans ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

lemma leading (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k+1 → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(N:ℝ)^(k+1)) := by
  obtain ⟨A,hA,hw⟩ := lead_plain k
  refine ⟨A+2*(k+1),by omega,?_⟩
  intro B N P ψ hB hN hp hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨d,hd,hdB,hper⟩ := hs.period
  obtain ⟨a,_,L,_,hL,hg⟩ := large_class hd hdB hper hs.unit
    (fun n => (norm_ePhase (P.eval n)).le) hs.large
  have hm : B^A ≤ L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < B^2)
    rw [← pow_add]
    exact (pow_le_pow_right₀ hb' (by omega : 2+A ≤ A+2*(k+1))).trans (hN.trans hL)
  rw [← progression_sum] at hg
  obtain ⟨q,hq,hqB,v,hv⟩ := hw B L _ hB hm (degree_affine hp _ _) hg
  rw [affine_comp_top_coeff P hp _ _ (by positivity)] at hv
  refine ⟨q*d^(k+1),by positivity,?_,v,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_add B A (2*(k+1))]
    exact mul_le_mul hqB ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdB _).trans
      (pow_le_pow_right₀ hb' (by omega))) (by positivity) (by positivity)
  · rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm, mul_assoc]
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^(A+2*(k+1))).trans_le hN
    have hl : 0 < (L:ℝ) := (by positivity : 0 < B^A).trans_le hm
    refine hv.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B^A * (B^2*L)^(k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hL _) (by positivity)
      _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]

end Chowla.Abelian
end
end

-- Chowla.Abelian.Weyl
/-! # Removing a leading monomial

The rational part goes into the periodic multiplier. The remaining
small coefficient gives bounded variation, so an initial segment retains the
correlation. All lower coefficients stay in the same coordinates.
-/

noncomputable section
noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k A q : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

lemma erase_degree (hp : P.natDegree ≤ k+1) : Polynomial.natDegree (P.erase (k+1)) ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = k+1
  · simp [he]
  rw [erase_ne _ he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma descent_cost (hB : 2 ≤ B) (A : ℕ) :
    B * (1+8*B^A) ≤ B^(A+5) := by
  have hb : 1 ≤ B := by linarith
  have hc : 16 ≤ B^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 4
    norm_num at hh
    exact hh
  calc
    _ ≤ B * (16*B^A) := mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ hb (n := A)])
      (zero_le_one.trans hb)
    _ ≤ B * (B^4*B^A) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity)) (zero_le_one.trans hb)
    _ = _ := by rw [pow_add]; ring

set_option maxHeartbeats 550000 in
lemma descent (hB : 2 ≤ B) (hN : 0 < (N:ℝ)) (hs : Bias P ψ N B)
    (hq : 0 < q) (hqB : (q:ℝ) ≤ B^A)
    (htop : Near ((q:ℝ)*P.coeff k) (B^A/(N:ℝ)^k)) :
    ∃ m ≤ N, ∃ φ : ℕ → ℂ, (N:ℝ) ≤ B^(A+5)*m ∧
      Bias (P.erase k) φ m (B^(A+5)) := by
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨a,ha⟩ := htop
  let γ := P.coeff k - (a:ℝ)/q
  have hγ : |γ| * (N:ℝ)^k ≤ B^A := by
    have he : (q:ℝ) * γ = (q:ℝ)*P.coeff k - a := by
      unfold γ
      field_simp
    have h₁ := (le_div_iff₀ (by positivity : 0 < (N:ℝ)^k)).mp ha
    rw [← he,abs_mul,abs_of_pos hqp,mul_assoc] at h₁
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans h₁
  let φ (n : ℕ) := ψ n * ePhase ((a:ℝ)/q * (n:ℝ)^k)
  have hu (n : ℕ) : ‖φ n‖ ≤ 1 := by
    unfold φ
    rw [norm_mul,norm_ePhase,mul_one]
    exact hs.unit n
  have hper : ∃ e : ℕ, 0 < e ∧ (e:ℝ) ≤ B^(A+5) ∧ Function.Periodic φ e := by
    obtain ⟨d,hd,hdB,hper⟩ := hs.period
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_succ B A).symm.trans_le (pow_le_pow_right₀ hb' (by omega)))
    · exact (periodic_multiple hper (dvd_mul_left d q)).mul
        (periodic_multiple (periodic_monomial a k hq) (dvd_mul_right q d))
  let v (n : ℕ) := ePhase (γ*(n:ℝ)^k)
  let u (n : ℕ) := φ n * ePhase (Polynomial.eval (n:ℝ) (P.erase k))
  have heq : phaseSum P ψ N = ∑ n ∈ range N, v n * u n := by
    refine sum_congr rfl fun n _ => ?_
    have hpoly := congrArg (fun R : ℝ[X] => R.eval (n:ℝ)) (monomial_add_erase P k)
    simp only [eval_add,eval_monomial] at hpoly
    have he : P.eval (n:ℝ) = γ*(n:ℝ)^k + (a:ℝ)/q * (n:ℝ)^k + Polynomial.eval (n:ℝ) (P.erase k) := by
      unfold γ
      linarith
    simp only [he,v,u,φ,phase_add]
    ring
  have hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ 8 * B^A := by
    refine (variation_monomial γ k N).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hγ (by norm_num)
  obtain ⟨m,hm,hcomp⟩ := prefix_of_variation u v N (fun _ => (norm_ePhase _).le) hV
  rw [← heq] at hcomp
  have hl : (N:ℝ) ≤ B^(A+5) * ‖phaseSum (P.erase k) φ m‖ := by
    refine hs.large.trans ((mul_le_mul_of_nonneg_left hcomp hb.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (descent_cost hB A) (norm_nonneg _)
  exact ⟨m,hm,φ,hl.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ m) (by positivity)),
    hu,hper,(Nat.cast_le.mpr hm).trans hl⟩

lemma rescale {B M N x : ℝ} {a b i K q r d : ℕ}
    (hB : 1 ≤ B) (hM : 0 < M) (hN : 0 < N) (hMN : N ≤ B^r * M)
    (hd : (d:ℝ) ≤ B^b) (hK : b+a+r*i ≤ K)
    (he : Near ((q:ℝ)*x) (B^a/M^i)) :
    Near (((d*q:ℕ):ℝ)*x) (B^K/N^i) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  rw [Nat.cast_mul,mul_assoc]
  refine (he.nat_mul d).mono ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B^b * B^a * (B^r*M)^i := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (by positivity))
      (pow_le_pow_left₀ hN.le hMN _) (by positivity) (by positivity)
    _ = B^(b+a+r*i) * M^i := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hK) (by positivity)

/-- A power bound depending on the degree alone. -/
theorem inverse_weyl (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ ∀ i : ℕ, 0 < i → i ≤ k →
        Near ((q:ℝ)*P.coeff i) (B^A/(N:ℝ)^i) := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro B N P ψ hB _ _ _
    exact ⟨1,by decide,by simp; linarith,fun _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨S,hS,hw⟩ := ih
    obtain ⟨A,hA,h₁⟩ := leading k
    let r := A+5
    let K := A+r*S+r*(k+1)
    have h₁K : A+r*S ≤ K := Nat.le_add_right _ _
    have h₂K : r+r*S ≤ K := by
      have h := Nat.le_mul_of_pos_right r (by omega : 0 < k+1)
      unfold K
      omega
    refine ⟨K,by omega,?_⟩
    intro B N P ψ hB hN hp hs
    have hB' : 1 ≤ B := by linarith
    have hb : 0 < B := by linarith
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^K).trans_le hN
    obtain ⟨q,hq,hqB,hqtop⟩ := h₁ hB
      ((pow_le_pow_right₀ hB' (by omega : A ≤ K)).trans hN) hp hs
    obtain ⟨m,_,φ,hm,hs'⟩ := descent hB hn hs hq hqB hqtop
    have hB₂ : 2 ≤ B^r := hB.trans (le_self_pow₀ hB' (by unfold r;omega))
    have hms : (B^r)^S ≤ m := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < B^r)
      rw [← pow_mul,← pow_add]
      exact (pow_le_pow_right₀ hB' h₂K).trans (hN.trans hm)
    have hm' : 0 < (m:ℝ) := (by positivity : 0 < (B^r)^S).trans_le hms
    obtain ⟨d,hd,hdB,hdall⟩ := hw hB₂ hms (erase_degree hp) hs'
    rw [← pow_mul] at hdB
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_add B A (r*S)).symm.trans_le (pow_le_pow_right₀ hB' h₁K))
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl | hlt
      · rw [Nat.mul_comm q d]
        exact rescale (r := 0) hB' hn hn (by simp) hdB (by omega) hqtop
      · have he := hdall i hi (by omega)
        rw [erase_ne _ hlt.ne,← pow_mul] at he
        exact rescale (r := r) hB' hm' hn hm hqB
          (Nat.add_le_add_left (Nat.mul_le_mul_left r hi') _) he

end Chowla.Abelian
end
end

-- Chowla.Abelian.Edge
/-! # Writing one overlap on its actual cofactor interval

The same integral center works in both orientations. It lies in the
support interval of each dilated test, even if the multiplier happens
to vanish at that center.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Chowla.Abelian
open Sieve (ePhase ePhase_sub)
open MarkedGraph (width overlap pair position)

variable {ι : Type*} {k h M p q : ℕ} {P : ι → ℝ[X]} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {i j : ι} {B Q : ℝ}

lemma pair_interval (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (M p q : ℕ) :
    ∃ l r : ℕ, l ≤ r ∧
      (∀ n ∈ Ico l r, z i ≤ q*n ∧ q*n < z i+h ∧ z j ≤ p*n ∧ p*n < z j+h) ∧
      ∃ ψ : ℕ → ℂ, (∀ n, ‖ψ n‖ ≤ 1) ∧
        (∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B^2 ∧ Function.Periodic ψ d) ∧
        overlap M (f i) (f j) p q =
          phaseSum (taylor (l:ℝ) (Lift.Poly.edge P i j p q)) ψ (r-l) := by
  obtain ⟨u,v,d,hu,_,hv,hd,hdB,ψ,hper,hunit,he⟩ := hf.data
  obtain ⟨u',v',d',hu',_,hv',hd',hdB',φ,hper',hunit',he'⟩ := hg.data
  let F (n : ℕ) := q*n ∈ Ico u v ∧ p*n ∈ Ico u' v'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F,mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨l,r,hl,_,hr⟩ := clip M F hc
  refine ⟨l,r,hl,?_,fun n => ψ (q*(l+n)) * conj (φ (p*(l+n))),?_,
    ⟨d*d',Nat.mul_pos hd hd',?_,?_⟩,?_⟩
  · intro n hn
    have hs := ((hr n).mp hn).2
    simp only [F,mem_Ico] at hs
    omega
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul hdB hdB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hdB)
  · have h₁ : Function.Periodic (fun n => ψ (q*(l+n))) (d*d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper (q*l) q) (dvd_mul_right d d')
    have h₂ : Function.Periodic (fun n => φ (p*(l+n))) (d*d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper' (p*l) p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · have hsub : Ico l r ⊆ range M := fun n hn => mem_range.mpr ((hr n).mp hn).1
    have hcut : overlap M (f i) (f j) p q = ∑ n ∈ Ico l r, pair (f i) (f j) p q n := by
      symm
      refine sum_subset hsub fun n hn hh => ?_
      have hnot : ¬ F n := fun hfn => hh ((hr n).mpr ⟨mem_range.mp hn,hfn⟩)
      rw [pair,he,he']
      by_cases hn' : q*n ∈ Ico u v
      · have h₁ : p*n ∉ Ico u' v' := fun ha => hnot ⟨hn',ha⟩
        rw [ite_eq_right h₁,map_zero,mul_zero]
      · rw [ite_eq_right hn',zero_mul]
    rw [hcut,sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn => ?_
    have hu₁ : l+n ∈ Ico l r := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hn;omega⟩
    obtain ⟨h₁,h₂⟩ := ((hr _).mp hu₁).2
    rw [pair,he,he',ite_eq_left h₁,ite_eq_left h₂]
    simp only [Lift.Poly.edge,taylor_eval,eval_sub,eval_comp,eval_mul,eval_C,eval_X,
      ePhase_sub,Nat.cast_add,Nat.cast_mul,map_mul,starRingEnd_apply,add_comm (l:ℝ)]
    ring

lemma center_near {u n : ℕ} (hh : 0 < (h:ℝ)) (hQ : 0 < Q) (hq : Q ≤ q)
    (hl : u ≤ q*n) (hr : q*n < u+h) :
    |(n:ℝ) - (100*h:ℝ)*position h u/q| ≤ (100*h:ℝ)/Q := by
  have hq' := hQ.trans_le hq
  have he : (100*h:ℝ)*position h u = u := by unfold position; field_simp
  have h₁ : (u:ℝ) ≤ q*(n:ℝ) := by exact_mod_cast hl
  have h₂ : q*(n:ℝ) < (u:ℝ)+h := by exact_mod_cast hr
  rw [he,← mul_div_cancel_left₀ (n:ℝ) hq'.ne',← sub_div,abs_div,abs_of_pos hq']
  exact div_le_div₀ (by positivity) (abs_le.mpr (by constructor <;> linarith)) hQ hq

lemma length_le {u l r : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hl : l < r)
    (hs : ∀ n ∈ Ico l r, u ≤ q*n ∧ q*n < u+h) :
    (↑(r-l:ℕ):ℝ) ≤ 2 * width h Q := by
  have h₁ := (hs l (mem_Ico.mpr ⟨le_rfl,hl⟩)).1
  have h₂ := (hs (r-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  have h₃ : q*((r-1)-l) ≤ h := by rw [Nat.mul_sub];omega
  have h₄ : (↑((r-1)-l:ℕ):ℝ) ≤ width h Q := by
    rw [width,le_div_iff₀ hQ,mul_comm]
    exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast h₃)
  rw [show r-l = ((r-1)-l)+1 by omega,Nat.cast_add,Nat.cast_one]
  linarith

lemma degree_edge (hp : (P i).natDegree ≤ k) (hr : (P j).natDegree ≤ k)
    (p q : ℕ) (x : ℝ) :
    (taylor x (Lift.Poly.edge P i j p q)).natDegree ≤ k := by
  rw [natDegree_taylor,Lift.Poly.edge]
  exact (natDegree_sub_le _ _).trans (max_le (by simpa using degree_affine hp q 0)
    (by simpa using degree_affine hr p 0))

/-- The origin returned here is integral. In particular the irrational
parts of the Taylor coefficients can use one denominator independent
of the distance from the origin of the original polynomial. -/
theorem pair_bias (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (hB : 2 ≤ B)
    (hh : 0 < (h:ℝ)) (hQ : 0 < Q) (hp : Q ≤ p) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hs : width h Q ≤ B * ‖overlap M (f i) (f j) p q‖) :
    ∃ (m : ℤ) (N : ℕ) (ψ : ℕ → ℂ),
      |(m:ℝ)-(100*h:ℝ)*position h (z i)/q| ≤ (100*h:ℝ)/Q ∧
      |(m:ℝ)-(100*h:ℝ)*position h (z j)/p| ≤ (100*h:ℝ)/Q ∧
      width h Q ≤ B*N ∧
      Bias (taylor (m:ℝ) (Lift.Poly.edge P i j p q)) ψ N (B^2) := by
  obtain ⟨l,r,hl,hh',ψ,hu,hper,he⟩ := pair_interval (z := z) (P := P) (f := f) hf hg M p q
  rw [he] at hs
  have hb : 0 < B := by linarith
  have hn := hs.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ _) hb.le)
  have hl' : l < r := by
    by_contra! hn'
    rw [Nat.sub_eq_zero_of_le hn', Nat.cast_zero, mul_zero] at hn
    linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh' l (mem_Ico.mpr ⟨le_rfl,hl'⟩)
  refine ⟨l,r-l,ψ,?_,?_,hn,hu,hper,?_⟩
  · rw [Int.cast_natCast]
    exact center_near hh hQ hq h₁ h₂
  · rw [Int.cast_natCast]
    exact center_near hh hQ hp h₃ h₄
  · rw [Int.cast_natCast,sq,mul_assoc]
    have hlen := length_le hQ hq hw hl' (u := z i)
      (fun n hn => ⟨(hh' n hn).1,(hh' n hn).2.1⟩)
    exact hlen.trans (mul_le_mul hB hs (zero_le_one.trans hw) hb.le)

end Chowla.Abelian

end

/-! # A common origin and denominator for the coefficients on one edge -/

noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open MarkedGraph (width overlap position)
open Lift (Near)

variable {α : Type*} {k h M p q b : ℕ} {P : α → ℝ[X]} {z : α → ℕ}
  {f : α → ℕ → ℂ} {i j : α} {B Q L : ℝ}

/-- A symmetric form of the coefficient condition. -/
def Edge (k h b : ℕ) (Q L : ℝ) (P : α → ℝ[X]) (z : α → ℕ)
    (i j : α) (p q : ℕ) : Prop :=
  ∃ m : ℤ, |(m:ℝ)-(100*h:ℝ)*position h (z i)/q| ≤ (100*h:ℝ)/Q ∧
    |(m:ℝ)-(100*h:ℝ)*position h (z j)/p| ≤ (100*h:ℝ)/Q ∧
    ∀ s : ℕ, 0 < s → s ≤ k →
      Near ((b:ℝ)*(taylor (m:ℝ) (Lift.Poly.edge P i j p q)).coeff s)
        (L*(Q/(100*h))^s)

lemma Edge.symm (e : Edge k h b Q L P z i j p q) :
    Edge k h b Q L P z j i q p := by
  obtain ⟨m,h₁,h₂,hc⟩ := e
  refine ⟨m,h₂,h₁,fun s hs hs' => ?_⟩
  have he : Lift.Poly.edge P j i q p = -Lift.Poly.edge P i j p q := by
    rw [Lift.Poly.edge,Lift.Poly.edge,neg_sub]
  rw [he,map_neg,coeff_neg,mul_neg]
  exact (hc s hs hs').neg

/-- There is a single cost exponent for both the denominator and all
the coefficient errors, independent of the endpoint and the labels. -/
theorem edge_estimate (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} {h M p q : ℕ} {B Q : ℝ}
      {P : α → ℝ[X]} {z : α → ℕ} {f : α → ℕ → ℂ} {i j : α},
      Test k h (z i) B (P i) (f i) → Test k h (z j) B (P j) (f j) →
      2 ≤ B → 0 < (h:ℝ) → 0 < Q → Q ≤ p → Q ≤ q → B^K ≤ width h Q →
      width h Q ≤ B * ‖overlap M (f i) (f j) p q‖ →
      ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧ Edge k h b Q (B^K) P z i j p q := by
  obtain ⟨A,hA,hw⟩ := inverse_weyl k
  let K := 2*A+8*k+1
  have hK : 2*A + 1 ≤ K := by unfold K;omega
  refine ⟨K,by omega,?_⟩
  intro α h M p q B Q P z f i j hf hg hB hh hQ hp hq hsize hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨m,N,ψ,h₁,h₂,hN,hbias⟩ := pair_bias (P := P) (z := z) (f := f)
    hf hg hB hh hQ hp hq ((one_le_pow₀ hb').trans hsize) hs
  have hl : (B^2)^A ≤ N := by
    apply le_of_mul_le_mul_left _ hb
    rw [← pow_mul,← pow_succ']
    exact (pow_le_pow_right₀ hb' hK).trans (hsize.trans hN)
  have hn : 0 < (N:ℝ) := (by positivity : 0 < (B^2)^A).trans_le hl
  obtain ⟨b,hb₁,hb₂,hc⟩ := hw (hB.trans (le_self_pow₀ hb' (by decide : 2 ≠ 0)))
    hl (degree_edge (P := P) hf.degree hg.degree _ _ _) hbias
  rw [← pow_mul] at hb₂
  refine ⟨b,hb₁,hb₂.trans (pow_le_pow_right₀ hb' (by omega)),m,h₁,h₂,?_⟩
  intro s hs hs'
  have he := hc s hs hs'
  rw [← pow_mul] at he
  have hc₁ : 100 ≤ B^7 :=
    le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hB _)
  have hc₂ : 100 * (h:ℝ) / Q ≤ B^8 * N := by
    rw [mul_div_assoc,show B^8 = B^7 * B from pow_succ _ _,mul_assoc]
    exact mul_le_mul hc₁ hN (by positivity) (by positivity)
  have hsK : 0+2*A+8*s ≤ K := by unfold K;omega
  have ht := rescale hb' hn (by positivity) hc₂ (d := 1) (b := 0)
    (by simp) hsK he
  rw [one_mul,div_eq_mul_inv,← inv_pow,inv_div] at ht
  exact ht

end Chowla.Abelian
end
end

-- Chowla.Abelian.Selection
/-! # Retaining a common denominator on a balanced family of edges

Each label pair can have more than one certificate. Counting a cover
permits a symmetric choice of subgraph without any tie-breaking rule.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Chowla.Abelian
open Lift

variable {α : Type*} [Fintype α] {E : Edges α} {D : ℝ}

theorem exists_dense_part (hs : Balanced E) (hd : 1 ≤ D)
    (G : ℕ → α → α → ℕ → ℕ → Prop)
    (hflip : ∀ ⦃b i j p q⦄, G b i j p q → G b j i q p)
    (hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ D ∧ G b i j p q) :
    ∃ (b : ℕ) (F : Edges α), 0 < b ∧ (b:ℝ) ≤ D ∧ F ≤ E ∧ Balanced F ∧
      (∀ ⦃i j p q⦄, (p,q) ∈ F i j → G b i j p q) ∧
      countEdges E univ univ ≤ D * countEdges F univ univ := by
  let S := Icc 1 ⌊D⌋₊
  let F (b : ℕ) : Edges α := fun i j => (E i j).filter fun t => G b i j t.1 t.2
  have hn : S.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hd)⟩⟩
  have hu : (S.card:ℝ) ≤ D := by
    simpa [S] using Nat.floor_le (zero_le_one.trans hd)
  have hcard (i j : α) : (E i j).card ≤ ∑ b ∈ S, (F b i j).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := fun b => F b i j))
    rintro ⟨p,q⟩ he
    obtain ⟨b,hb,hb',hg⟩ := hc he
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb,Nat.le_floor hb'⟩,mem_filter.mpr ⟨he,hg⟩⟩
  have hsum : countEdges E univ univ ≤ ∑ b ∈ S, countEdges (F b) univ univ := by
    unfold countEdges
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [sum_comm (s := S)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := S)]
    exact sum_le_sum fun j _ => hcard i j
  obtain ⟨b,hb,hm⟩ := exists_max_image S (fun b => countEdges (F b) univ univ) hn
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  refine ⟨b,F b,hb₁,(Nat.cast_le.mpr hb₂).trans (Nat.floor_le (zero_le_one.trans hd)),
    fun _ _ => filter_subset ..,?_,fun _ _ _ _ h => (mem_filter.mp h).2,?_⟩
  · intro i j p q he
    obtain ⟨ht,hg⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs ht,hflip hg⟩
  calc
    _ ≤ ∑ _t ∈ S, countEdges (F b) univ univ :=
      hsum.trans (sum_le_sum fun t ht => hm t ht)
    _ = (S.card:ℝ) * countEdges (F b) univ univ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

lemma keep_density {K : ℕ} {Q Y B : ℝ} {x : α → ℝ} {U : Finset ℕ}
    {F : Edges α} (hs : Positions E x U Y Q) (hB : 2 ≤ B)
    (hd : (1/B)*Y*(U.card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : countEdges E univ univ ≤ B^K * countEdges F univ univ) :
    (1/B^(K+2)) * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ := by
  have hb : 0 < B := by linarith
  have hcard : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hs.card_bound univ
  have hc : (Fintype.card α:ℝ) ≤ B*Y := hcard.trans (mul_le_mul_of_nonneg_right hB hs.ypos.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^K)
  calc
    _ ≤ B^K * (1/B^(K+2) * (B*Y) * (U.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)) (by positivity)
    _ = 1/B*Y*(U.card:ℝ)^2 := by rw [pow_add];field_simp
    _ ≤ _ := hd.trans hf

/-- The graph hypotheses consumed by the polynomial comparison theorem.
The same quantity R bounds the denominator and the approximation error,
and gives an inverse density bound. -/
def Certified (P : α → ℝ[X]) (k h : ℕ) (z : α → ℕ) (U : Finset ℕ)
    (Y Q R : ℝ) : Prop :=
  ∃ (F : Edges α) (b : ℕ),
    Positions F (fun i => MarkedGraph.position h (z i)) U Y Q ∧ Balanced F ∧
    1/R * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ ∧
    0 < b ∧ (b:ℝ) ≤ R ∧
    Poly.Compatible F (fun i => MarkedGraph.position h (z i)) P k b Q (100*h) R

/-- The power loss is uniform over all label sets and vertex systems. -/
theorem common (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} [Fintype α] {X h : ℕ}
      {Q B : ℝ} {U : Finset ℕ} {E : Edges α} {P : α → ℝ[X]}
      {z : α → ℕ} {f : α → ℕ → ℂ},
      MarkedGraph.Scale X h Q → 2 ≤ B → B^K ≤ MarkedGraph.width h Q →
      MarkedGraph.Graph E z f U X h Q (1/B) →
      (∀ i, Test k h (z i) B (P i) (f i)) →
      Certified P k h z U (MarkedGraph.height X h) Q (B^K) := by
  obtain ⟨K,hK,he⟩ := edge_estimate k
  refine ⟨K+2,by omega,?_⟩
  intro α _ X h Q B U E P z f a hB hR g ht
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hw : B^K ≤ B^(K+2) := pow_le_pow_right₀ hb' (by omega)
  let G := fun b => Edge k h b Q (B^K) P z
  have hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧
      G b i j p q := by
    intro i j p q hij
    obtain ⟨hp,hq⟩ := g.positions.labels hij
    have hl := g.large hij
    rw [one_div,← div_eq_inv_mul,div_le_iff₀' hb] at hl
    exact he (P := P) (z := z) (f := f) (ht i) (ht j) hB a.hpos a.qpos
      (g.positions.band p hp).1 (g.positions.band q hq).1 (hw.trans hR) hl
  obtain ⟨b,F,hb₁,hb₂,hF,hbal,hgood,hd⟩ :=
    exists_dense_part g.balanced (one_le_pow₀ hb') G (fun _ _ _ _ _ e => Edge.symm e) hc
  refine ⟨F,b,g.positions.sub hF,hbal,keep_density g.positions hB g.dense hd,
    hb₁,hb₂.trans hw,?_⟩
  intro i j p q hij
  obtain ⟨m,hm,_,hall⟩ := hgood hij
  exact ⟨m,hm,fun s hs hs' => (hall s hs hs').mono
    (mul_le_mul_of_nonneg_right hw (by have := a.qpos; positivity))⟩

end Chowla.Abelian
end
end

-- Chowla.Abelian.Assembly
/-! # Combining the scalar graph comparison with the twist estimate

The order used for the eventual estimates is fixed before the scene is
chosen. The graph and the whole collection of tests can then depend on
that scene.
-/

noncomputable section
noncomputable section
open Filter Finset
open scoped Classical

namespace Chowla.Terminal

open Lift.Poly (LipschitzTheorem)

variable {a b B C : ℝ}

/-- The terminal obstruction for a polynomial phase on every retained
block, assuming the comparison theorem for the increased degree. -/
theorem abelian_of_comparison
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k : ℕ) (hcomp : LipschitzTheorem.{0} (d+1) 1) :
    ∀ᶠ D in scenes a b B C j, ¬ D.Many (rate D.x k)
      (fun u f => ∃ P, Abelian.Test d D.h u (rate D.x k) P f) := by
  obtain ⟨A,L,t,hA,ht,hcomp⟩ := hcomp
  obtain ⟨K,_,hselect⟩ := Abelian.common.{0} (d+1)
  let r := k+1+2
  let s := max (r+1) (d+1+2)
  have hb' : 0 < b := by linarith
  have hroom := Abelian.room_eventually (a := a) (B := B) (C := C) (j := j)
    hb' ht hA (by unfold r; omega : 0 < r) (d+1) K L
  filter_upwards [hroom,abelian_graph ha hb hB hC j (d+1) (k+1) r (by omega) (by omega),
    log_rad_tendsto.eventually_ge_atTop 1,logY_power_Q 1000000 (by simpa using hb),
    Q_power 3,(Y_tendsto hb').eventually hcomp,
    archimedean hGRH ha (by linarith : 100 ≤ b) s] with D H hg hr hlog hq hc har
  intro hmany
  let T := rate D.x r
  let R := T^K
  have h₁ := rate_mono hr (show k ≤ k+1 by omega)
  have h₂ : rate D.x (k+1) ≤ T := rate_mono hr (by unfold r;omega)
  have hnew : D.Many (rate D.x (k+1))
      (fun u f => ∃ P, Abelian.Test (d+1) D.h u T P f) := by
    apply hmany.transfer h₁
    rintro u f hl ⟨P,hp⟩
    exact ⟨f,⟨P,hp.degree.trans (Nat.le_succ _),(hp.mono (h₁.trans h₂)).data⟩,hl.mono h₁⟩
  obtain ⟨V,f,E,hf,hv,hcnt,he⟩ := hnew.graphical hg
  have : Nonempty V := by
    have hc' : 0 < V.card := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm,Nat.cast_zero,mul_zero] at hcnt
      exact H.scale.ypos.not_ge hcnt
    exact (card_pos.mp hc').to_subtype
  choose P hP using fun i => (hf i).1
  obtain ⟨F,b₀,hpos,hbal,hden,hb₀,hb₀',hco⟩ :=
    hselect H.scale H.two H.enough he hP
  have hb₀'' : (b₀:ℝ) ≤ 1/(1/R)^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact hb₀'
  have hden' := H.density
  have hpr := hpos
  rw [D.dyadic] at hpr hden hden'
  have hsmall : 1/R ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ H.one
  have hsync := hc D.Q hlog hq (f := P) (h := (100*D.h:ℝ)) (δ := 1/R) (E₀ := R)
    (b₀ := b₀) hpr hbal H.one H.long hden' hsmall hden hb₀ hb₀''
    (fun i => (hP i).degree) hco
  rw [← D.dyadic] at hsync
  exact Abelian.synchronized_impossible H.scale har H.card hv hP
    (fun i => (hf i).2.mono h₂) hpos (by linarith [H.two]) H.loss H.one
    H.freq H.saving hsync

end Chowla.Terminal
end
end
