import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds


/-! The binary incidence map on a finite graph. Its column for an edge is
the sum of its two endpoint vectors, so the same matrix also handles
parallel edges and loops when the edge index is supplied separately. -/

namespace PancyclicPaper

open Matrix SimpleGraph
open scoped Matrix
noncomputable section

abbrev Bit := ZMod 2

variable {V E : Type*} [DecidableEq V]

def vertexPair : Sym2 V → V → Bit :=
  Sym2.lift ⟨fun u v ↦ Pi.single u 1 + Pi.single v 1, fun _ _ ↦ add_comm ..⟩

def incidence (ends : E → Sym2 V) : Matrix V E Bit :=
  fun v e ↦ vertexPair (ends e) v

abbrev evenSpace [Fintype E] (ends : E → Sym2 V) :=
  (incidence ends).mulVecLin.ker

variable (G : SimpleGraph V)

omit [DecidableEq V] in
private theorem labels_along_walk {label : V → Bit}
    (hedge : ∀ {u v}, G.Adj u v → label u = label v)
    {u v} (w : G.Walk u v) : label u = label v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hedge h).trans ih

variable [Fintype V]

/-- Adjacency is needed only to detect connected components. The edge
indices still distinguish loops and parallel edges in the incidence map. -/
def underlyingGraph (ends : E → Sym2 V) : SimpleGraph V := fromEdgeSet (Set.range ends)

theorem incidence_transpose_at (ends : E → Sym2 V) (f : V → Bit) {u v} {e : E}
    (he : ends e = s(u, v)) : (incidence ends).transpose.mulVec f e = f u + f v := by
  change vertexPair (ends e) ⬝ᵥ f = _
  rw [he]
  change (Pi.single u (1 : Bit) + Pi.single v 1) ⬝ᵥ f = _
  simp [add_dotProduct, single_dotProduct]

/-- Vertex labelings in the transpose kernel are exactly functions on the
connected components, including isolated vertices. -/
theorem transpose_kernel_dim (ends : E → Sym2 V) :
    Module.finrank Bit (incidence ends).transpose.mulVecLin.ker =
      Nat.card (underlyingGraph ends).ConnectedComponent := by
  classical
  let H := underlyingGraph ends
  let M := incidence ends
  have along (x : M.transpose.mulVecLin.ker) {u v} (p : H.Walk u v) : x.val u = x.val v := by
    apply labels_along_walk H _ p
    intro a b hab
    obtain ⟨e, he⟩ := hab.1
    apply CharTwo.add_eq_zero.mp
    rw [← incidence_transpose_at ends x.val he]
    exact congrFun (LinearMap.mem_ker.mp x.property) e
  have hmem (f : H.ConnectedComponent → Bit) : (f ∘ H.connectedComponentMk) ∈ M.transpose.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective (ends e)
    refine (incidence_transpose_at ends (f ∘ H.connectedComponentMk) he.symm).trans ?_
    apply CharTwo.add_eq_zero.mpr
    apply congrArg f
    by_cases huv : u = v
    · rw [huv]
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := H) ⟨⟨e, he.symm⟩, huv⟩
  have representatives (c : H.ConnectedComponent) : ∃ v, H.connectedComponentMk v = c :=
    c.ind fun v ↦ ⟨v, rfl⟩
  choose repr hrepr using representatives
  let equiv : M.transpose.mulVecLin.ker ≃ₗ[Bit] (H.ConnectedComponent → Bit) :=
    { toFun := fun x c ↦ x.val (repr c)
      invFun := fun f ↦ ⟨f ∘ H.connectedComponentMk, hmem f⟩
      left_inv := fun x ↦ Subtype.ext (funext fun v ↦
        (ConnectedComponent.exact (hrepr (H.connectedComponentMk v))).elim (fun p ↦ along x p))
      right_inv := fun f ↦ funext (fun c ↦ congrArg f (hrepr c))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let := Fintype.ofFinite H.ConnectedComponent
  exact (equiv.finrank_eq.trans (Module.finrank_fintype_fun_eq_card Bit)).trans
    Nat.card_eq_fintype_card.symm

theorem cycle_rank_formula [Fintype E] (ends : E → Sym2 V) :
    Module.finrank Bit (evenSpace ends) + Fintype.card V =
      Fintype.card E + Nat.card (underlyingGraph ends).ConnectedComponent := by
  let M := incidence ends
  have h₁ := M.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at h₁
  change M.transpose.rank + _ = _ at h₂
  rw [Matrix.rank_transpose, transpose_kernel_dim ends] at h₂
  simp only [Module.finrank_fintype_fun_eq_card] at h₁ h₂
  change Module.finrank Bit M.mulVecLin.ker + _ = _
  omega

variable [Fintype G.edgeSet]

theorem evenSpace_dim (hc : G.Connected) :
    Module.finrank Bit (evenSpace (Subtype.val : G.edgeSet → Sym2 V)) + Fintype.card V =
      Fintype.card G.edgeSet + 1 := by
  simpa only [underlyingGraph, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    fromEdgeSet_edgeSet, card_connectedComponent_eq_one_iff.mpr hc] using
      cycle_rank_formula (Subtype.val : G.edgeSet → Sym2 V)

private def walkVector : {u v : V} → G.Walk u v → G.edgeSet → Bit
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) h p => Pi.single ⟨s(a, b), h⟩ 1 + walkVector p

omit [Fintype V] in
private theorem boundary_walk {u v} (p : G.Walk u v) :
    (incidence (Subtype.val : G.edgeSet → Sym2 V)).mulVec (walkVector G p) =
      Pi.single u 1 + Pi.single v 1 := by
  induction p with
  | nil => ext x; simp [walkVector, CharTwo.add_self_eq_zero]
  | @cons a b c h p ih =>
    rw [walkVector, Matrix.mulVec_add, Matrix.mulVec_single_one, ih]
    funext x
    simp [Matrix.col_apply, incidence, vertexPair, add_assoc, CharTwo.add_cancel_left]

def closedVector {v} (p : G.Walk v v) : evenSpace (Subtype.val : G.edgeSet → Sym2 V) :=
  ⟨walkVector G p, (boundary_walk G p).trans (funext fun _ ↦ CharTwo.add_self_eq_zero _)⟩

omit [Fintype V] [Fintype G.edgeSet] in
private theorem trail_value {u v} (p : G.Walk u v) (hp : p.IsTrail) (e : G.edgeSet) :
    walkVector G p e = if e.val ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp [walkVector]
  | @cons a b c h p ih =>
    obtain ⟨ht, hfresh⟩ := (Walk.isTrail_cons h p).mp hp
    by_cases he : e = ⟨s(a,b), h⟩
    · subst e
      simp [walkVector, ih ht, hfresh]
    · have hne : e.val ≠ s(a,b) := fun hh ↦ he (Subtype.ext hh)
      simp [walkVector, ih ht, Pi.single_eq_of_ne he, hne]

omit [Fintype V] in
theorem closed_trail_edge {u} (p : G.Walk u u) (hp : p.IsTrail) (e : G.edgeSet) :
    (closedVector G p).val e = if e.val ∈ p.edges then 1 else 0 := trail_value G p hp e

omit [Fintype V] in
theorem length_of_closed_trail {u} (p : G.Walk u u) (hp : p.IsTrail) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (closedVector G p).val e = 1).card = p.length := by
  classical
  let f : G.edgeSet ↪ Sym2 V := Function.Embedding.subtype _
  have hs : (Finset.univ.filter fun e : G.edgeSet ↦ (closedVector G p).val e = 1).map f =
      p.edges.toFinset := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [closedVector, trail_value G p hp, f] using hx
    · intro he
      refine ⟨⟨e, p.edges_subset_edgeSet he⟩, ?_, rfl⟩
      simp [closedVector, trail_value G p hp, he]
  simpa [hp.edges_nodup, List.toFinset_card_of_nodup, Walk.length_edges]
    using congrArg Finset.card hs

end
end PancyclicPaper


/-! Finite probability estimate for the forest argument of KNT, Astra and
Fable 5.2, The forest proportion of a random even subgraph, §2.
The outcome space will be the space of even edge sets. -/

open scoped BigOperators
open Finset

namespace PancyclicPaper

/-- If a statistic vanishes on an event, its first two moments bound the
probability of that event under the uniform distribution. -/
theorem event_density_of_moments {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (event : Finset Ω) (Z : Ω → ℝ) {μ K : ℝ} (hμ : 0 < μ)
    (hzero : ∀ x ∈ event, Z x = 0) (hmean : 𝔼 x, Z x = μ)
    (hmoment : 𝔼 x, (Z x) ^ 2 ≤ 2 * μ ^ 2 + K * μ) :
    (event.dens : ℝ) ≤ 1 / 2 + K / (4 * μ) := by
  classical
  have hpoint (x : Ω) :
      4 * μ ^ 2 * ((event : Set Ω).indicator (1 : Ω → ℝ) x) ≤
        (Z x) ^ 2 - (4 * μ) * Z x + 4 * μ ^ 2 := by
    by_cases hx : x ∈ event
    · simp [hx, hzero x hx]
    · simpa [hx] using (show 0 ≤ (Z x) ^ 2 - (4 * μ) * Z x + 4 * μ ^ 2 by
          nlinarith [sq_nonneg (Z x - 2 * μ)])
  have h := Finset.expect_le_expect (s := univ) (fun x _ ↦ hpoint x)
  rw [← Finset.mul_expect, Finset.expect_indicator_one, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, hmean, Fintype.expect_const] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * μ ^ 2 by positivity)).mp
  calc
    _ ≤ 2 * μ ^ 2 + K * μ := by linarith
    _ = _ := by field_simp; ring

end PancyclicPaper


/-! Arithmetic for the lower bound in KNT, Astra and Fable 5.2,
The minimum excess of a pancyclic graph, §3. All stopping times below use
the integer logarithm in the Goldbach problem statement. -/

namespace PancyclicPaper

noncomputable def steps (n : ℕ) : ℕ := sInf {k : ℕ | (Nat.log2^[k]) n ≤ 1}

private theorem terminating (n : ℕ) : ∃ k : ℕ, (Nat.log2^[k]) n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · exact ⟨0, hn⟩
    have hl : n.log2 < n := Nat.log2_eq_log_two.trans_lt (Nat.log_lt_self 2 (by omega))
    obtain ⟨k, hk⟩ := ih n.log2 hl
    exact ⟨k + 1, hk⟩

private theorem stops (n : ℕ) : (Nat.log2^[steps n]) n ≤ 1 :=
  Nat.sInf_mem (s := {k : ℕ | (Nat.log2^[k]) n ≤ 1}) (terminating n)

theorem steps_mono : Monotone steps := by
  intro a b hab
  have hm : Monotone Nat.log2 := fun x y h ↦ by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_monotone (b := 2) h)
  apply Nat.sInf_le (s := {k : ℕ | (Nat.log2^[k]) a ≤ 1})
  exact ((hm.iterate (steps b)) hab).trans (stops b)

theorem steps_pow_le (n : ℕ) : steps (2 ^ n) ≤ steps n + 1 := by
  apply Nat.sInf_le (s := {k : ℕ | (Nat.log2^[k]) (2 ^ n) ≤ 1})
  change (Nat.log2^[steps n]) ((2 ^ n).log2) ≤ 1
  simpa only [Nat.log2_two_pow] using stops n

/-- A formulation of pancyclicity shared with the frozen statement. -/
def HasCycleLengths (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ n → ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = k

/-- The graph-theoretic input is an upper bound on the number of lengths
times the iterated-log penalty, together with the elementary cycle count. -/
theorem excess_bound_of_counts {A : ℝ} (hA : 0 < A)
    (hcount : ∀ (n h : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n →
      G.edgeSet.ncard = n + h → HasCycleLengths n G →
      n ≤ 2 ^ (2 ^ (h + 1)) ∧
      ((n : ℝ) - 2) * 2 ^ steps (h + 1) ≤ A * 2 ^ (h + 1)) :
    ∃ C : ℝ, ∀ (n h : ℕ),
      (∀ h' : ℕ, (∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = n + h' ∧ HasCycleLengths n G) → h ≤ h') →
      (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n + h ∧ HasCycleLengths n G) →
      Real.logb 2 (n : ℝ) + (steps n : ℝ) - C ≤ (h : ℝ) := by
  refine ⟨max 4 (Real.logb 2 A + 4), ?_⟩
  rintro n h _ ⟨G, he, hg⟩
  have hb : (1 : ℝ) < 2 := by norm_num
  by_cases hn : 4 ≤ n
  · obtain ⟨hsize, hweighted⟩ := hcount n h G hn he hg
    have hsteps : steps n ≤ steps (h + 1) + 2 := by
      have := steps_mono hsize
      have := steps_pow_le (2 ^ (h + 1))
      have := steps_pow_le (h + 1)
      omega
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ) * 2 ^ steps (h + 1) ≤ (2 * A) * 2 ^ (h + 1) := by
      calc
        _ ≤ (2 * ((n : ℝ) - 2)) * 2 ^ steps (h + 1) := by gcongr; linarith
        _ = 2 * (((n : ℝ) - 2) * 2 ^ steps (h + 1)) := by ring
        _ ≤ 2 * (A * 2 ^ (h + 1)) := by gcongr
        _ = _ := by ring
    have hlog := Real.logb_le_logb_of_le hb (by positivity) hp
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) hA.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one hb] at hlog
    have hs : (steps n : ℝ) ≤ (steps (h + 1) : ℝ) + 2 := by exact_mod_cast hsteps
    push_cast at hlog
    linarith [le_max_right (4 : ℝ) (Real.logb 2 A + 4)]
  · have hsteps : steps n ≤ 2 := by
      apply Nat.sInf_le (s := {k : ℕ | (Nat.log2^[k]) n ≤ 1})
      interval_cases n <;> decide
    have hsmall : Real.logb 2 (n : ℝ) ≤ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · norm_num
      · calc
          _ ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le hb (by positivity) (by norm_num; exact_mod_cast (show n ≤ 4 by omega))
          _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one hb]; norm_num
    have hs : (steps n : ℝ) ≤ 2 := by exact_mod_cast hsteps
    linarith [le_max_left (4 : ℝ) (Real.logb 2 A + 4), Nat.cast_nonneg (α := ℝ) h]

end PancyclicPaper


/-! Probabilities for prescribing edge values of a uniformly random even
subgraph, as used in the forest paper's estimates for one and two cycles. -/

namespace PancyclicPaper

open Finset SimpleGraph
noncomputable section

variable {X Y W : Type*} [AddCommGroup X] [Module Bit X] [Fintype X]
    [AddCommGroup Y] [Module Bit Y] [AddCommGroup W] [Module Bit W]

def matchingValues (P : X →ₗ[Bit] Y) (x : X) : Finset X := by
  classical exact univ.filter (fun v ↦ P v = P x)

theorem matchingValues_density (P : X →ₗ[Bit] Y) (x : X) :
    ((matchingValues P x).dens : ℝ) = 1 / (2 : ℝ) ^ Module.finrank Bit P.range := by
  classical
  let := Fintype.ofFinite P.ker
  have hcard : (matchingValues P x).card = 2 ^ Module.finrank Bit P.ker := by
    calc
      _ = Fintype.card {v : X // P v = P x} := by simp [matchingValues, Fintype.card_subtype]
      _ = Fintype.card P.ker := Fintype.card_congr (P.toAddMonoidHom.fiberEquivKer x)
      _ = _ := by rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  have htotal : Fintype.card X = 2 ^ Module.finrank Bit X := by
    rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, hcard, htotal,
    Nat.cast_pow, Nat.cast_ofNat, ← P.finrank_range_add_finrank_ker, pow_add]
  field_simp
  push_cast
  ring

/-- Two compatible observations can be correlated. Their joint probability
is determined exactly by the rank of the combined observation map. -/
theorem matchingValues_pair [DecidableEq X] (P : X →ₗ[Bit] Y) (Q : X →ₗ[Bit] W) (x : X) :
    (((matchingValues P x ∩ matchingValues Q x).dens : ℝ) *
        (2 : ℝ) ^ Module.finrank Bit (P.prod Q).range) =
      ((matchingValues P x).dens : ℝ) * ((matchingValues Q x).dens : ℝ) *
        (2 : ℝ) ^ (Module.finrank Bit P.range + Module.finrank Bit Q.range) := by
  classical
  have hpair : matchingValues P x ∩ matchingValues Q x = matchingValues (P.prod Q) x := by
    ext y
    simp [matchingValues, Prod.ext_iff]
  rw [hpair, matchingValues_density, matchingValues_density, matchingValues_density, pow_add]
  field_simp

variable {V E : Type*} [DecidableEq V] [Fintype E]

def observeEdges (ends : E → Sym2 V) (S : Finset E) : evenSpace ends →ₗ[Bit] (S → Bit) :=
  { toFun := fun z e ↦ z.val e.val
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

theorem probability_of_edge_values (ends : E → Sym2 V) (S : Finset E) (x : evenSpace ends)
    [Fintype (evenSpace ends)] :
    1 / (2 : ℝ) ^ S.card ≤ ((matchingValues (observeEdges ends S) x).dens : ℝ) := by
  classical
  rw [matchingValues_density]
  have hd : Module.finrank Bit (observeEdges ends S).range ≤ S.card := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      (Submodule.finrank_le (observeEdges ends S).range)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hd)

/-- The constraint that every edge of a specific cycle is selected has a
feasible witness, namely the cycle itself. Its probability is at least the
weight assigned to that cycle in the forest estimate. -/
theorem probability_contains_cycle (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (evenSpace (Subtype.val : G.edgeSet → Sym2 V))]
    {v} (c : G.Walk v v) (hc : c.IsCycle) :
    1 / (2 : ℝ) ^ c.length ≤
      ((univ.filter fun z : evenSpace (Subtype.val : G.edgeSet → Sym2 V) ↦
        ∀ e : G.edgeSet, (closedVector G c).val e = 1 → z.val e = 1).dens : ℝ) := by
  classical
  let edges := (Subtype.val : G.edgeSet → Sym2 V)
  let x := closedVector G c
  let S := univ.filter (fun e : G.edgeSet ↦ x.val e = 1)
  have he : (univ.filter fun z : evenSpace edges ↦ ∀ e, x.val e = 1 → z.val e = 1) =
      matchingValues (observeEdges edges S) x := by
    ext z
    simp only [matchingValues, mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      funext e
      have h : x.val e.val = 1 := (mem_filter.mp e.property).2
      exact (hz e.val h).trans h.symm
    · intro hz e he
      have h := congrFun hz (⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩ : S)
      exact h.trans he
  change _ ≤ ((univ.filter fun z : evenSpace edges ↦ ∀ e, x.val e = 1 → z.val e = 1).dens : ℝ)
  rw [he, ← length_of_closed_trail G c hc.isTrail]
  exact probability_of_edge_values edges S x

end
end PancyclicPaper


/-! Deleting prescribed edge coordinates identifies the kernel of the
observation map. Its rank and the probability of the observation can
therefore be computed from the components of the remaining multigraph. -/

namespace PancyclicPaper

open Finset Matrix
open scoped Classical
noncomputable section

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

def remaining (ends : E → Sym2 V) (S : Finset E) : {e // e ∉ S} → Sym2 V :=
  fun e ↦ ends e.val

private def extendZero (S : Finset E) (y : {e // e ∉ S} → Bit) (e : E) : Bit :=
  if h : e ∈ S then 0 else y ⟨e, h⟩

private theorem boundary_extend (ends : E → Sym2 V) (S : Finset E) (y : {e // e ∉ S} → Bit) :
    (incidence ends).mulVec (extendZero S y) = (incidence (remaining ends S)).mulVec y := by
  funext v
  change (∑ e : E, incidence ends v e * extendZero S y e) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e ↦ e ∈ S)]
  simp [extendZero, remaining, incidence, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl (fun i _ ↦ by simp [i.property])

/-- A compatible labeling vanishing on the observed edges can be carried
uniquely by the remaining edges. -/
def unobservedEquiv (ends : E → Sym2 V) (S : Finset E) :
    (observeEdges ends S).ker ≃ₗ[Bit] evenSpace (remaining ends S) := by
  let restrict (z : (observeEdges ends S).ker) : {e // e ∉ S} → Bit := fun e ↦ z.val.val e.val
  have hpad (z : (observeEdges ends S).ker) : extendZero S (restrict z) = z.val.val := by
    funext e
    by_cases h : e ∈ S
    · exact (show extendZero S (restrict z) e = 0 by simp [extendZero, h]).trans
        (congrFun (LinearMap.mem_ker.mp z.property) (⟨e,h⟩ : S)).symm
    · simp [extendZero, restrict, h]
  let pad (y : evenSpace (remaining ends S)) : evenSpace ends :=
    ⟨extendZero S y.val, (boundary_extend ends S y.val).trans y.property⟩
  refine
    { toFun := fun z ↦ ⟨restrict z, ?_⟩
      invFun := fun y ↦ ⟨pad y, ?_⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (hpad z))
      right_inv := fun y ↦ ?_
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · change (incidence (remaining ends S)).mulVec (restrict z) = 0
    rw [← boundary_extend, hpad]
    exact z.val.property
  · apply LinearMap.mem_ker.mpr
    funext e
    change extendZero S y.val e.val = 0
    simp [extendZero]
  · apply Subtype.ext
    funext e
    change extendZero S y.val e.val = y.val e
    simp [extendZero, e.property]

variable [Fintype V]

theorem observation_rank (ends : E → Sym2 V) (S : Finset E) :
    Module.finrank Bit (observeEdges ends S).range +
      Nat.card (underlyingGraph (remaining ends S)).ConnectedComponent =
      S.card + Nat.card (underlyingGraph ends).ConnectedComponent := by
  have h := (observeEdges ends S).finrank_range_add_finrank_ker
  rw [(unobservedEquiv ends S).finrank_eq] at h
  have hall := cycle_rank_formula ends
  have hrest := cycle_rank_formula (remaining ends S)
  have parts : S.card + Fintype.card {e // e ∉ S} = Fintype.card E := by
    rw [Fintype.card_subtype_compl (fun e : E ↦ e ∈ S), Fintype.card_coe]
    have := S.card_le_univ
    omega
  omega

theorem edge_event_density_components (ends : E → Sym2 V) (S : Finset E)
    [Fintype (evenSpace ends)] (x : evenSpace ends) :
    ((matchingValues (observeEdges ends S) x).dens : ℝ) *
        (2 : ℝ) ^ (S.card + Nat.card (underlyingGraph ends).ConnectedComponent) =
      2 ^ Nat.card (underlyingGraph (remaining ends S)).ConnectedComponent := by
  rw [matchingValues_density, ← observation_rank ends S, pow_add]
  field_simp

end
end PancyclicPaper


/-! Counting the nonzero binary cycles gives the elementary lower bound
for the number of edges in a pancyclic graph. -/

namespace PancyclicPaper

open SimpleGraph Finset

theorem elementary_count {n h : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard = n + h) (hg : HasCycleLengths n G) : n - 1 ≤ 2 ^ (h + 1) := by
  classical
  obtain ⟨v, p, hcycle, hl⟩ := hg n hn le_rfl
  have hc := (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hcycle, by simpa using hl⟩).connected
  let space := evenSpace (Subtype.val : G.edgeSet → Sym2 (Fin n))
  let supportSize (s : space) := (univ.filter fun e ↦ s.val e = 1).card
  have hdim : Module.finrank Bit space = h + 1 := by
    have hdim := evenSpace_dim G hc
    have hedges : Fintype.card G.edgeSet = n + h := by
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using he
    simpa [space, hedges, add_assoc, add_comm, add_left_comm] using hdim
  have hcard : Fintype.card space = 2 ^ (h + 1) := by
    rw [Module.card_eq_pow_finrank (K := Bit), hdim, ZMod.card]
  let candidates : Finset space := univ.erase 0
  have hsub : Icc 3 n ⊆ candidates.image supportSize := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    obtain ⟨w, c, hcy, hklen⟩ := hg k hk₁ hk₂
    have hsize : supportSize (closedVector G c) = k :=
      (length_of_closed_trail G c hcy.isTrail).trans hklen
    apply mem_image.mpr
    refine ⟨closedVector G c, mem_erase.mpr ⟨?_, mem_univ _⟩, hsize⟩
    intro hz
    rw [hz] at hsize
    simp [supportSize] at hsize
    omega
  have hle := (card_le_card hsub).trans (card_image_le : (candidates.image supportSize).card ≤ _)
  simp [candidates, Nat.card_Icc, hcard] at hle
  have hpos : 0 < 2 ^ (h + 1) := by positivity
  omega

/-- Only the strengthened, weighted count for large graphs is needed for
the task; the elementary count and all small orders are handled here. -/
theorem lower_bound_of_weighted_count {A : ℝ} (hA : 0 < A)
    (weighted : ∀ (n h : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n →
      G.edgeSet.ncard = n + h → HasCycleLengths n G →
      ((n : ℝ) - 2) * 2 ^ steps (h + 1) ≤ A * 2 ^ (h + 1)) :
    ∃ C : ℝ, ∀ (n h : ℕ),
      (∀ h' : ℕ, (∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = n + h' ∧ HasCycleLengths n G) → h ≤ h') →
      (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n + h ∧ HasCycleLengths n G) →
      Real.logb 2 (n : ℝ) + (steps n : ℝ) - C ≤ (h : ℝ) := by
  apply excess_bound_of_counts hA
  intro n h G hn he hg
  refine ⟨?_, weighted n h G hn he hg⟩
  have hcount := elementary_count (by omega) G he hg
  calc
    n ≤ 2 ^ (h + 1) + 1 := by omega
    _ ≤ 2 ^ ((h + 1) + 1) := by
      rw [pow_succ 2 (h + 1)]
      have : 0 < 2 ^ (h + 1) := by positivity
      omega
    _ ≤ 2 ^ (2 ^ (h + 1)) := Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self (n := h + 1))

end PancyclicPaper


/-! The lengths lemma of the pancyclic application. Outside edge sets which
contain a whole cycle account for just one possible length. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A simple cycle contained in another simple cycle uses all its edges. -/
theorem cycle_edges_minimal {a b : V} (p : G.Walk a a) (q : G.Walk b b)
    (hp : p.IsCycle) (hq : q.IsCycle) (h : q.edgeSet ⊆ p.edgeSet) : p.edgeSet = q.edgeSet := by
  classical
  let H := p.toSubgraph.spanningCoe
  have hedge : H.edgeSet = p.edgeSet := by simp [H, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  have qp : q.toSubgraph ≤ p.toSubgraph := (q.toSubgraph_le_iff hq.not_nil).mpr
    (p.edgeSet_toSubgraph.symm ▸ h)
  have hb : b ∈ p.support := p.mem_verts_toSubgraph.mp (qp.1 q.start_mem_verts_toSubgraph)
  let p' := p.transfer H (fun e he ↦ hedge.symm ▸ he)
  let q' := q.transfer H (fun e he ↦ hedge.symm ▸ h he)
  have hq' : q'.IsCycle := hq.transfer _
  have hs : H.IsCycles := hp.isCycles_spanningCoe_toSubgraph
  obtain ⟨C, hC⟩ := q'.toSubgraph_connected.exists_verts_eq_connectedComponentSupp
    (fun x hx y hxy ↦ (hq'.adj_toSubgraph_iff_of_isCycles hs hx y).mpr hxy)
  have hbC : b ∈ C.supp := hC ▸ q'.start_mem_verts_toSubgraph
  have hverts {x} (hx : x ∈ p.support) : x ∈ q'.toSubgraph.verts := by
    have hbp : b ∈ p'.support := by simpa [p'] using hb
    have hxp : x ∈ p'.support := by simpa [p'] using hx
    have hr := (p'.takeUntil b hbp).reachable.symm.trans (p'.takeUntil x hxp).reachable
    rw [hC]
    exact (ConnectedComponent.sound hr).symm.trans hbC
  apply Set.Subset.antisymm _ h
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have ha : H.Adj x y := (Walk.adj_toSubgraph_iff_mem_edges).mpr he
    have hx := hverts (p.fst_mem_support_of_mem_edges he)
    have hqxy := (hq'.adj_toSubgraph_iff_of_isCycles hs hx y).mpr ha
    simpa [q'] using (Walk.adj_toSubgraph_iff_mem_edges.mp hqxy)

variable [DecidableEq V]

def isCycleSet (G : SimpleGraph V) (s : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.edges.toFinset = s

def hasNoCycle (G : SimpleGraph V) (s : Finset (Sym2 V)) : Prop :=
  ∀ t ⊆ s, ¬ isCycleSet G t

private theorem finset_minimal {s t : Finset (Sym2 V)} (hs : isCycleSet G s)
    (ht : isCycleSet G t) (hle : t ⊆ s) : t = s := by
  obtain ⟨a, p, hp, rfl⟩ := hs
  obtain ⟨b, q, hq, rfl⟩ := ht
  have he : q.edgeSet ⊆ p.edgeSet := fun _ h ↦ List.mem_toFinset.mp (hle (List.mem_toFinset.mpr h))
  apply Finset.coe_injective
  simpa only [Walk.edgeSet, List.coe_toFinset] using (cycle_edges_minimal p q hp hq he).symm

/-- The family of outside parts may include sets which occur for an even
subgraph but never occur for a simple cycle. -/
theorem count_lengths_from_outsides (G : SimpleGraph V) (W : Finset (Sym2 V))
    (cycles outs : Finset (Finset (Sym2 V))) (hc : ∀ c ∈ cycles, isCycleSet G c)
    (hout : ∀ c ∈ cycles, c \ W ∈ outs) :
    (cycles.image Finset.card).card ≤
      (outs.filter (hasNoCycle G)).card * W.card + (outs.filter fun x ↦ ¬hasNoCycle G x).card := by
  classical
  let lengths (x : Finset (Sym2 V)) : Finset ℕ :=
    if hasNoCycle G x then Ioc x.card (x.card + W.card) else {x.card}
  have cover : cycles.image Finset.card ⊆ outs.biUnion lengths := by
    rintro k hk
    obtain ⟨c, hmem, rfl⟩ := mem_image.mp hk
    let x := c \ W
    have hx : x ⊆ c := sdiff_subset
    refine mem_biUnion.mpr ⟨x, hout c hmem, ?_⟩
    by_cases hf : hasNoCycle G x
    · have hlt : x ⊂ c := hx.ssubset_of_ne (fun h ↦ hf c (h ▸ Subset.rfl) (hc c hmem))
      have hub : c.card ≤ x.card + W.card := Finset.card_le_card_sdiff_add_card
      simpa [lengths, hf] using And.intro (Finset.card_lt_card hlt) hub
    · obtain ⟨t, htx, ht⟩ : ∃ t ⊆ x, isCycleSet G t := by simpa [hasNoCycle] using hf
      have heq := finset_minimal (hc c hmem) ht (htx.trans hx)
      have hxc : x = c := Subset.antisymm hx (heq ▸ htx)
      rw [show lengths x = {x.card} by simp [lengths, hf]]
      simp [hxc]
  calc
    _ ≤ (outs.biUnion lengths).card := card_le_card cover
    _ ≤ ∑ x ∈ outs, (lengths x).card := card_biUnion_le
    _ = _ := by
      simp only [lengths, apply_ite Finset.card, Nat.card_Ioc, Nat.add_sub_cancel_left, card_singleton]
      simp [sum_ite]

end
end PancyclicPaper


/-! The outside words of an even subgraph are the range of its coordinate
projection. Counting their possible lengths gives the normalized estimate
used in the near-halving step of the pancyclic paper. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

def outsideEdges (W : Finset (Sym2 V)) := univ.filter fun e : G.edgeSet ↦ e.val ∉ W

abbrev outsideMap (W : Finset (Sym2 V)) :=
  observeEdges (Subtype.val : G.edgeSet → Sym2 V) (outsideEdges G W)

def outsideWordSet (W : Finset (Sym2 V)) (y : (outsideMap G W).range) :
    Finset (Sym2 V) := univ.filter fun a ↦ ∃ e : outsideEdges G W, e.val.val = a ∧ y.val e = 1

theorem mem_outsideWordSet {W} (q : (outsideMap G W).range) (e : outsideEdges G W) :
    e.val.val ∈ outsideWordSet G W q ↔ q.val e = 1 := by
  simp only [outsideWordSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨f, h, hf⟩
    have : f = e := Subtype.ext (Subtype.ext h)
    exact this ▸ hf
  · exact fun h ↦ ⟨e, rfl, h⟩

private theorem word_injective (W) : Function.Injective (outsideWordSet G W) := by
  intro q r h
  apply Subtype.ext
  funext e
  have he : q.val e = 1 ↔ r.val e = 1 := by
    rw [← mem_outsideWordSet G, ← mem_outsideWordSet G, h]
  have bit_ext : ∀ a b : Bit, (a = 1 ↔ b = 1) → a = b := by decide
  exact bit_ext _ _ he

def outsideParts (W : Finset (Sym2 V)) := univ.image (outsideWordSet G W)

theorem card_outsideParts (W) :
    (outsideParts G W).card = 2 ^ Module.finrank Bit (outsideMap G W).range := by
  rw [outsideParts, card_image_of_injective _ (word_injective G W), card_univ,
    Module.card_eq_pow_finrank (K := Bit), ZMod.card]

private theorem outside_cycle_mem (W : Finset (Sym2 V)) {v} (c : G.Walk v v) (hc : c.IsCycle) :
    c.edges.toFinset \ W ∈ outsideParts G W := by
  let x := closedVector G c
  let q := (outsideMap G W).rangeRestrict x
  apply mem_image.mpr
  refine ⟨q, mem_univ _, ?_⟩
  ext a
  simp only [outsideWordSet, mem_filter, mem_univ, true_and, mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨e, rfl, he⟩
    have h : (closedVector G c).val e.val = 1 := he
    exact ⟨by simpa [closed_trail_edge G c hc.isTrail] using h, (mem_filter.mp e.property).2⟩
  · rintro ⟨ha, hw⟩
    let e : G.edgeSet := ⟨a, c.edges_subset_edgeSet ha⟩
    let i : outsideEdges G W := ⟨e, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    refine ⟨i, rfl, ?_⟩
    change (closedVector G c).val e = 1
    simp [closed_trail_edge G c hc.isTrail, e, ha]

def forestFraction (W : Finset (Sym2 V)) : ℝ :=
  ((outsideParts G W).filter (hasNoCycle G)).card / ((outsideParts G W).card : ℝ)

def forestWords (W : Finset (Sym2 V)) : Finset (outsideMap G W).range :=
  univ.filter fun q ↦ hasNoCycle G (outsideWordSet G W q)

theorem forestFraction_as_density (W : Finset (Sym2 V)) :
    forestFraction G W = ((forestWords G W).dens : ℝ) := by
  have hc : (outsideParts G W).filter (hasNoCycle G) =
      (forestWords G W).image (outsideWordSet G W) := by
    ext s
    simp only [outsideParts, forestWords, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨q,rfl⟩,h⟩
      exact ⟨q,h,rfl⟩
    · rintro ⟨q,h,rfl⟩
      exact ⟨⟨q,rfl⟩,h⟩
  rw [forestFraction, hc]
  simp only [outsideParts, card_image_of_injective _ (word_injective G W),
    card_univ, Finset.dens, NNRat.cast_div, NNRat.cast_natCast]

theorem normalized_length_bound (W : Finset (Sym2 V)) (L : ℕ)
    (hlen : ∀ k, 3 ≤ k → k ≤ L → ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k) :
    ((L : ℝ) - 2) / (2 : ℝ) ^ Module.finrank Bit (evenSpace (Subtype.val : G.edgeSet → Sym2 V)) ≤
      (forestFraction G W * W.card + 1 - forestFraction G W) /
        2 ^ Module.finrank Bit (outsideMap G W).ker := by
  classical
  let cycles := univ.filter (isCycleSet G)
  let outs := outsideParts G W
  let f := (outs.filter (hasNoCycle G)).card
  have covered : Icc 3 L ⊆ cycles.image card := by
    intro k hk
    obtain ⟨v,c,hc,hl⟩ := hlen k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ⟨v,c,hc,rfl⟩⟩,
      (List.toFinset_card_of_nodup hc.edges_nodup).trans (c.length_edges.trans hl)⟩
  have hc := count_lengths_from_outsides G W cycles outs (fun c hc ↦ (mem_filter.mp hc).2)
    (by
      intro c h
      obtain ⟨v, p, hp, rfl⟩ := (mem_filter.mp h).2
      exact outside_cycle_mem G W p hp)
  have htotal := card_filter_add_card_filter_not (s := outs) (p := hasNoCycle G)
  have hbase : L ≤ f * W.card + (outs.filter fun x ↦ ¬hasNoCycle G x).card + 2 := by
    have h := (card_le_card covered).trans hc
    simp only [Nat.card_Icc] at h
    change L ≤ (outs.filter (hasNoCycle G)).card * W.card + _ + 2
    omega
  have hreal : (L : ℝ) - 2 ≤ f * (W.card : ℝ) + outs.card - f := by
    have hb := Nat.cast_le (α := ℝ) |>.mpr hbase
    have ht := congrArg (Nat.cast : ℕ → ℝ) htotal
    push_cast at hb ht
    dsimp only [f] at *
    linarith
  let P := outsideMap G W
  have hdim := P.finrank_range_add_finrank_ker
  have houts : (outs.card : ℝ) = 2 ^ Module.finrank Bit P.range := by
    exact_mod_cast card_outsideParts G W
  have hfrac : forestFraction G W * outs.card = f := by
    change ((f : ℝ) / outs.card) * outs.card = _
    apply div_mul_cancel₀
    rw [houts]
    positivity
  rw [← hdim, pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← houts]
  calc
    _ ≤ ((f : ℝ) * W.card + outs.card - f) * 2 ^ Module.finrank Bit P.ker := by gcongr
    _ = _ := by rw [← hfrac]; ring

end
end PancyclicPaper


/-! Choosing short cycles which give a prescribed amount of cycle rank,
following the witness lemma in the pancyclic paper. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

abbrev insideRank (W : Finset (Sym2 V)) := Module.finrank Bit (outsideMap G W).ker

def hasLengthIn (W : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ s ⊆ W, isCycleSet G s ∧ s.card = k

private theorem vanishes_outside (W : Finset (Sym2 V)) (z : evenSpace (Subtype.val : G.edgeSet → Sym2 V)) :
    z ∈ (outsideMap G W).ker ↔ ∀ e : G.edgeSet, e.val ∉ W → z.val e = 0 := by
  constructor
  · intro h e he
    exact congrFun (LinearMap.mem_ker.mp h) (⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩ : outsideEdges G W)
  · intro h
    apply LinearMap.mem_ker.mpr
    funext e
    exact h e.val (mem_filter.mp e.property).2

theorem inside_rank_empty : insideRank G ∅ = 0 := by
  have h : (outsideMap G ∅).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    exact Subtype.ext (funext fun e ↦ (vanishes_outside G ∅ z).mp hz e (notMem_empty _))
  simp [insideRank,h]

private theorem cycle_in_kernel {v} (c : G.Walk v v) (hc : c.IsCycle) (W : Finset (Sym2 V)) :
    closedVector G c ∈ (outsideMap G W).ker ↔ c.edges.toFinset ⊆ W := by
  rw [vanishes_outside]
  constructor
  · intro h e he
    have he' := List.mem_toFinset.mp he
    by_contra hw
    let i : G.edgeSet := ⟨e, c.edges_subset_edgeSet he'⟩
    have hh := h i hw
    simp [closed_trail_edge G c hc.isTrail, i, he'] at hh
  · intro h e he
    have ha : e.val ∉ c.edges := fun hm ↦ he (h (List.mem_toFinset.mpr hm))
    simp [closed_trail_edge G c hc.isTrail, ha]

theorem rank_grows_by_cycle (W s : Finset (Sym2 V)) (hc : isCycleSet G s) (hnew : ¬s ⊆ W) :
    insideRank G W < insideRank G (W ∪ s) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun z hz ↦ (vanishes_outside G _ _).mpr fun e he ↦
    (vanishes_outside G W z).mp hz e (fun h ↦ he (mem_union_left _ h))) ?_
  obtain ⟨v, c, hp, rfl⟩ := hc
  intro heq
  apply hnew
  apply (cycle_in_kernel G c hp W).mp
  rw [heq]
  exact (cycle_in_kernel G c hp _).mpr subset_union_right

theorem count_inside_lengths (W : Finset (Sym2 V)) (L : ℕ)
    (hcover : ∀ k, 3 ≤ k → k ≤ L → hasLengthIn G W k) :
    L - 2 ≤ 2 ^ insideRank G W - 1 := by
  classical
  let K := (outsideMap G W).ker
  let size (z : K) := (univ.filter fun e : G.edgeSet ↦ z.val.val e = 1).card
  have hsub : Icc 3 L ⊆ (univ.erase (0 : K)).image size := by
    intro k hk
    obtain ⟨s, hs, ⟨v,c,hc,rfl⟩, hl⟩ := hcover k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    let z : K := ⟨closedVector G c, (cycle_in_kernel G c hc W).mpr hs⟩
    have hsize : size z = k := (length_of_closed_trail G c hc.isTrail).trans <|
      c.length_edges.symm.trans ((List.toFinset_card_of_nodup hc.edges_nodup).symm.trans hl)
    apply mem_image.mpr
    refine ⟨z, mem_erase.mpr ⟨?_, mem_univ _⟩, hsize⟩
    intro hz
    rw [hz] at hsize
    simp [size] at hsize
    have := (mem_Icc.mp hk).1
    omega
  have hh := (card_le_card hsub).trans card_image_le
  have hK : Fintype.card K = 2 ^ insideRank G W := by
    rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  simp [hK, Nat.card_Icc] at hh
  omega

private def charge (R : ℕ) (φ : ℝ) (s : ℕ) : ℝ :=
  if s < R then (2 : ℝ) ^ s + 2 else φ * 2 ^ s + 3

/-- Below the target rank there is always a new short cycle, with the cost
charged to the rank before including it. The density hypothesis is used
only once that rank reaches R. -/
private theorem find_short_cycle {R : ℕ} (hR : 1 ≤ R) {φ : ℝ}
    (hφ : ∀ W L, R ≤ insideRank G W → (∀ k, 3 ≤ k → k ≤ L → hasLengthIn G W k) →
      (L : ℝ) - 2 ≤ φ * 2 ^ insideRank G W)
    (hall : ∀ k, 3 ≤ k → k ≤ 2 ^ (2 * R) →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k)
    (W : Finset (Sym2 V)) (hr : insideRank G W < 2 * R) :
    ∃ s, isCycleSet G s ∧ ¬s ⊆ W ∧ (s.card : ℝ) ≤ charge R φ (insideRank G W) := by
  classical
  let r := insideRank G W
  have missing : ∃ k : ℕ, 3 ≤ k ∧ ¬hasLengthIn G W k := by
    refine ⟨W.card + 3, by omega, ?_⟩
    rintro ⟨s, hs, _, hc⟩
    have := card_le_card hs
    omega
  let k := Nat.find missing
  obtain ⟨hk, hmiss⟩ := Nat.find_spec missing
  change 3 ≤ k at hk
  change ¬hasLengthIn G W k at hmiss
  have hp (i : ℕ) (hi : 3 ≤ i) (hi' : i ≤ k - 1) : hasLengthIn G W i := by
    by_contra h
    have : k ≤ i := Nat.find_min' missing ⟨hi, h⟩
    omega
  have hcnt := count_inside_lengths G W (k-1) hp
  change k - 1 - 2 ≤ 2 ^ r - 1 at hcnt
  have hpos : 0 < 2 ^ r := by positivity
  have hsmall : k ≤ 2 ^ r + 2 := by omega
  have hlim : k ≤ 2 ^ (2 * R) := by
    have hle : r ≤ 2 * R - 1 := by dsimp [r]; omega
    have hi := Nat.pow_le_pow_right (n := 2) (by decide) hle
    have hb : (2 : ℕ) ^ 1 ≤ 2 ^ (2 * R - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : 2 * R = (2 * R - 1) + 1 := by omega
    calc
      k ≤ 2 ^ (2 * R - 1) + 2 := by omega
      _ ≤ 2 ^ (2 * R - 1) * 2 := by omega
      _ = _ := (pow_succ 2 (2 * R - 1)).symm.trans (congrArg (2 ^ ·) he.symm)
  obtain ⟨v,c,hc,hl⟩ := hall k hk hlim
  have hcsize : c.edges.toFinset.card = k := (List.toFinset_card_of_nodup hc.edges_nodup).trans
    (c.length_edges.trans hl)
  have his : isCycleSet G c.edges.toFinset := ⟨v,c,hc,rfl⟩
  refine ⟨_, his, (fun h ↦ hmiss ⟨_, h, his, hcsize⟩), ?_⟩
  rw [hcsize]
  change (k : ℝ) ≤ charge R φ r
  unfold charge
  split_ifs with h
  · exact_mod_cast hsmall
  · have hbound := hφ W (k - 1) (by omega) hp
    rw [Nat.cast_sub (by omega : 1 ≤ k)] at hbound
    change (k : ℝ) - 1 - 2 ≤ φ * 2 ^ r at hbound
    linarith

private theorem total_charge (R : ℕ) {φ : ℝ} (hφ : 0 ≤ φ) :
    ∑ i ∈ Ico 0 (2*R), charge R φ i ≤ φ * 2 ^ (2*R) + 2 ^ R + 5 * R := by
  have hR : R ≤ 2 * R := by omega
  have ha : ∑ i ∈ Ico 0 R, charge R φ i = ∑ i ∈ Ico 0 R, ((2:ℝ)^i + 2) :=
    sum_congr rfl fun i hi ↦ by simp [charge, (mem_Ico.mp hi).2]
  have hb : ∑ i ∈ Ico R (2*R), charge R φ i =
      ∑ i ∈ Ico R (2*R), (φ * (2:ℝ)^i + 3) :=
    sum_congr rfl fun i hi ↦ by simp [charge, not_lt.mpr (mem_Ico.mp hi).1]
  rw [← sum_Ico_consecutive _ (Nat.zero_le R) hR, ha, hb, sum_add_distrib,
    sum_add_distrib, ← mul_sum, geom_sum_Ico (by norm_num) (Nat.zero_le R),
    geom_sum_Ico (by norm_num) hR]
  have hdiff : 2 * R - R = R := by omega
  simp [Nat.card_Ico, hdiff]
  nlinarith [mul_nonneg hφ (show (0:ℝ) ≤ 2 ^ R by positivity)]

/-- A union of at most 2R cycles with rank at least 2R and the edge budget
of the witness lemma. The density input applies to all prefixes already
represented by a subgraph of the ambient graph. -/
theorem short_cycle_witness {R : ℕ} (hR : 1 ≤ R) {φ : ℝ} (hnn : 0 ≤ φ)
    (hdensity : ∀ W L, R ≤ insideRank G W → (∀ k, 3 ≤ k → k ≤ L → hasLengthIn G W k) →
      (L : ℝ) - 2 ≤ φ * 2 ^ insideRank G W)
    (hall : ∀ k, 3 ≤ k → k ≤ 2 ^ (2 * R) →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k) :
    ∃ F : Finset (Finset (Sym2 V)), (∀ s ∈ F, isCycleSet G s) ∧ F.card ≤ 2*R ∧
      2*R ≤ insideRank G (F.biUnion id) ∧
      ((F.biUnion id).card : ℝ) ≤ φ * 2 ^ (2*R) + 2 ^ R + 5 * R := by
  classical
  let weight := charge R φ
  have hweight (i : ℕ) : 0 ≤ weight i := by dsimp [weight, charge]; split <;> positivity
  let doneRank (F : Finset (Finset (Sym2 V))) := insideRank G (F.biUnion id)
  let cost (i : ℕ) := ∑ k ∈ Ico i (2*R), weight k
  have run (d : ℕ) (F : Finset (Finset (Sym2 V))) (hF : ∀ s ∈ F, isCycleSet G s)
      (hd : 2*R - doneRank F = d) :
      ∃ K : Finset (Finset (Sym2 V)), (∀ s ∈ K, isCycleSet G s) ∧ K.card ≤ F.card + d ∧
        2*R ≤ doneRank K ∧ ((K.biUnion id).card : ℝ) ≤ (F.biUnion id).card + cost (doneRank F) := by
    induction d using Nat.strong_induction_on generalizing F with
    | ind d ih =>
      by_cases stop : 2*R ≤ doneRank F
      · exact ⟨F, hF, by omega, stop, le_add_of_nonneg_right (sum_nonneg fun k _ ↦ hweight k)⟩
      have hr : doneRank F < 2*R := by omega
      obtain ⟨s, hs, hnew, hcost⟩ := find_short_cycle G hR hdensity hall (F.biUnion id) hr
      let next := insert s F
      have hnext : next.biUnion id = F.biUnion id ∪ s := by simp [next, union_comm]
      have hg : doneRank F < doneRank next := by
        simpa only [doneRank, hnext] using rank_grows_by_cycle G (F.biUnion id) s hs hnew
      have hsmaller : 2*R - doneRank next < d := by omega
      have hsnext : ∀ t ∈ next, isCycleSet G t := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact hs
        · exact hF t ht
      obtain ⟨K,hK,hcard,hh,hbound⟩ := ih _ hsmaller next hsnext rfl
      have hcardnext : next.card ≤ F.card + 1 := card_insert_le s F
      refine ⟨K,hK, by omega, hh, hbound.trans ?_⟩
      have htail : cost (doneRank next) ≤ cost (doneRank F + 1) :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hg le_rfl) (fun k _ _ ↦ hweight k)
      have hsplit : cost (doneRank F) = weight (doneRank F) + cost (doneRank F + 1) :=
        sum_eq_sum_Ico_succ_bot hr weight
      have hc : ((next.biUnion id).card : ℝ) ≤ (F.biUnion id).card + (s.card : ℝ) := by
        rw [hnext]
        exact_mod_cast card_union_le (F.biUnion id) s
      change (s.card : ℝ) ≤ weight (doneRank F) at hcost
      linarith
  obtain ⟨F,hF,hcard,hr,hbound⟩ := run _ ∅ (by simp) rfl
  have htotal : cost (doneRank ∅) ≤ cost 0 :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le _) le_rfl) (fun k _ _ ↦ hweight k)
  refine ⟨F,hF, le_trans (by simpa using hcard) (Nat.sub_le _ _), hr, ?_⟩
  exact (by simpa using hbound : ((F.biUnion id).card : ℝ) ≤ cost (doneRank ∅)).trans
    (htotal.trans (total_charge R hnn))

end
end PancyclicPaper


/-! One step of the density iteration in the pancyclic paper. The forest
estimate enters explicitly for unions of the short witness cycles. -/

namespace PancyclicPaper

open Finset SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

abbrev graphRank := Module.finrank Bit (evenSpace (Subtype.val : G.edgeSet → Sym2 V))

theorem five_mul_le_pow {R : ℕ} (hR : 5 ≤ R) : 5 * R ≤ 2 ^ R := by
  induction R, hR using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

/-- The input u bounds the probability of a forest away from each marked
union. In the application u is one half plus a decreasing correction. -/
theorem near_halving {R L : ℕ} {φ u : ℝ} (hR : 5 ≤ R) (hr : 3*R ≤ graphRank G)
    (hφ : 0 ≤ φ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hsmall : ∀ W l, R ≤ insideRank G W → (∀ k, 3 ≤ k → k ≤ l → hasLengthIn G W k) →
      (l : ℝ) - 2 ≤ φ * 2 ^ insideRank G W)
    (hforest : ∀ F : Finset (Finset (Sym2 V)), (∀ s ∈ F, isCycleSet G s) →
      F.card ≤ 2*R → 2*R ≤ insideRank G (F.biUnion id) →
      ((F.biUnion id).card : ℝ) ≤ φ * 2 ^ (2*R) + 2 ^ R + 5*R →
      forestFraction G (F.biUnion id) ≤ u)
    (hall : ∀ k, 3 ≤ k → k ≤ L → ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k) :
    ((L : ℝ) - 2) / 2 ^ graphRank G ≤ u * φ + 4 / 2 ^ R := by
  have hpow : (0 : ℝ) < 2 ^ R := by positivity
  have hdouble : (2 : ℝ) ^ (2*R) = 2 ^ R * 2 ^ R := by rw [two_mul, pow_add]
  by_cases hL : 2 ^ (2*R) ≤ L
  · obtain ⟨F,hF,hcard,ht,hm⟩ := short_cycle_witness G (by omega : 1 ≤ R) hφ hsmall
      (fun k hk hl ↦ hall k hk (hl.trans hL))
    let W := F.biUnion id
    have hp := hforest F hF hcard ht hm
    have hp0 : 0 ≤ forestFraction G W := by unfold forestFraction; positivity
    have ht' : (2 : ℝ) ^ (2*R) ≤ 2 ^ insideRank G W := pow_le_pow_right₀ (by norm_num) ht
    have hbudget : (W.card : ℝ) ≤ φ * 2 ^ (2*R) + 2 ^ R + 5*R := hm
    have hlin : (5 : ℝ) * R ≤ 2 ^ R := by exact_mod_cast five_mul_le_pow hR
    have hnum : forestFraction G W * W.card + 1 - forestFraction G W ≤
        (u * φ) * (2 ^ R * 2 ^ R) + 4 * 2 ^ R := by
      have h₁ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg W.card (α := ℝ))
      have h₂ := mul_le_mul_of_nonneg_left hbudget hu
      have h₃ := mul_le_mul_of_nonneg_right hu' (show (0 : ℝ) ≤ 2 ^ R + 5 * R by positivity)
      change forestFraction G W ≤ u at hp
      change forestFraction G W * W.card ≤ u * W.card at h₁
      rw [hdouble] at h₂
      have : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
      nlinarith
    apply (normalized_length_bound G W L hall).trans
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (u * φ) * (2 ^ R * 2 ^ R) + 4 * 2 ^ R := hnum
      _ = (u*φ + 4 / 2 ^ R) * 2 ^ (2*R) := by rw [hdouble]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)
  · have hsize : (L : ℝ) ≤ 2 ^ (2*R) := by exact_mod_cast (le_of_not_ge hL)
    have hpow' : (2 : ℝ) ^ (2*R) * 2 ^ R ≤ 2 ^ graphRank G := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hden : (0 : ℝ) < 2 ^ graphRank G := by positivity
    have hfrac : ((L : ℝ) - 2) / 2 ^ graphRank G ≤ 1 / 2 ^ R := by
      apply (div_le_div_iff₀ hden hpow).mpr
      have := mul_le_mul_of_nonneg_right hsize hpow.le
      linarith
    exact hfrac.trans (by have := div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 4) hpow.le
                          linarith [mul_nonneg hu hφ])

end
end PancyclicPaper


/-! Restricting a graph to the edges of a marked set. This lets a uniform
bound for graphs of smaller rank be applied inside the witness argument. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

def markedGraph (W : Finset (Sym2 V)) : SimpleGraph V :=
  underlyingGraph (remaining (Subtype.val : G.edgeSet → Sym2 V) (outsideEdges G W))

theorem marked_adj {W : Finset (Sym2 V)} {u v} :
    (markedGraph G W).Adj u v ↔ G.Adj u v ∧ s(u,v) ∈ W := by
  classical
  change (s(u,v) ∈ Set.range _ ∧ u ≠ v) ↔ _
  constructor
  · rintro ⟨⟨e, he⟩, _⟩
    have h : e.val.val = s(u,v) := he
    refine ⟨show s(u,v) ∈ G.edgeSet from h ▸ e.val.property, ?_⟩
    have hn := e.property
    change e.val ∉ outsideEdges G W at hn
    simpa [outsideEdges, h] using hn
  · rintro ⟨h, hw⟩
    let e : G.edgeSet := ⟨s(u,v),h⟩
    exact ⟨⟨⟨e, by simp [outsideEdges, e, hw]⟩,rfl⟩,h.ne⟩

theorem marked_mem {W : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ (markedGraph G W).edgeSet ↔ e ∈ G.edgeSet ∧ e ∈ W := by
  induction e using Sym2.inductionOn with
  | _ u v => exact marked_adj G

def markedEdgeEquiv (W : Finset (Sym2 V)) :
    {e : G.edgeSet // e ∉ outsideEdges G W} ≃ (markedGraph G W).edgeSet where
  toFun e := ⟨e.val.val, (marked_mem G).mpr ⟨e.val.prop, by
    simpa [outsideEdges] using e.property⟩⟩
  invFun e := ⟨⟨e.val, ((marked_mem G).mp e.prop).1⟩, by
    simpa [outsideEdges] using ((marked_mem G).mp e.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V]

theorem marked_rank (W : Finset (Sym2 V)) [Fintype (markedGraph G W).edgeSet] :
    graphRank (markedGraph G W) = insideRank G W := by
  let H := markedGraph G W
  have h₁ := cycle_rank_formula (Subtype.val : H.edgeSet → Sym2 V)
  have h₂ := cycle_rank_formula (remaining (Subtype.val : G.edgeSet → Sym2 V) (outsideEdges G W))
  rw [underlyingGraph, Subtype.range_coe_subtype, Set.ofPred_mem_eq, fromEdgeSet_edgeSet] at h₁
  change _ + Fintype.card V = _ + Nat.card H.ConnectedComponent at h₂
  rw [Fintype.card_congr (markedEdgeEquiv G W)] at h₂
  rw [insideRank, (unobservedEquiv _ _).finrank_eq]
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

omit [Fintype V] in
theorem hasLengthIn_marked {W : Finset (Sym2 V)} {k} (h : hasLengthIn G W k) :
    ∃ (v : V) (c : (markedGraph G W).Walk v v), c.IsCycle ∧ c.length = k := by
  obtain ⟨s, hs, ⟨v,c,hc,rfl⟩, hlen⟩ := h
  have hm (e : Sym2 V) (he : e ∈ c.edges) : e ∈ (markedGraph G W).edgeSet :=
    (marked_mem G).mpr ⟨c.edges_subset_edgeSet he, hs (List.mem_toFinset.mpr he)⟩
  refine ⟨v,c.transfer _ hm,hc.transfer _, ?_⟩
  simpa [List.toFinset_card_of_nodup hc.edges_nodup] using hlen

theorem trivial_density (L : ℕ) (hall : ∀ k, 3 ≤ k → k ≤ L →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k) :
    ((L : ℝ) - 2) / 2 ^ graphRank G ≤ 1 := by
  have h := normalized_length_bound G ∅ L hall
  have hp : 0 ≤ forestFraction G ∅ := by unfold forestFraction; positivity
  simp only [card_empty, Nat.cast_zero, mul_zero, zero_add] at h
  apply h.trans
  apply (div_le_iff₀ (by positivity)).mpr
  have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := insideRank G ∅)
  linarith

end
end PancyclicPaper


/-! Summable error terms in the density iteration, with an explicit upper
bound at every step. No finite cutoff is imposed on the graph order. -/

namespace PancyclicPaper

def scale (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => 2 ^ (256 * scale base j)

noncomputable def envelope (j : ℕ) : ℝ := (2 - 1 / (2 : ℝ)^j) / (2 : ℝ)^j

noncomputable def multiplier (j : ℕ) : ℝ := 1/2 + 1 / (2 : ℝ)^(j+4)

theorem envelope_unit (j : ℕ) : 0 ≤ envelope j ∧ envelope j ≤ 1 := by
  have hp : (0 : ℝ) < 2^j := by positivity
  have hone : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  unfold envelope
  constructor
  · apply div_nonneg _ hp.le
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hone]
  · rw [div_le_iff₀ hp]
    apply (mul_le_mul_iff_left₀ hp).mp
    field_simp
    nlinarith [sq_nonneg ((2:ℝ)^j - 1)]

theorem multiplier_unit (j : ℕ) : 0 ≤ multiplier j ∧ multiplier j ≤ 1 := by
  unfold multiplier
  constructor
  · positivity
  · have hpow : (2:ℝ)^4 ≤ 2^(j+4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^4) hpow
    norm_num at this
    simp only [one_div] at *
    linarith

theorem envelope_step {j R : ℕ} (hR : 2*j + 6 ≤ R) :
    multiplier j * envelope j + 4/(2:ℝ)^R ≤ envelope (j+1) := by
  have hp : (0 : ℝ) < 2^j := by positivity
  have hb : 4 / (2:ℝ)^R ≤ 4 / (2:ℝ)^(2*j+6) := by gcongr; norm_num
  unfold multiplier envelope
  apply (add_le_add_right hb _).trans
  rw [two_mul j, pow_add _ (j+j), pow_add _ j j, pow_add _ j 4]
  simp only [pow_succ (2:ℝ) j]
  field_simp
  nlinarith [sq_nonneg ((2:ℝ)^j), pow_nonneg hp.le 3]

theorem scale_increment (base j : ℕ) : scale base j < scale base (j+1) := by
  change scale base j < 2 ^ (256 * scale base j)
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))

theorem scale_lower {base : ℕ} (hb : 512 ≤ base) (j : ℕ) : base + 2*j ≤ scale base j := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    have h := Nat.lt_two_pow_self (n := 256 * scale base j)
    change _ ≤ 2^(256 * scale base j)
    omega

private theorem scale_height {base : ℕ} (hb : 512 ≤ base) (j : ℕ) :
    steps (scale base j) ≤ steps (base ^ 2) + j := by
  let T := (fun m : ℕ ↦ 2^m)
  have hs (k : ℕ) : (scale base k)^2 ≤ (T^[k]) (base^2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (2 ^ (256 * scale base k)) ^ 2 ≤ 2 ^ ((T^[k]) (base^2))
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := scale_lower hb k
      have h₁ : 512 ≤ scale base k := by omega
      calc
        _ = 512 * scale base k := by ring
        _ ≤ scale base k * scale base k := Nat.mul_le_mul_right _ h₁
        _ ≤ _ := by simpa [sq] using ih
  have ht (k : ℕ) : steps ((T^[k]) (base^2)) ≤ steps (base^2) + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (steps_pow_le _).trans (by omega)
  apply (steps_mono (b := (T^[j]) (base^2)) _).trans (ht j)
  have hpos : 1 ≤ scale base j := by have := scale_lower hb j; omega
  exact (show scale base j ≤ (scale base j)^2 by nlinarith).trans (hs j)

/-- Turn bounds at tower thresholds into a uniform iterated-logarithmic
bound at an arbitrary rank. The constant depends only on the starting rank. -/
theorem uniform_from_scales {base r : ℕ} (hb : 512 ≤ base) (d : ℝ) (hd : d ≤ 1)
    (hs : ∀ j, scale base j ≤ r → d ≤ envelope j) :
    d * (2:ℝ)^steps r ≤ (2:ℝ)^(steps (base^2) + 2) := by
  by_cases hr : r < base
  · have hsteps := steps_mono (show r ≤ base^2 by nlinarith)
    calc
      _ ≤ 1 * (2:ℝ)^steps r := by gcongr
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hex : ∃ k, r < scale base k := ⟨r+1, by have := scale_lower hb (r+1); omega⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) (by
    intro h
    have h' := Nat.find_spec hex
    rw [h] at h'
    exact hr h')
  have upper : r < scale base (k+1) := by simpa only [hk] using Nat.find_spec hex
  have lower : scale base k ≤ r := by
    by_contra! hh
    have h' := Nat.find_min' hex hh
    omega
  have hh := (steps_mono upper.le).trans (scale_height hb (k+1))
  have hp : (0 : ℝ) < 2^k := by positivity
  have he : d ≤ 2/(2:ℝ)^k := (hs k lower).trans <| by
    unfold envelope
    apply div_le_div_of_nonneg_right _ hp.le
    linarith [one_div_pos.mpr hp]
  calc
    _ ≤ (2/(2:ℝ)^k) * 2^(steps (base^2) + (k+1)) := by
      exact mul_le_mul he (pow_le_pow_right₀ (by norm_num) hh) (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_succ, pow_add _ _ 2]; field_simp; ring

end PancyclicPaper


/-! Adding the edges of one connected region merges precisely the old
components that met the region. This counts the overlap in two edge
observations without making a particular choice of a spanning tree. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def touchedComponents (H : SimpleGraph V) (B : Finset V) : Finset H.ConnectedComponent :=
  B.image H.connectedComponentMk

def carriedBy (K : SimpleGraph V) (B : Finset V) : Prop :=
  B.Nonempty ∧ (∀ ⦃u v⦄, K.Adj u v → u ∈ B ∧ v ∈ B) ∧
    ∀ u ∈ B, ∀ v ∈ B, K.Reachable u v

private theorem along_edges {α : Type*} {H : SimpleGraph V} (f : V → α)
    (hf : ∀ ⦃u v⦄, H.Adj u v → f u = f v) {u v} (p : H.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf h).trans ih

theorem merge_component_count [Finite V] (H K : SimpleGraph V) (B : Finset V)
    (hK : carriedBy K B) : Nat.card (H ⊔ K).ConnectedComponent + (touchedComponents H B).card =
      Nat.card H.ConnectedComponent + 1 := by
  classical
  let T := touchedComponents H B
  let J := H ⊔ K
  let tag (q : H.ConnectedComponent) : Option {a : H.ConnectedComponent // a ∉ T} :=
    if h : q ∈ T then none else some ⟨q,h⟩
  let label (v : V) := tag (H.connectedComponentMk v)
  have touch {v : V} (h : v ∈ B) : H.connectedComponentMk v ∈ T := mem_image_of_mem _ h
  have along {u v : V} (h : J.Adj u v) : label u = label v := by
    rcases h with h | h
    · exact congrArg tag (ConnectedComponent.sound h.reachable)
    · simp [label,tag,touch (hK.2.1 h).1,touch (hK.2.1 h).2]
  let descend : J.ConnectedComponent → Option {a : H.ConnectedComponent // a ∉ T} :=
    ConnectedComponent.lift label (fun _ _ p _ ↦ along_edges label (fun {_ _} h ↦ along h) p)
  have common {u v : V} (hu : H.connectedComponentMk u ∈ T) (hv : H.connectedComponentMk v ∈ T) :
      J.Reachable u v := by
    obtain ⟨a,ha,he⟩ := mem_image.mp hu
    obtain ⟨b,hb,hf⟩ := mem_image.mp hv
    exact ((ConnectedComponent.exact he.symm).mono le_sup_left).trans
      (((hK.2.2 _ ha _ hb).mono le_sup_right).trans ((ConnectedComponent.exact hf).mono le_sup_left))
  have inj : Function.Injective descend := by
    intro c d
    induction c,d using ConnectedComponent.ind₂ with
    | h u v =>
      change label u = label v → _
      intro h
      by_cases hu : H.connectedComponentMk u ∈ T <;> by_cases hv : H.connectedComponentMk v ∈ T
      · exact ConnectedComponent.sound (common hu hv)
      · simp [label,tag,hu,hv] at h
      · simp [label,tag,hu,hv] at h
      · have he : H.connectedComponentMk u = H.connectedComponentMk v := by simpa [label,tag,hu,hv] using h
        exact ConnectedComponent.sound ((ConnectedComponent.exact he).mono le_sup_left)
  have surj : Function.Surjective descend := by
    intro a
    cases a with
    | none =>
      obtain ⟨b,hb⟩ := hK.1
      exact ⟨J.connectedComponentMk b,show label b = none by simp [label,tag,touch hb]⟩
    | some q =>
      obtain ⟨v,hv⟩ : ∃ v, H.connectedComponentMk v = q.val := q.val.ind (fun v ↦ ⟨v,rfl⟩)
      exact ⟨J.connectedComponentMk v,show label v = some q by simp [label,tag,hv,q.prop]⟩
  let := Fintype.ofFinite H.ConnectedComponent
  let := Fintype.ofFinite J.ConnectedComponent
  have hcard := Fintype.card_congr (Equiv.ofBijective descend ⟨inj,surj⟩)
  rw [Fintype.card_option, Fintype.card_subtype_compl (fun x ↦ x ∈ T), Fintype.card_coe] at hcard
  have hle := T.card_le_univ
  change Nat.card J.ConnectedComponent + T.card = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

end
end PancyclicPaper


/-! Connecting components by bridges preserves the cycle rank. In the
length iteration this lets us apply the forest theorem only to connected
graphs, even when the marked subgraph in a recursive call is disconnected. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private abbrev rankOn (H : SimpleGraph V) := graphRank H

theorem rank_edge_count (G : SimpleGraph V) :
    rankOn G + Fintype.card V = G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  simpa [rankOn,graphRank,underlyingGraph,Set.ncard_eq_toFinset_card',Set.toFinset_card] using
    cycle_rank_formula (Subtype.val : G.edgeSet → Sym2 V)

omit [DecidableEq V] in
private theorem count_new_edge {u v : V} (hn : ¬G.Adj u v) (hne : u ≠ v) :
    (G ⊔ edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup,edgeSet_edge_of_ne hne, Set.union_singleton,Set.ncard_insert_of_notMem]
  exact hn

theorem rank_add_bridge {u v : V} (h : ¬G.Reachable u v) :
    rankOn (G ⊔ edge u v) = rankOn G := by
  have hn : u ≠ v := fun eq ↦ h (eq ▸ Reachable.refl u)
  have hne : ¬G.Adj u v := fun a ↦ h a.reachable
  have hcc : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
    fun he ↦ h (ConnectedComponent.exact he)
  have hadj : (edge u v).Adj u v := by simp [edge_adj,hn]
  have span : carriedBy (edge u v) {u,v} := by
    refine ⟨⟨u,by simp⟩,?_,?_⟩
    · intro a b hab
      rcases (edge_adj ..).mp hab with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩ <;> simp
    · intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Reachable.refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact Reachable.refl _
  have hm := merge_component_count G _ _ span
  have ht : (touchedComponents G {u,v}).card = 2 := by simp [touchedComponents,hcc]
  rw [ht] at hm
  have he := count_new_edge G hne hn
  have hg := rank_edge_count G
  have hj := rank_edge_count (G ⊔ edge u v)
  omega

theorem exists_connected_supergraph [Nonempty V] :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected ∧ rankOn H = rankOn G := by
  classical
  let F := univ.filter fun H : SimpleGraph V ↦ G ≤ H ∧ rankOn H = rankOn G
  have hself : G ∈ F := by simp [F]
  obtain ⟨H,hH,hmax⟩ := F.exists_max_image (fun H ↦ H.edgeSet.ncard) ⟨_,hself⟩
  obtain ⟨hGH,he⟩ := (mem_filter.mp hH).2
  refine ⟨H,hGH,?_,he⟩
  apply Connected.mk
  intro u v
  by_contra hn
  have hJ : H ⊔ edge u v ∈ F := mem_filter.mpr ⟨mem_univ _,hGH.trans le_sup_left,
    (rank_add_bridge H hn).trans he⟩
  have hle := hmax _ hJ
  have hadj : ¬ H.Adj u v := fun h ↦ hn h.reachable
  have hne : u ≠ v := fun eq ↦ hn (eq ▸ Reachable.refl u)
  change (H ⊔ edge u v).edgeSet.ncard ≤ H.edgeSet.ncard at hle
  rw [count_new_edge H hadj hne] at hle
  omega

end
end PancyclicPaper


/-! The single forest estimate sufficient for the frozen Erdős 1016 task.
The proof below covers arbitrary finite graph orders. -/

namespace PancyclicPaper

open Finset
open scoped Classical
noncomputable section

/-- At each rank threshold, this is the forest probability needed for a
union of short cycles. The graph may be disconnected. -/
def scaleForestBound (base j n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  scale base (j+1) ≤ graphRank G →
    ∀ F : Finset (Finset (Sym2 (Fin n))), (∀ s ∈ F, isCycleSet G s) →
      F.card ≤ 2 * scale base j → 2 * scale base j ≤ insideRank G (F.biUnion id) →
      ((F.biUnion id).card : ℝ) ≤ (2:ℝ) ^ (2 * scale base j) + 2 ^ scale base j + 5 * scale base j →
      forestFraction G (F.biUnion id) ≤ multiplier j

def ForestAtScales (base : ℕ) : Prop := ∀ j n G, scaleForestBound base j n G

def ConnectedForestAtScales (base : ℕ) : Prop :=
  ∀ j n (G : SimpleGraph (Fin n)), G.Connected → scaleForestBound base j n G

theorem length_density_at_connected_scales {base : ℕ} (hb : 512 ≤ base) (hf : ConnectedForestAtScales base)
    (j n : ℕ) (G : SimpleGraph (Fin n)) (L : ℕ) (hr : scale base j ≤ graphRank G)
    (hlen : ∀ k, 3 ≤ k → k ≤ L → ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = k) :
    ((L : ℝ) - 2) / 2 ^ graphRank G ≤ envelope j := by
  induction j generalizing G L with
  | zero =>
    rw [show envelope 0 = 1 by norm_num [envelope]]
    exact trivial_density G L hlen
  | succ j ih =>
    by_cases hL : 3 ≤ L
    swap
    · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show (L:ℤ) - 2 ≤ 0 by omega))
        (by positivity)).trans (envelope_unit _).1
    obtain ⟨v,_⟩ := hlen 3 le_rfl hL
    have : Nonempty (Fin n) := ⟨v⟩
    obtain ⟨H,hGH,hconn,heq⟩ := exists_connected_supergraph G
    change graphRank H = graphRank G at heq
    rw [← heq] at hr ⊢
    have hlenH (k) (hk : 3 ≤ k) (hkl : k ≤ L) :
        ∃ (u : Fin n) (c : H.Walk u u), c.IsCycle ∧ c.length = k := by
      obtain ⟨u,c,hc,hl⟩ := hlen k hk hkl
      exact ⟨u,c.mapLe hGH,hc.mapLe _,by simpa using hl⟩
    let R := scale base j
    have hlarge := scale_lower hb j
    have hR : 5 ≤ R := by dsimp [R]; omega
    have hrank : 3*R ≤ graphRank H := by
      have hpow : 256*R < 2 ^ (256*R) := Nat.lt_two_pow_self
      change 2 ^ (256*R) ≤ graphRank H at hr
      omega
    refine (near_halving H hR hrank (envelope_unit j).1 (multiplier_unit j).1
      (multiplier_unit j).2 ?_ ?_ hlenH).trans (envelope_step (by dsimp [R]; omega))
    · intro W l hwr hw
      have hrW := marked_rank H W
      have hbW := ih (markedGraph H W) l (hrW ▸ hwr) (fun k hk hkl ↦
        hasLengthIn_marked H (hw k hk hkl))
      rw [hrW] at hbW
      exact (div_le_iff₀ (by positivity)).mp hbW
    · intro F hF hnum hgain hsize
      refine hf j n H hconn hr F hF hnum hgain (hsize.trans ?_)
      have hle := mul_le_mul_of_nonneg_right (envelope_unit j).2
        (show (0 : ℝ) ≤ 2 ^ (2*R) by positivity)
      simpa only [one_mul, R] using add_le_add_left
        (add_le_add_left hle ((2:ℝ)^R)) (5 * (R:ℝ))

theorem length_density_at_scales {base : ℕ} (hb : 512 ≤ base) (hf : ForestAtScales base)
    (j n : ℕ) (G : SimpleGraph (Fin n)) (L : ℕ) (hr : scale base j ≤ graphRank G)
    (hlen : ∀ k, 3 ≤ k → k ≤ L → ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = k) :
    ((L : ℝ) - 2) / 2 ^ graphRank G ≤ envelope j :=
  length_density_at_connected_scales hb (fun i m H _ ↦ hf i m H) j n G L hr hlen

theorem lower_bound_of_connected_forest_at_scales
    (forest : ∃ base : ℕ, 512 ≤ base ∧ ConnectedForestAtScales base) :
    ∃ C : ℝ, ∀ (n h : ℕ),
      (∀ h' : ℕ, (∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = n + h' ∧ HasCycleLengths n G) → h ≤ h') →
      (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n + h ∧ HasCycleLengths n G) →
      Real.logb 2 (n : ℝ) + (steps n : ℝ) - C ≤ (h : ℝ) := by
  obtain ⟨base,hb,hforest⟩ := forest
  apply lower_bound_of_weighted_count (A := (2:ℝ)^(steps (base^2)+2)) (by positivity)
  intro n h G hn he hg
  have hn' : 3 ≤ n := by omega
  obtain ⟨v,c,hc,hl⟩ := hg n hn' le_rfl
  have hconn := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hc, by simpa using hl⟩).connected
  have hr : graphRank G = h+1 := by
    have hh := evenSpace_dim G hconn
    have he' : Fintype.card G.edgeSet = n+h := by
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using he
    simpa [graphRank, he', add_assoc, add_comm, add_left_comm] using hh
  have hw := uniform_from_scales hb _ (trivial_density G n hg)
    (fun j hj ↦ length_density_at_connected_scales hb hforest j n G n hj hg)
  rw [div_mul_eq_mul_div, hr] at hw
  exact (div_le_iff₀ (by positivity)).mp hw

theorem lower_bound_of_forest_at_scales (forest : ∃ base : ℕ, 512 ≤ base ∧ ForestAtScales base) :
    ∃ C : ℝ, ∀ (n h : ℕ),
      (∀ h' : ℕ, (∃ G : SimpleGraph (Fin n),
        G.edgeSet.ncard = n + h' ∧ HasCycleLengths n G) → h ≤ h') →
      (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n + h ∧ HasCycleLengths n G) →
      Real.logb 2 (n : ℝ) + (steps n : ℝ) - C ≤ (h : ℝ) := by
  obtain ⟨base,hb,h⟩ := forest
  exact lower_bound_of_connected_forest_at_scales ⟨base,hb,fun j n G _ ↦ h j n G⟩

end
end PancyclicPaper


/-! Estimating the forest event by weighted counts of selected cycles.
All expectations are on the finite uniform space of attainable outside
edge words. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

private def score (A : ι → Finset Ω) (w : ι → ℝ) (x : Ω) : ℝ :=
  ∑ i, w i * (A i : Set Ω).indicator 1 x

private theorem score_mean (A : ι → Finset Ω) (w : ι → ℝ) :
    𝔼 x, score A w x = ∑ i, w i * ((A i).dens : ℝ) := by
  simp only [score, expect_sum_comm, ← mul_expect, expect_indicator_one]

private theorem score_second [DecidableEq Ω] (A : ι → Finset Ω) (w : ι → ℝ) :
    𝔼 x, (score A w x)^2 = ∑ i, ∑ k, (w i * w k) * ((A i ∩ A k).dens : ℝ) := by
  have prod (i k : ι) (x : Ω) :
      (w i * (A i : Set Ω).indicator 1 x) * (w k * (A k : Set Ω).indicator 1 x) =
        (w i * w k) * ((↑(A i ∩ A k) : Set Ω).indicator 1 x) := by
    by_cases hi : x ∈ A i <;> by_cases hk : x ∈ A k <;> simp [hi,hk]
  simp only [score, sq, sum_mul, mul_sum, prod, expect_sum_comm, ← mul_expect, expect_indicator_one]
  exact sum_comm

/-- Events whose occurrence rules out F can be tested on any finite
sample space, including the even edge sets of a multigraph. -/
theorem avoidance_of_pair_sum [DecidableEq Ω] [Nonempty Ω] (F : Finset Ω) (A : ι → Finset Ω)
    (havoid : ∀ i, Disjoint F (A i)) (w : ι → ℝ) {μ K : ℝ} (hμ : 0 < μ)
    (hmean : ∑ i, w i * ((A i).dens : ℝ) = μ)
    (hsecond : ∑ i, ∑ j, (w i * w j) * ((A i ∩ A j).dens : ℝ) ≤ 2*μ^2 + K*μ) :
    (F.dens : ℝ) ≤ 1/2 + K/(4*μ) := by
  refine event_density_of_moments F (score A w) hμ ?_ ((score_mean A w).trans hmean) ?_
  · intro x hx
    exact sum_eq_zero fun i _ ↦ by simp [Finset.disjoint_left.mp (havoid i) hx]
  · rw [score_second]
    exact hsecond

theorem avoidance_of_sparse_pairs [DecidableEq Ω] [Nonempty Ω] (F : Finset Ω)
    (A : ι → Finset Ω) (havoid : ∀ i, Disjoint F (A i)) (bad : ι → Finset ι) (d : ℕ)
    (hbad : ∀ i, (bad i).card ≤ d)
    (hp : ∀ i j, j ∉ bad i → ((A i ∩ A j).dens : ℝ) ≤
      2 * ((A i).dens : ℝ) * ((A j).dens : ℝ))
    (hμ : 0 < ∑ i, ((A i).dens : ℝ)) :
    (F.dens : ℝ) ≤ 1/2 + d/(4 * ∑ i, ((A i).dens : ℝ)) := by
  classical
  let p := fun i ↦ ((A i).dens : ℝ)
  let μ := ∑ i, p i
  refine avoidance_of_pair_sum F A havoid (fun _ ↦ 1) hμ (by simp) ?_
  simp only [one_mul]
  change ∑ i, ∑ j, ((A i ∩ A j).dens : ℝ) ≤ 2 * μ^2 + d*μ
  have hp0 (i) : 0 ≤ p i := by dsimp [p]; positivity
  have hrow (i) : ∑ j, ((A i ∩ A j).dens : ℝ) ≤ (2 * p i) * μ + d * p i := by
    calc
      _ ≤ ∑ j, ((2 * p i) * p j + if j ∈ bad i then p i else 0) := by
        apply sum_le_sum
        intro j _
        by_cases h : j ∈ bad i
        · have hle : ((A i ∩ A j).dens : ℝ) ≤ p i := by
            change ((A i ∩ A j).dens : ℝ) ≤ ((A i).dens : ℝ)
            exact_mod_cast (dens_le_dens (inter_subset_left : A i ∩ A j ⊆ A i))
          simpa [h] using hle.trans (le_add_of_nonneg_left (mul_nonneg (by linarith [hp0 i]) (hp0 j)))
        · simpa [h] using hp i j h
      _ = (2 * p i) * μ + (bad i).card * p i := by
        simp [μ, sum_add_distrib, ← mul_sum]
      _ ≤ _ := by gcongr; exact_mod_cast hbad i
  apply (sum_le_sum fun i _ ↦ hrow i).trans_eq
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, μ, sq]
  ring

/-- Pairwise independent or negatively correlated indicators give a sharper
bound on the probability that none occurs. This also covers an empty family. -/
theorem avoidance_of_uncorrelated [DecidableEq Ω] [Nonempty Ω] (F : Finset Ω)
    (A : ι → Finset Ω) (havoid : ∀ i, Disjoint F (A i))
    (hpair : ∀ i j, i ≠ j → ((A i ∩ A j).dens:ℝ) ≤ ((A i).dens:ℝ)*((A j).dens:ℝ)) :
    (F.dens:ℝ)*(1+∑ i, ((A i).dens:ℝ)) ≤ 1 := by
  classical
  let p (i) := ((A i).dens:ℝ)
  let μ := ∑ i, p i
  let Z := score A (fun _ ↦ 1)
  have hmean : 𝔼 x, Z x = μ := by simp [Z,score_mean,μ,p]
  have hsecond : 𝔼 x, (Z x)^2 ≤ μ^2+μ := by
    rw [show (𝔼 x, (Z x)^2) = _ from score_second A (fun _ ↦ 1)]
    simp only [one_mul]
    have row (i) : ∑ j, ((A i ∩ A j).dens:ℝ) ≤ p i * μ + p i := by
      calc
        _ ≤ ∑ j, (p i*p j + if i = j then p i else 0) := by
          apply sum_le_sum
          intro j _
          by_cases he : i = j
          · subst j; simp [p]; positivity
          · simpa [he] using hpair i j he
        _ = _ := by simp [μ,sum_add_distrib,← mul_sum]
    apply (sum_le_sum fun i _ ↦ row i).trans_eq
    simp [μ,sum_add_distrib,← sum_mul,sq]
  have point (x : Ω) : (1+μ)^2*((F:Set Ω).indicator 1 x) ≤
      (Z x)^2 - (2*(1+μ))*Z x + (1+μ)^2 := by
    by_cases hx : x ∈ F
    · have he : Z x = 0 := sum_eq_zero fun i _ ↦ by
          simp [Finset.disjoint_left.mp (havoid i) hx]
      simp [hx,he]
    · simp only [Set.indicator_of_notMem (show x ∉ (F:Set Ω) from hx),mul_zero]
      nlinarith [sq_nonneg (Z x-(1+μ))]
  have h := expect_le_expect (s := univ) (fun x _ ↦ point x)
  rw [← mul_expect,expect_indicator_one,expect_add_distrib,expect_sub_distrib,← mul_expect,
    hmean,Fintype.expect_const] at h
  have hμ : 0 ≤ μ := sum_nonneg fun i _ ↦ by dsimp [p]; positivity
  change (F.dens:ℝ)*(1+μ) ≤ 1
  apply (mul_le_mul_iff_left₀ (show 0 < 1+μ by linarith)).mp
  nlinarith only [h,hsecond]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

def containsEdges (W s : Finset (Sym2 V)) : Finset (outsideMap G W).range :=
  univ.filter fun q ↦ s ⊆ outsideWordSet G W q

/-- For a family of cycle edge sets, both moments can be calculated from
single-event and joint-event probabilities. -/
theorem forest_of_pair_sum (W : Finset (Sym2 V)) (cycles : ι → Finset (Sym2 V))
    (hc : ∀ i, isCycleSet G (cycles i)) (w : ι → ℝ) {μ K : ℝ} (hμ : 0 < μ)
    (hmean : ∑ i, w i * ((containsEdges G W (cycles i)).dens : ℝ) = μ)
    (hpair : ∑ i, ∑ j, (w i * w j) *
      ((containsEdges G W (cycles i) ∩ containsEdges G W (cycles j)).dens : ℝ)
      ≤ 2 * μ^2 + K * μ) :
    forestFraction G W ≤ 1/2 + K/(4*μ) := by
  let A := fun i ↦ containsEdges G W (cycles i)
  have hm : 𝔼 x, score A w x = μ := (score_mean A w).trans hmean
  have h₂ : 𝔼 x, (score A w x)^2 ≤ 2*μ^2+K*μ := by
    rw [score_second]
    exact hpair
  rw [forestFraction_as_density]
  refine event_density_of_moments (forestWords G W) (score A w) hμ ?_ hm h₂
  intro q hq
  unfold score
  apply sum_eq_zero
  intro i _
  have hf := (mem_filter.mp hq).2
  have hn : q ∉ A i := by
    intro h
    exact hf (cycles i) (mem_filter.mp h).2 (hc i)
  simp [hn]

/-- If at most d partners per cycle are exceptional and every other joint
probability is at most twice the product, their total contribution gives
the sparse-family bound in the small-cuts argument. The exceptional
set can include the cycle itself. -/
theorem forest_of_sparse_pairs (W : Finset (Sym2 V)) (cycles : ι → Finset (Sym2 V))
    (hc : ∀ i, isCycleSet G (cycles i)) (bad : ι → Finset ι) (d : ℕ)
    (hbad : ∀ i, (bad i).card ≤ d)
    (hp : ∀ i j, j ∉ bad i →
      ((containsEdges G W (cycles i) ∩ containsEdges G W (cycles j)).dens : ℝ) ≤
        2 * ((containsEdges G W (cycles i)).dens : ℝ) * ((containsEdges G W (cycles j)).dens : ℝ))
    (hμ : 0 < ∑ i, ((containsEdges G W (cycles i)).dens : ℝ)) :
    forestFraction G W ≤ 1/2 + d/(4 * ∑ i, ((containsEdges G W (cycles i)).dens : ℝ)) := by
  rw [forestFraction_as_density]
  refine avoidance_of_sparse_pairs _ _ ?_ bad d hbad hp hμ
  intro i
  exact Finset.disjoint_left.mpr fun _ hf ha ↦
    (mem_filter.mp hf).2 (cycles i) (mem_filter.mp ha).2 (hc i)

end
end PancyclicPaper
