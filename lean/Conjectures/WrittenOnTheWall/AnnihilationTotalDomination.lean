import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-
Written on the Wall II, conjecture 298 (E. DeLaViña): four-cycles and total domination.
The edge-deletion budget follows C. Bujtás and M. Jakovac, Lemma 5(i), Total domination versus
annihilation in cactus graphs and block graphs. The three-edge transversal estimate is due
to V. Chvátal and C. McDiarmid, and independently to Z. Tuza. The sorted-degree cutoff
uses the perspective in M. Jakovac, arXiv:2609.10795. All proofs used below are supplied
in this file. The mixed-rank and bipartite peeling arguments are derived here.
-/

section
namespace DotWOW298

open Finset

theorem chooseWithSmallMean {α : Type*} [DecidableEq α] (f : α → ℕ)
    (X : Finset α) (k : ℕ) (hk : k ≤ X.card) :
    ∃ Y ⊆ X, Y.card = k ∧ X.card * (∑ y ∈ Y, f y) ≤ k * (∑ x ∈ X, f x) := by
  classical
  induction X using Finset.strongInductionOn generalizing k
  rename_i X ih
  cases k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k =>
    obtain ⟨v,hv,hmin⟩ := exists_min_image X f (card_pos.mp (by omega))
    let X' := X.erase v
    have hcard : X'.card + 1 = X.card := by
      rw [← card_insert_of_notMem (notMem_erase v X), insert_erase hv]
    have hsum : (∑ x ∈ X', f x) + f v = ∑ x ∈ X, f x :=
      sum_erase_add _ _ hv
    obtain ⟨Y,hsub,hY,hmean⟩ := ih X' (erase_ssubset hv) k (by omega)
    have hnot : v ∉ Y := fun h => notMem_erase _ _ (hsub h)
    have hs : (∑ x ∈ X' \ Y, f x) + ∑ y ∈ Y, f y = ∑ x ∈ X', f x :=
      sum_sdiff hsub
    have hc : (X' \ Y).card + k = X'.card := by
      simpa [hY] using card_sdiff_add_card_eq_card hsub
    have hlower : (X' \ Y).card * f v ≤ ∑ x ∈ X' \ Y, f x := by
      simpa using sum_le_sum (s := X' \ Y) (fun x hx =>
        hmin x (erase_subset _ _ ((mem_sdiff.mp hx).1)))
    have hcharge : (∑ y ∈ Y, f y) + X'.card * f v ≤
        (∑ x ∈ X', f x) + k * f v := by
      rw [← hc, Nat.add_mul]
      omega
    refine ⟨insert v Y, insert_subset hv (hsub.trans (erase_subset _ _)), ?_, ?_⟩
    · simp [card_insert_of_notMem hnot, hY]
    · rw [sum_insert hnot, ← hcard, ← hsum]
      nlinarith only [hmean, hcharge]

theorem highDegreeBudgetArithmetic (n l s r E m : ℕ)
    (hn : n = l+s+r) (hE : 3*r ≤ E) (hm : 2*m = l+2*s+E) (hw : l+2*s ≤ m) :
    let j := (3*n+2*l+s)/6-(l+s)
    j ≤ r ∧ j * E ≤ r * (m-(l+2*s)) := by
  dsimp only
  let j := (3*n+2*l+s)/6-(l+s)
  change j ≤ r ∧ j * E ≤ r * (m-(l+2*s))
  have hj : j ≤ r := by dsimp [j]; omega
  refine ⟨hj,?_⟩
  by_cases hz : j = 0
  · simp [hz]
  have h₁ : 6*j+(l+2*s) ≤ 3*r := by
    dsimp [j] at hz ⊢
    omega
  have h₂ := Nat.mul_le_mul_right E h₁
  have h₃ := Nat.mul_le_mul_right (l+2*s) hE
  have h₄ : 2*(m-(l+2*s))+(l+2*s) = E := by omega
  have h₅ := congrArg (fun x : ℕ => r*x) h₄
  nlinarith only [h₂,h₃,h₅]

theorem coverBudgetNumerical (n l s p A gamma : ℕ)
    (hlow : (3*n+2*l+s)/6 ≤ A)
    (h₁ : 2*gamma ≤ n+l+p) (h₂ : 4*gamma+p ≤ 2*n+l+s) :
    gamma ≤ A := by omega

theorem binaryBoundAccounting (n l s p t v s₀ k c f b₀ N M B γ : ℕ)
    (hK : 3*k ≤ v+l+t) (hDirty : p ≤ s₀+c)
    (hN : N+2*l+k+3*c ≤ n)
    (hM : M+2*l+v+3*c+f+b₀ ≤ n)
    (hB : B+t+s₀+3*c ≤ s+b₀)
    (hTransversal : 4*γ ≤ 4*(l+k+2*c)+N+M+B) :
    4*γ+p ≤ 2*n+l+s := by omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

def TotalDominating {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, ∃ w ∈ D, G.Adj v w

noncomputable def gamma {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ TotalDominating G D}

noncomputable def annihilation {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  sSup {k : ℕ | ∃ D : Finset V, D.card = k ∧ (∑ x ∈ D, G.degree x) ≤ G.edgeFinset.card}

def FourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

theorem fourCycle_iff_frozen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    FourCycle G ↔ ∃ u v : V, u ≠ v ∧
      2 ≤ (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card := by
  classical
  constructor
  · rintro ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩
    refine ⟨a,c,hac,?_⟩
    exact (one_lt_card.mpr ⟨b, by simp [hab,hbc.symm], d, by simp [hda.symm,hcd],hbd⟩)
  · rintro ⟨a,c,hac,hn⟩
    obtain ⟨b,hb,d,hd,hbd⟩ := one_lt_card.mp (show 1 < #(_ : Finset V) from hn)
    simp only [mem_filter, mem_univ, true_and] at hb hd
    exact ⟨a,b,c,d,hac,hbd,hb.1,hb.2.symm,hd.2,hd.1.symm⟩

theorem gamma_le_card {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (h : TotalDominating G D) : gamma G ≤ D.card :=
  Nat.sInf_le ⟨D,rfl,h⟩

theorem gamma_attained {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ∀ v : V, ∃ w, G.Adj v w) :
    ∃ D : Finset V, D.card = gamma G ∧ TotalDominating G D := by
  let S : Set ℕ := {k | ∃ D : Finset V, D.card = k ∧ TotalDominating G D}
  have hn : S.Nonempty := ⟨_, univ, rfl, fun v => by simpa using h v⟩
  exact Nat.sInf_mem hn

theorem annihilation_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    annihilation G ≤ Fintype.card V := by
  unfold annihilation
  apply csSup_le
  · exact ⟨0, ∅, rfl, by simp⟩
  · rintro k ⟨D,rfl,h⟩
    exact card_le_univ _

theorem annihilation_attained {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    ∃ D : Finset V, D.card = annihilation G ∧ (∑ x ∈ D, G.degree x) ≤ G.edgeFinset.card := by
  let S : Set ℕ :=
    {k | ∃ D : Finset V, D.card = k ∧ (∑ x ∈ D, G.degree x) ≤ G.edgeFinset.card}
  have hn : S.Nonempty := ⟨0, ∅, rfl, by simp⟩
  have hb : BddAbove S := ⟨Fintype.card V, by rintro k ⟨D,rfl,h⟩; exact card_le_univ _⟩
  exact Nat.sSup_mem hn hb

theorem card_le_annihilation {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Finset V}
    (h : (∑ x ∈ D, G.degree x) ≤ G.edgeFinset.card) : D.card ≤ annihilation G := by
  let S : Set ℕ :=
    {k | ∃ E : Finset V, E.card = k ∧ (∑ x ∈ E, G.degree x) ≤ G.edgeFinset.card}
  have hm : D.card ∈ S := ⟨D,rfl,h⟩
  have hb : BddAbove S := ⟨Fintype.card V, by rintro k ⟨E,rfl,hE⟩; exact card_le_univ _⟩
  exact le_csSup hb hm

theorem highDegreeBudget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hPositive : ∀ x : V, 0 < G.degree x) :
    let L := univ.filter (fun x => G.degree x = 1)
    let S := univ.filter (fun x => G.degree x = 2)
    L.card + 2*S.card ≤ G.edgeFinset.card →
      (3*Fintype.card V+2*L.card+S.card)/6 ≤ annihilation G := by
  dsimp only
  let L := univ.filter (fun x => G.degree x = 1)
  let S := univ.filter (fun x => G.degree x = 2)
  let U := L ∪ S
  let H := univ \ U
  let E := ∑ x ∈ H, G.degree x
  let m := G.edgeFinset.card
  change L.card + 2*S.card ≤ m →
    (3*Fintype.card V+2*L.card+S.card)/6 ≤ annihilation G
  intro hBudget
  have hdLS : Disjoint L S := by rw [Finset.disjoint_left]; simp [L,S]; intro x hx; omega
  have hcU : U.card = L.card+S.card := card_union_of_disjoint hdLS
  have hcU' : U.card + H.card = Fintype.card V := by
    simpa [H, Nat.add_comm] using card_sdiff_add_card_eq_card (subset_univ U)
  have hdUH : Disjoint U H := disjoint_sdiff
  have hSumU : (∑ x ∈ U, G.degree x) = L.card+2*S.card := by
    have hL : (∑ x ∈ L, G.degree x) = L.card :=
      calc
        _ = ∑ _x ∈ L, 1 := sum_congr rfl (by simp [L])
        _ = _ := by simp
    have hS : (∑ x ∈ S, G.degree x) = 2*S.card :=
      calc
        _ = ∑ _x ∈ S, 2 := sum_congr rfl (by simp [S])
        _ = _ := by simp [Nat.mul_comm]
    calc
      _ = (∑ x ∈ L, G.degree x) + ∑ x ∈ S, G.degree x := sum_union hdLS
      _ = _ := by rw [hL,hS]
  have hE : 3*H.card ≤ E := by
    rw [Nat.mul_comm]
    simpa [E] using sum_le_sum (s := H) (f := fun _ => 3) (g := fun x => G.degree x) (fun x hx => by
      have hx' := (mem_sdiff.mp hx).2
      simp only [U, L, S, mem_union, mem_filter, mem_univ, true_and, not_or] at hx'
      have := hPositive x
      omega)
  have hSumAll : 2*m = L.card+2*S.card+E := by
    have h := sum_sdiff (f := fun x => G.degree x) (subset_univ U)
    rw [hSumU, G.sum_degrees_eq_twice_card_edges, ← show m = #G.edgeFinset from rfl] at h
    simpa [E,H, Nat.add_comm] using h.symm
  let j := (3*Fintype.card V+2*L.card+S.card)/6-(L.card+S.card)
  have hj : j ≤ H.card ∧ j*E ≤ H.card*(m-(L.card+2*S.card)) :=
    highDegreeBudgetArithmetic (Fintype.card V) L.card S.card H.card E m
      (by omega) hE hSumAll hBudget
  obtain ⟨Y,hYsub,hYcard,hYcost⟩ := chooseWithSmallMean (fun x => G.degree x) H j hj.1
  have hYcost' : (∑ y ∈ Y, G.degree y) ≤ m-(L.card+2*S.card) := by
    by_cases hz : H.card = 0
    · have hYle := Finset.card_mono hYsub
      have hYzero : Y.card = 0 := by omega
      simp [card_eq_zero.mp hYzero]
    have h := hYcost.trans hj.2
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hUY : Disjoint U Y := hdUH.mono_right hYsub
  apply le_trans _ (card_le_annihilation (D := U ∪ Y) (G := G) ?_)
  · rw [card_union_of_disjoint hUY,hcU,hYcard]
    dsimp [j]
    omega
  · rw [sum_union hUY,hSumU]
    change _ ≤ m
    omega

end DotWOW298
end

section
namespace DotWOW298
open Finset

def lowWeight (d : ℕ) : ℕ :=
  if d ≤ 2 then d else 0

theorem lowerLowWeight (d : ℕ) : lowWeight (d+1) ≤ lowWeight d+1 := by
  unfold lowWeight
  split <;> split <;> omega

theorem deletion_preserves_low_cutoff {V : Type*} [Fintype V] [DecidableEq V]
    {f f' : V → ℕ} {u v : V} (hHigh : 3 ≤ f u)
    (hStep : ∀ x, f x = f' x + if x = u ∨ x = v then 1 else 0) (m m' : ℕ)
    (hm : m = m'+1) (hlow : m < ∑ x, lowWeight (f x)) :
    m' < ∑ x, lowWeight (f' x) := by
  classical
  have hp : ∀ x : V, lowWeight (f x) ≤ lowWeight (f' x)+(if x=v then 1 else 0) := by
    intro x
    by_cases hxu : x = u
    · subst x
      simp [lowWeight, show ¬f u ≤ 2 by omega]
    by_cases hxv : x = v
    · subst x
      have hf : f v = f' v+1 := by simpa using hStep v
      simpa [hf] using lowerLowWeight (f' v)
    have hf : f x = f' x := by simpa [hxu,hxv] using hStep x
    simp [hf,hxv]
  have h := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_add_distrib] at h
  have hunit : (∑ x : V, if x=v then 1 else 0) = 1 := by simp
  rw [hunit] at h
  omega

theorem deletion_budget_lifts {V : Type*} [Fintype V] [DecidableEq V]
    {f f' : V → ℕ} {u v : V} {m m' : ℕ}
    (hm : m=m'+1) (hHigh : 3 ≤ f u)
    (hStep : ∀ x, f x = f' x + if x = u ∨ x = v then 1 else 0)
    (hlow : m < ∑ x, lowWeight (f x)) {D : Finset V}
    (hFeasible : (∑ x ∈ D, f' x) ≤ m') :
    ∃ S : Finset V, S.card = D.card ∧ (∑ x ∈ S, f x) ≤ m := by
  classical
  have hsum : (∑ x ∈ D, f x) = (∑ x ∈ D, f' x) +
      (∑ x ∈ D, if x=u ∨ x=v then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (by intros; apply hStep)
  have hweights : (∑ x ∈ D, if x=u ∨ x=v then 1 else 0) ≤
      (∑ x ∈ D, if x=u then 1 else 0) + (∑ x ∈ D, if x=v then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun x _ => by
      by_cases hu : x=u <;> by_cases hv : x=v <;> simp [hu,hv])
  have hbetter : (∑ x ∈ D, f x) ≤ m+1 := by
    simp only [sum_ite_eq'] at hweights
    split at hweights <;> split at hweights <;> omega
  by_cases hfits : (∑ x ∈ D, f x) ≤ m
  · exact ⟨D,rfl,hfits⟩
  have hu : u ∈ D := by
    by_contra hn
    simp only [sum_ite_eq', hn, ↓reduceIte, zero_add] at hweights
    split at hweights <;> omega
  let L := univ.filter (fun x => f x ≤ 2)
  have hL : (∑ x ∈ L, f x) = ∑ x, lowWeight (f x) := by
    rw [sum_filter]
    rfl
  have huL : u ∉ L := by simp [L, show ¬f u ≤ 2 by omega]
  have hmiss : ∃ y ∈ L, y ∉ D := by
    by_contra! hh
    have hb := sum_le_sum_of_subset (f := f) (insert_subset hu hh)
    rw [sum_insert huL, hL] at hb
    omega
  obtain ⟨y,hyL,hyD⟩ := hmiss
  have hy : f y ≤ 2 := (mem_filter.mp hyL).2
  refine ⟨insert y (D.erase u), ?_, ?_⟩
  · rw [card_insert_of_notMem (fun h => hyD (erase_subset _ _ h)), ← card_insert_of_notMem (notMem_erase u D), insert_erase hu]
  · rw [sum_insert (fun h => hyD (erase_subset _ _ h))]
    have hs := sum_erase_add D f hu
    omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem delete_one_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) (x : V) :
    let G' := G.deleteEdges {s(u,v)}
    G.degree x = G'.degree x+(if x=u ∨ x=v then 1 else 0) := by
  classical
  dsimp only
  let G' := G.deleteEdges {s(u,v)}
  change G.degree x = G'.degree x + _
  have hd {x y : V} : G'.Adj x y ↔ G.Adj x y ∧
      ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u)) := by
    simp only [G', deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  have hu : G'.neighborFinset u = (G.neighborFinset u).erase v := by
    ext y
    simp [hd,h.ne, and_comm, eq_comm]
  have hv : G'.neighborFinset v = (G.neighborFinset v).erase u := by
    ext y
    simp [hd,h.ne', and_comm, eq_comm]
  by_cases hx : x=u
  · subst x
    simp only [true_or, ↓reduceIte, ← card_neighborFinset_eq_degree, hu]
    exact (card_erase_add_one (show v ∈ G.neighborFinset u by simpa only [SimpleGraph.mem_neighborFinset] using h)).symm
  by_cases hy : x=v
  · subst x
    simp only [or_true, ↓reduceIte, ← card_neighborFinset_eq_degree, hv]
    exact (card_erase_add_one (show u ∈ G.neighborFinset v by simpa only [SimpleGraph.mem_neighborFinset] using h.symm)).symm
  have hN : G'.neighborFinset x = G.neighborFinset x := by
    ext y
    simp [hd,hx,hy]
  simp [hx,hy,← card_neighborFinset_eq_degree,hN]

theorem delete_one_size {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    let G' := G.deleteEdges {s(u,v)}
    G.edgeFinset.card = G'.edgeFinset.card+1 := by
  classical
  dsimp only
  let G' := G.deleteEdges {s(u,v)}
  change #G.edgeFinset = #G'.edgeFinset + 1
  have he : G'.edgeFinset = G.edgeFinset.erase s(u,v) := by
    ext e
    simp only [mem_edgeFinset, G', edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, mem_erase, and_comm]
  rw [he]
  exact (card_erase_add_one (mem_edgeFinset.mpr h)).symm

theorem low_cutoff_step {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) (hHigh : 3 ≤ G.degree u)
    (hLow : G.edgeFinset.card < ∑ x, lowWeight (G.degree x))
    (hConn : G.Connected) (hNotBridge : ¬G.IsBridge s(u,v)) :
    let G' := G.deleteEdges {s(u,v)}
    G'.Connected ∧ G'.edgeFinset.card < ∑ x, lowWeight (G'.degree x) ∧
      annihilation G' ≤ annihilation G ∧ gamma G ≤ gamma G' := by
  classical
  dsimp only
  let G' := G.deleteEdges {s(u,v)}
  change G'.Connected ∧ #G'.edgeFinset < ∑ x, lowWeight (G'.degree x) ∧ _
  have hConn' := hConn.preconnected.connected_deleteEdges_of_not_isBridge hNotBridge
  have hStep : ∀ x, G.degree x = G'.degree x+(if x=u ∨ x=v then 1 else 0) :=
    fun x => delete_one_degree G h x
  have hM : G.edgeFinset.card = G'.edgeFinset.card+1 := delete_one_size G h
  refine ⟨hConn', deletion_preserves_low_cutoff (u := u) (v := v) hHigh hStep _ _ hM hLow, ?_, ?_⟩
  · obtain ⟨D,hD,hCost⟩ := annihilation_attained (G := G')
    obtain ⟨S,hS,hS'⟩ := deletion_budget_lifts (u := u) (v := v) hM hHigh hStep hLow hCost
    rw [← hD, ← hS]
    exact card_le_annihilation hS'
  · let inst : Nontrivial V := nontrivial_of_ne u v h.ne
    obtain ⟨D,hD,hT⟩ := gamma_attained (G := G') (fun x => by
      have hp := hConn'.preconnected.degree_pos_of_nontrivial x
      rw [← card_neighborFinset_eq_degree] at hp
      obtain ⟨y,hy⟩ := card_pos.mp hp
      exact ⟨y,(G'.mem_neighborFinset x y).mp hy⟩)
    rw [← hD]
    refine gamma_le_card (D := D) (fun x => ?_)
    obtain ⟨y,hy,he⟩ := hT x
    exact ⟨y,hy, (deleteEdges_adj.mp he).1⟩

end DotWOW298
end

section
namespace DotWOW298
open Finset

def IncCovers {α β : Type*} (rel : α → β → Prop) (A : Finset α) (D : Finset β) : Prop :=
  ∀ a ∈ A, ∃ b ∈ D, rel a b

def IncPacking {α β : Type*} (rel : α → β → Prop) (P : Finset α) (B : Finset β) : Prop :=
  ∀ a ∈ P, ∀ a' ∈ P, ∀ b ∈ B, rel a b → rel a' b → a = a'

def TerminalCover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rel : α → β → Prop) [DecidableRel rel] (A : Finset α) (B : Finset β) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B, A'.Nonempty →
    (∀ a ∈ A', 2 ≤ (B'.filter (rel a)).card) →
    (∀ b ∈ B', 2 ≤ (A'.filter (fun a => rel a b)).card) →
    ∃ b ∈ B', ∀ a ∈ A', rel a b

theorem incidencePeel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rel : α → β → Prop) [DecidableRel rel] (A : Finset α) (B : Finset β)
    (hRows : IncCovers rel A B) (hTerminal : TerminalCover rel A B) :
    ∃ D ⊆ B, ∃ P ⊆ A, D.card = P.card ∧ IncCovers rel A D ∧ IncPacking rel P B := by
  classical
  induction A using Finset.strongInductionOn generalizing B
  rename_i A ihA
  induction B using Finset.strongInductionOn
  rename_i B ihB
  by_cases hn : A.Nonempty
  · by_cases one : ∃ a ∈ A, (B.filter (rel a)).card = 1
    · obtain ⟨a,ha,haN⟩ := one
      obtain ⟨b,hb⟩ := card_eq_one.mp haN
      have hba : (b ∈ B ∧ rel a b) := by
        have h : b ∈ B.filter (rel a) := by rw [hb]; simp
        exact mem_filter.mp h
      let A' := A.filter (fun x => ¬rel x b)
      let B' := B.erase b
      have hAsub : A' ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset .., ?_⟩
        intro h
        have h' : a ∈ A' := h ▸ ha
        exact (mem_filter.mp h').2 hba.2
      have hc : IncCovers rel A' B' := by
        intro x hx
        obtain ⟨hxA,hxb⟩ := mem_filter.mp hx
        obtain ⟨y,hy,hr⟩ := hRows x hxA
        exact ⟨y,mem_erase.mpr ⟨fun h => hxb (h ▸ hr),hy⟩,hr⟩
      have ht : TerminalCover rel A' B' := by
        intro A'' hA'' B'' hB'' hAn hAR hBC
        exact hTerminal A'' (hA''.trans (filter_subset ..)) B''
          (hB''.trans (erase_subset ..)) hAn hAR hBC
      obtain ⟨D,hD,P,hP,hcard,hcov,hpack⟩ := ihA A' hAsub B' hc ht
      have hbD : b ∉ D := fun h => notMem_erase _ _ (hD h)
      have haP : a ∉ P := fun h => (mem_filter.mp (hP h)).2 hba.2
      refine ⟨insert b D, insert_subset hba.1 (hD.trans (erase_subset ..)),
        insert a P, insert_subset ha (hP.trans (filter_subset ..)), ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hbD, card_insert_of_notMem haP,hcard]
      · intro x hx
        by_cases hxb : rel x b
        · exact ⟨b,mem_insert_self ..,hxb⟩
        · obtain ⟨y,hy,hr⟩ := hcov x (mem_filter.mpr ⟨hx,hxb⟩)
          exact ⟨y,mem_insert_of_mem hy,hr⟩
      · have huniq : ∀ y ∈ B, rel a y → y=b := by
          intro y hy hyr
          have h : y ∈ B.filter (rel a) := mem_filter.mpr ⟨hy,hyr⟩
          rwa [hb,mem_singleton] at h
        intro x hx z hz y hy hxy hzy
        rcases mem_insert.mp hx with rfl | hxP
        · rcases mem_insert.mp hz with rfl | hzP
          · rfl
          · have hyb := huniq y hy hxy
            exact False.elim ((mem_filter.mp (hP hzP)).2 (hyb ▸ hzy))
        · rcases mem_insert.mp hz with rfl | hzP
          · have hyb := huniq y hy hzy
            exact False.elim ((mem_filter.mp (hP hxP)).2 (hyb ▸ hxy))
          · by_cases hyb : y=b
            · exact False.elim ((mem_filter.mp (hP hxP)).2 (hyb ▸ hxy))
            · exact hpack x hxP z hzP y (mem_erase.mpr ⟨hyb,hy⟩) hxy hzy
    · have hMany : ∀ a ∈ A, 2 ≤ (B.filter (rel a)).card := by
        intro a ha
        obtain ⟨b,hb,hr⟩ := hRows a ha
        have hp : 0 < (B.filter (rel a)).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hr⟩⟩
        have hn' : (B.filter (rel a)).card ≠ 1 := fun h => one ⟨a,ha,h⟩
        omega
      by_cases small : ∃ b ∈ B, (A.filter (fun a => rel a b)).card ≤ 1
      · obtain ⟨b,hb,hbsmall⟩ := small
        let B' := B.erase b
        have hc : IncCovers rel A B' := by
          intro a ha
          obtain ⟨y,hy,hyneq⟩ := exists_mem_ne (hMany a ha) b
          exact ⟨y,mem_erase.mpr ⟨hyneq,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2⟩
        have ht : TerminalCover rel A B' := by
          intro A'' hA'' B'' hB'' hAn hAR hBC
          exact hTerminal A'' hA'' B'' (hB''.trans (erase_subset ..)) hAn hAR hBC
        obtain ⟨D,hD,P,hP,hcard,hCov,hPack⟩ := ihB B' (erase_ssubset hb) hc ht
        refine ⟨D,hD.trans (erase_subset ..),P,hP,hcard,hCov,?_⟩
        intro x hx z hz y hy hxy hzy
        by_cases hyb : y=b
        · subst y
          exact card_le_one.mp hbsmall x (mem_filter.mpr ⟨hP hx,hxy⟩)
            z (mem_filter.mpr ⟨hP hz,hzy⟩)
        · exact hPack x hx z hz y (mem_erase.mpr ⟨hyb,hy⟩) hxy hzy
      · have hMany' : ∀ b ∈ B, 2 ≤ (A.filter (fun a => rel a b)).card := by
          intro b hb
          have hn' : ¬ (A.filter (fun a => rel a b)).card ≤ 1 := fun h => small ⟨b,hb,h⟩
          omega
        obtain ⟨b,hb,hall⟩ := hTerminal A subset_rfl B subset_rfl hn hMany hMany'
        obtain ⟨a,ha⟩ := hn
        exact ⟨{b},singleton_subset_iff.mpr hb,{a},singleton_subset_iff.mpr ha,by simp,
          fun x hx => ⟨b,mem_singleton_self b,hall x hx⟩,
          fun x hx z hz _ _ _ _ => (mem_singleton.mp hx).trans (mem_singleton.mp hz).symm⟩
  · have hA : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst A
    exact ⟨∅,empty_subset _,∅,empty_subset _,rfl,by simp [IncCovers],by simp [IncPacking]⟩

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

def LeafCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (univ.filter (fun x => G.degree x = 1)).card

theorem openPacking_degree_budget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) (hpos : ∀ x : V, 0 < G.degree x)
    (hpack : IncPacking G.Adj P univ) :
    2*P.card ≤ Fintype.card V + LeafCount G := by
  classical
  have hDisj : (P : Set V).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro a ha b hb hab
    change Disjoint (G.neighborFinset a) (G.neighborFinset b)
    rw [Finset.disjoint_left]
    intro y hay hby
    exact hab (hpack a ha b hb y (mem_univ _) ((G.mem_neighborFinset a y).mp hay)
      ((G.mem_neighborFinset b y).mp hby))
  have hn := card_le_univ (P.biUnion (fun x => G.neighborFinset x))
  rw [card_biUnion hDisj] at hn
  simp only [card_neighborFinset_eq_degree] at hn
  let L := P.filter (fun x => G.degree x = 1)
  let Q := P.filter (fun x => G.degree x ≠ 1)
  have hLc : L.card ≤ LeafCount G := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hsum := sum_filter_add_sum_filter_not P (fun x => G.degree x = 1) (fun x => G.degree x)
  change (∑ x ∈ L, G.degree x) + (∑ x ∈ Q, G.degree x) = _ at hsum
  have hL : (∑ x ∈ L, G.degree x) = L.card := calc
    _ = ∑ _x ∈ L, 1 := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
    _ = _ := by simp
  have hQ : 2*Q.card ≤ (∑ x ∈ Q, G.degree x) := by
    rw [Nat.mul_comm]
    simpa using sum_le_sum (s := Q) (f := fun _ => 2) (g := fun x => G.degree x) (fun x hx => by
      have hp := hpos x
      have hne := (mem_filter.mp hx).2
      omega)
  have hcard : L.card+Q.card = P.card := card_filter_add_card_filter_not (fun x => G.degree x = 1)
  omega

theorem bipartite_incidence_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hG : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hpos : ∀ x : V, 0 < G.degree x)
    (hT₁ : TerminalCover G.Adj A B) (hT₂ : TerminalCover G.Adj B A) :
    2*gamma G ≤ Fintype.card V + LeafCount G := by
  classical
  have hNeighbor : ∀ x : V, ∃ y, G.Adj x y := fun x => by
    have hp := hpos x
    rw [← card_neighborFinset_eq_degree] at hp
    obtain ⟨y,hy⟩ := card_pos.mp hp
    exact ⟨y,(G.mem_neighborFinset x y).mp hy⟩
  have hCoverAB : IncCovers G.Adj A B := fun x hx => by
    obtain ⟨y,hy⟩ := hNeighbor x
    exact ⟨y,hG.mem_of_mem_adj hx hy,hy⟩
  have hCoverBA : IncCovers G.Adj B A := fun x hx => by
    obtain ⟨y,hy⟩ := hNeighbor x
    exact ⟨y,hG.symm.mem_of_mem_adj hx hy,hy⟩
  obtain ⟨D₁,hD₁,P₁,hP₁,hc₁,hd₁,hp₁⟩ := incidencePeel G.Adj A B hCoverAB hT₁
  obtain ⟨D₂,hD₂,P₂,hP₂,hc₂,hd₂,hp₂⟩ := incidencePeel G.Adj B A hCoverBA hT₂
  have hDisj : Disjoint A B := by exact_mod_cast hG.disjoint
  have hD : TotalDominating G (D₁ ∪ D₂) := by
    intro x
    obtain ⟨y,hy⟩ := hNeighbor x
    rcases hG.mem_of_adj hy with h | h
    · obtain ⟨z,hz,hxz⟩ := hd₁ x h.1
      exact ⟨z,mem_union_left _ hz,hxz⟩
    · obtain ⟨z,hz,hxz⟩ := hd₂ x h.1
      exact ⟨z,mem_union_right _ hz,hxz⟩
  have hP : IncPacking G.Adj (P₁ ∪ P₂) univ := by
    intro x hx y hy z _ hxz hyz
    rcases mem_union.mp hx with h₁ | h₂ <;> rcases mem_union.mp hy with h₁' | h₂'
    · exact hp₁ x h₁ y h₁' z (hG.mem_of_mem_adj (hP₁ h₁) hxz) hxz hyz
    · exact False.elim (Finset.disjoint_left.mp hDisj
        (hG.symm.mem_of_mem_adj (hP₂ h₂') hyz) (hG.mem_of_mem_adj (hP₁ h₁) hxz))
    · exact False.elim (Finset.disjoint_left.mp hDisj
        (hG.symm.mem_of_mem_adj (hP₂ h₂) hxz) (hG.mem_of_mem_adj (hP₁ h₁') hyz))
    · exact hp₂ x h₂ y h₂' z (hG.symm.mem_of_mem_adj (hP₂ h₂) hxz) hxz hyz
  have hc : (D₁ ∪ D₂).card = (P₁ ∪ P₂).card := by
    rw [card_union_of_disjoint (hDisj.symm.mono hD₁ hD₂),
      card_union_of_disjoint (hDisj.mono hP₁ hP₂),hc₁,hc₂]
  have hg := gamma_le_card hD
  have hb := openPacking_degree_budget G (P₁ ∪ P₂) hpos hP
  omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem induced_union_min_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V)
    (hA : ∀ a ∈ A, 2 ≤ (B.filter (G.Adj a)).card)
    (hB : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card) :
    ∀ v : ((A ∪ B : Finset V) : Set V),
      2 ≤ (G.induce ((A ∪ B : Finset V) : Set V)).degree v := by
  classical
  let X : Set V := ((A ∪ B : Finset V) : Set V)
  let J := G.induce X
  intro v
  change 2 ≤ J.degree v
  rw [← card_neighborFinset_eq_degree]
  let map (y : V) : X := if hy : y ∈ X then ⟨y,hy⟩ else v
  have haux (S : Finset V) (hs : S ⊆ A ∪ B) (hRel : ∀ x ∈ S, G.Adj v x) :
      S.card ≤ (J.neighborFinset v).card := by
    apply card_le_card_of_injOn map
    · intro y hy
      have hyX : y ∈ X := hs hy
      have hyAdj : J.Adj v (map y) := by
        simp only [J, induce_adj, map, dite_eq_left hyX]
        exact hRel _ hy
      exact (J.mem_neighborFinset _ _).mpr hyAdj
    · intro y hy z hz h
      have hyX : y ∈ X := hs hy
      have hzX : z ∈ X := hs hz
      simpa only [map, dite_eq_left hyX, dite_eq_left hzX] using congrArg Subtype.val h
  rcases mem_union.mp v.property with hvA | hvB
  · exact (hA v hvA).trans (haux _ (fun x hx => mem_union_right _ (mem_filter.mp hx).1)
      (fun x hx => (mem_filter.mp hx).2))
  · exact (hB v hvB).trans (haux _ (fun x hx => mem_union_left _ (mem_filter.mp hx).1)
      (fun x hx => (mem_filter.mp hx).2.symm))

theorem exists_cycle_of_min_two {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hDeg : ∀ x : V, 2 ≤ G.degree x) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle := by
  apply G.exists_isCycle_of_card_le
  rw [← Fintype.card_eq_nat_card]
  have hd : (∑ _x : V, 2) ≤ ∑ x, G.degree x := sum_le_sum (fun x _ => hDeg x)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hd
  rw [G.sum_degrees_eq_twice_card_edges] at hd
  have he : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [he]
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hd) (by decide : 0 < 2)

theorem acyclic_terminal_cover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hG : G.IsAcyclic) :
    TerminalCover G.Adj A B := by
  classical
  intro A' _ B' _ hA' hA hB
  let X : Set V := ((A' ∪ B' : Finset V) : Set V)
  let J := G.induce X
  let inst : Nonempty X := ⟨⟨hA'.choose,mem_union_left _ hA'.choose_spec⟩⟩
  have hAcy : J.IsAcyclic := hG.induce X
  obtain ⟨x,p,hp⟩ := exists_cycle_of_min_two J (induced_union_min_two G A' B' hA hB)
  exact False.elim (hAcy p hp)

theorem tree_domination_budget {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsTree) :
    2*gamma G ≤ Fintype.card V + LeafCount G := by
  classical
  obtain ⟨A,B,hAB⟩ := isBipartite_iff_exists_isBipartiteWith.mp h.isBipartite
  let A' := A.toFinset
  let B' := B.toFinset
  have hAB' : G.IsBipartiteWith (A' : Set V) (B' : Set V) := by simpa [A',B']
  exact bipartite_incidence_degree_bound G hAB'
    (fun x => h.connected.preconnected.degree_pos_of_nontrivial x)
    (acyclic_terminal_cover G h.isAcyclic) (acyclic_terminal_cover G h.isAcyclic)

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem lowWeight_partition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x, lowWeight (G.degree x)) = LeafCount G +
      2*(univ.filter (fun x => G.degree x = 2)).card := by
  classical
  have h (x : V) : lowWeight (G.degree x) = (if G.degree x = 1 then 1 else 0) +
      (if G.degree x = 2 then 2 else 0) := by
    unfold lowWeight
    split <;> split <;> split <;> omega
  simp_rw [h]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  simp [LeafCount, Nat.mul_comm]

theorem leaf_count_budget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : G.Connected) (hn : 2 < Fintype.card V) :
    LeafCount G ≤ G.edgeFinset.card := by
  classical
  have hN := hC.card_vert_le_card_edgeSet_add_one
  rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, ← Set.toFinset_card] at hN
  change Fintype.card V ≤ G.edgeFinset.card+1 at hN
  have hU : LeafCount G ≤ Fintype.card V := card_le_univ _
  by_cases hAll : LeafCount G = Fintype.card V
  · have hEq : (univ.filter (fun x => G.degree x = 1)) = (univ : Finset V) := by
      apply eq_of_subset_of_card_le (filter_subset ..)
      exact hAll.ge
    have hDeg : ∀ x : V, G.degree x = 1 := fun x =>
      (mem_filter.mp (hEq ▸ mem_univ x : x ∈ univ.filter _)).2
    have hS : Fintype.card V = 2*G.edgeFinset.card := calc
      _ = ∑ x : V, G.degree x := by simp [hDeg]
      _ = _ := G.sum_degrees_eq_twice_card_edges
    have hBad (n m : ℕ) (hN : n ≤ m+1) (hS : n = 2*m) (hn : 2 < n) : False := by omega
    exact False.elim (hBad _ _ hN hS hn)
  · have hCut (l n m : ℕ) (hN : n ≤ m+1) (hLt : l ≤ n) (hNe : l ≠ n) : l ≤ m := by omega
    exact hCut _ _ _ hN hU hAll

theorem low_cutoff_annihilation_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : G.Connected) (hn : 2 < Fintype.card V)
    (hLow : G.edgeFinset.card < ∑ x, lowWeight (G.degree x)) :
    (G.edgeFinset.card + LeafCount G)/2 ≤ annihilation G := by
  classical
  rw [lowWeight_partition G] at hLow
  let L := univ.filter (fun x => G.degree x = 1)
  let S := univ.filter (fun x => G.degree x = 2)
  let j := (G.edgeFinset.card - L.card)/2
  have hLeaf : L.card ≤ G.edgeFinset.card := leaf_count_budget G hC hn
  change G.edgeFinset.card < L.card + 2*S.card at hLow
  have hj : j ≤ S.card := by dsimp [j]; omega
  obtain ⟨X,hX,hXc⟩ := exists_subset_card_eq hj
  have hDj : Disjoint L X := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp (hX hy)).2
    omega
  have hCard : (L∪X).card = (G.edgeFinset.card + LeafCount G)/2 := by
    rw [card_union_of_disjoint hDj,hXc]
    change L.card + j = (G.edgeFinset.card+L.card)/2
    dsimp only [j]
    omega
  rw [← hCard]
  apply card_le_annihilation
  rw [sum_union hDj]
  have h₁ : (∑ x ∈ L, G.degree x) = L.card := calc
    _ = ∑ _x ∈ L, 1 := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
    _ = _ := by simp
  have h₂ : (∑ x ∈ X, G.degree x) = 2*j := calc
    _ = ∑ _x ∈ X, 2 := sum_congr rfl (fun x hx => (mem_filter.mp (hX hx)).2)
    _ = _ := by simp [hXc, Nat.mul_comm]
  rw [h₁,h₂]
  dsimp only [j]
  omega

theorem tree_low_cutoff {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsTree) (hn : 2 < Fintype.card V)
    (hLow : G.edgeFinset.card < ∑ x, lowWeight (G.degree x)) :
    gamma G ≤ annihilation G+1 := by
  have h₁ := tree_domination_budget G h
  have h₂ := low_cutoff_annihilation_lower G h.connected hn hLow
  have h₃ := h.card_edgeFinset
  omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

def CycleVertices {V : Type*} (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ {x : V} (p : G.Walk x x), p.IsCycle → ∀ y : V, y ∈ p.support ↔ y ∈ Q

theorem cycle_edge_routes {V : Type*} (G : SimpleGraph V) {u v x : V}
    (p : G.Walk x x) (hp : p.IsCycle) (he : s(u,v) ∈ p.edges) :
    ∃ q : (G.deleteEdges {s(u,v)}).Path v u, ∀ y, y ∈ p.support ↔ y ∈ q.val.support := by
  classical
  have hu := p.fst_mem_support_of_mem_edges he
  let c := p.rotate u hu
  have hc : c.IsCycle := hp.rotate _
  have hs : s(u,v) ∈ c.edges := (p.rotate_edges u hu).mem_iff.mpr he
  obtain ⟨d,hd,hdv,hz⟩ : ∃ d : G.Walk u u, d.IsCycle ∧ v = d.snd ∧
      ∀ y, y ∈ p.support ↔ y ∈ d.support := by
    rcases hc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hs with h | h
    · exact ⟨c,hc,h,fun y => (p.mem_support_rotate_iff u hu).symm⟩
    · refine ⟨c.reverse,hc.reverse,h.trans (c.snd_reverse).symm,?_⟩
      intro y
      simpa only [Walk.support_reverse, List.mem_reverse] using
        (p.mem_support_rotate_iff (w := y) u hu).symm
  subst v
  have hdt : (Walk.cons (d.adj_snd hd.not_nil) d.tail).IsCycle := by
    rw [d.cons_tail_eq hd.not_nil]
    exact hd
  obtain ⟨htp,hte⟩ := (Walk.cons_isCycle_iff d.tail _).mp hdt
  let q := d.tail.toDeleteEdge _ hte
  have hMap : q.mapLe (G.deleteEdges_le {s(u,d.snd)}) = d.tail := by simp [q,Walk.toDeleteEdge]
  have hQ : q.IsPath := (Walk.isPath_mapLe _).mp (hMap ▸ htp)
  refine ⟨⟨q,hQ⟩, fun y => (hz y).trans ?_⟩
  have hSup : q.support = d.tail.support := by
    rw [← hMap, Walk.support_mapLe_eq_support]
  rw [hSup]
  conv_lhs => rw [← d.cons_tail_eq hd.not_nil, Walk.support_cons, List.mem_cons]
  exact or_iff_right_of_imp (fun hy => hy ▸ d.tail.end_mem_support)

theorem acyclic_delete_edge_cycle_mem {V : Type*} (G : SimpleGraph V) {e : Sym2 V}
    (hA : (G.deleteEdges {e}).IsAcyclic) {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    e ∈ p.edges := by
  classical
  by_contra hNot
  let q := p.toDeleteEdge e hNot
  have hMap : q.mapLe (G.deleteEdges_le {e}) = p := by simp [q,Walk.toDeleteEdge]
  exact hA q ((Walk.isCycle_mapLe _).mp (hMap ▸ hp))

theorem one_edge_acyclic_cycle_vertices {V : Type*} (G : SimpleGraph V) {u v z : V}
    (hA : (G.deleteEdges {s(u,v)}).IsAcyclic) (c : G.Walk z z) (hc : c.IsCycle)
    (Q : Finset V) (hQ : ∀ y, y ∈ c.support ↔ y ∈ Q) :
    CycleVertices G Q := by
  intro x p hp y
  obtain ⟨q,hq⟩ := cycle_edge_routes G p hp (acyclic_delete_edge_cycle_mem G hA p hp)
  obtain ⟨r,hr⟩ := cycle_edge_routes G c hc (acyclic_delete_edge_cycle_mem G hA c hc)
  have hEq : q = r := (hA.subsingleton_path v u).elim q r
  exact (hq y).trans (hEq ▸ (hr y).symm.trans (hQ y))

theorem explicit_square_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    let p := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
    p.IsCycle ∧ ∀ x, x ∈ p.support ↔ x ∈ ({a,b,c,d} : Finset V) := by
  dsimp only
  have h₁ := hab.ne
  have h₂ := hbc.ne
  have h₃ := hcd.ne
  have h₄ := hda.ne
  constructor
  · rw [Walk.cons_isCycle_iff,Walk.isPath_def]
    simp [h₁, h₂, h₃, h₄, hac, hbd, Ne.symm]
  · intro x
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false, mem_insert, mem_singleton]
    tauto

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem degree_eq_two_of_delete_acyclic {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V)
    (hA : (G.deleteEdges {e}).IsAcyclic) (hTwo : ∀ x : V, 2 ≤ G.degree x) :
    ∀ x : V, G.degree x = 2 := by
  classical
  let J := G.deleteEdges {e}
  have hJ := hA.ncard_edgeSet_add_one_le_card
  rw [← Fintype.card_eq_nat_card, Set.ncard_eq_toFinset_card'] at hJ
  change J.edgeFinset.card+1 ≤ Fintype.card V at hJ
  have hCount : G.edgeFinset.card ≤ J.edgeFinset.card+1 := by
    have hJ' : J.edgeFinset = G.edgeFinset \ {e} := by
      ext f
      simp [J,edgeSet_deleteEdges]
    rw [hJ']
    have h := le_card_sdiff ({e} : Finset (Sym2 V)) G.edgeFinset
    rw [card_singleton] at h
    omega
  have hS := G.sum_degrees_eq_twice_card_edges
  have hBound : (∑ v, G.degree v) ≤ ∑ _v : V, (2 : ℕ) := by
    rw [hS, sum_const, card_univ, nsmul_eq_mul]
    exact (Nat.mul_le_mul_left 2 (hCount.trans hJ)).trans_eq (Nat.mul_comm _ _)
  intro x
  have hEq := (sum_eq_sum_iff_of_le (fun v _ => hTwo v)).mp
    (le_antisymm (sum_le_sum fun v _ => hTwo v) hBound)
  exact (hEq x (mem_univ _)).symm

theorem induced_min_two_degree_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hA : (G.deleteEdges {s(u,v)}).IsAcyclic)
    (X : Set V) [Fintype X] [Nonempty X] (hTwo : ∀ x : X, 2 ≤ (G.induce X).degree x) :
    ∀ x : X, (G.induce X).degree x = 2 := by
  classical
  let J := G.induce X
  by_cases hM : u ∈ X ∧ v ∈ X
  · let U : X := ⟨u,hM.1⟩
    let W : X := ⟨v,hM.2⟩
    let f : (J.deleteEdges {s(U,W)}) →g (G.deleteEdges {s(u,v)}) :=
      ⟨Subtype.val, by
        intro x y h
        have h' := deleteEdges_adj.mp h
        refine deleteEdges_adj.mpr ⟨h'.1,fun hm => h'.2 ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm ⊢
        exact hm.elim (fun h => Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
          (fun h => Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)⟩
    exact degree_eq_two_of_delete_acyclic J s(U,W) (hA.comap f Subtype.val_injective) hTwo
  · let f : J →g (G.deleteEdges {s(u,v)}) :=
      ⟨Subtype.val, by
        intro x y h
        refine deleteEdges_adj.mpr ⟨h,fun hm => hM ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        exact hm.elim (fun h => ⟨h.1 ▸ x.2,h.2 ▸ y.2⟩) (fun h => ⟨h.2 ▸ y.2,h.1 ▸ x.2⟩)⟩
    have hAcy := hA.comap f Subtype.val_injective
    obtain ⟨z,p,hp⟩ := exists_cycle_of_min_two J hTwo
    exact False.elim (hAcy p hp)

theorem square_terminal_cover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hAcy : (G.deleteEdges {s(u,v)}).IsAcyclic)
    {Q : Finset V} (hQ : Q.card = 4) (hCycles : CycleVertices G Q)
    {A B : Finset V} (hAB : Disjoint A B) :
    TerminalCover G.Adj A B := by
  classical
  intro A' hA's B' hB's hAN hA hB
  let S := A'∪B'
  let X : Set V := (S : Set V)
  let J := G.induce X
  let inst : Nonempty X := ⟨⟨hAN.choose,mem_union_left _ hAN.choose_spec⟩⟩
  have hDeg : ∀ x : X, J.degree x = 2 :=
    induced_min_two_degree_two G hAcy X (induced_union_min_two G A' B' hA hB)
  have hJcyc : J.IsCycles := by
    intro x _
    rw [ncard_neighborSet, hDeg]
  let j : J →g G := ⟨Subtype.val,fun h => h⟩
  have hSX : S ⊆ Q := by
    intro x hx
    let xx : X := ⟨x,hx⟩
    have hPos : 0 < (J.neighborFinset xx).card := by
      rw [card_neighborFinset_eq_degree,hDeg]
      decide
    obtain ⟨w,hw⟩ := card_pos.mp hPos
    have hNonempty : (J.neighborSet xx).Nonempty :=
      ⟨w,(J.mem_neighborFinset _ _).mp hw⟩
    have hOwn : xx ∈ (J.connectedComponentMk xx).supp := rfl
    obtain ⟨p,hp,_⟩ :=
      hJcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hOwn hNonempty
    exact (hCycles (p.map j) (hp.map (f := j) Subtype.val_injective) x).mp
      (by
        change j xx ∈ (p.map j).support
        rw [Walk.support_map]
        exact List.mem_map.mpr ⟨xx,p.start_mem_support,rfl⟩)
  have hS := card_le_card hSX
  have hD := hAB.mono hA's hB's
  change (A'∪B').card ≤ Q.card at hS
  rw [card_union_of_disjoint hD,hQ] at hS
  have hB' : 2 ≤ B'.card := (hA hAN.choose hAN.choose_spec).trans (card_filter_le ..)
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < B'.card)
  have hRows : (A'.filter (fun a => G.Adj a b)).card ≥ A'.card := by
    have h := hB b hb
    omega
  have hEq := eq_of_subset_of_card_le (filter_subset (fun a => G.Adj a b) A') hRows
  refine ⟨b,hb,fun a ha => ?_⟩
  have hm : a ∈ A'.filter (fun a => G.Adj a b) := by rwa [hEq]
  exact (mem_filter.mp hm).2

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem four_cycle_low_cutoff_from_edge_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : G.Connected) (hn : 2 < Fintype.card V)
    (hLow : G.edgeFinset.card < ∑ x, lowWeight (G.degree x))
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hA : (G.deleteEdges {s(a,b)}).IsAcyclic) :
    gamma G ≤ annihilation G := by
  classical
  let T := G.deleteEdges {s(a,b)}
  let p := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  let Q : Finset V := {a,b,c,d}
  have hp : p.IsCycle := (explicit_square_walk hac hbd hab hbc hcd hda).1
  have hQsp : ∀ x, x ∈ p.support ↔ x ∈ Q := (explicit_square_walk hac hbd hab hbc hcd hda).2
  have hQ : Q.card = 4 := by
    have h₁ := hab.ne
    have h₂ := hbc.ne
    have h₃ := hcd.ne
    have h₄ := hda.ne'
    simp [Q, card_insert_of_notMem, h₁,h₂,h₃,h₄,hac,hbd]
  have he : s(a,b) ∈ p.edges := by simp [p]
  have hNot : ¬G.IsBridge s(a,b) := fun h => h.notMem_edges_of_isCycle hp he
  have hT : T.IsTree := ⟨hC.preconnected.connected_deleteEdges_of_not_isBridge hNot,hA⟩
  obtain ⟨X,Y,hXY⟩ := isBipartite_iff_exists_isBipartiteWith.mp hT.isBipartite
  have hdaT : T.Adj d a := by
    refine deleteEdges_adj.mpr ⟨hda,?_⟩
    simp [hda.ne, hbd, Ne.symm]
  have hcdT : T.Adj c d := by
    refine deleteEdges_adj.mpr ⟨hcd,?_⟩
    simp [hac, hbd, hda.ne, Ne.symm]
  have hbcT : T.Adj b c := by
    refine deleteEdges_adj.mpr ⟨hbc,?_⟩
    simp [hbc.ne, hab.ne, hac, Ne.symm]
  have habXY : a ∈ X ∧ b ∈ Y ∨ a ∈ Y ∧ b ∈ X := by
    rcases hXY.mem_of_adj hdaT.symm with h | h
    · exact Or.inl ⟨h.1,hXY.mem_of_mem_adj (hXY.symm.mem_of_mem_adj h.2 hcdT.symm) hbcT.symm⟩
    · exact Or.inr ⟨h.1,hXY.symm.mem_of_mem_adj (hXY.mem_of_mem_adj h.2 hcdT.symm) hbcT.symm⟩
  have hG : G.IsBipartiteWith X Y := by
    refine ⟨hXY.disjoint,?_⟩
    intro u v huv
    by_cases hs : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact habXY
      · exact habXY.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    · exact hXY.mem_of_adj (deleteEdges_adj.mpr ⟨huv,fun h => hs (Set.mem_singleton_iff.mp h)⟩)
  let X' := X.toFinset
  let Y' := Y.toFinset
  have hG' : G.IsBipartiteWith (X' : Set V) (Y' : Set V) := by simpa [X',Y']
  have hDisj : Disjoint X' Y' := by exact_mod_cast hG'.disjoint
  have hCycles : CycleVertices G Q := one_edge_acyclic_cycle_vertices G hA p hp Q hQsp
  let inst : Nontrivial V := nontrivial_of_ne a b hab.ne
  have hUpper := bipartite_incidence_degree_bound G hG' (fun x => hC.preconnected.degree_pos_of_nontrivial x)
    (square_terminal_cover G hA hQ hCycles hDisj)
    (square_terminal_cover G hA hQ hCycles hDisj.symm)
  have hLower := low_cutoff_annihilation_lower G hC hn hLow
  have hm := delete_one_size G hab
  have hn₁ := hT.card_edgeFinset
  have hmEq : G.edgeFinset.card = Fintype.card V := by
    change G.edgeFinset.card = T.edgeFinset.card+1 at hm
    omega
  omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem connected_closed_set {V : Type*} {G : SimpleGraph V} (hC : G.Connected)
    {S : Set V} (hN : S.Nonempty) (hClosed : ∀ {u v}, u ∈ S → G.Adj u v → v ∈ S) :
    ∀ x : V, x ∈ S := by
  obtain ⟨u,hu⟩ := hN
  intro x
  have h := (G.reachable_iff_reflTransGen u x).mp (hC u x)
  induction h with
  | refl => exact hu
  | tail h₁ h₂ ih => exact hClosed ih h₂

theorem cycle_degree_low_all_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V} (p : G.Walk z z) (hp : p.IsCycle)
    {x : V} (hx : x ∈ p.support) (hl : G.degree x ≤ 2) :
    G.degree x = 2 ∧ ∀ {y : V}, G.Adj x y → s(x,y) ∈ p.edges := by
  classical
  let J := p.toSubgraph.spanningCoe
  have hJ : J.degree x = 2 := by
    rw [← ncard_neighborSet, Subgraph.neighborSet_spanningCoe]
    exact hp.ncard_neighborSet_toSubgraph_eq_two hx
  have hs : J.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    exact (G.mem_neighborFinset _ _).mpr (p.toSubgraph.spanningCoe_le ((J.mem_neighborFinset _ _).mp hy))
  have hcard : (G.neighborFinset x).card ≤ (J.neighborFinset x).card := by
    simp only [card_neighborFinset_eq_degree, hJ]
    exact hl
  have hEq := eq_of_subset_of_card_le hs hcard
  have hDeg : G.degree x = 2 := by
    have h := congrArg Finset.card hEq
    simpa only [card_neighborFinset_eq_degree,hJ] using h.symm
  refine ⟨hDeg,?_⟩
  intro y hy
  have hyJ : y ∈ J.neighborFinset x := by rw [hEq]; exact (G.mem_neighborFinset _ _).mpr hy
  exact Walk.adj_toSubgraph_iff_mem_edges.mp ((J.mem_neighborFinset _ _).mp hyJ)

theorem cycle_has_high_or_all_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : G.Connected) {z : V}
    (p : G.Walk z z) (hp : p.IsCycle) :
    (∃ x ∈ p.support, 3 ≤ G.degree x) ∨ ∀ x : V, G.degree x = 2 := by
  classical
  by_cases h : ∃ x ∈ p.support, 3 ≤ G.degree x
  · exact Or.inl h
  · have hl : ∀ x ∈ p.support, G.degree x ≤ 2 := by
      intro x hx
      have h' : ¬3 ≤ G.degree x := fun he => h ⟨x,hx,he⟩
      omega
    have hAll : ∀ x, x ∈ p.support := connected_closed_set hC (S := {x | x ∈ p.support}) ⟨z,p.start_mem_support⟩
      (fun hx he => p.snd_mem_support_of_mem_edges
        ((cycle_degree_low_all_neighbors G p hp hx (hl _ hx)).2 he))
    exact Or.inr (fun x => (cycle_degree_low_all_neighbors G p hp (hAll x) (hl _ (hAll x))).1)

theorem gamma_mono_down {V : Type*} [Fintype V] {H G : SimpleGraph V} (h : H ≤ G)
    (hN : ∀ x : V, ∃ y, H.Adj x y) :
    gamma G ≤ gamma H := by
  obtain ⟨D,hD,hTotal⟩ := gamma_attained hN
  rw [← hD]
  exact gamma_le_card (fun x => by
    obtain ⟨y,hy,hy'⟩ := hTotal x
    exact ⟨y,hy,h hy'⟩)

theorem two_regular_low_cutoff {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : G.Connected) (hn : 2 < Fintype.card V)
    (hLow : G.edgeFinset.card < ∑ x, lowWeight (G.degree x)) (hTwo : ∀ x : V, G.degree x = 2) :
    gamma G ≤ annihilation G+1 := by
  classical
  obtain ⟨T,hTG,hT⟩ := hC.exists_isTree_le
  have hPosT : ∀ x : V, 0 < T.degree x := fun x => hT.preconnected.degree_pos_of_nontrivial x
  have hNT : ∀ x : V, ∃ y, T.Adj x y := fun x => by
    have hx := hPosT x
    rw [← card_neighborFinset_eq_degree] at hx
    obtain ⟨y,hy⟩ := card_pos.mp hx
    exact ⟨y,(T.mem_neighborFinset _ _).mp hy⟩
  have hBoundT : ∀ x : V, T.degree x ≤ 2 := by
    intro x
    rw [← hTwo x, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact card_le_card (fun y hy => (G.mem_neighborFinset _ _).mpr (hTG ((T.mem_neighborFinset _ _).mp hy)))
  have hPoint (x : V) : T.degree x + (if T.degree x=1 then 1 else 0) = 2 := by
    split
    · omega
    · have := hBoundT x
      have := hPosT x
      omega
  have hSum := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => hPoint x)
  rw [sum_add_distrib, T.sum_degrees_eq_twice_card_edges, ← sum_filter] at hSum
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hSum
  have hEq : 2*T.edgeFinset.card + LeafCount T = 2*Fintype.card V := by
    simpa [LeafCount, Nat.mul_comm] using hSum
  have hTn := hT.card_edgeFinset
  have hTwoLeaves : LeafCount T = 2 := by omega
  have hGT := gamma_mono_down hTG hNT
  have hTD := tree_domination_budget T hT
  have hGN : G.edgeFinset.card = Fintype.card V := by
    have hS := G.sum_degrees_eq_twice_card_edges
    simp only [hTwo, sum_const, card_univ, nsmul_eq_mul] at hS
    have hExact : 2*Fintype.card V = 2*G.edgeFinset.card := by
      simpa [Nat.mul_comm] using hS
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hExact.symm
  have hA := low_cutoff_annihilation_lower G hC hn hLow
  omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

def squareEdges {V : Type*} [DecidableEq V] (a b c d : V) : Finset (Sym2 V) :=
  {s(a,b),s(b,c),s(c,d),s(d,a)}

theorem third_neighbor_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x r s t : V}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : G.Adj x r) (hs : G.Adj x s) (ht : G.Adj x t) :
    3 ≤ G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  let S : Finset V := {r,s,t}
  have hS : S.card = 3 := by simp [S, card_insert_of_notMem,hrs,hrt,hst]
  rw [← hS]
  apply card_le_card
  intro y hy
  simp only [S, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact (G.mem_neighborFinset _ _).mpr hr
  · exact (G.mem_neighborFinset _ _).mpr hs
  · exact (G.mem_neighborFinset _ _).mpr ht

theorem outside_square_edge_high_at_corner {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c d x y : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hx : x ∈ ({a,b,c,d} : Finset V)) (he : s(x,y) ∉ squareEdges a b c d)
    (hxy : G.Adj x y) : 3 ≤ G.degree x := by
  rcases mem_insert.mp hx with rfl | hx
  · apply third_neighbor_degree G hbd _ _ hab hda.symm hxy
    · intro hb; subst y; exact he (by simp [squareEdges])
    · intro hd; subst y; exact he (by simp [squareEdges, Sym2.eq_swap])
  rcases mem_insert.mp hx with rfl | hx
  · apply third_neighbor_degree G hac _ _ hab.symm hbc hxy
    · intro ha; subst y; exact he (by simp [squareEdges, Sym2.eq_swap])
    · intro hc; subst y; exact he (by simp [squareEdges])
  rcases mem_insert.mp hx with rfl | hx
  · apply third_neighbor_degree G hbd _ _ hbc.symm hcd hxy
    · intro hb; subst y; exact he (by simp [squareEdges, Sym2.eq_swap])
    · intro hd; subst y; exact he (by simp [squareEdges])
  rw [mem_singleton.mp hx] at hxy he ⊢
  apply third_neighbor_degree G hac _ _ hda hcd.symm hxy
  · intro ha; subst y; exact he (by simp [squareEdges])
  · intro hc; subst y; exact he (by simp [squareEdges, Sym2.eq_swap])

theorem mem_corner_of_square_edge {V : Type*} [DecidableEq V] {a b c d x y : V}
    (h : s(x,y) ∈ squareEdges a b c d) : x ∈ ({a,b,c,d} : Finset V) := by
  simp only [squareEdges,mem_insert,mem_singleton,Sym2.eq_iff] at h ⊢
  tauto

theorem all_cycle_edges_in_square_or_reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : G.Connected) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    (∃ x y, G.Adj x y ∧ 3 ≤ G.degree x ∧ s(x,y) ∉ squareEdges a b c d ∧ ¬G.IsBridge s(x,y)) ∨
      ∀ {z : V} (p : G.Walk z z), p.IsCycle → ∀ e ∈ p.edges, e ∈ squareEdges a b c d := by
  classical
  by_cases hRed : ∃ x y, G.Adj x y ∧ 3 ≤ G.degree x ∧ s(x,y) ∉ squareEdges a b c d ∧ ¬G.IsBridge s(x,y)
  · exact Or.inl hRed
  refine Or.inr ?_
  intro z p hp e he
  by_contra hne
  let S : Set V := {x | ∃ y, s(x,y) ∈ p.edges ∧ s(x,y) ∉ squareEdges a b c d}
  have hL : ∀ x ∈ S, G.degree x ≤ 2 := by
    intro x hx
    obtain ⟨y,hy,hyN⟩ := hx
    have h' : ¬3 ≤ G.degree x := fun hg => hRed ⟨x,y,p.adj_of_mem_edges hy,hg,hyN,
      fun hb => hb.notMem_edges_of_isCycle hp hy⟩
    omega
  have hCorner : ∀ x ∈ S, x ∉ ({a,b,c,d} : Finset V) := by
    intro x hx hxC
    have hl := hL x hx
    obtain ⟨y,hy,hyN⟩ := hx
    have hg := outside_square_edge_high_at_corner G hac hbd hab hbc hcd hda hxC hyN (p.adj_of_mem_edges hy)
    omega
  have hSN : S.Nonempty := by
    obtain ⟨x,y⟩ := e
    exact ⟨x,y,he,hne⟩
  have hAll : ∀ x, x ∈ S := connected_closed_set hC hSN (fun {x y} hx hadj => by
    have hSupport : x ∈ p.support := by
      obtain ⟨z,hz,_⟩ := hx
      exact p.fst_mem_support_of_mem_edges hz
    have hEdge := (cycle_degree_low_all_neighbors G p hp hSupport (hL x hx)).2 hadj
    have hOther : s(x,y) ∉ squareEdges a b c d := fun eq => hCorner x hx (mem_corner_of_square_edge eq)
    refine ⟨x, ?_, ?_⟩
    · simpa only [Sym2.eq_swap] using hEdge
    · simpa only [Sym2.eq_swap] using hOther)
  exact hCorner a (hAll a) (by simp)

theorem three_edge_path_acyclic {V : Type*} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((edge b c ⊔ edge c d) ⊔ edge d a : SimpleGraph V).IsAcyclic := by
  classical
  have h₁ : (edge b c : SimpleGraph V).IsAcyclic := by
    have hp : ¬(⊥ : SimpleGraph V).Reachable b c :=
      not_reachable_of_neighborSet_right_eq_empty hbc (by simp)
    simpa using isAcyclic_bot.sup_edge_of_not_reachable hp
  have h₂ : (edge b c ⊔ edge c d : SimpleGraph V).IsAcyclic := by
    apply h₁.sup_edge_of_not_reachable
    apply not_reachable_of_neighborSet_right_eq_empty hcd
    ext x
    simp [edge_adj, Ne.symm hcd, Ne.symm hbd]
  apply h₂.sup_edge_of_not_reachable
  apply not_reachable_of_neighborSet_right_eq_empty had.symm
  ext x
  simp [edge_adj,hab,hac,had]

theorem delete_square_edge_acyclic_of_all_cycles_square {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hCycles : ∀ {z : V} (p : G.Walk z z), p.IsCycle → ∀ e ∈ p.edges, e ∈ squareEdges a b c d) :
    (G.deleteEdges {s(a,b)}).IsAcyclic := by
  classical
  intro z p hp
  let J : SimpleGraph V := (edge b c ⊔ edge c d) ⊔ edge d a
  have hA : J.IsAcyclic := three_edge_path_acyclic hab.ne hac hda.ne' hbc.ne hbd hcd.ne
  let pG := p.mapLe (G.deleteEdges_le _)
  have hGcyc : pG.IsCycle := hp.mapLe _
  have hE : ∀ e ∈ p.edges, e ∈ J.edgeSet := by
    intro e he
    have heQ := hCycles pG hGcyc e (by simpa [pG, Walk.edges_mapLe_eq_edges] using he)
    have heN : e ≠ s(a,b) := by
      have hy := p.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges, Set.mem_sdiff] at hy
      exact hy.2
    simp only [squareEdges,mem_insert,mem_singleton,heN,false_or] at heQ
    simpa only [J,edgeSet_sup,edgeSet_edge_of_ne hbc.ne,edgeSet_edge_of_ne hcd.ne,
      edgeSet_edge_of_ne hda.ne, Set.mem_union, Set.mem_singleton_iff, or_assoc] using heQ
  exact hA (p.transfer J hE) (hp.transfer hE)

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem lowCutoff_complete {V : Type*} [Fintype V] [DecidableEq V] (hn : 2 < Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : G.Connected)
    (hLow : G.edgeFinset.card < ∑ x, lowWeight (G.degree x)) :
    (FourCycle G → gamma G ≤ annihilation G) ∧ gamma G ≤ annihilation G+1 := by
  classical
  let nontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  suffices result : ∀ k : ℕ, ∀ H : SimpleGraph V, ∀ [DecidableRel H.Adj],
      H.edgeFinset.card = k → H.Connected → H.edgeFinset.card < ∑ x, lowWeight (H.degree x) →
        (FourCycle H → gamma H ≤ annihilation H) ∧ gamma H ≤ annihilation H+1 by
    exact result _ G rfl hC hLow
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H inst hm hConn hL
    have descend : ∀ {x y : V}, H.Adj x y → 3 ≤ H.degree x → ¬H.IsBridge s(x,y) →
        ∀ (keep : FourCycle H → FourCycle (H.deleteEdges {s(x,y)})),
        (FourCycle H → gamma H ≤ annihilation H) ∧ gamma H ≤ annihilation H+1 := by
      intro x y hedge hHigh hB keep
      let H' := H.deleteEdges {s(x,y)}
      have hN := delete_one_size H hedge
      change H.edgeFinset.card = H'.edgeFinset.card + 1 at hN
      have hSm : H'.edgeFinset.card < k := by omega
      have hStep := low_cutoff_step H hedge hHigh hL hConn hB
      obtain ⟨hHC,hHL,hAH,hGH⟩ := hStep
      obtain ⟨hChild₁,hChild₂⟩ := ih _ hSm H' rfl hHC hHL
      refine ⟨fun h => hGH.trans ((hChild₁ (keep h)).trans hAH), ?_⟩
      exact hGH.trans (hChild₂.trans (Nat.add_le_add_right hAH _))
    by_cases hQ : FourCycle H
    · obtain ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩ := hQ
      rcases all_cycle_edges_in_square_or_reducible H hConn hac hbd hab hbc hcd hda with
        ⟨u,v,huv,hu,hOutside,hB⟩ | hAll
      · apply descend huv hu hB
        intro _
        have preserve {x y : V} (hxy : H.Adj x y) (he : s(x,y) ∈ squareEdges a b c d) :
            (H.deleteEdges {s(u,v)}).Adj x y :=
          deleteEdges_adj.mpr ⟨hxy,fun hh => hOutside ((Set.mem_singleton_iff.mp hh) ▸ he)⟩
        exact ⟨a,b,c,d,hac,hbd,preserve hab (by simp [squareEdges]), preserve hbc (by simp [squareEdges]),
          preserve hcd (by simp [squareEdges]), preserve hda (by simp [squareEdges])⟩
      · have hAcy := delete_square_edge_acyclic_of_all_cycles_square H hac hbd hab hbc hcd hda
          (fun p hp e he => hAll p hp e he)
        have hDone := four_cycle_low_cutoff_from_edge_deletion H hConn hn hL hac hbd hab hbc hcd hda hAcy
        exact ⟨fun _ => hDone,hDone.trans (Nat.le_succ _)⟩
    · by_cases hAcy : H.IsAcyclic
      · exact ⟨fun h => False.elim (hQ h),tree_low_cutoff H ⟨hConn,hAcy⟩ hn hL⟩
      obtain ⟨z,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hAcy
      rcases cycle_has_high_or_all_degree_two H hConn p hp with ⟨x,hx,hHigh⟩ | hTwo
      · obtain ⟨e,he,hxe⟩ := Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil |>.mp hx
        obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
        have hedge := p.adj_of_mem_edges he
        have hB : ¬H.IsBridge s(x,y) := fun h => h.notMem_edges_of_isCycle hp he
        exact descend hedge hHigh hB (fun h => False.elim (hQ h))
      · exact ⟨fun h => False.elim (hQ h),two_regular_low_cutoff H hConn hn hL hTwo⟩

end DotWOW298
end

section
namespace DotWOW298
open Finset

theorem pairCover {α ι : Type*} [DecidableEq α] (edges : ι → Finset α)
    (U : Finset α) (E : Finset ι)
    (hU : ∀ i ∈ E, edges i ⊆ U) (hE : ∀ i ∈ E, (edges i).card = 2) :
    ∃ C ⊆ U, 3*C.card ≤ U.card+E.card ∧ ∀ i ∈ E, ∃ x ∈ C, x ∈ edges i := by
  classical
  induction U using Finset.strongInductionOn generalizing E
  rename_i U ih
  by_cases hb : ∃ x ∈ U, 2 ≤ (E.filter (fun i => x ∈ edges i)).card
  · obtain ⟨x,hx,hinc⟩ := hb
    let E' := E.filter (fun i => x ∉ edges i)
    have hUE : ∀ i ∈ E', edges i ⊆ U.erase x := by
      intro i hi y hy
      obtain ⟨hiE,hiN⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun h => hiN (h ▸ hy),hU _ hiE hy⟩
    obtain ⟨C,hC,hBound,hCover⟩ := ih (U.erase x) (erase_ssubset hx)
      E' hUE (fun i hi => hE i (mem_filter.mp hi).1)
    refine ⟨insert x C, insert_subset hx (hC.trans (erase_subset ..)), ?_, ?_⟩
    · have hparts := card_filter_add_card_filter_not (s := E) (fun i => x ∈ edges i)
      change (E.filter (fun i => x ∈ edges i)).card + E'.card = E.card at hparts
      have huc := card_erase_add_one hx
      rw [card_insert_of_notMem (fun hn => notMem_erase _ _ (hC hn))]
      change _ ≤ _
      omega
    · intro i hi
      by_cases hi' : x ∈ edges i
      · exact ⟨x, mem_insert_self .., hi'⟩
      · obtain ⟨y,hy,hy'⟩ := hCover i (mem_filter.mpr ⟨hi,hi'⟩)
        exact ⟨y,mem_insert_of_mem hy,hy'⟩
  · push Not at hb
    have hp : (E : Set ι).PairwiseDisjoint edges := by
      intro i hi j hj hij
      change Disjoint (edges i) (edges j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have h := hb x (hU i hi hxi)
      have hlarge : 1 < (E.filter (fun i => x ∈ edges i)).card :=
        one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,hxi⟩,j,mem_filter.mpr ⟨hj,hxj⟩,hij⟩
      omega
    have hu : (E.biUnion edges).card ≤ U.card := by
      apply card_le_card
      intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
      exact hU i hi hxi
    rw [card_biUnion hp, sum_const_nat hE] at hu
    have hmem : ∀ i ∈ E, ∃ x, x ∈ edges i := by
      intro i hi
      exact card_pos.mp (by rw [hE i hi]; decide)
    let chooseOne : E → α := fun i => Classical.choose (hmem i.1 i.2)
    let C := E.attach.image chooseOne
    have hCc : C.card ≤ E.card := calc
      _ ≤ E.attach.card := card_image_le
      _ = _ := card_attach
    refine ⟨C, ?_, by omega, ?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hU _ i.2 (Classical.choose_spec (hmem i.1 i.2))
    · intro i hi
      exact ⟨chooseOne ⟨i,hi⟩, mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩,
        Classical.choose_spec (hmem i hi)⟩

end DotWOW298
end

section
namespace DotWOW298
open Finset

def Hits {α ι : Type*} (C : Finset α) (E : Finset ι) (edges : ι → Finset α) : Prop :=
  ∀ i ∈ E, ∃ x ∈ C, x ∈ edges i

def TripleBound (α ι : Type*) : Prop :=
  ∀ (U : Finset α) (E : Finset ι) (edges : ι → Finset α),
    (∀ i ∈ E, edges i ⊆ U ∧ (edges i).card = 3) →
    ∃ C ⊆ U, Hits C E edges ∧ 4*C.card ≤ U.card+E.card

def edgeWeight {α : Type*} (F : Finset α) : ℕ :=
  if F.card = 2 then 2 else 1

theorem mixed_transversal_of_triple {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (hTriple : TripleBound α ι) (U : Finset α) (E : Finset ι) (F : ι → Finset α)
    (hEF : ∀ i ∈ E, F i ⊆ U ∧ ((F i).card = 2 ∨ (F i).card = 3)) :
    ∃ C ⊆ U, Hits C E F ∧ 6*C.card ≤ 2*U.card + ∑ i ∈ E, edgeWeight (F i) := by
  classical
  induction U using Finset.strongInductionOn generalizing E F
  rename_i U ih
  let inc (x : α) := E.filter (fun i => x ∈ F i)
  by_cases high : ∃ x ∈ U, 4 ≤ ∑ i ∈ inc x, edgeWeight (F i)
  · obtain ⟨x,hx,hcharge⟩ := high
    let U' := U.erase x
    let E' := E.filter (fun i => x ∉ F i)
    have hSub : ∀ i ∈ E', F i ⊆ U' ∧ ((F i).card = 2 ∨ (F i).card = 3) := by
      intro i hi
      obtain ⟨hiE,hiN⟩ := mem_filter.mp hi
      exact ⟨fun y hy => mem_erase.mpr ⟨fun he => hiN (he ▸ hy),(hEF _ hiE).1 hy⟩,
        (hEF _ hiE).2⟩
    obtain ⟨C,hC,hHit,hCost⟩ := ih U' (erase_ssubset hx) E' F hSub
    refine ⟨insert x C,insert_subset hx (hC.trans (erase_subset ..)),?_ ,?_⟩
    · intro i hi
      by_cases hi' : x ∈ F i
      · exact ⟨x,mem_insert_self ..,hi'⟩
      · obtain ⟨y,hy,hyF⟩ := hHit i (mem_filter.mpr ⟨hi,hi'⟩)
        exact ⟨y,mem_insert_of_mem hy,hyF⟩
    · have hSum := sum_filter_add_sum_filter_not E (fun i => x ∈ F i) (fun i => edgeWeight (F i))
      change (∑ i ∈ inc x, edgeWeight (F i)) + (∑ i ∈ E', edgeWeight (F i)) = _ at hSum
      have hc : U'.card+1=U.card := card_erase_add_one hx
      rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hC h))]
      omega
  · have hLow : ∀ x ∈ U, (∑ i ∈ inc x, edgeWeight (F i)) < 4 := by
      intro x hx
      exact Nat.lt_of_not_ge (fun h => high ⟨x,hx,h⟩)
    by_cases hf : ∃ i ∈ E, (F i).card = 2
    · obtain ⟨i,hi,hFi⟩ := hf
      let see (x : α) := (E.erase i).filter (fun j => x ∈ F j)
      have hsee : ∀ x ∈ F i, (see x).card ≤ 1 ∧ ∀ j ∈ see x, (F j).card = 3 := by
        intro x hx
        have hxi : i ∈ inc x := mem_filter.mpr ⟨hi,hx⟩
        have hsum := sum_erase_add (inc x) (fun j => edgeWeight (F j)) hxi
        rw [← filter_erase] at hsum
        change (∑ j ∈ see x, edgeWeight (F j)) + edgeWeight (F i) = _ at hsum
        have hWi : edgeWeight (F i) = 2 := by simp [edgeWeight,hFi]
        have hLo := hLow x ((hEF i hi).1 hx)
        have hsumlt : (∑ j ∈ see x, edgeWeight (F j)) ≤ 1 := by omega
        have hWhit : ∀ j ∈ see x, (F j).card = 3 := by
          intro j hj
          rcases (hEF j (erase_subset _ _ (mem_filter.mp hj).1)).2 with hj₂ | hj₃
          · have hd := single_le_sum (f := fun j => edgeWeight (F j)) (fun _ _ => Nat.zero_le _) hj
            have hh : edgeWeight (F j)=2 := by simp [edgeWeight,hj₂]
            omega
          · exact hj₃
        refine ⟨?_ ,hWhit⟩
        have hEq : (∑ j ∈ see x, edgeWeight (F j)) = (see x).card := by
          rw [sum_const_nat (m := 1) (fun j hj => by simp [edgeWeight,hWhit j hj]), Nat.mul_one]
        omega
      obtain ⟨a,b,hab,hPair,hOrient⟩ : ∃ a b : α, a ≠ b ∧ F i = {a,b} ∧
          ((see b).Nonempty → (see a).Nonempty) := by
        obtain ⟨a,b,hab,hEq⟩ := card_eq_two.mp hFi
        by_cases h : (see a).Nonempty
        · exact ⟨a,b,hab,hEq,fun _ => h⟩
        · by_cases h' : (see b).Nonempty
          · exact ⟨b,a,hab.symm,hEq.trans (pair_comm _ _),fun _ => h'⟩
          · exact ⟨a,b,hab,hEq,fun hn => False.elim (h' hn)⟩
      have haF : a ∈ F i := by simp [hPair]
      have hbF : b ∈ F i := by simp [hPair]
      have ha := (hEF i hi).1 haF
      have hb := (hEF i hi).1 hbF
      let U' := (U.erase a).erase b
      let E' := E.filter (fun j => a ∉ F j)
      let F' (j : ι) := (F j).erase b
      let T := E'.filter (fun j => b ∈ F j)
      have hTs : T ⊆ see b := by
        intro j hj
        obtain ⟨hj',hjb⟩ := mem_filter.mp hj
        obtain ⟨hjE,hjN⟩ := mem_filter.mp hj'
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hjN (h ▸ haF),hjE⟩,hjb⟩
      have hTc : T.card ≤ 1 := (card_le_card hTs).trans (hsee b hbF).1
      have hSub : ∀ j ∈ E', F' j ⊆ U' ∧ ((F' j).card = 2 ∨ (F' j).card = 3) := by
        intro j hj
        obtain ⟨hjE,hjN⟩ := mem_filter.mp hj
        refine ⟨?_ ,?_⟩
        · intro x hx
          obtain ⟨hxb,hxF⟩ := mem_erase.mp hx
          exact mem_erase.mpr ⟨hxb,mem_erase.mpr ⟨fun h => hjN (h ▸ hxF),(hEF j hjE).1 hxF⟩⟩
        · by_cases hjb : b ∈ F j
          · have h3 := (hsee b hbF).2 j (hTs (mem_filter.mpr ⟨hj,hjb⟩))
            exact Or.inl (by simp [F',card_erase_of_mem hjb,h3])
          · simp only [F', erase_eq_of_notMem hjb]
            exact (hEF j hjE).2
      have hUa : a ∉ U' := by simp [U']
      have hUC : U'.card+2=U.card := by
        have h₁ := card_erase_add_one ha
        have h₂ := card_erase_add_one (show b ∈ U.erase a from mem_erase.mpr ⟨hab.symm,hb⟩)
        change U'.card+1 = _ at h₂
        omega
      have hUsub : U' ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨(erase_subset ..).trans (erase_subset ..),?_⟩
        intro h
        exact hUa (h ▸ ha)
      obtain ⟨C,hC,hHit,hBound⟩ := ih U' hUsub E' F' hSub
      have hFee : (∑ j ∈ E', edgeWeight (F' j)) ≤ (∑ j ∈ E', edgeWeight (F j))+T.card := by
        have hEq : T.card = ∑ j ∈ E', (if b ∈ F j then 1 else 0) := by
          rw [← sum_filter]
          simp [T]
        rw [hEq,← sum_add_distrib]
        apply sum_le_sum
        intro j hj
        by_cases hbj : b ∈ F j
        · have h3 := (hsee b hbF).2 j (hTs (mem_filter.mpr ⟨hj,hbj⟩))
          simp [edgeWeight,F', card_erase_of_mem hbj, h3,hbj]
        · simp [F',hbj]
      have hPay : 2+T.card ≤ ∑ j ∈ inc a, edgeWeight (F j) := by
        have hia : i ∈ inc a := mem_filter.mpr ⟨hi,haF⟩
        by_cases hzero : T.card=0
        · have h := single_le_sum (f := fun j => edgeWeight (F j)) (fun _ _ => Nat.zero_le _) hia
          have hWi : edgeWeight (F i)=2 := by simp [edgeWeight,hFi]
          omega
        · have hN : T.Nonempty := card_pos.mp (by omega)
          obtain ⟨j,hj⟩ := hOrient (hN.mono hTs)
          have hjinc : j ∈ inc a := by
            obtain ⟨hje,hja⟩ := mem_filter.mp hj
            exact mem_filter.mpr ⟨erase_subset _ _ hje,hja⟩
          have hjne := (mem_erase.mp (mem_filter.mp hj).1).1
          have hjw : edgeWeight (F j)=1 := by simp [edgeWeight,(hsee a haF).2 j hj]
          have hiw : edgeWeight (F i)=2 := by simp [edgeWeight,hFi]
          have htwo : (∑ t ∈ ({i,j} : Finset ι), edgeWeight (F t)) ≤
              ∑ t ∈ inc a, edgeWeight (F t) :=
            sum_le_sum_of_subset (insert_subset hia (singleton_subset_iff.mpr hjinc))
          rw [sum_pair hjne.symm,hiw,hjw] at htwo
          omega
      have hSum := sum_filter_add_sum_filter_not E (fun j => a ∈ F j) (fun j => edgeWeight (F j))
      change (∑ j ∈ inc a, edgeWeight (F j))+(∑ j ∈ E', edgeWeight (F j)) = _ at hSum
      refine ⟨insert a C,insert_subset ha (hC.trans hUsub.subset),?_ ,?_⟩
      · intro j hj
        by_cases h : a ∈ F j
        · exact ⟨a,mem_insert_self ..,h⟩
        · obtain ⟨x,hx,hxF⟩ := hHit j (mem_filter.mpr ⟨hj,h⟩)
          exact ⟨x,mem_insert_of_mem hx,(mem_erase.mp hxF).2⟩
      · rw [card_insert_of_notMem (fun hn => hUa (hC hn))]
        omega
    · have hAll : ∀ i ∈ E, (F i).card = 3 := fun i hi =>
        ((hEF i hi).2).resolve_left (fun h => hf ⟨i,hi,h⟩)
      have hW : ∀ i ∈ E, edgeWeight (F i)=1 := fun i hi => by simp [edgeWeight,hAll i hi]
      have hInc (x : α) : (∑ i ∈ inc x, edgeWeight (F i)) = (inc x).card := by
        rw [sum_const_nat (m := 1) (fun i hi => hW i (mem_filter.mp hi).1), Nat.mul_one]
      have hI : ∀ x ∈ U, (inc x).card ≤ 3 := by
        intro x hx
        have h := hLow x hx
        rw [hInc] at h
        omega
      have hN : E.card ≤ U.card := by
        have hD := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := E)
          (fun x j => x ∈ F j)
        have hL : (∑ x ∈ U, (inc x).card) ≤ 3*U.card := by
          simpa [Nat.mul_comm] using sum_le_sum (s := U) (fun x hx => hI x hx)
        change (∑ x ∈ U, (inc x).card) = ∑ j ∈ E, (U.filter (fun x => x ∈ F j)).card at hD
        have ht : ∀ j ∈ E, (U.filter (fun x => x ∈ F j)).card = 3 := by
          intro j hj
          have heq : U.filter (fun x => x ∈ F j) = F j := by
            ext x
            rw [mem_filter]
            exact ⟨fun h => h.2,fun h => ⟨(hEF j hj).1 h,h⟩⟩
          rw [heq,hAll j hj]
        rw [sum_const_nat ht] at hD
        omega
      obtain ⟨C,hC,hHits,hCost⟩ := hTriple U E F (fun i hi => ⟨(hEF i hi).1,hAll i hi⟩)
      refine ⟨C,hC,hHits,?_⟩
      rw [sum_const_nat hW]
      omega

end DotWOW298
end

section
namespace DotWOW298
open Finset

def DisjointEdges {α ι : Type*} (F : ι → Finset α) (M : Finset ι) : Prop :=
  (M : Set ι).PairwiseDisjoint F

theorem mem_pair_of_card_two {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hS : S.card=2) (hx : x∈S) (hy : y∈S) (hne : x≠y) :
    S = {x,y} := by
  apply (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) _).symm
  rw [hS,card_pair hne]

theorem add_disjoint_edge {α ι : Type*} [DecidableEq ι] {F : ι → Finset α} {M : Finset ι} {i : ι}
    (hM : DisjointEdges F M) (h : ∀ j ∈ M, Disjoint (F i) (F j)) :
    DisjointEdges F (insert i M) := by
  intro a ha b hb hn
  change Disjoint (F a) (F b)
  have ha' : a ∈ insert i M := ha
  have hb' : b ∈ insert i M := hb
  rcases mem_insert.mp ha' with rfl | ham
  · rcases mem_insert.mp hb' with rfl | hbm
    · exact False.elim (hn rfl)
    · exact h _ hbm
  · rcases mem_insert.mp hb' with rfl | hbm
    · exact (h _ ham).symm
    · exact hM ham hbm hn

theorem multigraph_max3_matching {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (F : ι → Finset α) (E : Finset ι) (hTwo : ∀ i ∈ E, (F i).card=2)
    (hDeg : ∀ x : α, (E.filter (fun i => x∈F i)).card≤3) :
    ∃ M ⊆ E, DisjointEdges F M ∧ E.card≤4*M.card := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    let inc (x : α) := E.filter (fun i => x∈F i)
    by_cases hp : ∃ i ∈ E, ∃ j ∈ E, i ≠ j ∧ F i = F j
    · obtain ⟨i,hi,j,hj,hij,hEq⟩ := hp
      obtain ⟨u,v,huv,hEnds⟩ := card_eq_two.mp (hTwo i hi)
      let E' := E \ (inc u ∪ inc v)
      have hiu : i ∈ inc u := mem_filter.mpr ⟨hi,by simp [hEnds]⟩
      have hiv : i ∈ inc v := mem_filter.mpr ⟨hi,by simp [hEnds]⟩
      have hju : j ∈ inc u := mem_filter.mpr ⟨hj,by simp [← hEq,hEnds]⟩
      have hjv : j ∈ inc v := mem_filter.mpr ⟨hj,by simp [← hEq,hEnds]⟩
      have hInt : 2≤(inc u ∩ inc v).card := one_lt_card.mpr
        ⟨i,mem_inter.mpr ⟨hiu,hiv⟩,j,mem_inter.mpr ⟨hju,hjv⟩,hij⟩
      have hUnion := card_union_add_card_inter (inc u) (inc v)
      have hu := hDeg u
      have hv := hDeg v
      change (inc u).card≤3 at hu
      change (inc v).card≤3 at hv
      have hDelta : (inc u ∪ inc v).card ≤ 4 := by omega
      have hNot : i ∉ E' := fun hn => (mem_sdiff.mp hn).2 (mem_union_left _ hiu)
      have hProper : E' ⊂ E := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun h => hNot (h ▸ hi)⟩
      obtain ⟨M,hM,hDis,hMatch⟩ := ih E' hProper (fun x hx => hTwo x (sdiff_subset hx))
        (fun x => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hDeg x))
      refine ⟨insert i M,insert_subset hi (hM.trans sdiff_subset),add_disjoint_edge hDis ?_,?_⟩
      · intro l hl
        rw [Finset.disjoint_left,hEnds]
        intro x hx hxl
        have hln := (mem_sdiff.mp (hM hl)).2
        rcases mem_insert.mp hx with rfl | hx
        · exact hln (mem_union_left _ (mem_filter.mpr ⟨sdiff_subset (hM hl),hxl⟩))
        · have h := mem_singleton.mp hx
          subst x
          exact hln (mem_union_right _ (mem_filter.mpr ⟨sdiff_subset (hM hl),hxl⟩))
      · rw [card_insert_of_notMem (fun h => hNot (hM h))]
        have hParts : E'.card+(inc u∪inc v).card = E.card :=
          card_sdiff_add_card_eq_card (union_subset (filter_subset ..) (filter_subset ..))
        omega
    · have hInj : Set.InjOn F (E : Set ι) := by
        intro i hi j hj hF
        by_contra hn
        exact hp ⟨i,hi,j,hj,hn,hF⟩
      let allM := E.powerset.filter (fun M => DisjointEdges F M)
      have hNonempty : allM.Nonempty :=
        ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [DisjointEdges]⟩⟩
      obtain ⟨M,hME,hMax⟩ := exists_max_image allM (fun C => C.card) hNonempty
      have hM : M ⊆ E := mem_powerset.mp (mem_filter.mp hME).1
      have hDis := (mem_filter.mp hME).2
      let U := M.biUnion F
      let cross (x : α) := (inc x).filter (fun j => ∃ y ∈ F j, y ∉ U)
      have hU : ∀ i ∈ M, F i ⊆ U := fun i hi x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
      have hBig : ∀ J ⊆ E, DisjointEdges F J → J.card ≤ M.card := fun J hJE hj =>
        hMax J (mem_filter.mpr ⟨mem_powerset.mpr hJE,hj⟩)
      have hC₁ : ∀ i ∈ M, ∀ x ∈ F i, (cross x).card≤2 := by
        intro i hi x hx
        have hn : i ∉ cross x := by
          intro hh
          obtain ⟨y,hy,hyN⟩ := (mem_filter.mp hh).2
          exact hyN (hU i hi hy)
        have hsub : insert i (cross x) ⊆ inc x :=
          insert_subset (mem_filter.mpr ⟨hM hi,hx⟩) (filter_subset ..)
        have h := card_le_card hsub
        rw [card_insert_of_notMem hn] at h
        have hl := hDeg x
        change (inc x).card≤3 at hl
        omega
      have hOut : ∀ j ∈ E, ∀ v ∈ F j, v∉U → j∉M := by
        intro j _ v hv hvN hjM
        exact hvN (hU j hjM hv)
      have hCrossBound : ∀ i ∈ M, (∑ x ∈ F i, (cross x).card)≤2 := by
        intro i hi
        obtain ⟨a,b,hab,hEq⟩ := card_eq_two.mp (hTwo i (hM hi))
        have ha : a ∈ F i := by simp [hEq]
        have hb : b ∈ F i := by simp [hEq]
        have hau := hU i hi ha
        have hbu := hU i hi hb
        have hSame : ∀ j∈cross a, ∀ k∈cross b, ∀ y∈F j, ∀ z∈F k, y∉U → z∉U → y=z := by
          intro j hj k hk y hy z hz hyN hzN
          have haJ := (mem_filter.mp (mem_filter.mp hj).1).2
          have hbK := (mem_filter.mp (mem_filter.mp hk).1).2
          have hJE := (mem_filter.mp (mem_filter.mp hj).1).1
          have hKE := (mem_filter.mp (mem_filter.mp hk).1).1
          have hjN := hOut j hJE y hy hyN
          have hkN := hOut k hKE z hz hzN
          have hjEq := mem_pair_of_card_two (hTwo j hJE) haJ hy (fun h => hyN (h ▸ hau))
          have hkEq := mem_pair_of_card_two (hTwo k hKE) hbK hz (fun h => hzN (h ▸ hbu))
          by_contra hneq
          have hJK : Disjoint (F j) (F k) := by
            rw [hjEq,hkEq,Finset.disjoint_left]
            intro x hxa hxb
            simp only [mem_insert,mem_singleton] at hxa hxb
            rcases hxa with rfl | rfl
            · exact hxb.elim hab (fun h => hzN (h ▸ hau))
            · exact hxb.elim (fun h => hyN (h.symm ▸ hbu)) hneq
          have hjk : j≠k := by
            intro h
            exact Finset.disjoint_left.mp hJK haJ (h ▸ haJ)
          let R : Finset ι := M.erase i
          have hJR : ∀ l ∈ R, Disjoint (F j) (F l) := by
            intro l hl
            rw [hjEq,Finset.disjoint_left]
            intro x hx hxl
            rcases mem_insert.mp hx with rfl | hx
            · exact Finset.disjoint_left.mp (hDis hi (erase_subset _ _ hl) (mem_erase.mp hl).1.symm) ha hxl
            · exact hyN ((mem_singleton.mp hx) ▸ hU l (erase_subset _ _ hl) hxl)
          have hKR : ∀ l ∈ R, Disjoint (F k) (F l) := by
            intro l hl
            rw [hkEq,Finset.disjoint_left]
            intro x hx hxl
            rcases mem_insert.mp hx with rfl | hx
            · exact Finset.disjoint_left.mp (hDis hi (erase_subset _ _ hl) (mem_erase.mp hl).1.symm) hb hxl
            · exact hzN ((mem_singleton.mp hx) ▸ hU l (erase_subset _ _ hl) hxl)
          have hRs : (R : Set ι) ⊆ (M : Set ι) := by
            intro x hx
            exact erase_subset _ _ hx
          have hR : DisjointEdges F R := fun _ hx _ hy hxy => hDis (hRs hx) (hRs hy) hxy
          have hNew : DisjointEdges F (insert j (insert k R)) := add_disjoint_edge (add_disjoint_edge hR hKR) (by
            intro l hl
            exact (mem_insert.mp hl).elim (fun h => h.symm ▸ hJK) (hJR l))
          have hNewE : insert j (insert k R) ⊆ E :=
            insert_subset hJE (insert_subset hKE ((erase_subset ..).trans hM))
          have hGT := hBig _ hNewE hNew
          rw [card_insert_of_notMem (by
            intro h
            exact (mem_insert.mp h).elim hjk (fun h => hjN (erase_subset _ _ h))),
            card_insert_of_notMem (fun h => hkN (erase_subset _ _ h))] at hGT
          change R.card + 1 + 1 ≤ M.card at hGT
          have hRcard : R.card+1=M.card := card_erase_add_one hi
          omega
        by_cases hA : (cross a).Nonempty
        · by_cases hB : (cross b).Nonempty
          · obtain ⟨j,hj⟩ := hA
            obtain ⟨k,hk⟩ := hB
            obtain ⟨y,hy,hyN⟩ := (mem_filter.mp hj).2
            obtain ⟨z,hz,hzN⟩ := (mem_filter.mp hk).2
            have hAmax : (cross a).card≤1 := by
              apply card_le_one.mpr
              intro j₁ hj₁ j₂ hj₂
              obtain ⟨y₁,hy₁,h₁⟩ := (mem_filter.mp hj₁).2
              obtain ⟨y₂,hy₂,h₂⟩ := (mem_filter.mp hj₂).2
              have hz₁ := hSame j₁ hj₁ k hk y₁ hy₁ z hz h₁ hzN
              have hz₂ := hSame j₂ hj₂ k hk y₂ hy₂ z hz h₂ hzN
              have hcan {j' : ι} (hj' : j' ∈ cross a) {y' : α} (hy' : y' ∈ F j') (hyN' : y' ∉ U) :
                  F j' = {a,y'} :=
                mem_pair_of_card_two (hTwo j' (mem_filter.mp (mem_filter.mp hj').1).1)
                  (mem_filter.mp (mem_filter.mp hj').1).2 hy' (fun h => hyN' (h ▸ hau))
              exact hInj (mem_filter.mp (mem_filter.mp hj₁).1).1 (mem_filter.mp (mem_filter.mp hj₂).1).1
                ((hcan hj₁ hy₁ h₁).trans (by rw [hz₁,← hz₂, ← hcan hj₂ hy₂ h₂]))
            have hBmax : (cross b).card≤1 := by
              apply card_le_one.mpr
              intro k₁ hk₁ k₂ hk₂
              obtain ⟨z₁,hz₁,h₁⟩ := (mem_filter.mp hk₁).2
              obtain ⟨z₂,hz₂,h₂⟩ := (mem_filter.mp hk₂).2
              have hy₁ := hSame j hj k₁ hk₁ y hy z₁ hz₁ hyN h₁
              have hy₂ := hSame j hj k₂ hk₂ y hy z₂ hz₂ hyN h₂
              have hcan {k' : ι} (hk' : k' ∈ cross b) {z' : α} (hz' : z' ∈ F k') (hzN' : z' ∉ U) :
                  F k' = {b,z'} :=
                mem_pair_of_card_two (hTwo k' (mem_filter.mp (mem_filter.mp hk').1).1)
                  (mem_filter.mp (mem_filter.mp hk').1).2 hz' (fun h => hzN' (h ▸ hbu))
              exact hInj (mem_filter.mp (mem_filter.mp hk₁).1).1 (mem_filter.mp (mem_filter.mp hk₂).1).1
                ((hcan hk₁ hz₁ h₁).trans (by rw [← hy₁,hy₂, ← hcan hk₂ hz₂ h₂]))
            rw [hEq,sum_pair hab]
            omega
          · have h := hC₁ i hi a ha
            rw [hEq,sum_pair hab,not_nonempty_iff_eq_empty.mp hB,card_empty,add_zero]
            exact h
        · have h := hC₁ i hi b hb
          rw [hEq,sum_pair hab,not_nonempty_iff_eq_empty.mp hA,card_empty,zero_add]
          exact h
      have hMeets : ∀ i ∈ E, ∃ x ∈ F i, x ∈ U := by
        intro i hi
        by_contra! hn
        have hiN : i∉M := by
          intro h
          obtain ⟨x,hx⟩ := card_pos.mp (show 0<(F i).card by rw [hTwo i hi]; decide)
          exact hn x hx (hU i h hx)
        have hL : ∀ j∈M, Disjoint (F i) (F j) := fun j hj => Finset.disjoint_left.mpr
          (fun {_x} hx hx' => hn _ hx (hU j hj hx'))
        have hB := hBig (insert i M) (insert_subset hi hM) (add_disjoint_edge hDis hL)
        rw [card_insert_of_notMem hiN] at hB
        omega
      let X := E.filter (fun j => ∃ y ∈ F j, y∉U)
      have hSumCross : (∑ x∈U, (cross x).card) = X.card := by
        have hD := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := X)
          (fun x j => x ∈ F j)
        have hL : ∀ x ∈ U, (cross x).card = (X.bipartiteAbove (fun x j => x ∈ F j) x).card := by
          intro x _
          congr 1
          ext j
          simp only [cross,inc,X,mem_filter,mem_bipartiteAbove]
          tauto
        rw [sum_congr rfl hL,hD]
        have hr : ∀ j∈X, (U.bipartiteBelow (fun x j => x ∈ F j) j).card=1 := by
          intro j hj
          obtain ⟨hjE,y,hy,hyN⟩ := mem_filter.mp hj
          obtain ⟨z,hz,hzU⟩ := hMeets j hjE
          have hne : z≠y := fun h => hyN (h ▸ hzU)
          have heq := mem_pair_of_card_two (hTwo j hjE) hz hy hne
          have h1 : U.bipartiteBelow (fun x j => x ∈ F j) j = {z} := by
            ext w
            simp only [mem_bipartiteBelow,heq,mem_insert,mem_singleton]
            constructor
            · rintro ⟨hw,hw'⟩
              exact hw'.elim id (fun h => False.elim (hyN (h ▸ hw)))
            · rintro rfl
              exact ⟨hzU,Or.inl rfl⟩
          simp [h1]
        rw [sum_const_nat hr,Nat.mul_one]
      have hCrossTotal : X.card≤2*M.card := by
        rw [← hSumCross, show U=M.biUnion F from rfl, sum_biUnion hDis]
        rw [Nat.mul_comm]
        simpa using sum_le_sum (s := M) (fun i hi => hCrossBound i hi)
      have hSumInc : (∑ x∈U, (inc x).card) = 2*E.card-X.card := by
        have hD := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := E)
          (fun x j => x ∈ F j)
        change (∑ x∈U, (inc x).card) = _ at hD
        rw [hD]
        have hX : ∀ j∈E, (U.bipartiteBelow (fun x j => x ∈ F j) j).card =
            if j∈X then 1 else 2 := by
          intro j hj
          by_cases hN : j∈X
          · obtain ⟨_,y,hy,hyN⟩ := mem_filter.mp hN
            obtain ⟨z,hz,hzU⟩ := hMeets j hj
            have hne : z≠y := fun h => hyN (h ▸ hzU)
            have heq := mem_pair_of_card_two (hTwo j hj) hz hy hne
            have hf : U.bipartiteBelow (fun x j => x ∈ F j) j = {z} := by
              ext w
              simp only [mem_bipartiteBelow,heq,mem_insert,mem_singleton]
              constructor
              · rintro ⟨hw,hw'⟩
                exact hw'.elim id (fun h => False.elim (hyN (h ▸ hw)))
              · rintro rfl
                exact ⟨hzU,Or.inl rfl⟩
            simp [hN,hf]
          · have hh : F j⊆U := fun x hx => by
              by_contra h
              exact hN (mem_filter.mpr ⟨hj,x,hx,h⟩)
            have heq : U.bipartiteBelow (fun x j => x ∈ F j) j = F j := by
              ext x
              rw [mem_bipartiteBelow]
              exact ⟨fun h => h.2,fun h => ⟨hh h,h⟩⟩
            simp [hN,heq,hTwo j hj]
        rw [sum_congr rfl hX]
        have hsum : (∑ j∈E, (if j∈X then 1 else 2)) + X.card = 2*E.card := by
          have ht : ∑ j∈E, (if j∈X then 1 else 0) = X.card := by
            rw [← sum_filter]
            have hx : E.filter (fun j => j∈X) = X := by
              ext j
              exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨filter_subset _ _ h,h⟩⟩
            simp [hx]
          rw [← ht, ← sum_add_distrib]
          rw [sum_const_nat (m := 2) (fun j _ => by by_cases h : j∈X <;> simp [h]),Nat.mul_comm]
        omega
      have hV : U.card=2*M.card := by
        rw [show U=M.biUnion F from rfl,card_biUnion hDis,
          sum_const_nat (fun i hi => hTwo i (hM hi)),Nat.mul_comm]
      have hSumUpper : (∑ x∈U, (inc x).card) ≤ 3*U.card := by
        rw [Nat.mul_comm]
        simpa using sum_le_sum (s := U) (fun x _ => hDeg x)
      exact ⟨M,hM,hDis,by omega⟩

end DotWOW298
end

section
namespace DotWOW298
open Finset

theorem triple_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι] : TripleBound α ι := by
  classical
  intro U E F hEF
  induction U using Finset.strongInductionOn generalizing E F
  rename_i U ih
  let inc (x : α) := E.filter (fun i => x ∈ F i)
  by_cases high : ∃ x ∈ U, 3 ≤ (inc x).card
  · obtain ⟨x,hx,hCharge⟩ := high
    let U' := U.erase x
    let E' := E.filter (fun i => x ∉ F i)
    have hSub : ∀ j ∈ E', F j ⊆ U' ∧ (F j).card=3 := by
      intro j hj
      obtain ⟨hjE,hjN⟩ := mem_filter.mp hj
      exact ⟨fun y hy => mem_erase.mpr ⟨fun h => hjN (h ▸ hy),(hEF j hjE).1 hy⟩,
        (hEF j hjE).2⟩
    obtain ⟨C,hC,hHit,hCost⟩ := ih U' (erase_ssubset hx) E' F hSub
    refine ⟨insert x C,insert_subset hx (hC.trans (erase_subset ..)),?_ ,?_⟩
    · intro j hj
      by_cases h : x∈F j
      · exact ⟨x,mem_insert_self ..,h⟩
      · obtain ⟨y,hy,hy'⟩ := hHit j (mem_filter.mpr ⟨hj,h⟩)
        exact ⟨y,mem_insert_of_mem hy,hy'⟩
    · have hE := card_filter_add_card_filter_not (s := E) (fun i => x ∈ F i)
      change (inc x).card+E'.card=E.card at hE
      have hU : U'.card+1=U.card := card_erase_add_one hx
      rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hC h))]
      omega
  · have hLow : ∀ x∈U, (inc x).card≤2 := fun x hx => by
      have h : ¬3 ≤ (inc x).card := fun h => high ⟨x,hx,h⟩
      omega
    let X := U.filter (fun x => (inc x).card=2)
    have hDual : ∀ j, (X.filter (fun x => j∈inc x)).card≤3 := by
      intro j
      by_cases hj : j∈E
      · rw [← (hEF j hj).2]
        exact card_le_card (fun x hx => (mem_filter.mp (mem_filter.mp hx).2).2)
      · have hEmpty : X.filter (fun x => j∈inc x)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hj ((mem_filter.mp (mem_filter.mp hx).2).1)
        simp [hEmpty]
    obtain ⟨D,hDX,hDdis,hDmatch⟩ := multigraph_max3_matching inc X
      (fun x hx => (mem_filter.mp hx).2) hDual
    let Y := D.biUnion inc
    let rest := E \ Y
    have hYE : Y ⊆ E := by
      intro j hj
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hx).1
    have hYc : Y.card=2*D.card := by
      rw [show Y=D.biUnion inc from rfl,card_biUnion hDdis,
        sum_const_nat (fun x hx => (mem_filter.mp (hDX hx)).2),Nat.mul_comm]
    have hChoose : ∀ j∈rest, (F j).Nonempty := fun j hj =>
      card_pos.mp (by rw [(hEF j (sdiff_subset hj)).2]; decide)
    let choose (j : rest) : α := (hChoose j.1 j.2).choose
    let D' := rest.attach.image choose
    let C := D ∪ D'
    have hDU : D ⊆ U := hDX.trans (filter_subset ..)
    have hD'U : D' ⊆ U := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (hEF _ (sdiff_subset j.2)).1 (hChoose j.1 j.2).choose_spec
    have hCc : C.card≤D.card+rest.card := by
      have h : D'.card≤rest.card := calc
        _ ≤ rest.attach.card := card_image_le
        _ = _ := card_attach
      exact (card_union_le D D').trans (Nat.add_le_add_left h _)
    have hPart : rest.card+Y.card=E.card := card_sdiff_add_card_eq_card hYE
    refine ⟨C,union_subset hDU hD'U,?_ ,?_⟩
    · intro j hj
      by_cases h : j∈Y
      · obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp h
        exact ⟨x,mem_union_left _ hx,(mem_filter.mp hx').2⟩
      · have hr : j∈rest := mem_sdiff.mpr ⟨hj,h⟩
        exact ⟨choose ⟨j,hr⟩,mem_union_right _ (mem_image.mpr ⟨⟨j,hr⟩,mem_attach _ _,rfl⟩),
          (hChoose j hr).choose_spec⟩
    · have hCount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := E)
        (fun x j => x ∈ F j)
      change (∑ x∈U,(inc x).card) = ∑ j∈E,(U.filter (fun x => x∈F j)).card at hCount
      have hF : ∀ j∈E, (U.filter (fun x => x∈F j)).card=3 := by
        intro j hj
        have hf : U.filter (fun x => x∈F j)=F j := by
          ext x
          rw [mem_filter]
          exact ⟨fun h => h.2,fun h => ⟨(hEF j hj).1 h,h⟩⟩
        rw [hf,(hEF j hj).2]
      rw [sum_const_nat hF] at hCount
      have hN : (∑ x∈U,(inc x).card)≤U.card+X.card := by
        have hx : X.card = ∑ x∈U, (if (inc x).card=2 then 1 else 0) := by
          rw [← sum_filter]
          simp [X]
        have hOne : (∑ _x ∈ U, (1 : ℕ)) = U.card := by simp
        rw [hx,← hOne,← sum_add_distrib]
        apply sum_le_sum
        intro x hx
        have h := hLow x hx
        split <;> omega
      omega

theorem mixed_transversal {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (E : Finset ι) (F : ι → Finset α)
    (hEF : ∀ i ∈ E, F i ⊆ U ∧ ((F i).card = 2 ∨ (F i).card = 3)) :
    ∃ C ⊆ U, Hits C E F ∧ 6*C.card ≤ 2*U.card + ∑ i ∈ E, edgeWeight (F i) :=
  mixed_transversal_of_triple triple_bound U E F hEF

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

def leaves {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun x => G.degree x=1)

noncomputable def near {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Finset V) : Finset V :=
  open scoped Classical in univ.filter (fun x => ∃ y ∈ D, G.Adj x y)

theorem mem_near {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Finset V} {x : V} :
    x ∈ near G D ↔ ∃ y∈D, G.Adj x y := by simp [near]

noncomputable def supports {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  near G (leaves G)

def degreeTwo {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun x => G.degree x=2)

def leafNeighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : Finset V := G.neighborFinset x ∩ leaves G

def otherNeighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : Finset V := G.neighborFinset x \ leaves G

noncomputable def shade {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V := near G (supports G) \ (leaves G ∪ supports G)

theorem leaves_degree_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    x ∈ leaves G ↔ G.degree x=1 := by simp [leaves]

theorem leaf_uniq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    (hx : x ∈ leaves G) : ∃! y, G.Adj x y :=
  degree_eq_one_iff_existsUnique_adj.mp ((leaves_degree_iff G x).mp hx)

theorem leaf_adj_unique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (hx : x∈leaves G) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    y=z := (leaf_uniq hx).unique hxy hxz

theorem leaves_supports_disjoint {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : G.Connected) (hn : 2 < Fintype.card V) :
    Disjoint (leaves G) (supports G) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y,hy,hxy⟩ := mem_near.mp hx'
  let S : Finset V := {x,y}
  have hAll : ∀ z, z∈S := connected_closed_set hC (S := (S : Set V)) ⟨x,by simp [S]⟩ (by
    intro a b ha hab
    change a∈S at ha
    rcases mem_insert.mp ha with rfl | ha
    · change b∈S
      simp [S,leaf_adj_unique hx hab hxy]
    · have he := mem_singleton.mp ha
      subst a
      change b∈S
      simp [S,leaf_adj_unique hy hab hxy.symm])
  have hBound : Fintype.card V ≤ 2 := by
    have hs : (univ : Finset V) ⊆ S := fun z _ => hAll z
    exact (card_le_card hs).trans card_le_two
  omega

theorem supports_leaf_cover_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ x ∈ supports G, (leafNeighbors G x).card) = (leaves G).card := by
  classical
  have hDis : (supports G : Set V).PairwiseDisjoint (leafNeighbors G) := by
    intro x hx y hy hne
    change Disjoint (leafNeighbors G x) (leafNeighbors G y)
    rw [Finset.disjoint_left]
    intro z hxz hyz
    have hx' := mem_inter.mp hxz
    have hy' := mem_inter.mp hyz
    exact hne (leaf_adj_unique hx'.2 ((G.mem_neighborFinset _ _).mp hx'.1).symm
      ((G.mem_neighborFinset _ _).mp hy'.1).symm)
  rw [← card_biUnion hDis]
  congr 1
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (mem_inter.mp hxy).2
  · intro hx
    obtain ⟨y,hxy,_⟩ := leaf_uniq hx
    exact ⟨y,mem_near.mpr ⟨x,hx,hxy.symm⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm,hx⟩⟩

theorem support_leaf_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (hx : x∈supports G) :
    (leafNeighbors G x).Nonempty := by
  obtain ⟨y,hy,hxy⟩ := mem_near.mp hx
  exact ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,hy⟩⟩

theorem supports_le_leaves {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (supports G).card ≤ (leaves G).card := by
  rw [← supports_leaf_cover_count G]
  have h := sum_le_sum (s := supports G) (f := fun _ => 1) (fun x hx =>
    card_pos.mpr (support_leaf_nonempty G hx))
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one] at h
  exact h

theorem leaf_and_other_degree_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (leafNeighbors G x).card + (otherNeighbors G x).card = G.degree x := by
  unfold leafNeighbors otherNeighbors
  rw [← card_neighborFinset_eq_degree, Nat.add_comm]
  exact card_sdiff_add_card_inter (G.neighborFinset x) (leaves G)

theorem star_like_degree_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : G.Connected) (hn : 2 < Fintype.card V)
    {x : V} (hx : x∈supports G) (hNo : (otherNeighbors G x).card = 0) :
    6*gamma G ≤ 3*Fintype.card V+2*(leaves G).card+(degreeTwo G).card := by
  classical
  have hEmpty : otherNeighbors G x = ∅ := card_eq_zero.mp hNo
  have hLeaf : ∀ y, G.Adj x y → y∈leaves G := by
    intro y hy
    by_contra h
    have h' : y ∈ otherNeighbors G x := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy,h⟩
    rw [hEmpty] at h'
    exact notMem_empty _ h'
  let S : Finset V := insert x (G.neighborFinset x)
  have hxS : x∈S := mem_insert_self ..
  have hAll : ∀ z, z∈S := connected_closed_set hC (S := (S : Set V)) ⟨x,hxS⟩ (by
    intro a b ha hab
    change a∈S at ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hab)
    · have hax := ((G.mem_neighborFinset _ _).mp ha).symm
      have hbx : b=x := leaf_adj_unique (hLeaf a hax.symm) hab hax
      exact hbx ▸ hxS)
  have hDeg : 2 ≤ G.degree x := by
    have hs : (univ : Finset V) ⊆ S := fun z _ => hAll z
    have hCard := card_le_card hs
    have hxN : x ∉ G.neighborFinset x := by simp
    rw [card_univ, show S=insert x (G.neighborFinset x) from rfl, card_insert_of_notMem hxN,
      card_neighborFinset_eq_degree] at hCard
    omega
  have hl : 2≤(leaves G).card := (show 2 ≤ (G.neighborFinset x).card by
    rw [card_neighborFinset_eq_degree]; exact hDeg).trans
    (card_le_card fun y hy => hLeaf y ((G.mem_neighborFinset _ _).mp hy))
  obtain ⟨y,hy,hxy⟩ := mem_near.mp hx
  have hCover : TotalDominating G ({x,y} : Finset V) := by
    intro a
    rcases mem_insert.mp (hAll a) with rfl | h
    · exact ⟨y,by simp,hxy⟩
    · exact ⟨x,by simp,((G.mem_neighborFinset _ _).mp h).symm⟩
  have hT := gamma_le_card hCover
  have hTwo : ({x,y} : Finset V).card=2 := card_pair hxy.ne
  omega

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem pair_cover_both {α ι : Type*} [DecidableEq α] (E : Finset ι) (U : Finset α)
    (F : ι → Finset α) (hU : ∀ i ∈ E, F i ⊆ U) (hE : ∀ i ∈ E, (F i).card=2) :
    ∃ D ⊆ U, Hits D E F ∧ D.card≤E.card ∧ 3*D.card≤U.card+E.card := by
  classical
  let allC := U.powerset.filter (fun C => Hits C E F)
  obtain ⟨D,hD,hBound,hHit⟩ := pairCover F U E hU hE
  have hDa : D∈allC := mem_filter.mpr ⟨mem_powerset.mpr hD,hHit⟩
  obtain ⟨C,hC,hMin⟩ := exists_min_image allC (fun C => C.card) ⟨_,hDa⟩
  have hChoose : ∀ i∈E, (F i).Nonempty := fun i hi => card_pos.mp (by rw [hE i hi]; decide)
  let pick (i : E) := (hChoose i.1 i.2).choose
  let S := E.attach.image pick
  have hSU : S ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hU _ i.2 (hChoose i.1 i.2).choose_spec
  have hSH : Hits S E F := by
    intro i hi
    let j : E := ⟨i,hi⟩
    exact ⟨pick j,mem_image.mpr ⟨j,mem_attach _ _,rfl⟩,(hChoose i hi).choose_spec⟩
  have hSc : S.card≤E.card := card_image_le.trans card_attach.le
  have hCS := hMin S (mem_filter.mpr ⟨mem_powerset.mpr hSU,hSH⟩)
  have hCD := hMin D hDa
  exact ⟨C,mem_powerset.mp (mem_filter.mp hC).1,(mem_filter.mp hC).2,hCS.trans hSc,by omega⟩

noncomputable def uncoveredSupports {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V := supports G \ near G (supports G)

noncomputable def singletonSupports {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  (uncoveredSupports G).filter (fun x => (otherNeighbors G x).card=1)

noncomputable def degreeTwoSupports {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V := supports G ∩ degreeTwo G

theorem singleton_support_budget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (singletonSupports G).card+(supports G).card≤(degreeTwoSupports G).card+(leaves G).card := by
  classical
  let Q := singletonSupports G
  let R := supports G
  let T := degreeTwoSupports G
  have hSub : Q⊆R := (filter_subset ..).trans sdiff_subset
  have hD : ∀ x∈R, 1+(if x∈Q\T then 1 else 0) ≤ (leafNeighbors G x).card := by
    intro x hx
    have hn : 0<(leafNeighbors G x).card := card_pos.mpr (support_leaf_nonempty G hx)
    by_cases h : x∈Q\T
    · have hQ := (mem_sdiff.mp h).1
      have hOne : (otherNeighbors G x).card=1 := (mem_filter.mp hQ).2
      have hDeg : G.degree x ≠ 2 := fun he =>
        (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      have hSum := leaf_and_other_degree_sum G x
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega
  have h := sum_le_sum (s := R) hD
  rw [sum_add_distrib,← sum_filter] at h
  have hFilter : R.filter (fun x => x∈Q\T)=Q\T := by
    ext x
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hSub (sdiff_subset h),h⟩⟩
  rw [hFilter] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  change R.card + (Q\T).card ≤ ∑ x ∈ supports G, (leafNeighbors G x).card at h
  rw [supports_leaf_cover_count G] at h
  have hHelp := card_le_card_sdiff_add_card (s := Q) (t := T)
  change Q.card+R.card ≤ T.card+(leaves G).card
  omega

theorem nonleaf_adj_of_uncovered_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (hx : x∈uncoveredSupports G) :
    otherNeighbors G x ⊆ shade G := by
  intro y hy
  obtain ⟨hyN,hyL⟩ := mem_sdiff.mp hy
  have hxy := (G.mem_neighborFinset _ _).mp hyN
  have hyR : y∉supports G := fun h => (mem_sdiff.mp hx).2 (mem_near.mpr ⟨y,h,hxy⟩)
  exact mem_sdiff.mpr ⟨mem_near.mpr ⟨x,(mem_sdiff.mp hx).1,hxy.symm⟩,
    fun h => (mem_union.mp h).elim hyL hyR⟩

theorem choose_support_seed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hNonleaf : ∀ x∈supports G, (otherNeighbors G x).Nonempty) :
    ∃ K ⊆ shade G, K.card≤(supports G).card ∧
      3*K.card≤(shade G).card+(supports G).card+(singletonSupports G).card ∧
      ∀ x∈supports G, x∈near G (supports G ∪ K) := by
  classical
  let R := supports G
  let Z := shade G
  let W := uncoveredSupports G
  let Q := singletonSupports G
  let P := Q.biUnion (otherNeighbors G)
  have hQW : Q ⊆ W := filter_subset ..
  have hQR : Q ⊆ R := hQW.trans sdiff_subset
  have hPZ : P ⊆ Z := by
    intro y hy
    obtain ⟨x,hx,hy'⟩ := mem_biUnion.mp hy
    exact nonleaf_adj_of_uncovered_support G (hQW hx) hy'
  have hPQ : P.card≤Q.card := calc
    _ ≤ ∑ x∈Q, (otherNeighbors G x).card := card_biUnion_le
    _ = _ := (sum_const_nat (m := 1) (s := Q) (fun x hx => (mem_filter.mp hx).2)).trans (Nat.mul_one _)
  have hQNear : Q ⊆ near G P := by
    intro x hx
    obtain ⟨y,hy⟩ := hNonleaf x (hQR hx)
    exact mem_near.mpr ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩,(G.mem_neighborFinset _ _).mp ((mem_sdiff.mp hy).1)⟩
  let A := W \ near G P
  have hAR : A ⊆ R := sdiff_subset.trans sdiff_subset
  have hAq : Disjoint A Q := by
    rw [Finset.disjoint_left]
    intro x hx hq
    exact (mem_sdiff.mp hx).2 (hQNear hq)
  have hCount : A.card+Q.card≤R.card := by
    rw [← card_union_of_disjoint hAq]
    exact card_le_card (union_subset hAR hQR)
  have hPairs : ∀ x∈A, ∃ B ⊆ Z \ P, B.card=2 ∧ ∀ y∈B, G.Adj x y := by
    intro x hx
    have hNot : (otherNeighbors G x).card ≠ 1 := fun h => Finset.disjoint_left.mp hAq hx
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have hMany : 2≤(otherNeighbors G x).card := by
      have hPos := card_pos.mpr (hNonleaf x (hAR hx))
      omega
    obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq hMany
    refine ⟨B,?_ ,hBc,?_⟩
    · intro y hy
      have hy' := hB hy
      exact mem_sdiff.mpr ⟨nonleaf_adj_of_uncovered_support G (sdiff_subset hx) hy',
        fun h => (mem_sdiff.mp hx).2 (mem_near.mpr ⟨y,h,
          (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy').1⟩)⟩
    · exact fun y hy => (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hB hy)).1
  let F (x : V) : Finset V := if h : x∈A then (hPairs x h).choose else ∅
  have hF₁ : ∀ x∈A, F x⊆Z\P := fun x hx => by
    simpa [F,hx] using (hPairs x hx).choose_spec.1
  have hF₂ : ∀ x∈A, (F x).card=2 := fun x hx => by
    simpa [F,hx] using (hPairs x hx).choose_spec.2.1
  have hF₃ : ∀ x∈A, ∀ y∈F x, G.Adj x y := fun x hx y hy => by
    exact (hPairs x hx).choose_spec.2.2 y (by simpa [F,hx] using hy)
  obtain ⟨D,hD,hDhit,hDcard,hDweight⟩ := pair_cover_both A (Z\P) F hF₁ hF₂
  let K := P ∪ D
  have hDdis : Disjoint P D := (disjoint_sdiff : Disjoint P (Z\P)).mono_right hD
  have hKCard : K.card=P.card+D.card := card_union_of_disjoint hDdis
  have hZCard : (Z\P).card+P.card=Z.card := card_sdiff_add_card_eq_card hPZ
  refine ⟨K,union_subset hPZ (hD.trans sdiff_subset),?_ ,?_ ,?_⟩
  · change K.card ≤ R.card
    omega
  · change 3*K.card ≤ Z.card+R.card+Q.card
    omega
  · intro x hx
    by_cases hR : x∈near G R
    · obtain ⟨y,hy,hxy⟩ := mem_near.mp hR
      exact mem_near.mpr ⟨y,mem_union_left _ hy,hxy⟩
    by_cases hP : x∈near G P
    · obtain ⟨y,hy,hxy⟩ := mem_near.mp hP
      exact mem_near.mpr ⟨y,mem_union_right _ (mem_union_left _ hy),hxy⟩
    have hxA : x∈A := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hR⟩,hP⟩
    obtain ⟨y,hy,hyF⟩ := hDhit x hxA
    exact mem_near.mpr ⟨y,mem_union_right _ (mem_union_right _ hy), hF₃ x hxA y hyF⟩

end DotWOW298
end

section
namespace DotWOW298
open Finset SimpleGraph

theorem total_domination_degree_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hn : 2 < Fintype.card V) :
    6*gamma G ≤ 3*Fintype.card V+2*(leaves G).card+(degreeTwo G).card := by
  classical
  let n : ℕ := Fintype.card V
  let L := leaves G
  let R := supports G
  let Z := shade G
  let S := degreeTwo G
  let T := degreeTwoSupports G
  let Q := singletonSupports G
  have hLR : Disjoint L R := leaves_supports_disjoint G hConn hn
  have hZR : Disjoint (L∪R) Z := disjoint_sdiff
  have hPos : ∀ x : V, 0 < G.degree x := by
    have inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact fun x => hConn.preconnected.degree_pos_of_nontrivial x
  by_cases hNonleaf : ∀ x∈R, (otherNeighbors G x).Nonempty
  · obtain ⟨K,hK,hKCard,hKweight,hKdom⟩ := choose_support_seed G hNonleaf
    change K⊆Z at hK
    change K.card≤R.card at hKCard
    change 3*K.card≤Z.card+R.card+Q.card at hKweight
    have hLL := supports_le_leaves G
    change R.card≤L.card at hLL
    have hQS := singleton_support_budget G
    change Q.card+R.card≤T.card+L.card at hQS
    let D₀ := R∪K
    let U := univ \ ((L∪R)∪K)
    let E := univ \ near G D₀
    have hRnear : R ⊆ near G D₀ := hKdom
    have hLnear : L ⊆ near G D₀ := by
      intro x hx
      obtain ⟨y,hxy,_⟩ := leaf_uniq hx
      have hy : y∈R := mem_near.mpr ⟨x,hx,hxy.symm⟩
      exact mem_near.mpr ⟨y,mem_union_left _ hy,hxy⟩
    have hZnear : Z ⊆ near G D₀ := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_near.mp (mem_sdiff.mp hx).1
      exact mem_near.mpr ⟨y,mem_union_left _ hy,hxy⟩
    have hUcard : U.card + L.card+R.card+K.card = n := by
      have h := card_sdiff_add_card_eq_card (subset_univ ((L∪R)∪K))
      rw [card_union_of_disjoint (hZR.mono_right hK),card_union_of_disjoint hLR,card_univ] at h
      change U.card+(L.card+R.card+K.card)=n at h
      omega
    have hEcard : E.card+L.card+R.card+Z.card ≤ n := by
      have h := card_sdiff_add_card_eq_card (subset_univ (near G D₀))
      change E.card+(near G D₀).card=n at h
      have hs := card_le_card (union_subset (union_subset hLnear hRnear) hZnear)
      rw [card_union_of_disjoint hZR,card_union_of_disjoint hLR] at hs
      omega
    have hBinary : (E.filter (fun x => G.degree x=2)).card+T.card ≤ S.card := by
      let X := E.filter (fun x => G.degree x=2)
      have hsub : X ⊆ S := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      have hTsub : T ⊆ S := inter_subset_right
      have hDis : Disjoint X T := by
        rw [Finset.disjoint_left]
        intro x hx hxt
        exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (hRnear (mem_inter.mp hxt).1)
      change X.card+T.card≤S.card
      rw [← card_union_of_disjoint hDis]
      exact card_le_card (union_subset hsub hTsub)
    have hNbr : ∀ x∈E, G.neighborFinset x ⊆ U := by
      intro x hx y hy
      have hxy := (G.mem_neighborFinset _ _).mp hy
      have hN := (mem_sdiff.mp hx).2
      have hyL : y∉L := fun h =>
        hN (hRnear (mem_near.mpr ⟨y,h,hxy⟩))
      have hyD : y∉D₀ := fun h => hN (mem_near.mpr ⟨y,h,hxy⟩)
      exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (mem_union.mp h).elim (fun h' => (mem_union.mp h').elim hyL (fun hn => hyD (mem_union_left _ hn)))
          (fun hn => hyD (mem_union_right _ hn))⟩
    have hPoss : ∀ x∈E, ∃ A ⊆ G.neighborFinset x, A.card=min 3 (G.degree x) := by
      intro x hx
      apply exists_subset_card_eq
      exact (Nat.min_le_right ..).trans_eq (G.card_neighborFinset_eq_degree x).symm
    let F (x : V) : Finset V := if hx : x∈E then (hPoss x hx).choose else ∅
    have hFe : ∀ x∈E, F x⊆G.neighborFinset x ∧ (F x).card=min 3 (G.degree x) :=
      fun x hx => by simpa [F,hx] using (hPoss x hx).choose_spec
    have hDeg2 : ∀ x∈E, 2≤G.degree x := by
      intro x hx
      have hp := hPos x
      have hneq : G.degree x≠1 := fun h => (mem_sdiff.mp hx).2
        (hLnear ((leaves_degree_iff G x).mpr h))
      omega
    have hFe' : ∀ x∈E, F x⊆U ∧ ((F x).card=2 ∨ (F x).card=3) := by
      intro x hx
      obtain ⟨hSub,hC⟩ := hFe x hx
      have h := hDeg2 x hx
      refine ⟨hSub.trans (hNbr x hx),?_⟩
      omega
    obtain ⟨C,hCU,hCovers,hCost⟩ := mixed_transversal U E F hFe'
    have hWeight : (∑ x∈E, edgeWeight (F x)) = E.card+(E.filter (fun x => G.degree x=2)).card := by
      have hP : ∀ x∈E, edgeWeight (F x) = 1 + if G.degree x=2 then 1 else 0 := by
        intro x hx
        have h := hDeg2 x hx
        rw [edgeWeight, (hFe x hx).2]
        split <;> split <;> omega
      rw [sum_congr rfl hP,sum_add_distrib,← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [hWeight] at hCost
    have hTotal : TotalDominating G (D₀∪C) := by
      intro x
      by_cases hx : x∈near G D₀
      · obtain ⟨y,hy,hxy⟩ := mem_near.mp hx
        exact ⟨y,mem_union_left _ hy,hxy⟩
      · have hXE : x∈E := mem_sdiff.mpr ⟨mem_univ _,hx⟩
        obtain ⟨y,hyC,hyF⟩ := hCovers x hXE
        exact ⟨y,mem_union_right _ hyC,(G.mem_neighborFinset _ _).mp ((hFe x hXE).1 hyF)⟩
    have hGamma := gamma_le_card hTotal
    have hCcard : (D₀∪C).card≤R.card+K.card+C.card :=
      (card_union_le D₀ C).trans (Nat.add_le_add_right (card_union_le R K) _)
    change 6*gamma G≤3*n+2*L.card+S.card
    omega
  · push Not at hNonleaf
    obtain ⟨x,hx,hNo⟩ := hNonleaf
    exact star_like_degree_bound G hConn hn hx (card_eq_zero.mpr hNo)

theorem high_cutoff_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hn : 2 < Fintype.card V)
    (hHigh : (∑ x, lowWeight (G.degree x)) ≤ G.edgeFinset.card) :
    gamma G ≤ annihilation G := by
  let inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [lowWeight_partition G] at hHigh
  have hA := highDegreeBudget G (fun x => hConn.preconnected.degree_pos_of_nontrivial x) hHigh
  have hD := total_domination_degree_weight G hConn hn
  change (3*Fintype.card V+2*(leaves G).card+(degreeTwo G).card)/6≤annihilation G at hA
  omega

end DotWOW298
end

open SimpleGraph
open scoped BigOperators

theorem Conjectures.WrittenOnTheWall.AnnihilationTotalDomination : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let τ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, ∃ w ∈ D, G.Adj v w}
      let C := ∃ u v : V, u ≠ v ∧
        2 ≤ (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
      let A := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧
        (∑ v ∈ S, G.degree v) ≤ G.edgeFinset.card}
      τ ≤ A + (if C then 0 else 1)) := by
  intro V instFin instEq G instAdj hConn hOrder
  classical
  change DotWOW298.gamma G ≤ DotWOW298.annihilation G +
    (if ∃ u v : V, u ≠ v ∧
      2 ≤ (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card then 0 else 1)
  by_cases hCut : G.edgeFinset.card < ∑ x, DotWOW298.lowWeight (G.degree x)
  · obtain ⟨hStrong,hWeak⟩ := DotWOW298.lowCutoff_complete hOrder G hConn hCut
    by_cases hFlag : ∃ u v : V, u ≠ v ∧
      2 ≤ (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
    · simpa only [ite_eq_left hFlag, Nat.add_zero] using
        hStrong ((DotWOW298.fourCycle_iff_frozen G).mpr hFlag)
    · simpa only [ite_eq_right hFlag] using hWeak
  · have hDone := DotWOW298.high_cutoff_complete G hConn hOrder (Nat.le_of_not_gt hCut)
    exact hDone.trans (Nat.le_add_right _ _)
