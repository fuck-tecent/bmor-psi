import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# Switching, Balls, Simple Cycles, and McKay Switching

Helper module for `M5RandGraph`:
- Basic cardinality and non-emptiness lemmas for `TwoPartDesign` and `ConfigSpace`
- Graph distance, ball-size bounds (`2 * dMax ^ k`), and bad-edge bound (`8 * dMax ^ (2 * L)`)
- Simple cyclically immersed closed paths and stripping of immersed closed paths
- Positive edge stubs (`PosStub`), `shortStubs`, and `switchA` / `switchB`
- Abstract McKay switching lemma and specialization to `switchA` and `switchB`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section DesignBasics

lemma card_VA_at_eq_filter (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) :
    Fintype.card (VA_at D r t) =
      (Finset.univ.filter (fun x : D.VA r => t ∈ D.linkA r x)).card := by
  simpa using Fintype.card_subtype (fun x : D.VA r => t ∈ D.linkA r x)

lemma card_VB_at_eq_filter (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) :
    Fintype.card (VB_at D r t) =
      (Finset.univ.filter (fun y : D.VB r => t ∈ D.linkB r y)).card := by
  simpa using Fintype.card_subtype (fun y : D.VB r => t ∈ D.linkB r y)

lemma card_VA_at_true_eq_false (D : TwoPartDesign) (r : ℕ) (s : D.S) :
    Fintype.card (VA_at D r (s, true)) = Fintype.card (VA_at D r (s, false)) := by
  rw [card_VA_at_eq_filter, card_VA_at_eq_filter]
  simpa [invLetter] using D.balancedA r (s, true)

lemma card_VB_at_true_eq_false (D : TwoPartDesign) (r : ℕ) (s : D.S) :
    Fintype.card (VB_at D r (s, true)) = Fintype.card (VB_at D r (s, false)) := by
  rw [card_VB_at_eq_filter, card_VB_at_eq_filter]
  simpa [invLetter] using D.balancedB r (s, true)

lemma configSpace_nonempty (D : TwoPartDesign) (r : ℕ) : Nonempty (ConfigSpace D r) := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro s
    exact Fintype.equivOfCardEq (card_VA_at_true_eq_false D r s)
  · intro s
    exact Fintype.equivOfCardEq (card_VB_at_true_eq_false D r s)

lemma pMin_mul_n_le_card_VA_at (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) :
    D.pMin * (D.n r : ℝ) ≤ (Fintype.card (VA_at D r t) : ℝ) := by
  rw [card_VA_at_eq_filter]
  simpa [TwoPartDesign.n] using D.pMinA r t

lemma pMin_mul_n_le_card_VB_at (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) :
    D.pMin * (D.n r : ℝ) ≤ (Fintype.card (VB_at D r t) : ℝ) := by
  rw [card_VB_at_eq_filter]
  simpa [TwoPartDesign.n] using D.pMinB r t

lemma pMin_mul_n_le_partSize (D : TwoPartDesign) (r : ℕ) (e : Prescription D r) :
    D.pMin * (D.n r : ℝ) ≤ (e.partSize : ℝ) := by
  cases e with
  | inA s x y => exact pMin_mul_n_le_card_VA_at D r (s, true)
  | inB s x y => exact pMin_mul_n_le_card_VB_at D r (s, true)

lemma configGraph_deg_bounds (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (v : D.VA r ⊕ D.VB r) :
    D.dMin ≤ ((configGraph D r Φ).outLabels v).card ∧
      ((configGraph D r Φ).outLabels v).card ≤ D.dMax := by
  cases v with
  | inl x =>
    rw [configGraph_outLabels_inl]
    exact D.degA r x
  | inr y =>
    rw [configGraph_outLabels_inr]
    exact D.degB r y

lemma two_le_dMax (D : TwoPartDesign) : 2 ≤ D.dMax := by
  have h1 : 5 ≤ D.dMin := D.hdMin
  have h2 : D.dMin ≤ D.dMax := D.hdLe
  omega

end DesignBasics

section ReachabilityAndBalls

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

lemma reachableIn_refl (Γ : LabeledGraph S V) (k : ℕ) (u : V) :
    ReachableIn Γ k u u :=
  ⟨[], Nat.zero_le k, rfl⟩

lemma reachableIn_mono (Γ : LabeledGraph S V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {u v : V}
    (hr : ReachableIn Γ k₁ u v) : ReachableIn Γ k₂ u v := by
  rcases hr with ⟨w, hw, hfol⟩
  exact ⟨w, le_trans hw h, hfol⟩

omit [Fintype S] [DecidableEq S] in
lemma invWord_length (w : List (SignedLetter S)) : (invWord w).length = w.length := by
  simp [invWord]

lemma reachableIn_symm (Γ : LabeledGraph S V) {k : ℕ} {u v : V}
    (hr : ReachableIn Γ k u v) : ReachableIn Γ k v u := by
  rcases hr with ⟨w, hw, hfol⟩
  refine ⟨invWord w, ?_, Γ.follow_invWord u v w hfol⟩
  simpa [invWord_length] using hw

lemma reachableIn_trans (Γ : LabeledGraph S V) {k₁ k₂ : ℕ} {u v w : V}
    (h1 : ReachableIn Γ k₁ u v) (h2 : ReachableIn Γ k₂ v w) :
    ReachableIn Γ (k₁ + k₂) u w := by
  rcases h1 with ⟨w₁, hw₁, hf₁⟩
  rcases h2 with ⟨w₂, hw₂, hf₂⟩
  refine ⟨w₁ ++ w₂, ?_, ?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add hw₁ hw₂
  · rw [Γ.follow_append, hf₁]
    exact hf₂

lemma reachableIn_step (Γ : LabeledGraph S V) {u v : V} {l : SignedLetter S}
    (h : Γ.step u l = some v) : ReachableIn Γ 1 u v :=
  ⟨[l], le_rfl, by simp [h]⟩

/-- Outgoing neighbors of `x` in `Γ`. -/
def stepImage (Γ : LabeledGraph S V) (x : V) : Finset V :=
  (Γ.outLabels x).biUnion (fun l =>
    match Γ.step x l with
    | some y => {y}
    | none => ∅)

lemma mem_stepImage_iff (Γ : LabeledGraph S V) (x y : V) :
    y ∈ stepImage Γ x ↔ ∃ l : SignedLetter S, Γ.step x l = some y := by
  simp only [stepImage, Finset.mem_biUnion, LabeledGraph.outLabels, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, _, hy⟩
    cases hs : Γ.step x l with
    | none => simp [hs] at hy
    | some z =>
      simp only [hs, Finset.mem_singleton] at hy
      subst hy
      exact ⟨l, hs⟩
  · rintro ⟨l, hs⟩
    refine ⟨l, ?_, ?_⟩
    · simp [hs]
    · simp [hs]

lemma card_stepImage_le (Γ : LabeledGraph S V) (x : V) :
    (stepImage Γ x).card ≤ (Γ.outLabels x).card := by
  have h1 : (stepImage Γ x).card ≤
      ∑ l ∈ Γ.outLabels x, (match Γ.step x l with | some y => ({y} : Finset V) | none => ∅).card :=
    Finset.card_biUnion_le
  have h2 : ∑ l ∈ Γ.outLabels x,
      (match Γ.step x l with | some y => ({y} : Finset V) | none => ∅).card ≤
      ∑ _l ∈ Γ.outLabels x, 1 := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    cases Γ.step x l <;> simp
  exact le_trans h1 (by simpa using h2)

/-- Ball of radius `k` around `u` in `Γ`. -/
noncomputable def graphBall (Γ : LabeledGraph S V) (k : ℕ) (u : V) : Finset V :=
  letI := Classical.decPred (fun v : V => ReachableIn Γ k u v)
  Finset.univ.filter (fun v => ReachableIn Γ k u v)

lemma mem_graphBall (Γ : LabeledGraph S V) (k : ℕ) (u v : V) :
    v ∈ graphBall Γ k u ↔ ReachableIn Γ k u v := by
  classical
  simp [graphBall]

lemma graphBall_zero (Γ : LabeledGraph S V) (u : V) :
    graphBall Γ 0 u = {u} := by
  ext v
  rw [mem_graphBall, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, hfol⟩
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst hnil
    simp only [LabeledGraph.follow_nil, Option.some.injEq] at hfol
    exact hfol.symm
  · intro hv
    subst hv
    exact reachableIn_refl Γ 0 _

lemma graphBall_succ_subset (Γ : LabeledGraph S V) (k : ℕ) (u : V) :
    graphBall Γ (k + 1) u ⊆ insert u ((graphBall Γ k u).biUnion (stepImage Γ)) := by
  intro v hv
  rw [mem_graphBall] at hv
  rcases hv with ⟨w, hw, hfol⟩
  rcases w.eq_nil_or_concat with rfl | ⟨w', l, rfl⟩
  · simp only [LabeledGraph.follow_nil, Option.some.injEq] at hfol
    subst hfol
    exact Finset.mem_insert_self u _
  · rw [List.concat_eq_append, Γ.follow_append] at hfol
    cases hf : Γ.follow u w' with
    | none => simp [hf] at hfol
    | some x =>
      simp only [hf, Option.bind_some, LabeledGraph.follow_cons, LabeledGraph.follow_nil] at hfol
      cases hs : Γ.step x l with
      | none => simp [hs] at hfol
      | some z =>
        simp only [hs, Option.bind_some, Option.some.injEq] at hfol
        subst hfol
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨x, ?_, ?_⟩
        · rw [mem_graphBall]
          refine ⟨w', ?_, hf⟩
          simp only [List.length_concat] at hw
          omega
        · rw [mem_stepImage_iff]
          exact ⟨l, hs⟩

lemma graphBall_card_le_two_mul_pow_sub_one (Γ : LabeledGraph S V) (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ x : V, (Γ.outLabels x).card ≤ d) (k : ℕ) (u : V) :
    (graphBall Γ k u).card ≤ 2 * d ^ k - 1 := by
  induction k with
  | zero =>
    rw [graphBall_zero]
    simp
  | succ k ih =>
    have hsub := Finset.card_le_card (graphBall_succ_subset Γ k u)
    have hins : (insert u ((graphBall Γ k u).biUnion (stepImage Γ))).card ≤
        1 + ((graphBall Γ k u).biUnion (stepImage Γ)).card := by
      have := Finset.card_insert_le u ((graphBall Γ k u).biUnion (stepImage Γ))
      omega
    have hbi : ((graphBall Γ k u).biUnion (stepImage Γ)).card ≤ (graphBall Γ k u).card * d := by
      calc ((graphBall Γ k u).biUnion (stepImage Γ)).card
          ≤ ∑ x ∈ graphBall Γ k u, (stepImage Γ x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ graphBall Γ k u, d :=
            Finset.sum_le_sum (fun x _ => le_trans (card_stepImage_le Γ x) (hdeg x))
        _ = (graphBall Γ k u).card * d := by simp
    have hdpos : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have hstep : 1 + (2 * d ^ k - 1) * d ≤ 2 * d ^ (k + 1) - 1 := by
      have hmul : (2 * d ^ k - 1) * d = 2 * d ^ (k + 1) - d := by
        rw [Nat.sub_mul, one_mul, pow_succ]
        ring_nf
      rw [hmul]
      have hge : d ≤ 2 * d ^ (k + 1) := by
        calc d = 1 * d := (one_mul d).symm
          _ ≤ (2 * d ^ k) * d := Nat.mul_le_mul_right d (by omega)
          _ = 2 * d ^ (k + 1) := by rw [pow_succ]; ring
      omega
    calc (graphBall Γ (k + 1) u).card
        ≤ 1 + ((graphBall Γ k u).biUnion (stepImage Γ)).card := le_trans hsub hins
      _ ≤ 1 + (graphBall Γ k u).card * d := Nat.add_le_add_left hbi 1
      _ ≤ 1 + (2 * d ^ k - 1) * d := Nat.add_le_add_left (Nat.mul_le_mul_right d ih) 1
      _ ≤ 2 * d ^ (k + 1) - 1 := hstep

lemma graphBall_card_le (Γ : LabeledGraph S V) (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ x : V, (Γ.outLabels x).card ≤ d) (k : ℕ) (u : V) :
    (graphBall Γ k u).card ≤ 2 * d ^ k :=
  le_trans (graphBall_card_le_two_mul_pow_sub_one Γ d hd hdeg k u) (Nat.sub_le _ 1)

/-- Upper bound `N_n = 8 * dMax ^ (2 * L)` on edges near a given edge. -/
def switchBadBound (D : TwoPartDesign) (L : ℕ) : ℕ :=
  8 * D.dMax ^ (2 * L)

lemma card_near_A (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r) (s : D.S)
    (x y : D.VA r) :
    let Γ := configGraph D r Φ
    let B := graphBall Γ (2 * L) (Sum.inl x) ∪ graphBall Γ (2 * L) (Sum.inl y)
    letI := Classical.decPred (fun x' : VA_at D r (s, true) =>
      Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B)
    (Finset.univ.filter (fun x' : VA_at D r (s, true) =>
      Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B)).card ≤ switchBadBound D L := by
  intro Γ B
  have hdeg : ∀ v : D.VA r ⊕ D.VB r, (Γ.outLabels v).card ≤ D.dMax :=
    fun v => (configGraph_deg_bounds D r Φ v).2
  have hB : B.card ≤ 4 * D.dMax ^ (2 * L) := by
    have h1 := graphBall_card_le Γ D.dMax (two_le_dMax D) hdeg (2 * L) (Sum.inl x)
    have h2 := graphBall_card_le Γ D.dMax (two_le_dMax D) hdeg (2 * L) (Sum.inl y)
    have hu := Finset.card_union_le (graphBall Γ (2 * L) (Sum.inl x))
      (graphBall Γ (2 * L) (Sum.inl y))
    change (graphBall Γ (2 * L) (Sum.inl x) ∪ graphBall Γ (2 * L) (Sum.inl y)).card ≤ _
    omega
  let F1 : Finset (VA_at D r (s, true)) := Finset.univ.filter (fun x' => Sum.inl x'.1 ∈ B)
  let F2 : Finset (VA_at D r (s, true)) :=
    Finset.univ.filter (fun x' => Sum.inl (Φ.matchA s x').1 ∈ B)
  have hsub : (@Finset.univ (VA_at D r (s, true)) _).filter (fun x' =>
      Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B) ⊆ F1 ∪ F2 := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [Finset.mem_union]
    rcases hx' with h1 | h2
    · exact Or.inl (by simp [F1, h1])
    · exact Or.inr (by simp [F2, h2])
  have hF1 : F1.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun x' => (Sum.inl x'.1 : D.VA r ⊕ D.VB r)) ?_ ?_
    · intro x' hx'
      simp only [Finset.mem_coe, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'
    · intro a _ b _ hab
      exact Subtype.ext (Sum.inl.inj hab)
  have hF2 : F2.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun x' => (Sum.inl (Φ.matchA s x').1 : D.VA r ⊕ D.VB r))
      ?_ ?_
    · intro x' hx'
      simp only [Finset.mem_coe, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'
    · intro a _ b _ hab
      have hval : Φ.matchA s a = Φ.matchA s b := Subtype.ext (Sum.inl.inj hab)
      exact (Φ.matchA s).injective hval
  have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le F1 F2)
  dsimp only [switchBadBound]
  calc _ ≤ (F1 ∪ F2).card := Finset.card_le_card (by
          convert hsub using 1
          ext z; simp)
    _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
    _ ≤ 8 * D.dMax ^ (2 * L) := by omega

lemma card_near_B (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r) (s : D.S)
    (x y : D.VB r) :
    let Γ := configGraph D r Φ
    let B := graphBall Γ (2 * L) (Sum.inr x) ∪ graphBall Γ (2 * L) (Sum.inr y)
    letI := Classical.decPred (fun x' : VB_at D r (s, true) =>
      Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B)
    (Finset.univ.filter (fun x' : VB_at D r (s, true) =>
      Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B)).card ≤ switchBadBound D L := by
  intro Γ B
  have hdeg : ∀ v : D.VA r ⊕ D.VB r, (Γ.outLabels v).card ≤ D.dMax :=
    fun v => (configGraph_deg_bounds D r Φ v).2
  have hB : B.card ≤ 4 * D.dMax ^ (2 * L) := by
    have h1 := graphBall_card_le Γ D.dMax (two_le_dMax D) hdeg (2 * L) (Sum.inr x)
    have h2 := graphBall_card_le Γ D.dMax (two_le_dMax D) hdeg (2 * L) (Sum.inr y)
    have hu := Finset.card_union_le (graphBall Γ (2 * L) (Sum.inr x))
      (graphBall Γ (2 * L) (Sum.inr y))
    change (graphBall Γ (2 * L) (Sum.inr x) ∪ graphBall Γ (2 * L) (Sum.inr y)).card ≤ _
    omega
  let F1 : Finset (VB_at D r (s, true)) := Finset.univ.filter (fun x' => Sum.inr x'.1 ∈ B)
  let F2 : Finset (VB_at D r (s, true)) :=
    Finset.univ.filter (fun x' => Sum.inr (Φ.matchB s x').1 ∈ B)
  have hsub : (@Finset.univ (VB_at D r (s, true)) _).filter (fun x' =>
      Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B) ⊆ F1 ∪ F2 := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [Finset.mem_union]
    rcases hx' with h1 | h2
    · exact Or.inl (by simp [F1, h1])
    · exact Or.inr (by simp [F2, h2])
  have hF1 : F1.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun x' => (Sum.inr x'.1 : D.VA r ⊕ D.VB r)) ?_ ?_
    · intro x' hx'
      simp only [Finset.mem_coe, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'
    · intro a _ b _ hab
      exact Subtype.ext (Sum.inr.inj hab)
  have hF2 : F2.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun x' => (Sum.inr (Φ.matchB s x').1 : D.VA r ⊕ D.VB r))
      ?_ ?_
    · intro x' hx'
      simp only [Finset.mem_coe, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'
    · intro a _ b _ hab
      have hval : Φ.matchB s a = Φ.matchB s b := Subtype.ext (Sum.inr.inj hab)
      exact (Φ.matchB s).injective hval
  dsimp only [switchBadBound]
  calc _ ≤ (F1 ∪ F2).card := Finset.card_le_card (by
          convert hsub using 1
          ext z; simp)
    _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
    _ ≤ 8 * D.dMax ^ (2 * L) := by omega

end ReachabilityAndBalls

section PathsAndSimpleCycles

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A simple (vertex-injective) cyclically immersed closed path in `Γ`. -/
def IsSimpleCycle (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ)) : Prop :=
  IsCyclicallyImmersed Γ p ∧ (p.map OrientedEdge.src).Nodup

/-- Reverse an edge path. -/
def revPath {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) : List (OrientedEdge Γ) :=
  (p.map OrientedEdge.rev).reverse

lemma revPath_length {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) :
    (revPath p).length = p.length := by
  simp [revPath]

lemma revPath_getElem {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) (i : ℕ)
    (hi : i < (revPath p).length) :
    (revPath p)[i]'hi = (p[p.length - 1 - i]'(by rw [revPath_length] at hi; omega)).rev := by
  simp only [revPath, List.getElem_reverse, List.length_map, List.getElem_map]

lemma follow_of_isValidPath (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsValidPath Γ p) (hpos : 0 < p.length) :
    Γ.follow (p[0]'hpos).src (p.map OrientedEdge.letter) =
      some (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst := by
  induction p with
  | nil => exact absurd rfl hp.1
  | cons e t ih =>
    cases t with
    | nil =>
      simp [e.hstep]
    | cons e' t' =>
      have hsrc : e'.src = e.dst := hp.2 0 (by simp)
      have hvt : IsValidPath Γ (e' :: t') := by
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        intro i hi
        exact hp.2 (i + 1) (by simpa using Nat.add_lt_add_right hi 1)
      have iht := ih hvt (by simp)
      simp only [List.map_cons, LabeledGraph.follow_cons, List.getElem_cons_zero, e.hstep,
        Option.bind_some]
      rw [← hsrc]
      simpa using iht

lemma reachableIn_of_isValidPath (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsValidPath Γ p) (hpos : 0 < p.length) :
    ReachableIn Γ p.length (p[0]'hpos).src
      (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst :=
  ⟨p.map OrientedEdge.letter, by simp, follow_of_isValidPath Γ p hp hpos⟩

lemma isImmersedPath_sublist_slice (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsImmersedPath Γ p) (a len : ℕ) (hlen : 0 < len) (hbnd : a + len ≤ p.length) :
    let q := (p.drop a).take len
    IsImmersedPath Γ q ∧ q.length = len ∧
      ∀ (i : ℕ) (hi : i < q.length), q[i]'hi = p[a + i]'(by
        have hql : q.length = len := by simp [q]; omega
        omega) := by
  intro q
  have hql : q.length = len := by
    simp only [q, List.length_take, List.length_drop]
    omega
  have hget : ∀ (i : ℕ) (hi : i < q.length), q[i]'hi = p[a + i]'(by omega) := by
    intro i hi
    simp only [q, List.getElem_take, List.getElem_drop]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hql, hget⟩
  · intro hnil
    rw [hnil] at hql
    simp at hql
    omega
  · intro i hi
    rw [hget (i + 1) hi, hget i (Nat.lt_of_succ_lt hi)]
    have h1 : a + i + 1 < p.length := by omega
    simpa [Nat.add_assoc] using hp.1.2 (a + i) h1
  · intro i hi
    rw [hget (i + 1) hi, hget i (Nat.lt_of_succ_lt hi)]
    have h1 : a + i + 1 < p.length := by omega
    simpa [Nat.add_assoc] using hp.2 (a + i) h1

/-- Strip cancelling first/last edge pairs from a closed immersed path to produce a
    cyclically immersed closed path of no greater length. -/
lemma strip_immersed_closed_path (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsImmersedPath Γ p)
    (hclosed : ∀ hpos : 0 < p.length,
      (p[0]'hpos).src = (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst) :
    ∃ q : List (OrientedEdge Γ), IsCyclicallyImmersed Γ q ∧ q.length ≤ p.length := by
  classical
  have hmain : ∀ n : ℕ, ∀ p : List (OrientedEdge Γ), p.length ≤ n →
      IsImmersedPath Γ p →
      (∀ hpos : 0 < p.length,
        (p[0]'hpos).src = (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst) →
      ∃ q : List (OrientedEdge Γ), IsCyclicallyImmersed Γ q ∧ q.length ≤ p.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hlen hp hcl
      have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1.1
      by_cases hcyc : (p[0]'hpos).letter ≠
          invLetter (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).letter
      · exact ⟨p, ⟨hp, fun _ => ⟨hcl hpos, hcyc⟩⟩, le_rfl⟩
      · push Not at hcyc
        have hlen_ge3 : 3 ≤ p.length := by
          by_contra hlt
          have h12 : p.length = 1 ∨ p.length = 2 := by omega
          rcases h12 with h1 | h2
          · have hidx : p.length - 1 = 0 := by omega
            have heq : (p[0]'hpos).letter = invLetter (p[0]'hpos).letter := by
              simpa [hidx] using hcyc
            exact invLetter_ne_self (p[0]'hpos).letter heq.symm
          · have hstep := hp.2 0 (by omega)
            have hidx : p.length - 1 = 1 := by omega
            have heq : (p[0]'hpos).letter = invLetter (p[1]'(by omega)).letter := by
              simpa [hidx] using hcyc
            have heq' : (p[1]'(by omega)).letter = invLetter (p[0]'hpos).letter := by
              rw [heq, invLetter_invLetter]
            exact hstep heq'
        have hrev_eq : (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).rev = p[0]'hpos := by
          apply OrientedEdge.ext
          · exact (hcl hpos).symm
          · exact hcyc.symm
        have hsrc_last : (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).src =
            (p[0]'hpos).dst := by
          have := congrArg OrientedEdge.dst hrev_eq
          simpa [OrientedEdge.rev] using this
        have hslice := isImmersedPath_sublist_slice Γ p hp 1 (p.length - 2)
          (by omega) (by omega)
        let p' := (p.drop 1).take (p.length - 2)
        have hp'len : p'.length = p.length - 2 := hslice.2.1
        have hp'get : ∀ (i : ℕ) (hi : i < p'.length), p'[i]'hi = p[1 + i]'(by omega) :=
          hslice.2.2
        have hp'cl : ∀ hpos' : 0 < p'.length,
            (p'[0]'hpos').src = (p'[p'.length - 1]'(Nat.sub_lt hpos' Nat.zero_lt_one)).dst := by
          intro hpos'
          rw [hp'get 0 hpos', hp'get (p'.length - 1) (Nat.sub_lt hpos' Nat.zero_lt_one)]
          have h1 : (p[1]'(by omega)).src = (p[0]'hpos).dst := hp.1.2 0 (by omega)
          have h2 : (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).src =
              (p[p.length - 2]'(by omega)).dst := by
            have := hp.1.2 (p.length - 2) (by omega)
            have heq1 : p.length - 2 + 1 = p.length - 1 := by omega
            simpa [heq1] using this
          have hidx : 1 + (p'.length - 1) = p.length - 2 := by omega
          have h3 : (p[1 + (p'.length - 1)]'(by omega)).dst =
              (p[p.length - 2]'(by omega)).dst := by
            simp only [hidx]
          rw [h3, ← h2, hsrc_last]
          simpa using h1
        have hlt_n : p'.length < n := by omega
        rcases ih p'.length hlt_n p' le_rfl hslice.1 hp'cl with ⟨q, hq, hqlen⟩
        exact ⟨q, hq, le_trans hqlen (by omega)⟩
  exact hmain p.length p le_rfl hp hclosed

/-- Every cyclically immersed closed path contains a simple cycle of no greater length. -/
lemma exists_simpleCycle_le_of_cyclicallyImmersed (Γ : LabeledGraph S V)
    (p : List (OrientedEdge Γ)) (hp : IsCyclicallyImmersed Γ p) :
    ∃ q : List (OrientedEdge Γ), IsSimpleCycle Γ q ∧ q.length ≤ p.length := by
  classical
  have hmain : ∀ n : ℕ, ∀ p : List (OrientedEdge Γ), p.length ≤ n →
      IsCyclicallyImmersed Γ p →
      ∃ q : List (OrientedEdge Γ), IsSimpleCycle Γ q ∧ q.length ≤ p.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hlen hp
      by_cases hnd : (p.map OrientedEdge.src).Nodup
      · exact ⟨p, ⟨hp, hnd⟩, le_rfl⟩
      · rw [List.nodup_iff_injective_getElem] at hnd
        simp only [Function.Injective, not_forall] at hnd
        rcases hnd with ⟨i, j, hsrc, hne⟩
        have hi : i.1 < p.length := by simpa using i.2
        have hj : j.1 < p.length := by simpa using j.2
        have hsrc' : (p[i.1]'hi).src = (p[j.1]'hj).src := by simpa using hsrc
        have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        have hord : ∃ a b : ℕ, ∃ (hab : a < b) (hblt : b < p.length),
            (p[a]'(Nat.lt_trans hab hblt)).src = (p[b]'hblt).src := by
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact ⟨i.1, j.1, hlt, hj, hsrc'⟩
          · exact ⟨j.1, i.1, hgt, hi, hsrc'.symm⟩
        rcases hord with ⟨a, b, hab, hblt, hab_src⟩
        have hslice := isImmersedPath_sublist_slice Γ p hp.1 a (b - a)
          (by omega) (by omega)
        let s := (p.drop a).take (b - a)
        have hslen : s.length = b - a := hslice.2.1
        have hsget : ∀ (k : ℕ) (hk : k < s.length), s[k]'hk = p[a + k]'(by omega) :=
          hslice.2.2
        have hscl : ∀ hpos' : 0 < s.length,
            (s[0]'hpos').src = (s[s.length - 1]'(Nat.sub_lt hpos' Nat.zero_lt_one)).dst := by
          intro hpos'
          rw [hsget 0 hpos', hsget (s.length - 1) (Nat.sub_lt hpos' Nat.zero_lt_one)]
          have hstep := hp.1.1.2 (b - 1) (by omega)
          have h1 : b - 1 + 1 = b := by omega
          have h2 : a + (s.length - 1) = b - 1 := by omega
          have h3 : (p[a + (s.length - 1)]'(by omega)).dst = (p[b - 1]'(by omega)).dst := by
            simp only [h2]
          have h4 : (p[b]'hblt).src = (p[b - 1]'(by omega)).dst := by
            simpa [h1] using hstep
          rw [h3, ← h4]
          simpa using hab_src
        rcases strip_immersed_closed_path Γ s hslice.1 hscl with ⟨q₀, hq₀, hq₀len⟩
        have hlt_n : q₀.length < n := by omega
        rcases ih q₀.length hlt_n q₀ le_rfl hq₀ with ⟨q, hq, hqlen⟩
        exact ⟨q, hq, le_trans hqlen (le_trans hq₀len (by omega))⟩
  exact hmain p.length p le_rfl hp

lemma girthGe_iff_simpleCycle (Γ : LabeledGraph S V) (L : ℕ) :
    GirthGe Γ L ↔ ∀ p : List (OrientedEdge Γ), IsSimpleCycle Γ p → L ≤ p.length := by
  constructor
  · intro hg p hp
    exact hg p hp.1
  · intro hs p hp
    rcases exists_simpleCycle_le_of_cyclicallyImmersed Γ p hp with ⟨q, hq, hqlen⟩
    exact le_trans (hs q hq) hqlen

lemma revPath_isCyclicallyImmersed (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsCyclicallyImmersed Γ p) : IsCyclicallyImmersed Γ (revPath p) := by
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1.1.1
  have hlen : (revPath p).length = p.length := revPath_length p
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  · intro i hi
    rw [revPath_getElem p (i + 1) hi, revPath_getElem p i (Nat.lt_of_succ_lt hi)]
    simp only [OrientedEdge.rev]
    have hidx : p.length - 1 - i = (p.length - 1 - (i + 1)) + 1 := by omega
    have hstep := hp.1.1.2 (p.length - 1 - (i + 1)) (by omega)
    have hstep' : (p[p.length - 1 - i]'(by omega)).src =
        (p[p.length - 1 - (i + 1)]'(by omega)).dst := by
      simpa [hidx] using hstep
    exact hstep'.symm
  · intro i hi
    rw [revPath_getElem p (i + 1) hi, revPath_getElem p i (Nat.lt_of_succ_lt hi)]
    simp only [OrientedEdge.rev, invLetter_invLetter]
    have hidx : p.length - 1 - i = (p.length - 1 - (i + 1)) + 1 := by omega
    have hstep := hp.1.2 (p.length - 1 - (i + 1)) (by omega)
    have hstep' : (p[p.length - 1 - i]'(by omega)).letter ≠
        invLetter (p[p.length - 1 - (i + 1)]'(by omega)).letter := by
      simpa [hidx] using hstep
    intro heq
    exact hstep' heq.symm
  · intro hpos'
    rw [revPath_getElem p 0 hpos',
      revPath_getElem p ((revPath p).length - 1) (Nat.sub_lt hpos' Nat.zero_lt_one)]
    have hidx1 : p.length - 1 - 0 = p.length - 1 := by omega
    have hidx2 : p.length - 1 - ((revPath p).length - 1) = 0 := by omega
    simp only [OrientedEdge.rev, invLetter_invLetter]
    have hcl := hp.2 hpos
    constructor
    · have ha : (p[p.length - 1 - 0]'(by omega)).dst =
          (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst := by simp only [hidx1]
      have hb : (p[p.length - 1 - ((revPath p).length - 1)]'(by omega)).src =
          (p[0]'hpos).src := by simp only [hidx2]
      rw [ha, hb]
      exact hcl.1.symm
    · have ha : (p[p.length - 1 - 0]'(by omega)).letter =
          (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).letter := by simp only [hidx1]
      have hb : (p[p.length - 1 - ((revPath p).length - 1)]'(by omega)).letter =
          (p[0]'hpos).letter := by simp only [hidx2]
      rw [ha, hb]
      intro heq
      exact hcl.2 heq.symm

lemma revPath_isSimpleCycle (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsSimpleCycle Γ p) : IsSimpleCycle Γ (revPath p) := by
  refine ⟨revPath_isCyclicallyImmersed Γ p hp.1, ?_⟩
  rw [List.nodup_iff_injective_getElem]
  intro fi fj heq
  have hi : fi.1 < p.length := by simpa [revPath_length] using fi.2
  have hj : fj.1 < p.length := by simpa [revPath_length] using fj.2
  simp only [List.getElem_map] at heq
  rw [revPath_getElem p fi.1 (by rw [revPath_length]; exact hi),
    revPath_getElem p fj.1 (by rw [revPath_length]; exact hj)] at heq
  simp only [OrientedEdge.rev] at heq
  have hdst : ∀ (k : ℕ) (hk : k < p.length),
      (p[k]'hk).dst = (p[(k + 1) % p.length]'(Nat.mod_lt _ (by omega))).src := by
    intro k hk
    by_cases hlast : k + 1 < p.length
    · have hmod : (k + 1) % p.length = k + 1 := Nat.mod_eq_of_lt hlast
      have h0 : (p[(k + 1) % p.length]'(Nat.mod_lt _ (by omega))).src =
          (p[k + 1]'hlast).src := by simp only [hmod]
      rw [h0]
      exact (hp.1.1.1.2 k hlast).symm
    · have hk' : k = p.length - 1 := by omega
      have hmod : (k + 1) % p.length = 0 := by
        have hsum : k + 1 = p.length := by omega
        rw [hsum, Nat.mod_self]
      have h0 : (p[(k + 1) % p.length]'(Nat.mod_lt _ (by omega))).src =
          (p[0]'(by omega)).src := by simp only [hmod]
      have h1 : (p[k]'hk).dst = (p[p.length - 1]'(by omega)).dst := by simp only [hk']
      rw [h0, h1]
      exact (hp.1.2 (by omega)).1.symm
  rw [hdst (p.length - 1 - fi.1) (by omega), hdst (p.length - 1 - fj.1) (by omega)] at heq
  have hnd := (List.nodup_iff_injective_getElem.mp hp.2)
  have hidx_eq : ((p.length - 1 - fi.1 + 1) % p.length) = ((p.length - 1 - fj.1 + 1) % p.length) := by
    have h1 := hnd (a₁ := ⟨(p.length - 1 - fi.1 + 1) % p.length, by simp; exact Nat.mod_lt _ (by omega)⟩)
      (a₂ := ⟨(p.length - 1 - fj.1 + 1) % p.length, by simp; exact Nat.mod_lt _ (by omega)⟩)
      (by simpa using heq)
    exact congrArg Fin.val h1
  have h1 : p.length - 1 - fi.1 + 1 = p.length - fi.1 := by omega
  have h2 : p.length - 1 - fj.1 + 1 = p.length - fj.1 := by omega
  rw [h1, h2] at hidx_eq
  apply Fin.ext
  by_cases hi0 : fi.1 = 0
  · by_cases hj0 : fj.1 = 0
    · omega
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx_eq
      omega
  · by_cases hj0 : fj.1 = 0
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx_eq
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx_eq
      omega

lemma rotate_getElem {α : Type} (l : List α) (k i : ℕ) (hi : i < (l.rotate k).length) :
    (l.rotate k)[i]'hi = l[(i + k) % l.length]'(Nat.mod_lt _ (by
      rw [List.length_rotate] at hi; omega)) := by
  have hlen : (l.rotate k).length = l.length := List.length_rotate l k
  have hpos : 0 < l.length := by omega
  have hmod : l.rotate k = l.rotate (k % l.length) := (List.rotate_mod l k).symm
  let r := k % l.length
  have hr : r < l.length := Nat.mod_lt k hpos
  have hrot : l.rotate k = l.drop r ++ l.take r := by
    rw [hmod, List.rotate_eq_drop_append_take (le_of_lt hr)]
  have hidx_mod : (i + k) % l.length = (i + r) % l.length := by
    simp [r, Nat.add_mod]
  have hrhs : l[(i + k) % l.length]'(Nat.mod_lt _ hpos) =
      l[(i + r) % l.length]'(Nat.mod_lt _ hpos) := by simp only [hidx_mod]
  rw [hrhs]
  have h1 : (l.rotate k)[i]'hi = (l.drop r ++ l.take r)[i]'(by rw [← hrot]; exact hi) := by
    simp only [hrot]
  rw [h1]
  by_cases hlt : i < l.length - r
  · rw [List.getElem_append_left (by simp [List.length_drop]; exact hlt), List.getElem_drop]
    have hlt2 : r + i < l.length := by omega
    have hmod2 : (i + r) % l.length = r + i := by
      rw [Nat.add_comm, Nat.mod_eq_of_lt hlt2]
    simp only [hmod2]
  · rw [List.getElem_append_right (by simp [List.length_drop]; omega), List.getElem_take]
    have hmod2 : (i + r) % l.length = i - (l.length - r) := by
      have hsum : i + r = l.length + (i - (l.length - r)) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsub : i - (l.drop r).length = (i + r) % l.length := by
      simp [List.length_drop, hmod2]
    simp only [hsub]

lemma rotate_isCyclicallyImmersed (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsCyclicallyImmersed Γ p) (k : ℕ) : IsCyclicallyImmersed Γ (p.rotate k) := by
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1.1.1
  have hstep_mod : ∀ t : ℕ,
      (p[(t + 1) % p.length]'(Nat.mod_lt _ hpos)).src =
        (p[t % p.length]'(Nat.mod_lt _ hpos)).dst ∧
      (p[(t + 1) % p.length]'(Nat.mod_lt _ hpos)).letter ≠
        invLetter (p[t % p.length]'(Nat.mod_lt _ hpos)).letter := by
    intro t
    let m := t % p.length
    have hm : m < p.length := Nat.mod_lt t hpos
    have hmod1 : (t + 1) % p.length = (m + 1) % p.length := by
      simp [m, Nat.add_mod]
    by_cases hlast : m + 1 < p.length
    · have hmod2 : (t + 1) % p.length = m + 1 := by
        rw [hmod1, Nat.mod_eq_of_lt hlast]
      have ha : p[(t + 1) % p.length]'(Nat.mod_lt _ hpos) = p[m + 1]'hlast := by
        simp only [hmod2]
      rw [ha]
      exact ⟨hp.1.1.2 m hlast, hp.1.2 m hlast⟩
    · have hm_eq : m = p.length - 1 := by omega
      have hmod2 : (t + 1) % p.length = 0 := by
        rw [hmod1]
        have : m + 1 = p.length := by omega
        rw [this, Nat.mod_self]
      have ha : p[(t + 1) % p.length]'(Nat.mod_lt _ hpos) = p[0]'hpos := by simp only [hmod2]
      have hb : p[t % p.length]'(Nat.mod_lt _ hpos) =
          p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
        change p[m]'hm = _
        simp only [hm_eq]
      rw [ha, hb]
      exact hp.2 hpos
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro hnil
    have hlen : (p.rotate k).length = p.length := List.length_rotate p k
    rw [hnil] at hlen
    simp at hlen
    omega
  · intro i hi
    rw [rotate_getElem p k (i + 1) hi, rotate_getElem p k i (Nat.lt_of_succ_lt hi)]
    have h1 : i + 1 + k = (i + k) + 1 := by omega
    have h2 : p[(i + 1 + k) % p.length]'(Nat.mod_lt _ hpos) =
        p[((i + k) + 1) % p.length]'(Nat.mod_lt _ hpos) := by simp only [h1]
    rw [h2]
    exact (hstep_mod (i + k)).1
  · intro i hi
    rw [rotate_getElem p k (i + 1) hi, rotate_getElem p k i (Nat.lt_of_succ_lt hi)]
    have h1 : i + 1 + k = (i + k) + 1 := by omega
    have h2 : p[(i + 1 + k) % p.length]'(Nat.mod_lt _ hpos) =
        p[((i + k) + 1) % p.length]'(Nat.mod_lt _ hpos) := by simp only [h1]
    rw [h2]
    exact (hstep_mod (i + k)).2
  · intro hpos'
    rw [rotate_getElem p k 0 hpos',
      rotate_getElem p k ((p.rotate k).length - 1) (Nat.sub_lt hpos' Nat.zero_lt_one)]
    have hlen : (p.rotate k).length = p.length := List.length_rotate p k
    have hmod : (0 + k) % p.length = (((p.rotate k).length - 1 + k) + 1) % p.length := by
      have hsum : (p.rotate k).length - 1 + k + 1 = p.length + k := by omega
      rw [hsum, Nat.add_mod_left, Nat.zero_add]
    have ha : p[(0 + k) % p.length]'(Nat.mod_lt _ hpos) =
        p[(((p.rotate k).length - 1 + k) + 1) % p.length]'(Nat.mod_lt _ hpos) := by simp only [hmod]
    rw [ha]
    exact hstep_mod ((p.rotate k).length - 1 + k)

lemma rotate_isSimpleCycle (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ))
    (hp : IsSimpleCycle Γ p) (k : ℕ) : IsSimpleCycle Γ (p.rotate k) := by
  refine ⟨rotate_isCyclicallyImmersed Γ p hp.1 k, ?_⟩
  rw [List.map_rotate]
  exact (List.Perm.nodup_iff (List.rotate_perm _ k)).mpr hp.2

end PathsAndSimpleCycles

section AbstractMcKaySwitching

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Abstract McKay switching lemma on labeled graphs: if `Γ'` is obtained from `Γ` by
    switching two `s`-edges `(x, y)` and `(x', y')` whose endpoint sets are at distance `> 2L`
    in `Γ`, and `(x', s, y')` does not lie on any simple cycle of length `< L` in `Γ`,
    then every simple cycle of length `< L` in `Γ'` avoids both new edges and transfers
    verbatim to a simple cycle of length `< L` in `Γ` avoiding both old edges. -/
theorem abstract_mckay_switch (Γ Γ' : LabeledGraph S V) (L : ℕ) (s : S)
    (x y x' y' : V)
    (hxy : Γ.step x (s, true) = some y)
    (hx'y' : Γ.step x' (s, true) = some y')
    (hxy' : Γ'.step x (s, true) = some y')
    (hx'y : Γ'.step x' (s, true) = some y)
    (hagree : ∀ v l,
      (v, l) ≠ (x, (s, true)) → (v, l) ≠ (x', (s, true)) →
      (v, l) ≠ (y, (s, false)) → (v, l) ≠ (y', (s, false)) →
      Γ'.step v l = Γ.step v l)
    (hdist : ∀ u : V, (u = x ∨ u = y) → ∀ w : V, (w = x' ∨ w = y') →
      ¬ ReachableIn Γ (2 * L) u w)
    (hnotshort : ∀ q : List (OrientedEdge Γ), IsSimpleCycle Γ q → q.length < L →
      ∀ e ∈ q, e.src = x' → e.letter ≠ (s, true))
    (p : List (OrientedEdge Γ')) (hp : IsSimpleCycle Γ' p) (hplen : p.length < L) :
    (∀ e ∈ p, (e.src, e.letter) ≠ (x, (s, true)) ∧ (e.src, e.letter) ≠ (x', (s, true)) ∧
      (e.src, e.letter) ≠ (y, (s, false)) ∧ (e.src, e.letter) ≠ (y', (s, false))) ∧
    ∃ q : List (OrientedEdge Γ), IsSimpleCycle Γ q ∧ q.length = p.length ∧
      q.map (fun e => (e.src, e.letter, e.dst)) = p.map (fun e => (e.src, e.letter, e.dst)) := by
  have hyx : Γ.step y (s, false) = some x := Γ.step_symm x (s, true) y hxy
  have hy'x' : Γ.step y' (s, false) = some x' := Γ.step_symm x' (s, true) y' hx'y'
  have hy'x : Γ'.step y' (s, false) = some x := Γ'.step_symm x (s, true) y' hxy'
  have hyx' : Γ'.step y (s, false) = some x' := Γ'.step_symm x' (s, true) y hx'y
  have hpos_p : 0 < p.length := List.length_pos_of_ne_nil hp.1.1.1.1
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hlen1 : p.length = 1 := by omega
    omega
  have hne_xx' : x ≠ x' := fun h => hdist x (Or.inl rfl) x' (Or.inl rfl) (by rw [h]; exact reachableIn_refl Γ _ _)
  have hne_xy' : x ≠ y' := fun h => hdist x (Or.inl rfl) y' (Or.inr rfl) (by rw [h]; exact reachableIn_refl Γ _ _)
  have hne_yx' : y ≠ x' := fun h => hdist y (Or.inr rfl) x' (Or.inl rfl) (by rw [h]; exact reachableIn_refl Γ _ _)
  have hne_yy' : y ≠ y' := fun h => hdist y (Or.inr rfl) y' (Or.inr rfl) (by rw [h]; exact reachableIn_refl Γ _ _)
  have hne_x'y' : x' ≠ y' := by
    intro h
    subst h
    let e0 : OrientedEdge Γ := ⟨x', (s, true), x', hx'y'⟩
    have hcyc : IsSimpleCycle Γ [e0] := by
      refine ⟨⟨⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, ?_⟩, by simp⟩
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro _; exact ⟨rfl, (invLetter_ne_self (s, true)).symm⟩
    exact hnotshort [e0] hcyc (by simp; omega) e0 (by simp) rfl rfl
  let isNew : OrientedEdge Γ' → Prop := fun e =>
    (e.src, e.letter) = (x, (s, true)) ∨ (e.src, e.letter) = (x', (s, true)) ∨
    (e.src, e.letter) = (y, (s, false)) ∨ (e.src, e.letter) = (y', (s, false))
  have hnew_dst : ∀ e : OrientedEdge Γ',
      ((e.src, e.letter) = (x, (s, true)) → e.dst = y') ∧
      ((e.src, e.letter) = (x', (s, true)) → e.dst = y) ∧
      ((e.src, e.letter) = (y, (s, false)) → e.dst = x') ∧
      ((e.src, e.letter) = (y', (s, false)) → e.dst = x) := by
    intro e
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hs : e.src = x := congrArg Prod.fst h
      have hl : e.letter = (s, true) := congrArg Prod.snd h
      have hst := e.hstep
      rw [hs, hl] at hst
      exact Option.some.inj (hst.symm.trans hxy')
    · intro h
      have hs : e.src = x' := congrArg Prod.fst h
      have hl : e.letter = (s, true) := congrArg Prod.snd h
      have hst := e.hstep
      rw [hs, hl] at hst
      exact Option.some.inj (hst.symm.trans hx'y)
    · intro h
      have hs : e.src = y := congrArg Prod.fst h
      have hl : e.letter = (s, false) := congrArg Prod.snd h
      have hst := e.hstep
      rw [hs, hl] at hst
      exact Option.some.inj (hst.symm.trans hyx')
    · intro h
      have hs : e.src = y' := congrArg Prod.fst h
      have hl : e.letter = (s, false) := congrArg Prod.snd h
      have hst := e.hstep
      rw [hs, hl] at hst
      exact Option.some.inj (hst.symm.trans hy'x)
  have hno_new : ∀ e ∈ p, ¬ isNew e := by
    by_contra hex
    push Not at hex
    -- Obtain a simple cycle `p₁` of length < L whose first edge is `(x, (s, true))` or `(y, (s, false))`
    have hex_start : ∃ p₁ : List (OrientedEdge Γ'), IsSimpleCycle Γ' p₁ ∧ p₁.length < L ∧
        ∃ hpos₁ : 0 < p₁.length,
          ((p₁[0]'hpos₁).src, (p₁[0]'hpos₁).letter) = (x, (s, true)) ∨
          ((p₁[0]'hpos₁).src, (p₁[0]'hpos₁).letter) = (y, (s, false)) := by
      rcases hex with ⟨e, he_mem, he_new⟩
      have hcase : ((e.src, e.letter) = (x, (s, true)) ∨ (e.src, e.letter) = (y, (s, false))) ∨
          ((e.rev.src, e.rev.letter) = (x, (s, true)) ∨ (e.rev.src, e.rev.letter) = (y, (s, false))) := by
        rcases he_new with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inl h1)
        · refine Or.inr (Or.inr ?_)
          have hdst := (hnew_dst e).2.1 h2
          have hl : e.letter = (s, true) := congrArg Prod.snd h2
          simp [OrientedEdge.rev, hdst, hl, invLetter]
        · exact Or.inl (Or.inr h3)
        · refine Or.inr (Or.inl ?_)
          have hdst := (hnew_dst e).2.2.2 h4
          have hl : e.letter = (s, false) := congrArg Prod.snd h4
          simp [OrientedEdge.rev, hdst, hl, invLetter]
      rcases hcase with hfwd | hrev
      · rcases List.mem_iff_getElem.mp he_mem with ⟨k, hk, hgetk⟩
        refine ⟨p.rotate k, rotate_isSimpleCycle Γ' p hp k, by simpa using hplen,
          by simpa using hpos_p, ?_⟩
        rw [rotate_getElem p k 0 (by simpa using hpos_p)]
        have hmod : (0 + k) % p.length = k := by rw [Nat.zero_add, Nat.mod_eq_of_lt hk]
        have hget0 : p[(0 + k) % p.length]'(Nat.mod_lt _ hpos_p) = p[k]'hk := by congr 1
        rw [hget0, hgetk]
        exact hfwd
      · have he_rev_mem : e.rev ∈ revPath p := by
          simp only [revPath, List.mem_reverse, List.mem_map]
          exact ⟨e, he_mem, rfl⟩
        rcases List.mem_iff_getElem.mp he_rev_mem with ⟨k, hk, hgetk⟩
        let pr := revPath p
        have hpr_sc : IsSimpleCycle Γ' pr := revPath_isSimpleCycle Γ' p hp
        have hpr_len : pr.length < L := by simpa [pr, revPath_length] using hplen
        have hpr_pos : 0 < pr.length := by simpa [pr, revPath_length] using hpos_p
        refine ⟨pr.rotate k, rotate_isSimpleCycle Γ' pr hpr_sc k, by simpa using hpr_len,
          by simpa using hpr_pos, ?_⟩
        rw [rotate_getElem pr k 0 (by simpa using hpr_pos)]
        have hmod : (0 + k) % pr.length = k := by rw [Nat.zero_add, Nat.mod_eq_of_lt hk]
        have hget0 : pr[(0 + k) % pr.length]'(Nat.mod_lt _ hpr_pos) = pr[k]'hk := by congr 1
        rw [hget0, hgetk]
        exact hrev
    rcases hex_start with ⟨p₁, hp₁, hp₁len, hp₁pos, hstart⟩
    have h0_src_xy : (p₁[0]'hp₁pos).src = x ∨ (p₁[0]'hp₁pos).src = y := by
      rcases hstart with h1 | h2
      · exact Or.inl (congrArg Prod.fst h1)
      · exact Or.inr (congrArg Prod.fst h2)
    have h0_dst_x'y' : (p₁[0]'hp₁pos).dst = x' ∨ (p₁[0]'hp₁pos).dst = y' := by
      rcases hstart with h1 | h2
      · exact Or.inr ((hnew_dst (p₁[0]'hp₁pos)).1 h1)
      · exact Or.inl ((hnew_dst (p₁[0]'hp₁pos)).2.2.1 h2)
    -- Helper to lift an old edge from Γ' to Γ
    have liftOld : ∀ e : OrientedEdge Γ', ¬ isNew e →
        ∃ e' : OrientedEdge Γ, e'.src = e.src ∧ e'.letter = e.letter ∧ e'.dst = e.dst := by
      intro e hnot
      have h1 : (e.src, e.letter) ≠ (x, (s, true)) := fun h => hnot (Or.inl h)
      have h2 : (e.src, e.letter) ≠ (x', (s, true)) := fun h => hnot (Or.inr (Or.inl h))
      have h3 : (e.src, e.letter) ≠ (y, (s, false)) := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have h4 : (e.src, e.letter) ≠ (y', (s, false)) := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
      have hstep : Γ.step e.src e.letter = some e.dst := by
        rw [← hagree e.src e.letter h1 h2 h3 h4]
        exact e.hstep
      exact ⟨⟨e.src, e.letter, e.dst, hstep⟩, rfl, rfl, rfl⟩
    -- There must be some j ∈ [1, p₁.length) with isNew p₁[j]
    have hex_j : ∃ j : ℕ, 1 ≤ j ∧ j < p₁.length ∧ ∃ hj : j < p₁.length, isNew (p₁[j]'hj) := by
      by_contra hno
      push Not at hno
      have hp₁_ge2 : 2 ≤ p₁.length := by
        by_contra hlt1
        have hlen1 : p₁.length = 1 := by omega
        have hcl := (hp₁.1.2 hp₁pos).1
        have hidx : p₁.length - 1 = 0 := by omega
        have hdst0 : (p₁[0]'hp₁pos).src = (p₁[0]'hp₁pos).dst := by simpa [hidx] using hcl
        rcases h0_src_xy with hx0 | hy0 <;> rcases h0_dst_x'y' with hx'0 | hy'0
        · exact hne_xx' (hx0.symm.trans (hdst0.trans hx'0))
        · exact hne_xy' (hx0.symm.trans (hdst0.trans hy'0))
        · exact hne_yx' (hy0.symm.trans (hdst0.trans hx'0))
        · exact hne_yy' (hy0.symm.trans (hdst0.trans hy'0))
      -- Every edge p₁[1], ..., p₁[p₁.length - 1] is old, giving a path in Γ from p₁[0].dst to p₁[0].src
      have hreach_tail : ∀ (m : ℕ) (hm : m ≤ p₁.length - 1),
          ReachableIn Γ m (p₁[0]'hp₁pos).dst (p₁[m]'(by omega)).dst := by
        intro m
        induction m with
        | zero =>
          intro _
          exact reachableIn_refl Γ 0 _
        | succ m ihm =>
          intro hm
          have hr1 := ihm (by omega)
          have hnot_m : ¬ isNew (p₁[m + 1]'(by omega)) :=
            hno (m + 1) (by omega) (by omega) (by omega)
          rcases liftOld (p₁[m + 1]'(by omega)) hnot_m with ⟨eΓ, hsrcΓ, _, hdstΓ⟩
          have hjoin : (p₁[m + 1]'(by omega)).src = (p₁[m]'(by omega)).dst :=
            hp₁.1.1.1.2 m (by omega)
          have hstepΓ : ReachableIn Γ 1 (p₁[m]'(by omega)).dst (p₁[m + 1]'(by omega)).dst := by
            rw [← hjoin, ← hsrcΓ, ← hdstΓ]
            exact reachableIn_step Γ eΓ.hstep
          exact reachableIn_trans Γ hr1 hstepΓ
      have hreach_end := hreach_tail (p₁.length - 1) le_rfl
      rw [← (hp₁.1.2 hp₁pos).1] at hreach_end
      have hreach_sym := reachableIn_symm Γ (reachableIn_mono Γ (by omega : p₁.length - 1 ≤ 2 * L) hreach_end)
      exact hdist (p₁[0]'hp₁pos).src h0_src_xy (p₁[0]'hp₁pos).dst h0_dst_x'y' hreach_sym
    classical
    let j := Nat.find hex_j
    have hj_spec := Nat.find_spec hex_j
    have hj_ge1 : 1 ≤ j := hj_spec.1
    have hj_lt : j < p₁.length := hj_spec.2.1
    have hj_new : isNew (p₁[j]'hj_lt) := hj_spec.2.2.2
    have hj_min : ∀ i : ℕ, 1 ≤ i → i < j → ∀ hi : i < p₁.length, ¬ isNew (p₁[i]'hi) := by
      intro i hi1 hij hi
      have hnot := Nat.find_min hex_j hij
      intro hnew
      exact hnot ⟨hi1, hi, hi, hnew⟩
    -- Show j ≥ 2 (cannot immediately backtrack via new edge)
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt2
      have hj1 : j = 1 := by omega
      have hsrc1 : (p₁[j]'hj_lt).src = (p₁[0]'hp₁pos).dst := by
        have h := hp₁.1.1.1.2 0 (by omega)
        simpa [hj1] using h
      have himm1 : (p₁[j]'hj_lt).letter ≠ invLetter (p₁[0]'hp₁pos).letter := by
        have h := hp₁.1.1.2 0 (by omega)
        simpa [hj1] using h
      rcases hstart with h1 | h2
      · have hdst0 : (p₁[0]'hp₁pos).dst = y' := (hnew_dst (p₁[0]'hp₁pos)).1 h1
        have hl0 : (p₁[0]'hp₁pos).letter = (s, true) := congrArg Prod.snd h1
        rw [hdst0] at hsrc1
        rcases hj_new with ha | hb | hc | hd
        · exact hne_xy' ((congrArg Prod.fst ha).symm.trans hsrc1)
        · exact hne_x'y' ((congrArg Prod.fst hb).symm.trans hsrc1)
        · exact hne_yy' ((congrArg Prod.fst hc).symm.trans hsrc1)
        · have hl1 : (p₁[j]'hj_lt).letter = (s, false) := congrArg Prod.snd hd
          exact himm1 (by simp [hl0, hl1, invLetter])
      · have hdst0 : (p₁[0]'hp₁pos).dst = x' := (hnew_dst (p₁[0]'hp₁pos)).2.2.1 h2
        have hl0 : (p₁[0]'hp₁pos).letter = (s, false) := congrArg Prod.snd h2
        rw [hdst0] at hsrc1
        rcases hj_new with ha | hb | hc | hd
        · exact hne_xx' ((congrArg Prod.fst ha).symm.trans hsrc1)
        · have hl1 : (p₁[j]'hj_lt).letter = (s, true) := congrArg Prod.snd hb
          exact himm1 (by simp [hl0, hl1, invLetter])
        · exact hne_yx' ((congrArg Prod.fst hc).symm.trans hsrc1)
        · exact hne_x'y' (hsrc1.symm.trans (congrArg Prod.fst hd))
    -- Reachability in Γ from p₁[0].dst to p₁[j].src along p₁[1 .. j-1]
    have hreach_seg : ∀ (m : ℕ) (hm : m ≤ j - 1),
        ReachableIn Γ m (p₁[0]'hp₁pos).dst (p₁[m]'(by omega)).dst := by
      intro m
      induction m with
      | zero => intro _; exact reachableIn_refl Γ 0 _
      | succ m ihm =>
        intro hm
        have hr1 := ihm (by omega)
        have hnot_m : ¬ isNew (p₁[m + 1]'(by omega)) := hj_min (m + 1) (by omega) (by omega) (by omega)
        rcases liftOld (p₁[m + 1]'(by omega)) hnot_m with ⟨eΓ, hsrcΓ, _, hdstΓ⟩
        have hjoin : (p₁[m + 1]'(by omega)).src = (p₁[m]'(by omega)).dst :=
          hp₁.1.1.1.2 m (by omega)
        have hstepΓ : ReachableIn Γ 1 (p₁[m]'(by omega)).dst (p₁[m + 1]'(by omega)).dst := by
          rw [← hjoin, ← hsrcΓ, ← hdstΓ]
          exact reachableIn_step Γ eΓ.hstep
        exact reachableIn_trans Γ hr1 hstepΓ
    have hreach_uv : ReachableIn Γ (j - 1) (p₁[0]'hp₁pos).dst (p₁[j]'hj_lt).src := by
      have h := hreach_seg (j - 1) le_rfl
      have hjoin : (p₁[j]'hj_lt).src = (p₁[j - 1]'(by omega)).dst := by
        have := hp₁.1.1.1.2 (j - 1) (by omega)
        have hidx : j - 1 + 1 = j := by omega
        simpa [hidx] using this
      rwa [← hjoin] at h
    -- Hence p₁[j].src ∈ {x', y'}
    have hj_src_x'y' : (p₁[j]'hj_lt).src = x' ∨ (p₁[j]'hj_lt).src = y' := by
      rcases hj_new with ha | hb | hc | hd
      · exfalso
        have hxs : (p₁[j]'hj_lt).src = x := congrArg Prod.fst ha
        have hsym := reachableIn_symm Γ (reachableIn_mono Γ (by omega : j - 1 ≤ 2 * L) hreach_uv)
        rw [hxs] at hsym
        exact hdist x (Or.inl rfl) (p₁[0]'hp₁pos).dst h0_dst_x'y' hsym
      · exact Or.inl (congrArg Prod.fst hb)
      · exfalso
        have hys : (p₁[j]'hj_lt).src = y := congrArg Prod.fst hc
        have hsym := reachableIn_symm Γ (reachableIn_mono Γ (by omega : j - 1 ≤ 2 * L) hreach_uv)
        rw [hys] at hsym
        exact hdist y (Or.inr rfl) (p₁[0]'hp₁pos).dst h0_dst_x'y' hsym
      · exact Or.inr (congrArg Prod.fst hd)
    -- Also p₁[0].dst = p₁[1].src ≠ p₁[j].src by Nodup of p₁!
    have huv_ne : (p₁[0]'hp₁pos).dst ≠ (p₁[j]'hj_lt).src := by
      have hsrc1 : (p₁[1]'(by omega)).src = (p₁[0]'hp₁pos).dst := hp₁.1.1.1.2 0 (by omega)
      rw [← hsrc1]
      intro heq
      have hnd := List.nodup_iff_injective_getElem.mp hp₁.2
      have hfin := hnd (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨j, by simp; omega⟩) (by simpa using heq)
      have : (1 : ℕ) = j := congrArg Fin.val hfin
      omega
    -- Lift slice p₁[1 .. j-1] to a list of edges in Γ
    let σΓ : List (OrientedEdge Γ) :=
      (List.finRange (j - 1)).map (fun t =>
        let e := p₁[1 + t.1]'(by omega)
        have hnot : ¬ isNew e := hj_min (1 + t.1) (by omega) (by omega) (by omega)
        have hst : Γ.step e.src e.letter = some e.dst := by
          rw [← hagree e.src e.letter (fun h => hnot (Or.inl h))
            (fun h => hnot (Or.inr (Or.inl h)))
            (fun h => hnot (Or.inr (Or.inr (Or.inl h))))
            (fun h => hnot (Or.inr (Or.inr (Or.inr h))))]
          exact e.hstep
        ⟨e.src, e.letter, e.dst, hst⟩)
    have hσ_len : σΓ.length = j - 1 := by simp [σΓ]
    have hσ_get : ∀ (t : ℕ) (ht : t < j - 1),
        let eΓ := σΓ[t]'(by rw [hσ_len]; exact ht)
        let e' := p₁[1 + t]'(by omega)
        eΓ.src = e'.src ∧ eΓ.letter = e'.letter ∧ eΓ.dst = e'.dst := by
      intro t ht
      simp [σΓ]
    -- Determine the closing old edge in Γ: either (x', (s, true), y') or its reverse
    have hclose : ∃ eClose : OrientedEdge Γ,
        eClose.src = (p₁[j]'hj_lt).src ∧
        eClose.dst = (p₁[0]'hp₁pos).dst ∧
        eClose.letter = (p₁[j]'hj_lt).letter ∧
        eClose.letter = (p₁[0]'hp₁pos).letter ∧
        (eClose = ⟨x', (s, true), y', hx'y'⟩ ∨ eClose = (⟨x', (s, true), y', hx'y'⟩ : OrientedEdge Γ).rev) := by
      rcases hstart with h1 | h2
      · have hdst0 : (p₁[0]'hp₁pos).dst = y' := (hnew_dst (p₁[0]'hp₁pos)).1 h1
        have hl0 : (p₁[0]'hp₁pos).letter = (s, true) := congrArg Prod.snd h1
        have hsrcj : (p₁[j]'hj_lt).src = x' := by
          rcases hj_src_x'y' with hx' | hy'
          · exact hx'
          · exact absurd (hdst0.trans hy'.symm) huv_ne
        have hlj : (p₁[j]'hj_lt).letter = (s, true) := by
          rcases hj_new with ha | hb | hc | hd
          · exact absurd ((congrArg Prod.fst ha).symm.trans hsrcj) hne_xx'
          · exact congrArg Prod.snd hb
          · exact absurd ((congrArg Prod.fst hc).symm.trans hsrcj) hne_yx'
          · exact absurd (hsrcj.symm.trans (congrArg Prod.fst hd)) hne_x'y'
        exact ⟨⟨x', (s, true), y', hx'y'⟩, hsrcj.symm, hdst0.symm, hlj.symm, hl0.symm, Or.inl rfl⟩
      · have hdst0 : (p₁[0]'hp₁pos).dst = x' := (hnew_dst (p₁[0]'hp₁pos)).2.2.1 h2
        have hl0 : (p₁[0]'hp₁pos).letter = (s, false) := congrArg Prod.snd h2
        have hsrcj : (p₁[j]'hj_lt).src = y' := by
          rcases hj_src_x'y' with hx' | hy'
          · exact absurd (hdst0.trans hx'.symm) huv_ne
          · exact hy'
        have hlj : (p₁[j]'hj_lt).letter = (s, false) := by
          rcases hj_new with ha | hb | hc | hd
          · exact absurd ((congrArg Prod.fst ha).symm.trans hsrcj) hne_xy'
          · exact absurd ((congrArg Prod.fst hb).symm.trans hsrcj) hne_x'y'
          · exact absurd ((congrArg Prod.fst hc).symm.trans hsrcj) hne_yy'
          · exact congrArg Prod.snd hd
        exact ⟨(⟨x', (s, true), y', hx'y'⟩ : OrientedEdge Γ).rev,
          hsrcj.symm, hdst0.symm, hlj.symm, hl0.symm, Or.inr rfl⟩
    rcases hclose with ⟨eClose, hc_src, hc_dst, hc_lj, hc_l0, hc_cases⟩
    let q : List (OrientedEdge Γ) := σΓ ++ [eClose]
    have hq_len : q.length = j := by
      simp only [q, List.length_append, hσ_len, List.length_singleton]
      omega
    have hq_lt_L : q.length < L := by omega
    have hq_sc : IsSimpleCycle Γ q := by
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro hnil; rw [hnil] at hq_len; simp at hq_len; omega
      · intro i hi
        by_cases hilt : i + 1 < j - 1
        · have h1 : q[i + 1]'hi = σΓ[i + 1]'(by rw [hσ_len]; exact hilt) :=
            List.getElem_append_left (by rw [hσ_len]; exact hilt)
          have h2 : q[i]'(Nat.lt_of_succ_lt hi) = σΓ[i]'(by rw [hσ_len]; omega) :=
            List.getElem_append_left (by rw [hσ_len]; omega)
          rw [h1, h2, (hσ_get (i + 1) hilt).1, (hσ_get i (by omega)).2.2]
          have hstep := hp₁.1.1.1.2 (1 + i) (by omega)
          have hidx : 1 + (i + 1) = 1 + i + 1 := by omega
          simpa [hidx] using hstep
        · have hi_eq : i + 1 = j - 1 := by omega
          have h1 : q[i + 1]'hi = eClose := by
            simp only [q]
            rw [List.getElem_append_right (by rw [hσ_len]; omega)]
            simp [hσ_len, hi_eq]
          have h2 : q[i]'(Nat.lt_of_succ_lt hi) = σΓ[i]'(by rw [hσ_len]; omega) :=
            List.getElem_append_left (by rw [hσ_len]; omega)
          rw [h1, h2, hc_src, (hσ_get i (by omega)).2.2]
          have hstep := hp₁.1.1.1.2 (j - 1) (by omega)
          have hidx1 : j - 1 + 1 = j := by omega
          have hidx2 : 1 + i = j - 1 := by omega
          have hstep' : (p₁[j]'hj_lt).src = (p₁[1 + i]'(by omega)).dst := by
            simpa [hidx1, hidx2] using hstep
          exact hstep'
      · intro i hi
        by_cases hilt : i + 1 < j - 1
        · have h1 : q[i + 1]'hi = σΓ[i + 1]'(by rw [hσ_len]; exact hilt) :=
            List.getElem_append_left (by rw [hσ_len]; exact hilt)
          have h2 : q[i]'(Nat.lt_of_succ_lt hi) = σΓ[i]'(by rw [hσ_len]; omega) :=
            List.getElem_append_left (by rw [hσ_len]; omega)
          rw [h1, h2, (hσ_get (i + 1) hilt).2.1, (hσ_get i (by omega)).2.1]
          have hstep := hp₁.1.1.2 (1 + i) (by omega)
          have hidx : 1 + (i + 1) = 1 + i + 1 := by omega
          simpa [hidx] using hstep
        · have hi_eq : i + 1 = j - 1 := by omega
          have h1 : q[i + 1]'hi = eClose := by
            simp only [q]
            rw [List.getElem_append_right (by rw [hσ_len]; omega)]
            simp [hσ_len, hi_eq]
          have h2 : q[i]'(Nat.lt_of_succ_lt hi) = σΓ[i]'(by rw [hσ_len]; omega) :=
            List.getElem_append_left (by rw [hσ_len]; omega)
          rw [h1, h2, hc_lj, (hσ_get i (by omega)).2.1]
          have hstep := hp₁.1.1.2 (j - 1) (by omega)
          have hidx1 : j - 1 + 1 = j := by omega
          have hidx2 : 1 + i = j - 1 := by omega
          simpa [hidx1, hidx2] using hstep
      · intro hqpos
        have h0 : q[0]'hqpos = σΓ[0]'(by rw [hσ_len]; omega) :=
          List.getElem_append_left (by rw [hσ_len]; omega)
        have hlast : q[q.length - 1]'(Nat.sub_lt hqpos Nat.zero_lt_one) = eClose := by
          simp only [q]
          rw [List.getElem_append_right (by simp only [List.length_append, hσ_len, List.length_singleton]; omega)]
          simp [hσ_len]
        rw [h0, hlast, (hσ_get 0 (by omega)).1, (hσ_get 0 (by omega)).2.1, hc_dst, hc_l0]
        exact ⟨hp₁.1.1.1.2 0 (by omega), hp₁.1.1.2 0 (by omega)⟩
      · rw [List.nodup_iff_injective_getElem]
        intro fa fb heq
        have ha : fa.1 < q.length := by simpa using fa.2
        have hb : fb.1 < q.length := by simpa using fb.2
        simp only [List.getElem_map] at heq
        have hq_src : ∀ (k : ℕ) (hk : k < q.length),
            (q[k]'hk).src = (p₁[1 + k]'(by omega)).src := by
          intro k hk
          by_cases hklt : k < j - 1
          · rw [List.getElem_append_left (by rw [hσ_len]; exact hklt)]
            exact (hσ_get k hklt).1
          · have hk_eq : k = j - 1 := by omega
            have hgetk : q[k]'hk = eClose := by
              simp only [q]
              rw [List.getElem_append_right (by rw [hσ_len]; omega)]
              simp [hσ_len, hk_eq]
            rw [hgetk, hc_src]
            have hidx : 1 + k = j := by omega
            simp only [hidx]
        rw [hq_src fa.1 ha, hq_src fb.1 hb] at heq
        have hnd := List.nodup_iff_injective_getElem.mp hp₁.2
        have hfin := hnd (a₁ := ⟨1 + fa.1, by simp; omega⟩) (a₂ := ⟨1 + fb.1, by simp; omega⟩)
          (by simpa using heq)
        have hval : 1 + fa.1 = 1 + fb.1 := congrArg Fin.val hfin
        exact Fin.ext (by omega)
    -- Contradict hnotshort using q (or revPath q)
    rcases hc_cases with hfwd | hrev
    · have hmem : eClose ∈ q := by simp [q]
      exact hnotshort q hq_sc hq_lt_L eClose hmem (by rw [hfwd]) (by rw [hfwd])
    · have hmem_rev : eClose.rev ∈ revPath q := by
        simp only [revPath, List.mem_reverse, List.mem_map]
        exact ⟨eClose, by simp [q], rfl⟩
      have he_eq : eClose.rev = ⟨x', (s, true), y', hx'y'⟩ := by
        rw [hrev, OrientedEdge.rev_rev]
      exact hnotshort (revPath q) (revPath_isSimpleCycle Γ q hq_sc)
        (by rw [revPath_length]; exact hq_lt_L) eClose.rev hmem_rev
        (by rw [he_eq]) (by rw [he_eq])
  -- Now lift all of p to Γ since no edge of p is new
  refine ⟨?_, ?_⟩
  · intro e he
    have hnot := hno_new e he
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
      fun h => hnot (Or.inr (Or.inr (Or.inl h))), fun h => hnot (Or.inr (Or.inr (Or.inr h)))⟩
  · let q : List (OrientedEdge Γ) :=
      (List.finRange p.length).map (fun t =>
        let e := p[t.1]'t.2
        have hnot : ¬ isNew e := hno_new e (List.getElem_mem t.2)
        have hst : Γ.step e.src e.letter = some e.dst := by
          rw [← hagree e.src e.letter (fun h => hnot (Or.inl h))
            (fun h => hnot (Or.inr (Or.inl h)))
            (fun h => hnot (Or.inr (Or.inr (Or.inl h))))
            (fun h => hnot (Or.inr (Or.inr (Or.inr h))))]
          exact e.hstep
        ⟨e.src, e.letter, e.dst, hst⟩)
    have hq_len : q.length = p.length := by simp [q]
    have hq_get : ∀ (t : ℕ) (ht : t < p.length),
        let eΓ := q[t]'(by rw [hq_len]; exact ht)
        let e' := p[t]'ht
        eΓ.src = e'.src ∧ eΓ.letter = e'.letter ∧ eΓ.dst = e'.dst := by
      intro t ht
      simp [q]
    refine ⟨q, ?_, hq_len, ?_⟩
    · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro hnil; rw [hnil] at hq_len; simp at hq_len; omega
      · intro i hi
        rw [(hq_get (i + 1) (by omega)).1, (hq_get i (by omega)).2.2]
        exact hp.1.1.1.2 i (by omega)
      · intro i hi
        rw [(hq_get (i + 1) (by omega)).2.1, (hq_get i (by omega)).2.1]
        exact hp.1.1.2 i (by omega)
      · intro hqpos
        have h1 : (q[0]'hqpos).src = (p[0]'hpos_p).src := (hq_get 0 hpos_p).1
        have h2 : (q[0]'hqpos).letter = (p[0]'hpos_p).letter := (hq_get 0 hpos_p).2.1
        have h3 : (q[q.length - 1]'(Nat.sub_lt hqpos Nat.zero_lt_one)).dst =
            (p[p.length - 1]'(Nat.sub_lt hpos_p Nat.zero_lt_one)).dst := by
          have h := (hq_get (p.length - 1) (Nat.sub_lt hpos_p Nat.zero_lt_one)).2.2
          simpa [hq_len] using h
        have h4 : (q[q.length - 1]'(Nat.sub_lt hqpos Nat.zero_lt_one)).letter =
            (p[p.length - 1]'(Nat.sub_lt hpos_p Nat.zero_lt_one)).letter := by
          have h := (hq_get (p.length - 1) (Nat.sub_lt hpos_p Nat.zero_lt_one)).2.1
          simpa [hq_len] using h
        rw [h1, h2, h3, h4]
        exact hp.1.2 hpos_p
      · have hmap : q.map OrientedEdge.src = p.map OrientedEdge.src := by
          apply List.ext_getElem
          · simp [hq_len]
          · intro i h1 h2
            simp only [List.getElem_map]
            exact (hq_get i (by simpa using h2)).1
        rw [hmap]
        exact hp.2
    · apply List.ext_getElem
      · simp [hq_len]
      · intro i h1 h2
        simp only [List.getElem_map]
        have hi : i < p.length := by simpa using h2
        rcases hq_get i hi with ⟨hs, hl, hd⟩
        simp [hs, hl, hd]

end AbstractMcKaySwitching

section PosStubAndConfigSwitching

/-- A positive half-edge stub in the two-part configuration space, independent of `Φ`. -/
abbrev PosStub (D : TwoPartDesign) (r : ℕ) : Type :=
  (Σ s : D.S, VA_at D r (s, true)) ⊕ (Σ s : D.S, VB_at D r (s, true))

/-- The prescription realized by stub `u` in configuration `Φ`. -/
def PosStub.presc {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r) :
    PosStub D r → Prescription D r
  | Sum.inl ⟨s, x⟩ => Prescription.inA s x (Φ.matchA s x)
  | Sum.inr ⟨s, y⟩ => Prescription.inB s y (Φ.matchB s y)

/-- The positive oriented edge realized by stub `u` in `configGraph D r Φ`. -/
def PosStub.edge {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r) :
    PosStub D r → OrientedEdge (configGraph D r Φ)
  | Sum.inl ⟨s, x⟩ => ⟨Sum.inl x.1, (s, true), Sum.inl (Φ.matchA s x).1, by
      simp [configGraph, configStep_inl_true, x.2]⟩
  | Sum.inr ⟨s, y⟩ => ⟨Sum.inr y.1, (s, true), Sum.inr (Φ.matchB s y).1, by
      simp [configGraph, configStep_inr_true, y.2]⟩

/-- The finite set of short stubs: positive edges of `Γ_Φ` lying on a simple cycle of length `< L`. -/
noncomputable def shortStubs (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r) :
    Finset (PosStub D r) :=
  letI := Classical.decPred (fun u : PosStub D r =>
    ∃ p : List (OrientedEdge (configGraph D r Φ)),
      IsSimpleCycle (configGraph D r Φ) p ∧ p.length < L ∧
      (u.edge Φ ∈ p ∨ (u.edge Φ).rev ∈ p))
  Finset.univ.filter (fun u =>
    ∃ p : List (OrientedEdge (configGraph D r Φ)),
      IsSimpleCycle (configGraph D r Φ) p ∧ p.length < L ∧
      (u.edge Φ ∈ p ∨ (u.edge Φ).rev ∈ p))

lemma mem_shortStubs (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r) (u : PosStub D r) :
    u ∈ shortStubs D r L Φ ↔
      ∃ p : List (OrientedEdge (configGraph D r Φ)),
        IsSimpleCycle (configGraph D r Φ) p ∧ p.length < L ∧
        (u.edge Φ ∈ p ∨ (u.edge Φ).rev ∈ p) := by
  classical
  simp [shortStubs]

/-- Every oriented edge of `configGraph D r Φ` is either `u.edge Φ` or `(u.edge Φ).rev`. -/
lemma orientedEdge_eq_posStub_or_rev (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (e : OrientedEdge (configGraph D r Φ)) :
    ∃ u : PosStub D r, e = u.edge Φ ∨ e = (u.edge Φ).rev := by
  cases he_src : e.src with
  | inl x =>
    cases hl : e.letter with
    | mk s b =>
      cases b
      · have hst := e.hstep
        rw [he_src, hl] at hst
        simp only [configGraph, configStep_inl_false] at hst
        split_ifs at hst with hmem
        have hdst : e.dst = Sum.inl ((Φ.matchA s).symm ⟨x, hmem⟩).1 :=
          (Option.some.inj hst).symm
        let u : PosStub D r := Sum.inl ⟨s, (Φ.matchA s).symm ⟨x, hmem⟩⟩
        refine ⟨u, Or.inr ?_⟩
        apply OrientedEdge.ext
        · simp [u, PosStub.edge, OrientedEdge.rev, he_src]
        · simp [u, PosStub.edge, OrientedEdge.rev, hl, invLetter]
      · have hst := e.hstep
        rw [he_src, hl] at hst
        simp only [configGraph, configStep_inl_true] at hst
        split_ifs at hst with hmem
        let u : PosStub D r := Sum.inl ⟨s, ⟨x, hmem⟩⟩
        refine ⟨u, Or.inl ?_⟩
        apply OrientedEdge.ext
        · simp [u, PosStub.edge, he_src]
        · simp [u, PosStub.edge, hl]
  | inr y =>
    cases hl : e.letter with
    | mk s b =>
      cases b
      · have hst := e.hstep
        rw [he_src, hl] at hst
        simp only [configGraph, configStep_inr_false] at hst
        split_ifs at hst with hmem
        let u : PosStub D r := Sum.inr ⟨s, (Φ.matchB s).symm ⟨y, hmem⟩⟩
        refine ⟨u, Or.inr ?_⟩
        apply OrientedEdge.ext
        · simp [u, PosStub.edge, OrientedEdge.rev, he_src]
        · simp [u, PosStub.edge, OrientedEdge.rev, hl, invLetter]
      · have hst := e.hstep
        rw [he_src, hl] at hst
        simp only [configGraph, configStep_inr_true] at hst
        split_ifs at hst with hmem
        let u : PosStub D r := Sum.inr ⟨s, ⟨y, hmem⟩⟩
        refine ⟨u, Or.inl ?_⟩
        apply OrientedEdge.ext
        · simp [u, PosStub.edge, he_src]
        · simp [u, PosStub.edge, hl]

lemma shortStubs_eq_empty_iff (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r) :
    shortStubs D r L Φ = ∅ ↔ GirthGe (configGraph D r Φ) L := by
  rw [girthGe_iff_simpleCycle]
  constructor
  · intro hempty p hp
    by_contra hlt
    push Not at hlt
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1.1.1.1
    rcases orientedEdge_eq_posStub_or_rev D r Φ (p[0]'hpos) with ⟨u, hu | hu⟩
    · have hmem : u ∈ shortStubs D r L Φ := by
        rw [mem_shortStubs]
        exact ⟨p, hp, hlt, Or.inl (hu ▸ List.getElem_mem hpos)⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty u hmem
    · have hmem : u ∈ shortStubs D r L Φ := by
        rw [mem_shortStubs]
        exact ⟨p, hp, hlt, Or.inr (hu ▸ List.getElem_mem hpos)⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty u hmem
  · intro hg
    ext u
    simp only [Finset.notMem_empty, iff_false, mem_shortStubs]
    rintro ⟨p, hp, hlt, _⟩
    exact absurd (hg p hp) (not_le_of_gt hlt)

/-- Switch the images of `x` and `x'` under `Φ.matchA s`. -/
def switchA {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (x x' : VA_at D r (s, true)) : ConfigSpace D r where
  matchA s' := if h : s' = s then h ▸ ((Equiv.swap x x').trans (Φ.matchA s)) else Φ.matchA s'
  matchB := Φ.matchB

/-- Switch the images of `y` and `y'` under `Φ.matchB s`. -/
def switchB {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (y y' : VB_at D r (s, true)) : ConfigSpace D r where
  matchA := Φ.matchA
  matchB s' := if h : s' = s then h ▸ ((Equiv.swap y y').trans (Φ.matchB s)) else Φ.matchB s'

lemma switchA_matchA_self {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (x x' : VA_at D r (s, true)) :
    (switchA Φ s x x').matchA s = (Equiv.swap x x').trans (Φ.matchA s) := by
  simp [switchA]

lemma switchA_matchA_ne {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s s' : D.S) (h : s' ≠ s) (x x' : VA_at D r (s, true)) :
    (switchA Φ s x x').matchA s' = Φ.matchA s' := by
  simp [switchA, h]

lemma switchA_matchB {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (x x' : VA_at D r (s, true)) :
    (switchA Φ s x x').matchB = Φ.matchB := rfl

lemma switchA_invol {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (x x' : VA_at D r (s, true)) :
    switchA (switchA Φ s x x') s x x' = Φ := by
  apply ConfigSpace.ext
  · funext s'
    by_cases h : s' = s
    · subst h
      ext z
      simp [switchA_matchA_self]
    · simp [switchA_matchA_ne _ _ _ h]
  · rfl

lemma switchB_matchB_self {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (y y' : VB_at D r (s, true)) :
    (switchB Φ s y y').matchB s = (Equiv.swap y y').trans (Φ.matchB s) := by
  simp [switchB]

lemma switchB_matchB_ne {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s s' : D.S) (h : s' ≠ s) (y y' : VB_at D r (s, true)) :
    (switchB Φ s y y').matchB s' = Φ.matchB s' := by
  simp [switchB, h]

lemma switchB_matchA {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (y y' : VB_at D r (s, true)) :
    (switchB Φ s y y').matchA = Φ.matchA := rfl

lemma switchB_invol {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (s : D.S) (y y' : VB_at D r (s, true)) :
    switchB (switchB Φ s y y') s y y' = Φ := by
  apply ConfigSpace.ext
  · rfl
  · funext s'
    by_cases h : s' = s
    · subst h
      ext z
      simp [switchB_matchB_self]
    · simp [switchB_matchB_ne _ _ _ h]

/-- McKay switching in part A strictly removes the switched short stub when `x'` is
    non-short and at distance `> 2L`. -/
theorem switchA_shortStubs_subset (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r)
    (s : D.S) (x x' : VA_at D r (s, true))
    (hdist : let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inl x.1) ∪ graphBall Γ (2 * L) (Sum.inl (Φ.matchA s x).1)
      Sum.inl x'.1 ∉ B ∧ Sum.inl (Φ.matchA s x').1 ∉ B)
    (hnotshort : Sum.inl ⟨s, x'⟩ ∉ shortStubs D r L Φ) :
    shortStubs D r L (switchA Φ s x x') ⊆ (shortStubs D r L Φ).erase (Sum.inl ⟨s, x⟩) := by
  let y := Φ.matchA s x
  let y' := Φ.matchA s x'
  let Γ := configGraph D r Φ
  let Φ' := switchA Φ s x x'
  let Γ' := configGraph D r Φ'
  have hxy : Γ.step (Sum.inl x.1) (s, true) = some (Sum.inl y.1) := by
    simp [Γ, configGraph, configStep_inl_true, x.2, y]
  have hx'y' : Γ.step (Sum.inl x'.1) (s, true) = some (Sum.inl y'.1) := by
    simp [Γ, configGraph, configStep_inl_true, x'.2, y']
  have hxy' : Γ'.step (Sum.inl x.1) (s, true) = some (Sum.inl y'.1) := by
    simp [Γ', Φ', configGraph, configStep_inl_true, x.2, switchA_matchA_self, y']
  have hx'y : Γ'.step (Sum.inl x'.1) (s, true) = some (Sum.inl y.1) := by
    simp [Γ', Φ', configGraph, configStep_inl_true, x'.2, switchA_matchA_self, y]
  have hagree : ∀ v l,
      (v, l) ≠ (Sum.inl x.1, (s, true)) → (v, l) ≠ (Sum.inl x'.1, (s, true)) →
      (v, l) ≠ (Sum.inl y.1, (s, false)) → (v, l) ≠ (Sum.inl y'.1, (s, false)) →
      Γ'.step v l = Γ.step v l := by
    intro v l h1 h2 h3 h4
    cases v with
    | inr w =>
      cases l with
      | mk s' b =>
        cases b <;> simp [Γ', Γ, Φ', configGraph, switchA_matchB]
    | inl z =>
      cases l with
      | mk s' b =>
        by_cases hs : s' = s
        · rcases hs with rfl
          cases b
          · simp only [Γ', Γ, configGraph, configStep_inl_false]
            split_ifs with hmem
            · have hz_ne_y : (⟨z, hmem⟩ : VA_at D r (s', false)) ≠ y := fun h =>
                h3 (Prod.ext (congrArg Sum.inl (congrArg Subtype.val h)) rfl)
              have hz_ne_y' : (⟨z, hmem⟩ : VA_at D r (s', false)) ≠ y' := fun h =>
                h4 (Prod.ext (congrArg Sum.inl (congrArg Subtype.val h)) rfl)
              have hpre_ne_x : (Φ.matchA s').symm ⟨z, hmem⟩ ≠ x := fun h =>
                hz_ne_y ((Φ.matchA s').symm_apply_eq.mp h)
              have hpre_ne_x' : (Φ.matchA s').symm ⟨z, hmem⟩ ≠ x' := fun h =>
                hz_ne_y' ((Φ.matchA s').symm_apply_eq.mp h)
              simp [Φ', switchA_matchA_self, Equiv.swap_apply_of_ne_of_ne hpre_ne_x hpre_ne_x']
            · rfl
          · simp only [Γ', Γ, configGraph, configStep_inl_true]
            split_ifs with hmem
            · have hz_ne_x : (⟨z, hmem⟩ : VA_at D r (s', true)) ≠ x := fun h =>
                h1 (Prod.ext (congrArg Sum.inl (congrArg Subtype.val h)) rfl)
              have hz_ne_x' : (⟨z, hmem⟩ : VA_at D r (s', true)) ≠ x' := fun h =>
                h2 (Prod.ext (congrArg Sum.inl (congrArg Subtype.val h)) rfl)
              simp [Φ', switchA_matchA_self, Equiv.swap_apply_of_ne_of_ne hz_ne_x hz_ne_x']
            · rfl
        · cases b <;> simp [Γ', Γ, Φ', configGraph, switchA_matchA_ne _ _ _ hs]
  have hdist' : ∀ u : D.VA r ⊕ D.VB r, (u = Sum.inl x.1 ∨ u = Sum.inl y.1) →
      ∀ w : D.VA r ⊕ D.VB r, (w = Sum.inl x'.1 ∨ w = Sum.inl y'.1) →
      ¬ ReachableIn Γ (2 * L) u w := by
    intro u hu w hw hreach
    rcases hw with rfl | rfl
    · apply hdist.1
      rw [Finset.mem_union, mem_graphBall, mem_graphBall]
      rcases hu with rfl | rfl
      · exact Or.inl hreach
      · exact Or.inr hreach
    · apply hdist.2
      rw [Finset.mem_union, mem_graphBall, mem_graphBall]
      rcases hu with rfl | rfl
      · exact Or.inl hreach
      · exact Or.inr hreach
  have hnotshort' : ∀ q : List (OrientedEdge Γ), IsSimpleCycle Γ q → q.length < L →
      ∀ e ∈ q, e.src = Sum.inl x'.1 → e.letter ≠ (s, true) := by
    intro q hq hqlen e he hsrc hl
    apply hnotshort
    rw [mem_shortStubs]
    refine ⟨q, hq, hqlen, Or.inl ?_⟩
    have heq : (PosStub.edge Φ (Sum.inl ⟨s, x'⟩)) = e :=
      OrientedEdge.ext hsrc.symm hl.symm
    exact heq ▸ he
  intro u hu
  rw [mem_shortStubs] at hu
  rcases hu with ⟨p, hp, hplen, hu_mem⟩
  rcases abstract_mckay_switch Γ Γ' L s (Sum.inl x.1) (Sum.inl y.1) (Sum.inl x'.1) (Sum.inl y'.1)
    hxy hx'y' hxy' hx'y hagree hdist' hnotshort' p hp hplen with
    ⟨havoid, q, hq, hqlen, hqmap⟩
  have hu_ne : u ≠ Sum.inl ⟨s, x⟩ := by
    intro heq
    subst heq
    rcases hu_mem with h1 | h2
    · exact (havoid _ h1).1 rfl
    · have hrev_src : ((PosStub.edge Φ' (Sum.inl ⟨s, x⟩)).rev.src,
          (PosStub.edge Φ' (Sum.inl ⟨s, x⟩)).rev.letter) = (Sum.inl y'.1, (s, false)) := by
        simp [PosStub.edge, OrientedEdge.rev, Φ', switchA_matchA_self, invLetter, y']
      exact (havoid _ h2).2.2.2 hrev_src
  have hu_ne' : u ≠ Sum.inl ⟨s, x'⟩ := by
    intro heq
    subst heq
    rcases hu_mem with h1 | h2
    · exact (havoid _ h1).2.1 rfl
    · have hrev_src : ((PosStub.edge Φ' (Sum.inl ⟨s, x'⟩)).rev.src,
          (PosStub.edge Φ' (Sum.inl ⟨s, x'⟩)).rev.letter) = (Sum.inl y.1, (s, false)) := by
        simp [PosStub.edge, OrientedEdge.rev, Φ', switchA_matchA_self, invLetter, y]
      exact (havoid _ h2).2.2.1 hrev_src
  have htriple_eq : (u.edge Φ).src = (u.edge Φ').src ∧ (u.edge Φ).letter = (u.edge Φ').letter ∧
      (u.edge Φ).dst = (u.edge Φ').dst := by
    cases u with
    | inr pB =>
      rcases pB with ⟨s', z⟩
      simp [PosStub.edge, Φ', switchA_matchB]
    | inl pA =>
      rcases pA with ⟨s', z⟩
      by_cases hs : s' = s
      · subst hs
        have hz_ne_x : z ≠ x := fun h => hu_ne (by subst h; rfl)
        have hz_ne_x' : z ≠ x' := fun h => hu_ne' (by subst h; rfl)
        simp [PosStub.edge, Φ', switchA_matchA_self, Equiv.swap_apply_of_ne_of_ne hz_ne_x hz_ne_x']
      · simp [PosStub.edge, Φ', switchA_matchA_ne _ _ _ hs]
  rw [Finset.mem_erase]
  refine ⟨hu_ne, ?_⟩
  rw [mem_shortStubs]
  refine ⟨q, hq, by omega, ?_⟩
  rcases hu_mem with h1 | h2
  · have hmem_trip : ((u.edge Φ).src, (u.edge Φ).letter, (u.edge Φ).dst) ∈
        q.map (fun e => (e.src, e.letter, e.dst)) := by
      rw [hqmap, List.mem_map]
      refine ⟨u.edge Φ', h1, ?_⟩
      simp [htriple_eq.1, htriple_eq.2.1, htriple_eq.2.2]
    rw [List.mem_map] at hmem_trip
    rcases hmem_trip with ⟨e, heq_mem, heq_trip⟩
    have he_eq : e = u.edge Φ :=
      OrientedEdge.ext (congrArg Prod.fst heq_trip) (congrArg (fun t => t.2.1) heq_trip)
    exact Or.inl (he_eq ▸ heq_mem)
  · have hmem_trip : ((u.edge Φ).rev.src, (u.edge Φ).rev.letter, (u.edge Φ).rev.dst) ∈
        q.map (fun e => (e.src, e.letter, e.dst)) := by
      rw [hqmap, List.mem_map]
      refine ⟨(u.edge Φ').rev, h2, ?_⟩
      simp [OrientedEdge.rev, htriple_eq.1, htriple_eq.2.1, htriple_eq.2.2]
    rw [List.mem_map] at hmem_trip
    rcases hmem_trip with ⟨e, heq_mem, heq_trip⟩
    have he_eq : e = (u.edge Φ).rev :=
      OrientedEdge.ext (congrArg Prod.fst heq_trip) (congrArg (fun t => t.2.1) heq_trip)
    exact Or.inr (he_eq ▸ heq_mem)

/-- McKay switching in part B strictly removes the switched short stub when `x'` is
    non-short and at distance `> 2L`. -/
theorem switchB_shortStubs_subset (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r)
    (s : D.S) (x x' : VB_at D r (s, true))
    (hdist : let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inr x.1) ∪ graphBall Γ (2 * L) (Sum.inr (Φ.matchB s x).1)
      Sum.inr x'.1 ∉ B ∧ Sum.inr (Φ.matchB s x').1 ∉ B)
    (hnotshort : Sum.inr ⟨s, x'⟩ ∉ shortStubs D r L Φ) :
    shortStubs D r L (switchB Φ s x x') ⊆ (shortStubs D r L Φ).erase (Sum.inr ⟨s, x⟩) := by
  let y := Φ.matchB s x
  let y' := Φ.matchB s x'
  let Γ := configGraph D r Φ
  let Φ' := switchB Φ s x x'
  let Γ' := configGraph D r Φ'
  have hxy : Γ.step (Sum.inr x.1) (s, true) = some (Sum.inr y.1) := by
    simp [Γ, configGraph, configStep_inr_true, x.2, y]
  have hx'y' : Γ.step (Sum.inr x'.1) (s, true) = some (Sum.inr y'.1) := by
    simp [Γ, configGraph, configStep_inr_true, x'.2, y']
  have hxy' : Γ'.step (Sum.inr x.1) (s, true) = some (Sum.inr y'.1) := by
    simp [Γ', Φ', configGraph, configStep_inr_true, x.2, switchB_matchB_self, y']
  have hx'y : Γ'.step (Sum.inr x'.1) (s, true) = some (Sum.inr y.1) := by
    simp [Γ', Φ', configGraph, configStep_inr_true, x'.2, switchB_matchB_self, y]
  have hagree : ∀ v l,
      (v, l) ≠ (Sum.inr x.1, (s, true)) → (v, l) ≠ (Sum.inr x'.1, (s, true)) →
      (v, l) ≠ (Sum.inr y.1, (s, false)) → (v, l) ≠ (Sum.inr y'.1, (s, false)) →
      Γ'.step v l = Γ.step v l := by
    intro v l h1 h2 h3 h4
    cases v with
    | inl w =>
      cases l with
      | mk s' b =>
        cases b <;> simp [Γ', Γ, Φ', configGraph, switchB_matchA]
    | inr z =>
      cases l with
      | mk s' b =>
        by_cases hs : s' = s
        · rcases hs with rfl
          cases b
          · simp only [Γ', Γ, configGraph, configStep_inr_false]
            split_ifs with hmem
            · have hz_ne_y : (⟨z, hmem⟩ : VB_at D r (s', false)) ≠ y := fun h =>
                h3 (Prod.ext (congrArg Sum.inr (congrArg Subtype.val h)) rfl)
              have hz_ne_y' : (⟨z, hmem⟩ : VB_at D r (s', false)) ≠ y' := fun h =>
                h4 (Prod.ext (congrArg Sum.inr (congrArg Subtype.val h)) rfl)
              have hpre_ne_x : (Φ.matchB s').symm ⟨z, hmem⟩ ≠ x := fun h =>
                hz_ne_y ((Φ.matchB s').symm_apply_eq.mp h)
              have hpre_ne_x' : (Φ.matchB s').symm ⟨z, hmem⟩ ≠ x' := fun h =>
                hz_ne_y' ((Φ.matchB s').symm_apply_eq.mp h)
              simp [Φ', switchB_matchB_self, Equiv.swap_apply_of_ne_of_ne hpre_ne_x hpre_ne_x']
            · rfl
          · simp only [Γ', Γ, configGraph, configStep_inr_true]
            split_ifs with hmem
            · have hz_ne_x : (⟨z, hmem⟩ : VB_at D r (s', true)) ≠ x := fun h =>
                h1 (Prod.ext (congrArg Sum.inr (congrArg Subtype.val h)) rfl)
              have hz_ne_x' : (⟨z, hmem⟩ : VB_at D r (s', true)) ≠ x' := fun h =>
                h2 (Prod.ext (congrArg Sum.inr (congrArg Subtype.val h)) rfl)
              simp [Φ', switchB_matchB_self, Equiv.swap_apply_of_ne_of_ne hz_ne_x hz_ne_x']
            · rfl
        · cases b <;> simp [Γ', Γ, Φ', configGraph, switchB_matchB_ne _ _ _ hs]
  have hdist' : ∀ u : D.VA r ⊕ D.VB r, (u = Sum.inr x.1 ∨ u = Sum.inr y.1) →
      ∀ w : D.VA r ⊕ D.VB r, (w = Sum.inr x'.1 ∨ w = Sum.inr y'.1) →
      ¬ ReachableIn Γ (2 * L) u w := by
    intro u hu w hw hreach
    rcases hw with rfl | rfl
    · apply hdist.1
      rw [Finset.mem_union, mem_graphBall, mem_graphBall]
      rcases hu with rfl | rfl
      · exact Or.inl hreach
      · exact Or.inr hreach
    · apply hdist.2
      rw [Finset.mem_union, mem_graphBall, mem_graphBall]
      rcases hu with rfl | rfl
      · exact Or.inl hreach
      · exact Or.inr hreach
  have hnotshort' : ∀ q : List (OrientedEdge Γ), IsSimpleCycle Γ q → q.length < L →
      ∀ e ∈ q, e.src = Sum.inr x'.1 → e.letter ≠ (s, true) := by
    intro q hq hqlen e he hsrc hl
    apply hnotshort
    rw [mem_shortStubs]
    refine ⟨q, hq, hqlen, Or.inl ?_⟩
    have heq : (PosStub.edge Φ (Sum.inr ⟨s, x'⟩)) = e :=
      OrientedEdge.ext hsrc.symm hl.symm
    exact heq ▸ he
  intro u hu
  rw [mem_shortStubs] at hu
  rcases hu with ⟨p, hp, hplen, hu_mem⟩
  rcases abstract_mckay_switch Γ Γ' L s (Sum.inr x.1) (Sum.inr y.1) (Sum.inr x'.1) (Sum.inr y'.1)
    hxy hx'y' hxy' hx'y hagree hdist' hnotshort' p hp hplen with
    ⟨havoid, q, hq, hqlen, hqmap⟩
  have hu_ne : u ≠ Sum.inr ⟨s, x⟩ := by
    intro heq
    subst heq
    rcases hu_mem with h1 | h2
    · exact (havoid _ h1).1 rfl
    · have hrev_src : ((PosStub.edge Φ' (Sum.inr ⟨s, x⟩)).rev.src,
          (PosStub.edge Φ' (Sum.inr ⟨s, x⟩)).rev.letter) = (Sum.inr y'.1, (s, false)) := by
        simp [PosStub.edge, OrientedEdge.rev, Φ', switchB_matchB_self, invLetter, y']
      exact (havoid _ h2).2.2.2 hrev_src
  have hu_ne' : u ≠ Sum.inr ⟨s, x'⟩ := by
    intro heq
    subst heq
    rcases hu_mem with h1 | h2
    · exact (havoid _ h1).2.1 rfl
    · have hrev_src : ((PosStub.edge Φ' (Sum.inr ⟨s, x'⟩)).rev.src,
          (PosStub.edge Φ' (Sum.inr ⟨s, x'⟩)).rev.letter) = (Sum.inr y.1, (s, false)) := by
        simp [PosStub.edge, OrientedEdge.rev, Φ', switchB_matchB_self, invLetter, y]
      exact (havoid _ h2).2.2.1 hrev_src
  have htriple_eq : (u.edge Φ).src = (u.edge Φ').src ∧ (u.edge Φ).letter = (u.edge Φ').letter ∧
      (u.edge Φ).dst = (u.edge Φ').dst := by
    cases u with
    | inl pA =>
      rcases pA with ⟨s', z⟩
      simp [PosStub.edge, Φ', switchB_matchA]
    | inr pB =>
      rcases pB with ⟨s', z⟩
      by_cases hs : s' = s
      · subst hs
        have hz_ne_x : z ≠ x := fun h => hu_ne (by subst h; rfl)
        have hz_ne_x' : z ≠ x' := fun h => hu_ne' (by subst h; rfl)
        simp [PosStub.edge, Φ', switchB_matchB_self, Equiv.swap_apply_of_ne_of_ne hz_ne_x hz_ne_x']
      · simp [PosStub.edge, Φ', switchB_matchB_ne _ _ _ hs]
  rw [Finset.mem_erase]
  refine ⟨hu_ne, ?_⟩
  rw [mem_shortStubs]
  refine ⟨q, hq, by omega, ?_⟩
  rcases hu_mem with h1 | h2
  · have hmem_trip : ((u.edge Φ).src, (u.edge Φ).letter, (u.edge Φ).dst) ∈
        q.map (fun e => (e.src, e.letter, e.dst)) := by
      rw [hqmap, List.mem_map]
      refine ⟨u.edge Φ', h1, ?_⟩
      simp [htriple_eq.1, htriple_eq.2.1, htriple_eq.2.2]
    rw [List.mem_map] at hmem_trip
    rcases hmem_trip with ⟨e, heq_mem, heq_trip⟩
    have he_eq : e = u.edge Φ :=
      OrientedEdge.ext (congrArg Prod.fst heq_trip) (congrArg (fun t => t.2.1) heq_trip)
    exact Or.inl (he_eq ▸ heq_mem)
  · have hmem_trip : ((u.edge Φ).rev.src, (u.edge Φ).rev.letter, (u.edge Φ).rev.dst) ∈
        q.map (fun e => (e.src, e.letter, e.dst)) := by
      rw [hqmap, List.mem_map]
      refine ⟨(u.edge Φ').rev, h2, ?_⟩
      simp [OrientedEdge.rev, htriple_eq.1, htriple_eq.2.1, htriple_eq.2.2]
    rw [List.mem_map] at hmem_trip
    rcases hmem_trip with ⟨e, heq_mem, heq_trip⟩
    have he_eq : e = (u.edge Φ).rev :=
      OrientedEdge.ext (congrArg Prod.fst heq_trip) (congrArg (fun t => t.2.1) heq_trip)
    exact Or.inr (he_eq ▸ heq_mem)

lemma switchA_girthGe (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r)
    (hg : GirthGe (configGraph D r Φ) L) (s : D.S) (x x' : VA_at D r (s, true))
    (hdist : let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inl x.1) ∪ graphBall Γ (2 * L) (Sum.inl (Φ.matchA s x).1)
      Sum.inl x'.1 ∉ B ∧ Sum.inl (Φ.matchA s x').1 ∉ B) :
    GirthGe (configGraph D r (switchA Φ s x x')) L := by
  have hempty : shortStubs D r L Φ = ∅ := (shortStubs_eq_empty_iff D r L Φ).mpr hg
  have hsub := switchA_shortStubs_subset D r L Φ s x x' hdist (by rw [hempty]; simp)
  rw [hempty, Finset.erase_empty, Finset.subset_empty] at hsub
  exact (shortStubs_eq_empty_iff D r L (switchA Φ s x x')).mp hsub

lemma switchB_girthGe (D : TwoPartDesign) (r L : ℕ) (Φ : ConfigSpace D r)
    (hg : GirthGe (configGraph D r Φ) L) (s : D.S) (x x' : VB_at D r (s, true))
    (hdist : let Γ := configGraph D r Φ
      let B := graphBall Γ (2 * L) (Sum.inr x.1) ∪ graphBall Γ (2 * L) (Sum.inr (Φ.matchB s x).1)
      Sum.inr x'.1 ∉ B ∧ Sum.inr (Φ.matchB s x').1 ∉ B) :
    GirthGe (configGraph D r (switchB Φ s x x')) L := by
  have hempty : shortStubs D r L Φ = ∅ := (shortStubs_eq_empty_iff D r L Φ).mpr hg
  have hsub := switchB_shortStubs_subset D r L Φ s x x' hdist (by rw [hempty]; simp)
  rw [hempty, Finset.erase_empty, Finset.subset_empty] at hsub
  exact (shortStubs_eq_empty_iff D r L (switchB Φ s x x')).mp hsub

end PosStubAndConfigSwitching

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
