import Mathlib
import Conjectures.MathEncyclopedia.GyarfasSumnerTree

namespace Conjectures.Erdos.P738Support

open SimpleGraph

/-- Compactness of the coloring space extends a uniform finite coloring bound. -/
private theorem colorable_of_finite_induced {V : Type} (G : SimpleGraph V) {k : ℕ}
    (hk : 0 < k) (hfinite : ∀ s : Finset V, (G.induce (s : Set V)).Colorable k) :
    G.Colorable k := by
  classical
  let : TopologicalSpace (Fin k) := ⊥
  let : DiscreteTopology (Fin k) := ⟨rfl⟩
  let K (s : Finset V) : Set (V → Fin k) :=
    {c | ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v}
  have hclosed (s : Finset V) : IsClosed (K s) := by
    change IsClosed {c : V → Fin k | ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun u => isClosed_iInter (fun _ => ?_))
    refine isClosed_iInter (fun v => isClosed_iInter (fun _ => ?_))
    refine isClosed_iInter (fun _ => ?_)
    have hc : Continuous (fun c : V → Fin k => (c u, c v)) :=
      (continuous_apply u).prodMk (continuous_apply v)
    exact (isClosed_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage hc
  have hne (s : Finset V) : (K s).Nonempty := by
    obtain ⟨c⟩ := hfinite s
    let f (v : V) : Fin k := if hv : v ∈ s then c ⟨v, hv⟩ else ⟨0, hk⟩
    refine ⟨f, ?_⟩
    intro u hu v hv huv
    have ha : (G.induce (s : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    simpa only [f, dite_eq_left hu, dite_eq_left hv] using c.valid ha
  have hdir : Directed (· ⊇ ·) K := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro c hc u hu v hv huv
      exact hc u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv) huv
    · intro c hc u hu v hv huv
      exact hc u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv) huv
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hne (fun s => (hclosed s).isCompact) hclosed
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv
  have h := Set.mem_iInter.mp hc ({u, v} : Finset V)
  exact h u (by simp) v (by simp) huv

/-- The finite forbidden-tree bound is uniform over all finite subgraphs of the host. -/
private theorem finite_tree_embeds {V : Type} (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hinf : ∀ k : ℕ, ¬ G.Colorable k) {n : ℕ} (T : SimpleGraph (Fin n)) (ht : T.IsTree) :
    Nonempty (T ↪g G) := by
  classical
  by_contra hmissing
  obtain ⟨bound, hbound⟩ :=
    @Conjectures.MathEncyclopedia.GyarfasSumnerTree (Fin n) _ _ T _ ht
  let k := max 1 (max (bound 0) (max (bound 1) (bound 2)))
  have hk : 0 < k := (show 0 < 1 by decide).trans_le (le_max_left _ _)
  refine hinf k (colorable_of_finite_induced G hk fun s => ?_)
  let H := G.induce (s : Set V)
  let emb : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have hHfree : H.CliqueFree 3 := hfree.comap ⟨emb.toCopy⟩
  have hclique : H.cliqueNum < 3 := by
    obtain ⟨C, hC⟩ := H.exists_isNClique_cliqueNum
    by_contra! hge
    exact (hHfree.mono hge) C hC
  have hmissingH : ¬ SimpleGraph.IsIndContained T H := by
    rintro ⟨e⟩
    exact hmissing ⟨emb.comp e⟩
  have hboundH := hbound _ H hmissingH
  have hkle : bound H.cliqueNum ≤ k := by
    have hcases : H.cliqueNum = 0 ∨ H.cliqueNum = 1 ∨ H.cliqueNum = 2 := by omega
    rcases hcases with h0 | h1 | h2 <;> rw [‹H.cliqueNum = _›] <;> dsimp [k] <;> omega
  exact Colorable.mono hkle (H.chromaticNumber_le_iff_colorable.mp hboundH)

private abbrev ShiftVertex := {p : ℕ × ℕ // p.1 < p.2}

private def shiftGraph : SimpleGraph ShiftVertex where
  Adj u v := u.val.2 = v.val.1 ∨ v.val.2 = u.val.1
  symm := ⟨by
    intro u v h
    exact Or.symm h⟩
  loopless := ⟨by
    intro u hu
    exact (Nat.ne_of_lt u.property) (Or.elim hu id id).symm⟩

private theorem shift_triangle_free : shiftGraph.CliqueFree 3 := by
  classical
  intro C hC
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hC
  have hu := u.property
  have hv := v.property
  have hw := w.property
  change u.val.2 = v.val.1 ∨ v.val.2 = u.val.1 at huv
  change u.val.2 = w.val.1 ∨ w.val.2 = u.val.1 at huw
  change v.val.2 = w.val.1 ∨ w.val.2 = v.val.1 at hvw
  rcases huv with huv | huv <;> rcases huw with huw | huw <;>
    rcases hvw with hvw | hvw <;> omega

/-- Any finite coloring would distinguish infinitely many sets of outgoing colors. -/
private theorem shift_not_colorable (k : ℕ) : ¬ shiftGraph.Colorable k := by
  classical
  rintro ⟨c⟩
  let colors (i : ℕ) : Finset (Fin k) :=
    Finset.univ.filter (fun z => ∃ v : ShiftVertex, v.val.1 = i ∧ c v = z)
  have hlt {i j : ℕ} (hij : i < j) : colors i ≠ colors j := by
    intro heq
    let a : ShiftVertex := ⟨(i, j), hij⟩
    have ha : c a ∈ colors i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩
    rw [heq] at ha
    obtain ⟨b, hb, hcol⟩ := (Finset.mem_filter.mp ha).2
    have hAdj : shiftGraph.Adj a b := Or.inl hb.symm
    exact c.valid hAdj hcol.symm
  have hinj : Function.Injective colors := by
    intro i j h
    rcases lt_trichotomy i j with h1 | h2 | h3
    · exact (hlt h1 h).elim
    · exact h2
    · exact (hlt h3 h.symm).elim
  exact not_injective_infinite_finite colors hinj

private theorem no_all_trees :
    ¬ ∀ (V : Type) (G : SimpleGraph V), (G.CliqueFree 3 ∧ ∀ k : ℕ, ¬ G.Colorable k) →
      ∀ (W : Type) (T : SimpleGraph W), T.IsTree → Nonempty (T ↪g G) := by
  intro h
  let root : Set ShiftVertex := ∅
  obtain ⟨e⟩ := h ShiftVertex shiftGraph ⟨shift_triangle_free, shift_not_colorable⟩
    (Set ShiftVertex) (starGraph root) (isTree_starGraph root)
  exact Function.cantor_injective e e.injective

end Conjectures.Erdos.P738Support

theorem Conjectures.Erdos.P738 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let host {V : Type} (G : SimpleGraph V) := G.CliqueFree 3 ∧ ∀ k : ℕ, ¬G.Colorable k;
(∀ (V : Type) (G : SimpleGraph V), host G → ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
  T.IsTree → Nonempty (SimpleGraph.Embedding T G)) ∧
  ¬ ∀ (V : Type) (G : SimpleGraph V), host G → ∀ (W : Type) (T : SimpleGraph W),
    T.IsTree → Nonempty (SimpleGraph.Embedding T G)
)) := by
  constructor
  · intro V G h n T ht
    exact Conjectures.Erdos.P738Support.finite_tree_embeds G h.1 h.2 T ht
  · exact Conjectures.Erdos.P738Support.no_all_trees
