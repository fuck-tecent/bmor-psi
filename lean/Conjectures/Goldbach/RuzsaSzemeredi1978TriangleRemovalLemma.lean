import Mathlib

namespace TriRem

open SimpleGraph Finset

theorem dartCount {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (R : Finset (V × V)) (hR : ∀ p, p ∈ R ↔ H.Adj p.1 p.2) :
    R.card = 2 * H.edgeFinset.card := by
  rw [← H.dart_card_eq_twice_card_edges]
  have h : R = (Finset.univ : Finset H.Dart).image (fun d => d.toProd) := by
    ext p
    simp only [hR, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact d.adj
  rw [h, Finset.card_image_of_injective _ Dart.toProd_injective, Finset.card_univ]

theorem cliqueLe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset (V × V × V))
    (hT : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → (a, b, c) ∈ T) :
    (G.cliqueFinset 3).card ≤ T.card := by
  apply Finset.card_le_card_of_surjOn (fun t => ({t.1, t.2.1, t.2.2} : Finset V))
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 (mem_cliqueFinset_iff.1 hs)
  exact ⟨(a, b, c), hT a b c hab hbc hac.symm, rfl⟩

theorem removeCount {V : Type*} [Fintype V] [DecidableEq V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) (R : Finset (V × V))
    (hR : ∀ p, p ∈ R ↔ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) :
    R.card + 2 * G'.edgeFinset.card = 2 * G.edgeFinset.card := by
  have h1 : R.card = 2 * (G \ G').edgeFinset.card := by
    convert dartCount (G \ G') R (fun p => by rw [hR, SimpleGraph.sdiff_adj])
  have h2 : (G \ G').edgeFinset.card + G'.edgeFinset.card = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_sdiff]
    exact Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hle)
  omega

end TriRem

theorem Conjectures.Goldbach.RuzsaSzemeredi1978TriangleRemovalLemma : (
letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (E : Fin n → Fin n → Prop),
      1 ≤ n → (∀ u, ¬ E u u) → (∀ u v, E u v → E v u) →
      ((((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter (fun t =>
        E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1)).card : ℝ) ≤ δ * ((n : ℝ) ^ 3)) →
      ∃ R : Finset (Fin n × Fin n),
        (R.card : ℝ) ≤ ε * ((n : ℝ) ^ 2) ∧
        ∀ u v w : Fin n,
          (E u v ∧ (u, v) ∉ R ∧ (v, u) ∉ R) →
          (E v w ∧ (v, w) ∉ R ∧ (w, v) ∉ R) →
          ¬ (E w u ∧ (w, u) ∉ R ∧ (u, w) ∉ R)
) := by
  intro ε hε
  have hpos : 0 < SimpleGraph.triangleRemovalBound (ε / 2) :=
    SimpleGraph.triangleRemovalBound_pos (half_pos hε)
  refine ⟨SimpleGraph.triangleRemovalBound (ε / 2) / 2, by positivity, ?_⟩
  intro n E hn hirr hsymm hcount
  classical
  rw [Finset.filter_congr_decidable] at hcount
  let G : SimpleGraph (Fin n) :=
    { Adj := E, symm := ⟨fun u v h => hsymm u v h⟩, loopless := ⟨hirr⟩ }
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hcl : ((G.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound (ε / 2) * (Fintype.card (Fin n) : ℝ) ^ 3 := by
    rw [Fintype.card_fin]
    refine (Nat.cast_le.2 (TriRem.cliqueLe G _ ?_)).trans_lt (hcount.trans_lt ?_)
    · intro a b c h1 h2 h3
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩
    · nlinarith
  obtain ⟨G', hle, _, hcard, hfree⟩ := SimpleGraph.triangle_removal hcl
  have hR := TriRem.removeCount G G' hle ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2)) (fun p => by simp)
  refine ⟨(Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2), ?_, ?_⟩
  · have hR' : ((Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2)).card : ℝ)
        + 2 * (G'.edgeFinset.card : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hR
    rw [Fintype.card_fin] at hcard
    push_cast at hcard
    nlinarith
  · intro u v w ⟨h1, h1a, h1b⟩ ⟨h2, h2a, h2b⟩ ⟨h3, h3a, h3b⟩
    have k1 : G'.Adj u v := by
      by_contra hc
      exact h1a (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hc⟩)
    have k2 : G'.Adj v w := by
      by_contra hc
      exact h2a (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hc⟩)
    have k3 : G'.Adj w u := by
      by_contra hc
      exact h3a (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, hc⟩)
    exact hfree {u, v, w} (SimpleGraph.is3Clique_triple_iff.2 ⟨k1, k3.symm, k2⟩)
