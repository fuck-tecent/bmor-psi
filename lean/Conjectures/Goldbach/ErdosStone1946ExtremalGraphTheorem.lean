import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic
open SimpleGraph Finset

private theorem gbParts {r t n : ℕ} {G : SimpleGraph (Fin n)}
    (h : completeEquipartiteGraph r t ⊑ G) :
    ∃ (V : Fin r → Finset (Fin n)),
      (∀ i, (V i).card = t) ∧
      (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, G.Adj u v) := by
  classical
  obtain ⟨f⟩ := h
  let emb : Fin r → (Fin t ↪ Fin n) :=
    fun i => ⟨fun j => f (i,j), fun _ _ h => congrArg Prod.snd (f.injective h)⟩
  let V : Fin r → Finset (Fin n) := fun i => univ.map (emb i)
  refine ⟨V, fun i => by simp [V], ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    obtain ⟨a, _, ha⟩ := mem_map.mp hui
    obtain ⟨b, _, hb⟩ := mem_map.mp huj
    exact hij (congrArg Prod.fst (f.injective (ha.trans hb.symm)))
  · intro i j hij u hu v hv
    obtain ⟨a, _, ha⟩ := mem_map.mp hu
    obtain ⟨b, _, hb⟩ := mem_map.mp hv
    rw [← ha, ← hb]
    exact f.toHom.map_adj (completeEquipartiteGraph_adj.mpr hij)

private theorem gbErase {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : S) : by
    classical
    exact ((G.induce (↑(S.erase v.val) : Set (Fin n))).edgeFinset.card : ℝ) =
      ((G.induce (↑S : Set (Fin n))).edgeFinset.card : ℝ) -
      ((G.induce (↑S : Set (Fin n))).degree v : ℝ) := by
  classical
  let H := G.induce (↑S : Set (Fin n))
  let e : (↑(S.erase v.val) : Set (Fin n)) ≃ ({v}ᶜ : Set S) :=
    { toFun := fun x => ⟨⟨x.val, (mem_erase.mp x.prop).2⟩, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact fun hh => (mem_erase.mp x.prop).1 (congrArg Subtype.val hh)⟩
      invFun := fun x => ⟨x.val.val, mem_erase.mpr ⟨fun hh => x.prop (Subtype.ext hh), x.val.prop⟩⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  let iso : G.induce (↑(S.erase v.val) : Set (Fin n)) ≃g H.induce ({v}ᶜ : Set S) :=
    { toEquiv := e
      map_rel_iff' := by intros; rfl }
  have hc := iso.card_edgeFinset_eq
  have hdel : (H.induce ({v}ᶜ : Set S)).edgeFinset.card = H.edgeFinset.card - H.degree v := by
    convert (H.card_edgeFinset_induce_compl_singleton v).trans
      (H.card_edgeFinset_deleteIncidenceSet v) using 2
  have hh := hc.trans hdel
  change (((G.induce (↑(S.erase v.val) : Set (Fin n))).edgeFinset.card : ℝ)) =
      (H.edgeFinset.card : ℝ) - (H.degree v : ℝ)
  rw [hh, Nat.cast_sub (H.degree_le_card_edgeFinset v)]

theorem Conjectures.Goldbach.ErdosStone1946ExtremalGraphTheorem :
  letI := Classical.propDecidable;
  ∀ (r t : ℕ) (ε : ℝ), 2 ≤ r → 1 ≤ t → 0 < ε →
    ∃ N0 : ℕ, ∀ (n : ℕ) (E : Fin n → Fin n → Prop),
      N0 ≤ n → (∀ u, ¬ E u u) → (∀ u v, E u v → E v u) →
      ((1 - (1 : ℝ) / ((r - 1 : ℕ) : ℝ) + ε) * ((n : ℝ) ^ 2) ≤
        (((Finset.univ : Finset (Fin n × Fin n)).filter (fun uv => E uv.1 uv.2)).card : ℝ)) →
      ∃ (V : Fin r → Finset (Fin n)),
        (∀ i : Fin r, (V i).card = t) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) ∧
        (∀ i j : Fin r, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, E u v) := by
  classical
  intro r t ε hr ht he
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree
      (show 0 < ε/2 by positivity) (r - 1) t)
  let c : ℝ := 1 - 1 / ((r - 1 : ℕ) : ℝ) + ε/2
  have hc : 0 ≤ c := by
    have he' : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
    have hpos' : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one he'
    have hinv := (div_le_iff₀ (hpos')).mpr
      (show (1 : ℝ) ≤ 1 * ((r - 1 : ℕ) : ℝ) by simpa only [one_mul] using he')
    dsimp [c]
    linarith
  refine ⟨max 1 ⌈(c + (M : ℝ)^2 + 1) / (ε/2)⌉₊, ?_⟩
  intro n E hn hloop hsym hed
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnB : (c + (M : ℝ)^2 + 1) / (ε/2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hnB' := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp hnB
  let G : SimpleGraph (Fin n) := ⟨E, ⟨by intro a b; exact hsym a b⟩, ⟨hloop⟩⟩
  let Q : Finset (Fin n) → ℝ := fun S =>
    2 * ((G.induce (↑S : Set (Fin n))).edgeFinset.card : ℝ) -
      c * (S.card : ℝ) * ((S.card : ℝ)+1)
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image
    (univ : Finset (Finset (Fin n))) Q ⟨∅, mem_univ _⟩
  have heUni : (G.induce (↑(univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card := by
    convert SimpleGraph.card_edgeFinset_induce_of_support_subset
      (G := G) (s := (↑(univ : Finset (Fin n)) : Set (Fin n))) (by simp) using 2
    ext; simp
  have hG : (1 - (1 : ℝ) / ((r - 1 : ℕ) : ℝ) + ε) * (n : ℝ)^2 ≤
      2 * (G.edgeFinset.card : ℝ) := by
    have he2 : (2 * G.edgeFinset.card : ℕ) =
        ((univ : Finset (Fin n × Fin n)).filter (fun uv : Fin n × Fin n => E uv.1 uv.2)).card := by
      convert G.two_mul_card_edgeFinset using 2
    have he2' : (2 : ℝ) * (G.edgeFinset.card : ℝ) =
        (((univ : Finset (Fin n × Fin n)).filter (fun uv : Fin n × Fin n => E uv.1 uv.2)).card : ℝ) := by
      exact_mod_cast he2
    rw [he2']
    convert hed using 3 <;> (ext uv; simp [G])
  have hQuni : (M : ℝ)^2 + 1 ≤ Q univ := by
    dsimp [Q]
    rw [heUni]
    simp only [Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_right hnB' (show (0 : ℝ) ≤ n by positivity)
    have hMpos : 0 ≤ (M : ℝ)^2 + 1 := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left hn1 hMpos
    dsimp [c] at *
    nlinarith
  have hQlow := hQuni.trans (hS univ (mem_univ _))
  let H := G.induce (↑S : Set (Fin n))
  have hedgeS : (2 : ℝ) * (H.edgeFinset.card : ℝ) ≤ (S.card : ℝ)^2 := by
    have he2 := H.two_mul_card_edgeFinset
    have hf := card_filter_le (univ : Finset (S × S)) (fun (x,y) => H.Adj x y)
    have he3 : 2 * H.edgeFinset.card ≤ (univ : Finset (S × S)).card := by
      rw [he2]
      convert hf using 2
    simp only [card_univ, Fintype.card_prod, Fintype.card_coe] at he3
    exact_mod_cast (show 2 * H.edgeFinset.card ≤ S.card^2 by simpa only [pow_two] using he3)
  have hsize : M ≤ S.card := by
    by_contra! hlt
    have hcast : (S.card : ℝ) < M := by exact_mod_cast hlt
    have hsq := pow_lt_pow_left₀ hcast (by positivity : (0 : ℝ) ≤ S.card) (by decide : 2 ≠ 0)
    have hp : 0 ≤ c * (S.card : ℝ) * ((S.card : ℝ)+1) := by positivity
    change (M : ℝ)^2 + 1 ≤ 2 * (H.edgeFinset.card : ℝ) -
      c * (S.card : ℝ) * ((S.card : ℝ)+1) at hQlow
    linarith
  have hpos : 0 < S.card := by
    by_contra! ht
    have hz : S.card = 0 := by omega
    change (M : ℝ)^2 + 1 ≤ 2 * (H.edgeFinset.card : ℝ) -
      c * (S.card : ℝ) * ((S.card : ℝ)+1) at hQlow
    simp [hz] at hQlow hedgeS
    nlinarith
  have : Nonempty S := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨v,hv⟩⟩
  obtain ⟨v,hv⟩ := H.exists_minimal_degree_vertex
  have hqv := hS (S.erase v.val) (mem_univ _)
  have htS : 1 ≤ S.card := hpos
  have her := gbErase G S v
  change 2 * ((G.induce (↑(S.erase v.val) : Set (Fin n))).edgeFinset.card : ℝ) -
      c * (((S.erase v.val).card : ℕ) : ℝ) * ((((S.erase v.val).card : ℕ) : ℝ)+1) ≤
      2 * (H.edgeFinset.card : ℝ) - c * (S.card : ℝ) * ((S.card : ℝ)+1) at hqv
  rw [her, card_erase_of_mem v.prop, Nat.cast_sub htS, Nat.cast_one] at hqv
  have hmd : c * (S.card : ℝ) ≤ H.minDegree := by
    rw [hv]
    change c * (S.card : ℝ) ≤ ((G.induce (↑S : Set (Fin n))).degree v : ℝ)
    change 2 * ((H.edgeFinset.card : ℝ) - (H.degree v : ℝ)) -
      c * ((S.card : ℝ)-1) * (((S.card : ℝ)-1)+1) ≤
      2 * (H.edgeFinset.card : ℝ) - c * (S.card : ℝ) * ((S.card : ℝ)+1) at hqv
    nlinarith [hqv]
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let K := SimpleGraph.comap e H
  let iso := SimpleGraph.Iso.comap e H
  have hk : c * (S.card : ℝ) ≤ K.minDegree := by
    rw [iso.minDegree_eq]
    exact hmd
  have hrt : r - 1 + 1 = r := by omega
  obtain ⟨f⟩ := hM S.card hsize (G := K) hk
  have fG : completeEquipartiteGraph (r - 1 + 1) t ⊑ G :=
    ⟨(SimpleGraph.Copy.induce G (↑S : Set (Fin n))).comp (iso.toCopy.comp f)⟩
  rw [hrt] at fG
  exact gbParts fG
