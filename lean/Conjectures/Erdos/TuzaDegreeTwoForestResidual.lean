import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace Conjectures.Erdos.TuzaDegreeTwoForestResidualProof

private lemma exists_vertex_at_most_one_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (Q : Finset V) (hQ : Q.Nonempty) :
    ∃ v ∈ Q, ∀ u₁ ∈ Q, ∀ u₂ ∈ Q, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
  classical
  let G' : SimpleGraph {x : V // x ∈ Q} := G.induce (Q : Set V)
  have hG' : G'.IsAcyclic := hG.induce (Q : Set V)
  have hne : Nonempty {x : V // x ∈ Q} := by
    obtain ⟨x, hx⟩ := hQ
    exact ⟨⟨x, hx⟩⟩
  have hedge : G'.edgeSet.ncard + 1 ≤ Nat.card {x : V // x ∈ Q} :=
    hG'.ncard_edgeSet_add_one_le_card
  have hncard_e : G'.edgeSet.ncard = G'.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hncard_v : Nat.card {x : V // x ∈ Q} = Fintype.card {x : V // x ∈ Q} :=
    Nat.card_eq_fintype_card
  rw [hncard_e, hncard_v] at hedge
  have hsum : ∑ v : {x : V // x ∈ Q}, G'.degree v = 2 * G'.edgeFinset.card :=
    G'.sum_degrees_eq_twice_card_edges
  have hex : ∃ v : {x : V // x ∈ Q}, G'.degree v ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ _v : {x : V // x ∈ Q}, 2 ≤ ∑ v : {x : V // x ∈ Q}, G'.degree v :=
      Finset.sum_le_sum fun v _ => hall v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v.1, v.2, fun u₁ hu₁ u₂ hu₂ hadj₁ hadj₂ => ?_⟩
  have hcard : (G'.neighborFinset v).card ≤ 1 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hv
  have hmem₁ : (⟨u₁, hu₁⟩ : {x : V // x ∈ Q}) ∈ G'.neighborFinset v := by
    simpa [SimpleGraph.mem_neighborFinset, G'] using hadj₁
  have hmem₂ : (⟨u₂, hu₂⟩ : {x : V // x ∈ Q}) ∈ G'.neighborFinset v := by
    simpa [SimpleGraph.mem_neighborFinset, G'] using hadj₂
  have heq : (⟨u₁, hu₁⟩ : {x : V // x ∈ Q}) = ⟨u₂, hu₂⟩ :=
    Finset.card_le_one.mp hcard _ hmem₁ _ hmem₂
  exact congrArg Subtype.val heq

private lemma degree_ge_two_of_shared {m : ℕ} (H : Finset (Finset (Fin m)))
    {S U : Finset (Fin m)} {e : Fin m}
    (hS : S ∈ H) (hU : U ∈ H) (hne : S ≠ U) (heS : e ∈ S) (heU : e ∈ U) :
    2 ≤ (H.filter (fun T => e ∈ T)).card := by
  have hsub : ({S, U} : Finset (Finset (Fin m))) ⊆ H.filter (fun T => e ∈ T) := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hS, heS⟩
    · exact Finset.mem_filter.mpr ⟨hU, heU⟩
  have hpair : ({S, U} : Finset (Finset (Fin m))).card = 2 :=
    Finset.card_pair hne
  exact hpair ▸ Finset.card_le_card hsub

private lemma eq_or_eq_of_degree_two {m : ℕ} (H : Finset (Finset (Fin m)))
    {S U W : Finset (Fin m)} {e : Fin m}
    (hS : S ∈ H) (hU : U ∈ H) (hW : W ∈ H) (hne : S ≠ U)
    (heS : e ∈ S) (heU : e ∈ U) (heW : e ∈ W)
    (hdeg : (H.filter (fun T => e ∈ T)).card = 2) :
    W = S ∨ W = U := by
  have hsub : ({S, U} : Finset (Finset (Fin m))) ⊆ H.filter (fun T => e ∈ T) := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hS, heS⟩
    · exact Finset.mem_filter.mpr ⟨hU, heU⟩
  have hcard : (H.filter (fun T => e ∈ T)).card ≤ ({S, U} : Finset (Finset (Fin m))).card := by
    rw [hdeg, Finset.card_pair hne]
  have heq : ({S, U} : Finset (Finset (Fin m))) = H.filter (fun T => e ∈ T) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : W ∈ ({S, U} : Finset (Finset (Fin m))) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨hW, heW⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

end Conjectures.Erdos.TuzaDegreeTwoForestResidualProof

theorem Conjectures.Erdos.TuzaDegreeTwoForestResidual : (by
  classical
  exact ∀ (m : ℕ) (H : Finset (Finset (Fin m))),
    let degree := fun e : Fin m => (H.filter (fun S => e ∈ S)).card
    let R := H.filter (fun S => ∀ e ∈ S, degree e ≤ 2)
    let J : SimpleGraph (Finset (Fin m)) :=
      { Adj := fun S U => S ∈ H ∧ U ∈ H ∧ S ≠ U ∧
          ∃ e ∈ S, e ∈ U ∧ degree e = 2
        symm.symm S U h := by
          obtain ⟨hS, hU, hne, e, h₁, h₂, hd⟩ := h
          exact ⟨hU, hS, hne.symm, e, h₂, h₁, hd⟩
        loopless.irrefl _ h := h.2.2.1 rfl }
    (∀ S ∈ H, S.card = 3) → J.IsAcyclic →
    ∃ (P : Finset (Finset (Fin m))) (F : Finset (Fin m)),
      P ⊆ R ∧ F ⊆ R.biUnion id ∧ P.card = F.card ∧
      (∀ S ∈ P, ∀ U ∈ P, S ≠ U → Disjoint S U) ∧
      (∀ S ∈ R, (S ∩ F).Nonempty)) := by
  classical
  intro m H degree R J hcard3 hJ
  have hadj_of_shared : ∀ S ∈ R, ∀ U ∈ R, S ≠ U →
      ∀ e, e ∈ S → e ∈ U → J.Adj S U := by
    intro S hSR U hUR hne e heS heU
    obtain ⟨hSH, hSdeg⟩ := Finset.mem_filter.mp hSR
    obtain ⟨hUH, _⟩ := Finset.mem_filter.mp hUR
    have hle : degree e ≤ 2 := hSdeg e heS
    have hge : 2 ≤ degree e :=
      Conjectures.Erdos.TuzaDegreeTwoForestResidualProof.degree_ge_two_of_shared
        H hSH hUH hne heS heU
    have hd : degree e = 2 := by omega
    exact ⟨hSH, hUH, hne, e, heS, heU, hd⟩
  have hdisj_of_not_adj : ∀ S ∈ R, ∀ U ∈ R, S ≠ U → ¬ J.Adj S U → Disjoint S U := by
    intro S hSR U hUR hne hnadj
    rw [Finset.disjoint_left]
    intro e heS heU
    exact hnadj (hadj_of_shared S hSR U hUR hne e heS heU)
  suffices hrec : ∀ (n : ℕ) (Q : Finset (Finset (Fin m))),
      Q.card = n → Q ⊆ R →
      ∃ (P : Finset (Finset (Fin m))) (F : Finset (Fin m)),
        P ⊆ Q ∧ F ⊆ Q.biUnion id ∧ P.card = F.card ∧
        (∀ S ∈ P, ∀ U ∈ P, S ≠ U → Disjoint S U) ∧
        (∀ S ∈ Q, (S ∩ F).Nonempty) by
    exact hrec R.card R rfl (Finset.Subset.refl R)
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih Q hQcard hQR
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, rfl, ?_, ?_⟩
    · intro S hS
      simp at hS
    · intro S hS
      simp at hS
  · obtain ⟨S, hSQ, hSdeg⟩ :=
      Conjectures.Erdos.TuzaDegreeTwoForestResidualProof.exists_vertex_at_most_one_adj
        J hJ Q hQne
    have hSR : S ∈ R := hQR hSQ
    have hSH : S ∈ H := (Finset.mem_filter.mp hSR).1
    by_cases hnbr : ∃ U ∈ Q, J.Adj S U
    · obtain ⟨U, hUQ, hSU⟩ := hnbr
      have ⟨_, hUH, hneSU, e, heS, heU, hdege⟩ := hSU
      let Q' : Finset (Finset (Fin m)) := (Q.erase S).erase U
      have hQ'sub : Q' ⊆ Q := by
        intro W hW
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW)
      have hQ'lt : Q'.card < n := by
        rw [← hQcard]
        calc
          Q'.card ≤ (Q.erase S).card := Finset.card_erase_le
          _ < Q.card := Finset.card_erase_lt_of_mem hSQ
      obtain ⟨P', F', hP'Q', hF'Q', hcard', hdisj', hhit'⟩ :=
        ih Q'.card hQ'lt Q' rfl (Finset.Subset.trans hQ'sub hQR)
      have hSnotP' : S ∉ P' := by
        intro hSP'
        have hSQ' : S ∈ Q' := hP'Q' hSP'
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hSQ').2).1 rfl
      have henotF' : e ∉ F' := by
        intro heF'
        have heU' : e ∈ Q'.biUnion id := hF'Q' heF'
        rw [Finset.mem_biUnion] at heU'
        obtain ⟨W, hWQ', heW⟩ := heU'
        have hWH : W ∈ H := (Finset.mem_filter.mp (hQR (hQ'sub hWQ'))).1
        have hWneU : W ≠ U := (Finset.mem_erase.mp hWQ').1
        have hWneS : W ≠ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hWQ').2).1
        have hWor : W = S ∨ W = U :=
          Conjectures.Erdos.TuzaDegreeTwoForestResidualProof.eq_or_eq_of_degree_two
            H hSH hUH hWH hneSU heS heU heW hdege
        rcases hWor with rfl | rfl
        · exact hWneS rfl
        · exact hWneU rfl
      have hSdisjQ' : ∀ W ∈ Q', Disjoint S W := by
        intro W hWQ'
        have hWQ : W ∈ Q := hQ'sub hWQ'
        have hWneU : W ≠ U := (Finset.mem_erase.mp hWQ').1
        have hWneS : W ≠ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hWQ').2).1
        apply hdisj_of_not_adj S hSR W (hQR hWQ) hWneS.symm
        intro hSW
        exact hWneU (hSdeg W hWQ U hUQ hSW hSU)
      refine ⟨insert S P', insert e F', ?_, ?_, ?_, ?_, ?_⟩
      · intro W hW
        rw [Finset.mem_insert] at hW
        rcases hW with rfl | hW
        · exact hSQ
        · exact hQ'sub (hP'Q' hW)
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_biUnion.mpr ⟨S, hSQ, heS⟩
        · obtain ⟨W, hWQ', hxW⟩ := Finset.mem_biUnion.mp (hF'Q' hx)
          exact Finset.mem_biUnion.mpr ⟨W, hQ'sub hWQ', hxW⟩
      · rw [Finset.card_insert_of_notMem hSnotP', Finset.card_insert_of_notMem henotF', hcard']
      · intro A hA B hB hneAB
        rw [Finset.mem_insert] at hA hB
        rcases hA with rfl | hA
        · rcases hB with rfl | hB
          · exact (hneAB rfl).elim
          · exact hSdisjQ' B (hP'Q' hB)
        · rcases hB with rfl | hB
          · exact (hSdisjQ' A (hP'Q' hA)).symm
          · exact hdisj' A hA B hB hneAB
      · intro W hWQ
        by_cases hWS : W = S
        · subst hWS
          exact ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_insert_self e F'⟩⟩
        · by_cases hWU : W = U
          · subst hWU
            exact ⟨e, Finset.mem_inter.mpr ⟨heU, Finset.mem_insert_self e F'⟩⟩
          · have hWQ' : W ∈ Q' :=
              Finset.mem_erase.mpr ⟨hWU, Finset.mem_erase.mpr ⟨hWS, hWQ⟩⟩
            obtain ⟨x, hx⟩ := hhit' W hWQ'
            obtain ⟨hxW, hxF'⟩ := Finset.mem_inter.mp hx
            exact ⟨x, Finset.mem_inter.mpr ⟨hxW, Finset.mem_insert_of_mem hxF'⟩⟩
    · push Not at hnbr
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos, hcard3 S hSH]
        omega
      obtain ⟨e, heS⟩ := hSne
      let Q' : Finset (Finset (Fin m)) := Q.erase S
      have hQ'sub : Q' ⊆ Q := Finset.erase_subset S Q
      have hQ'lt : Q'.card < n := by
        rw [← hQcard]
        exact Finset.card_erase_lt_of_mem hSQ
      obtain ⟨P', F', hP'Q', hF'Q', hcard', hdisj', hhit'⟩ :=
        ih Q'.card hQ'lt Q' rfl (Finset.Subset.trans hQ'sub hQR)
      have hSnotP' : S ∉ P' := by
        intro hSP'
        exact (Finset.mem_erase.mp (hP'Q' hSP')).1 rfl
      have hSdisjQ' : ∀ W ∈ Q', Disjoint S W := by
        intro W hWQ'
        have hWQ : W ∈ Q := hQ'sub hWQ'
        have hWneS : W ≠ S := (Finset.mem_erase.mp hWQ').1
        exact hdisj_of_not_adj S hSR W (hQR hWQ) hWneS.symm (hnbr W hWQ)
      have henotF' : e ∉ F' := by
        intro heF'
        obtain ⟨W, hWQ', heW⟩ := Finset.mem_biUnion.mp (hF'Q' heF')
        exact Finset.disjoint_left.mp (hSdisjQ' W hWQ') heS heW
      refine ⟨insert S P', insert e F', ?_, ?_, ?_, ?_, ?_⟩
      · intro W hW
        rw [Finset.mem_insert] at hW
        rcases hW with rfl | hW
        · exact hSQ
        · exact hQ'sub (hP'Q' hW)
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_biUnion.mpr ⟨S, hSQ, heS⟩
        · obtain ⟨W, hWQ', hxW⟩ := Finset.mem_biUnion.mp (hF'Q' hx)
          exact Finset.mem_biUnion.mpr ⟨W, hQ'sub hWQ', hxW⟩
      · rw [Finset.card_insert_of_notMem hSnotP', Finset.card_insert_of_notMem henotF', hcard']
      · intro A hA B hB hneAB
        rw [Finset.mem_insert] at hA hB
        rcases hA with rfl | hA
        · rcases hB with rfl | hB
          · exact (hneAB rfl).elim
          · exact hSdisjQ' B (hP'Q' hB)
        · rcases hB with rfl | hB
          · exact (hSdisjQ' A (hP'Q' hA)).symm
          · exact hdisj' A hA B hB hneAB
      · intro W hWQ
        by_cases hWS : W = S
        · subst hWS
          exact ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_insert_self e F'⟩⟩
        · have hWQ' : W ∈ Q' := Finset.mem_erase.mpr ⟨hWS, hWQ⟩
          obtain ⟨x, hx⟩ := hhit' W hWQ'
          obtain ⟨hxW, hxF'⟩ := Finset.mem_inter.mp hx
          exact ⟨x, Finset.mem_inter.mpr ⟨hxW, Finset.mem_insert_of_mem hxF'⟩⟩
