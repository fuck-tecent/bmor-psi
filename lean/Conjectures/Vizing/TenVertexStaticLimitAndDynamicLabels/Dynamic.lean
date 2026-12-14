import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Mask

namespace VizingTen

private def received (X : Finset V) : Finset Λ := Finset.univ.filter fun i => recv X (T i)

private abbrev overBudget (X : Finset V) : Prop := X.card < (received X).card

private def pair : Finset Λ := {2,3}

private def bundle : Finset Λ × Finset Λ := (pair,pair)

private def singles (X : Finset V) : Finset Λ := if overBudget X then received X \ pair else received X

private def bundles (X : Finset V) : Finset (Finset Λ × Finset Λ) := if overBudget X then {bundle} else ∅

private theorem received_iff {X : Finset V} {i : Λ} : i ∈ received X ↔ recv X (T i) := by
  simp only [received, Finset.mem_filter, Finset.mem_univ, true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem over_check : ∀ t : Fin 1024, let X := finsetOf t; overBudget X →
    (received X).card = X.card + 1 ∧ 2 ∈ received X ∧ 3 ∈ received X ∧
      ¬ hit X (T 2) ∧ ¬ hit X (T 3) ∧ (¬ covered X 2 ∨ ¬ covered X 3 ∨ ¬ covered X 4) := by
  decide +kernel

private theorem over_facts (X : Finset V) (hx : overBudget X) :
    (received X).card = X.card + 1 ∧ pair ⊆ received X ∧
      (∀ i ∈ pair, ¬ hit X (T i)) ∧ ∃ t ∈ ({2,3,4} : Finset V), ¬ covered X t := by
  obtain ⟨m,rfl⟩ := finsetOf_surjective X
  obtain ⟨hc,h2,h3,hh2,hh3,hu⟩ := over_check m hx
  refine ⟨hc,?_,?_,?_⟩
  · intro i hi
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h2
    · exact h3
  · intro i hi
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hh2
    · exact hh3
  · rcases hu with h | h | h
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩

private theorem recv_two {Y : Finset V} {t : V} (ht : t ∈ ({2,3,4} : Finset V)) (hy : t ∈ Y) :
    recv Y (T 2) := by
  apply Or.inr
  have hT : T 2 = ({8} : Finset V) := rfl
  rw [hT]
  intro v hv
  have hve : v = 8 := Finset.mem_singleton.mp hv
  subst v
  have hadj : ∀ t : V, t ∈ ({2,3,4} : Finset V) → adj t 8 := by decide +kernel
  exact ⟨t,hy,Or.inr (hadj t ht)⟩

private theorem agree_bundle : agrees bundle.1 bundle.2 bundle.1 bundle.2 := by
  have hne : (2 : Λ) ≠ 3 := by decide
  have h2 : (2 : Λ) ∈ pair := by decide
  have h3 : (3 : Λ) ∈ pair := by decide
  change agrees pair pair pair pair
  refine ⟨⟨2,h2,h2,3,h3,h3,hne⟩,?_,?_⟩
  · intro j _
    by_cases hj : j = 2
    · exact ⟨3,h3,h3,hj ▸ hne.symm⟩
    · exact ⟨2,h2,h2,Ne.symm hj⟩
  · intro i _
    by_cases hi : i = 2
    · exact ⟨3,h3,h3,hi ▸ hne⟩
    · exact ⟨2,h2,h2,hi⟩

theorem dynamic : ∃ (S : Finset V → Finset Λ) (B : Finset V → Finset (Finset Λ × Finset Λ)),
    valid T 1 S B (fun _ => ∅) := by
  refine ⟨singles,bundles,?_⟩
  intro X
  by_cases hx : overBudget X
  · obtain ⟨hc,hpair,hhit,t,ht,hcov⟩ := over_facts X hx
    have hs : singles X = received X \ pair := ite_eq_left hx
    have hb : bundles X = {bundle} := ite_eq_left hx
    rw [hs,hb]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      refine ⟨⟨2,by decide⟩, Finset.Subset.rfl, by decide, Finset.disjoint_sdiff, ?_⟩
      intro a ha hne
      exact (hne (Finset.mem_singleton.mp ha)).elim
    · intro e he
      exact (Finset.notMem_empty e he).elim
    · rw [one_mul, fee, Finset.sum_singleton, Finset.card_sdiff_of_subset hpair, hc]
      have hcard : pair.card = 2 := by decide
      have hsize := Finset.card_le_card hpair
      rw [hcard, hc] at hsize
      change X.card + 1 - pair.card + (pair.card - 1) ≤ X.card
      rw [hcard]
      omega
    · intro i hi
      by_cases hp : i ∈ pair
      · exact Or.inr (Or.inl ⟨bundle,Finset.mem_singleton_self _,hp⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨received_iff.mpr hi,hp⟩)
    · intro i hi
      exact Or.inl (Finset.mem_sdiff.mpr ⟨received_iff.mpr (Or.inl hi), fun hp => hhit i hp hi⟩)
    · intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      refine ⟨t,hcov,?_⟩
      intro Y hy
      by_cases hY : overBudget Y
      · exact Or.inr ⟨bundle, by simp only [bundles,ite_eq_left hY,Finset.mem_singleton],agree_bundle⟩
      · refine Or.inl ⟨2,by decide,?_⟩
        rw [singles,ite_eq_right hY,received_iff]
        exact recv_two ht hy
    · intro e he
      exact (Finset.notMem_empty e he).elim
    · intro b _
      refine ⟨fun _ => 0, ?_⟩
      intro Y e he
      exact (Finset.notMem_empty e he).elim
  · have hs : singles X = received X := ite_eq_right hx
    have hb : bundles X = ∅ := ite_eq_right hx
    rw [hs,hb]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro b hb
      exact (Finset.notMem_empty b hb).elim
    · intro e he
      exact (Finset.notMem_empty e he).elim
    · simpa only [fee, Finset.sum_empty, add_zero, one_mul] using le_of_not_gt hx
    · intro i hi
      exact Or.inl (received_iff.mpr hi)
    · intro i hi
      exact Or.inl (received_iff.mpr (Or.inl hi))
    · intro b hb
      exact (Finset.notMem_empty b hb).elim
    · intro e he
      exact (Finset.notMem_empty e he).elim
    · intro b hb
      exact (Finset.notMem_empty b hb).elim

end VizingTen
