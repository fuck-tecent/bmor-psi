import Mathlib

open Finset in
private lemma DeCaen_deg_le {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3)
    (e : Finset (Fin N)) (he : e ∈ F) (p : Finset (Fin N)) (hp : p ∈ e.powersetCard 2) :
    (F.filter (fun f => p ⊆ f)).card ≤
      1 + ((univ.filter (fun x => x ∉ e)).filter (fun x => insert x p ∈ F)).card := by
  classical
  rw [mem_powersetCard] at hp
  obtain ⟨hpe, hpc⟩ := hp
  have hsub : F.filter (fun f => p ⊆ f) ⊆ insert e
      (((univ.filter (fun x => x ∉ e)).filter (fun x => insert x p ∈ F)).image
        (fun x => insert x p)) := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨hfF, hpf⟩ := hf
    by_cases hfe : f = e
    · simp [hfe]
    · rw [mem_insert]; right
      have hc : (f \ p).card = 1 := by
        rw [card_sdiff_of_subset hpf, hF f hfF, hpc]
      obtain ⟨x, hx⟩ := card_eq_one.mp hc
      have hfx : f = insert x p := by
        rw [← sdiff_union_of_subset hpf, hx]; rfl
      rw [mem_image]
      refine ⟨x, ?_, hfx.symm⟩
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, ?_⟩, hfx ▸ hfF⟩
      intro hxe
      apply hfe
      apply eq_of_subset_of_card_le
      · rw [hfx]; exact insert_subset hxe hpe
      · rw [hF f hfF, hF e he]
  have h1 := card_le_card hsub
  have h2 := card_insert_le e (((univ.filter (fun x => x ∉ e)).filter (fun x => insert x p ∈ F)).image
        (fun x => insert x p))
  have h3 := card_image_le (s := (univ.filter (fun x => x ∉ e)).filter (fun x => insert x p ∈ F))
    (f := fun x => insert x p)
  omega

open Finset in
private lemma DeCaen_x_le {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3)
    (e : Finset (Fin N)) (he : e ∈ F) (x : Fin N) :
    ((e.powersetCard 2).filter (fun p => insert x p ∈ F)).card ≤
      2 + if (insert x e).powersetCard 3 ⊆ F then 1 else 0 := by
  classical
  have h3 : (e.powersetCard 2).card = 3 := by rw [card_powersetCard, hF e he]; rfl
  have hle := card_le_card (filter_subset (fun p => insert x p ∈ F) (e.powersetCard 2))
  split_ifs with hK
  · omega
  · by_contra hcon
    apply hK
    have heq : (e.powersetCard 2).filter (fun p => insert x p ∈ F) = e.powersetCard 2 :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro t ht
    rw [mem_powersetCard] at ht
    obtain ⟨hts, htc⟩ := ht
    by_cases hxt : x ∈ t
    · have hm : t.erase x ∈ e.powersetCard 2 := by
        rw [mem_powersetCard]
        refine ⟨?_, by rw [card_erase_of_mem hxt, htc]⟩
        intro y hy
        rw [mem_erase] at hy
        have h := hts hy.2
        rw [mem_insert] at h
        rcases h with h | h
        · exact absurd h hy.1
        · exact h
      rw [← heq, mem_filter] at hm
      have h2 := hm.2
      rw [insert_erase hxt] at h2
      exact h2
    · have hte : t ⊆ e := fun y hy => by
        have h := hts hy
        rw [mem_insert] at h
        rcases h with h | h
        · exact absurd (h ▸ hy) hxt
        · exact h
      have hteq : t = e := eq_of_subset_of_card_le hte (by rw [hF e he, htc])
      rw [hteq]; exact he

open Finset in
private lemma DeCaen_edge_le {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3)
    (e : Finset (Fin N)) (he : e ∈ F) :
    ∑ p ∈ e.powersetCard 2, (F.filter (fun f => p ⊆ f)).card ≤
      3 + 2 * (N - 3) +
        ((univ.filter (fun x => x ∉ e)).filter (fun x => (insert x e).powersetCard 3 ⊆ F)).card := by
  classical
  have h3 : (e.powersetCard 2).card = 3 := by rw [card_powersetCard, hF e he]; rfl
  have hA : (univ.filter (fun x : Fin N => x ∉ e)).card = N - 3 := by
    have : univ.filter (fun x : Fin N => x ∉ e) = eᶜ := by ext; simp
    rw [this, card_compl, hF e he, Fintype.card_fin]
  calc ∑ p ∈ e.powersetCard 2, (F.filter (fun f => p ⊆ f)).card
      ≤ ∑ p ∈ e.powersetCard 2,
          (1 + ((univ.filter (fun x => x ∉ e)).filter (fun x => insert x p ∈ F)).card) :=
        sum_le_sum (fun p hp => DeCaen_deg_le F hF e he p hp)
    _ = 3 + ∑ p ∈ e.powersetCard 2, ∑ x ∈ univ.filter (fun x => x ∉ e),
          (if insert x p ∈ F then 1 else 0) := by
        rw [sum_add_distrib, sum_const, h3]
        simp only [card_filter, smul_eq_mul, mul_one]
    _ = 3 + ∑ x ∈ univ.filter (fun x => x ∉ e),
          ((e.powersetCard 2).filter (fun p => insert x p ∈ F)).card := by
        rw [sum_comm]
        simp only [card_filter]
    _ ≤ 3 + ∑ x ∈ univ.filter (fun x => x ∉ e),
          (2 + if (insert x e).powersetCard 3 ⊆ F then 1 else 0) :=
        Nat.add_le_add_left (sum_le_sum (fun x _ => DeCaen_x_le F hF e he x)) 3
    _ = _ := by
        rw [sum_add_distrib, sum_const, hA, card_filter _ (univ.filter (fun x => x ∉ e))]
        simp only [smul_eq_mul]
        ring

open Finset in
private lemma DeCaen_k4 {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3) :
    ∑ e ∈ F, ((univ.filter (fun x => x ∉ e)).filter
        (fun x => (insert x e).powersetCard 3 ⊆ F)).card ≤
      4 * (((univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card := by
  classical
  set K := ((univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F) with hKdef
  have hbip := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := K)
    (fun e S => e ⊆ S)
  simp only [bipartiteAbove, bipartiteBelow] at hbip
  calc _ ≤ ∑ e ∈ F, (K.filter (fun S => e ⊆ S)).card := by
        apply sum_le_sum
        intro e he
        apply card_le_card_of_injOn (fun x => insert x e)
        · intro x hx
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
          simp only [coe_filter, Set.mem_ofPred_eq, hKdef, mem_filter, mem_powersetCard]
          refine ⟨⟨⟨subset_univ _, ?_⟩, hx.2⟩, subset_insert _ _⟩
          rw [card_insert_of_notMem hx.1, hF e he]
        · intro x hx y hy hxy
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
          have hmem : x ∈ insert y e := by
            have : x ∈ insert x e := mem_insert_self _ _
            simpa [hxy] using this
          rw [mem_insert] at hmem
          rcases hmem with h | h
          · exact h
          · exact absurd h hx.1
    _ = ∑ S ∈ K, (F.filter (fun e => e ⊆ S)).card := hbip
    _ ≤ ∑ S ∈ K, 4 := by
        apply sum_le_sum
        intro S hS
        rw [hKdef, mem_filter, mem_powersetCard] at hS
        have hsub : F.filter (fun e => e ⊆ S) ⊆ S.powersetCard 3 := by
          intro e he
          rw [mem_filter] at he
          rw [mem_powersetCard]
          exact ⟨he.2, hF e he.1⟩
        have := card_le_card hsub
        rw [card_powersetCard, hS.1.2] at this
        exact this
    _ = 4 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]

open Finset in
private lemma DeCaen_main {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3) :
    18 * F.card ^ 2 ≤ N * (N - 1) * ((2 * N - 3) * F.card + 4 *
      (((univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card) := by
  classical
  rcases F.eq_empty_or_nonempty with hFe | ⟨e0, he0⟩
  · subst hFe; simp
  have hN : 3 ≤ N := by
    have := card_le_univ e0
    rw [hF e0 he0, Fintype.card_fin] at this
    exact this
  set k4 := (((univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card
  set P := (univ : Finset (Fin N)).powersetCard 2 with hP
  have hPf : ∀ e : Finset (Fin N), P.filter (fun p => p ⊆ e) = e.powersetCard 2 := by
    intro e; ext p
    simp only [hP, mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have hbip := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := F)
    (fun p e => p ⊆ e)
  simp only [bipartiteAbove, bipartiteBelow] at hbip
  have h1 : ∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card = 3 * F.card := by
    rw [hbip, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro e he
    rw [hPf e, card_powersetCard, hF e he]; rfl
  have h2 : ∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card ^ 2 =
      ∑ e ∈ F, ∑ p ∈ e.powersetCard 2, (F.filter (fun f => p ⊆ f)).card := by
    have : ∀ p ∈ P, (F.filter (fun f => p ⊆ f)).card ^ 2 =
        ∑ _e ∈ F.filter (fun f => p ⊆ f), (F.filter (fun f => p ⊆ f)).card := by
      intro p _
      rw [sum_const, smul_eq_mul, sq]
    rw [sum_congr rfl this]
    rw [sum_comm' (s' := fun e => P.filter (fun p => p ⊆ e)) (t' := F)]
    · apply sum_congr rfl
      intro e _
      rw [hPf e]
    · intro p e
      simp only [mem_filter]
      tauto
  have hS : ∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card ^ 2 ≤
      (2 * N - 3) * F.card + 4 * k4 := by
    rw [h2]
    calc _ ≤ ∑ e ∈ F, (3 + 2 * (N - 3) + ((univ.filter (fun x => x ∉ e)).filter
              (fun x => (insert x e).powersetCard 3 ⊆ F)).card) :=
          sum_le_sum (fun e he => DeCaen_edge_le F hF e he)
      _ = F.card * (3 + 2 * (N - 3)) + ∑ e ∈ F, ((univ.filter (fun x => x ∉ e)).filter
              (fun x => (insert x e).powersetCard 3 ⊆ F)).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ ≤ F.card * (3 + 2 * (N - 3)) + 4 * k4 := Nat.add_le_add_left (DeCaen_k4 F hF) _
      _ = _ := by
          have : 3 + 2 * (N - 3) = 2 * N - 3 := by omega
          rw [this, mul_comm]
  have hCS : (∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card) ^ 2 ≤
      P.card * ∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [h1] at hCS
  have hC : N * (N - 1) = 2 * P.card := by
    rw [hP, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_two_right,
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self N)]
  rw [hC]
  calc 18 * F.card ^ 2 = 2 * (3 * F.card) ^ 2 := by ring
    _ ≤ 2 * (P.card * ∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card ^ 2) :=
        Nat.mul_le_mul_left _ hCS
    _ = 2 * P.card * ∑ p ∈ P, (F.filter (fun f => p ⊆ f)).card ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hS

theorem Conjectures.TuranHypergraphs.DeCaenCliqueLowerBound : (by
  classical
  exact ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ e ∈ F, e.card = 3) →
    let k4 : ℕ := (((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card
    18 * F.card ^ 2 ≤ N * (N - 1) * ((2 * N - 3) * F.card + 4 * k4) ∧
    ((∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      18 * F.card ≤ N * (N - 1) * (2 * N - 3))) := by
  classical
  intro N F hF k4
  have hmain := DeCaen_main F hF
  refine ⟨by convert hmain using 5, ?_⟩
  intro hfree
  have hk : (((Finset.univ : Finset (Fin N)).powersetCard 4).filter
      (fun S => S.powersetCard 3 ⊆ F)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exact hfree S hS.2
  rw [hk, Finset.card_empty, mul_zero, add_zero] at hmain
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]; simp
  · apply Nat.le_of_mul_le_mul_right _ hpos
    calc 18 * F.card * F.card = 18 * F.card ^ 2 := by ring
      _ ≤ _ := hmain
      _ = _ := by ring

