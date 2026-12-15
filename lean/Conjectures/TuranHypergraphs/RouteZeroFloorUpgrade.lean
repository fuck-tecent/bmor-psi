import Mathlib
import Conjectures.TuranHypergraphs.ComplementDuality
import Conjectures.TuranHypergraphs.CriticalSizeFloor
import Conjectures.TuranHypergraphs.PrivateStructureSplit

private lemma kns_count (N m : ℕ) (hm : 3 ≤ m) (e : Finset (Fin N)) (he : e.card = 3) :
    (((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun M => e ⊆ M)).card
      = (N - 3).choose (m - 3) := by
  classical
  have h0 : (N - 3).choose (m - 3) = (Finset.powersetCard (m - 3) eᶜ).card := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, he]
  rw [h0]
  apply Finset.card_nbij' (fun M => M \ e) (fun T => T ∪ e)
  · intro M hM
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.mem_coe] at hM ⊢
    obtain ⟨⟨-, hc⟩, heM⟩ := hM
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx
      simp [hx.2]
    · rw [Finset.card_sdiff_of_subset heM, hc, he]
  · intro T hT
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.mem_coe] at hT ⊢
    obtain ⟨hTe, hc⟩ := hT
    have hd : Disjoint T e := by
      rw [Finset.disjoint_left]
      intro x hx
      have := hTe hx
      simpa using this
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd, hc, he]
    omega
  · intro M hM
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hM
    exact Finset.sdiff_union_of_subset hM.2
  · intro T hT
    simp only [Finset.mem_powersetCard, Finset.mem_coe] at hT
    have hd : Disjoint T e := by
      rw [Finset.disjoint_left]
      intro x hx
      have := hT.1 hx
      simpa using this
    exact Finset.union_sdiff_cancel_right hd

private lemma kns_local (t m N B : ℕ)
    (hG : ∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
        (∀ S : Finset (Fin m), S.card = t → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ B)
    (F : Finset (Finset (Fin N))) (hF3 : ∀ e ∈ F, e.card = 3)
    (hFt : ∀ S : Finset (Fin N), S.card = t → ¬ S.powersetCard 3 ⊆ F)
    (M : Finset (Fin N)) (hM : M.card = m) :
    (F.filter (fun e => e ⊆ M)).card ≤ B := by
  classical
  set f : Fin m ↪ Fin N := (M.orderEmbOfFin hM).toEmbedding with hf
  have hfM : (Finset.univ : Finset (Fin m)).map f = M := Finset.map_orderEmbOfFin_univ M hM
  set G : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard 3).filter (fun e => e.map f ∈ F) with hGdef
  have h1 : G.card ≤ B := by
    apply hG
    · intro e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    · intro S hS hsub
      apply hFt (S.map f) (by rw [Finset.card_map, hS])
      intro e he
      rw [Finset.powersetCard_map, Finset.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact (Finset.mem_filter.mp (hsub he')).2
  refine le_trans ?_ h1
  rw [← Finset.card_map (Finset.mapEmbedding f).toEmbedding]
  apply Finset.card_le_card
  intro e he
  obtain ⟨heF, heM⟩ := Finset.mem_filter.mp he
  have : e ∈ Finset.powersetCard 3 ((Finset.univ : Finset (Fin m)).map f) := by
    rw [hfM]; exact Finset.mem_powersetCard.mpr ⟨heM, hF3 e heF⟩
  rw [Finset.powersetCard_map, Finset.mem_map] at this
  obtain ⟨e', he', rfl⟩ := this
  refine Finset.mem_map.mpr ⟨e', Finset.mem_filter.mpr ⟨he', ?_⟩, rfl⟩
  exact heF

private theorem Conjectures.TuranHypergraphs.KnsAveragingMonotonicity : (by
  classical
  exact
    (∀ (t m N B : ℕ), 3 ≤ m → m ≤ N →
      (∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
        (∀ S : Finset (Fin m), S.card = t → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ B) →
      ∀ F : Finset (Finset (Fin N)), (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = t → ¬ S.powersetCard 3 ⊆ F) →
        m.choose 3 * F.card ≤ N.choose 3 * B) ∧
    (∀ (N B : ℕ),
      ((∀ F : Finset (Finset (Fin N)), (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ B) ↔
       (∀ C : Finset (Finset (Fin N)), C ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 →
        (∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 4, ∃ e ∈ C, e ⊆ S) →
        N.choose 3 ≤ C.card + B)))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro t m N B hm hmN hG F hF3 hFt
    set P := (Finset.univ : Finset (Fin N)).powersetCard m with hP
    have hsum : ∑ M ∈ P, (F.filter (fun e => e ⊆ M)).card ≤ N.choose m * B := by
      have : ∑ M ∈ P, (F.filter (fun e => e ⊆ M)).card ≤ ∑ _M ∈ P, B := by
        apply Finset.sum_le_sum
        intro M hM
        exact kns_local t m N B hG F hF3 hFt M (Finset.mem_powersetCard.mp hM).2
      simpa [hP, Finset.card_powersetCard] using this
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := F) (t := P) (fun e M => e ⊆ M)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
    have hc : ∑ e ∈ F, (P.filter (fun M => e ⊆ M)).card = F.card * (N - 3).choose (m - 3) := by
      rw [Finset.sum_congr rfl (fun e he => kns_count N m hm e (hF3 e he))]
      simp
    rw [hc] at hdc
    rw [← hdc] at hsum
    have hid : N.choose m * m.choose 3 = N.choose 3 * (N - 3).choose (m - 3) :=
      Nat.choose_mul hm
    have hpos : 0 < (N - 3).choose (m - 3) := Nat.choose_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc m.choose 3 * F.card * (N - 3).choose (m - 3)
        = m.choose 3 * (F.card * (N - 3).choose (m - 3)) := by ring
      _ ≤ m.choose 3 * (N.choose m * B) := Nat.mul_le_mul_left _ hsum
      _ = N.choose m * m.choose 3 * B := by ring
      _ = N.choose 3 * B * (N - 3).choose (m - 3) := by rw [hid]; ring
  · intro N B
    have hU : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
      simp [Finset.card_powersetCard]
    constructor
    · intro h C hC hcov
      have h1 : ((Finset.univ : Finset (Fin N)).powersetCard 3 \ C).card ≤ B := by
        apply h
        · intro e he
          exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
        · intro S hS hsub
          obtain ⟨e, heC, heS⟩ := hcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)
          have he3 := (Finset.mem_powersetCard.mp (hC heC)).2
          have := hsub (Finset.mem_powersetCard.mpr ⟨heS, he3⟩)
          exact (Finset.mem_sdiff.mp this).2 heC
      have h2 := Finset.card_sdiff_add_card_eq_card hC
      omega
    · intro h F hF3 hFt
      have hFU : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := by
        intro e he
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
      have h1 := h ((Finset.univ : Finset (Fin N)).powersetCard 3 \ F) Finset.sdiff_subset (by
        intro S hS
        have hS4 := (Finset.mem_powersetCard.mp hS).2
        have := hFt S hS4
        rw [Finset.not_subset] at this
        obtain ⟨e, heS, heF⟩ := this
        have he := Finset.mem_powersetCard.mp heS
        exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he.2⟩, heF⟩, he.1⟩)
      have h2 := Finset.card_sdiff_add_card_eq_card hFU
      omega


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

private theorem Conjectures.TuranHypergraphs.DeCaenCliqueLowerBound : (by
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



private theorem FiveSeven_tri (a b c : Finset (Fin 7)) (ha : a.card = 3) (hb : b.card = 3)
    (hc : c.card = 3) (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c) : False := by
  have h1 : (a ∪ b ∪ c).card = 9 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
      Finset.card_union_of_disjoint hab]; omega
  have h2 := Finset.card_le_univ (a ∪ b ∪ c)
  simp only [Fintype.card_fin] at h2; omega

private theorem FiveSeven_star (a b c d : Finset (Fin 7)) (ha : a.card = 3) (hb : b.card = 3)
    (hc : c.card = 3) (hd : d.card = 3) (hab : Disjoint a b) (hac : Disjoint a c)
    (had : Disjoint a d) :
    ∃ x y : Fin 7, (x ∈ a ∨ y ∈ a) ∧ (x ∈ b ∨ y ∈ b) ∧ (x ∈ c ∨ y ∈ c) ∧ (x ∈ d ∨ y ∈ d) := by
  obtain ⟨y, hy⟩ : a.Nonempty := Finset.card_pos.mp (by omega)
  have hac4 : aᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, ha]
  have key : ∀ e : Finset (Fin 7), e.card = 3 → Disjoint a e → (aᶜ \ e).card = 1 := by
    intro e he hae
    have hsub : e ⊆ aᶜ := by
      intro x hx; simp only [Finset.mem_compl]; exact fun h => Finset.disjoint_left.mp hae h hx
    rw [Finset.card_sdiff_of_subset hsub, hac4, he]
  have hlt : ((aᶜ \ b) ∪ (aᶜ \ c) ∪ (aᶜ \ d)).card < aᶜ.card := by
    have h1 := Finset.card_union_le ((aᶜ \ b) ∪ (aᶜ \ c)) (aᶜ \ d)
    have h2 := Finset.card_union_le (aᶜ \ b) (aᶜ \ c)
    rw [key b hb hab, key c hc hac] at h2
    rw [key d hd had] at h1
    omega
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hx'
  exact ⟨x, y, Or.inr hy, Or.inl (hx'.1.1 hx), Or.inl (hx'.1.2 hx), Or.inl (hx'.2 hx)⟩

private theorem FiveSeven_four (e1 e2 e3 e4 : Finset (Fin 7)) (h1 : e1.card = 3)
    (h2 : e2.card = 3) (h3 : e3.card = 3) (h4 : e4.card = 3) :
    ∃ x y : Fin 7, (x ∈ e1 ∨ y ∈ e1) ∧ (x ∈ e2 ∨ y ∈ e2) ∧ (x ∈ e3 ∨ y ∈ e3) ∧
      (x ∈ e4 ∨ y ∈ e4) := by
  by_cases p1 : ¬Disjoint e1 e2 ∧ ¬Disjoint e3 e4
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp p1.1
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp p1.2
    exact ⟨x, y, Or.inl hx1, Or.inl hx2, Or.inr hy1, Or.inr hy2⟩
  by_cases p2 : ¬Disjoint e1 e3 ∧ ¬Disjoint e2 e4
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp p2.1
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp p2.2
    exact ⟨x, y, Or.inl hx1, Or.inr hy1, Or.inl hx2, Or.inr hy2⟩
  by_cases p3 : ¬Disjoint e1 e4 ∧ ¬Disjoint e2 e3
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp p3.1
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp p3.2
    exact ⟨x, y, Or.inl hx1, Or.inr hy1, Or.inr hy2, Or.inl hx2⟩
  rcases (by tauto : Disjoint e1 e2 ∨ Disjoint e3 e4) with d12 | d34 <;>
  rcases (by tauto : Disjoint e1 e3 ∨ Disjoint e2 e4) with d13 | d24 <;>
  rcases (by tauto : Disjoint e1 e4 ∨ Disjoint e2 e3) with d14 | d23
  · exact FiveSeven_star e1 e2 e3 e4 h1 h2 h3 h4 d12 d13 d14
  · exact (FiveSeven_tri e1 e2 e3 h1 h2 h3 d12 d13 d23).elim
  · exact (FiveSeven_tri e1 e2 e4 h1 h2 h4 d12 d14 d24).elim
  · obtain ⟨x, y, a2, a1, a3, a4⟩ := FiveSeven_star e2 e1 e3 e4 h2 h1 h3 h4 d12.symm d23 d24
    exact ⟨x, y, a1, a2, a3, a4⟩
  · exact (FiveSeven_tri e1 e3 e4 h1 h3 h4 d13 d14 d34).elim
  · obtain ⟨x, y, a3, a1, a2, a4⟩ :=
      FiveSeven_star e3 e1 e2 e4 h3 h1 h2 h4 d13.symm d23.symm d34
    exact ⟨x, y, a1, a2, a3, a4⟩
  · obtain ⟨x, y, a4, a1, a2, a3⟩ :=
      FiveSeven_star e4 e1 e2 e3 h4 h1 h2 h3 d14.symm d24.symm d34.symm
    exact ⟨x, y, a1, a2, a3, a4⟩
  · exact (FiveSeven_tri e2 e3 e4 h2 h3 h4 d23 d24 d34).elim

private theorem FiveSeven_hit (C : Finset (Finset (Fin 7)))
    (hC : C ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 3) (hcard : C.card ≤ 4) :
    ∃ x y : Fin 7, ∀ e ∈ C, x ∈ e ∨ y ∈ e := by
  obtain ⟨U, hCU, hUT, hU⟩ := Finset.exists_subsuperset_card_eq hC hcard
    (by rw [Finset.card_powersetCard]; simp; decide)
  obtain ⟨e1, he1⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : (U.erase e1).card = 3 := by rw [Finset.card_erase_of_mem he1, hU]
  obtain ⟨e2, e3, e4, -, -, -, hE⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ e ∈ U, e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
    intro e he
    by_cases h : e = e1
    · exact Or.inl h
    · have : e ∈ U.erase e1 := Finset.mem_erase.mpr ⟨h, he⟩
      rw [hE] at this
      simpa using Or.inr this
  have hc : ∀ e ∈ U, e.card = 3 := fun e he => (Finset.mem_powersetCard.mp (hUT he)).2
  have m2 : e2 ∈ U := Finset.mem_of_mem_erase (by rw [hE]; simp)
  have m3 : e3 ∈ U := Finset.mem_of_mem_erase (by rw [hE]; simp)
  have m4 : e4 ∈ U := Finset.mem_of_mem_erase (by rw [hE]; simp)
  obtain ⟨x, y, a1, a2, a3, a4⟩ :=
    FiveSeven_four e1 e2 e3 e4 (hc _ he1) (hc _ m2) (hc _ m3) (hc _ m4)
  refine ⟨x, y, fun e he => ?_⟩
  rcases hmem e (hCU he) with rfl | rfl | rfl | rfl <;> assumption

private theorem Conjectures.TuranHypergraphs.FiveCliqueOrderSevenExact : (by
  classical
  exact
    (∀ C : Finset (Finset (Fin 5)),
      C ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      1 ≤ C.card) ∧
    (∀ C : Finset (Finset (Fin 6)),
      C ⊆ (Finset.univ : Finset (Fin 6)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      2 ≤ C.card ∧ (C.card = 2 → ∀ e1 ∈ C, ∀ e2 ∈ C, e1 ≠ e2 → Disjoint e1 e2)) ∧
    (∀ C : Finset (Finset (Fin 7)),
      C ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 7)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      5 ≤ C.card)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro C _ hcov
    obtain ⟨e, he, -⟩ := hcov Finset.univ (Finset.mem_powersetCard.mpr ⟨subset_rfl, by simp⟩)
    exact Finset.card_pos.mpr ⟨e, he⟩
  · intro C hC hcov
    have key : ∀ v : Fin 6, ∃ e ∈ C, v ∉ e := by
      intro v
      obtain ⟨e, he, hsub⟩ := hcov (Finset.univ.erase v)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
      exact ⟨e, he, fun h => Finset.notMem_erase v _ (hsub h)⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h1 : C.card ≤ 1 := by omega
      rw [Finset.card_le_one] at h1
      obtain ⟨e0, he0, -⟩ := key 0
      obtain ⟨v, hv⟩ : e0.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hC he0)).2]; omega)
      obtain ⟨e, he, hve⟩ := key v
      exact hve (h1 e he e0 he0 ▸ hv)
    · intro h2 e1 he1 e2 he2 hne
      by_contra hnd
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨e, he, hve⟩ := key v
      have n1 : e1 ≠ e := fun h => hve (h ▸ hv1)
      have n2 : e2 ≠ e := fun h => hve (h ▸ hv2)
      have h3 : ({e1, e2, e} : Finset (Finset (Fin 6))).card = 3 :=
        Finset.card_eq_three.mpr ⟨e1, e2, e, hne, n1, n2, rfl⟩
      have hsub : ({e1, e2, e} : Finset (Finset (Fin 6))) ⊆ C := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      omega
  · intro C hC hcov
    by_contra hlt
    obtain ⟨x, y, hxy⟩ := FiveSeven_hit C hC (by omega)
    have hT : 5 ≤ (Finset.univ \ ({x, y} : Finset (Fin 7))).card := by
      have h1 : ({x, y} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, y} : Finset (Fin 7)))
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hT
    obtain ⟨e, he, heS⟩ := hcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩)
    rcases hxy e he with h | h
    · have := hS (heS h); simp at this
    · have := hS (heS h); simp at this









private theorem FiveEight_compl_free (n B : ℕ)
    (h : ∀ C : Finset (Finset (Fin n)), C ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∃ e ∈ C, e ⊆ S) → B ≤ C.card)
    (G : Finset (Finset (Fin n))) (hG : ∀ e ∈ G, e.card = 3)
    (hfree : ∀ S : Finset (Fin n), S.card = 5 → ¬ S.powersetCard 3 ⊆ G) :
    G.card + B ≤ n.choose 3 := by
  classical
  have hsub : G ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hG e he⟩
  have hc := h ((Finset.univ : Finset (Fin n)).powersetCard 3 \ G) Finset.sdiff_subset (by
    intro S hS
    have hS5 := (Finset.mem_powersetCard.mp hS).2
    have h1 := hfree S hS5
    rw [Finset.not_subset] at h1
    obtain ⟨f, hf, hfG⟩ := h1
    have hf' := Finset.mem_powersetCard.mp hf
    exact ⟨f, Finset.mem_sdiff.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf'.2⟩, hfG⟩, hf'.1⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem FiveEight_compl_cover (n B : ℕ)
    (h : ∀ F : Finset (Finset (Fin n)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin n), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ B)
    (C : Finset (Finset (Fin n))) (hC : C ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3)
    (hcov : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∃ e ∈ C, e ⊆ S) :
    n.choose 3 ≤ C.card + B := by
  classical
  have hc := h ((Finset.univ : Finset (Fin n)).powersetCard 3 \ C) (by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2) (by
    intro S hS5 hsub
    obtain ⟨e, heC, heS⟩ := hcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS5⟩)
    have he3 := (Finset.mem_powersetCard.mp (hC heC)).2
    have := hsub (Finset.mem_powersetCard.mpr ⟨heS, he3⟩)
    exact (Finset.mem_sdiff.mp this).2 heC)
  have hcard := Finset.card_sdiff_add_card_eq_card hC
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem FiveEight_erase_eq {N : ℕ} (Q e : Finset (Fin N)) (a : Fin N)
    (hQ : Q.card = 4) (he : e ⊆ Q) (he3 : e.card = 3) (ha : a ∈ Q) (hae : a ∉ e) :
    e = Q.erase a := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hae (h ▸ hy), he hy⟩
  · rw [Finset.card_erase_of_mem ha, hQ, he3]

private theorem FiveEight_local (N : ℕ) (F K : Finset (Finset (Fin N)))
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F)
    (hK : ∀ Q, Q ∈ K ↔ Q.card = 4 ∧ Q.powersetCard 3 ⊆ F)
    (Q : Finset (Fin N)) (hQ : Q ∈ K) :
    (∑ e ∈ Q.powersetCard 3, (K.filter (fun Q' => e ⊆ Q')).card) + 4 ≤ 2 * N := by
  classical
  obtain ⟨hQ4, hQF⟩ := (hK Q).mp hQ
  have hstep : ∀ e ∈ Q.powersetCard 3, (K.filter (fun Q' => e ⊆ Q')).card ≤
      ((Finset.univ : Finset (Fin N)).filter (fun x => x ∉ e ∧ insert x e ∈ K)).card := by
    intro e he
    have he3 := (Finset.mem_powersetCard.mp he).2
    have hsub : K.filter (fun Q' => e ⊆ Q') ⊆
        ((Finset.univ : Finset (Fin N)).filter (fun x => x ∉ e ∧ insert x e ∈ K)).image
          (fun x => insert x e) := by
      intro Q' hQ'
      obtain ⟨hQ'K, heQ'⟩ := Finset.mem_filter.mp hQ'
      have hQ'4 := ((hK Q').mp hQ'K).1
      have h1 : (Q' \ e).card = 1 := by
        rw [Finset.card_sdiff_of_subset heQ', hQ'4, he3]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxm : x ∈ Q' \ e := by rw [hx]; exact Finset.mem_singleton_self x
      have hins : insert x e = Q' := by
        rw [Finset.insert_eq, ← hx]
        exact Finset.sdiff_union_of_subset heQ'
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hins⟩
      · exact (Finset.mem_sdiff.mp hxm).2
      · rw [hins]; exact hQ'K
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hswap : ∑ e ∈ Q.powersetCard 3,
      ((Finset.univ : Finset (Fin N)).filter (fun x => x ∉ e ∧ insert x e ∈ K)).card =
      ∑ x ∈ (Finset.univ : Finset (Fin N)),
        ((Q.powersetCard 3).filter (fun e => x ∉ e ∧ insert x e ∈ K)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (e : Finset (Fin N)) (x : Fin N) => x ∉ e ∧ insert x e ∈ K)
  have hx : ∀ x : Fin N,
      ((Q.powersetCard 3).filter (fun e => x ∉ e ∧ insert x e ∈ K)).card +
        (if x ∈ Q then 1 else 0) ≤ 2 := by
    intro x
    by_cases hxQ : x ∈ Q
    · simp only [hxQ, ↓reduceIte]
      have hsub : (Q.powersetCard 3).filter (fun e => x ∉ e ∧ insert x e ∈ K) ⊆ {Q.erase x} := by
        intro e he
        obtain ⟨he1, hxe, -⟩ := Finset.mem_filter.mp he
        obtain ⟨heQ, he3⟩ := Finset.mem_powersetCard.mp he1
        exact Finset.mem_singleton.mpr (FiveEight_erase_eq Q e x hQ4 heQ he3 hxQ hxe)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    · simp only [hxQ, ↓reduceIte]
      have hS5 : (insert x Q).card = 5 := by rw [Finset.card_insert_of_notMem hxQ, hQ4]
      have h1 := hfree _ hS5
      rw [Finset.not_subset] at h1
      obtain ⟨f, hf, hfF⟩ := h1
      obtain ⟨hfS, hf3⟩ := Finset.mem_powersetCard.mp hf
      have hxf : x ∈ f := by
        by_contra hxf
        apply hfF
        apply hQF
        refine Finset.mem_powersetCard.mpr ⟨?_, hf3⟩
        intro y hy
        rcases Finset.mem_insert.mp (hfS hy) with h | h
        · exact absurd (h ▸ hy) hxf
        · exact h
      have h2 : (f.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxf, hf3]
      obtain ⟨a, b, hab, hfab⟩ := Finset.card_eq_two.mp h2
      have haf : a ∈ f.erase x := by rw [hfab]; simp
      have hbf : b ∈ f.erase x := by rw [hfab]; simp
      have haQ : a ∈ Q := by
        rcases Finset.mem_insert.mp (hfS (Finset.mem_of_mem_erase haf)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase haf)
        · exact h
      have hbQ : b ∈ Q := by
        rcases Finset.mem_insert.mp (hfS (Finset.mem_of_mem_erase hbf)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hbf)
        · exact h
      have hsub : (Q.powersetCard 3).filter (fun e => x ∉ e ∧ insert x e ∈ K) ⊆
          {Q.erase a, Q.erase b} := by
        intro e he
        obtain ⟨he1, hxe, hins⟩ := Finset.mem_filter.mp he
        obtain ⟨heQ, he3⟩ := Finset.mem_powersetCard.mp he1
        have hinsF := ((hK _).mp hins).2
        have hnot : ¬ (a ∈ e ∧ b ∈ e) := by
          rintro ⟨hae, hbe⟩
          apply hfF
          apply hinsF
          refine Finset.mem_powersetCard.mpr ⟨?_, hf3⟩
          intro y hy
          by_cases hyx : y = x
          · rw [hyx]; exact Finset.mem_insert_self _ _
          · have : y ∈ f.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
            rw [hfab] at this
            rcases Finset.mem_insert.mp this with h | h
            · rw [h]; exact Finset.mem_insert_of_mem hae
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem hbe
        by_cases hae : a ∈ e
        · have hbe : b ∉ e := fun hbe => hnot ⟨hae, hbe⟩
          rw [FiveEight_erase_eq Q e b hQ4 heQ he3 hbQ hbe]
          simp
        · rw [FiveEight_erase_eq Q e a hQ4 heQ he3 haQ hae]
          simp
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
  have hite : ∑ x ∈ (Finset.univ : Finset (Fin N)), (if x ∈ Q then 1 else 0) = 4 := by
    rw [← Finset.card_filter, ← hQ4]
    congr 1
    ext y
    simp
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin N))) => hx x)
  rw [Finset.sum_add_distrib, hite] at hsum
  have h2 : ∑ x ∈ (Finset.univ : Finset (Fin N)), 2 = 2 * N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [h2] at hsum
  have := Finset.sum_le_sum hstep
  rw [hswap] at this
  omega

private theorem FiveEight_k4 (N : ℕ) (F K : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F)
    (hK : ∀ Q, Q ∈ K ↔ Q.card = 4 ∧ Q.powersetCard 3 ⊆ F) :
    8 * K.card ≤ (N - 2) * F.card := by
  classical
  have H1 : ∑ e ∈ F, (K.filter (fun Q => e ⊆ Q)).card = 4 * K.card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := K)
      (fun (e : Finset (Fin N)) (Q : Finset (Fin N)) => e ⊆ Q)
    have h' : ∑ Q ∈ K, (F.filter (fun e => e ⊆ Q)).card = 4 * K.card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro Q hQ
      obtain ⟨hQ4, hQF⟩ := (hK Q).mp hQ
      have : F.filter (fun e => e ⊆ Q) = Q.powersetCard 3 := by
        ext e
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨heF, heQ⟩; exact ⟨heQ, hF e heF⟩
        · rintro ⟨heQ, he3⟩
          exact ⟨hQF (Finset.mem_powersetCard.mpr ⟨heQ, he3⟩), heQ⟩
      rw [this, Finset.card_powersetCard, hQ4]
      rfl
    exact h.trans h'
  have H2 : ∑ e ∈ F, (K.filter (fun Q => e ⊆ Q)).card ^ 2 =
      ∑ Q ∈ K, ∑ e ∈ Q.powersetCard 3, (K.filter (fun Q' => e ⊆ Q')).card := by
    have h0 : ∀ e ∈ F, (K.filter (fun Q => e ⊆ Q)).card ^ 2 =
        ∑ _Q ∈ K.filter (fun Q => e ⊆ Q), (K.filter (fun Q' => e ⊆ Q')).card := by
      intro e _
      rw [Finset.sum_const, smul_eq_mul, sq]
    rw [Finset.sum_congr rfl h0]
    apply Finset.sum_comm'
    intro e Q
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨heF, hQK, heQ⟩; exact ⟨⟨heQ, hF e heF⟩, hQK⟩
    · rintro ⟨⟨heQ, he3⟩, hQK⟩
      exact ⟨((hK Q).mp hQK).2 (Finset.mem_powersetCard.mpr ⟨heQ, he3⟩), hQK, heQ⟩
  rcases Nat.eq_zero_or_pos K.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨Q0, hQ0⟩ := Finset.card_pos.mp hpos
  have hN4 : 4 ≤ N := by
    have := Finset.card_le_univ Q0
    rw [((hK Q0).mp hQ0).1, Fintype.card_fin] at this
    exact this
  have H3 : ∑ Q ∈ K, ∑ e ∈ Q.powersetCard 3, (K.filter (fun Q' => e ⊆ Q')).card ≤
      K.card * (2 * N - 4) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro Q hQ
    have := FiveEight_local N F K hfree hK Q hQ
    omega
  have HCS : (∑ e ∈ F, (K.filter (fun Q => e ⊆ Q)).card) ^ 2 ≤
      F.card * ∑ e ∈ F, (K.filter (fun Q => e ⊆ Q)).card ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [H1, H2] at HCS
  have h5 : K.card * (16 * K.card) ≤ K.card * (F.card * (2 * N - 4)) := by
    calc K.card * (16 * K.card) = (4 * K.card) ^ 2 := by ring
      _ ≤ F.card * (K.card * (2 * N - 4)) := HCS.trans (Nat.mul_le_mul_left _ H3)
      _ = K.card * (F.card * (2 * N - 4)) := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 hpos
  have e : F.card * (2 * N - 4) = 2 * ((N - 2) * F.card) := by
    rw [show 2 * N - 4 = 2 * (N - 2) by omega]; ring
  omega

private theorem Conjectures.TuranHypergraphs.FiveCliqueOrderEightAndDeCaen : (by
  classical
  exact
    (∀ F : Finset (Finset (Fin 8)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 8), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 48) ∧
    (∀ C : Finset (Finset (Fin 9)),
      C ⊆ (Finset.univ : Finset (Fin 9)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      12 ≤ C.card) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      let k4 : ℕ := (((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card
      8 * k4 ≤ (N - 2) * F.card ∧
      36 * F.card ≤ N * (N - 1) * (5 * N - 8))) := by
  classical
  have hkns := Conjectures.TuranHypergraphs.KnsAveragingMonotonicity
  have hseven := Conjectures.TuranHypergraphs.FiveCliqueOrderSevenExact
  have hdc := Conjectures.TuranHypergraphs.DeCaenCliqueLowerBound
  simp only [] at hkns hseven hdc
  have c7 : Nat.choose 7 3 = 35 := by decide
  have c8 : Nat.choose 8 3 = 56 := by decide
  have c9 : Nat.choose 9 3 = 84 := by decide
  have h7 : ∀ G : Finset (Finset (Fin 7)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin 7), S.card = 5 → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ 30 := by
    intro G hG hfree
    have := FiveEight_compl_free 7 5 hseven.2.2 G hG hfree
    omega
  have h8 : ∀ F : Finset (Finset (Fin 8)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 8), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 48 := by
    intro F hF hfree
    have := hkns.1 5 7 8 30 (by norm_num) (by norm_num) h7 F hF hfree
    rw [c7, c8] at this
    omega
  refine ⟨h8, ?_, ?_⟩
  · intro C hC hcov
    have h9 : ∀ F : Finset (Finset (Fin 9)), (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin 9), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 72 := by
      intro F hF hfree
      have := hkns.1 5 8 9 48 (by norm_num) (by norm_num) h8 F hF hfree
      rw [c8, c9] at this
      omega
    have := FiveEight_compl_cover 9 72 h9 C hC hcov
    omega
  · intro N F hF hfree k4
    have hk : 8 * k4 ≤ (N - 2) * F.card :=
      FiveEight_k4 N F _ hF hfree (by
        intro Q
        simp [Finset.mem_filter, Finset.mem_powersetCard])
    refine ⟨hk, ?_⟩
    have h1 : 18 * F.card ^ 2 ≤ N * (N - 1) * ((2 * N - 3) * F.card + 4 * k4) := (hdc N F hF).1
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
    have hN3 : 3 ≤ N := by
      have := Finset.card_le_univ e0
      rw [hF e0 he0, Fintype.card_fin] at this
      exact this
    have h5 : 5 * N - 8 = 2 * (2 * N - 3) + (N - 2) := by omega
    have h2 : N * (N - 1) * (2 * ((2 * N - 3) * F.card) + 8 * k4) ≤
        N * (N - 1) * (2 * ((2 * N - 3) * F.card) + (N - 2) * F.card) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : F.card * (36 * F.card) ≤ F.card * (N * (N - 1) * (5 * N - 8)) := by
      rw [h5]
      calc F.card * (36 * F.card) = 2 * (18 * F.card ^ 2) := by ring
        _ ≤ 2 * (N * (N - 1) * ((2 * N - 3) * F.card + 4 * k4)) := Nat.mul_le_mul_left _ h1
        _ = N * (N - 1) * (2 * ((2 * N - 3) * F.card) + 8 * k4) := by ring
        _ ≤ N * (N - 1) * (2 * ((2 * N - 3) * F.card) + (N - 2) * F.card) := h2
        _ = F.card * (N * (N - 1) * (2 * (2 * N - 3) + (N - 2))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hpos




theorem Conjectures.TuranHypergraphs.RouteZeroFloorUpgrade : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Back : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => H.filter (fun h => (Adj A B X h ∩ Y).Nonempty)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Tight : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Back A B H X Y).card
    let Touch : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D.Nonempty → D ≠ H → (Neigh A B X D ∩ Neigh A B X (H \ D)).Nonempty
    let Reach : Block → Block → Fam → Fam → Block → (Block → Block) → Block → Prop := fun A B H X root f => Relation.ReflTransGen (fun i j => i ∈ H ∧ j ∈ H.erase root ∧ f j ∈ Adj A B X i) root
    let Augment : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ (∀ g ∈ H.erase h, f g ∈ Adj A B X g) ∧ ∀ g ∈ H, Reach A B H X h f g
    let Incidence : Block → Block → Fam → Fam → Prop := fun A B H X => Exact A B H X ∧ Tight A B H X ∧ Touch A B H X ∧ Augment A B H X
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    let Unmarked : Block → Block → Fam → Block → ℕ := fun A B X h => ((Opp A B h) \ Marks (Opp A B h) X h).card
    let Unsum : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, Unmarked A B X h
    let Primary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (First (Opp A B h) X h).card
    let Secondary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (Second (Opp A B h) X h).card
    let Profile : Block → Block → Fam → Fam → Prop := fun A B H X => n+1 ≤ H.card ∧ (∃ x ∈ X, n.choose 2 < Room A B H x) ∧ (∑ x ∈ X, Room A B H x) = H.card * n.choose 2 + Overlap A B H X ∧ n * H.card ≤ Primary A B H X + Unsum A B H X ∧ Unsum A B H X ^ 2 ≤ H.card * (2 * Secondary A B H X + Unsum A B H X)
    let Degree : Fam → V → ℕ := fun H a => (H.filter (fun h => a ∈ h)).card
    let Enter : Block → Fam → V → V → Fam := fun A X a b => X.filter (fun x => b ∈ x ∧ x.erase b ⊆ A.erase a)
    let Exchange : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ a ∈ A, ∀ b ∈ B, Degree H a + Degree H b + (Enter A X a b).card + (Enter B X b a).card ≤ 2*(n-1).choose 2
    let Average : Fam → Fam → Prop := fun H X => 3*n*H.card + (n-2)*X.card ≤ 2*n^2*(n-1).choose 2
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    let Screen : Block → Block → Fam → Fam → Prop := fun A B H X => 4 ≤ n ∧ Legal A B H X ∧ Incidence A B H X ∧ Exchange A B H X ∧ Average H X ∧ Pressure A B H X ∧ Profile A B H X
    let HasWide : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∨ Wide B A H X x D b
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    let Narrow : Block → Block → Fam → Fam → Prop := fun A B H X => ¬ HasWide A B H X ∧ (∀ x ∈ X, ∃ j ∈ Own A B H X x, ∃ l ∈ Own A B H X x, j.1 ≠ l.1) ∧ 2 * X.card + Overlap A B H X ≤ 8 * (Jobs A B H).card
    let Shared : Fam → Block → Block → V → V → Prop := fun X x D b c => (Inside X (insert c (insert b (D \ x)))).Nonempty
    let Miss : Block → Fam → Block → Block → V → Block := fun B X x D b => (B.erase b).filter (fun c => ¬ Shared X x D b c)
    let Scar : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∧ n + (Miss B X x D b).card ≤ X.card
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Core : Block → Block → Fam → Fam → Prop := fun A B H X => Fail A B H X ∧ ∀ D E J Y, Fail D E J Y → H.card ≤ J.card
    (∀ A B H X, Core A B H X →
      5 ≤ n ∧ 6 ≤ H.card ∧ Screen A B H X ∧ (Narrow A B H X ∨ Scar A B H X ∨ Scar B A H X))) := by
  classical
  intro n
  dsimp only
  intro A B H X hCore
  have hFloor := Conjectures.TuranHypergraphs.CriticalSizeFloor n A B H X hCore
  have hSplit := Conjectures.TuranHypergraphs.PrivateStructureSplit n A B H X hCore
  have hn4 : 4 ≤ n := hFloor.1
  have hn5 : 5 ≤ n := by
    by_contra hlt
    obtain rfl : n = 4 := by omega
    have hLeg := hCore.1.1
    have hlt' : X.card < H.card := hCore.1.2
    obtain ⟨⟨⟨hDisj, hUnion, hAcard, hBcard⟩, hHsub, hXsub⟩, hCov⟩ := hLeg
    have hCD := Conjectures.TuranHypergraphs.ComplementDuality 4
    dsimp only at hCD
    have hS := Conjectures.TuranHypergraphs.FiveCliqueOrderEightAndDeCaen
    have h8 := hCD.mp (fun F hF => hS.1 F hF.1 hF.2) _ hCov
    have hBase : (A.powersetCard 3 ∪ B.powersetCard 3).card ≤ 8 := by
      calc (A.powersetCard 3 ∪ B.powersetCard 3).card
          ≤ (A.powersetCard 3).card + (B.powersetCard 3).card := Finset.card_union_le _ _
        _ = 8 := by rw [Finset.card_powersetCard, Finset.card_powersetCard, hAcard, hBcard]; decide
    have hU := Finset.card_union_le ((A.powersetCard 3 ∪ B.powersetCard 3) \ H) X
    have hD := Finset.card_sdiff_add_card_eq_card hHsub
    have h43 : Nat.choose 4 3 = 4 := by decide
    omega
  exact ⟨hn5, by have := hFloor.2; omega, hSplit.1, hSplit.2⟩
