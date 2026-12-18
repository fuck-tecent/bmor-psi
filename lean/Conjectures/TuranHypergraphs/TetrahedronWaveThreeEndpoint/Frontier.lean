import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace TetW3Frontier
open Finset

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
  set f : Fin m ↪ Fin N := (M.orderEmbOfFin hM).toEmbedding
  have hfM : (Finset.univ : Finset (Fin m)).map f = M := Finset.map_orderEmbOfFin_univ M hM
  set G : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard 3).filter (fun e => e.map f ∈ F)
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

private lemma kns_transfer (t m N B : ℕ) (hm : 3 ≤ m) (hmN : m ≤ N)
    (hG : ∀ G : Finset (Finset (Fin m)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin m), S.card = t → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ B)
    (F : Finset (Finset (Fin N))) (hF3 : ∀ e ∈ F, e.card = 3)
    (hFt : ∀ S : Finset (Fin N), S.card = t → ¬ S.powersetCard 3 ⊆ F) :
    m.choose 3 * F.card ≤ N.choose 3 * B := by
  classical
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

-- Order 7 exact bound: ex(7, K_4^3) <= 23
private abbrev V7 := Finset (Fin 7)
private def inside7 (C : Finset V7) (s : V7) := C.filter (fun e => e ⊆ s)
private def E7 (C : Finset V7) (s : V7) := (inside7 C s).card
private def Covers7 (C : Finset V7) := ∀ s : V7, s.card = 4 → ∃ e ∈ C, e ⊆ s

private lemma erase_count7 (C : Finset V7) (s : V7) (x : Fin 7) :
    E7 C (s.erase x) = ∑ e ∈ inside7 C s, if x ∉ e then 1 else 0 := by
  rw [sum_boole]
  simp only [Nat.cast_id, E7, inside7, filter_filter, subset_erase]

private lemma total7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) (s : V7) :
    (∑ x ∈ s, E7 C (s.erase x)) = (s.card - 3) * E7 C s := by
  simp_rw [erase_count7]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ inside7 C s, (s.card - 3) := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨heC, hs⟩ := mem_filter.mp he
      rw [sum_boole, Nat.cast_id]
      have eq : s.filter (fun x => x ∉ e) = s \ e := by ext; simp
      rw [eq, card_sdiff_of_subset hs, hc e heC]
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

private lemma lift_count7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) {s : V7} {k : ℕ}
    (h : ∀ x ∈ s, k ≤ E7 C (s.erase x)) : s.card * k ≤ (s.card - 3) * E7 C s := by
  rw [← total7 hc]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

private lemma five7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) (hv : Covers7 C) (s : V7) (hs : s.card = 5) :
    3 ≤ E7 C s := by
  have h := lift_count7 hc (s := s) (k := 1) fun x hx => by
    obtain ⟨e, heC, he⟩ := hv (s.erase x) (by rw [card_erase_of_mem hx, hs])
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heC, he⟩⟩
  rw [hs] at h
  omega

private lemma six7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) (hv : Covers7 C) (s : V7) (hs : s.card = 6) :
    6 ≤ E7 C s := by
  have h := lift_count7 hc (s := s) (k := 3) fun x hx =>
    five7 hc hv _ (by rw [card_erase_of_mem hx, hs])
  rw [hs] at h
  omega

private lemma link7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) (hv : Covers7 C) (s : V7) (hs : s.card = 6)
    (x : Fin 7) (hx : x ∈ s) : 10 + 2 * E7 C (s.erase x) ≤ 3 * E7 C s := by
  let U := s.erase x
  have hu : U.card = 5 := by unfold U; rw [card_erase_of_mem hx, hs]
  let A := U.powersetCard 3
  have ha : A.card = 10 := by unfold A; rw [card_powersetCard, hu]; decide
  let B := inside7 C s
  let W := fun (T e : V7) => if e.erase x ⊆ T then (1 : ℕ) else 0
  have hhit : ∀ T ∈ A, 1 ≤ ∑ e ∈ B, W T e := by
    intro T hT
    obtain ⟨htu, ht⟩ := mem_powersetCard.mp hT
    have hxt : x ∉ T := fun h => notMem_erase x s (htu h)
    obtain ⟨e, heC, he⟩ := hv (insert x T) (by rw [card_insert_of_notMem hxt, ht])
    have hes : e ⊆ s := he.trans (insert_subset hx (htu.trans (erase_subset _ _)))
    have heT : e.erase x ⊆ T := by
      intro i hi
      exact (mem_insert.mp (he (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have hem : e ∈ B := mem_filter.mpr ⟨heC, hes⟩
    have h1 := single_le_sum (f := W T) (fun _ _ => Nat.zero_le _) hem
    rwa [show W T e = 1 by simp [W, heT]] at h1
  have h10 := sum_le_sum hhit
  rw [sum_const, smul_eq_mul, mul_one, ha, sum_comm] at h10
  rw [erase_count7]
  refine (Nat.add_le_add_right h10 _).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _e ∈ B, 3 := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨heC, heS⟩ := mem_filter.mp he
      have he3 := hc e heC
      have her : e.erase x ⊆ U := erase_subset_erase x heS
      have hle : (e.erase x).card ≤ 3 := (card_le_card (erase_subset x e)).trans he3.le
      unfold W A
      rw [sum_boole, Nat.cast_id, card_filter_powersetCard_subset _ _ _ her hle, hu]
      by_cases h : x ∈ e
      · rw [card_erase_of_mem h, he3]
        simp [h]
      · rw [erase_eq_of_notMem h, he3]
        simp [h]
    _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact le_rfl

private lemma pair_le7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) (hv : Covers7 C) (s : V7) (hs : s.card = 6)
    (x : Fin 7) (hx : x ∈ s) : E7 C (s.erase x) + 9 ≤ 2 * E7 C s := by
  have hlink := link7 hc hv s hs x hx
  have hsum := total7 hc s
  rw [hs] at hsum
  have hle : ∀ y ∈ s.erase x, 3 ≤ E7 C (s.erase y) := by
    intro y hy
    exact five7 hc hv _ (by rw [card_erase_of_mem (mem_erase.mp hy).2, hs])
  have hl := sum_le_sum hle
  rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hs] at hl
  have he := sum_erase_add s (fun y => E7 C (s.erase y)) hx
  omega

private lemma seven7 {C : Finset V7} (hc : ∀ e ∈ C, e.card = 3) (hv : Covers7 C) (s : V7) (hs : s.card = 7) :
    12 ≤ E7 C s := by
  by_contra! h
  have hsum := total7 hc s
  rw [hs] at hsum
  have hall : ∀ x ∈ s, E7 C (s.erase x) = 6 := by
    intro x hx
    have hx6 : (s.erase x).card = 6 := by rw [card_erase_of_mem hx, hs]
    have hlo := six7 hc hv _ hx6
    have hle : ∀ y ∈ s.erase x, E7 C ((s.erase x).erase y) + 9 ≤ 2 * E7 C (s.erase y) := by
      intro y hy
      obtain ⟨hne, hys⟩ := mem_erase.mp hy
      rw [erase_right_comm]
      exact pair_le7 hc hv _ (by rw [card_erase_of_mem hys, hs]) x
        (mem_erase.mpr ⟨hne.symm, hx⟩)
    have hh := sum_le_sum hle
    rw [sum_add_distrib, sum_const, smul_eq_mul, total7 hc, hx6, ← mul_sum] at hh
    have he := sum_erase_add s (fun y => E7 C (s.erase y)) hx
    omega
  have he := sum_congr (s₁ := s) rfl hall
  rw [sum_const, smul_eq_mul, hs] at he
  omega

private lemma order_seven_bound (F : Finset (Finset (Fin 7)))
    (hF : ∀ e ∈ F, e.card = 3)
    (hnot : ∀ S : Finset (Fin 7), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
    F.card ≤ 23 := by
  classical
  let A := (univ : V7).powersetCard 3
  let C := A \ F
  have hc : ∀ e ∈ C, e.card = 3 := fun e he =>
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hv : Covers7 C := by
    intro s hs
    obtain ⟨e, he, hn⟩ := not_subset.mp (hnot s hs)
    obtain ⟨hes, he3⟩ := mem_powersetCard.mp he
    exact ⟨e, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, he3⟩, hn⟩, hes⟩
  have h := seven7 hc hv univ (by simp)
  have hsub : F ⊆ A := fun e he => mem_powersetCard.mpr ⟨subset_univ e, hF e he⟩
  have he : E7 C univ = C.card := by simp [E7, inside7]
  have ha : A.card = 35 := by unfold A; rw [card_powersetCard, card_univ, Fintype.card_fin]; decide
  rw [he, show C.card = A.card - F.card from card_sdiff_of_subset hsub, ha] at h
  omega

theorem frontier_needed (n : ℕ) (F : Finset (Finset (Fin (3 * n))))
    (hF3 : ∀ e ∈ F, e.card = 3)
    (hK4 : ∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F)
    (hgt : n ^ 2 * (5 * n - 3) < 2 * F.card) :
    4 ≤ n ∧ 14 * F.card ≤ 9 * (3 * n).choose 3 := by
  classical
  have four : ∀ G : Finset (Finset (Fin 4)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin 4), S.card = 4 → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ 3 := by
    intro G hG3 hGK4
    have hsub : G ⊆ (univ : Finset (Fin 4)).powersetCard 3 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ _, hG3 e he⟩
    have hne : G ≠ (univ : Finset (Fin 4)).powersetCard 3 := by
      intro heq
      apply hGK4 univ (by simp)
      rw [heq]
    have hss : G ⊂ (univ : Finset (Fin 4)).powersetCard 3 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt := card_lt_card hss
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hlt
    change G.card < 4 at hlt
    omega
  have five : ∀ G : Finset (Finset (Fin 5)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin 5), S.card = 4 → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ 7 := by
    intro G hG3 hGK4
    have h := kns_transfer 4 4 5 3 (by decide) (by decide) four G hG3 hGK4
    change 4 * G.card ≤ 10 * 3 at h
    omega
  have six : ∀ G : Finset (Finset (Fin 6)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin 6), S.card = 4 → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ 14 := by
    intro G hG3 hGK4
    have h := kns_transfer 4 5 6 7 (by decide) (by decide) five G hG3 hGK4
    change 10 * G.card ≤ 20 * 7 at h
    omega
  have eight : ∀ G : Finset (Finset (Fin 8)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin 8), S.card = 4 → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ 36 := by
    intro G hG3 hGK4
    have h := kns_transfer 4 7 8 23 (by decide) (by decide) order_seven_bound G hG3 hGK4
    change 35 * G.card ≤ 56 * 23 at h
    omega
  have nine : ∀ G : Finset (Finset (Fin 9)), (∀ e ∈ G, e.card = 3) →
      (∀ S : Finset (Fin 9), S.card = 4 → ¬ S.powersetCard 3 ⊆ G) → G.card ≤ 54 := by
    intro G hG3 hGK4
    have h := kns_transfer 4 8 9 36 (by decide) (by decide) eight G hG3 hGK4
    change 56 * G.card ≤ 84 * 36 at h
    omega
  have hn : 4 ≤ n := by
    by_contra! hlt
    have hsub : F ⊆ (univ : Finset (Fin (3 * n))).powersetCard 3 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ _, hF3 e he⟩
    have hcard := card_le_card hsub
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hcard
    interval_cases n
    · change F.card ≤ 0 at hcard; omega
    · change F.card ≤ 1 at hcard; omega
    · have h6 := six F hF3 hK4; omega
    · have h9 := nine F hF3 hK4; omega
  refine ⟨hn, ?_⟩
  have h := kns_transfer 4 9 (3 * n) 54 (by decide) (by omega) nine F hF3 hK4
  change 84 * F.card ≤ (3 * n).choose 3 * 54 at h
  omega

end TetW3Frontier
