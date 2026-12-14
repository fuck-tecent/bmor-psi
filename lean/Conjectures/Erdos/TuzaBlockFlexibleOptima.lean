import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.Erdos.TuzaBlockFlexibleOptimaAux

open scoped BigOperators

section LocalHelpers

variable {V : Type} [DecidableEq V]

-- Helper: {v, u} in powersetCard 2 bijection with erase v
private lemma card_filter_mem_powersetCard_two (S : Finset V) {v : V} (hv : v ∈ S) :
    ((S.powersetCard 2).filter (fun e => v ∈ e)).card = (S.erase v).card := by
  have heq : (S.powersetCard 2).filter (fun e => v ∈ e) =
      (S.erase v).image (fun u => ({v, u} : Finset V)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨heS, he2⟩, hve⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · refine ⟨y, ⟨hxy.symm, heS (by simp)⟩, rfl⟩
      · refine ⟨x, ⟨hxy, heS (by simp)⟩, ?_⟩
        ext z; simp [or_comm]
    · rintro ⟨u, ⟨huv, huS⟩, rfl⟩
      refine ⟨⟨?_, Finset.card_pair huv.symm⟩, by simp⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv
      · exact huS
  rw [heq, Finset.card_image_of_injOn]
  intro u₁ hu₁ u₂ hu₂ hpair
  dsimp only at hpair
  have hv1 : u₁ ≠ v := (Finset.mem_erase.mp hu₁).1
  have hu1_in : u₁ ∈ ({v, u₂} : Finset V) := by
    rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in
  rcases hu1_in with h1 | h2
  · exact False.elim (hv1 h1)
  · exact h2

-- Helper: triangle-pair edges are pairwise disjoint in a packing
private lemma disjoint_edges_of_pack {t u : Finset V} (h : (t ∩ u).card ≤ 1) :
    Disjoint (t.powersetCard 2) (u.powersetCard 2) := by
  rw [Finset.disjoint_left]
  intro e het heu
  have he1 := Finset.mem_powersetCard.mp het
  have he2 := Finset.mem_powersetCard.mp heu
  have hsub : e ⊆ t ∩ u := Finset.subset_inter he1.1 he2.1
  have hle := Finset.card_le_card hsub
  omega

-- Helper: local packing bound in K4
private lemma pack_card_le_one_of_card_four {K : Finset V} {P : Finset (Finset V)}
    (hK : K.card = 4) (hPsub : P ⊆ K.powersetCard 3)
    (hPdisj : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) :
    P.card ≤ 1 := by
  by_contra hgt
  have h1 : 1 < P.card := by omega
  obtain ⟨t, ht, u, hu, htu⟩ := Finset.one_lt_card.mp h1
  have ht3 := Finset.mem_powersetCard.mp (hPsub ht)
  have hu3 := Finset.mem_powersetCard.mp (hPsub hu)
  have hunion : (t ∪ u).card ≤ K.card := Finset.card_le_card (Finset.union_subset ht3.1 hu3.1)
  have hcu := Finset.card_union_add_card_inter t u
  have hinter := hPdisj t ht u hu htu
  omega

-- Helper: local packing bound in K5
private lemma pack_card_le_two_of_card_five {K : Finset V} {P : Finset (Finset V)}
    (hK : K.card = 5) (hPsub : P ⊆ K.powersetCard 3)
    (hPdisj : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) :
    P.card ≤ 2 := by
  let UE : Finset (Finset V) := P.biUnion (fun t => t.powersetCard 2)
  have hUE_sub : UE ⊆ K.powersetCard 2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
    have htK := Finset.mem_powersetCard.mp (hPsub ht)
    have he2 := Finset.mem_powersetCard.mp het
    exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans he2.1 htK.1, he2.2⟩
  have hpw : (P : Set (Finset V)).PairwiseDisjoint (fun t => t.powersetCard 2) := by
    intro t ht u hu htu
    exact disjoint_edges_of_pack (hPdisj t ht u hu htu)
  have hUE_card : UE.card = 3 * P.card := by
    dsimp only [UE]
    rw [Finset.card_biUnion hpw]
    have hterm : ∀ t ∈ P, (t.powersetCard 2).card = 3 := by
      intro t ht
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hPsub ht)).2]
      decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    simp; ring
  have hK2_card : (K.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, hK]; decide
  have hle10 : UE.card ≤ 10 := by
    rw [← hK2_card]; exact Finset.card_le_card hUE_sub
  have hP_le3 : P.card ≤ 3 := by omega
  by_contra hgt
  have hP3 : P.card = 3 := by omega
  have hrem_card : (K.powersetCard 2 \ UE).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUE_sub, hK2_card, hUE_card, hP3]
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hrem_card
  have he_mem : e ∈ K.powersetCard 2 \ UE := by rw [he_eq]; simp
  have he_in_K2 : e ∈ K.powersetCard 2 := (Finset.mem_sdiff.mp he_mem).1
  have he_not_UE : e ∉ UE := (Finset.mem_sdiff.mp he_mem).2
  have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_in_K2).2
  have he_subK : e ⊆ K := (Finset.mem_powersetCard.mp he_in_K2).1
  obtain ⟨v, hve⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
  have hvK : v ∈ K := he_subK hve
  have hK_inc : ((K.powersetCard 2).filter (fun f => v ∈ f)).card = 4 := by
    rw [card_filter_mem_powersetCard_two K hvK, Finset.card_erase_of_mem hvK, hK]
  have hpart : K.powersetCard 2 = UE ∪ {e} := by
    rw [← he_eq, Finset.union_sdiff_of_subset hUE_sub]
  have hdisj_e : Disjoint UE {e} := by
    rw [Finset.disjoint_singleton_right]; exact he_not_UE
  have hinc_split : ((K.powersetCard 2).filter (fun f => v ∈ f)).card =
      (UE.filter (fun f => v ∈ f)).card + (({e} : Finset (Finset V)).filter (fun f => v ∈ f)).card := by
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hdisj_e
  have hinc_e : (({e} : Finset (Finset V)).filter (fun f => v ∈ f)).card = 1 := by
    have : ({e} : Finset (Finset V)).filter (fun f => v ∈ f) = {e} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hve⟩⟩
    rw [this]; simp
  have hinc_UE : (UE.filter (fun f => v ∈ f)).card =
      ∑ t ∈ P, ((t.powersetCard 2).filter (fun f => v ∈ f)).card := by
    have hfilt : UE.filter (fun f => v ∈ f) =
        P.biUnion (fun t => (t.powersetCard 2).filter (fun f => v ∈ f)) := by
      ext f
      simp only [UE, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨t, ht, hf⟩, hvf⟩; exact ⟨t, ht, hf, hvf⟩
      · rintro ⟨t, ht, hf, hvf⟩; exact ⟨⟨t, ht, hf⟩, hvf⟩
    rw [hfilt, Finset.card_biUnion]
    intro t ht u hu htu
    exact Finset.disjoint_filter_filter (hpw ht hu htu)
  have heven : 2 ∣ ∑ t ∈ P, ((t.powersetCard 2).filter (fun f => v ∈ f)).card := by
    refine Finset.dvd_sum ?_
    intro t ht
    by_cases hvt : v ∈ t
    · have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (hPsub ht)).2
      rw [card_filter_mem_powersetCard_two t hvt, Finset.card_erase_of_mem hvt, ht3]
    · have hempty : (t.powersetCard 2).filter (fun f => v ∈ f) = ∅ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hf, _⟩, hvf⟩
        exact hvt (hf hvf)
      rw [hempty, Finset.card_empty]
      exact dvd_zero 2
  obtain ⟨q, hq⟩ := heven
  omega

-- Helper: local cover bound in K4
private lemma cover_card_ge_two_of_card_four {K : Finset V} {B : Finset (Finset V)}
    (hK : K.card = 4) (hBsub : B ⊆ K.powersetCard 2)
    (hBcov : ∀ t ∈ K.powersetCard 3, ∃ e ∈ B, e ⊆ t) :
    2 ≤ B.card := by
  by_contra hlt
  have hcases : B.card = 0 ∨ B.card = 1 := by omega
  rcases hcases with h0 | h1
  · have hB0 : B = ∅ := Finset.card_eq_zero.mp h0
    have htri_pos : 0 < (K.powersetCard 3).card := by
      rw [Finset.card_powersetCard, hK]; decide
    obtain ⟨t, ht⟩ := Finset.card_pos.mp htri_pos
    obtain ⟨e, he, _⟩ := hBcov t ht
    rw [hB0] at he
    exact Finset.notMem_empty e he
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have heK : e ∈ K.powersetCard 2 := hBsub (by simp)
    have he_sub : e ⊆ K := (Finset.mem_powersetCard.mp heK).1
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp heK).2
    obtain ⟨a, hae⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have haK : a ∈ K := he_sub hae
    have ht_mem : K.erase a ∈ K.powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset a K, by rw [Finset.card_erase_of_mem haK, hK]⟩
    obtain ⟨f, hf, hft⟩ := hBcov (K.erase a) ht_mem
    have hfe : f = e := Finset.mem_singleton.mp hf
    subst hfe
    have ha_in : a ∈ K.erase a := hft hae
    exact (Finset.mem_erase.mp ha_in).1 rfl

-- Helper: double counting sum of degrees in K for H ⊆ K.powersetCard 2
private lemma sum_deg_eq_two_mul_card (K : Finset V) (H : Finset (Finset V))
    (hH : H ⊆ K.powersetCard 2) :
    ∑ v ∈ K, (H.filter (fun e => v ∈ e)).card = 2 * H.card := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert e H' heH ih =>
    have heK : e ∈ K.powersetCard 2 := hH (Finset.mem_insert_self e H')
    have hH' : H' ⊆ K.powersetCard 2 :=
      Finset.Subset.trans (Finset.subset_insert e H') hH
    have he_sub : e ⊆ K := (Finset.mem_powersetCard.mp heK).1
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp heK).2
    have hstep : ∀ v ∈ K, ((insert e H').filter (fun f => v ∈ f)).card =
        (H'.filter (fun f => v ∈ f)).card + (if v ∈ e then 1 else 0) := by
      intro v _
      by_cases hve : v ∈ e
      · have hfilt : (insert e H').filter (fun f => v ∈ f) = insert e (H'.filter (fun f => v ∈ f)) := by
          ext f; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hf, hvf⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hf, hvf⟩
          · rintro (rfl | ⟨hf, hvf⟩)
            · exact ⟨Or.inl rfl, hve⟩
            · exact ⟨Or.inr hf, hvf⟩
        have hnot : e ∉ H'.filter (fun f => v ∈ f) := fun h => heH (Finset.mem_filter.mp h).1
        rw [hfilt, Finset.card_insert_of_notMem hnot]
        simp [hve]
      · have hfilt : (insert e H').filter (fun f => v ∈ f) = H'.filter (fun f => v ∈ f) := by
          ext f; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hf, hvf⟩
            · exact False.elim (hve hvf)
            · exact ⟨hf, hvf⟩
          · rintro ⟨hf, hvf⟩
            exact ⟨Or.inr hf, hvf⟩
        rw [hfilt]
        simp [hve]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hH']
    have hboole : ∑ v ∈ K, (if v ∈ e then (1 : ℕ) else 0) = e.card := by
      have hfilt : K.filter (fun v => v ∈ e) = e := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨he_sub h, h⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const]
      simp
    rw [hboole, he_card, Finset.card_insert_of_notMem heH]
    omega

-- Helper: local cover bound in K5 (Mantel on 5 vertices)
private lemma cover_card_ge_four_of_card_five {K : Finset V} {B : Finset (Finset V)}
    (hK : K.card = 5) (hBsub : B ⊆ K.powersetCard 2)
    (hBcov : ∀ t ∈ K.powersetCard 3, ∃ e ∈ B, e ⊆ t) :
    4 ≤ B.card := by
  by_contra hlt
  let H : Finset (Finset V) := K.powersetCard 2 \ B
  have hK2_card : (K.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, hK]; decide
  have hH_sub : H ⊆ K.powersetCard 2 := Finset.sdiff_subset
  have hH_card : 7 ≤ H.card := by
    have : H.card = (K.powersetCard 2).card - B.card := by
      dsimp only [H]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBsub]
    omega
  have hsum : ∑ v ∈ K, (H.filter (fun e => v ∈ e)).card = 2 * H.card :=
    sum_deg_eq_two_mul_card K H hH_sub
  have hex_v : ∃ v ∈ K, 3 ≤ (H.filter (fun e => v ∈ e)).card := by
    by_contra hall
    push Not at hall
    have hle2 : ∀ v ∈ K, (H.filter (fun e => v ∈ e)).card ≤ 2 := fun v hv => by
      have := hall v hv; omega
    have hsum_le : ∑ v ∈ K, (H.filter (fun e => v ∈ e)).card ≤ ∑ _v ∈ K, 2 :=
      Finset.sum_le_sum hle2
    simp [Finset.sum_const, hK] at hsum_le
    omega
  obtain ⟨v, hvK, hv_deg⟩ := hex_v
  let N : Finset V := (K.erase v).filter (fun u => ({v, u} : Finset V) ∈ H)
  have hN_sub : N ⊆ K.erase v := Finset.filter_subset _ _
  have hN_card : N.card = (H.filter (fun e => v ∈ e)).card := by
    have heq : H.filter (fun e => v ∈ e) = N.image (fun u => ({v, u} : Finset V)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, N, Finset.mem_erase]
      constructor
      · rintro ⟨heH, hve⟩
        have heK := Finset.mem_powersetCard.mp (hH_sub heH)
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp heK.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨y, ⟨⟨hxy.symm, heK.1 (by simp)⟩, heH⟩, rfl⟩
        · have hpair : ({v, x} : Finset V) = {x, v} := by ext z; simp [or_comm]
          exact ⟨x, ⟨⟨hxy, heK.1 (by simp)⟩, by rwa [hpair]⟩, hpair⟩
      · rintro ⟨u, ⟨⟨_, _⟩, huH⟩, rfl⟩
        exact ⟨huH, by simp⟩
    rw [heq, Finset.card_image_of_injOn]
    intro u₁ hu₁ u₂ hu₂ hpair
    dsimp only at hpair
    have hv1 : u₁ ≠ v := (Finset.mem_erase.mp (hN_sub hu₁)).1
    have hu1_in : u₁ ∈ ({v, u₂} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in
    rcases hu1_in with h1 | h2
    · exact False.elim (hv1 h1)
    · exact h2
  have hN_ge3 : 3 ≤ N.card := by omega
  have hN_le4 : N.card ≤ 4 := by
    have := Finset.card_le_card hN_sub
    rw [Finset.card_erase_of_mem hvK, hK] at this
    exact this
  let M1 : Finset (Finset V) := N.powersetCard 2
  let M2 : Finset (Finset V) := ((K.erase v) \ N).image (fun w => ({v, w} : Finset V))
  have hM1_sub : M1 ⊆ K.powersetCard 2 \ H := by
    intro e he
    have heN := Finset.mem_powersetCard.mp he
    have heK2 : e ∈ K.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans heN.1 (Finset.Subset.trans hN_sub (Finset.erase_subset v K)), heN.2⟩
    refine Finset.mem_sdiff.mpr ⟨heK2, ?_⟩
    intro heH
    obtain ⟨u₁, u₂, hu12, rfl⟩ := Finset.card_eq_two.mp heN.2
    have hu1N : u₁ ∈ N := heN.1 (by simp)
    have hu2N : u₂ ∈ N := heN.1 (by simp)
    have hv1 : u₁ ≠ v := (Finset.mem_erase.mp (hN_sub hu1N)).1
    have hv2 : u₂ ≠ v := (Finset.mem_erase.mp (hN_sub hu2N)).1
    have hu1K : u₁ ∈ K := (Finset.mem_erase.mp (hN_sub hu1N)).2
    have hu2K : u₂ ∈ K := (Finset.mem_erase.mp (hN_sub hu2N)).2
    have hvu1 : ({v, u₁} : Finset V) ∈ H := (Finset.mem_filter.mp hu1N).2
    have hvu2 : ({v, u₂} : Finset V) ∈ H := (Finset.mem_filter.mp hu2N).2
    let t : Finset V := {v, u₁, u₂}
    have ht_card : t.card = 3 := by
      dsimp only [t]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu12]
      simp [hv1.symm, hv2.symm]
    have ht_sub : t ⊆ K := by
      intro z hz
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    obtain ⟨f, hfB, hft⟩ := hBcov t (Finset.mem_powersetCard.mpr ⟨ht_sub, ht_card⟩)
    have hf2 : f.card = 2 := (Finset.mem_powersetCard.mp (hBsub hfB)).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hf2
    have hx : x ∈ t := hft (by simp)
    have hy : y ∈ t := hft (by simp)
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hfH : ({x, y} : Finset V) ∈ H := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hvu1
      · exact hvu2
      · rwa [Finset.pair_comm]
      · exact False.elim (hxy rfl)
      · exact heH
      · rwa [Finset.pair_comm]
      · rwa [Finset.pair_comm]
      · exact False.elim (hxy rfl)
    exact (Finset.mem_sdiff.mp hfH).2 hfB
  have hM2_sub : M2 ⊆ K.powersetCard 2 \ H := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    have hwK' := (Finset.mem_sdiff.mp hw).1
    have hwNotN := (Finset.mem_sdiff.mp hw).2
    have hwv : w ≠ v := (Finset.mem_erase.mp hwK').1
    have hwK : w ∈ K := (Finset.mem_erase.mp hwK').2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hwv.symm⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvK
      · exact hwK
    · intro hmem
      exact hwNotN (Finset.mem_filter.mpr ⟨hwK', hmem⟩)
  have hdisj12 : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨w, _, rfl⟩
    have hve : v ∈ ({v, w} : Finset V) := by simp
    have hvN : v ∈ N := (Finset.mem_powersetCard.mp he1).1 hve
    exact (Finset.mem_erase.mp (hN_sub hvN)).1 rfl
  have hM1_card : M1.card = Nat.choose N.card 2 := Finset.card_powersetCard 2 N
  have hM2_card : M2.card = 4 - N.card := by
    dsimp only [M2]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub, Finset.card_erase_of_mem hvK, hK]
    · intro w₁ hw₁ w₂ hw₂ hpair
      dsimp only at hpair
      have hv1 : w₁ ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw₁).1).1
      have hw1_in : w₁ ∈ ({v, w₂} : Finset V) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
      rcases hw1_in with h1 | h2
      · exact False.elim (hv1 h1)
      · exact h2
  have hU_sub : M1 ∪ M2 ⊆ K.powersetCard 2 \ H := Finset.union_subset hM1_sub hM2_sub
  have hU_le : M1.card + M2.card ≤ (K.powersetCard 2 \ H).card := by
    rw [← Finset.card_union_of_disjoint hdisj12]
    exact Finset.card_le_card hU_sub
  have hsdiff_card : (K.powersetCard 2 \ H).card = 10 - H.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, hK2_card]
  have hcases : N.card = 3 ∨ N.card = 4 := by omega
  rcases hcases with h3 | h4
  · rw [h3] at hM1_card hM2_card
    have hc3 : Nat.choose 3 2 = 3 := by decide
    omega
  · rw [h4] at hM1_card hM2_card
    have hc4 : Nat.choose 4 2 = 6 := by decide
    omega

-- Helper: local construction on a single block K (card 4 or 5)
private lemma local_block_choice (K : Finset V) (AK RK : Finset (Finset V))
    (hK : K.card = 4 ∨ K.card = 5)
    (hAK_sub : AK ⊆ K.powersetCard 2) (hRK_sub : RK ⊆ K.powersetCard 2)
    (hRK_card : RK.card ≤ 1)
    (hAK_card : AK.card ≤ 2)
    (hAK_int : ∀ e ∈ AK, ∀ f ∈ AK, (e ∩ f).Nonempty) :
    ∃ PK BK : Finset (Finset V),
      PK ⊆ K.powersetCard 3 ∧
      (∀ t ∈ PK, ∀ u ∈ PK, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ PK, Disjoint (t.powersetCard 2) AK) ∧
      BK ⊆ K.powersetCard 2 ∧
      (∀ t ∈ K.powersetCard 3, ∃ e ∈ BK, e ⊆ t) ∧
      RK ⊆ BK ∧
      BK.card = 2 * PK.card ∧
      (∀ P', P' ⊆ K.powersetCard 3 → (∀ t ∈ P', ∀ u ∈ P', t ≠ u → (t ∩ u).card ≤ 1) → P'.card ≤ PK.card) ∧
      (∀ B', B' ⊆ K.powersetCard 2 → (∀ t ∈ K.powersetCard 3, ∃ e ∈ B', e ⊆ t) → BK.card ≤ B'.card) := by
  -- Step 1: Common vertex v0 ∈ K hitting every edge in AK, and |U ∪ {v0}| ≤ 3
  have hex_v0 : ∃ v0 ∈ K, (∀ e ∈ AK, v0 ∈ e) ∧ (AK.biUnion id ∪ {v0}).card ≤ 3 := by
    have hcases : AK.card = 0 ∨ AK.card = 1 ∨ AK.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hAK0 : AK = ∅ := Finset.card_eq_zero.mp h0
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      refine ⟨v0, hv0, ?_, ?_⟩
      · intro e he; rw [hAK0] at he; exact False.elim (Finset.notMem_empty e he)
      · rw [hAK0]; simp
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      have heK := Finset.mem_powersetCard.mp (hAK_sub (Finset.mem_singleton_self e))
      obtain ⟨v0, hv0e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      refine ⟨v0, heK.1 hv0e, ?_, ?_⟩
      · intro f hf; rw [Finset.mem_singleton.mp hf]; exact hv0e
      · have hbi : ({e} : Finset (Finset V)).biUnion id ∪ {v0} = e := by
          ext z; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton, id_eq]
          constructor
          · rintro (⟨f, rfl, hzf⟩ | rfl)
            · exact hzf
            · exact hv0e
          · intro hze; exact Or.inl ⟨e, rfl, hze⟩
        rw [hbi, heK.2]; omega
    · obtain ⟨e₁, e₂, he12, rfl⟩ := Finset.card_eq_two.mp h2
      have h1K := Finset.mem_powersetCard.mp (hAK_sub (Finset.mem_insert_self e₁ {e₂}))
      have h2K := Finset.mem_powersetCard.mp (hAK_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)))
      obtain ⟨v0, hv0⟩ := hAK_int e₁ (by simp) e₂ (by simp)
      have hv01 : v0 ∈ e₁ := (Finset.mem_inter.mp hv0).1
      have hv02 : v0 ∈ e₂ := (Finset.mem_inter.mp hv0).2
      refine ⟨v0, h1K.1 hv01, ?_, ?_⟩
      · intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl <;> assumption
      · have hbi : ({e₁, e₂} : Finset (Finset V)).biUnion id ∪ {v0} = e₁ ∪ e₂ := by
          ext z; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
            Finset.mem_singleton, id_eq]
          constructor
          · rintro (⟨f, rfl | rfl, hzf⟩ | rfl)
            · exact Or.inl hzf
            · exact Or.inr hzf
            · exact Or.inl hv01
          · rintro (h | h)
            · exact Or.inl ⟨e₁, Or.inl rfl, h⟩
            · exact Or.inl ⟨e₂, Or.inr rfl, h⟩
        rw [hbi]
        have hcu := Finset.card_union_add_card_inter e₁ e₂
        have hint : 1 ≤ (e₁ ∩ e₂).card := Finset.card_pos.mpr ⟨v0, hv0⟩
        omega
  -- Step 2: Pick an edge {a, b} ∈ K.powersetCard 2 containing RK
  have hex_ab : ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ RK ⊆ {({a, b} : Finset V)} := by
    have hcases : RK.card = 0 ∨ RK.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hRK0 : RK = ∅ := Finset.card_eq_zero.mp h0
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
      refine ⟨a, ha, b, hb, hab, ?_⟩
      rw [hRK0]; exact Finset.empty_subset _
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      have heK := Finset.mem_powersetCard.mp (hRK_sub (Finset.mem_singleton_self e))
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heK.2
      exact ⟨a, heK.1 (by simp), b, heK.1 (by simp), hab, Finset.Subset.refl _⟩
  obtain ⟨v0, hv0K, hv0_hit, hU_card⟩ := hex_v0
  obtain ⟨a, haK, b, hbK, hab, hRK_ab⟩ := hex_ab
  rcases hK with hK4 | hK5
  · -- Case K.card = 4
    let PK : Finset (Finset V) := {K.erase v0}
    have hsub_ab : ({a, b} : Finset V) ⊆ K := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hrem2 : (K \ ({a, b} : Finset V)).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ab, Finset.card_pair hab, hK4]
    obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hrem2
    have hc_mem : c ∈ K \ ({a, b} : Finset V) := by rw [hcd_eq]; simp
    have hd_mem : d ∈ K \ ({a, b} : Finset V) := by rw [hcd_eq]; simp
    have hcK : c ∈ K := (Finset.mem_sdiff.mp hc_mem).1
    have hdK : d ∈ K := (Finset.mem_sdiff.mp hd_mem).1
    have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
    have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
    have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
    have hdb : d ≠ b := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
    let BK : Finset (Finset V) := {{a, b}, {c, d}}
    have hab_ne_cd : ({a, b} : Finset V) ≠ {c, d} := by
      intro heq
      have : a ∈ ({c, d} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hca rfl
      · exact hda rfl
    refine ⟨PK, BK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht, Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset v0 K, by rw [Finset.card_erase_of_mem hv0K, hK4]⟩
    · intro t ht u hu htu
      rw [Finset.mem_singleton.mp ht, Finset.mem_singleton.mp hu] at htu
      exact False.elim (htu rfl)
    · intro t ht
      rw [Finset.mem_singleton.mp ht, Finset.disjoint_left]
      intro e het heAK
      have hv0_in : v0 ∈ K.erase v0 := (Finset.mem_powersetCard.mp het).1 (hv0_hit e heAK)
      exact (Finset.mem_erase.mp hv0_in).1 rfl
    · intro e he
      simp only [BK, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_powersetCard.mpr ⟨hsub_ab, Finset.card_pair hab⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hcd⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    · intro t ht
      have htK := (Finset.mem_powersetCard.mp ht).1
      have ht3 := (Finset.mem_powersetCard.mp ht).2
      by_cases hab_in : a ∈ t ∧ b ∈ t
      · refine ⟨{a, b}, by simp [BK], ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hab_in.1
        · exact hab_in.2
      · refine ⟨{c, d}, by simp [BK], ?_⟩
        have hK_eq : K = {a, b, c, d} := by
          ext z; constructor
          · intro hz
            by_cases hz_ab : z ∈ ({a, b} : Finset V)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz_ab ⊢
              rcases hz_ab with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · have : z ∈ K \ ({a, b} : Finset V) := Finset.mem_sdiff.mpr ⟨hz, hz_ab⟩
              rw [hcd_eq] at this
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
          · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcd_in : c ∈ t ∧ d ∈ t := by
          by_contra hnot
          have hsub2 : t ⊆ K \ {a, c} ∨ t ⊆ K \ {a, d} ∨ t ⊆ K \ {b, c} ∨ t ⊆ K \ {b, d} := by
            have h1 : a ∉ t ∨ b ∉ t := by tauto
            have h2 : c ∉ t ∨ d ∉ t := by tauto
            rcases h1 with ha' | hb' <;> rcases h2 with hc' | hd'
            · left; intro z hz; refine Finset.mem_sdiff.mpr ⟨htK hz, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
            · right; left; intro z hz; refine Finset.mem_sdiff.mpr ⟨htK hz, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
            · right; right; left; intro z hz; refine Finset.mem_sdiff.mpr ⟨htK hz, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
            · right; right; right; intro z hz; refine Finset.mem_sdiff.mpr ⟨htK hz, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
          have hcard_le2 : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t ⊆ K \ ({x, y} : Finset V) → False := by
            intro x hx y hy hxy hsub
            have hxyK : ({x, y} : Finset V) ⊆ K := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hle := Finset.card_le_card hsub
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxyK, Finset.card_pair hxy, hK4] at hle
            omega
          rcases hsub2 with hs | hs | hs | hs
          · exact hcard_le2 a haK c hcK hca.symm hs
          · exact hcard_le2 a haK d hdK hda.symm hs
          · exact hcard_le2 b hbK c hcK hcb.symm hs
          · exact hcard_le2 b hbK d hdK hdb.symm hs
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hcd_in.1
        · exact hcd_in.2
    · exact Finset.Subset.trans hRK_ab (by intro e he; simp [BK, Finset.mem_singleton.mp he])
    · dsimp only [PK, BK]
      rw [Finset.card_pair hab_ne_cd, Finset.card_singleton]
    · intro P' hP'sub hP'disj
      dsimp only [PK]; rw [Finset.card_singleton]
      exact pack_card_le_one_of_card_four hK4 hP'sub hP'disj
    · intro B' hB'sub hB'cov
      dsimp only [BK]; rw [Finset.card_pair hab_ne_cd]
      exact cover_card_ge_two_of_card_four hK4 hB'sub hB'cov
  · -- Case K.card = 5
    -- Packing: pick v3, v4 ∈ K \ (AK.biUnion id ∪ {v0}), and remaining v1, v2 ∈ K \ {v0, v3, v4}
    let U : Finset V := AK.biUnion id ∪ {v0}
    have hU_sub : U ⊆ K := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨e, he, hze⟩
        exact (Finset.mem_powersetCard.mp (hAK_sub he)).1 hze
      · rw [Finset.mem_singleton.mp h2]; exact hv0K
    have hW_card : 2 ≤ (K \ U).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub, hK5]
      dsimp only [U]; omega
    obtain ⟨v3, hv3W, v4, hv4W, hv34⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ U).card)
    have hv3K : v3 ∈ K := (Finset.mem_sdiff.mp hv3W).1
    have hv4K : v4 ∈ K := (Finset.mem_sdiff.mp hv4W).1
    have hv3U : v3 ∉ U := (Finset.mem_sdiff.mp hv3W).2
    have hv4U : v4 ∉ U := (Finset.mem_sdiff.mp hv4W).2
    have hv03 : v0 ≠ v3 := fun h => hv3U (Finset.mem_union_right _ (by simp [h]))
    have hv04 : v0 ≠ v4 := fun h => hv4U (Finset.mem_union_right _ (by simp [h]))
    have h034_sub : ({v0, v3, v4} : Finset V) ⊆ K := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h034_card : ({v0, v3, v4} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv34]
      simp [hv03, hv04]
    have hrem12 : (K \ ({v0, v3, v4} : Finset V)).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h034_sub, h034_card, hK5]
    obtain ⟨v1, v2, hv12, hv12_eq⟩ := Finset.card_eq_two.mp hrem12
    have hv1_mem : v1 ∈ K \ ({v0, v3, v4} : Finset V) := by rw [hv12_eq]; simp
    have hv2_mem : v2 ∈ K \ ({v0, v3, v4} : Finset V) := by rw [hv12_eq]; simp
    have hv1K : v1 ∈ K := (Finset.mem_sdiff.mp hv1_mem).1
    have hv2K : v2 ∈ K := (Finset.mem_sdiff.mp hv2_mem).1
    have hv1_not : v1 ∉ ({v0, v3, v4} : Finset V) := (Finset.mem_sdiff.mp hv1_mem).2
    have hv2_not : v2 ∉ ({v0, v3, v4} : Finset V) := (Finset.mem_sdiff.mp hv2_mem).2
    have hv10 : v1 ≠ v0 := fun h => hv1_not (by simp [h])
    have hv13 : v1 ≠ v3 := fun h => hv1_not (by simp [h])
    have hv14 : v1 ≠ v4 := fun h => hv1_not (by simp [h])
    have hv20 : v2 ≠ v0 := fun h => hv2_not (by simp [h])
    have hv23 : v2 ≠ v3 := fun h => hv2_not (by simp [h])
    have hv24 : v2 ≠ v4 := fun h => hv2_not (by simp [h])
    let t1 : Finset V := {v0, v3, v4}
    let t2 : Finset V := {v1, v2, v3}
    have ht2_card : t2.card = 3 := by
      dsimp only [t2]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv23]
      simp [hv12, hv13]
    have ht12_ne : t1 ≠ t2 := by
      intro heq
      have : v0 ∈ t2 := by rw [← heq]; simp [t1]
      simp only [t2, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hv10 rfl
      · exact hv20 rfl
      · exact hv03 rfl
    have ht12_inter : t1 ∩ t2 = {v3} := by
      ext z; simp only [t1, t2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩
        · rcases h2 with rfl | rfl | rfl
          · exact False.elim (hv10 rfl)
          · exact False.elim (hv20 rfl)
          · exact False.elim (hv03 rfl)
        · rfl
        · rcases h2 with rfl | rfl | rfl
          · exact False.elim (hv14 rfl)
          · exact False.elim (hv24 rfl)
          · exact False.elim (hv34 rfl)
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    let PK : Finset (Finset V) := {t1, t2}
    -- Cover: split K \ {a, b} = {c, d, e} and take {{a, b}, {c, d}, {c, e}, {d, e}}
    have hsub_ab : ({a, b} : Finset V) ⊆ K := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hrem3 : (K \ ({a, b} : Finset V)).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ab, Finset.card_pair hab, hK5]
    obtain ⟨c, d, e, hcd, hce, hde, hcde_eq⟩ := Finset.card_eq_three.mp hrem3
    have hc_mem : c ∈ K \ ({a, b} : Finset V) := by rw [hcde_eq]; simp
    have hd_mem : d ∈ K \ ({a, b} : Finset V) := by rw [hcde_eq]; simp
    have he_mem : e ∈ K \ ({a, b} : Finset V) := by rw [hcde_eq]; simp
    have hcK : c ∈ K := (Finset.mem_sdiff.mp hc_mem).1
    have hdK : d ∈ K := (Finset.mem_sdiff.mp hd_mem).1
    have heK : e ∈ K := (Finset.mem_sdiff.mp he_mem).1
    have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
    have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
    have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
    have hdb : d ≠ b := fun h => (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
    have hea : e ≠ a := fun h => (Finset.mem_sdiff.mp he_mem).2 (by simp [h])
    have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp he_mem).2 (by simp [h])
    let BK : Finset (Finset V) := {{a, b}, {c, d}, {c, e}, {d, e}}
    have hBK_card : BK.card = 4 := by
      dsimp only [BK]
      have h1 : ({a, b} : Finset V) ∉ ({({c, d} : Finset V), {c, e}, {d, e}} : Finset (Finset V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (heq | heq | heq)
        · have : a ∈ ({c, d} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> [exact hca rfl; exact hda rfl]
        · have : a ∈ ({c, e} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> [exact hca rfl; exact hea rfl]
        · have : a ∈ ({d, e} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> [exact hda rfl; exact hea rfl]
      have h2 : ({c, d} : Finset V) ∉ ({({c, e} : Finset V), {d, e}} : Finset (Finset V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (heq | heq)
        · have : d ∈ ({c, e} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> [exact hcd rfl; exact hde rfl]
        · have : c ∈ ({d, e} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> [exact hcd rfl; exact hce rfl]
      have h3 : ({c, e} : Finset V) ≠ {d, e} := by
        intro heq
        have : c ∈ ({d, e} : Finset V) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> [exact hcd rfl; exact hce rfl]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
    refine ⟨PK, BK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [PK, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_powersetCard.mpr ⟨h034_sub, h034_card⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, ht2_card⟩
        intro z hz; simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    · intro t ht u hu htu
      simp only [PK, Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact False.elim (htu rfl)
      · rw [ht12_inter, Finset.card_singleton]
      · rw [Finset.inter_comm, ht12_inter, Finset.card_singleton]
      · exact False.elim (htu rfl)
    · intro t ht
      simp only [PK, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rw [Finset.disjoint_left]
        intro f hf1 hfAK
        have hf_sub := (Finset.mem_powersetCard.mp hf1).1
        have hf_card := (Finset.mem_powersetCard.mp hf1).2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hf_card
        have hx : x ∈ t1 := hf_sub (by simp)
        have hy : y ∈ t1 := hf_sub (by simp)
        have hmemU : ∀ z ∈ ({x, y} : Finset V), z ∈ U := fun z hz =>
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨{x, y}, hfAK, hz⟩)
        simp only [t1, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx0 | hx3 | hx4
        · rcases hy with hy0 | hy3 | hy4
          · exact hxy (hx0.trans hy0.symm)
          · exact hv3U (hy3 ▸ hmemU y (by simp))
          · exact hv4U (hy4 ▸ hmemU y (by simp))
        · exact hv3U (hx3 ▸ hmemU x (by simp))
        · exact hv4U (hx4 ▸ hmemU x (by simp))
      · rw [Finset.disjoint_left]
        intro f hf2 hfAK
        have hv0_in : v0 ∈ t2 := (Finset.mem_powersetCard.mp hf2).1 (hv0_hit f hfAK)
        simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hv0_in
        rcases hv0_in with rfl | rfl | rfl
        · exact hv10 rfl
        · exact hv20 rfl
        · exact hv03 rfl
    · intro f hf
      simp only [BK, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact Finset.mem_powersetCard.mpr ⟨hsub_ab, Finset.card_pair hab⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hcd⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hce⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hde⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    · intro t ht
      have htK := (Finset.mem_powersetCard.mp ht).1
      have ht3 := (Finset.mem_powersetCard.mp ht).2
      by_cases hab_in : a ∈ t ∧ b ∈ t
      · refine ⟨{a, b}, by simp [BK], ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hab_in.1
        · exact hab_in.2
      · have hpart : t = (t ∩ ({a, b} : Finset V)) ∪ (t ∩ (K \ ({a, b} : Finset V))) := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · intro hzt
            by_cases hzab : z ∈ ({a, b} : Finset V)
            · exact Or.inl ⟨hzt, hzab⟩
            · exact Or.inr ⟨hzt, htK hzt, hzab⟩
          · rintro (⟨hzt, _⟩ | ⟨hzt, _⟩) <;> exact hzt
        have hdisj : Disjoint (t ∩ ({a, b} : Finset V)) (t ∩ (K \ ({a, b} : Finset V))) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        have hlt_ab : (t ∩ ({a, b} : Finset V)).card ≤ 1 := by
          by_contra hge2
          have hle2 : (t ∩ ({a, b} : Finset V)).card ≤ 2 := by
            calc (t ∩ ({a, b} : Finset V)).card ≤ ({a, b} : Finset V).card :=
                  Finset.card_le_card Finset.inter_subset_right
              _ = 2 := Finset.card_pair hab
          have heq2 : (t ∩ ({a, b} : Finset V)).card = ({a, b} : Finset V).card := by
            rw [Finset.card_pair hab]; omega
          have heq_set : t ∩ ({a, b} : Finset V) = {a, b} :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have ha_in : a ∈ t := (Finset.mem_inter.mp (by rw [heq_set]; simp)).1
          have hb_in : b ∈ t := (Finset.mem_inter.mp (by rw [heq_set]; simp)).1
          exact hab_in ⟨ha_in, hb_in⟩
        have hge2_cde : 2 ≤ (t ∩ ({c, d, e} : Finset V)).card := by
          have hcard_eq : t.card = (t ∩ ({a, b} : Finset V)).card + (t ∩ (K \ ({a, b} : Finset V))).card := by
            conv_lhs => rw [hpart]
            exact Finset.card_union_of_disjoint hdisj
          rw [hcde_eq] at hcard_eq
          omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (t ∩ ({c, d, e} : Finset V)).card)
        have hxt : x ∈ t := (Finset.mem_inter.mp hx).1
        have hyt : y ∈ t := (Finset.mem_inter.mp hy).1
        have hx3 : x ∈ ({c, d, e} : Finset V) := (Finset.mem_inter.mp hx).2
        have hy3 : y ∈ ({c, d, e} : Finset V) := (Finset.mem_inter.mp hy).2
        have hxy_sub : ({x, y} : Finset V) ⊆ t := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hxy_in_BK : ({x, y} : Finset V) ∈ BK := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 hy3
          rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
          · exact False.elim (hxy rfl)
          · simp [BK]
          · simp [BK]
          · rw [Finset.pair_comm]; simp [BK]
          · exact False.elim (hxy rfl)
          · simp [BK]
          · rw [Finset.pair_comm]; simp [BK]
          · rw [Finset.pair_comm]; simp [BK]
          · exact False.elim (hxy rfl)
        exact ⟨{x, y}, hxy_in_BK, hxy_sub⟩
    · exact Finset.Subset.trans hRK_ab (by intro f hf; simp [BK, Finset.mem_singleton.mp hf])
    · rw [hBK_card]; dsimp only [PK]; rw [Finset.card_pair ht12_ne]
    · intro P' hP'sub hP'disj
      dsimp only [PK]; rw [Finset.card_pair ht12_ne]
      exact pack_card_le_two_of_card_five hK5 hP'sub hP'disj
    · intro B' hB'sub hB'cov
      rw [hBK_card]
      exact cover_card_ge_four_of_card_five hK5 hB'sub hB'cov

end LocalHelpers

section BasicDefs

variable {V : Type} [Fintype V] [DecidableEq V]

private def tri (D : Finset (Finset V)) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

private def pack (D P : Finset (Finset V)) : Prop :=
  P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)

private def cover (D B : Finset (Finset V)) : Prop :=
  B ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t)

private def opt (D P B : Finset (Finset V)) : Prop :=
  pack D P ∧ cover D B ∧
  (∀ P', pack D P' → P'.card ≤ P.card) ∧ (∀ B', cover D B' → B.card ≤ B'.card)

private def blocks (D L : Finset (Finset V)) : Prop :=
  (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
  (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
  (∀ t ∈ tri D, ∃ K ∈ L, t ⊆ K)

private lemma main_proof (E L A R : Finset (Finset V))
    (hE : ∀ e ∈ E, e.card = 2)
    (hblocks : blocks E L)
    (_hA : A ⊆ E) (hR : R ⊆ E)
    (hR_in : ∀ e ∈ R, ∃ K ∈ L, e ⊆ K)
    (hR_one : ∀ K ∈ L, (R ∩ K.powersetCard 2).card ≤ 1)
    (hA_cond : ∀ K ∈ L, (A ∩ K.powersetCard 2).card ≤ 2 ∧
      ∀ e ∈ A ∩ K.powersetCard 2, ∀ f ∈ A ∩ K.powersetCard 2, (e ∩ f).Nonempty) :
    (∀ K ∈ L, ∀ x : V, x ∉ K → (K.filter (fun y => ({x, y} : Finset V) ∈ E)).card ≤ 1) ∧
    ∃ P B : Finset (Finset V), opt E P B ∧ B.card = 2 * P.card ∧
      R ⊆ B ∧ (∀ t ∈ P, Disjoint (t.powersetCard 2) A) := by
  classical
  obtain ⟨hL_cliques, hL_inter, hL_tri⟩ := hblocks
  -- Part 1: Outside vertex has at most 1 neighbor in each block K
  have hpart1 : ∀ K ∈ L, ∀ x : V, x ∉ K →
      (K.filter (fun y => ({x, y} : Finset V) ∈ E)).card ≤ 1 := by
    intro K hK x hxK
    by_contra hgt
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.filter (fun y => ({x, y} : Finset V) ∈ E)).card)
    have hy1K : y₁ ∈ K := (Finset.mem_filter.mp hy₁).1
    have hy2K : y₂ ∈ K := (Finset.mem_filter.mp hy₂).1
    have hxy1 : ({x, y₁} : Finset V) ∈ E := (Finset.mem_filter.mp hy₁).2
    have hxy2 : ({x, y₂} : Finset V) ∈ E := (Finset.mem_filter.mp hy₂).2
    have hxy1_ne : x ≠ y₁ := fun h => hxK (h ▸ hy1K)
    have hxy2_ne : x ≠ y₂ := fun h => hxK (h ▸ hy2K)
    have hy12_E : ({y₁, y₂} : Finset V) ∈ E := by
      apply (hL_cliques K hK).2
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hy12⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    let t : Finset V := {x, y₁, y₂}
    have ht_card : t.card = 3 := by
      dsimp only [t]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hy12]
      simp [hxy1_ne, hxy2_ne]
    have ht_tri : t ∈ tri E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht_card⟩, ?_⟩
      intro e he
      have he_sub := (Finset.mem_powersetCard.mp he).1
      have he_card := (Finset.mem_powersetCard.mp he).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he_card
      have hu : u ∈ t := he_sub (by simp)
      have hv : v ∈ t := he_sub (by simp)
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact False.elim (huv rfl)
      · exact hxy1
      · exact hxy2
      · rwa [Finset.pair_comm]
      · exact False.elim (huv rfl)
      · exact hy12_E
      · rwa [Finset.pair_comm]
      · rwa [Finset.pair_comm]
      · exact False.elim (huv rfl)
    obtain ⟨W, hWL, htW⟩ := hL_tri t ht_tri
    have hKW : K ≠ W := fun h => hxK (h ▸ htW (by simp [t]))
    have hsub_inter : ({y₁, y₂} : Finset V) ⊆ K ∩ W := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hy1K, htW (by simp [t])⟩
      · exact Finset.mem_inter.mpr ⟨hy2K, htW (by simp [t])⟩
    have hle := Finset.card_le_card hsub_inter
    rw [Finset.card_pair hy12] at hle
    have hinter := hL_inter K hK W hWL hKW
    omega
  -- Part 2: Disjointness of block edges and triangles, then glue local choices
  have hpw_edges : (L : Set (Finset V)).PairwiseDisjoint (fun K => K.powersetCard 2) := by
    intro K hK W hW hKW
    exact disjoint_edges_of_pack (hL_inter K hK W hW hKW)
  have hpw_tris : (L : Set (Finset V)).PairwiseDisjoint (fun K => K.powersetCard 3) := by
    intro K hK W hW hKW
    change Disjoint (K.powersetCard 3) (W.powersetCard 3)
    rw [Finset.disjoint_left]
    intro t htK htW
    have hsub : t ⊆ K ∩ W := Finset.subset_inter (Finset.mem_powersetCard.mp htK).1 (Finset.mem_powersetCard.mp htW).1
    have hle := Finset.card_le_card hsub
    rw [(Finset.mem_powersetCard.mp htK).2] at hle
    have hinter := hL_inter K hK W hW hKW
    omega
  have htri_eq : tri E = L.biUnion (fun K => K.powersetCard 3) := by
    ext t
    simp only [Finset.mem_biUnion]
    constructor
    · intro ht
      obtain ⟨K, hKL, htK⟩ := hL_tri t ht
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
      exact ⟨K, hKL, Finset.mem_powersetCard.mpr ⟨htK, ht3⟩⟩
    · rintro ⟨K, hKL, htK⟩
      have ht_sub := (Finset.mem_powersetCard.mp htK).1
      have ht3 := (Finset.mem_powersetCard.mp htK).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht3⟩, ?_⟩
      intro e he
      have he_sub := (Finset.mem_powersetCard.mp he).1
      have he2 := (Finset.mem_powersetCard.mp he).2
      exact (hL_cliques K hKL).2 (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans he_sub ht_sub, he2⟩)
  -- Choose local optimal (PK, BK) for each K ∈ L
  have hchoice : ∀ K : Finset V, ∃ pair : Finset (Finset V) × Finset (Finset V),
      K ∈ L →
        pair.1 ⊆ K.powersetCard 3 ∧
        (∀ t ∈ pair.1, ∀ u ∈ pair.1, t ≠ u → (t ∩ u).card ≤ 1) ∧
        (∀ t ∈ pair.1, Disjoint (t.powersetCard 2) (A ∩ K.powersetCard 2)) ∧
        pair.2 ⊆ K.powersetCard 2 ∧
        (∀ t ∈ K.powersetCard 3, ∃ e ∈ pair.2, e ⊆ t) ∧
        (R ∩ K.powersetCard 2) ⊆ pair.2 ∧
        pair.2.card = 2 * pair.1.card ∧
        (∀ P', P' ⊆ K.powersetCard 3 → (∀ t ∈ P', ∀ u ∈ P', t ≠ u → (t ∩ u).card ≤ 1) → P'.card ≤ pair.1.card) ∧
        (∀ B', B' ⊆ K.powersetCard 2 → (∀ t ∈ K.powersetCard 3, ∃ e ∈ B', e ⊆ t) → pair.2.card ≤ B'.card) := by
    intro K
    by_cases hKL : K ∈ L
    · obtain ⟨PK, BK, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        local_block_choice K (A ∩ K.powersetCard 2) (R ∩ K.powersetCard 2)
          (hL_cliques K hKL).1 Finset.inter_subset_right Finset.inter_subset_right
          (hR_one K hKL) (hA_cond K hKL).1 (hA_cond K hKL).2
      exact ⟨(PK, BK), fun _ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    · exact ⟨(∅, ∅), fun h => False.elim (hKL h)⟩
  let PK : Finset V → Finset (Finset V) := fun K => (Classical.choose (hchoice K)).1
  let BK : Finset V → Finset (Finset V) := fun K => (Classical.choose (hchoice K)).2
  have hspec : ∀ K ∈ L,
      PK K ⊆ K.powersetCard 3 ∧
      (∀ t ∈ PK K, ∀ u ∈ PK K, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ PK K, Disjoint (t.powersetCard 2) (A ∩ K.powersetCard 2)) ∧
      BK K ⊆ K.powersetCard 2 ∧
      (∀ t ∈ K.powersetCard 3, ∃ e ∈ BK K, e ⊆ t) ∧
      (R ∩ K.powersetCard 2) ⊆ BK K ∧
      (BK K).card = 2 * (PK K).card ∧
      (∀ P', P' ⊆ K.powersetCard 3 → (∀ t ∈ P', ∀ u ∈ P', t ≠ u → (t ∩ u).card ≤ 1) → P'.card ≤ (PK K).card) ∧
      (∀ B', B' ⊆ K.powersetCard 2 → (∀ t ∈ K.powersetCard 3, ∃ e ∈ B', e ⊆ t) → (BK K).card ≤ B'.card) :=
    fun K hKL => Classical.choose_spec (hchoice K) hKL
  let P : Finset (Finset V) := L.biUnion PK
  let B : Finset (Finset V) := L.biUnion BK
  have hpw_PK : (L : Set (Finset V)).PairwiseDisjoint PK := by
    intro K hK W hW hKW
    exact (hpw_tris hK hW hKW).mono (hspec K hK).1 (hspec W hW).1
  have hpw_BK : (L : Set (Finset V)).PairwiseDisjoint BK := by
    intro K hK W hW hKW
    exact (hpw_edges hK hW hKW).mono (hspec K hK).2.2.2.1 (hspec W hW).2.2.2.1
  have hP_card : P.card = ∑ K ∈ L, (PK K).card := Finset.card_biUnion hpw_PK
  have hB_card : B.card = ∑ K ∈ L, (BK K).card := Finset.card_biUnion hpw_BK
  -- Check all properties of (P, B)
  have hP_pack : pack E P := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨K, hKL, htK⟩
      rw [htri_eq]
      exact Finset.mem_biUnion.mpr ⟨K, hKL, (hspec K hKL).1 htK⟩
    · intro t ht u hu htu
      rcases Finset.mem_biUnion.mp ht with ⟨K, hKL, htK⟩
      rcases Finset.mem_biUnion.mp hu with ⟨W, hWL, huW⟩
      by_cases hKW : K = W
      · subst hKW
        exact (hspec K hKL).2.1 t htK u huW htu
      · have hsub : t ∩ u ⊆ K ∩ W :=
          Finset.inter_subset_inter
            (Finset.mem_powersetCard.mp ((hspec K hKL).1 htK)).1
            (Finset.mem_powersetCard.mp ((hspec W hWL).1 huW)).1
        exact le_trans (Finset.card_le_card hsub) (hL_inter K hKL W hWL hKW)
  have hB_cov : cover E B := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨K, hKL, heK⟩
      exact (hL_cliques K hKL).2 ((hspec K hKL).2.2.2.1 heK)
    · intro t ht
      rw [htri_eq] at ht
      rcases Finset.mem_biUnion.mp ht with ⟨K, hKL, htK⟩
      obtain ⟨e, heBK, het⟩ := (hspec K hKL).2.2.2.2.1 t htK
      exact ⟨e, Finset.mem_biUnion.mpr ⟨K, hKL, heBK⟩, het⟩
  have hP_max : ∀ P', pack E P' → P'.card ≤ P.card := by
    intro P' hP'
    have hdecomp : P' = L.biUnion (fun K => P' ∩ K.powersetCard 3) := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro ht
        have htri := hP'.1 ht
        rw [htri_eq] at htri
        rcases Finset.mem_biUnion.mp htri with ⟨K, hKL, htK⟩
        exact ⟨K, hKL, ht, htK⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    have hpw' : (L : Set (Finset V)).PairwiseDisjoint (fun K => P' ∩ K.powersetCard 3) := by
      intro K hK W hW hKW
      exact (hpw_tris hK hW hKW).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hdecomp, Finset.card_biUnion hpw', hP_card]
    refine Finset.sum_le_sum ?_
    intro K hKL
    refine (hspec K hKL).2.2.2.2.2.2.2.1 (P' ∩ K.powersetCard 3) Finset.inter_subset_right ?_
    intro t ht u hu htu
    exact hP'.2 t (Finset.mem_inter.mp ht).1 u (Finset.mem_inter.mp hu).1 htu
  have hB_min : ∀ B', cover E B' → B.card ≤ B'.card := by
    intro B' hB'
    have hpw' : (L : Set (Finset V)).PairwiseDisjoint (fun K => B' ∩ K.powersetCard 2) := by
      intro K hK W hW hKW
      exact (hpw_edges hK hW hKW).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsub' : L.biUnion (fun K => B' ∩ K.powersetCard 2) ⊆ B' := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨_, _, heK⟩
      exact (Finset.mem_inter.mp heK).1
    have hsum_le : ∑ K ∈ L, (BK K).card ≤ ∑ K ∈ L, (B' ∩ K.powersetCard 2).card := by
      refine Finset.sum_le_sum ?_
      intro K hKL
      refine (hspec K hKL).2.2.2.2.2.2.2.2 (B' ∩ K.powersetCard 2) Finset.inter_subset_right ?_
      intro t htK
      have ht_tri : t ∈ tri E := by
        rw [htri_eq]; exact Finset.mem_biUnion.mpr ⟨K, hKL, htK⟩
      obtain ⟨e, heB', het⟩ := hB'.2 t ht_tri
      have he2 : e.card = 2 := hE e (hB'.1 heB')
      have he_subK : e ⊆ K := Finset.Subset.trans het (Finset.mem_powersetCard.mp htK).1
      exact ⟨e, Finset.mem_inter.mpr ⟨heB', Finset.mem_powersetCard.mpr ⟨he_subK, he2⟩⟩, het⟩
    calc B.card
        = ∑ K ∈ L, (BK K).card := hB_card
      _ ≤ ∑ K ∈ L, (B' ∩ K.powersetCard 2).card := hsum_le
      _ = (L.biUnion (fun K => B' ∩ K.powersetCard 2)).card := (Finset.card_biUnion hpw').symm
      _ ≤ B'.card := Finset.card_le_card hsub'
  have hcard_eq : B.card = 2 * P.card := by
    rw [hB_card, hP_card, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro K hKL
    exact (hspec K hKL).2.2.2.2.2.2.1
  have hR_sub_B : R ⊆ B := by
    intro e heR
    obtain ⟨K, hKL, heK⟩ := hR_in e heR
    have he2 : e.card = 2 := hE e (hR heR)
    have he_int : e ∈ R ∩ K.powersetCard 2 :=
      Finset.mem_inter.mpr ⟨heR, Finset.mem_powersetCard.mpr ⟨heK, he2⟩⟩
    exact Finset.mem_biUnion.mpr ⟨K, hKL, (hspec K hKL).2.2.2.2.2.1 he_int⟩
  have hP_avoid_A : ∀ t ∈ P, Disjoint (t.powersetCard 2) A := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨K, hKL, htPK⟩
    have ht_subK : t ⊆ K := (Finset.mem_powersetCard.mp ((hspec K hKL).1 htPK)).1
    have hdisj := (hspec K hKL).2.2.1 t htPK
    rw [Finset.disjoint_left] at hdisj ⊢
    intro e het heA
    have heK2 : e ∈ K.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.mem_powersetCard.mp het).1 ht_subK,
        (Finset.mem_powersetCard.mp het).2⟩
    exact hdisj het (Finset.mem_inter.mpr ⟨heA, heK2⟩)
  exact ⟨hpart1, P, B, ⟨hP_pack, hB_cov, hP_max, hB_min⟩, hcard_eq, hR_sub_B, hP_avoid_A⟩

end BasicDefs

end Conjectures.Erdos.TuzaBlockFlexibleOptimaAux

theorem Conjectures.Erdos.TuzaBlockFlexibleOptima : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E L A R : Finset (Finset V)),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let pack := fun (D P : Finset (Finset V)) =>
      P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    let cover := fun (D B : Finset (Finset V)) =>
      B ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t)
    let opt := fun (D P B : Finset (Finset V)) =>
      pack D P ∧ cover D B ∧
      (∀ P', pack D P' → P'.card ≤ P.card) ∧ (∀ B', cover D B' → B.card ≤ B'.card)
    let blocks := fun (D L : Finset (Finset V)) =>
      (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
      (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
      (∀ t ∈ tri D, ∃ K ∈ L, t ⊆ K)
    (∀ e ∈ E, e.card = 2) →
    blocks E L →
    A ⊆ E → R ⊆ E →
    (∀ e ∈ R, ∃ K ∈ L, e ⊆ K) →
    (∀ K ∈ L, (R ∩ K.powersetCard 2).card ≤ 1) →
    (∀ K ∈ L, (A ∩ K.powersetCard 2).card ≤ 2 ∧
      ∀ e ∈ A ∩ K.powersetCard 2, ∀ f ∈ A ∩ K.powersetCard 2, (e ∩ f).Nonempty) →
    (∀ K ∈ L, ∀ x : V, x ∉ K → (K.filter (fun y => ({x, y} : Finset V) ∈ E)).card ≤ 1) ∧
    ∃ P B : Finset (Finset V), opt E P B ∧ B.card = 2 * P.card ∧
      R ⊆ B ∧ (∀ t ∈ P, Disjoint (t.powersetCard 2) A)) := by
  classical
  intro V _ _ E L A R
  dsimp only
  exact Conjectures.Erdos.TuzaBlockFlexibleOptimaAux.main_proof E L A R
