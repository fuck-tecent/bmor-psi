import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

open Finset
open scoped BigOperators Classical

namespace FonDerFlaassTripartiteAux

private lemma choose_two_int (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private lemma choose_three_int (k : ℕ) :
    (6 : ℤ) * (k.choose 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose_two_int k
    calc
      (6 : ℤ) * ((k.choose 2 + k.choose 3 : ℕ) : ℤ)
          = 3 * ((2 : ℤ) * (k.choose 2 : ℤ)) + (6 : ℤ) * (k.choose 3 : ℤ) := by
            push_cast
            ring
      _ = 3 * ((k : ℤ) * ((k : ℤ) - 1)) + (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
            rw [h2, ih]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) * (((k + 1 : ℕ) : ℤ) - 2) := by
            push_cast
            ring

private theorem part1_k4_free (N : ℕ) (Γ : Fin N → Fin N → Prop)
    (hirr : ∀ u, ¬ Γ u u)
    (hasym : ∀ u v, Γ u v → ¬ Γ v u)
    (hnoC4 : ¬ ∃ a b c d : Fin N, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b)
    (S : Finset (Fin N)) (hScard : S.card = 4)
    (hsub : S.powersetCard 3 ⊆
      ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
        (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))) : False := by
  let outS : Fin N → Finset (Fin N) := fun u => S.filter (fun v => Γ u v)
  let inS : Fin N → Finset (Fin N) := fun u => S.filter (fun v => Γ v u)
  let adjS : Fin N → Finset (Fin N) := fun u => S.filter (fun v => Γ u v ∨ Γ v u)
  have hmem_FDF : ∀ e, e ∈ S.powersetCard 3 →
      (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
      (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w) := by
    intro e he
    have hf := hsub he
    exact (Finset.mem_filter.mp hf).2
  have hout_uniq : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, Γ u v → Γ u w → v = w := by
    intro u hu v hv w hw huv huw
    by_contra hvw
    have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
    have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
    let e : Finset (Fin N) := {u, v, w}
    have he_sub : e ⊆ S := by
      intro x hx
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have he_card : e.card = 3 := by
      dsimp [e]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw]
      · simp [huv_ne, huw_ne]
    have he_mem : e ∈ S.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨he_sub, he_card⟩
    have hcond := (hmem_FDF e he_mem).2
    exact hvw (hcond u (by simp [e]) v (by simp [e]) w (by simp [e]) huv huw)
  have hout_le : ∀ u ∈ S, (outS u).card ≤ 1 := by
    intro u hu
    refine Finset.card_le_one.mpr ?_
    intro v hv w hw
    simp only [outS, Finset.mem_filter] at hv hw
    exact hout_uniq u hu v hv.1 w hw.1 hv.2 hw.2
  have hadj_ge : ∀ u ∈ S, 2 ≤ (adjS u).card := by
    intro u hu
    have herase_card : (S.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu, hScard]
    have herase_ne : (S.erase u).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := herase_ne
    have hp_ne : p ≠ u := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ S := (Finset.mem_erase.mp hp).2
    have hSp_mem : S.erase p ∈ S.powersetCard 3 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset p S, ?_⟩
      rw [Finset.card_erase_of_mem hp_mem, hScard]
    obtain ⟨q1, hq1_mem, hq1_adj⟩ := (hmem_FDF (S.erase p) hSp_mem).1 u
      (Finset.mem_erase.mpr ⟨hp_ne.symm, hu⟩)
    have hq1_S : q1 ∈ S := Finset.mem_of_mem_erase hq1_mem
    have hq1_ne_u : q1 ≠ u := by
      intro h
      subst h
      rcases hq1_adj with h | h <;> exact hirr q1 h
    have hSq1_mem : S.erase q1 ∈ S.powersetCard 3 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset q1 S, ?_⟩
      rw [Finset.card_erase_of_mem hq1_S, hScard]
    obtain ⟨q2, hq2_mem, hq2_adj⟩ := (hmem_FDF (S.erase q1) hSq1_mem).1 u
      (Finset.mem_erase.mpr ⟨hq1_ne_u.symm, hu⟩)
    have hq2_ne_q1 : q2 ≠ q1 := (Finset.mem_erase.mp hq2_mem).1
    have hq2_S : q2 ∈ S := Finset.mem_of_mem_erase hq2_mem
    have hpair_sub : ({q1, q2} : Finset (Fin N)) ⊆ adjS u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hq1_S, hq1_adj⟩
      · exact Finset.mem_filter.mpr ⟨hq2_S, hq2_adj⟩
    have hpair_card : ({q1, q2} : Finset (Fin N)).card = 2 := by
      rw [Finset.card_pair hq2_ne_q1.symm]
    calc
      2 = ({q1, q2} : Finset (Fin N)).card := hpair_card.symm
      _ ≤ (adjS u).card := Finset.card_le_card hpair_sub
  have hadj_eq : ∀ u ∈ S, (adjS u).card = (outS u).card + (inS u).card := by
    intro u _
    have hunion : adjS u = outS u ∪ inS u := by
      ext v
      simp only [adjS, outS, inS, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (outS u) (inS u) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [outS, inS, Finset.mem_filter] at hv1 hv2
      exact hasym u v hv1.2 hv2.2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hshake : ∑ u ∈ S, (outS u).card = ∑ u ∈ S, (inS u).card := by
    simp only [outS, inS, Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum_out_le : ∑ u ∈ S, (outS u).card ≤ 4 := by
    calc
      ∑ u ∈ S, (outS u).card ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum hout_le
      _ = S.card := by simp
      _ = 4 := hScard
  have hsum_adj_ge : 8 ≤ ∑ u ∈ S, ((outS u).card + (inS u).card) := by
    calc
      8 = ∑ _u ∈ S, 2 := by simp [hScard]
      _ ≤ ∑ u ∈ S, (adjS u).card := Finset.sum_le_sum hadj_ge
      _ = ∑ u ∈ S, ((outS u).card + (inS u).card) := Finset.sum_congr rfl hadj_eq
  have hsum_out_eq : ∑ u ∈ S, (outS u).card = 4 := by
    rw [Finset.sum_add_distrib, ← hshake] at hsum_adj_ge
    omega
  have hsum_in_eq : ∑ u ∈ S, (inS u).card = 4 := by
    rw [← hshake, hsum_out_eq]
  have hout_eq_one : ∀ u ∈ S, (outS u).card = 1 := by
    intro u hu
    have hle := hout_le u hu
    have hrest : ∑ x ∈ S.erase u, (outS x).card ≤ 3 := by
      calc
        ∑ x ∈ S.erase u, (outS x).card ≤ ∑ _x ∈ S.erase u, 1 :=
          Finset.sum_le_sum (fun x hx => hout_le x (Finset.mem_of_mem_erase hx))
        _ = (S.erase u).card := by simp
        _ = 3 := by rw [Finset.card_erase_of_mem hu, hScard]
    have hsplit : (outS u).card + ∑ x ∈ S.erase u, (outS x).card = 4 := by
      rw [Finset.add_sum_erase S (fun x => (outS x).card) hu, hsum_out_eq]
    omega
  have hin_ge_one : ∀ u ∈ S, 1 ≤ (inS u).card := by
    intro u hu
    have h1 := hadj_ge u hu
    have h2 := hadj_eq u hu
    have h3 := hout_eq_one u hu
    omega
  have hin_eq_one : ∀ u ∈ S, (inS u).card = 1 := by
    intro u hu
    have hge := hin_ge_one u hu
    have hrest : 3 ≤ ∑ x ∈ S.erase u, (inS x).card := by
      calc
        3 = (S.erase u).card := by rw [Finset.card_erase_of_mem hu, hScard]
        _ = ∑ _x ∈ S.erase u, 1 := by simp
        _ ≤ ∑ x ∈ S.erase u, (inS x).card :=
          Finset.sum_le_sum (fun x hx => hin_ge_one x (Finset.mem_of_mem_erase hx))
    have hsplit : (inS u).card + ∑ x ∈ S.erase u, (inS x).card = 4 := by
      rw [Finset.add_sum_erase S (fun x => (inS x).card) hu, hsum_in_eq]
    omega
  have hout_ex : ∀ u ∈ S, ∃ v ∈ S, Γ u v := by
    intro u hu
    have hpos : 0 < (outS u).card := by rw [hout_eq_one u hu]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  have hin_uniq : ∀ v ∈ S, ∀ u ∈ S, ∀ w ∈ S, Γ u v → Γ w v → u = w := by
    intro v hv u hu w hw huv hwv
    have hle : (inS v).card ≤ 1 := by rw [hin_eq_one v hv]
    exact Finset.card_le_one.mp hle u (Finset.mem_filter.mpr ⟨hu, huv⟩)
      w (Finset.mem_filter.mpr ⟨hw, hwv⟩)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hSne
  obtain ⟨b, hb, hab⟩ := hout_ex a ha
  have hab_ne : a ≠ b := fun h => hirr a (h ▸ hab)
  obtain ⟨c, hc, hbc⟩ := hout_ex b hb
  have hbc_ne : b ≠ c := fun h => hirr b (h ▸ hbc)
  have hac_ne : a ≠ c := fun h => hasym a b hab (h ▸ hbc)
  obtain ⟨d, hd, hcd⟩ := hout_ex c hc
  have hcd_ne : c ≠ d := fun h => hirr c (h ▸ hcd)
  have hbd_ne : b ≠ d := fun h => hasym b c hbc (h ▸ hcd)
  have had_ne : a ≠ d := by
    intro h
    subst h
    let T : Finset (Fin N) := {a, b, c}
    have hT_sub : T ⊆ S := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hT_card : T.card = 3 := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc_ne]
      · simp [hab_ne, hac_ne]
    have hsdiff_card : (S \ T).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hScard, hT_card]
    obtain ⟨e, he_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (S \ T).card)
    have he_S : e ∈ S := (Finset.mem_sdiff.mp he_sdiff).1
    have he_notT : e ∉ T := (Finset.mem_sdiff.mp he_sdiff).2
    have he_ne_a : e ≠ a := fun h => he_notT (by simp [T, h])
    have he_ne_b : e ≠ b := fun h => he_notT (by simp [T, h])
    have he_ne_c : e ≠ c := fun h => he_notT (by simp [T, h])
    have hS_eq : insert e T = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact he_S
        · exact hT_sub hxT
      · rw [Finset.card_insert_of_notMem he_notT, hT_card, hScard]
    obtain ⟨y, hy_S, hey⟩ := hout_ex e he_S
    rw [← hS_eq] at hy_S
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy_S
    rcases hy_S with hye | hya | hyb | hyc
    · exact hirr e (hye ▸ hey)
    · exact he_ne_c (hin_uniq a ha e he_S c hc (hya ▸ hey) hcd)
    · exact he_ne_a (hin_uniq b hb e he_S a ha (hyb ▸ hey) hab)
    · exact he_ne_b (hin_uniq c hc e he_S b hb (hyc ▸ hey) hbc)
  have hS_eq : ({a, b, c, d} : Finset (Fin N)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton, hScard]
      · simp [hcd_ne]
      · simp [hbc_ne, hbd_ne]
      · simp [hab_ne, hac_ne, had_ne]
  obtain ⟨y, hy_S, hdy⟩ := hout_ex d hd
  rw [← hS_eq] at hy_S
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy_S
  have hda : Γ d a := by
    rcases hy_S with hya | hyb | hyc | hyd
    · exact hya ▸ hdy
    · exact absurd (hin_uniq b hb d hd a ha (hyb ▸ hdy) hab) had_ne.symm
    · exact absurd (hyc ▸ hdy) (hasym c d hcd)
    · exact absurd (hyd ▸ hdy) (hirr d)
  have hnac : ¬ Γ a c := fun h => hbc_ne (hout_uniq a ha b hb c hc hab h)
  have hnca : ¬ Γ c a := fun h => had_ne.symm (hout_uniq c hc d hd a ha hcd h)
  have hnbd : ¬ Γ b d := fun h => hcd_ne (hout_uniq b hb c hc d hd hbc h)
  have hndb : ¬ Γ d b := fun h => hab_ne (hout_uniq d hd a ha b hb hda h)
  exact hnoC4 ⟨a, b, c, d, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    hab, hbc, hcd, hda, hnac, hnca, hnbd, hndb⟩

private theorem part2_tripartite (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop)
    (V0 V1 V2 : Finset (Fin (3 * n)))
    (hirr : ∀ u, ¬ Γ u u)
    (hasym : ∀ u v, Γ u v → ¬ Γ v u)
    (hV0 : V0.card = n) (hV1 : V1.card = n) (hV2 : V2.card = n)
    (h01 : Disjoint V0 V1) (h12 : Disjoint V1 V2) (h20 : Disjoint V2 V0)
    (hcov : V0 ∪ V1 ∪ V2 = Finset.univ)
    (htri : ∀ u v : Fin (3 * n),
      ((Γ u v ∨ Γ v u) ↔ ¬ ((u ∈ V0 ∧ v ∈ V0) ∨ (u ∈ V1 ∧ v ∈ V1) ∨ (u ∈ V2 ∧ v ∈ V2)))) :
    let All : Finset (Finset (Fin (3 * n))) := (Finset.univ : Finset (Fin (3 * n))).powersetCard 3
    let FDF : Finset (Finset (Fin (3 * n))) := All.filter (fun e =>
      (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
      (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
    let dout : Fin (3 * n) → ℕ := fun v =>
      ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => Γ v w)).card
    (All \ FDF).card = 3 * n.choose 3 + (∑ v : Fin (3 * n), (dout v).choose 2) ∧
    2 * FDF.card ≤ n ^ 2 * (5 * n - 3) ∧
    (2 * FDF.card = n ^ 2 * (5 * n - 3) ↔ ∀ v : Fin (3 * n), dout v = n) := by
  intro All FDF dout
  let Nout : Fin (3 * n) → Finset (Fin (3 * n)) := fun v =>
    (Finset.univ : Finset (Fin (3 * n))).filter (fun w => Γ v w)
  let M : Finset (Finset (Fin (3 * n))) :=
    V0.powersetCard 3 ∪ V1.powersetCard 3 ∪ V2.powersetCard 3
  let Ov : Fin (3 * n) → Finset (Finset (Fin (3 * n))) := fun v =>
    ((Nout v).powersetCard 2).image (fun p => insert v p)
  let O : Finset (Finset (Fin (3 * n))) := Finset.univ.biUnion Ov
  have hmem_M : ∀ e : Finset (Fin (3 * n)),
      e ∈ M ↔ e ∈ All ∧ ∃ u ∈ e, ∀ v ∈ e, ¬ (Γ u v ∨ Γ v u) := by
    intro e
    constructor
    · intro he
      simp only [M, Finset.mem_union, Finset.mem_powersetCard] at he
      rcases he with (⟨hsub, hcard⟩ | ⟨hsub, hcard⟩) | ⟨hsub, hcard⟩
      · refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hcard⟩, ?_⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        refine ⟨u, hu, fun v hv => ?_⟩
        rw [htri u v]
        exact not_not.mpr (Or.inl ⟨hsub hu, hsub hv⟩)
      · refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hcard⟩, ?_⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        refine ⟨u, hu, fun v hv => ?_⟩
        rw [htri u v]
        exact not_not.mpr (Or.inr (Or.inl ⟨hsub hu, hsub hv⟩))
      · refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hcard⟩, ?_⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        refine ⟨u, hu, fun v hv => ?_⟩
        rw [htri u v]
        exact not_not.mpr (Or.inr (Or.inr ⟨hsub hu, hsub hv⟩))
    · rintro ⟨heAll, u, hu, hiso⟩
      have hcard : e.card = 3 := (Finset.mem_powersetCard.mp heAll).2
      have hu_cov : u ∈ V0 ∪ V1 ∪ V2 := by rw [hcov]; exact Finset.mem_univ u
      simp only [Finset.mem_union] at hu_cov
      rcases hu_cov with (hu0 | hu1) | hu2
      · have hsub : e ⊆ V0 := by
          intro v hv
          have hnv := hiso v hv
          rw [htri u v, not_not] at hnv
          rcases hnv with ⟨_, hv0⟩ | ⟨hu1, _⟩ | ⟨hu2, _⟩
          · exact hv0
          · exact absurd hu1 (Finset.disjoint_left.mp h01 hu0)
          · exact absurd hu0 (Finset.disjoint_left.mp h20 hu2)
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩))
      · have hsub : e ⊆ V1 := by
          intro v hv
          have hnv := hiso v hv
          rw [htri u v, not_not] at hnv
          rcases hnv with ⟨hu0, _⟩ | ⟨_, hv1⟩ | ⟨hu2, _⟩
          · exact absurd hu1 (Finset.disjoint_left.mp h01 hu0)
          · exact hv1
          · exact absurd hu2 (Finset.disjoint_left.mp h12 hu1)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩))
      · have hsub : e ⊆ V2 := by
          intro v hv
          have hnv := hiso v hv
          rw [htri u v, not_not] at hnv
          rcases hnv with ⟨hu0, _⟩ | ⟨hu1, _⟩ | ⟨_, hv2⟩
          · exact absurd hu0 (Finset.disjoint_left.mp h20 hu2)
          · exact absurd hu2 (Finset.disjoint_left.mp h12 hu1)
          · exact hv2
        exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
  have hmem_O : ∀ e : Finset (Fin (3 * n)),
      e ∈ O ↔ e ∈ All ∧ ∃ u ∈ e, ∃ v ∈ e, ∃ w ∈ e, Γ u v ∧ Γ u w ∧ v ≠ w := by
    intro e
    constructor
    · intro he
      simp only [O, Ov, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard] at he
      obtain ⟨u, p, ⟨hp_sub, hp_card⟩, rfl⟩ := he
      have hu_not_p : u ∉ p := fun h => hirr u (Finset.mem_filter.mp (hp_sub h)).2
      have hcard : (insert u p).card = 3 := by
        rw [Finset.card_insert_of_notMem hu_not_p, hp_card]
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hp_card
      have huv : Γ u v := (Finset.mem_filter.mp (hp_sub (by simp))).2
      have huw : Γ u w := (Finset.mem_filter.mp (hp_sub (by simp))).2
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        u, by simp, v, by simp, w, by simp, huv, huw, hvw⟩
    · rintro ⟨heAll, u, hu, v, hv, w, hw, huv, huw, hvw⟩
      have hcard : e.card = 3 := (Finset.mem_powersetCard.mp heAll).2
      have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
      have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
      let p : Finset (Fin (3 * n)) := {v, w}
      have hp_sub : p ⊆ Nout u := by
        intro x hx
        simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
      have hp_card : p.card = 2 := Finset.card_pair hvw
      have hu_not_p : u ∉ p := by
        simp [p, huv_ne, huw_ne]
      have he_eq : insert u p = e := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem hu_not_p, hp_card, hcard]
      simp only [O, Ov, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard]
      exact ⟨u, p, ⟨hp_sub, hp_card⟩, he_eq⟩
  have hsdiff_eq : All \ FDF = M ∪ O := by
    ext e
    rw [Finset.mem_sdiff, Finset.mem_union, hmem_M, hmem_O]
    simp only [FDF, Finset.mem_filter]
    constructor
    · rintro ⟨heAll, hnot⟩
      by_cases h1 : ∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u
      · right
        refine ⟨heAll, ?_⟩
        have h2 : ¬ ∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w :=
          fun h2 => hnot ⟨heAll, h1, h2⟩
        push Not at h2
        exact h2
      · left
        refine ⟨heAll, ?_⟩
        push Not at h1
        obtain ⟨u, hu, hiso⟩ := h1
        exact ⟨u, hu, fun v hv => not_or.mpr (hiso v hv)⟩
    · rintro (⟨heAll, u, hu, hiso⟩ | ⟨heAll, u, hu, v, hv, w, hw, huv, huw, hvw⟩)
      · refine ⟨heAll, fun h => ?_⟩
        obtain ⟨v, hv, hadj⟩ := h.2.1 u hu
        exact hiso v hv hadj
      · refine ⟨heAll, fun h => ?_⟩
        exact hvw (h.2.2 u hu v hv w hw huv huw)
  have hdisj_MO : Disjoint M O := by
    rw [Finset.disjoint_left]
    intro e heM heO
    obtain ⟨_, u, hu, v, hv, _, _, huv, _, _⟩ := (hmem_O e).mp heO
    simp only [M, Finset.mem_union, Finset.mem_powersetCard] at heM
    have hna : ¬ (Γ u v ∨ Γ v u) := by
      rw [htri u v, not_not]
      rcases heM with (⟨hsub, _⟩ | ⟨hsub, _⟩) | ⟨hsub, _⟩
      · exact Or.inl ⟨hsub hu, hsub hv⟩
      · exact Or.inr (Or.inl ⟨hsub hu, hsub hv⟩)
      · exact Or.inr (Or.inr ⟨hsub hu, hsub hv⟩)
    exact hna (Or.inl huv)
  have hdisj_p3 : ∀ A B : Finset (Fin (3 * n)),
      Disjoint A B → Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨hsubA, hcard⟩ := Finset.mem_powersetCard.mp heA
    obtain ⟨hsubB, _⟩ := Finset.mem_powersetCard.mp heB
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp hAB (hsubA hx) (hsubB hx)
  have hM_card : M.card = 3 * n.choose 3 := by
    have hd01 := hdisj_p3 V0 V1 h01
    have hd02 := hdisj_p3 V0 V2 h20.symm
    have hd12 := hdisj_p3 V1 V2 h12
    have hd01_2 : Disjoint (V0.powersetCard 3 ∪ V1.powersetCard 3) (V2.powersetCard 3) :=
      Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    dsimp [M]
    rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      hV0, hV1, hV2]
    ring
  have hO_card : O.card = ∑ v : Fin (3 * n), (dout v).choose 2 := by
    have hdisj_Ov : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (3 * n)))) Ov := by
      intro v1 _ v2 _ hne
      change Disjoint (Ov v1) (Ov v2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Ov, Finset.mem_image, Finset.mem_powersetCard] at he1 he2
      obtain ⟨p1, ⟨hp1, _⟩, rfl⟩ := he1
      obtain ⟨p2, ⟨hp2, _⟩, heq⟩ := he2
      have hv2_mem : v2 ∈ insert v1 p1 := by
        rw [← heq]
        exact Finset.mem_insert_self v2 p2
      have hv2_p1 : v2 ∈ p1 := (Finset.mem_insert.mp hv2_mem).resolve_left hne.symm
      have hv1_mem : v1 ∈ insert v2 p2 := by
        rw [heq]
        exact Finset.mem_insert_self v1 p1
      have hv1_p2 : v1 ∈ p2 := (Finset.mem_insert.mp hv1_mem).resolve_left hne
      have h12 : Γ v1 v2 := (Finset.mem_filter.mp (hp1 hv2_p1)).2
      have h21 : Γ v2 v1 := (Finset.mem_filter.mp (hp2 hv1_p2)).2
      exact hasym v1 v2 h12 h21
    have hOv_card : ∀ v : Fin (3 * n), (Ov v).card = (dout v).choose 2 := by
      intro v
      dsimp [Ov]
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard]
      · intro p1 hp1 p2 hp2 heq
        have hp1_sub : p1 ⊆ Nout v := (Finset.mem_powersetCard.mp hp1).1
        have hp2_sub : p2 ⊆ Nout v := (Finset.mem_powersetCard.mp hp2).1
        have hv1 : v ∉ p1 := fun h => hirr v (Finset.mem_filter.mp (hp1_sub h)).2
        have hv2 : v ∉ p2 := fun h => hirr v (Finset.mem_filter.mp (hp2_sub h)).2
        have h1 : (insert v p1).erase v = p1 := Finset.erase_insert hv1
        have h2 : (insert v p2).erase v = p2 := Finset.erase_insert hv2
        dsimp only at heq
        rw [← h1, ← h2, heq]
    dsimp [O]
    rw [Finset.card_biUnion (fun v1 hv1 v2 hv2 hne => hdisj_Ov hv1 hv2 hne)]
    exact Finset.sum_congr rfl (fun v _ => hOv_card v)
  have hpart_a : (All \ FDF).card = 3 * n.choose 3 + ∑ v : Fin (3 * n), (dout v).choose 2 := by
    rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_MO, hM_card, hO_card]
  have hsum_dout : ∑ v : Fin (3 * n), dout v = 3 * n ^ 2 := by
    let U : Finset (Fin (3 * n) × Fin (3 * n)) := Finset.univ ×ˢ Finset.univ
    let Edir : Finset (Fin (3 * n) × Fin (3 * n)) := U.filter (fun p => Γ p.1 p.2)
    let Erev : Finset (Fin (3 * n) × Fin (3 * n)) := U.filter (fun p => Γ p.2 p.1)
    let Diag : Finset (Fin (3 * n) × Fin (3 * n)) := (V0 ×ˢ V0) ∪ (V1 ×ˢ V1) ∪ (V2 ×ˢ V2)
    have hEdir_card : Edir.card = ∑ v : Fin (3 * n), dout v := by
      simp only [Edir, U, dout, Finset.card_filter, Finset.sum_product]
    have hErev_card : Erev.card = Edir.card := by
      simp only [Erev, Edir, U, Finset.card_filter, Finset.sum_product]
      rw [Finset.sum_comm]
    have hdisj_E : Disjoint Edir Erev := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Edir, Erev, Finset.mem_filter] at hp1 hp2
      exact hasym p.1 p.2 hp1.2 hp2.2
    have hE_union : Edir ∪ Erev = U \ Diag := by
      ext p
      simp only [Edir, Erev, U, Diag, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_self, true_and]
      rw [htri p.1 p.2, or_assoc]
    have hDiag_sub : Diag ⊆ U := fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hdisj_sq : ∀ A B : Finset (Fin (3 * n)), Disjoint A B → Disjoint (A ×ˢ A) (B ×ˢ B) := by
      intro A B hAB
      rw [Finset.disjoint_left]
      intro p hpA hpB
      exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp hpA).1 (Finset.mem_product.mp hpB).1
    have hDiag_card : Diag.card = 3 * n ^ 2 := by
      have hd01 := hdisj_sq V0 V1 h01
      have hd02 := hdisj_sq V0 V2 h20.symm
      have hd12 := hdisj_sq V1 V2 h12
      have hd01_2 : Disjoint (V0 ×ˢ V0 ∪ V1 ×ˢ V1) (V2 ×ˢ V2) :=
        Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      dsimp [Diag]
      rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
        Finset.card_product, Finset.card_product, Finset.card_product, hV0, hV1, hV2]
      ring
    have hU_card : U.card = 9 * n ^ 2 := by
      dsimp [U]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ring
    have htot : (Edir ∪ Erev).card + Diag.card = U.card := by
      rw [hE_union, Finset.card_sdiff_add_card_eq_card hDiag_sub]
    rw [Finset.card_union_of_disjoint hdisj_E, hErev_card, hEdir_card, hDiag_card, hU_card] at htot
    omega
  refine ⟨hpart_a, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hFDF0 : FDF.card = 0 := by
      have hA0 : All.card = 0 := by
        dsimp [All]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        decide
      have hle : FDF.card ≤ All.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    constructor
    · simp [hFDF0]
    · constructor
      · intro _ v
        exact Fin.elim0 v
      · intro _
        simp [hFDF0]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hAll_card : All.card = (3 * n).choose 3 := by
      dsimp [All]
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsplit : FDF.card + (All \ FDF).card = All.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsum_dout_Z : (∑ v : Fin (3 * n), (dout v : ℤ)) = 3 * (n : ℤ) ^ 2 := by
      exact_mod_cast hsum_dout
    have hvar :
        (2 : ℤ) * (∑ v : Fin (3 * n), ((dout v).choose 2 : ℤ)) =
        3 * (n : ℤ) ^ 2 * ((n : ℤ) - 1) + ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 := by
      have hsq : ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 =
          ∑ v : Fin (3 * n), ((2 : ℤ) * ((dout v).choose 2 : ℤ) +
            (1 - 2 * (n : ℤ)) * (dout v : ℤ) + (n : ℤ) ^ 2) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [choose_two_int (dout v)]
        ring
      rw [hsq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum_dout_Z, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hchoose_all : (6 : ℤ) * (All.card : ℤ) =
        (3 * (n : ℤ)) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) - 2) := by
      rw [hAll_card]
      have h3 := choose_three_int (3 * n)
      push_cast at h3 ⊢
      exact h3
    have hchoose_n : (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) :=
      choose_three_int n
    have hsplit_Z : (FDF.card : ℤ) + ((All \ FDF).card : ℤ) = (All.card : ℤ) := by
      exact_mod_cast hsplit
    have hpart_a_Z : ((All \ FDF).card : ℤ) =
        3 * (n.choose 3 : ℤ) + ∑ v : Fin (3 * n), ((dout v).choose 2 : ℤ) := by
      exact_mod_cast hpart_a
    have hmaster : (2 : ℤ) * (FDF.card : ℤ) + ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 =
        (n : ℤ) ^ 2 * (5 * (n : ℤ) - 3) := by
      have h6 : (6 : ℤ) * (FDF.card : ℤ) + 3 * ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 =
          3 * ((n : ℤ) ^ 2 * (5 * (n : ℤ) - 3)) := by
        linarith [hsplit_Z, hpart_a_Z, hvar, hchoose_all, hchoose_n]
      linarith
    have hvar_nonneg : (0 : ℤ) ≤ ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 :=
      Finset.sum_nonneg (fun v _ => sq_nonneg _)
    have hcast_rhs : ((n ^ 2 * (5 * n - 3) : ℕ) : ℤ) = (n : ℤ) ^ 2 * (5 * (n : ℤ) - 3) := by
      have h3le : 3 ≤ 5 * n := by omega
      push_cast [Nat.cast_sub h3le]
      ring
    constructor
    · have hle_Z : ((2 * FDF.card : ℕ) : ℤ) ≤ ((n ^ 2 * (5 * n - 3) : ℕ) : ℤ) := by
        rw [hcast_rhs]
        push_cast
        linarith
      exact_mod_cast hle_Z
    · constructor
      · intro heq
        have heq_Z : ((2 * FDF.card : ℕ) : ℤ) = ((n ^ 2 * (5 * n - 3) : ℕ) : ℤ) := by
          exact_mod_cast heq
        rw [hcast_rhs] at heq_Z
        have hsum_zero : ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 = 0 := by
          push_cast at heq_Z
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)).mp hsum_zero
        intro v
        have hv0 : ((dout v : ℤ) - (n : ℤ)) ^ 2 = 0 := hterm v (Finset.mem_univ v)
        have hv1 : (dout v : ℤ) = (n : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hv0)
        exact_mod_cast hv1
      · intro hreg
        have hsum_zero : ∑ v : Fin (3 * n), ((dout v : ℤ) - (n : ℤ)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun v _ => ?_)
          rw [hreg v]
          ring
        have heq_Z : ((2 * FDF.card : ℕ) : ℤ) = ((n ^ 2 * (5 * n - 3) : ℕ) : ℤ) := by
          rw [hcast_rhs]
          push_cast
          linarith
        exact_mod_cast heq_Z

end FonDerFlaassTripartiteAux

theorem Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination : by
  classical
  exact
    (∀ (N : ℕ) (Γ : Fin N → Fin N → Prop),
      (∀ u, ¬ Γ u u) →
      (∀ u v, Γ u v → ¬ Γ v u) →
      (¬ ∃ a b c d : Fin N, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) →
      let FDF : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ FDF) ∧
    (∀ (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop) (V0 V1 V2 : Finset (Fin (3 * n))),
      (∀ u, ¬ Γ u u) →
      (∀ u v, Γ u v → ¬ Γ v u) →
      V0.card = n → V1.card = n → V2.card = n →
      Disjoint V0 V1 → Disjoint V1 V2 → Disjoint V2 V0 →
      V0 ∪ V1 ∪ V2 = Finset.univ →
      (∀ u v : Fin (3 * n),
        ((Γ u v ∨ Γ v u) ↔ ¬ ((u ∈ V0 ∧ v ∈ V0) ∨ (u ∈ V1 ∧ v ∈ V1) ∨ (u ∈ V2 ∧ v ∈ V2)))) →
      let All : Finset (Finset (Fin (3 * n))) := (Finset.univ : Finset (Fin (3 * n))).powersetCard 3
      let FDF : Finset (Finset (Fin (3 * n))) := All.filter (fun e =>
        (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
        (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      let dout : Fin (3 * n) → ℕ := fun v =>
        ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => Γ v w)).card
      (All \ FDF).card = 3 * n.choose 3 + (∑ v : Fin (3 * n), (dout v).choose 2) ∧
      2 * FDF.card ≤ n ^ 2 * (5 * n - 3) ∧
      (2 * FDF.card = n ^ 2 * (5 * n - 3) ↔ ∀ v : Fin (3 * n), dout v = n)) := by
  refine ⟨?_, ?_⟩
  · intro N Γ hirr hasym hnoC4 FDF S hScard hsub
    exact FonDerFlaassTripartiteAux.part1_k4_free N Γ hirr hasym hnoC4 S hScard hsub
  · intro n Γ V0 V1 V2 hirr hasym hV0 hV1 hV2 h01 h12 h20 hcov htri
    exact FonDerFlaassTripartiteAux.part2_tripartite n Γ V0 V1 V2 hirr hasym hV0 hV1 hV2
      h01 h12 h20 hcov htri
