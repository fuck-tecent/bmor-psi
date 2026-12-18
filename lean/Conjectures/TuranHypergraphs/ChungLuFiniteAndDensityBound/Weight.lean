import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Conjectures.TuranHypergraphs.ChungLuFiveVertexInequality
import Conjectures.TuranHypergraphs.FiveSetCliqueDeficitLemma

namespace ChungLuBoundWeight

def missing {N : ℕ} (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun k => k ∉ p ∧ insert k p ∉ F)

def apices {N : ℕ} (F : Finset (Finset (Fin N))) (e : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun a => a ∉ e ∧
    ∀ e' ∈ (insert a e).powersetCard 3, e' ≠ e → e' ∈ F)

def configs {N : ℕ} (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun ak =>
    ak.1 ∉ p ∧ ak.2 ∉ p ∧ ak.1 ≠ ak.2 ∧ insert ak.2 p ∉ F ∧
    ∀ e ∈ (insert ak.1 (insert ak.2 p)).powersetCard 3, e ≠ insert ak.2 p → e ∈ F)

theorem weight_eq_sum_apices {N : ℕ} (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) :
    (configs F p).card = ∑ k ∈ missing F p, (apices F (insert k p)).card := by
  classical
  unfold configs missing apices
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product_right,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hk
  · rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    apply if_congr ?_ rfl rfl
    simp only [Finset.mem_insert,not_or,hk.1,hk.2]
    tauto
  · apply Finset.sum_eq_zero
    intro a _
    split_ifs with h
    · exact absurd ⟨h.2.1,h.2.2.2.1⟩ hk
    · rfl

theorem weight_zero {N : ℕ} (F : Finset (Finset (Fin N))) (p : Finset (Fin N))
    (h : (missing F p).card = 0) : (configs F p).card = 0 := by
  rw [weight_eq_sum_apices, Finset.card_eq_zero.mp h, Finset.sum_empty]

theorem edge_quad_incidence {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3) :
    (∑ Q ∈ (Finset.univ : Finset (Fin N)).powersetCard 4,
      (Q.powersetCard 3 ∩ F).card) = (N-3) * F.card := by
  classical
  have hi (Q : Finset (Fin N)) : Q.powersetCard 3 ∩ F = F.filter (fun e => e ⊆ Q) := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_powersetCard,Finset.mem_filter]
    constructor
    · intro h; exact ⟨h.2,h.1.1⟩
    · intro h; exact ⟨⟨h.2,hF e h.1⟩,h.1⟩
  simp_rw [hi,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ F, (N-3) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter,← Finset.card_eq_sum_ones]
      have hc := Finset.card_filter_powersetCard_subset e (Finset.univ : Finset (Fin N)) 4
        (Finset.subset_univ e) (by rw [hF e he]; norm_num)
      simpa [hF e he] using hc
    _ = _ := by simp [Nat.mul_comm]

theorem missing_quad_singleton {N : ℕ} (F : Finset (Finset (Fin N)))
    (Q e : Finset (Fin N)) (hQ : Q.card = 4) (he : e.card = 3)
    (hsub : e ⊆ Q) (hnot : e ∉ F) (hk : (Q.powersetCard 3 ∩ F).card = 3) :
    Q.powersetCard 3 \ F = {e} := by
  classical
  have hc : (Q.powersetCard 3 \ F).card = 1 := by
    rw [Finset.card_sdiff,Finset.inter_comm F,Finset.card_powersetCard,hQ,hk]
    rfl
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hc
  have hm : e ∈ Q.powersetCard 3 \ F :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub,he⟩,hnot⟩
  rw [ht,Finset.mem_singleton] at hm
  rwa [← hm] at ht

theorem apices_count {N : ℕ} (F : Finset (Finset (Fin N)))
    (e : Finset (Fin N)) (he : e.card = 3) (hnot : e ∉ F) :
    (apices F e).card =
      (((Finset.univ : Finset (Fin N)).powersetCard 4).filter
        (fun Q => e ⊆ Q ∧ (Q.powersetCard 3 ∩ F).card = 3)).card := by
  classical
  apply Finset.card_bij (fun a _ => insert a e)
  · intro a ha
    obtain ⟨_,ha,hall⟩ := Finset.mem_filter.mp ha
    have hQ : (insert a e).card = 4 := by rw [Finset.card_insert_of_notMem ha,he]
    have heQ : e ∈ (insert a e).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _,he⟩
    have hmiss : (insert a e).powersetCard 3 \ F = {e} := by
      ext f
      constructor
      · intro hf
        obtain ⟨hf,hfnot⟩ := Finset.mem_sdiff.mp hf
        by_contra hne
        exact hfnot (hall f hf (by simpa using hne))
      · intro hf
        rw [Finset.mem_singleton] at hf
        subst f
        exact Finset.mem_sdiff.mpr ⟨heQ,hnot⟩
    have hcard : ((insert a e).powersetCard 3 ∩ F).card = 3 := by
      have hh : ((insert a e).powersetCard 3 \ F).card =
          ((insert a e).powersetCard 3).card - (F ∩ (insert a e).powersetCard 3).card := Finset.card_sdiff
      rw [hmiss,Finset.card_singleton,Finset.inter_comm F,Finset.card_powersetCard,hQ] at hh
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := (insert a e).powersetCard 3) (s₂ := F))
      rw [Finset.card_powersetCard,hQ] at hle
      norm_num at hh hle
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hQ⟩,
      Finset.subset_insert _ _,hcard⟩
  · intro a ha b hb hab
    have hmem : a ∈ insert b e := hab ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_filter.mp ha).2.1
  · intro Q hQ
    obtain ⟨hQ,hsub,hk⟩ := Finset.mem_filter.mp hQ
    have hQ4 := (Finset.mem_powersetCard.mp hQ).2
    have hdiff : (Q \ e).card = 1 := by rw [Finset.card_sdiff_of_subset hsub,hQ4,he]
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hdiff
    have ham : a ∈ Q \ e := ha.symm ▸ Finset.mem_singleton_self _
    have hi : insert a e = Q := by
      have h := Finset.sdiff_union_of_subset hsub
      rwa [ha,Finset.singleton_union] at h
    have hmiss := missing_quad_singleton F Q e hQ4 he hsub hnot hk
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ham).2,?_⟩,hi⟩
    intro f hf hne
    by_contra hn
    have hm : f ∈ Q.powersetCard 3 \ F := Finset.mem_sdiff.mpr ⟨hi ▸ hf,hn⟩
    rw [hmiss,Finset.mem_singleton] at hm
    exact hne hm

theorem total_apices {N : ℕ} (F : Finset (Finset (Fin N))) :
    (∑ e ∈ ChungLuFiveVertex.NonEdges F, (apices F e).card) =
      (((Finset.univ : Finset (Fin N)).powersetCard 4).filter
        (fun Q => (Q.powersetCard 3 ∩ F).card = 3)).card := by
  classical
  let Qs := ((Finset.univ : Finset (Fin N)).powersetCard 4).filter
    (fun Q => (Q.powersetCard 3 ∩ F).card = 3)
  have hap (e : Finset (Fin N)) (he : e ∈ ChungLuFiveVertex.NonEdges F) :
      (apices F e).card = (Qs.filter (fun Q => e ⊆ Q)).card := by
    obtain ⟨he,henot⟩ := Finset.mem_filter.mp he
    rw [apices_count F e (Finset.mem_powersetCard.mp he).2 henot]
    congr 1
    ext Q
    simp [Qs,and_assoc,and_comm]
  rw [Finset.sum_congr rfl hap]
  have hsum : (∑ e ∈ ChungLuFiveVertex.NonEdges F, (Qs.filter (fun Q => e ⊆ Q)).card) =
      ∑ Q ∈ Qs, ∑ e ∈ ChungLuFiveVertex.NonEdges F, if e ⊆ Q then 1 else 0 := by
    simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsum]
  change _ = Qs.card
  calc
    _ = ∑ Q ∈ Qs, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [← Finset.sum_filter,← Finset.card_eq_sum_ones]
      have heq : (ChungLuFiveVertex.NonEdges F).filter (fun e => e ⊆ Q) = Q.powersetCard 3 \ F := by
        ext e
        simp only [ChungLuFiveVertex.NonEdges,Finset.mem_filter,Finset.mem_powersetCard,
          Finset.subset_univ,true_and,Finset.mem_sdiff]
        tauto
      rw [heq,Finset.card_sdiff,Finset.inter_comm F,Finset.card_powersetCard,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2,(Finset.mem_filter.mp hQ).2]
      rfl
    _ = _ := by simp

theorem total_weight {N : ℕ} (F : Finset (Finset (Fin N))) :
    (∑ p ∈ ChungLuFiveVertex.Pairs N, (configs F p).card) =
      3 * (((Finset.univ : Finset (Fin N)).powersetCard 4).filter
        (fun Q => (Q.powersetCard 3 ∩ F).card = 3)).card := by
  calc
    _ = 3 * ∑ e ∈ ChungLuFiveVertex.NonEdges F, (apices F e).card := by
      simp_rw [weight_eq_sum_apices]
      exact ChungLuFiveVertex.sum_pairs_Kbar F (fun e => (apices F e).card)
    _ = _ := by rw [total_apices]

theorem total_degree {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3) :
    (∑ p ∈ ChungLuFiveVertex.Pairs N, ChungLuFiveVertex.deg F p) = 3 * F.card := by
  classical
  let G := ChungLuFiveVertex.NonEdges F
  have hGG : ChungLuFiveVertex.NonEdges G = F := by
    ext e
    simp only [ChungLuFiveVertex.NonEdges,Finset.mem_filter,Finset.mem_powersetCard,
      Finset.subset_univ,true_and,G]
    constructor
    · tauto
    · intro he; exact ⟨hF e he,by tauto⟩
  have hbar (p : Finset (Fin N)) (hp : p ∈ ChungLuFiveVertex.Pairs N) :
      ChungLuFiveVertex.Kbar G p = ChungLuFiveVertex.Kedge F p := by
    have hp2 := (Finset.mem_powersetCard.mp hp).2
    ext k
    simp only [ChungLuFiveVertex.Kbar,ChungLuFiveVertex.Kedge,Finset.mem_filter,
      Finset.mem_univ,true_and]
    by_cases hk : k ∈ p
    · simp [hk]
    · have ht : (insert k p).card = 3 := by rw [Finset.card_insert_of_notMem hk,hp2]
      simp [G,ChungLuFiveVertex.NonEdges,hk,ht]
  have h := ChungLuFiveVertex.sum_pairs_Kbar G (fun _ => 1)
  rw [hGG] at h
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun p hp => congrArg Finset.card (hbar p hp).symm

theorem degree_partition {N : ℕ} (F : Finset (Finset (Fin N))) (p : Finset (Fin N))
    (hp : p.card = 2) : ChungLuFiveVertex.deg F p + ChungLuFiveVertex.dbar F p = N-2 := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p)) (fun k => insert k p ∈ F)
  have he : (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p) = Finset.univ \ p := by ext k; simp
  simp only [Finset.filter_filter] at h
  change ChungLuFiveVertex.deg F p + ChungLuFiveVertex.dbar F p = _ at h
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ p),Finset.card_univ,Fintype.card_fin,hp] at h
  exact h

theorem pair_identity {N : ℕ} (F : Finset (Finset (Fin N))) (p : Finset (Fin N))
    (hp : p.card = 2) :
    ChungLuFiveVertex.deg F p * ChungLuFiveVertex.dbar F p + 2 * (ChungLuFiveVertex.deg F p).choose 2 =
      (N-3) * ChungLuFiveVertex.deg F p := by
  have hpart := degree_partition F p hp
  by_cases hN : 3 ≤ N
  · have hq : ((ChungLuFiveVertex.deg F p : ℕ) : ℚ) + (ChungLuFiveVertex.dbar F p : ℚ) = (N-2 : ℕ) := by
      exact_mod_cast hpart
    have hn : ((N-2 : ℕ) : ℚ) = (N-3 : ℕ) + 1 := by
      have ht : N-2 = (N-3)+1 := by omega
      exact_mod_cast ht
    have hc := Nat.cast_choose_two (K := ℚ) (ChungLuFiveVertex.deg F p)
    have hresult : (ChungLuFiveVertex.deg F p : ℚ) * (ChungLuFiveVertex.dbar F p : ℚ) +
        2 * ((ChungLuFiveVertex.deg F p).choose 2 : ℚ) =
        ((N-3 : ℕ) : ℚ) * ChungLuFiveVertex.deg F p := by nlinarith [hc]
    exact_mod_cast hresult
  · have hd : ChungLuFiveVertex.deg F p = 0 := by omega
    simp [hd]

theorem quad_profile {N : ℕ} (F : Finset (Finset (Fin N))) (w : ℕ → ℕ) :
    let Quads := (Finset.univ : Finset (Fin N)).powersetCard 4
    let cnt := fun k : ℕ => (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k)).card
    ∑ S ∈ Quads, w (S.powersetCard 3 ∩ F).card =
      w 0 * cnt 0 + w 1 * cnt 1 + w 2 * cnt 2 + w 3 * cnt 3 + w 4 * cnt 4 := by
  classical
  intro Quads cnt
  have hle : ∀ S ∈ Quads, (S.powersetCard 3 ∩ F).card ≤ 4 := by
    intro S hS
    have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    calc (S.powersetCard 3 ∩ F).card
        ≤ (S.powersetCard 3).card := Finset.card_le_card Finset.inter_subset_left
      _ = 4 := by rw [Finset.card_powersetCard, hS4]; rfl
  have hfiber : ∑ S ∈ Quads, w (S.powersetCard 3 ∩ F).card =
      ∑ k ∈ Finset.range 5, ∑ S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k),
        w (S.powersetCard 3 ∩ F).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S.powersetCard 3 ∩ F).card) (t := Finset.range 5)]
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle S hS))
  rw [hfiber]
  have hterm : ∀ k ∈ Finset.range 5,
      ∑ S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k),
        w (S.powersetCard 3 ∩ F).card = w k * cnt k := by
    intro k _
    have hcongr : ∑ S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k),
        w (S.powersetCard 3 ∩ F).card =
      ∑ _S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k), w k := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [(Finset.mem_filter.mp hS).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]


end ChungLuBoundWeight


theorem ChungLuBoundWeight.chung_lu_weight_identity : (by
  classical
  exact ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ e ∈ F, e.card = 3) →
    (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
    let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
    let Quads : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 4
    let d : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
    let dbar : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)).card
    let W : Finset (Fin N) → ℕ := fun p =>
      (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun ak =>
        ak.1 ∉ p ∧ ak.2 ∉ p ∧ ak.1 ≠ ak.2 ∧ insert ak.2 p ∉ F ∧
        (∀ e ∈ (insert ak.1 (insert ak.2 p)).powersetCard 3, e ≠ insert ak.2 p → e ∈ F))).card
    let del1 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card
    let del3 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 3)).card
    (∀ p ∈ Pairs, dbar p = 0 → W p = 0) ∧
    (∑ p ∈ Pairs, W p) = 3 * del3 ∧
    (∑ p ∈ Pairs, (d p * dbar p + W p)) = 2 * (N - 3) * F.card + del1) := by
  intro N F hF hfree Pairs Quads d dbar W del1 del3
  classical
  let cnt := fun k : ℕ => (Quads.filter (fun Q => (Q.powersetCard 3 ∩ F).card = k)).card
  have hfull : (Quads.filter (fun Q => Q.powersetCard 3 ⊆ F)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro Q hQ
    exact hfree Q (Finset.mem_powersetCard.mp hQ).2
  have h4 : cnt 4 = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro Q hQ hk
    have hQ4 := (Finset.mem_powersetCard.mp hQ).2
    have hpc : (Q.powersetCard 3).card = 4 := by rw [Finset.card_powersetCard,hQ4]; rfl
    have heq : Q.powersetCard 3 ∩ F = Q.powersetCard 3 := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [hpc,hk])
    exact hfree Q hQ4 (Finset.inter_eq_left.mp heq)
  have hprofile := ChungLuBoundWeight.quad_profile F (fun k => k)
  change (∑ Q ∈ Quads, (Q.powersetCard 3 ∩ F).card) =
    0 * cnt 0 + 1 * cnt 1 + 2 * cnt 2 + 3 * cnt 3 + 4 * cnt 4 at hprofile
  have hinc := ChungLuBoundWeight.edge_quad_incidence F hF
  change (∑ Q ∈ Quads, (Q.powersetCard 3 ∩ F).card) = (N-3)*F.card at hinc
  rw [hprofile,h4] at hinc
  have hshape : (N-3)*F.card = del1 + 2*cnt 2 + 3*del3 := by simpa using hinc.symm
  have hchoose := Conjectures.TuranHypergraphs.FiveSetCliqueDeficitLemma.2 N F hF
  change del1 + cnt 2 + (∑ p ∈ Pairs, (d p).choose 2) =
    (N-3)*F.card + 2 * (Quads.filter (fun Q => Q.powersetCard 3 ⊆ F)).card at hchoose
  rw [hfull] at hchoose
  simp only [mul_zero,add_zero] at hchoose
  have hdeg := ChungLuBoundWeight.total_degree F hF
  change (∑ p ∈ Pairs, d p) = 3*F.card at hdeg
  have hpairs : (∑ p ∈ Pairs, d p * dbar p) + 2 * (∑ p ∈ Pairs, (d p).choose 2) =
      3 * ((N-3)*F.card) := by
    calc
      _ = ∑ p ∈ Pairs, (d p * dbar p + 2 * (d p).choose 2) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
      _ = ∑ p ∈ Pairs, (N-3)*d p := by
        apply Finset.sum_congr rfl
        intro p hp
        exact ChungLuBoundWeight.pair_identity F p (Finset.mem_powersetCard.mp hp).2
      _ = (N-3)*(3*F.card) := by rw [← Finset.mul_sum,hdeg]
      _ = _ := by ring
  have hw := ChungLuBoundWeight.total_weight F
  change (∑ p ∈ Pairs, W p) = 3*del3 at hw
  refine ⟨?_,hw,?_⟩
  · intro p hp hz
    exact ChungLuBoundWeight.weight_zero F p hz
  · rw [Finset.sum_add_distrib,hw]
    calc
      _ = 2*((N-3)*F.card) + del1 := by omega
      _ = _ := by ring
