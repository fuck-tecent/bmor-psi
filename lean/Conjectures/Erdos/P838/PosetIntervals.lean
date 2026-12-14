import Conjectures.Erdos.P838.PosetBase

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*} {s : Finset α} {R : α → α → Prop} {a : α → ℝ}

private def precedingChains (s : Finset α) (R : α → α → Prop) (i : α) : Finset (Finset α) :=
  (chains s R).filter fun C => ∀ j ∈ C, R j i

private theorem empty_mem_precedingChains (i : α) : ∅ ∈ precedingChains s R i := by
  simp [precedingChains]

def left (s : Finset α) (R : α → α → Prop) (a : α → ℝ) (i : α) : ℝ :=
  (precedingChains s R i).sup' ⟨∅, empty_mem_precedingChains i⟩ (fun C => ∑ j ∈ C, a j)

private theorem sum_le_left {C : Finset α} {i : α} (hC : C ∈ chains s R)
    (hRi : ∀ j ∈ C, R j i) : ∑ j ∈ C, a j ≤ left s R a i := by
  exact Finset.le_sup' (fun D => ∑ j ∈ D, a j) (mem_filter.mpr ⟨hC, hRi⟩)

private theorem left_eq_sum (i : α) :
    ∃ C ∈ chains s R, (∀ j ∈ C, R j i) ∧ left s R a i = ∑ j ∈ C, a j := by
  obtain ⟨C, hC, he⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_precedingChains (s := s) (R := R) i⟩
    (fun D => ∑ j ∈ D, a j)
  exact ⟨C, (mem_filter.mp hC).1, (mem_filter.mp hC).2, he⟩

private theorem chain_insert {C : Finset α} {i : α} (hi : i ∈ s) (hC : C ∈ chains s R)
    (hRi : ∀ j ∈ C, R j i) : insert i C ∈ chains s R := by
  obtain ⟨hsub, hpair⟩ := mem_chains.mp hC
  refine mem_chains.mpr ⟨insert_subset hi hsub, ?_⟩
  intro j hj k hk hjk
  change j ∈ insert i C at hj
  change k ∈ insert i C at hk
  by_cases hji : j = i
  · subst j
    exact Or.inr (hRi k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)))
  · have hjC := (Finset.mem_insert.mp hj).resolve_left hji
    by_cases hki : k = i
    · subst k
      exact Or.inl (hRi j hjC)
    · exact hpair hjC ((Finset.mem_insert.mp hk).resolve_left hki) hjk

def endingRank (s : Finset α) (R : α → α → Prop) (i : α) : ℕ :=
  (precedingChains s R i).sup Finset.card + 1

theorem endingRank_pos (i : α) : 0 < endingRank s R i := Nat.zero_lt_succ _

theorem endingRank_le_height (hR : StrictOn s R) {H : ℕ}
    (hh : ∀ C ∈ chains s R, C.card ≤ H) {i : α} (hi : i ∈ s) : endingRank s R i ≤ H := by
  obtain ⟨C, hC, he⟩ := Finset.exists_mem_eq_sup _
    (show (precedingChains s R i).Nonempty from ⟨∅, empty_mem_precedingChains i⟩) Finset.card
  obtain ⟨hc, hpre⟩ := mem_filter.mp hC
  have hn : i ∉ C := fun hm => hR.1 i hi (hpre i hm)
  simpa [endingRank, he, Finset.card_insert_of_notMem hn] using hh _ (chain_insert hi hc hpre)

theorem endingRank_lt_of_rel (hR : StrictOn s R) {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    (hij : R i j) : endingRank s R i < endingRank s R j := by
  obtain ⟨C, hC, he⟩ := Finset.exists_mem_eq_sup _
    (show (precedingChains s R i).Nonempty from ⟨∅, empty_mem_precedingChains i⟩) Finset.card
  obtain ⟨hc, hpre⟩ := mem_filter.mp hC
  have hn : i ∉ C := fun hm => hR.1 i hi (hpre i hm)
  have hC' : insert i C ∈ precedingChains s R j := by
    refine mem_filter.mpr ⟨chain_insert hi hc hpre, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hij
    · exact hR.2 k ((mem_chains.mp hc).1 hk) i hi j hj (hpre k hk) hij
  have h := Finset.le_sup (f := Finset.card) hC'
  rw [Finset.card_insert_of_notMem hn] at h
  simp only [endingRank, he]
  omega

theorem left_nonneg (i : α) : 0 ≤ left s R a i := by
  simpa using sum_le_left (a := a) (i := i) (empty_mem_chains (s := s) (R := R)) (by simp)

theorem right_le_one (hR : StrictOn s R) (ha : Feasible s R a) {i : α} (hi : i ∈ s) :
    left s R a i + a i ≤ 1 := by
  obtain ⟨C, hC, hRi, he⟩ := left_eq_sum (s := s) (R := R) (a := a) i
  have hn : i ∉ C := fun hm => hR.1 i hi (hRi i hm)
  simpa [Finset.sum_insert hn, he, add_comm] using ha.bound _ (chain_insert hi hC hRi)

theorem right_le_left (hR : StrictOn s R) {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : R i j) :
    left s R a i + a i ≤ left s R a j := by
  obtain ⟨C, hC, hRi, he⟩ := left_eq_sum (s := s) (R := R) (a := a) i
  have hn : i ∉ C := fun hm => hR.1 i hi (hRi i hm)
  have hp : ∀ k ∈ insert i C, R k j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hij
    · exact hR.2 k ((mem_chains.mp hC).1 hk) i hi j hj (hRi k hk) hij
  simpa [Finset.sum_insert hn, he, add_comm] using sum_le_left (a := a) (chain_insert hi hC hRi) hp

theorem exists_intervals (hR : StrictOn s R) (ha : Feasible s R a) :
    ∃ l : α → ℝ, (∀ i ∈ s, 0 ≤ l i ∧ l i + a i ≤ 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, R i j → l i + a i ≤ l j :=
  ⟨left s R a, fun i hi => ⟨left_nonneg i, right_le_one hR ha hi⟩,
    fun _ hi _ hj hij => right_le_left hR hi hj hij⟩

theorem packed_intervals {l : α → ℝ} {C : Finset α} (hpos : ∀ i ∈ C, 0 < a i)
    (hsep : (C : Set α).Pairwise (fun i j => l i + a i ≤ l j ∨ l j + a j ≤ l i))
    {b e : ℝ} (hbe : b ≤ e) (hle : ∀ i ∈ C, b ≤ l i ∧ l i + a i ≤ e) :
    (∑ i ∈ C, a i) ≤ e - b ∧
      ((∑ i ∈ C, a i) = e - b → ∀ t ∈ Set.Ico b e, ∃ i ∈ C, t ∈ Set.Ico (l i) (l i + a i)) := by
  induction C using Finset.strongInductionOn generalizing b e with
  | _ C ih =>
    by_cases hne : C.Nonempty
    · obtain ⟨i, hi, himax⟩ := Finset.exists_max_image C l hne
      have hpre (j : α) (hj : j ∈ C.erase i) : l j + a j ≤ l i := by
        have hjC := Finset.mem_of_mem_erase hj
        have hjne := (Finset.mem_erase.mp hj).1
        rcases hsep hjC hi hjne with hji | hij
        · exact hji
        · linarith [himax j hjC, hpos i hi]
      obtain ⟨hb, hcover⟩ := ih (C.erase i) (Finset.erase_ssubset hi)
        (fun j hj => hpos j (Finset.mem_of_mem_erase hj))
        (hsep.mono (Finset.erase_subset _ _)) (hle i hi).1
        (fun j hj => ⟨(hle j (Finset.mem_of_mem_erase hj)).1, hpre j hj⟩)
      have hsum := Finset.sum_erase_add C a hi
      have hie := (hle i hi).2
      refine ⟨by linarith, ?_⟩
      intro he t ht
      have hei : l i + a i = e := by linarith
      by_cases htl : t < l i
      · obtain ⟨j, hj, hjt⟩ := hcover (by linarith) t ⟨ht.1, htl⟩
        exact ⟨j, Finset.mem_of_mem_erase hj, hjt⟩
      · exact ⟨i, hi, le_of_not_gt htl, hei ▸ ht.2⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst C
      simp only [Finset.sum_empty]
      refine ⟨sub_nonneg.mpr hbe, ?_⟩
      intro heq t ht
      exact False.elim (by linarith [ht.1, ht.2])

theorem tight_interval_unique {l : α → ℝ} (ha : Feasible s R a)
    (hb : ∀ i ∈ s, 0 ≤ l i ∧ l i + a i ≤ 1)
    (hl : ∀ i ∈ s, ∀ j ∈ s, R i j → l i + a i ≤ l j)
    {C : Finset α} (hC : C ∈ chains s R) (htight : ∑ i ∈ C, a i = 1)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) : ∃! i, i ∈ C ∧ t ∈ Set.Ico (l i) (l i + a i) := by
  have hsub := (mem_chains.mp hC).1
  have hsep : (C : Set α).Pairwise (fun i j => l i + a i ≤ l j ∨ l j + a j ≤ l i) := by
    intro i hi j hj hne
    exact ((mem_chains.mp hC).2 hi hj hne).imp (hl i (hsub hi) j (hsub hj)) (hl j (hsub hj) i (hsub hi))
  obtain ⟨i, hi, hit⟩ := (packed_intervals (fun i hi => ha.pos i (hsub hi)) hsep (by norm_num)
    (fun i hi => hb i (hsub hi))).2 (by simpa using htight) t ht
  refine ⟨i, ⟨hi, hit⟩, ?_⟩
  intro j hj
  by_contra hji
  rcases (mem_chains.mp hC).2 hj.1 hi hji with hjR | hiR
  · have ho := hl j (hsub hj.1) i (hsub hi) hjR
    linarith [hj.2.2, hit.1]
  · have ho := hl i (hsub hi) j (hsub hj.1) hiR
    linarith [hit.2, hj.2.1]

theorem OptimalLaw.uniform {π l : α → ℝ} {q : Finset α → ℝ} (h : OptimalLaw s R π a q)
    (hb : ∀ i ∈ s, 0 ≤ l i ∧ l i + a i ≤ 1)
    (hl : ∀ i ∈ s, ∀ j ∈ s, R i j → l i + a i ≤ l j)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ∑ i ∈ s, (if t ∈ Set.Ico (l i) (l i + a i) then π i / a i else 0) = 1 := by
  let u : α → ℝ := fun i => if t ∈ Set.Ico (l i) (l i + a i) then 1 else 0
  calc
    _ = ∑ i ∈ s, u i * marginal s R q i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp [u]
      split_ifs
      · rw [one_mul, h.marginal_eq i hi, mul_comm, mul_div_cancel_right₀ _ (h.feasible.pos i hi).ne']
      · simp
    _ = ∑ C ∈ chains s R, q C := by
      rw [sum_mul_marginal]
      refine Finset.sum_congr rfl fun C hC => ?_
      by_cases hq : 0 < q C
      · obtain ⟨i, hi, hu⟩ := tight_interval_unique h.feasible hb hl hC (h.tight C hC hq) ht
        have hs : ∑ j ∈ C, u j = 1 := by
          rw [Finset.sum_eq_single i]
          · exact ite_eq_left hi.2
          · intro j hj hji
            exact ite_eq_right (fun hmem => hji (hu j ⟨hj, hmem⟩))
          · exact fun hn => (hn hi.1).elim
        simp [hs]
      · have hzero : q C = 0 := le_antisymm (le_of_not_gt hq) (h.nonneg C hC)
        simp [hzero]
    _ = 1 := h.total

end Erdos838.Poset
