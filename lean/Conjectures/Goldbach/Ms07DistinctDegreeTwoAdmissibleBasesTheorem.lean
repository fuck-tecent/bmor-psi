import Mathlib

theorem Conjectures.Goldbach.Ms07DistinctDegreeTwoAdmissibleBasesTheorem : (letI := Classical.propDecidable;
∀ (k : ℕ) (P : Fin (k + 1) → Polynomial ℤ),
  1 ≤ k →
  Function.Injective P →
  P 0 = 0 →
  (∀ i : Fin (k + 1), (P i).coeff 0 = 0) →
  let D : ℕ := (Finset.univ : Finset (Fin (k + 1))).sup (fun i => (P i).natDegree)
  let isAdmBase : Fin (k + 1) → Prop := fun b =>
    ∀ i1 i2 : Fin (k + 1), i1 ≠ b → i2 ≠ b → i1 ≠ i2 →
      (P i1 - P b).natDegree ≠ (P i2 - P b).natDegree
  let isFullScale : Fin (k + 1) → Prop := fun j =>
    ∀ i : Fin (k + 1), i ≠ j → (P j - P i).natDegree = D
  let admSet : Finset (Fin (k + 1)) :=
    (Finset.univ : Finset (Fin (k + 1))).filter isAdmBase
  admSet.Nonempty →
    admSet.card = 2 ∧
    ∀ j : Fin (k + 1),
      (∃ b ∈ admSet, b ≠ j) ∧
      (∀ b ∈ admSet, b ≠ j → ((P j - P b).natDegree = D ↔ isFullScale j))) := by
  intro k P hk hinj h0 hc D isAdmBase isFullScale admSet hne
  have hsymm : ∀ i j, (P i - P j).natDegree = (P j - P i).natDegree := fun i j => by
    rw [← Polynomial.natDegree_neg, neg_sub]
  have hiso : ∀ a b c, (P a - P b).natDegree < (P b - P c).natDegree →
      (P a - P c).natDegree = (P b - P c).natDegree := by
    intro a b c h
    have : P a - P c = (P a - P b) + (P b - P c) := by ring
    rw [this, Polynomial.natDegree_add_eq_right_of_natDegree_lt h]
  have hle : ∀ x y, (P x - P y).natDegree ≤ D := fun x y =>
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ x))
      (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ y)))
  have hmem : ∀ b, b ∈ admSet ↔ isAdmBase b := fun b => by simp [admSet]
  have hfull : ∀ c j, isAdmBase c → j ≠ c → (P j - P c).natDegree = D → isFullScale j := by
    intro c j hc' hjc hD i hij
    by_cases hic : i = c
    · rw [hic]; exact hD
    · have h1 : (P i - P c).natDegree ≠ (P j - P c).natDegree := hc' i j hic hjc hij
      rw [hD] at h1
      have h2 : (P i - P c).natDegree < (P c - P j).natDegree := by
        rw [← hsymm j c, hD]; exact lt_of_le_of_ne (hle i c) h1
      have h3 := hiso i c j h2
      rw [hsymm j i, h3, hsymm c j, hD]
  obtain ⟨b, hb⟩ := hne
  have hb' : isAdmBase b := (hmem b).1 hb
  have hne2 : (Finset.univ.erase b).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.erase b)
    (fun i => (P b - P i).natDegree) hne2
  have hab : a ≠ b := Finset.ne_of_mem_erase ha
  have hlt : ∀ i, i ≠ a → i ≠ b → (P b - P a).natDegree < (P b - P i).natDegree := by
    intro i hia hib
    have h1 := hmin i (Finset.mem_erase.2 ⟨hib, Finset.mem_univ _⟩)
    have h2 : (P i - P b).natDegree ≠ (P a - P b).natDegree := hb' i a hib hab hia
    rw [hsymm i b, hsymm a b] at h2
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have heq : ∀ i, i ≠ a → i ≠ b → (P i - P a).natDegree = (P i - P b).natDegree := by
    intro i hia hib
    have h3 := hiso a b i ((hsymm a b).trans_lt (hlt i hia hib))
    rw [hsymm i a, h3, hsymm b i]
  have ha' : isAdmBase a := by
    intro i1 i2 h1 h2 h12
    by_cases e1 : i1 = b
    · have e2 : i2 ≠ b := fun h => h12 (e1.trans h.symm)
      rw [e1, heq i2 h2 e2, hsymm i2 b]
      exact ne_of_lt (hlt i2 h2 e2)
    · by_cases e2 : i2 = b
      · rw [e2, heq i1 h1 e1, hsymm i1 b]
        exact (ne_of_lt (hlt i1 h1 e1)).symm
      · rw [heq i1 h1 e1, heq i2 h2 e2]
        exact hb' i1 i2 e1 e2 h12
  have hnot : ∀ c, c ≠ a → c ≠ b → ¬ isAdmBase c := by
    intro c hca hcb hc'
    apply hc' a b (Ne.symm hca) (Ne.symm hcb) hab
    rw [hsymm a c, hsymm b c]
    exact heq c hca hcb
  have hset : admSet = {a, b} := by
    ext c
    rw [hmem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc'
      by_contra hh
      push Not at hh
      exact hnot c hh.1 hh.2 hc'
    · rintro (rfl | rfl)
      · exact ha'
      · exact hb'
  refine ⟨by rw [hset, Finset.card_pair hab], fun j => ⟨?_, ?_⟩⟩
  · by_cases hj : j = b
    · refine ⟨a, by rw [hset]; simp, ?_⟩
      rw [hj]; exact hab
    · exact ⟨b, hb, fun h => hj h.symm⟩
  · intro c hc hcj
    constructor
    · intro hD
      exact hfull c j ((hmem c).1 hc) (Ne.symm hcj) hD
    · intro hF
      exact hF c hcj
