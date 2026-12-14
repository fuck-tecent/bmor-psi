import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

private lemma fin_succ_val {n : ℕ} (i : Fin (n + 3)) :
    (i + 1).val = (i.val + 1) % (n + 3) := by
  rw [Fin.val_add]
  have h1 : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

private lemma fin_succ_val_lt {n : ℕ} {i : Fin (n + 3)} (h : i.val + 1 < n + 3) :
    (i + 1).val = i.val + 1 := by
  rw [fin_succ_val, Nat.mod_eq_of_lt h]

private lemma fin_succ_val_last {n : ℕ} {i : Fin (n + 3)} (h : i.val = n + 2) :
    (i + 1).val = 0 := by
  rw [fin_succ_val, h]
  exact Nat.mod_self (n + 3)

private lemma fin_add_one_injective {n : ℕ} :
    Function.Injective (fun i : Fin (n + 3) => i + 1) := by
  intro i j h
  have hv : (i + 1).val = (j + 1).val := congrArg Fin.val h
  by_cases hi : i.val + 1 < n + 3 <;> by_cases hj : j.val + 1 < n + 3
  · rw [fin_succ_val_lt hi, fin_succ_val_lt hj] at hv
    exact Fin.ext (by omega)
  · have hj' : j.val = n + 2 := by omega
    rw [fin_succ_val_lt hi, fin_succ_val_last hj'] at hv
    omega
  · have hi' : i.val = n + 2 := by omega
    rw [fin_succ_val_last hi', fin_succ_val_lt hj] at hv
    omega
  · have hi' : i.val = n + 2 := by omega
    have hj' : j.val = n + 2 := by omega
    exact Fin.ext (by omega)

private def finPrev {n : ℕ} (i : Fin (n + 3)) : Fin (n + 3) :=
  if h : i.val = 0 then ⟨n + 2, by omega⟩ else ⟨i.val - 1, by omega⟩

private lemma finPrev_add_one {n : ℕ} (i : Fin (n + 3)) :
    finPrev i + 1 = i := by
  unfold finPrev
  split_ifs with h
  · apply Fin.ext
    rw [fin_succ_val_last (by simp)]
    exact h.symm
  · apply Fin.ext
    rw [fin_succ_val_lt (by simp; omega)]
    simp
    omega

private def ringDist {n : ℕ} (i₀ i : Fin (n + 3)) : ℕ :=
  if i₀.val ≤ i.val then i.val - i₀.val else i.val + (n + 3) - i₀.val

private lemma ringDist_succ {n : ℕ} {i₀ i : Fin (n + 3)}
    (hi : i ≠ i₀) (his : i + 1 ≠ i₀) :
    ringDist i₀ (i + 1) = ringDist i₀ i + 1 := by
  have hi_ne : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
  have his_ne : (i + 1).val ≠ i₀.val := fun h => his (Fin.ext h)
  by_cases hlt : i.val + 1 < n + 3
  · have hv : (i + 1).val = i.val + 1 := fin_succ_val_lt hlt
    unfold ringDist
    rw [hv]
    rw [hv] at his_ne
    split_ifs <;> omega
  · have hlast : i.val = n + 2 := by omega
    have hv : (i + 1).val = 0 := fin_succ_val_last hlast
    unfold ringDist
    rw [hv]
    rw [hv] at his_ne
    split_ifs <;> omega

private lemma triple_eq_imp_label_eq {m n : ℕ} {link label : Fin (n + 3) → Fin m}
    (hdisj : ∀ i j, label i ≠ link j) {i j : Fin (n + 3)}
    (h : ({link i, link (i + 1), label i} : Finset (Fin m)) =
      ({link j, link (j + 1), label j} : Finset (Fin m))) :
    label i = label j := by
  have hmem : label i ∈ ({link j, link (j + 1), label j} : Finset (Fin m)) := by
    rw [← h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h3
  · exact absurd h1 (hdisj i j)
  · exact absurd h2 (hdisj i (j + 1))
  · exact h3

private lemma triple_disjoint {m n : ℕ} {link label : Fin (n + 3) → Fin m}
    (hlink : Function.Injective link) (hdisj : ∀ i j, label i ≠ link j)
    {i j : Fin (n + 3)} (hne : i ≠ j) (hji : j ≠ i + 1) (hij : i ≠ j + 1)
    (hl : label i ≠ label j) :
    Disjoint ({link i, link (i + 1), label i} : Finset (Fin m))
      ({link j, link (j + 1), label j} : Finset (Fin m)) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
  rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h
  · exact hne (hlink h)
  · exact hij (hlink h)
  · exact hdisj j i h.symm
  · exact hji (hlink h).symm
  · exact hne (fin_add_one_injective (hlink h))
  · exact hdisj j (i + 1) h.symm
  · exact hdisj i j h
  · exact hdisj i (j + 1) h
  · exact hl h

theorem Conjectures.Erdos.TuzaPrivateLinkRingReduction : (by
  classical
  exact ∀ (m n : ℕ) (H : Finset (Finset (Fin m)))
    (link label : Fin (n + 3) → Fin m),
    let T := fun i : Fin (n + 3) => ({link i, link (i + 1), label i} : Finset (Fin m))
    Function.Injective link →
    (∀ i j, label i ≠ link j) →
    (∀ i, T i ∈ H) →
    (∀ i S, S ∈ H → link (i + 1) ∈ S → S = T i ∨ S = T (i + 1)) →
    ∃ (P : Finset (Finset (Fin m))) (F : Finset (Fin m)),
      P.Nonempty ∧ F.Nonempty ∧
      P ⊆ Finset.univ.image T ∧ F ⊆ Finset.univ.biUnion T ∧
      F.card ≤ 2 * P.card ∧
      (∀ S ∈ P, ∀ U ∈ P, S ≠ U → Disjoint S U) ∧
      (∀ S ∈ H, (∃ U ∈ P, (S ∩ U).Nonempty) → (S ∩ F).Nonempty)) := by
  classical
  intro m n H link label T hlink hdisj _hT hpriv
  have hpriv_left : ∀ i S, S ∈ H → link i ∈ S → S = T (finPrev i) ∨ S = T i := by
    intro i S hS hmem
    have hmem' : link (finPrev i + 1) ∈ S := by
      rw [finPrev_add_one]
      exact hmem
    have hres := hpriv (finPrev i) S hS hmem'
    rw [finPrev_add_one] at hres
    exact hres
  by_cases hcase : (n + 3) % 2 = 0 ∨ ¬ Function.Injective label
  · -- Case 1: even ring length or repeated third label
    let vals : Finset (Fin m) := Finset.univ.image label
    let rep : Fin m → Fin (n + 3) := fun v =>
      if h : ∃ i : Fin (n + 3), label i = v then Classical.choose h else ⟨0, by omega⟩
    have hlabel_rep : ∀ v ∈ vals, label (rep v) = v := by
      intro v hv
      have hex : ∃ i : Fin (n + 3), label i = v := by
        rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      simp only [rep, hex, dite_true]
      exact Classical.choose_spec hex
    let R : Finset (Fin (n + 3)) := vals.image rep
    have hrep_inj : Set.InjOn rep (vals : Set (Fin m)) := by
      intro u hu v hv huv
      have hu' := hlabel_rep u hu
      have hv' := hlabel_rep v hv
      rw [← hu', ← hv', huv]
    have hR_card : R.card = vals.card := Finset.card_image_of_injOn hrep_inj
    have hlabel_inj_R : Set.InjOn label (R : Set (Fin (n + 3))) := by
      intro i hi j hj hij
      rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
      rw [hlabel_rep u hu, hlabel_rep v hv] at hij
      rw [hij]
    have hvals_ne : vals.Nonempty :=
      ⟨label ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have hR_bipart : ∃ A : Finset (Fin (n + 3)),
        A ⊆ R ∧ R.card ≤ 2 * A.card ∧ (∀ i ∈ A, ∀ j ∈ A, j ≠ i + 1) := by
      rcases hcase with heven | hnotinj
      · let A₀ := R.filter (fun i => i.val % 2 = 0)
        let B₀ := R.filter (fun i => i.val % 2 = 1)
        have hpart : R.card ≤ A₀.card + B₀.card := by
          have hsub : R ⊆ A₀ ∪ B₀ := by
            intro i hi
            rw [Finset.mem_union]
            by_cases hp : i.val % 2 = 0
            · left; exact Finset.mem_filter.mpr ⟨hi, hp⟩
            · right; exact Finset.mem_filter.mpr ⟨hi, by omega⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le A₀ B₀)
        have hstep : ∀ i : Fin (n + 3), (i + 1).val % 2 ≠ i.val % 2 := by
          intro i
          by_cases hlt : i.val + 1 < n + 3
          · rw [fin_succ_val_lt hlt]; omega
          · have hlast : i.val = n + 2 := by omega
            rw [fin_succ_val_last hlast]; omega
        by_cases hcmp : B₀.card ≤ A₀.card
        · refine ⟨A₀, Finset.filter_subset _ R, by omega, ?_⟩
          intro i hi j hj hji
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          have hne := hstep i
          rw [← hji] at hne
          omega
        · refine ⟨B₀, Finset.filter_subset _ R, by omega, ?_⟩
          intro i hi j hj hji
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          have hne := hstep i
          rw [← hji] at hne
          omega
      · have hex_miss : ∃ i₀ : Fin (n + 3), i₀ ∉ R := by
          by_contra hall
          push Not at hall
          apply hnotinj
          intro i j hij
          exact hlabel_inj_R (hall i) (hall j) hij
        rcases hex_miss with ⟨i₀, hi₀⟩
        let A₀ := R.filter (fun i => ringDist i₀ i % 2 = 0)
        let B₀ := R.filter (fun i => ringDist i₀ i % 2 = 1)
        have hpart : R.card ≤ A₀.card + B₀.card := by
          have hsub : R ⊆ A₀ ∪ B₀ := by
            intro i hi
            rw [Finset.mem_union]
            by_cases hp : ringDist i₀ i % 2 = 0
            · left; exact Finset.mem_filter.mpr ⟨hi, hp⟩
            · right; exact Finset.mem_filter.mpr ⟨hi, by omega⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le A₀ B₀)
        have hstep : ∀ i ∈ R, ∀ j ∈ R, j = i + 1 →
            ringDist i₀ j % 2 ≠ ringDist i₀ i % 2 := by
          intro i hi j hj hji
          have hi_ne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          have hj_ne : i + 1 ≠ i₀ := fun h => hi₀ (h ▸ hji ▸ hj)
          have hd := ringDist_succ hi_ne hj_ne
          rw [← hji] at hd
          omega
        by_cases hcmp : B₀.card ≤ A₀.card
        · refine ⟨A₀, Finset.filter_subset _ R, by omega, ?_⟩
          intro i hi j hj hji
          have hi_mem := Finset.mem_filter.mp hi
          have hj_mem := Finset.mem_filter.mp hj
          have hne := hstep i hi_mem.1 j hj_mem.1 hji
          omega
        · refine ⟨B₀, Finset.filter_subset _ R, by omega, ?_⟩
          intro i hi j hj hji
          have hi_mem := Finset.mem_filter.mp hi
          have hj_mem := Finset.mem_filter.mp hj
          have hne := hstep i hi_mem.1 j hj_mem.1 hji
          omega
    rcases hR_bipart with ⟨A, hAR, hcard_A, hnonadj⟩
    have hA_ne : A.Nonempty := by
      have hpos : 0 < A.card := by
        have hvpos : 0 < vals.card := Finset.Nonempty.card_pos hvals_ne
        omega
      exact Finset.card_pos.mp hpos
    have hT_inj_A : Set.InjOn T (A : Set (Fin (n + 3))) := by
      intro i hi j hj hTij
      have hlij := triple_eq_imp_label_eq hdisj hTij
      exact hlabel_inj_R (hAR hi) (hAR hj) hlij
    let P : Finset (Finset (Fin m)) := A.image T
    let F : Finset (Fin m) := vals
    refine ⟨P, F, hA_ne.image T, hvals_ne, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.image_subset_image (Finset.subset_univ A)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [T]⟩
    · have hP_card : P.card = A.card := Finset.card_image_of_injOn hT_inj_A
      have hF_card : F.card = vals.card := rfl
      omega
    · intro S hS U hU hSU
      rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hU with ⟨j, hj, rfl⟩
      have hne : i ≠ j := fun h => hSU (by rw [h])
      have hji : j ≠ i + 1 := hnonadj i hi j hj
      have hij : i ≠ j + 1 := hnonadj j hj i hi
      have hl : label i ≠ label j := fun h => hne (hlabel_inj_R (hAR hi) (hAR hj) h)
      exact triple_disjoint hlink hdisj hne hji hij hl
    · intro S hS hmeet
      rcases hmeet with ⟨U, hU, x, hx⟩
      rcases Finset.mem_image.mp hU with ⟨i, _hi, rfl⟩
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxS, hxT⟩
      have hit_T : ∀ k : Fin (n + 3), (T k ∩ F).Nonempty := by
        intro k
        refine ⟨label k, Finset.mem_inter.mpr ⟨by simp [T], ?_⟩⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl
      · rcases hpriv_left i S hS hxS with rfl | rfl
        · exact hit_T (finPrev i)
        · exact hit_T i
      · rcases hpriv i S hS hxS with rfl | rfl
        · exact hit_T i
        · exact hit_T (i + 1)
      · exact ⟨label i, Finset.mem_inter.mpr ⟨hxS,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
  · -- Case 2: odd ring length and injective third label
    push Not at hcase
    rcases hcase with ⟨hodd_ne, hlabel_inj⟩
    have hodd : (n + 3) % 2 = 1 := by omega
    have hn_even : n % 2 = 0 := by omega
    let i0 : Fin (n + 3) := ⟨0, by omega⟩
    let ilast : Fin (n + 3) := ⟨n + 2, by omega⟩
    let A : Finset (Fin (n + 3)) := Finset.univ.filter (fun i => i.val % 2 = 0 ∧ i.val ≤ n)
    let B : Finset (Fin (n + 3)) := Finset.univ.filter (fun i => i.val % 2 = 1 ∧ i.val ≤ n)
    let Lset : Finset (Fin (n + 3)) := Finset.univ.filter (fun i => i.val ≤ n)
    have hi0_A : i0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by simp [i0]⟩
    have hB_img : B.image (fun i => i + 1) ⊆ A.erase i0 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      have hi' := (Finset.mem_filter.mp hi).2
      have hlt : i.val + 1 < n + 3 := by omega
      have hv : (i + 1).val = i.val + 1 := fin_succ_val_lt hlt
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro heq
        have h0 : (i + 1).val = 0 := congrArg Fin.val heq
        omega
      · omega
      · omega
    have hB_le : B.card + 1 ≤ A.card := by
      have h1 : B.card = (B.image (fun i => i + 1)).card :=
        (Finset.card_image_of_injective B fin_add_one_injective).symm
      have h2 : (B.image (fun i => i + 1)).card ≤ (A.erase i0).card :=
        Finset.card_le_card hB_img
      have h3 : (A.erase i0).card + 1 = A.card := Finset.card_erase_add_one hi0_A
      omega
    have hL_le : Lset.card ≤ A.card + B.card := by
      have hsub : Lset ⊆ A ∪ B := by
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_union]
        by_cases hp : i.val % 2 = 0
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp, hi'⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, hi'⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    let P : Finset (Finset (Fin m)) := A.image T
    let F : Finset (Fin m) := insert (link ilast) (Lset.image label)
    have hT_inj : Function.Injective T := by
      intro i j hTij
      exact hlabel_inj (triple_eq_imp_label_eq hdisj hTij)
    have hA_nonadj : ∀ i ∈ A, ∀ j ∈ A, j ≠ i + 1 := by
      intro i hi j hj hji
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hv : (i + 1).val = i.val + 1 := fin_succ_val_lt (by omega)
      have hjeq : j.val = (i + 1).val := congrArg Fin.val hji
      omega
    have hit_T : ∀ k : Fin (n + 3), (T k ∩ F).Nonempty := by
      intro k
      by_cases hk : k.val ≤ n
      · refine ⟨label k, Finset.mem_inter.mpr ⟨by simp [T], ?_⟩⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩)
      · by_cases hk1 : k.val = n + 1
        · have hsucc : k + 1 = ilast := by
            apply Fin.ext
            rw [fin_succ_val_lt (by omega)]
            simp [ilast, hk1]
          refine ⟨link ilast, Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
          rw [← hsucc]
          simp [T]
        · have hk2 : k = ilast := Fin.ext (by simp [ilast]; omega)
          refine ⟨link ilast, Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
          rw [hk2]
          simp [T]
    refine ⟨P, F, ⟨T i0, Finset.mem_image.mpr ⟨i0, hi0_A, rfl⟩⟩,
      ⟨link ilast, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.image_subset_image (Finset.subset_univ A)
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_biUnion.mpr ⟨ilast, Finset.mem_univ ilast, by simp [T]⟩
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [T]⟩
    · have hP_card : P.card = A.card := Finset.card_image_of_injective A hT_inj
      have hF_le : F.card ≤ (Lset.image label).card + 1 := Finset.card_insert_le _ _
      have himg_le : (Lset.image label).card ≤ Lset.card := Finset.card_image_le
      omega
    · intro S hS U hU hSU
      rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hU with ⟨j, hj, rfl⟩
      have hne : i ≠ j := fun h => hSU (by rw [h])
      have hji : j ≠ i + 1 := hA_nonadj i hi j hj
      have hij : i ≠ j + 1 := hA_nonadj j hj i hi
      have hl : label i ≠ label j := fun h => hne (hlabel_inj h)
      exact triple_disjoint hlink hdisj hne hji hij hl
    · intro S hS hmeet
      rcases hmeet with ⟨U, hU, x, hx⟩
      rcases Finset.mem_image.mp hU with ⟨i, hi, rfl⟩
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxS, hxT⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl
      · rcases hpriv_left i S hS hxS with rfl | rfl
        · exact hit_T (finPrev i)
        · exact hit_T i
      · rcases hpriv i S hS hxS with rfl | rfl
        · exact hit_T i
        · exact hit_T (i + 1)
      · have hi_le : i.val ≤ n := (Finset.mem_filter.mp hi).2.2
        refine ⟨label i, Finset.mem_inter.mpr ⟨hxS, ?_⟩⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_le⟩, rfl⟩)
