import Mathlib

open Finset
private abbrev Fam := Finset (ℕ × ℕ)
private def cover (T : Fam) := T.biUnion (fun z => Ico z.1 z.2)
private def bit (T : Fam) (i : ℕ) : ℕ := if i ∈ cover T then 1 else 0
private def budget (T : Fam) (i : ℕ) := (T.filter fun z => i < z.2).card

private lemma small (T : Fam) (i : ℕ) : bit T i ≤ 1 := by
  unfold bit
  split <;> omega

private lemma charge (T : Fam) (i : ℕ) :
    budget T (i+1) + (bit T i - bit T (i+1)) ≤ budget T i := by
  unfold budget
  have h : (T.filter fun z => i+1 < z.2) ⊆ T.filter fun z => i < z.2 := by
    intro z hz
    simp only [mem_filter] at *
    exact ⟨hz.1, by omega⟩
  by_cases e : i ∈ cover T ∧ i+1 ∉ cover T
  · obtain ⟨z,hz,hi⟩ := mem_biUnion.mp e.1
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have hn : ¬ i+1 < z.2 := fun hh =>
      e.2 (mem_biUnion.mpr ⟨z,hz,mem_Ico.mpr ⟨by omega,hh⟩⟩)
    have lt := card_lt_card (show (T.filter fun z => i+1 < z.2) ⊂ T.filter fun z => i < z.2 from
      ⟨h,fun sub => hn (mem_filter.mp (sub (mem_filter.mpr ⟨hz,hr⟩))).2⟩)
    have := small T i
    omega
  · have := card_le_card h
    unfold bit
    split_ifs <;> simp_all only [not_true_eq_false, and_true, true_and, not_false_eq_true] <;> omega

private lemma extendAt (T : Fam) (i x : ℕ) (hx : x ≤ 1) :
    ∃ S : Fam, S.card ≤ T.card + (x - bit T (i+1)) ∧ bit S i = x ∧
      ∀ j, i < j → bit S j = bit T j := by
  let R := T.image fun z => (max (i+1) z.1,z.2)
  have hc : R.card ≤ T.card := card_image_le
  have hr (j : ℕ) : j ∈ cover R ↔ i < j ∧ j ∈ cover T := by
    simp only [cover,R,mem_biUnion,mem_image,mem_Ico]
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,hm,hu⟩
      exact ⟨(max_le_iff.mp hm).1,z,hz,(max_le_iff.mp hm).2,hu⟩
    · rintro ⟨h,z,hz,hl,hu⟩
      exact ⟨_,⟨z,hz,rfl⟩,max_le h hl,hu⟩
  by_cases h : x = 0
  · refine ⟨R,by omega,by simp [bit,hr,h],?_⟩
    intro j hj
    simp [bit,hr,hj]
  have he : x = 1 := by omega
  by_cases hn : i+1 ∈ cover T
  · obtain ⟨z,hz,hl,hu⟩ := (show ∃ z ∈ T, z.1 ≤ i+1 ∧ i+1 < z.2 by
      simpa [cover] using hn)
    let w := (i+1,z.2)
    have hw : w ∈ R := mem_image.mpr ⟨z,hz,by simp [w,max_eq_left hl]⟩
    let S := insert (i,z.2) (R.erase w)
    have hs : S.card ≤ T.card := by
      have := card_insert_le (i,z.2) (R.erase w)
      rw [card_erase_of_mem hw] at this
      have := card_pos.mpr ⟨w,hw⟩
      unfold S
      omega
    refine ⟨S,by omega,?_,?_⟩
    · have hi : i ∈ cover S := mem_biUnion.mpr ⟨(i,z.2),mem_insert_self ..,
        mem_Ico.mpr ⟨le_rfl,by dsimp; omega⟩⟩
      simp [bit,hi,he]
    intro j hj
    have eq : j ∈ cover S ↔ j ∈ cover R := by
      constructor
      · intro hj'
        obtain ⟨v,hv,hjv⟩ := mem_biUnion.mp hj'
        rcases mem_insert.mp hv with rfl|ha
        · exact mem_biUnion.mpr ⟨w,hw,mem_Ico.mpr ⟨hj,(mem_Ico.mp hjv).2⟩⟩
        exact mem_biUnion.mpr ⟨v,(mem_erase.mp ha).2,hjv⟩
      · intro hj'
        obtain ⟨v,hv,hjv⟩ := mem_biUnion.mp hj'
        by_cases hvw : v = w
        · subst v
          exact mem_biUnion.mpr ⟨(i,z.2),mem_insert_self ..,mem_Ico.mpr ⟨hj.le,(mem_Ico.mp hjv).2⟩⟩
        exact mem_biUnion.mpr ⟨v,mem_insert_of_mem (mem_erase.mpr ⟨hvw,hv⟩),hjv⟩
    simp [bit,eq,hr,hj]
  · refine ⟨insert (i,i+1) R,?_,by simp [bit,cover,he],?_⟩
    · simp only [bit,ite_eq_right hn,he,Nat.sub_zero]
      exact (card_insert_le ..).trans (by omega)
    intro j hj
    have eq : j ∈ cover (insert (i,i+1) R) ↔ j ∈ cover R := by
      simp [cover,hj.ne']
    simp [bit,eq,hr,hj]

private def bal (a b x y : ℕ) := a ≤ b + 1 ∧ b ≤ a + 1 ∧
  (a < b → x ≤ y) ∧ (b < a → y ≤ x)

private lemma pick (a b x y n : ℕ) (h : bal a b x y) (hx : x ≤ 1) (hy : y ≤ 1)
    (hn : n ≤ 2) :
    ∃ u v : ℕ, u ≤ 1 ∧ v ≤ 1 ∧ u+v = n ∧
      (u-x)+(v-y) ≤ n-(x+y) ∧ bal (a+(u-x)) (b+(v-y)) u v := by
  unfold bal at *
  by_cases h0 : n = 0
  · exact ⟨0,0,by omega⟩
  by_cases h2 : n = 2
  · exact ⟨1,1,by omega⟩
  by_cases hc : 0 < x ∧ (y = 0 ∨ b ≤ a) ∨ x+y = 0 ∧ a ≤ b
  · exact ⟨1,0,by omega⟩
  · exact ⟨0,1,by omega⟩

private lemma rebalance (P Q : Fam) (i d : ℕ)
    (stop : ∀ j, i+d ≤ j → bit P j + bit Q j = 0) :
    ∃ (T S : Fam) (a b : ℕ), T.card ≤ a ∧ S.card ≤ b ∧
      a+b ≤ budget P i + budget Q i ∧ bal a b (bit T i) (bit S i) ∧
      ∀ j, i ≤ j → bit T j + bit S j = bit P j + bit Q j := by
  induction d generalizing i with
  | zero =>
    refine ⟨∅,∅,0,0,by simp,by simp,by omega,by simp [bal],?_⟩
    intro j hj
    rw [stop j (by omega)]
    simp [bit,cover]
  | succ d ih =>
    obtain ⟨T,S,a,b,ht,hs,hc,hb,he⟩ := ih (i+1) (by
      intro j hj
      exact stop j (by omega))
    obtain ⟨u,v,hu,hv,hn,hcost,hbal⟩ :=
      pick a b _ _ (bit P i + bit Q i) hb (small ..) (small ..)
        (Nat.add_le_add (small ..) (small ..))
    obtain ⟨T',ht',et,ft⟩ := extendAt T i u hu
    obtain ⟨S',hs',es,fs⟩ := extendAt S i v hv
    refine ⟨T',S',a+(u-bit T (i+1)),b+(v-bit S (i+1)),by omega,by omega,?_,?_,?_⟩
    · rw [he (i+1) le_rfl] at hcost
      have hp := charge P i
      have hq := charge Q i
      omega
    · rwa [et,es]
    · intro j hj
      rcases hj.eq_or_lt with rfl|hlt
      · rwa [et,es]
      rw [ft j hlt,fs j hlt,he j hlt]

private lemma countBits (D : Finset ℕ) (T : Fam) :
    ∑ j ∈ D, bit T j = (D ∩ cover T).card := by
  unfold bit
  rw [← sum_filter]
  simp [filter_mem_eq_inter]

private lemma loss (A D : Finset ℕ) (T : Fam) (h : cover T ⊆ D) :
    ((A \ cover T).card + (cover T \ A).card) + (∑ j ∈ A, bit T j) =
      A.card + ∑ j ∈ D \ A, bit T j := by
  have he : (D \ A) ∩ cover T = cover T \ A := by
    ext j
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨h x.1,x.2⟩,x.1⟩⟩
  rw [countBits,countBits,he]
  have := card_sdiff_add_card_inter A (cover T)
  omega

theorem Conjectures.Goldbach.Gs01ConcaveReturns : (by
  classical
  exact
    ∀ A : Finset ℕ, ∀ k : ℕ,
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      ∀ F : ℕ → ℕ, (∀ j, (∃ T : Finset (ℕ × ℕ), T.card ≤ j ∧ E A (U T) = F j) ∧
        ∀ T : Finset (ℕ × ℕ), T.card ≤ j → F j ≤ E A (U T)) →
        2*F (k+1) ≤ F k + F (k+2)) := by
  intro A k U E F h
  obtain ⟨P,hp,ep⟩ := (h k).1
  obtain ⟨Q,hq,eq⟩ := (h (k+2)).1
  let M := cover P ∪ cover Q
  obtain ⟨T,S,a,b,ht,hs,hc,hb,he⟩ := rebalance P Q 0 (M.sup id + 1) (by
    intro j hj
    have hn : j ∉ M := fun hj' => (show M.sup id < j by omega).not_ge
      (le_sup (f := id) hj')
    simp only [M,mem_union,not_or] at hn
    simp [bit,hn.1,hn.2])
  have limits : T.card ≤ k+1 ∧ S.card ≤ k+1 := by
    have p : budget P 0 ≤ P.card := card_filter_le ..
    have q : budget Q 0 ≤ Q.card := card_filter_le ..
    unfold bal at hb
    omega
  have ft := (h (k+1)).2 T limits.1
  have fs := (h (k+1)).2 S limits.2
  have sums (B : Finset ℕ) :
      (∑ j ∈ B, bit T j) + (∑ j ∈ B, bit S j) =
      (∑ j ∈ B, bit P j) + (∑ j ∈ B, bit Q j) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => he j (Nat.zero_le j)
  let D := M ∪ (cover T ∪ cover S)
  have lp := loss A D P (fun _ hj => mem_union_left _ (mem_union_left _ hj))
  have lq := loss A D Q (fun _ hj => mem_union_left _ (mem_union_right _ hj))
  have lt := loss A D T (fun _ hj => mem_union_right _ (mem_union_left _ hj))
  have ls := loss A D S (fun _ hj => mem_union_right _ (mem_union_right _ hj))
  have ha := sums A
  have hd := sums (D \ A)
  change (A \ cover P).card + (cover P \ A).card = F k at ep
  change (A \ cover Q).card + (cover Q \ A).card = F (k+2) at eq
  change F (k+1) ≤ (A \ cover T).card + (cover T \ A).card at ft
  change F (k+1) ≤ (A \ cover S).card + (cover S \ A).card at fs
  omega

