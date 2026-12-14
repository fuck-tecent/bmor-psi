import Mathlib
open Finset
set_option maxHeartbeats 2200000 in

theorem Conjectures.Vizing.PairedTestDemandsAsTransversals : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (Λ : Type) [Fintype Λ] [Nonempty Λ] (T : Λ → Finset V)
        (L : Finset Λ) (P : Finset (Finset Λ)),
    (∀ i, (T i).Nonempty) →
    (∀ p ∈ P, p.card = 2 ∧ Disjoint p L ∧ ∀ q ∈ P, p ≠ q → Disjoint p q) →
    (∀ i, i ∈ L ∨ ∃ p ∈ P, i ∈ p) →
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
    let valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    let pool (p : Finset Λ) (v : V) := ∃ i ∈ p, covers {v} (T i)
    let save (X : Finset V) (p : Finset Λ) :=
      (∀ i ∈ p, recv X (T i) ∧ ¬ hit X (T i)) ∧ ∃ v, pool p v ∧ ¬ covered X v
    let fixed (X : Finset V) := Finset.univ.filter fun i =>
      recv X (T i) ∧ ∀ p ∈ P, i ∈ p → ¬ save X p
    let groups (X : Finset V) := (P.filter (save X)).image fun p => (p,p)
    let ok := valid T 1 fixed groups (fun _ => ∅)
    let level (X : Finset V) (p : Finset Λ) :=
      (p.filter fun i => recv X (T i)).card - if save X p then 1 else 0
    let Req := (↥L → Fin 2) × (↥P → Fin 3)
    let size (d : Req) := (∑ i, (d.1 i).val) + ∑ p, (d.2 p).val
    let meets (d : Req) (X : Finset V) :=
      (∀ i : ↥L, (d.1 i).val ≤ if recv X (T i.val) then 1 else 0) ∧
      (∀ p : ↥P, (d.2 p).val ≤ level X p.val)
    let nb (v : V) := Finset.univ.filter fun u => u = v ∨ G.Adj u v
    let atom (Z : Finset V) :=
      (∃ i, Z = T i) ∨ (∃ v, Z = nb v) ∨ (∃ p ∈ P, Z = p.biUnion T)
    Fintype.card Req = 2 ^ L.card * 3 ^ P.card ∧
    (∀ d : Req, ∃ C : Finset (Finset (Finset V)),
      (∀ B ∈ C, ∀ Z ∈ B, atom Z) ∧
      (∀ X, meets d X ↔ ∃ B ∈ C, ∀ Z ∈ B, hit X Z) ∧
      ∃ k, IsLeast {n : ℕ | ∃ X, meets d X ∧ X.card = n} k ∧
        IsLeast {n : ℕ | ∃ B ∈ C, ∃ X : Finset V, X.card = n ∧ ∀ Z ∈ B, hit X Z} k) ∧
    (ok ↔ (∀ d X, meets d X → size d ≤ X.card)) ∧
    (¬ ok → ∃ d X, meets d X ∧ X.card < size d)) := by

  classical
  intro V _ G Λ _ _ T L P hn hP hu covered covers hit recv agrees fee valid pool save fixed groups ok level Req size meets nb atom
  have uniq {p q : Finset Λ} (hp : p ∈ P) (hq : q ∈ P) {i : Λ} (hi : i ∈ p) (hj : i ∈ q) : p = q := by
    by_contra h
    exact disjoint_left.mp ((hP p hp).2.2 q hq h) hi hj
  have fs (X : Finset V) (i : Λ) : i ∈ fixed X ↔
      recv X (T i) ∧ ∀ p ∈ P, i ∈ p → ¬ save X p := by simp [fixed]
  have pair (X : Finset V) (p : Finset Λ) (hp : p ∈ P) (hs : save X p) :
      (p.filter fun i => recv X (T i)) = p :=
    filter_true_of_mem (fun i hi => (hs.1 i hi).1)
  have full (p : Finset Λ) (hp : p ∈ P) (X : Finset V) : level X p ≤ 2 := by
    have hc := card_filter_le p (fun i => recv X (T i))
    have he := (hP p hp).1
    unfold level
    omega
  have mono (X Y : Finset V) (hm : ∀ Z, atom Z → hit X Z → hit Y Z) :
      ∀ d, meets d X → meets d Y := by
    have mc (v : V) (hc : covered X v) : covered Y v := by
      obtain ⟨u,hu',h⟩ := hc
      obtain ⟨z,hz,hz'⟩ := hm (nb v) (.inr (.inl ⟨v,rfl⟩))
        ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,hu'⟩
      exact ⟨z,hz',(mem_filter.mp hz).2⟩
    have mr (i : Λ) : recv X (T i) → recv Y (T i) :=
      Or.imp (hm _ (.inl ⟨i,rfl⟩)) (fun h v hv => mc v (h v hv))
    intro d hd
    constructor
    · intro i
      refine (hd.1 i).trans ?_
      split_ifs with hx hy <;> first | omega | exact (hy (mr _ hx)).elim
    · intro p
      refine (hd.2 p).trans ?_
      have hh := card_le_card (show (p.val.filter fun i => recv X (T i)) ⊆
          p.val.filter fun i => recv Y (T i) from
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,mr i (mem_filter.mp hi).2⟩)
      unfold level
      by_cases hs : save Y p.val
      · rw [pair Y _ p.property hs, (hP _ p.property).1, ite_eq_left hs]
        by_cases he : (p.val.filter fun i => recv X (T i)) = p.val
        · have hf : save X p.val := by
            refine ⟨fun i hi => ⟨(mem_filter.mp (he.symm ▸ hi :
              i ∈ p.val.filter fun j => recv X (T j))).2,
              fun h => (hs.1 i hi).2 (hm _ (.inl ⟨i,rfl⟩) h)⟩,?_⟩
            obtain ⟨v,hv,hc⟩ := hs.2
            exact ⟨v,hv,fun h => hc (mc _ h)⟩
          rw [ite_eq_left hf,he,(hP _ p.property).1]
        · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨filter_subset (fun i => recv X (T i)) p.val,he⟩)
          rw [(hP _ p.property).1] at hlt
          omega
      · rw [ite_eq_right hs]; omega
  have first (d : Req) : ∃ C : Finset (Finset (Finset V)),
      (∀ B ∈ C, ∀ Z ∈ B, atom Z) ∧
      (∀ X, meets d X ↔ ∃ B ∈ C, ∀ Z ∈ B, hit X Z) ∧
      ∃ k, IsLeast {n : ℕ | ∃ X, meets d X ∧ X.card = n} k ∧
        IsLeast {n : ℕ | ∃ B ∈ C, ∃ X : Finset V, X.card = n ∧ ∀ Z ∈ B, hit X Z} k := by
    let listX (X : Finset V) := univ.filter fun Z => atom Z ∧ hit X Z
    let C := (univ.filter (meets d)).image listX
    have hC (X : Finset V) : meets d X ↔ ∃ B ∈ C, ∀ Z ∈ B, hit X Z := by
      constructor
      · intro h
        exact ⟨listX X,mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,
          fun _ hz => (mem_filter.mp hz).2.2⟩
      · rintro ⟨B,hB,hz⟩
        obtain ⟨Y,hY,rfl⟩ := mem_image.mp hB
        exact mono Y X (fun Z ha ht => hz Z (mem_filter.mpr ⟨mem_univ _,ha,ht⟩))
          d (mem_filter.mp hY).2
    refine ⟨C,?_,hC,?_⟩
    · intro B hB Z hz
      obtain ⟨X,_,rfl⟩ := mem_image.mp hB
      exact (mem_filter.mp hz).2.1
    have hall (i : Λ) : hit univ (T i) := by
      obtain ⟨v,hv⟩ := hn i
      exact ⟨v,hv,mem_univ _⟩
    have hm : meets d univ := by
      constructor
      · intro i
        rw [ite_eq_left (show recv univ (T i.val) from .inl (hall _))]
        omega
      · intro p
        have no : ¬ save univ p.val := by
          rintro ⟨_,v,_,hv⟩
          exact hv ⟨v,mem_univ _,.inl rfl⟩
        have ha : (p.val.filter fun i => recv univ (T i)) = p.val :=
          filter_true_of_mem fun i _ => .inl (hall i)
        unfold level
        rw [ite_eq_right no,ha,(hP _ p.property).1]
        omega
    have hex : ∃ n : ℕ, ∃ X, meets d X ∧ X.card = n := ⟨_,univ,hm,rfl⟩
    let k := Nat.find hex
    have low : IsLeast {n : ℕ | ∃ X, meets d X ∧ X.card = n} k :=
      ⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩
    refine ⟨k,low,?_,?_⟩
    · obtain ⟨X,hX,hx⟩ := Nat.find_spec hex
      obtain ⟨B,hB,hz⟩ := (hC X).mp hX
      exact ⟨B,hB,X,hx,hz⟩
    · rintro j ⟨B,hB,X,hx,hz⟩
      exact low.2 ⟨X,(hC X).mpr ⟨B,hB,hz⟩,hx⟩
  let cost (X : Finset V) :=
    (∑ i : ↥L, if recv X (T i.val) then 1 else 0 : ℕ) +
    ∑ p : ↥P, level X p.val
  have bill (X : Finset V) : fee (fixed X) (groups X) = cost X := by
    let F := fixed X
    let J := fun p : Finset Λ => p.filter fun i => i ∈ F
    have disj : Set.PairwiseDisjoint (P : Set (Finset Λ)) J := by
      intro p hp q hq he
      exact disjoint_left.mpr fun i hi hj =>
        he (uniq hp hq (mem_filter.mp hi).1 (mem_filter.mp hj).1)
    have splitF : F = J L ∪ P.biUnion J := by
      ext i
      simp only [J,mem_union,mem_biUnion,mem_filter]
      specialize hu i
      constructor
      · intro hi
        rcases hu with h | ⟨p,hp,hi'⟩
        · exact .inl ⟨h,hi⟩
        · exact .inr ⟨p,hp,hi',hi⟩
      · rintro (⟨_,hi⟩|⟨_,_,_,hi⟩) <;> exact hi
    have hd : Disjoint (J L) (P.biUnion J) := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp hj
      exact disjoint_left.mp (hP p hp).2.1 (mem_filter.mp h).1 (mem_filter.mp hi).1
    have hj : (J L).card = ∑ i : ↥L, if recv X (T i.val) then 1 else 0 := by
      rw [show J L = L.filter (fun i => recv X (T i)) from ?_]
      · rw [show (∑ i : ↥L, if recv X (T i.val) then 1 else 0 : ℕ) =
            ∑ i ∈ L, if recv X (T i) then 1 else 0 from
            sum_attach L (fun i => if recv X (T i) then 1 else 0)]
        simp
      · apply filter_congr
        intro i hi
        rw [show F = fixed X from rfl,fs]
        exact and_iff_left (fun p hp hm => (disjoint_left.mp (hP p hp).2.1 hm hi).elim)
    have hpairs (p : Finset Λ) (hp : p ∈ P) :
        (J p).card + (if save X p then p.card - 1 else 0) = level X p := by
      unfold level
      by_cases h : save X p
      · have empty : J p = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hm,hf⟩ := mem_filter.mp hi
          exact ((fs X i).mp hf).2 p hp hm h
        rw [empty,card_empty,zero_add,pair X p hp h,ite_eq_left h,ite_eq_left h]
      · have ee : J p = p.filter fun i => recv X (T i) := by
          apply filter_congr
          intro i hi
          rw [show F = fixed X from rfl,fs]
          refine and_iff_left ?_
          intro q hq hq'
          rwa [← uniq hp hq hi hq']
        rw [ee,ite_eq_right h,ite_eq_right h,add_zero,Nat.sub_zero]
    have hgroup : (∑ b ∈ groups X, (b.1.card - 1)) =
        ∑ p ∈ P, if save X p then p.card - 1 else 0 := by
      unfold groups
      rw [sum_image (by intro p _ q _ e; exact (Prod.mk.inj e).1),← sum_filter]
    have hcnt : (fixed X).card = (J L).card + ∑ p ∈ P, (J p).card := by
      change F.card = _
      rw [splitF,card_union_of_disjoint hd,card_biUnion disj]
    unfold fee cost
    rw [hcnt,hj,hgroup,add_assoc,← sum_add_distrib, sum_congr rfl hpairs]
    exact congrArg _ (sum_attach P (level X)).symm
  have eqv : (∀ X, fee (fixed X) (groups X) ≤ X.card) ↔
      ∀ d X, meets d X → size d ≤ X.card := by
    constructor
    · intro h d X hx
      have hX := h X
      rw [bill] at hX
      exact le_trans (Nat.add_le_add (sum_le_sum fun i _ => hx.1 i)
        (sum_le_sum fun p _ => hx.2 p)) hX
    · intro h X
      let d : Req := (fun i => ⟨if recv X (T i.val) then 1 else 0, by split <;> omega⟩,
        fun p => ⟨level X p.val, Nat.lt_succ_of_le (full _ p.property X)⟩)
      rw [bill]
      exact h d X ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  have grp (X : Finset V) (b : Finset Λ × Finset Λ) :
      b ∈ groups X ↔ ∃ p ∈ P, save X p ∧ (p,p) = b := by
    simp only [groups,mem_image,mem_filter,and_assoc]
  have chooseLabel (X : Finset V) (i : Λ) (hi : recv X (T i)) :
      i ∈ fixed X ∨ ∃ p ∈ P, i ∈ p ∧ save X p := by
    rw [fs]
    by_cases h : ∀ p ∈ P, i ∈ p → ¬ save X p
    · exact .inl ⟨hi,h⟩
    · push Not at h
      exact .inr h
  have ag (p : Finset Λ) (hp : p ∈ P) : agrees p p p p := by
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp (hP p hp).1
    have alt (i : Λ) : ∃ j ∈ ({u,v} : Finset Λ), j ∈ ({u,v} : Finset Λ) ∧ j ≠ i := by
      by_cases h : u = i
      · exact ⟨v,by simp,by simp,by rw [← h]; exact hne.symm⟩
      · exact ⟨u,by simp,by simp,h⟩
    refine ⟨⟨u,by simp,by simp,v,by simp,by simp,hne⟩,fun i _ => alt i,?_⟩
    intro i _
    obtain ⟨j,hj,hj',h⟩ := alt i
    exact ⟨j,hj,hj',h.symm⟩
  have good : ok ↔ ∀ d X, meets d X → size d ≤ X.card := by
    rw [← eqv]
    constructor
    · intro h X
      simpa only [one_mul] using (h X).2.2.1
    intro h X
    refine ⟨?_,by simp,by simpa only [one_mul] using h X,?_,?_,?_,by simp,?_⟩
    · intro b hb
      obtain ⟨p,hp,hs,rfl⟩ := (grp X b).mp hb
      have hc := (hP p hp).1
      refine ⟨card_pos.mp (by change 0 < p.card; omega),Subset.rfl,hc.ge,?_,?_⟩
      · exact disjoint_left.mpr fun i hi hf => ((fs X i).mp hf).2 p hp hi hs
      · intro a ha he
        obtain ⟨q,hq,_,rfl⟩ := (grp X a).mp ha
        exact (hP q hq).2.2 p hp (fun e => he (by rw [e]))
    · intro i hi
      rcases chooseLabel X i hi with hf|⟨p,hp,hm,hs⟩
      · exact .inl hf
      · exact .inr (.inl ⟨(p,p),(grp X _).mpr ⟨p,hp,hs,rfl⟩,hm⟩)
    · intro i hi
      exact .inl ((fs X i).mpr ⟨.inl hi,fun p _ hm hs => (hs.1 i hm).2 hi⟩)
    · intro b hb
      obtain ⟨p,hp,hs,rfl⟩ := (grp X b).mp hb
      obtain ⟨t,⟨i,hi,ht⟩,hc⟩ := hs.2
      refine ⟨t,hc,?_⟩
      intro Y hY
      have hh : recv Y (T i) := by
        right
        intro v hv
        obtain ⟨u,hu',ha⟩ := ht v hv
        rw [mem_singleton.mp hu'] at ha
        exact ⟨t,hY,ha⟩
      rcases chooseLabel Y i hh with hf|⟨q,hq,hm,hq'⟩
      · exact .inl ⟨i,hi,hf⟩
      · obtain rfl := uniq hp hq hi hm
        exact .inr ⟨(p,p),(grp Y _).mpr ⟨p,hp,hq',rfl⟩,ag p hp⟩
    · intro _ _
      exact ⟨fun _ => ⟨0,Fintype.card_pos⟩,by simp⟩
  refine ⟨by simp [Req,Fintype.card_fun], first, good, ?_⟩
  intro h
  rw [good] at h
  push Not at h
  exact h
