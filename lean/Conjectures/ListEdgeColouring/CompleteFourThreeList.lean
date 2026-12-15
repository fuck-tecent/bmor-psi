import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem Conjectures.ListEdgeColouring.CompleteFourThreeList : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    (Loop → ∀ (S : SetE) (L : Lists),
      Reg S 3 → (S.biUnion (fun e => (ends e).toFinset)).card = 4 → Exact S 3 L → Sol S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star Par Full Reg
    hloop S L hreg hfour hlist
  let W := S.biUnion fun e => (ends e).toFinset
  -- Counting incidences in two ways gives six edges.
  have hsix : S.card = 6 := by
    have count : 4 * 3 = S.card * 2 := by
      calc
        4 * 3 = ∑ _v ∈ W, (3 : ℕ) := by simp [W,hfour]
        _ = ∑ v ∈ W, (Star S v).card := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hv
          exact ((hreg e he).2 v (Sym2.mem_toFinset.mp h)).symm
        _ = ∑ e ∈ S, (W.filter (fun v => v ∈ ends e)).card := by
          simp only [Star, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
        _ = ∑ _e ∈ S, (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro e he
          have h : W.filter (fun v => v ∈ ends e) = (ends e).toFinset := by
            ext v
            rw [Finset.mem_filter, Sym2.mem_toFinset]
            exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr
              ⟨e,he,Sym2.mem_toFinset.mpr h⟩,h⟩⟩
          rw [h, Sym2.card_toFinset_of_not_isDiag _ (hloop e)]
        _ = S.card * 2 := by simp
    omega
  let Opp (e f : E) := ¬ ∃ v, v ∈ ends e ∧ v ∈ ends f
  have swap {e f : E} (h : Opp e f) : Opp f e := by
    rintro ⟨v,hv,hw⟩
    exact h ⟨v,hw,hv⟩
  have neq {e f : E} (h : Opp e f) : e ≠ f := by
    rintro rfl
    exact h ⟨_,Sym2.out_fst_mem (ends e),Sym2.out_fst_mem (ends e)⟩
  let Paired (R : SetE) := ∀ e ∈ R, ∃! f, f ∈ R ∧ Opp e f
  -- Each edge meets exactly five edges including itself.
  have pairS : Paired S := by
    intro e he
    obtain ⟨x, hx⟩ : ∃ x, x ∈ ends e := ⟨_,Sym2.out_fst_mem _⟩
    obtain ⟨y,hxy⟩ := Sym2.mem_iff_exists.mp hx
    have hy : y ∈ ends e := by rw [hxy]; exact Sym2.mem_mk_right _ _
    have hne : x ≠ y := fun h => hloop e (hxy.symm ▸ Sym2.mk_isDiag_iff.mpr h)
    let U := Star S x ∪ Star S y
    have hu : U ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hi : Star S x ∩ Star S y = Par S e := by
      ext f
      rw [Finset.mem_inter]
      simp only [Star, Par, Finset.mem_filter, hxy,
        ← Sym2.mem_and_mem_iff hne]
      exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
    have hcard : (S \ U).card = 1 := by
      have hu' : U.card + (Star S x ∩ Star S y).card =
          (Star S x).card + (Star S y).card := Finset.card_union_add_card_inter _ _
      rw [hi,(hreg e he).1,(hreg e he).2 x hx,(hreg e he).2 y hy] at hu'
      rw [Finset.card_sdiff_of_subset hu,hsix]
      omega
    have hf (f : E) : f ∈ S \ U ↔ f ∈ S ∧ Opp e f := by
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨h,h'⟩
        refine ⟨h,?_⟩
        rintro ⟨v,hv,hw⟩
        apply h'
        rw [hxy] at hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨h,hw⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨h,hw⟩))
      · rintro ⟨h,h'⟩
        refine ⟨h,fun hf => ?_⟩
        rcases Finset.mem_union.mp hf with h1|h2
        · exact h' ⟨x,hx,(Finset.mem_filter.mp h1).2⟩
        · exact h' ⟨y,hy,(Finset.mem_filter.mp h2).2⟩
    obtain ⟨f, heq⟩ := Finset.card_eq_one.mp hcard
    refine ⟨f,(hf f).mp (by rw [heq]; exact Finset.mem_singleton_self f),?_⟩
    intro g hg
    have hu' := (hf g).mpr hg
    rw [heq] at hu'
    exact Finset.mem_singleton.mp hu'
  -- More than half the edges of a paired family contain an opposite pair.
  have crowded (R T : SetE) (hP : Paired R) (hT : T ⊆ R)
      (hbig : R.card < 2*T.card) : ∃ e ∈ T, ∃ f ∈ T, Opp e f := by
    have ex : ∀ e : E, ∃ f : E, e ∈ T → f ∈ R ∧ Opp e f := by
      intro e
      by_cases he : e ∈ T
      · obtain ⟨f,hf⟩ := (hP e (hT he)).exists
        exact ⟨f, fun _ => hf⟩
      · exact ⟨e, fun h => (he h).elim⟩
    obtain ⟨p,hp⟩ := Classical.axiomOfChoice ex
    by_contra h
    have hcard : T.card ≤ (R \ T).card := by
      apply Finset.card_le_card_of_injOn p
      · intro e he
        exact Finset.mem_sdiff.mpr ⟨(hp e he).1,fun hf => h ⟨e,he,p e,hf,(hp e he).2⟩⟩
      · intro e he f hf hpf
        exact (hP (p e) (hp e he).1).unique
          ⟨hT he, swap (hp e he).2⟩ ⟨hT hf, hpf.symm ▸ swap (hp f hf).2⟩
    rw [Finset.card_sdiff_of_subset hT] at hcard
    have hc := Finset.card_le_card hT
    omega
  -- When all opposite lists are disjoint, Hall gives distinct colours.
  have distinct (k : ℕ) (R : SetE) (Q : Lists) (hP : Paired R) (hR : R.card = 2*k)
      (hQ : ∀ e ∈ R, k ≤ (Q e).card)
      (hd : ∀ e ∈ R, ∀ f ∈ R, Opp e f → Disjoint (Q e) (Q f)) : Sol R Q := by
    have hall (T : SetE) (hT : T ⊆ R) : T.card ≤ (T.biUnion Q).card := by
      rcases Finset.eq_empty_or_nonempty T with h | ⟨x,hx⟩
      · rw [h, Finset.card_empty]; exact Nat.zero_le _
      by_cases h : T.card ≤ k
      · exact h.trans ((hQ x (hT hx)).trans
          (Finset.card_le_card (Finset.subset_biUnion_of_mem Q hx)))
      obtain ⟨e,he,f,hf,hop⟩ := crowded R T hP hT (by omega)
      have sub : Q e ∪ Q f ⊆ T.biUnion Q :=
        Finset.union_subset (Finset.subset_biUnion_of_mem Q he) (Finset.subset_biUnion_of_mem Q hf)
      refine le_trans ?_ (Finset.card_le_card sub)
      rw [Finset.card_union_of_disjoint (hd e (hT he) f (hT hf) hop)]
      have h1 := hQ e (hT he)
      have h2 := hQ f (hT hf)
      have h3 := Finset.card_le_card hT
      omega
    have hall' (T : Finset (↥R)) : T.card ≤ (T.biUnion (fun e => Q e.val)).card := by
      have hT : T.image Subtype.val ⊆ R := by
        intro x hx
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
        exact e.property
      have h := hall _ hT
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
      refine h.trans (Finset.card_le_card ?_)
      intro i hi
      obtain ⟨e,he,hie⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨e',he',hie⟩
    obtain ⟨g,hg,hfit⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun e : ↥R => Q e.val)).mp hall'
    let c : Color := fun e => if he : e ∈ R then g ⟨e,he⟩ else 0
    have hc (e : E) (he : e ∈ R) : c e = g ⟨e,he⟩ := dite_eq_left he
    refine ⟨c,?_,?_⟩
    · intro e he f hf h
      rw [hc e he,hc f hf]
      exact fun heq => h.1 (congrArg Subtype.val (hg heq))
    · intro e he
      rw [hc e he]
      exact hfit ⟨e,he⟩
  -- Otherwise colour a pair identically and remove its colour from all other lists.
  have solve (k : ℕ) (R : SetE) (Q : Lists) (hP : Paired R) (hR : R.card = 2*k)
      (hQ : ∀ e ∈ R, k ≤ (Q e).card) : Sol R Q := by
    induction k generalizing R Q with
    | zero =>
      have he : R = ∅ := Finset.card_eq_zero.mp hR
      subst R
      exact ⟨fun _ => 0, fun e he => (Finset.notMem_empty e he).elim,
        fun e he => (Finset.notMem_empty e he).elim⟩
    | succ k ih =>
      by_cases h : ∃ e ∈ R, ∃ f ∈ R, Opp e f ∧ ¬ Disjoint (Q e) (Q f)
      · obtain ⟨e,he,f,hf,hop,hmeet⟩ := h
        obtain ⟨i,hie,hif⟩ := Finset.not_disjoint_iff.mp hmeet
        let T : SetE := (R.erase e).erase f
        have ht (a : E) : a ∈ T ↔ a ≠ f ∧ a ≠ e ∧ a ∈ R := by
          dsimp [T]
          rw [Finset.mem_erase,Finset.mem_erase]
        have hc : T.card = 2*k := by
          dsimp [T]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(neq hop).symm,hf⟩),
            Finset.card_erase_of_mem he]
          omega
        have hp : Paired T := by
          intro a ha
          obtain ⟨haf,hae,har⟩ := (ht a).mp ha
          obtain ⟨b,⟨hb,hab⟩,hu⟩ := hP a har
          have hbf : b ≠ f := by
            rintro rfl
            exact hae ((hP b hb).unique ⟨har,swap hab⟩ ⟨he,swap hop⟩)
          have hbe : b ≠ e := by
            rintro rfl
            exact haf ((hP b hb).unique ⟨har,swap hab⟩ ⟨hf,hop⟩)
          refine ⟨b,⟨(ht b).mpr ⟨hbf,hbe,hb⟩,hab⟩,?_⟩
          rintro a' ⟨ha',hoa⟩
          exact hu a' ⟨((ht a').mp ha').2.2,hoa⟩
        have hl (a : E) (ha : a ∈ T) : k ≤ ((Q a).erase i).card := by
          have H := hQ a ((ht a).mp ha).2.2
          exact (Nat.sub_le_sub_right H 1).trans Finset.pred_card_le_card_erase
        obtain ⟨g,hg,hfit⟩ := ih T (fun a => (Q a).erase i) hp hc hl
        have old {a : E} (ha : a ∈ R) (hna : a ∉ T) : a = e ∨ a = f := by
          by_cases hae : a = e
          · exact .inl hae
          by_cases haf : a = f
          · exact .inr haf
          exact (hna ((ht a).mpr ⟨haf,hae,ha⟩)).elim
        refine ⟨fun a => if a ∈ T then g a else i,?_,?_⟩
        · intro a ha b hb hab
          dsimp
          split <;> split
          · rename_i ha' hb'
            exact hg a ha' b hb' hab
          · rename_i ha' _
            exact (Finset.mem_erase.mp (hfit a ha')).1
          · rename_i _ hb'
            exact (Finset.mem_erase.mp (hfit b hb')).1.symm
          · rename_i ha' hb'
            rcases old ha ha' with rfl | rfl <;> rcases old hb hb' with h₁ | h₂
            · exact (hab.1 h₁.symm).elim
            · subst b; exact (hop hab.2).elim
            · subst b; exact (swap hop hab.2).elim
            · exact (hab.1 h₂.symm).elim
        · intro a ha
          dsimp
          split
          · rename_i ha'
            exact (Finset.mem_erase.mp (hfit a ha')).2
          · rename_i ha'
            rcases old ha ha' with rfl | rfl
            · exact hie
            · exact hif
      · exact distinct (k+1) R Q hP hR hQ fun e he f hf hop =>
          Classical.byContradiction fun hmeet => h ⟨e,he,f,hf,hop,hmeet⟩
  exact solve 3 S L pairS hsix (fun e he => (hlist e he).ge)
