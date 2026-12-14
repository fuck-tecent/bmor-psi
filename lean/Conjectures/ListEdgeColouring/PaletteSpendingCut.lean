import Mathlib

theorem Conjectures.ListEdgeColouring.PaletteSpendingCut : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Cut : SetE → ℕ → Lists → Prop := fun S k L => ∀ T ⊆ S, ∀ j, 0 < j → j ≤ k → Plain (S \ T) (k-j) → ∀ c, Fits T L c → j < (T.image c).card
    (∀ S k L, Core S k L → Cut S k L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Cut S k L core T _ j jpos hj plain c fit
  obtain ⟨⟨_, hex, hno⟩, first, _⟩ := core
  have solve {T : SetE} {j : ℕ} {M : Lists} (lt : j < k) (plain : Plain T j)
      (bound : ∀ e ∈ T, j ≤ (M e).card) : Sol T M := by
    have shrink (e : E) : ∃ s ⊆ M e, e ∈ T → s.card = j := by
      by_cases h : e ∈ T
      · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (bound e h)
        exact ⟨s, hs, fun _ => hc⟩
      · exact ⟨M e, Finset.Subset.refl _, fun hm => (h hm).elim⟩
    choose L sub card using shrink
    have sl : Sol T L := by
      by_contra hn
      exact first T j L (.inl lt) ⟨plain, card, hn⟩
    obtain ⟨c, hp, hc⟩ := sl
    exact ⟨c, hp, fun e he => sub e (hc e he)⟩
  by_contra! cheap
  let M : Lists := fun e => L e \ T.image c
  have bound (e : E) (he : e ∈ S \ T) : k-j ≤ (M e).card := by
    have lim := hex e (Finset.mem_sdiff.mp he).1
    have sub : L e ⊆ M e ∪ T.image c := by
      intro a ha
      by_cases h : a ∈ T.image c
      · exact Finset.mem_union.mpr (.inr h)
      · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨ha,h⟩))
    have le := le_trans (Finset.card_le_card sub) (Finset.card_union_le _ _)
    omega
  obtain ⟨d, pro, fitd⟩ := solve (by omega : k-j < k) plain bound
  have outside (x : E) (hx : x ∈ S) (hxt : x ∉ T) (y : E) (hy : y ∈ T) :
      d x ≠ c y := by
    have h : d x ∉ T.image c :=
      (Finset.mem_sdiff.mp (fitd x (Finset.mem_sdiff.mpr ⟨hx, hxt⟩))).2
    exact fun eq => h (Finset.mem_image.mpr ⟨y,hy,eq.symm⟩)
  apply hno
  refine ⟨fun e => if e ∈ T then c e else d e, ?_, ?_⟩
  · intro x hx y hy adj
    by_cases xt : x ∈ T <;> by_cases yt : y ∈ T
    · simpa only [ite_eq_left xt, ite_eq_left yt] using fit.1 x xt y yt adj
    · simpa only [ite_eq_left xt, ite_eq_right yt] using (outside y hy yt x xt).symm
    · simpa only [ite_eq_right xt, ite_eq_left yt] using outside x hx xt y yt
    · simpa only [ite_eq_right xt, ite_eq_right yt] using pro x
        (Finset.mem_sdiff.mpr ⟨hx, xt⟩) y (Finset.mem_sdiff.mpr ⟨hy, yt⟩) adj
  · intro x hx
    by_cases xt : x ∈ T
    · simpa only [ite_eq_left xt] using fit.2 x xt
    · simpa only [ite_eq_right xt] using
        (Finset.mem_sdiff.mp (fitd x (Finset.mem_sdiff.mpr ⟨hx, xt⟩))).1

