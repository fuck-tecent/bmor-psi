import Mathlib


private theorem regionSwap : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let SwapLists : SetE → Lists → ℕ → ℕ → Lists := fun T L a b e => if e ∈ T then (L e).image (Equiv.swap a b) else L e
    (∀ S L a b T, Closed (Supp S L a ∪ Supp S L b) T → (Sol S (SwapLists T L a b) ↔ Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Supp Closed SwapLists
    S L a b T closed
  let changeColor (c : Color) : Color :=
    fun e => if e ∈ T then Equiv.swap a b (c e) else c e
  have preserve (c : Color) (proper : Proper S c)
      (fits : ∀ e ∈ S, e ∉ T → c e ∈ L e) : Proper S (changeColor c) := by
    have outside (e f : E) (he : e ∈ T) (hf : f ∈ S) (hft : f ∉ T) (hadj : Adj e f) :
        Equiv.swap a b (c f) = c f := by
      have absent : f ∉ Supp S L a ∪ Supp S L b := fun h => hft (closed.2 e he f h hadj)
      have ha : c f ≠ a := fun h =>
        absent (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h ▸ fits f hf hft⟩))
      have hb : c f ≠ b := fun h =>
        absent (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, h ▸ fits f hf hft⟩))
      exact Equiv.swap_apply_of_ne_of_ne ha hb
    intro e he f hf hadj
    have ne := proper e he f hf hadj
    dsimp only [changeColor]
    by_cases et : e ∈ T
    · rw [ite_eq_left et]
      by_cases ft : f ∈ T
      · rw [ite_eq_left ft]
        exact (Equiv.swap a b).injective.ne ne
      · rw [ite_eq_right ft, ← outside e f et hf ft hadj]
        exact (Equiv.swap a b).injective.ne ne
    · rw [ite_eq_right et]
      by_cases ft : f ∈ T
      · have symm : Adj f e := by
          obtain ⟨h, v, hv, hw⟩ := hadj
          exact ⟨h.symm, v, hw, hv⟩
        rw [ite_eq_left ft, ← outside f e ft he et symm]
        exact (Equiv.swap a b).injective.ne ne
      · rw [ite_eq_right ft]
        exact ne
  constructor
  · rintro ⟨c, hp, fits⟩
    have outside : ∀ e ∈ S, e ∉ T → c e ∈ L e := by
      intro e he het
      have h := fits e he
      simpa only [SwapLists, ite_eq_right het] using h
    refine ⟨changeColor c, preserve c hp outside, ?_⟩
    intro e he
    dsimp only [changeColor]
    by_cases het : e ∈ T
    · rw [ite_eq_left het]
      have h := fits e he
      simp only [SwapLists, ite_eq_left het] at h
      obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h
      rw [← ex, Equiv.swap_apply_self]
      exact hx
    · rw [ite_eq_right het]
      exact outside e he het
  · rintro ⟨c, hp, fits⟩
    refine ⟨changeColor c, preserve c hp (fun e he _ => fits e he), ?_⟩
    intro e he
    dsimp only [changeColor, SwapLists]
    by_cases het : e ∈ T
    · rw [ite_eq_left het, ite_eq_left het]
      exact Finset.mem_image_of_mem _ (fits e he)
    · rw [ite_eq_right het, ite_eq_right het]
      exact fits e he

theorem Conjectures.ListEdgeColouring.RegionalFrequencyOrder : (by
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
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    (∀ S k L, Core S k L → Dominates S L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best
    Core Closed Dominates S k L core a b hab order T closed
  let sw := Equiv.swap a b
  let M : Lists := fun e => if e ∈ T then (L e).image sw else L e
  have bad : Bad S k M := by
    refine ⟨core.1.1, ?_, fun h => core.1.2.2 ((regionSwap V E ends S L a b T closed).mp h)⟩
    intro e he
    dsimp only [M]
    by_cases et : e ∈ T
    · rw [ite_eq_left et, Finset.card_image_of_injective _ sw.injective]
      exact core.1.2.1 e he
    · rw [ite_eq_right et]
      exact core.1.2.1 e he
  have compare := core.2.2 M bad
  have inside (t : ℕ) : Supp S M t ∩ T = Supp S L (sw t) ∩ T := by
    apply Finset.ext
    intro e
    constructor
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_inter.mp h
      obtain ⟨es, tm⟩ := Finset.mem_filter.mp he
      dsimp only [M] at tm
      rw [ite_eq_left et] at tm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp tm
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨es, by
        simpa only [sw, Equiv.swap_apply_self] using hu⟩, et⟩
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_inter.mp h
      obtain ⟨es, tm⟩ := Finset.mem_filter.mp he
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨es, ?_⟩, et⟩
      dsimp only [M]
      rw [ite_eq_left et]
      exact Finset.mem_image.mpr ⟨sw t, tm, Equiv.swap_apply_self _ _ _⟩
  have outside (t : ℕ) : Supp S M t \ T = Supp S L t \ T := by
    apply Finset.ext
    intro e
    constructor
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_sdiff.mp h
      obtain ⟨es, tm⟩ := Finset.mem_filter.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨es, by
        simpa only [M, ite_eq_right et] using tm⟩, et⟩
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_sdiff.mp h
      obtain ⟨es, tl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨es, by
        simpa only [M, ite_eq_right et] using tl⟩, et⟩
  have shift (t : ℕ) : (Supp S M t).card + (T ∩ Supp S L t).card =
      (Supp S L t).card + (T ∩ Supp S L (sw t)).card := by
    have m := Finset.card_sdiff_add_card_inter (Supp S M t) T
    have l := Finset.card_sdiff_add_card_inter (Supp S L t) T
    rw [outside, inside, Finset.inter_comm] at m
    rw [Finset.inter_comm] at l
    omega
  let P := S.biUnion L ∪ S.biUnion M ∪ ({a,b} : Finset ℕ)
  have sumOf (F : Lists) (sub : S.biUnion F ⊆ P) :
      Energy S F = ∑ t ∈ P, (Supp S F t).card ^ 2 := by
    trans ∑ e ∈ S, ∑ t ∈ P, if t ∈ F e then (Supp S F t).card else 0
    · refine Finset.sum_congr rfl fun e he => ?_
      have fsub : F e ⊆ P := fun _ h => sub (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fsub]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, sq]
  have ml : S.biUnion M ⊆ P := Finset.subset_union_right.trans Finset.subset_union_left
  have ll : S.biUnion L ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  have pp : ({a,b} : Finset ℕ) ⊆ P := Finset.subset_union_right
  have same : ∑ t ∈ P \ {a,b}, (Supp S M t).card ^ 2 =
      ∑ t ∈ P \ {a,b}, (Supp S L t).card ^ 2 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := (Finset.mem_sdiff.mp ht).2
    have neq : t ≠ a ∧ t ≠ b := by simpa using h
    have s := shift t
    rw [show sw t = t from Equiv.swap_apply_of_ne_of_ne neq.1 neq.2] at s
    rw [Nat.add_right_cancel s]
  rw [sumOf M ml, sumOf L ll,
    ← Finset.sum_sdiff (f := fun t => (Supp S M t).card ^ 2) pp,
    ← Finset.sum_sdiff (f := fun t => (Supp S L t).card ^ 2) pp,
    same, Finset.sum_pair hab, Finset.sum_pair hab] at compare
  have bound := Nat.le_of_add_le_add_left compare
  by_contra! lt
  have sa := shift a
  have sb := shift b
  rw [show sw a = b from Equiv.swap_apply_left _ _] at sa
  rw [show sw b = a from Equiv.swap_apply_right _ _] at sb
  let d := (T ∩ Supp S L b).card - (T ∩ Supp S L a).card
  have ha : (Supp S M a).card = (Supp S L a).card + d := by omega
  have hb : (Supp S L b).card = (Supp S M b).card + d := by omega
  have hlt : (Supp S M b).card < (Supp S L a).card := by omega
  have dpos : 0 < d := by omega
  rw [ha, hb] at bound
  nlinarith only [bound, Nat.mul_lt_mul_of_pos_right hlt dpos]
