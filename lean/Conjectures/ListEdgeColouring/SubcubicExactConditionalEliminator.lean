import Mathlib.Tactic.Choose
import Conjectures.ListEdgeColouring.LineCliqueAndMultigraphBound
import Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo

theorem Conjectures.ListEdgeColouring.SubcubicExactConditionalEliminator : (by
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
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    (Loop →
      (∀ (S : SetE) (L : Lists), Plain S 3 → Exact S 3 L → Sol S L) →
      (∀ (S : SetE) (k : ℕ) (L : Lists), DegBound S 3 → Plain S k → Exact S k L → Sol S L) ∧
      (∀ (S : SetE) (k : ℕ) (L : Lists), Core S k L → 4 ≤ k))) := by
  classical
  intro V E inst ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First
    Best Core Star DegBound loop three
  have four : ∀ (S : SetE) (L : Lists), DegBound S 3 → Exact S 4 L → Sol S L :=
    fun S L => (Conjectures.ListEdgeColouring.LineCliqueAndMultigraphBound V E ends).2
      loop S 3 L (by decide)
  have bigger (S : SetE) (k : ℕ) (L : Lists) (deg : DegBound S 3) (hk : 4 ≤ k)
      (lens : Exact S k L) : Sol S L := by
    have shrink (e : E) : ∃ A : Finset ℕ, A ⊆ L e ∧ (e ∈ S → A.card = 4) := by
      by_cases he : e ∈ S
      · obtain ⟨A,sub,len⟩ := Finset.exists_subset_card_eq (hk.trans_eq (lens e he).symm)
        exact ⟨A,sub,fun _ => len⟩
      exact ⟨L e,Finset.Subset.refl _,by simp [he]⟩
    choose A sub len using shrink
    obtain ⟨c,ok,fit⟩ := four S A deg len
    exact ⟨c,ok,fun e he => sub e (fit e he)⟩
  have small (S : SetE) (k : ℕ) (L : Lists) (le : k ≤ 3)
      (plain : Plain S k) (lens : Exact S k L) : Sol S L := by
    rcases le.eq_or_lt with eq|lt
    · subst k
      exact three S L plain lens
    exact (Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo V E ends loop).1 S k L
      (by omega) plain lens
  constructor
  · intro S k L deg plain lens
    rcases le_or_gt k 3 with le|gt
    · exact small S k L le plain lens
    · exact bigger S k L deg gt lens
  · rintro S k L ⟨⟨plain,lens,fail⟩,_,_⟩
    exact Nat.le_of_not_gt (fun lt => fail (small S k L (by omega) plain lens))
