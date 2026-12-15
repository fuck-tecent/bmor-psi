import Mathlib.Tactic.Choose
import Conjectures.ListEdgeColouring.LineCliqueAndMultigraphBound
import Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo
import Conjectures.ListEdgeColouring.GreedyAndFatTriangleSharpness

theorem Conjectures.ListEdgeColouring.BrooksSubcubicEndpoint : (by
  classical
  exact
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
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
      let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
      let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
      (Loop →
        (∀ (S : SetE) (d : ℕ) (L : Lists), 3 ≤ d → DegBound S d → Exact S (2 * d - 2) L → Sol S L) ∧
        (∀ (S : SetE) (L : Lists), DegBound S 3 → Exact S 4 L → Sol S L) ∧
        (∀ (S : SetE) (k : ℕ) (L : Lists), DegBound S 3 → Plain S k → Exact S k L → ¬ Sol S L → k = 3))) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ ends : Fin (3 * m) → Sym2 (Fin 3),
        (∀ e, ¬ (ends e).IsDiag) ∧
        (∀ v : Fin 3, (Finset.univ.filter (fun e => v ∈ ends e)).card ≤ 2 * m) ∧
        ¬ ∃ c : Fin (3 * m) → ℕ,
          (∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) ∧
          (Finset.univ.image c).card ≤ 3 * m - 1)) := by
  classical
  refine ⟨?_,Conjectures.ListEdgeColouring.GreedyAndFatTriangleSharpness.2⟩
  intro V E inst ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Star DegBound loop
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
  refine ⟨(Conjectures.ListEdgeColouring.LineCliqueAndMultigraphBound V E ends).2 loop,four,?_⟩
  intro S k L deg plain lens fail
  have low : ¬ k ≤ 2 := fun small => fail
    ((Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo V E ends loop).1 S k L small plain lens)
  have high : ¬ 4 ≤ k := fun large => fail (bigger S k L deg large lens)
  omega
