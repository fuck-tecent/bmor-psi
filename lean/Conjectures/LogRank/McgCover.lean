import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic


private theorem halfFilter {α : Type*} (S : Finset α) (f : α → Bool) :
    ∃ c : Bool, S.card ≤ 2 * (S.filter (fun x => f x = c)).card := by
  classical
  have hpart : (S.filter (fun x => f x = true)).card +
      (S.filter (fun x => f x = false)).card = S.card := by
    simpa using S.card_filter_add_card_filter_not (fun x => f x = true)
  by_cases h : S.card ≤ 2 * (S.filter (fun x => f x = true)).card
  · exact ⟨true,h⟩
  · exact ⟨false,by omega⟩

private theorem commonLeaf {α β : Type*} (owner : ℕ → Bool)
    (row : ℕ → α → Bool) (col : ℕ → β → Bool) (b : ℕ) :
    ∀ (U : Finset α) (V : Finset β) (root : ℕ),
      ∃ (A : Finset α) (B : Finset β) (leaf : ℕ), A ⊆ U ∧ B ⊆ V ∧
        U.card*V.card ≤ A.card*B.card*2^b ∧
        ∀ i ∈ A, ∀ j ∈ B,
          ((fun v => 2*v + (if (if owner v then row v i else col v j) then 1 else 0))^[b]) root = leaf := by
  classical
  induction b with
  | zero =>
    intro U V root
    exact ⟨U,V,root,Finset.Subset.rfl,Finset.Subset.rfl,by simp,by simp⟩
  | succ b ih =>
    intro U V root
    cases ho : owner root with
    | false =>
      obtain ⟨c,hc⟩ := halfFilter V (col root)
      let W := V.filter (fun j => col root j = c)
      obtain ⟨A,B,leaf,hA,hB,hsize,hpath⟩ := ih U W (2*root+(if c then 1 else 0))
      refine ⟨A,B,leaf,hA,fun j hj => (Finset.mem_filter.mp (hB hj)).1,?_,?_⟩
      · have h1 := Nat.mul_le_mul_left U.card hc
        dsimp only [W] at hsize
        rw [pow_succ]
        nlinarith
      · intro i hi j hj
        have hjc : col root j = c := (Finset.mem_filter.mp (hB hj)).2
        rw [Function.iterate_succ_apply]
        simpa only [ho, Bool.false_eq_true, ite_false, hjc] using hpath i hi j hj
    | true =>
      obtain ⟨c,hc⟩ := halfFilter U (row root)
      let W := U.filter (fun i => row root i = c)
      obtain ⟨A,B,leaf,hA,hB,hsize,hpath⟩ := ih W V (2*root+(if c then 1 else 0))
      refine ⟨A,B,leaf,(fun i hi => (Finset.mem_filter.mp (hA hi)).1),hB,?_,?_⟩
      · have h1 := Nat.mul_le_mul_right V.card hc
        dsimp only [W] at hsize
        rw [pow_succ]
        nlinarith
      · intro i hi j hj
        have hic : row root i = c := (Finset.mem_filter.mp (hA hi)).2
        rw [Function.iterate_succ_apply]
        simpa only [ho, ite_true, hic] using hpath i hi j hj


theorem Conjectures.LogRank.McgCover : (by
  classical
  exact
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∀ b : ℕ, (∃ (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
    M i j = out ((step^[b]) 1)) → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^b ∧ ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v) := by
  classical
  intro m n M hm hn hM b hprotocol
  obtain ⟨owner,row,col,out,hout⟩ := hprotocol
  obtain ⟨A,B,leaf,hA,hB,hsize,hpath⟩ := commonLeaf owner row col b Finset.univ Finset.univ 1
  refine ⟨A,B,?_,out leaf,?_⟩
  · simpa using hsize
  · intro i hi j hj
    rw [hout i j]
    congr 1
    exact hpath i hi j hj
