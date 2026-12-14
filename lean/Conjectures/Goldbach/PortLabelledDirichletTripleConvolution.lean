import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.PortLabelledDirichletTripleConvolution : (by
  classical
  exact
    ∀ (α β γ : Type) (s : Finset α) (t : Finset β) (u : Finset γ)
      (a : α → ℕ) (b : β → ℕ) (c : γ → ℕ) (d : ℕ), d ≠ 0 →
      ((s ×ˢ (t ×ˢ u)).filter (fun x => a x.1 * (b x.2.1 * c x.2.2) = d)).card =
        ∑ qr ∈ d.divisorsAntidiagonal,
          (s.filter (fun x => a x = qr.1)).card *
            (∑ ij ∈ qr.2.divisorsAntidiagonal,
              (t.filter (fun x => b x = ij.1)).card *
                (u.filter (fun x => c x = ij.2)).card)) := by
  classical
  intro α β γ s t u a b c d hd
  have pairCount {A B : Type} (S : Finset A) (T : Finset B)
      (f : A → ℕ) (g : B → ℕ) (n : ℕ) (hn : n ≠ 0) :
      ((S ×ˢ T).filter (fun x => f x.1 * g x.2 = n)).card =
        ∑ ij ∈ n.divisorsAntidiagonal,
          (S.filter (fun x => f x = ij.1)).card *
            (T.filter (fun y => g y = ij.2)).card := by
    have hf := Finset.sum_card_fiberwise_eq_card_filter (S ×ˢ T) n.divisorsAntidiagonal
      (fun x => (f x.1, g x.2))
    simp only [Nat.mem_divisorsAntidiagonal, Ne, hn, not_false_eq_true, and_true] at hf
    refine hf.symm.trans (Finset.sum_congr rfl ?_)
    intro ij _
    rw [← Finset.card_product, ← Finset.filter_product]
    simp only [Prod.ext_iff]
  rw [pairCount s (t ×ˢ u) a (fun x => b x.1 * c x.2) d hd]
  refine Finset.sum_congr rfl ?_
  intro qr hqr
  rw [pairCount t u b c qr.2 (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hqr)]
