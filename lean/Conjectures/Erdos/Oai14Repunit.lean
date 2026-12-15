import Conjectures.Erdos.Oai14Repunit.Height
import Conjectures.Erdos.Oai14Repunit.Bounds
import Conjectures.Erdos.Oai14Repunit.FiniteCert
import Conjectures.Erdos.Oai14Repunit.Conclusion

theorem Conjectures.Erdos.Oai14Repunit : (by
  classical
  exact
    let N := fun x n : ℕ => ∑ j ∈ Finset.range n, x^j
    ∀ x n : ℕ, 2 ≤ x → 12 ≤ n → ∃ p : ℕ, p.Prime ∧ ((N x n).factorization p = 1 ∨ (N x n).factorization p = 2)) := by
  classical
  dsimp only
  intro x n hx hn
  apply RepunitProof.prime_order_of_not_full
  intro hfull
  exact RepunitProof.finite_not_full x n hx hn
    (RepunitProof.small_of_height x n hx hn (RepunitProof.height x n hx hn hfull)) hfull
