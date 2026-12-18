import Conjectures.OddPerfect.ZelinskyZ09.Generic
import Conjectures.OddPerfect.ZelinskyZ09.Odds

namespace Zed09

theorem z09_of_roots (roots : Roots) :
open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
let P := fun n p : ℕ => p^(n.factorization p+1)
let a := 3^7*7^4*13^3*19^2
let b := 3^31*5^21*17^12*257^6*117163^2*148727^2
∀ n : ℕ, 2 ≤ n → n.primeFactors.card ≤ 7 →
 ((prim n ∧ ∀ p ∈ n.primeFactors, rad n < P n p) ↔ n = a ∨ n = b) ∧
 (prim n →
    (∃ p ∈ n.primeFactors, P n p * rad b ≤ 117163^3 * rad n) ∧
    ((∀ p ∈ n.primeFactors, 117163^3 * rad n ≤ P n p * rad b) ↔ n = b)) := by
  dsimp only
  intro n hn hk
  apply examplesAndBound n hn
  intro hp hg
  obtain ⟨hr, ho, hs, he, hlo, hhi⟩ := odd_gap hn hp hg
  have hm := (z08_of_roots roots (rad n) hr ho hs).1
  apply finiteCases n hn hp hg
  apply (hm (he.symm ▸ hk)).mp
  exact ⟨hlo, by rw [he]; exact hhi⟩

end Zed09
