import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Effective
import Conjectures.Goldbach.BealValuationHeight.Signature

theorem Conjectures.Goldbach.BealValuationHeight : (by
  classical
  exact
    let T := fun n t : ℕ => (fun u : ℕ => 2^u)^[n] t
    let D := fun n e : ℕ => ∀ p ∈ n.primeFactors, e ≤ n.factorization p
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c → b*c + a*c + a*b < a*b*c → Nat.Coprime x y → x+y=z → D x a → D y b → D z c → z ≤ T 4 500000007) := by
  intro T D x y z a b c hx hy hz ha hb hc hyp cop eq dx dy dz
  by_contra! hi
  have hr := Sesame7.Height.radical_bound OAI.NumberTheory.ABC.ValuationEffective.log_radical_bound
    42 500000007 (by decide) le_rfl le_rfl x y z hx hy eq cop hi.le
  exact hr.not_ge (Sesame7.Beal.valuation_power hx hy hz ha hb hc hyp eq dx dy dz)
