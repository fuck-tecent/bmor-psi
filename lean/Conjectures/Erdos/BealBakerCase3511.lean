import Conjectures.Erdos.Oai14Beal
import Mathlib

theorem Conjectures.Erdos.BealBakerCase3511 : (
(let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); ∀ A D C x y z : ℕ, 0 < A → 0 < D → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z → A^x + D^y = C^z → Nat.gcd (Nat.gcd A D) C = 1 → (C : ℝ)^z < B (∏ p ∈ (A*D*C).primeFactors, p) → ({x,y,z} : Multiset ℕ) = {3,5,11} → False)
) := by
  intro B a b c x y z ha hb hc hx hy hz he hg
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := Conjectures.Erdos.Oai14Beal a b c x y z ha hb hc hx hy hz he
  exact (hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd h₁ h₂) h₃)).elim
