import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.Erdos.Oai14Beal

theorem Conjectures.Erdos.BealBakerReduce : (let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); ∀ A D C x y z : ℕ, 0 < A → 0 < D → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z → A^x + D^y = C^z → Nat.gcd (Nat.gcd A D) C = 1 → (C : ℝ)^z < B (∏ p ∈ (A*D*C).primeFactors, p) → ({x,y,z} : Multiset ℕ) = {3,5,7} ∨ ({x,y,z} : Multiset ℕ) = {3,4,11} ∨ ({x,y,z} : Multiset ℕ) = {3,5,11}) := by
  dsimp only
  intro A D C x y z hA hD hC hx hy hz hsum hcop hbound
  obtain ⟨p, hp, hpA, hpD, hpC⟩ :=
    Conjectures.Erdos.Oai14Beal A D C x y z hA hD hC hx hy hz hsum
  have hdiv : p ∣ Nat.gcd (Nat.gcd A D) C :=
    Nat.dvd_gcd (Nat.dvd_gcd hpA hpD) hpC
  rw [hcop] at hdiv
  exact False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))
