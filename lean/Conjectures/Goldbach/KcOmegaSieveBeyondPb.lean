import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Core

/-! Remark 13.6 (the sieve upper bound) of Karalis-Cleveland.

The count of primes p up to x with Omega(|p - b|) = r + 1 is bounded by writing
|p - b| = P^h d^2 e with e squarefree and P not dividing d (P the least prime not dividing b):
* `Sieve`    : a Selberg bound for q and |a q + b| both prime, uniform in a;
* `Mertens`  : the key inequality of the Hardy-Ramanujan induction;
* `Hardy`    : the induction on the number of prime factors of the squarefree cofactor e;
* `Euler`    : a convergent Euler product for the square part d;
* `Basics`, `Analytic`, `Core` : the factorisation, the summation over h and d, and inequality (a).
Inequality (b) is elementary and (c) follows from (a) and (b). -/

theorem Conjectures.Goldbach.KcOmegaSieveBeyondPb : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    let Sr : ℤ → ℕ → ℕ → ℝ := fun b x r => ∑ h ∈ Finset.range (r+1), w b h * ((P b : ℝ)^h)⁻¹ * (Real.log (Real.log (x:ℝ)))^(r-h) / ((Nat.factorial (r-h) : ℝ))
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      1 ≤ r → (r : ℝ) ≤ C * L2 →
      (pib b j x : ℝ) ≤ K * ((x:ℝ) / (Real.log (x:ℝ))^2) * Sr b x r ∧
      ((x:ℝ) / (Real.log (x:ℝ))^2) * Sr b x r ≤ gP b * (x:ℝ) * (Real.log (x:ℝ))^((P b) - 2) / ((P b : ℝ)^(r)) ∧
      (pib b j x : ℝ) ≤ K * (x:ℝ) * (Real.log (x:ℝ))^((P b) - 2) / ((P b : ℝ)^(j))) := by
  classical
  dsimp only
  intro b hb0 hbe C hC
  obtain ⟨K₀, hK₀, x₀, hx₀⟩ := KcSieve.core_bound b hb0 hbe C hC
  have hP3 : 3 ≤ KcSieve.Pb b := KcSieve.Pb_ge_three b hb0 hbe
  have hP3r : (3:ℝ) ≤ (KcSieve.Pb b : ℝ) := by exact_mod_cast hP3
  have hg1 := KcSieve.g_ge_one (KcSieve.Pb b) hP3
  have hgP : (1:ℝ) ≤ ((KcSieve.Pb b : ℝ) - 1)/((KcSieve.Pb b : ℝ) - 2) * (KcSieve.Pb b : ℝ) := by
    nlinarith
  refine ⟨K₀ * (((KcSieve.Pb b : ℝ) - 1)/((KcSieve.Pb b : ℝ) - 2) * (KcSieve.Pb b : ℝ)), by positivity, x₀, ?_⟩
  intro x hx j hj hr1 hrC
  have hC0 : 0 < C := by linarith
  have hr1' : (1:ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hr1
  have hL2pos : 0 < Real.log (Real.log (x:ℝ)) := by
    by_contra hneg
    rw [not_lt] at hneg
    have : C * Real.log (Real.log (x:ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0.le hneg
    linarith
  have hL1 : 1 < Real.log (x:ℝ) := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 : 0 ≤ Real.log (x:ℝ) := Real.log_natCast_nonneg x
    have := Real.log_nonpos h0 hneg
    linarith
  have hx0 : (0:ℝ) ≤ (x:ℝ) := Nat.cast_nonneg x
  have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hA := hx₀ x hx (j - 1) hr1 hrC
  unfold KcSieve.Aset at hA
  rw [hj'] at hA
  have hB := KcSieve.partB (KcSieve.Pb b) hP3 (Real.log (x:ℝ)) hL1 (j - 1) (x:ℝ) hx0
  have hS0 := KcSieve.Sr_nonneg (KcSieve.Pb b) hP3 (Real.log (Real.log (x:ℝ))) hL2pos.le (j - 1)
  have hM0 : 0 ≤ ((x:ℝ) / (Real.log (x:ℝ))^2) * KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1) := by
    positivity
  refine ⟨?_, hB, ?_⟩
  · calc _ ≤ K₀ * ((x:ℝ) / (Real.log (x:ℝ))^2) * KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1) := hA
      _ = K₀ * (((x:ℝ) / (Real.log (x:ℝ))^2) * KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1)) * 1 := by ring
      _ ≤ K₀ * (((x:ℝ) / (Real.log (x:ℝ))^2) * KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1)) *
            (((KcSieve.Pb b : ℝ) - 1)/((KcSieve.Pb b : ℝ) - 2) * (KcSieve.Pb b : ℝ)) :=
          mul_le_mul_of_nonneg_left hgP (by positivity)
      _ = K₀ * (((KcSieve.Pb b : ℝ) - 1)/((KcSieve.Pb b : ℝ) - 2) * (KcSieve.Pb b : ℝ)) * ((x:ℝ) / (Real.log (x:ℝ))^2) *
            KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1) := by
          ring
  · have hpowj : (KcSieve.Pb b : ℝ)^j = (KcSieve.Pb b : ℝ)^(j-1) * (KcSieve.Pb b : ℝ) := by
      rw [← pow_succ, hj']
    calc _ ≤ K₀ * ((x:ℝ) / (Real.log (x:ℝ))^2) * KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1) := hA
      _ = K₀ * (((x:ℝ) / (Real.log (x:ℝ))^2) * KcSieve.Sr (KcSieve.Pb b) (Real.log (Real.log (x:ℝ))) (j - 1)) := by ring
      _ ≤ K₀ * (((KcSieve.Pb b : ℝ) - 1)/((KcSieve.Pb b : ℝ) - 2) * (x:ℝ) * (Real.log (x:ℝ))^(KcSieve.Pb b - 2) / (KcSieve.Pb b : ℝ)^(j-1)) :=
          mul_le_mul_of_nonneg_left hB hK₀.le
      _ = K₀ * (((KcSieve.Pb b : ℝ) - 1)/((KcSieve.Pb b : ℝ) - 2) * (KcSieve.Pb b : ℝ)) * (x:ℝ) *
            (Real.log (x:ℝ))^(KcSieve.Pb b - 2) / (KcSieve.Pb b : ℝ)^j := by
          rw [hpowj]
          have hPne : (KcSieve.Pb b : ℝ) ≠ 0 := by linarith
          field_simp
