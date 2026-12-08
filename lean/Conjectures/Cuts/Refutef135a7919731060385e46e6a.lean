import Mathlib

/-! Refutation of the desk statement kc-omega-modm-equidist.

The frozen statement writes the congruence as `Int.ModEq (Omega : Int) a (m : Int)`.  In Mathlib the first
argument of `Int.ModEq` is the modulus, so the condition reads `a % Omega = m % Omega`: the number of prime
factors is the modulus, and `a`, `m` are the two sides.  For `a = m` the condition holds for every prime, so
the counted set is the set of all primes up to `x`, whose size is `pi x` and not `pi x / m`.
We take `b = 1`, `m = 2`, `a = 2`, `eps = 1/2`, and `x = x0 + 2` (so that the prime 2 is counted). -/

namespace KCOM

/-- If two predicates agree, the first is counted against half of the second with relative error `1/2`,
and the second holds somewhere on `s`, we have a contradiction. -/
theorem key {s : Finset ℕ} {P Q : ℕ → Prop} {dP : DecidablePred P} {dQ : DecidablePred Q}
    (h : |((@Finset.filter ℕ P dP s).card : ℝ) - ((@Finset.filter ℕ Q dQ s).card : ℝ) / ((2 : ℕ) : ℝ)|
      ≤ 1 / 2 * ((@Finset.filter ℕ Q dQ s).card : ℝ) / ((2 : ℕ) : ℝ))
    (hPQ : ∀ p, P p ↔ Q p) (hne : ∃ p ∈ s, Q p) : False := by
  have hcard : (@Finset.filter ℕ P dP s).card = (@Finset.filter ℕ Q dQ s).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, hPQ p]
  rw [hcard] at h
  obtain ⟨p, hps, hQp⟩ := hne
  have hpos : (0 : ℝ) < ((@Finset.filter ℕ Q dQ s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hps, hQp⟩⟩
  have h2 : (((2 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h2] at h
  have h3 := le_abs_self (((@Finset.filter ℕ Q dQ s).card : ℝ) - ((@Finset.filter ℕ Q dQ s).card : ℝ) / 2)
  linarith

/-- The modm desk statement is false. -/
theorem not_modm : ¬ (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun x => ((Finset.range (x+1)).filter Nat.Prime).card
    ∀ b : ℤ, b ≠ 0 → ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      |(((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Int.ModEq (ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) : ℤ) a (m : ℤ))).card : ℝ) - (pi x : ℝ) / (m:ℝ)| ≤ ε * (pi x : ℝ) / (m:ℝ)) := by
  intro h
  obtain ⟨x₀, hx₀⟩ := h 1 one_ne_zero 2 le_rfl ((2 : ℕ) : ℤ) (1 / 2) (by norm_num)
  have hx := hx₀ (x₀ + 2) (by omega)
  exact key hx (fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, Int.ModEq.refl _⟩⟩)
    ⟨2, Finset.mem_range.mpr (by omega), Nat.prime_two⟩

end KCOM

theorem Conjectures.Cuts.Refutef135a7919731060385e46e6a : ¬ (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun x => ((Finset.range (x+1)).filter Nat.Prime).card
    ∀ b : ℤ, b ≠ 0 → ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      |(((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Int.ModEq (ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) : ℤ) a (m : ℤ))).card : ℝ) - (pi x : ℝ) / (m:ℝ)| ≤ ε * (pi x : ℝ) / (m:ℝ)) := KCOM.not_modm
