import Mathlib
import Main

namespace KCOMT

theorem key {N : ℕ} {P Q : ℕ → Prop} {dP : DecidablePred P} {dQ : DecidablePred Q}
    (h : |((@Finset.filter ℕ P dP (Finset.range N)).card : ℝ) -
          ((@Finset.filter ℕ Q dQ (Finset.range (N + 1))).card : ℝ) / ((2 : ℕ) : ℝ)|
      ≤ (1 / 2 : ℝ) * ((@Finset.filter ℕ Q dQ (Finset.range (N + 1))).card : ℝ) / ((2 : ℕ) : ℝ))
    (hPQ : ∀ p, P p ↔ Q p) (hnotQ : ¬ Q N) (hne : ∃ p < N, Q p) : False := by
  have hcard : (@Finset.filter ℕ P dP (Finset.range N)).card =
      (@Finset.filter ℕ Q dQ (Finset.range (N + 1))).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, hPQ p]
    constructor
    · intro ⟨hp, hq⟩; exact ⟨by omega, hq⟩
    · intro ⟨hp, hq⟩
      refine ⟨?_, hq⟩
      by_contra hge
      have hpeq : p = N := by omega
      exact hnotQ (hpeq ▸ hq)
  rw [hcard] at h
  obtain ⟨p, hpN, hQp⟩ := hne
  have hpos : (0 : ℝ) < ((@Finset.filter ℕ Q dQ (Finset.range (N + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hQp⟩⟩
  have h2 : (((2 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h2] at h
  have h3 := le_abs_self (((@Finset.filter ℕ Q dQ (Finset.range (N + 1))).card : ℝ) -
    ((@Finset.filter ℕ Q dQ (Finset.range (N + 1))).card : ℝ) / 2)
  linarith

theorem core
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ¬ (by
      classical
      exact
        (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
        let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
        let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
        let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
        let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
        let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
        ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |(((Finset.range N).filter (fun p => Nat.Prime p ∧ Int.ModEq (ArithmeticFunction.cardFactors (N - p) : ℤ) a (m : ℤ))).card : ℝ) - (pi N : ℝ) / (m:ℝ)| ≤ ε * (pi N : ℝ) / (m:ℝ)) := by
  intro h
  have h' := h ⟨1 / 2, by norm_num, fun d _ χ s h0 h1 hz => (hGRH d χ s h0 h1 hz).le⟩
  obtain ⟨N₀, hN₀⟩ := h' 2 le_rfl ((2 : ℕ) : ℤ) (1 / 2) (by norm_num)
  let N : ℕ := 2 * (N₀ + 2)
  have hNnotPrime : ¬ Nat.Prime N := by
    intro hp
    have hdvd : 2 ∣ N := ⟨N₀ + 2, rfl⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h21 | h2N
    · omega
    · dsimp [N] at h2N; omega
  have hN := hN₀ N (by dsimp [N]; omega)
  exact key hN (fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, Int.ModEq.refl _⟩⟩)
    hNnotPrime ⟨2, by dsimp [N]; omega, Nat.prime_two⟩

end KCOMT

theorem Conjectures.Cuts.Refute8f932a64df495d8f72f949ae : ¬ (by
  classical
  exact
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
    ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(((Finset.range N).filter (fun p => Nat.Prime p ∧ Int.ModEq (ArithmeticFunction.cardFactors (N - p) : ℤ) a (m : ℤ))).card : ℝ) - (pi N : ℝ) / (m:ℝ)| ≤ ε * (pi N : ℝ) / (m:ℝ)) :=
  KCOMT.core LFunction_eq_zero_re
