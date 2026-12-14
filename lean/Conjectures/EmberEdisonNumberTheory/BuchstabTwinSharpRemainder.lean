import Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.Remainder

/-
Buchstab Switching twin-prime sieve remainder.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder :
    ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) →
∀ (X_lo : ℝ) (x d : ℕ),
  4 * (10 : ℝ) ^ 18 ≤ X_lo → X_lo ≤ (x : ℝ) →
  3 ≤ d → (d : ℝ) ≤ Real.sqrt (x : ℝ) → Odd d →
  let primes := (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % 2 = 1)
  let remainder := ((primes.filter (fun p => d ∣ p + 2)).card : ℝ) -
    (primes.card : ℝ) / (Nat.totient d : ℝ)
  let li2 := SchoenfeldPiAssembly.li2Val
  let c_pi := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X_lo) +
    6 / (Real.log X_lo) ^ 2 + li2 / (Real.sqrt X_lo * Real.log X_lo)
  |remainder| ≤ c_pi * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
    (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) + (1 + |li2|) / 2) := by
  intro hGRH X_lo x d hX_lo hX_x hd hd_sqrt hodd
  simpa only [Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.twinRemainder, Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.card_twinShiftedSet_div,
    Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.card_twinShiftedSet, Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.oddPrimesLE, Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.c_pi] using
    Conjectures.EmberEdisonNumberTheory.BuchstabTwinSharpRemainder.twin_rem_bound_of_bounds hGRH hX_lo hX_x hd hd_sqrt hodd
