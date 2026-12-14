import Conjectures.EmberEdisonNumberTheory.OaiTotientMain
import Conjectures.Erdos.TotientSeedAmplificationBoundedRatio.Transfer

theorem Conjectures.Erdos.TotientSeedAmplificationBoundedRatio : (by
  classical
  exact
    let tot := fun v : ℕ => ∃ n : ℕ, 0 < n ∧ Nat.totient n=v
    let ell := fun v : ℕ => if h : tot v then Nat.find h else 0
    let V := fun x : ℝ => (Finset.Icc 1 ⌊x⌋₊).filter tot

    ∀ k : ℕ, 1 ≤ k →
      (∃ d : ℕ, tot d ∧ k*d < ell d) →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℝ, ∀ x ≥ X₀,
        δ*(V x).card ≤ (((V x).filter fun (v : ℕ) =>
          δ*x < (v:ℝ) ∧ k*v < ell v ∧ δ*(ell v:ℝ) ≤ ((k:ℝ)+1)*(v:ℝ)).card:ℝ)) := by
  exact SeedTransfer.transfer Conjectures.EmberEdisonNumberTheory.OaiTotientMain
