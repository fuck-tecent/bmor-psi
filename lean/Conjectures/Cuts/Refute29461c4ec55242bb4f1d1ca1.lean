import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Main

/-! Erdős problem 773: the first conjunct (growth N^(1-ε) for every ε > 0) fails, because the
largest Sidon subset of the first N squares is eventually below N^(1-10^(-120)). The bound is
`IndependentPowerAudit.no_almost_full`, adapted from github.com/GitDrippin/Erdos773
(Apache License 2.0, author Tyler Holland). This file only matches the frozen statement. -/

theorem Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1 : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let sidon (S : Finset ℕ) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
  (a=c ∧ b=d) ∨ (a=d ∧ b=c);
let f (N : ℕ) := ((((Finset.Icc 1 N).image (fun x => x^2)).powerset).filter sidon).sup Finset.card;
(∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (N : ℝ)^(1-ε) ≤ f N) ∧
  ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ (N : ℝ)^(1-c/Real.log (Real.log N))
)) := by
  intro h
  have e : ∀ (N : ℕ) (i₁ i₂ : DecidableEq ℕ) (j₁ j₂ : DecidablePred IndependentPowerAudit.Sidon),
      @Finset.filter _ IndependentPowerAudit.Sidon j₁
          (@Finset.image ℕ ℕ i₁ (fun x => x ^ 2) (Finset.Icc 1 N)).powerset =
        @Finset.filter _ IndependentPowerAudit.Sidon j₂
          (@Finset.image ℕ ℕ i₂ (fun x => x ^ 2) (Finset.Icc 1 N)).powerset := by
    intro N i₁ i₂ j₁ j₂
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
    obtain rfl : j₁ = j₂ := Subsingleton.elim _ _
    rfl
  apply IndependentPowerAudit.no_almost_full
  intro ε hε
  refine (h.1 ε hε).mono fun N hN => ?_
  refine le_of_le_of_eq hN (congrArg (Nat.cast : ℕ → ℝ) ?_)
  rw [IndependentPowerAudit.F, IndependentPowerAudit.squares]
  exact congrArg (fun s => Finset.sup s Finset.card) (e N _ _ _ _)
