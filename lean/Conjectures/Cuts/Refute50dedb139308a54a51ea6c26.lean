import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.FinalCertificate

theorem Conjectures.Cuts.Refute50dedb139308a54a51ea6c26 : ¬ (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      ∑ i ∈ Finset.range n, (Nat.factorial (i + 1)) ^ (Nat.factorial (n - i))
    ∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b ^ e) := by
  obtain ⟨_, _, h⟩ := OeisA113258.ChainVerify.exists_prefix1300
  exact OeisA113258.Direct.no_perfect_power_of_prefix1300 h
