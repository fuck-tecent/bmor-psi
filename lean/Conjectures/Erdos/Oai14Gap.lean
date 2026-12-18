import Conjectures.Erdos.Oai14Gap.AssemblyQ

theorem Conjectures.Erdos.Oai14Gap : (by
  classical
  exact
    let powerful := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n
    ∀ n d : ℕ, 0 < d → d < n → powerful (n-d) → powerful n → powerful (n+d) →
    (n : ℝ) ^ (1 - 3 / Real.sqrt 10) / 52 < (d : ℝ)) := by
  classical
  exact Oai14Gap.gap_bound
