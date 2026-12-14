import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Integral

namespace WindowSieve

theorem transfer (h : Pollution) : (by
  classical
  exact
    let ψ := fun x : ℝ => ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt j
    let D := fun x : ℝ => ψ (x+2*Real.sqrt x) - ψ x - 2*Real.sqrt x
    let E := fun M : ℕ => (Finset.Ico M (2*M)).filter fun n =>
      ∀ p ∈ Finset.Ioc (n^2) (n^2+2*n), ¬ Nat.Prime p
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (∀ n ∈ E M, ∀ x ∈ Set.Icc ((n:ℝ)^2) ((n:ℝ)^2+c*M), (M:ℝ) ≤ |D x|) ∧
      c * (E M).card * (M:ℝ)^3 ≤
        ∫ x in Set.Icc ((M:ℝ)^2) (4*(M:ℝ)^2), (D x)^2) := by
  intro psi defic bad
  have he : bad = E := by
    ext M n
    simp only [bad, E, Finset.mem_filter]
  rw [he]
  obtain ⟨M₀,hM⟩ := Filter.eventually_atTop.mp (pointwise h)
  exact ⟨c,cp,cle,M₀,fun M hm => ⟨hM M hm,combine M (hM M hm)⟩⟩

end WindowSieve
