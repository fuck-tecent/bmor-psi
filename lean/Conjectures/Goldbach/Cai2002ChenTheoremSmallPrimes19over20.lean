import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Assembly
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhInput

theorem Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20 : (letI := Classical.propDecidable;
∃ (c_cai : ℝ) (N₀ : ℕ),
  0 < c_cai ∧ 16 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → N % 2 = 0 →
    c_cai * ((N : ℝ) ^ ((19 : ℝ) / 20)) / ((Real.log (N : ℝ)) ^ 2) ≤
      ((((Finset.Icc 2 ⌊(N : ℝ) ^ ((19 : ℝ) / 20)⌋₊).filter
          (fun p : ℕ =>
            p.Prime ∧
            ((N - p).Prime ∨
             ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p))).card : ℝ))) := by
  obtain ⟨c_cai, N₀, hc, hN₀, hbound⟩ :=
    CaiAssembly.cai_2002_chen_small_primes_of_grh CaiGrhInput.grhPsiHyp_proved
  refine ⟨c_cai, N₀, hc, hN₀, fun N hN hMod => ?_⟩
  have hEven : Even N := Nat.even_iff.mpr hMod
  refine le_trans (hbound N hN hEven) (le_of_eq ?_)
  unfold CaiSmallCore.goodCountSmall CaiSmallCore.XNat CaiSmallCore.XReal
  congr 2
  exact Finset.ext fun p => by simp only [Finset.mem_filter]
