import Mathlib
import Main
import Conjectures.TwinPrimes.SpectralComparison
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.TwinPrimes.LeeZetaLogDerivativeFirstMean.Rectangle

theorem Conjectures.TwinPrimes.LeeZetaLogDerivativeFirstMean : (by
  classical
  exact
    let P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)
    let A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1
    let iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹
    let Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
    let H := fun (θ ν : ℝ) => ∀ ε : ℝ, 0 < ε → ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∀ a b c d : ℂ,
        (∀ z ∈ ({a,b,c,d} : Set ℂ), 3 / 64 ≤ z.re ∧ z.re ≤ 5 / 64 ∧ |z.im| ≤ U ^ ν) →
        let f := fun x : ℝ => Z a x * Z b (-x) / (Z c x * Z d (-x))
        IntervalIntegrable f MeasureTheory.volume 0 U ∧
        ‖(∫ x in (0 : ℝ)..U, f x) - (U : ℂ) * Y a b c d -
          (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-a-b) * Y (-b) (-a) c d)‖ ≤ C * U ^ (θ + ε)
    ∀ θ ν : ℝ, 1 / 2 ≤ θ → θ < (39 - Real.sqrt 177) / 32 → 0 < ν → ν ≤ 1 / 4 → H θ ν →
      ∀ ε : ℝ, 0<ε → ∃ C U₀ : ℝ, 0<C ∧ 2≤U₀ ∧ ∀ U : ℝ, U₀≤U →
      ‖∫ x in (0:ℝ)..U,
        (deriv riemannZeta (9/16+(x:ℂ)*Complex.I)) / riemannZeta (9/16+(x:ℂ)*Complex.I)‖ ≤ C*U^(θ+ε)) := by
  classical
  dsimp only
  intro θ ν hθ _ _ _ _ ε hε
  let K : ℝ := (1440 + (1440 * Real.log 48 + 1/(1/16 : ℝ)) / Real.log (47/46)) * 11
  have hk : 0 ≤ K := by
    have hlog : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
    have hlog' : 0 < Real.log 48 := Real.log_pos (by norm_num)
    dsimp [K]; positivity
  have hs (x t : ℝ) (hx : 9/16 ≤ x) (hx' : x ≤ 2) (ht : 1 ≤ t) :
      ‖logDeriv riemannZeta ((x:ℂ) + t*Complex.I)‖ ≤ K * Real.log (2+t) + 1 := by
    let z : ℂ := x + t*Complex.I
    have hr : z.re = x := by simp [z]
    have hi : z.im = t := by simp [z]
    have hdist : 1 ≤ ‖z-1‖ := by
      have h := Complex.abs_im_le_norm (z-1)
      exact ht.trans (by simpa [hi, abs_of_nonneg (by linarith : 0 ≤ t)] using h)
    have hz : z ≠ 1 := by intro e; norm_num [e] at hdist
    have hh := GoldbachDensityProgression.zeta_logDeriv_of_zero_separation z
      (by rw [hr]; linarith) (hr.trans_le hx') hz (δ := 1/16) (by norm_num) (by
        intro ρ hρ₀ hρ₁ hzero
        have hline := riemannHypothesis ρ hzero (by
          rintro ⟨n, e⟩
          rw [e] at hρ₀; norm_num at hρ₀; linarith [Nat.cast_nonneg (α:=ℝ) n]) (by
          intro e; rw [e] at hρ₁; norm_num at hρ₁)
        have hn := Complex.abs_re_le_norm (z-ρ)
        rw [Complex.sub_re, hr, hline] at hn
        linarith [le_abs_self (x-1/2)])
    have hinv : ‖z-1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdist
    rw [hi, abs_of_nonneg (by linarith : 0 ≤ t)] at hh
    change ‖logDeriv riemannZeta z‖ ≤ _
    dsimp [K]
    rw [mul_assoc]
    exact hh.trans (add_le_add le_rfl hinv)
  obtain ⟨C,hC,h⟩ := LeeFirstMean.estimate riemannHypothesis SpectralMod3.re_riemannZeta_two_add_I_ge
    K hk hs (θ+ε) (by linarith)
  exact ⟨C, 2, hC, le_rfl, h⟩
