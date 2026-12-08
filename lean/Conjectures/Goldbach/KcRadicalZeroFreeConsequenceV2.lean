import Mathlib
import Main

namespace KCRZFV2

theorem core (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    let rad : ℕ → ℝ := fun q => ((q.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ C₀ : ℝ, 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ q : ℕ, q ∣ N * κ → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → rad q ≤ (Real.log (N : ℝ)) ^ (As + A₀) →
          (∃ a : ZMod q, (χ a).im ≠ 0) →
          ∀ s : ℂ, 1 - 2 * (Real.log (N : ℝ)) ^ (-((19 : ℝ) / 25)) < s.re →
            |s.im| ≤ 3 * (N : ℝ) ^ C₀ → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro rad As hAs A₀ C₀ hA₀ hC₀
  refine ⟨⌈Real.exp 20⌉₊ + 3, by omega, ?_⟩
  intro N hN κ hκ1 hκb q hqdiv inst χ hprim hrad hnr s hlow him hzero
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by
    have h3 : 3 ≤ N := by omega
    exact_mod_cast h3
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hL20 : 20 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 20 ≤ (N : ℝ) := by
      have h1 : Real.exp 20 ≤ (⌈Real.exp 20⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈Real.exp 20⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
        have h3 : ⌈Real.exp 20⌉₊ ≤ N := by omega
        exact_mod_cast h3
      linarith
    have := Real.log_le_log (Real.exp_pos 20) hexp
    rwa [Real.log_exp] at this
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hpow4 : (4 : ℝ) < (Real.log (N : ℝ)) ^ ((19 : ℝ) / 25) := by
    have h1 : (4 : ℝ) ^ ((25 : ℝ) / 19) ≤ (4 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (4 : ℝ) ^ (2 : ℝ) = 16 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h3 : (4 : ℝ) ^ ((25 : ℝ) / 19) < Real.log (N : ℝ) := by
      rw [h2] at h1
      linarith
    have h4 : ((4 : ℝ) ^ ((25 : ℝ) / 19)) ^ ((19 : ℝ) / 25)
        < (Real.log (N : ℝ)) ^ ((19 : ℝ) / 25) :=
      Real.rpow_lt_rpow (by positivity) h3 (by norm_num)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (25 : ℝ) / 19 * ((19 : ℝ) / 25) = 1 by norm_num, Real.rpow_one] at h4
    exact h4
  have heps : 2 * (Real.log (N : ℝ)) ^ (-((19 : ℝ) / 25)) < 1 / 2 := by
    have hy : (Real.log (N : ℝ)) ^ (-((19 : ℝ) / 25))
        = ((Real.log (N : ℝ)) ^ ((19 : ℝ) / 25))⁻¹ := Real.rpow_neg hLpos.le _
    rw [hy]
    have h4 : (0 : ℝ) < (Real.log (N : ℝ)) ^ ((19 : ℝ) / 25) :=
      Real.rpow_pos_of_pos hLpos _
    rw [show 2 * ((Real.log (N : ℝ)) ^ ((19 : ℝ) / 25))⁻¹
        = 2 / (Real.log (N : ℝ)) ^ ((19 : ℝ) / 25) by ring, div_lt_iff₀ h4]
    linarith
  have hhalf : (1 : ℝ) / 2 < s.re := by linarith
  have hne1 : χ ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := hnr
    rw [h] at ha
    by_cases hu : IsUnit a
    · rw [MulChar.one_apply hu] at ha
      exact ha (by simp)
    · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hu] at ha
      exact ha (by simp)
  by_cases hge : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (s := s) (χ := χ) (Or.inl hne1) hge hzero
  · have hlt : s.re < 1 := not_le.mp hge
    have hgrh := hGRH q χ s (by linarith) hlt hzero
    linarith

end KCRZFV2

theorem Conjectures.Goldbach.KcRadicalZeroFreeConsequenceV2 : (by
  classical
  exact
    let rad : ℕ → ℝ := fun q => ((q.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ C₀ : ℝ, 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ q : ℕ, q ∣ N * κ → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → rad q ≤ (Real.log (N : ℝ)) ^ (As + A₀) →
          (∃ a : ZMod q, (χ a).im ≠ 0) →
          ∀ s : ℂ, 1 - 2 * (Real.log (N : ℝ)) ^ (-((19 : ℝ) / 25)) < s.re →
            |s.im| ≤ 3 * (N : ℝ) ^ C₀ → DirichletCharacter.LFunction χ s ≠ 0) := by
  classical
  exact KCRZFV2.core LFunction_eq_zero_re
