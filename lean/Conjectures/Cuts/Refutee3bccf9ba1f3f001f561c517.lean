import Mathlib
import Conjectures.Cuts.Refutebc17a29d34353710d53f1ba5

theorem Conjectures.Cuts.Refutee3bccf9ba1f3f001f561c517 : ¬ (∀ A₀ : ℝ, 0 < A₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
  let L := Real.log (N : ℝ);
  ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
    ∀ M₂ : ℝ, (N : ℝ) ^ ((39 : ℝ) / 100) ≤ M₂ → M₂ ≤ (N : ℝ) →
      ∀ u v : ℕ, u ≤ v → M₂ < (u : ℝ) → (v : ℝ) ≤ 2 * M₂ →
        ∀ b : ℕ → ℂ, ∀ [NeZero (N ^ κ)] (T : Finset (DirichletCharacter ℂ (N ^ κ))),
          (T.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 250) →
          (∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc u v, b n * ψ (n : ZMod (N ^ κ))‖ ^ 2) ≤
            4 * M₂ * ∑ n ∈ Finset.Icc u v, ‖b n‖ ^ 2) := by
  intro h
  obtain ⟨A0, hA0, hcore⟩ := KCR.lsf_core ((1 : ℝ) / 250) (by norm_num)
  obtain ⟨N0, hN0⟩ := h A0 hA0
  obtain ⟨N, hNge, _, κ, hκ1, hκ, M₂, hM1, hM2, T, hT, bn, a, b, ha, hab, hb, hlt⟩ := hcore (max N0 3)
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hNge
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hNge
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hM39 : (N : ℝ) ^ ((39 : ℝ) / 100) ≤ M₂ :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hM1
  have hMnn : 0 ≤ M₂ := (Real.rpow_pos_of_pos (by linarith) _).le.trans hM1
  have hT' : (T.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 250) :=
    hT.trans (Real.rpow_le_rpow hMnn hM2 (by norm_num))
  have hNZ : NeZero (N ^ κ) := ⟨pow_ne_zero _ (by omega)⟩
  exact absurd (hN0 N hN0' hN3 κ hκ1 hκ M₂ hM39 hM2 a b hab ha hb bn T hT') (not_le.mpr hlt)
