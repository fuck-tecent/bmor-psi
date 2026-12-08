import Mathlib
import Conjectures.Cuts.Refute24d46ead36dbaddc82e094f4

theorem Conjectures.Cuts.Refute2d7030b8d1ed5daea8660820 : ¬ (∀ A₀ : ℝ, 0 < A₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
  let L := Real.log (N : ℝ);
  ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
    ∀ M : ℝ, (N : ℝ) ^ ((39 : ℝ) / 100) ≤ M → M ≤ (N : ℝ) →
      ∀ [NeZero (N ^ κ)] (χ : DirichletCharacter ℂ (N ^ κ)), χ ≠ 1 →
        ∀ u v : ℕ, u ≤ v → M < (u : ℝ) → (v : ℝ) ≤ 2 * M →
          ‖∑ n ∈ Finset.Icc u v, χ (n : ZMod (N ^ κ))‖ ≤ M * (N : ℝ) ^ (-((1 : ℝ) / 200))) := by
  intro h
  obtain ⟨A0, hA0, hcore⟩ := KCR.scs_core ((1 : ℝ) / 400) (by norm_num)
  obtain ⟨N0, hN0⟩ := h A0 hA0
  obtain ⟨N, hNge, _, κ, hκ1, hκ, M, hM1, hM2, χ, hχ, a, b, ha, hab, hb, hlt⟩ := hcore (max N0 3)
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hNge
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hNge
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hM39 : (N : ℝ) ^ ((39 : ℝ) / 100) ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hM1
  have hNZ : NeZero (N ^ κ) := ⟨pow_ne_zero _ (by omega)⟩
  have hbound := hN0 N hN0' hN3 κ hκ1 hκ M hM39 hM2 χ hχ a b hab ha hb
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hM1
  have hpow_le : (N : ℝ) ^ (-((1 : ℝ) / 200)) ≤ M ^ (-((1 : ℝ) / 200)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hMpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hMpos _) (Real.rpow_le_rpow hMpos.le hM2 (by norm_num))
  have hmul_le : M * (N : ℝ) ^ (-((1 : ℝ) / 200)) ≤ M ^ (1 - 2 * ((1 : ℝ) / 400)) := by
    calc M * (N : ℝ) ^ (-((1 : ℝ) / 200))
        ≤ M * M ^ (-((1 : ℝ) / 200)) := mul_le_mul_of_nonneg_left hpow_le hMpos.le
      _ = M ^ (1 : ℝ) * M ^ (-((1 : ℝ) / 200)) := by rw [Real.rpow_one]
      _ = M ^ ((1 : ℝ) + -((1 : ℝ) / 200)) := (Real.rpow_add hMpos _ _).symm
      _ = M ^ (1 - 2 * ((1 : ℝ) / 400)) := by norm_num
  exact absurd (hbound.trans hmul_le) (not_le.mpr hlt)
