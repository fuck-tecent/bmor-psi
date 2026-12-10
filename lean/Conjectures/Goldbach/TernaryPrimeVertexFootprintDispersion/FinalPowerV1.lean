import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.Defs

open scoped BigOperators

noncomputable section

namespace TernaryFootprint

def EnergyControl : Prop :=
  ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ 16 ≤ X₀ ∧
    ∀ X H M : ℕ, X₀ ≤ X → InRange X H M →
      E X H M ≤ C * (H : ℝ) * (X : ℝ) ^ 2 * (H : ℝ) ^ (-(1 : ℝ) / 32)

lemma E_nonneg (X H M : ℕ) : 0 ≤ E X H M := by
  unfold E
  apply Finset.sum_nonneg
  intro p hp
  have hpH : H < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  exact mul_nonneg (Real.log_nonneg hp1) (sq_nonneg _)

lemma result_of_energy_control (h : EnergyControl) : Result := by
  obtain ⟨C, X₀, hC, hX₀, hbound⟩ := h
  refine ⟨960, X₀, by norm_num, hX₀, (2 : ℝ) ^ 30 * C ^ 960, by positivity, ?_⟩
  intro X H M hX hHX hXH hMlo hMhi hModd
  have hX16 : 16 ≤ X := hX₀.trans hX
  have hH1 : 1 ≤ H := by
    by_contra hn
    have hHz : H = 0 := by omega
    simp only [hHz, zero_add, one_pow] at hXH
    omega
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hb := hbound X H M hX ⟨hHX, hXH, hMlo, hMhi, hModd⟩
  have hpow := pow_le_pow_left₀ (E_nonneg X H M) hb 960
  have hstep : (H + 1) ^ 30 ≤ (2 * H) ^ 30 := by
    exact Nat.pow_le_pow_left (by omega : H + 1 ≤ 2 * H) 30
  have hXupper : (X : ℝ) ≤ (2 : ℝ) ^ 30 * (H : ℝ) ^ 30 := by
    have hn : X ≤ (2 * H) ^ 30 := (Nat.le_of_lt hXH).trans hstep
    have hr : (X : ℝ) ≤ (2 * (H : ℝ)) ^ 30 := by exact_mod_cast hn
    simpa only [mul_pow] using hr
  have htheta : ((H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 960 = ((H : ℝ) ^ 30)⁻¹ := by
    calc
      ((H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 960 =
          (H : ℝ) ^ ((-(1 : ℝ) / 32) * (960 : ℝ)) :=
        (Real.rpow_mul_natCast hHr.le (-(1 : ℝ) / 32) 960).symm
      _ = (H : ℝ) ^ (-(30 : ℝ)) := congrArg (fun z : ℝ => (H : ℝ) ^ z) (by norm_num)
      _ = ((H : ℝ) ^ 30)⁻¹ :=
        (Real.rpow_neg hHr.le (30 : ℝ)).trans
          (congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast (H : ℝ) 30))
  have hs : ((H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 960 * (X : ℝ) ≤ (2 : ℝ) ^ 30 := by
    rw [htheta]
    calc
      ((H : ℝ) ^ 30)⁻¹ * (X : ℝ) ≤
          ((H : ℝ) ^ 30)⁻¹ * ((2 : ℝ) ^ 30 * (H : ℝ) ^ 30) :=
        mul_le_mul_of_nonneg_left hXupper (inv_nonneg.mpr (pow_nonneg hHr.le _))
      _ = (2 : ℝ) ^ 30 := by field_simp [ne_of_gt hHr]
  let A : ℝ := C ^ 960 * (H : ℝ) ^ 960 * (X : ℝ) ^ 1919
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    E X H M ^ 960 ≤ (C * (H : ℝ) * (X : ℝ) ^ 2 *
        (H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 960 := hpow
    _ = A * (((H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 960 * (X : ℝ)) := by
      simp only [mul_pow, ← pow_mul]
      change C ^ 960 * (H : ℝ) ^ 960 * (X : ℝ) ^ 1920 *
          ((H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 960 = _
      rw [show 1920 = 1919 + 1 by omega, pow_succ]
      dsimp [A]
      ring
    _ ≤ A * (2 : ℝ) ^ 30 := mul_le_mul_of_nonneg_left hs hA
    _ = ((2 : ℝ) ^ 30 * C ^ 960) * (H : ℝ) ^ 960 *
        (X : ℝ) ^ (2 * 960 - 1) := by
      norm_num only [Nat.reduceMul, Nat.reduceSub]
      dsimp [A]
      ring

end TernaryFootprint
