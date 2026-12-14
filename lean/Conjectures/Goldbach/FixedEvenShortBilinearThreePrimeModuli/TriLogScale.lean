import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig

/- TriLogScale -/
section

/-! Conversion from logarithmic height bounds to the power-scale structure `Scale`. -/

namespace Tri

theorem scale_of_log {x D Q U : ℕ} (hx : 2 ≤ x) (hd : 0 < D) (hq : 0 < Q) (hu : 0 < U)
    (h1 : 14868/100000 ≤ height x D) (h2 : height x D ≤ 151/1000)
    (h3 : 500001/1000000 ≤ height x (D*Q)) (h4 : height x (D*Q) ≤ 547/1000)
    (h5 : 1/2-height x D/2-2/100000 ≤ height x U) (h6 : height x U ≤ 435/1000) :
    Scale x D Q U := by
  have hx1 : (1 : ℝ) < (x : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hx
  have hx0 : 0 < (x : ℝ) := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hd0 : 0 < (D : ℝ) := Nat.cast_pos.mpr hd
  have hq0 : 0 < (Q : ℝ) := Nat.cast_pos.mpr hq
  have hu0 : 0 < (U : ℝ) := Nat.cast_pos.mpr hu
  have lower : ∀ {t α : ℝ}, 0 < t → α * Real.log (x : ℝ) ≤ Real.log t → (x : ℝ) ^ α ≤ t := by
    intro t α ht hl
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 α) ht).mp
    rwa [Real.log_rpow hx0]
  have upper : ∀ {t α : ℝ}, 0 < t → Real.log t ≤ α * Real.log (x : ℝ) → t ≤ (x : ℝ) ^ α := by
    intro t α ht hl
    apply (Real.log_le_log_iff ht (Real.rpow_pos_of_pos hx0 α)).mp
    rwa [Real.log_rpow hx0]
  refine ⟨hx, hd, hq, hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply lower hd0
    have h := (le_div_iff₀ hlogx).mp h1
    linarith
  · apply upper hd0
    have h := (div_le_iff₀ hlogx).mp h2
    linarith
  · apply lower (mul_pos hd0 hq0)
    have h : (500001 / 1000000 : ℝ) * Real.log (x : ℝ) ≤ Real.log ↑(D * Q) :=
      (le_div_iff₀ hlogx).mp h3
    rw [Nat.cast_mul] at h
    linarith
  · apply upper (mul_pos hd0 hq0)
    have h : Real.log ↑(D * Q) ≤ (547 / 1000 : ℝ) * Real.log (x : ℝ) :=
      (div_le_iff₀ hlogx).mp h4
    rw [Nat.cast_mul] at h
    linarith
  · apply lower (mul_pos hu0 (Real.sqrt_pos_of_pos hd0))
    rw [Real.log_mul hu0.ne' (Real.sqrt_pos_of_pos hd0).ne', Real.log_sqrt hd0.le]
    have h : (1 / 2 - (Real.log (D : ℝ) / Real.log (x : ℝ)) / 2 - 2 / 100000) * Real.log (x : ℝ) ≤
        Real.log (U : ℝ) := (le_div_iff₀ hlogx).mp h5
    have heq : (1 / 2 - (Real.log (D : ℝ) / Real.log (x : ℝ)) / 2 - 2 / 100000) * Real.log (x : ℝ) =
        (0.49998 : ℝ) * Real.log (x : ℝ) - Real.log (D : ℝ) / 2 := by
      calc (1 / 2 - (Real.log (D : ℝ) / Real.log (x : ℝ)) / 2 - 2 / 100000) * Real.log (x : ℝ)
          = (0.49998 : ℝ) * Real.log (x : ℝ) -
              (Real.log (D : ℝ) / Real.log (x : ℝ) * Real.log (x : ℝ)) / 2 := by ring
        _ = (0.49998 : ℝ) * Real.log (x : ℝ) - Real.log (D : ℝ) / 2 := by
              rw [div_mul_cancel₀ _ hlogx.ne']
    linarith
  · apply upper hu0
    have h := (div_le_iff₀ hlogx).mp h6
    linarith

end Tri

end
