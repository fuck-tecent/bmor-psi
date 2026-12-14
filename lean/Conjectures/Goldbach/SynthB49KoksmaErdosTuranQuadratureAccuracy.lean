import Mathlib

theorem Conjectures.Goldbach.SynthB49KoksmaErdosTuranQuadratureAccuracy : (letI := Classical.propDecidable;
∀ (H N : ℕ) (Q_err V_g D_N C_ET B eps : ℝ),
  1 ≤ H → 1 ≤ N → 0 < V_g → 0 ≤ D_N → 0 < C_ET → 0 < B → 0 < eps →
  (|Q_err| ≤ V_g * D_N) →
  (D_N ≤ C_ET * ((1 : ℝ) / (H : ℝ) + B * (1 + Real.log (H : ℝ)) / (N : ℝ))) →
  (|Q_err| ≤ C_ET * V_g * ((1 : ℝ) / (H : ℝ) + B * (1 + Real.log (H : ℝ)) / (N : ℝ))) ∧
  ((2 * C_ET * V_g / eps ≤ (H : ℝ) ∧ 2 * C_ET * V_g * B * (1 + Real.log (H : ℝ)) / eps ≤ (N : ℝ)) →
    |Q_err| ≤ eps)) := by
  intro H N Q V D C B e hH hN hV hD hC hB he hQ hd
  have h := hQ.trans (mul_le_mul_of_nonneg_left hd hV.le)
  have hbound : |Q| ≤ C*V*(1/(H:ℝ)+B*(1+Real.log H)/(N:ℝ)) := by linarith only [h]
  refine ⟨hbound, ?_⟩
  rintro ⟨h1,h2⟩
  have hH' : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha : C*V/(H:ℝ) ≤ e/2 := (div_le_iff₀ hH').2 (by linarith only [(div_le_iff₀ he).1 h1])
  have hb : C*V*B*(1+Real.log H)/(N:ℝ) ≤ e/2 := (div_le_iff₀ hN').2 (by linarith only [(div_le_iff₀ he).1 h2])
  calc
    _ ≤ _ := hbound
    _ = C*V/(H:ℝ) + C*V*B*(1+Real.log H)/(N:ℝ) := by ring
    _ ≤ e := by linarith
