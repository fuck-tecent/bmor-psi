import Mathlib

private theorem b49_sum (H : ℕ) (hp : 1 ≤ H) :
    (∑ h ∈ Finset.Icc 1 H, (1:ℝ)/(h:ℝ)^2) ≤ 2 - 1/(H:ℝ) := by
  induction H, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have step : (1:ℝ) / ((k:ℝ)+1)^2 ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
      field_simp
      nlinarith
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.cast_succ]
    linarith

theorem Conjectures.Goldbach.SynthB49KoksmaKusminLandauLogfreeQuadratureGate : (letI := Classical.propDecidable;
∀ (H N : ℕ) (S_abs : ℕ → ℝ) (Q_err V_g D_N C_ET lam Lam : ℝ),
  1 ≤ H → 1 ≤ N → 0 < V_g → 0 < C_ET → 0 < lam → lam ≤ Lam → Lam < 1 / (2 * (H : ℝ)) →
  (∀ h ∈ Finset.Icc 1 H, 0 ≤ S_abs h ∧ S_abs h ≤ 2 / ((h : ℝ) * lam)) →
  (D_N ≤ C_ET * ((1 : ℝ) / (H : ℝ) + ((1 : ℝ) / (N : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h))) →
  (|Q_err| ≤ V_g * D_N) →
  (|Q_err| ≤ C_ET * V_g * ((1 : ℝ) / (H : ℝ) + 4 / (lam * (N : ℝ)))) ∧
  ((1 / (3 * Lam) ≤ (H : ℝ)) → |Q_err| ≤ C_ET * V_g * (3 * Lam + 4 / (lam * (N : ℝ))))) := by
  intro H N S Q V D C l L hH hN hV hC hl hlL _ hS hD hQ
  have hHr : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H from hH)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hL := hl.trans_le hlL
  have hs : (∑ h ∈ Finset.Icc 1 H, 1 / (h:ℝ) * S h) ≤ 4 / l := by
    calc
      _ ≤ ∑ h ∈ Finset.Icc 1 H, 2 / l * (1 / (h:ℝ)^2) := by
        refine Finset.sum_le_sum fun h hh => ?_
        refine (mul_le_mul_of_nonneg_left (hS h hh).2 (by positivity : 0 ≤ 1 / (h:ℝ))).trans ?_
        have hpos : (0:ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
        exact le_of_eq (by field_simp)
      _ = 2 / l * (∑ h ∈ Finset.Icc 1 H, 1 / (h:ℝ)^2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 / l * 2 := mul_le_mul_of_nonneg_left
        ((b49_sum H hH).trans (sub_le_self _ (by positivity))) (by positivity)
      _ = 4 / l := by ring
  have main : |Q| ≤ C * V * (1 / (H:ℝ) + 4 / (l * (N:ℝ))) := by
    refine hQ.trans ((mul_le_mul_of_nonneg_left hD hV.le).trans ?_)
    rw [← mul_assoc, mul_comm V C]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (N:ℝ))).trans
      (le_of_eq (by field_simp))
  refine ⟨main, fun h => main.trans ?_⟩
  have hr : 1 / (H:ℝ) ≤ 3 * L := by
    rw [div_le_iff₀ hHr, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 3 * L)).mp h
  gcongr
