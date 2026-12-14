import Mathlib

theorem Conjectures.Goldbach.ExploreChenP2VsSwitchedP3PositiveDensityCriterion : (letI := Classical.propDecidable;
∀ (N : ℕ) (c_low I_sw C_BT : ℝ),
  16 ≤ N → 2 ∣ N → 0 < c_low → 0 < I_sw → 0 < C_BT →
  C_BT < 2 * c_low / I_sw →
  let A_sf : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧ Squarefree (N - p));
  c_low * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ (A_sf.card : ℝ) →
  ((A_sf.filter (fun p : ℕ => 3 ≤ (N - p).primeFactors.card)).card : ℝ) ≤
    ((1 : ℝ) / 2) * C_BT * I_sw * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) →
  (c_low - ((1 : ℝ) / 2) * C_BT * I_sw) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
    ((A_sf.filter (fun p : ℕ => (N - p).primeFactors.card ≤ 2)).card : ℝ) ∧
  0 < (c_low - ((1 : ℝ) / 2) * C_BT * I_sw) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  intro N c_low I_sw C_BT hN h2N hc hI hC hCB A_sf hlow hp3
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoef : 0 < c_low - (1 / 2) * C_BT * I_sw := by
    have h := (lt_div_iff₀ hI).mp hCB
    linarith
  have hL2 : 0 < Real.log (N : ℝ) ^ 2 := pow_pos hlog 2
  letI : (a : Prop) → Decidable a := Classical.propDecidable
  have hsplit := Finset.card_filter_add_card_filter_not (s := A_sf)
    (fun p : ℕ => (N - p).primeFactors.card ≤ 2)
  rw [Finset.filter_congr (p := fun p : ℕ => ¬ (N - p).primeFactors.card ≤ 2)
    (q := fun p : ℕ => 3 ≤ (N - p).primeFactors.card)
    (fun p _ => not_le)] at hsplit
  have hsplit' : ((A_sf.filter (fun p : ℕ => (N - p).primeFactors.card ≤ 2)).card : ℝ) +
      ((A_sf.filter (fun p : ℕ => 3 ≤ (N - p).primeFactors.card)).card : ℝ) =
      (A_sf.card : ℝ) := by exact_mod_cast hsplit
  constructor
  · have e : (c_low - (1 / 2) * C_BT * I_sw) * (N : ℝ) / Real.log (N : ℝ) ^ 2 =
        c_low * (N : ℝ) / Real.log (N : ℝ) ^ 2 -
          (1 / 2) * C_BT * I_sw * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by ring
    rw [e]
    linarith
  · exact div_pos (mul_pos hcoef hN0) hL2
