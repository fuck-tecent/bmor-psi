import Mathlib

theorem Conjectures.Goldbach.SynthB48BombieriLargeSieveLargeValuesCeiling : (letI := Classical.propDecidable;
∀ (Q N : ℕ) (S_sq : ℕ → ℝ) (R_cnt : ℕ → ℕ) (E2 V : ℝ),
  1 ≤ Q → 1 ≤ N → 0 ≤ E2 → 0 < V →
  (∀ q ∈ Finset.Icc 1 Q, 0 ≤ S_sq q) →
  (∀ q ∈ Finset.Icc 1 Q, (R_cnt q : ℝ) * V ^ 2 ≤ S_sq q) →
  (Finset.sum (Finset.Icc 1 Q) (fun q => ((q : ℝ) / (Nat.totient q : ℝ)) * S_sq q) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * E2) →
  (Finset.sum (Finset.Icc 1 Q) (fun q => S_sq q) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * E2) ∧
  ((Finset.sum (Finset.Icc 1 Q) (fun q => (R_cnt q : ℝ))) ≤ (((N : ℝ) + (Q : ℝ) ^ 2) * E2) / V ^ 2) ∧
  (((Q : ℝ) ^ 2 ≤ (N : ℝ)) →
    (Finset.sum (Finset.Icc 1 Q) (fun q => S_sq q) ≤ 2 * (N : ℝ) * E2) ∧
    ((Finset.sum (Finset.Icc 1 Q) (fun q => (R_cnt q : ℝ))) ≤ (2 * (N : ℝ) * E2) / V ^ 2))) := by
  intro Q N S R E V hQ hN hE hV hS hR hsum
  have h := le_trans (b := ∑ q ∈ Finset.Icc 1 Q, ((q:ℝ) / (Nat.totient q:ℝ))*S q) (a := ∑ q ∈ Finset.Icc 1 Q, S q) (by
    apply Finset.sum_le_sum
    intro q hq
    have hq' : 0 < q := (Finset.mem_Icc.mp hq).1
    have ht : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'
    have hle : (1:ℝ) ≤ q / (Nat.totient q:ℝ) := (one_le_div ht).2 (by exact_mod_cast Nat.totient_le q)
    simpa using mul_le_mul_of_nonneg_right hle (hS q hq)) hsum
  have hr := Finset.sum_le_sum hR
  rw [← Finset.sum_mul] at hr
  refine ⟨h, (le_div_iff₀ (sq_pos_of_pos hV)).2 (hr.trans h), ?_⟩
  intro hqn
  have h' := h.trans (show ((N:ℝ)+(Q:ℝ)^2)*E ≤ 2*(N:ℝ)*E by nlinarith [mul_nonneg (sub_nonneg.mpr hqn) hE])
  exact ⟨h', (le_div_iff₀ (sq_pos_of_pos hV)).2 (hr.trans h')⟩
