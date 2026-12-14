import Mathlib

theorem Conjectures.Goldbach.SynthB47DuffinSchaefferBakerMinorArcL2Survival : (letI := Classical.propDecidable;
∀ (Q : ℕ) (delta B M_tot M_maj M_min C0 mu X eta : ℝ),
  1 ≤ Q → 0 < delta → 0 < B → 0 < M_tot → 0 ≤ M_maj → 0 ≤ M_min →
  1 ≤ C0 → 2 ≤ mu → 1 < X → 0 < eta → eta < 1 / (mu + 1) →
  (M_tot = M_maj + M_min) →
  (M_maj ≤ (Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta))) * B ^ 2) →
  (2 * delta * (Q : ℝ) ^ 2 * B ^ 2 ≤ M_tot / 2) →
  (C0 < X ^ (1 - (mu + 1) * eta)) →
  (M_tot / 2 ≤ M_min) ∧ (X ^ (eta - 1) < 1 / (C0 * (X ^ eta) ^ mu))) := by
  intro Q d B T A m C u X e hQ hd hB hT hA hm hC hu hX he heu hsum hmaj hbud hpow
  have bound : (∑ q ∈ Finset.Icc 1 Q, (q.totient:ℝ)*(2*d)) ≤ 2*d*(Q:ℝ)^2 := by
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, (Q:ℝ)*(2*d) := by
        apply Finset.sum_le_sum; intro q hq
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2) (by positivity)
      _ = _ := by simp [Nat.card_Icc]; ring
  refine ⟨by linarith only [hmaj, mul_le_mul_of_nonneg_right bound (sq_nonneg B),hbud,hsum], ?_⟩
  have hx : 0 < X := by linarith
  apply (lt_div_iff₀ (by positivity : 0 < C*(X^e)^u)).2
  rw [← Real.rpow_mul hx.le]
  have h := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hx (e-1+e*u))
  rw [← Real.rpow_add hx,show 1-(u+1)*e+(e-1+e*u)=0 by ring, Real.rpow_zero] at h
  rw [Real.rpow_add hx] at h
  linarith only [h]
