import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

private lemma log_sub_le_scaled {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Real.log a - Real.log b ≤ |a - b| / r := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  calc
    _ = Real.log (a / b) := (Real.log_div ha'.ne' hb'.ne').symm
    _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    _ = (a-b) / b := by rw [sub_div,div_self hb'.ne']
    _ ≤ |a-b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb'.le
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hr hb

private lemma log_abs_sub_le_scaled {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / r := by
  apply abs_sub_le_iff.mpr
  exact ⟨log_sub_le_scaled hr ha hb, by rw [abs_sub_comm]; exact log_sub_le_scaled hr hb ha⟩

lemma log_nrm_eq_sum {x : 𝓞 K} (hx : x ≠ 0) :
    Real.log (nrm x) = ∑ v, (v.mult : ℝ) * Real.log ‖emb x v‖ := by
  rw [←prod_norm_emb,Real.log_prod (fun v _ =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (emb_ne_zero hx v)))]
  simp only [Real.log_pow]

lemma log_nrm_sub_of_norm_emb {x y : 𝓞 K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖emb x v‖) (hy : ∀ v, r ≤ ‖emb y v‖) :
    |Real.log (nrm x) - Real.log (nrm y)| ≤ (deg K : ℝ) * ‖emb (x-y)‖ / r := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hn {z : 𝓞 K} (hz : ∀ v, r ≤ ‖emb z v‖) : z ≠ 0 := by
    rintro rfl
    have := hr.trans_le (hz v₀)
    simp at this
  rw [log_nrm_eq_sum (hn hx),log_nrm_eq_sum (hn hy),←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * (‖emb (x-y)‖ / r) := by
      apply Finset.sum_le_sum
      intro v _
      rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg v.mult : (0:ℝ) ≤ v.mult)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (log_abs_sub_le_scaled hr (hx v) (hy v)).trans
      apply div_le_div_of_nonneg_right _ hr.le
      apply (abs_norm_sub_norm_le _ _).trans
      rw [emb_sub]
      exact norm_le_pi_norm (emb x - emb y) v
    _ = _ := by
      rw [←Finset.sum_mul,←Nat.cast_sum,InfinitePlace.sum_mult_eq,deg_eq,mul_div_assoc]

lemma log_nrm_box_sub {x y : 𝓞 K} {c : ℤ} {X : ℕ}
    (hc : geoConst K + 1 ≤ |(c:ℝ)|) (hX : 0 < X)
    (hx : x ∈ box K c X) (hy : y ∈ box K c X) :
    |Real.log (nrm x) - Real.log (nrm y)| ≤ (deg K : ℝ) * geoConst K * ht (x-y) / X := by
  have hlow {z : 𝓞 K} (hz : z ∈ box K c X) (v : InfinitePlace K) : (X : ℝ) ≤ ‖emb z v‖ :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ |(c:ℝ)| - geoConst K)).trans
      (norm_emb_box_bounds hz v).1
  apply (log_nrm_sub_of_norm_emb (Nat.cast_pos.mpr hX) (hlow hx) (hlow hy)).trans
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_emb_le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end CMGold
end
