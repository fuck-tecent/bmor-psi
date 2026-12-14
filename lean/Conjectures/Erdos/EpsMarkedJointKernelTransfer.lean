import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Erdos.EpsMarkedJointKernelTransfer : (by
  classical
  exact ∀ (I : Finset ℕ) (S : Finset (ℕ × ℕ)) (j : ℕ → ℕ × ℕ)
    (D Z : ℕ → ℤ) (w : ℕ × ℕ → ℝ) (μ : MeasureTheory.Measure ℤ),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (L R d E P A B V g : ℝ) (K : ℤ → ℂ) (W G : ℤ → ℝ),
    0 ≤ L → 1 ≤ R → 0 ≤ d → d ≤ R → 0 ≤ E → 0 ≤ P →
    0 ≤ A → 0 ≤ B → 0 ≤ V → 0 ≤ g →
    (∀ q ∈ S, 0 ≤ w q) → Finset.sum S w ≤ 1 →
    (∀ i : ℤ, 0 ≤ W i ∧ W i ≤ 1/R) → Summable W → (∑' i : ℤ, W i) ≤ V →
    (∀ i : ℤ, ‖K i‖ ≤ A/R) →
    (∀ i e : ℤ, |(e : ℝ)| ≤ R →
      ‖K (i+e) - K i‖ ≤ B * (|(e : ℝ)| / R) * W i) →
    (∀ i : ℤ, μ.real {i} ≤ P) →
    (∀ t : ℤ, ‖MeasureTheory.integral μ (fun k : ℤ => K (k-t)) - (G t : ℂ)‖ ≤ g) →
    (∀ (F : ℕ × ℕ → ℤ → ℂ) (Q : ℝ), 0 ≤ Q →
      (∀ q ∈ S, ∀ k, ‖F q k‖ ≤ Q) →
      ‖Finset.sum I (fun n => Finset.sum S (fun q =>
        if j n = q then F q (Z n) else 0)) -
        (L : ℂ) * Finset.sum S (fun q =>
          (w q : ℂ) * MeasureTheory.integral μ (F q))‖ ≤ Q * E) →
    (∀ n ∈ I, j n ∈ S → |((D n - Z n : ℤ) : ℝ)| ≤ d) →
    ∀ t : ℕ × ℕ → ℤ,
      ‖Finset.sum I (fun n => if j n ∈ S then K (D n - t (j n)) else 0) -
        (L : ℂ) * Finset.sum S (fun q => (w q : ℂ) * (G (t q) : ℂ))‖ ≤
        L*g + (A/R)*E + B*(d/R)*(L*P*V + E/R)) := by
  intro I S j D Z w μ hμ L R d E P A B V g K W G
    hL hR hd hde hE hP hA hB hV hg hw_nonneg hw_sum
    hW hWsum hWV hK hKlip hμ_atom hG hTest hDZ t
  have hR_pos : 0 < R := by linarith
  let T1 : ℂ := ∑ n ∈ I, if j n ∈ S then K (D n - t (j n)) else 0
  let T2 : ℂ := ∑ n ∈ I, ∑ q ∈ S, if j n = q then K (Z n - t q) else 0
  let T3 : ℂ := (L : ℂ) * ∑ q ∈ S, (w q : ℂ) * MeasureTheory.integral μ (fun k => K (k - t q))
  let T4 : ℂ := (L : ℂ) * ∑ q ∈ S, (w q : ℂ) * (G (t q) : ℂ)
  have hT2_eq : T2 = ∑ n ∈ I, if j n ∈ S then K (Z n - t (j n)) else 0 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_ite_eq]
  have hT3T4 : ‖T3 - T4‖ ≤ L * g := by
    have hdiff : T3 - T4 = (L : ℂ) * ∑ q ∈ S, (w q : ℂ) *
        (MeasureTheory.integral μ (fun k => K (k - t q)) - (G (t q) : ℂ)) := by
      simp only [T3, T4, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
    calc L * ‖∑ q ∈ S, (w q : ℂ) * (MeasureTheory.integral μ (fun k => K (k - t q)) - (G (t q) : ℂ))‖
      _ ≤ L * ∑ q ∈ S, ‖(w q : ℂ) * (MeasureTheory.integral μ (fun k => K (k - t q)) - (G (t q) : ℂ))‖ := by
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hL
      _ ≤ L * ∑ q ∈ S, w q * g := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) hL
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg q hq)]
          exact mul_le_mul_of_nonneg_left (hG (t q)) (hw_nonneg q hq)
      _ = L * ((∑ q ∈ S, w q) * g) := by rw [← Finset.sum_mul]
      _ ≤ L * (1 * g) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_sum hg) hL
      _ = L * g := by rw [one_mul]
  have hT2T3 : ‖T2 - T3‖ ≤ (A / R) * E :=
    hTest (fun q k => K (k - t q)) (A / R) (div_nonneg hA hR_pos.le) (fun q _ k => hK _)
  let SW : ℝ := ∑ n ∈ I, if j n ∈ S then W (Z n - t (j n)) else 0
  have hSW_bound : SW ≤ L * P * V + E / R := by
    have htestW := hTest (fun q k => (W (k - t q) : ℂ)) (1 / R) (one_div_nonneg.mpr hR_pos.le)
      (fun q _ k => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW _).1]
        exact (hW _).2)
    have hre_lhs : (Finset.sum I (fun n => Finset.sum S (fun q =>
        if j n = q then (W (Z n - t q) : ℂ) else 0)) -
        (L : ℂ) * Finset.sum S (fun q => (w q : ℂ) *
          MeasureTheory.integral μ (fun k : ℤ => (W (k - t q) : ℂ)))).re =
        SW - L * ∑ q ∈ S, w q * MeasureTheory.integral μ (fun k : ℤ => W (k - t q)) := by
      have h1 : (Finset.sum I (fun n => Finset.sum S (fun q =>
          if j n = q then (W (Z n - t q) : ℂ) else 0))) = (SW : ℂ) := by
        simp only [SW, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
      have h2 : (L : ℂ) * Finset.sum S (fun q => (w q : ℂ) *
          MeasureTheory.integral μ (fun k : ℤ => (W (k - t q) : ℂ))) =
          ((L * ∑ q ∈ S, w q * MeasureTheory.integral μ (fun k : ℤ => W (k - t q)) : ℝ) : ℂ) := by
        simp only [integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [h1, h2, ← Complex.ofReal_sub, Complex.ofReal_re]
    have hSW_re := hre_lhs ▸ (Complex.re_le_norm _).trans htestW
    have hint_le : ∀ q : ℕ × ℕ, MeasureTheory.integral μ (fun k : ℤ => W (k - t q)) ≤ P * V := by
      intro q
      have hint : MeasureTheory.Integrable (fun k : ℤ => W (k - t q)) μ := by
        refine MeasureTheory.Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) (1 / R) ?_
        exact Filter.Eventually.of_forall fun k => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW _).1]
          exact (hW _).2
      rw [MeasureTheory.integral_countable hint]
      have hW_shift : Summable (fun k : ℤ => W (k - t q)) :=
        (Equiv.subRight (t q)).summable_iff.mpr hWsum
      have h_rhs_sum : Summable (fun k : ℤ => P * W (k - t q)) := hW_shift.mul_left P
      have h_lhs_sum : Summable (fun k : ℤ => μ.real {k} * W (k - t q)) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg MeasureTheory.measureReal_nonneg (hW _).1)
          (fun k => mul_le_mul_of_nonneg_right (hμ_atom k) (hW _).1) h_rhs_sum
      have h_tsum_le := h_lhs_sum.tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_right (hμ_atom k) (hW _).1) h_rhs_sum
      simp only [smul_eq_mul]
      calc ∑' k : ℤ, μ.real {k} * W (k - t q)
        _ ≤ ∑' k : ℤ, P * W (k - t q) := h_tsum_le
        _ = P * ∑' k : ℤ, W (k - t q) := tsum_mul_left
        _ = P * ∑' k : ℤ, W k := by
            have htsum_eq : (∑' k : ℤ, W (k - t q)) = ∑' k : ℤ, W k :=
              (Equiv.subRight (t q)).tsum_eq W
            rw [htsum_eq]
        _ ≤ P * V := mul_le_mul_of_nonneg_left hWV hP
    have hsum_int : L * ∑ q ∈ S, w q * MeasureTheory.integral μ (fun k : ℤ => W (k - t q)) ≤ L * (P * V) := by
      refine mul_le_mul_of_nonneg_left ?_ hL
      calc ∑ q ∈ S, w q * MeasureTheory.integral μ (fun k : ℤ => W (k - t q))
        _ ≤ ∑ q ∈ S, w q * (P * V) := Finset.sum_le_sum fun q hq =>
            mul_le_mul_of_nonneg_left (hint_le q) (hw_nonneg q hq)
        _ = (∑ q ∈ S, w q) * (P * V) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (P * V) := mul_le_mul_of_nonneg_right hw_sum (mul_nonneg hP hV)
        _ = P * V := one_mul _
    linarith [show (1 / R) * E = E / R by ring]
  have hT1T2 : ‖T1 - T2‖ ≤ B * (d / R) * (L * P * V + E / R) := by
    rw [hT2_eq]
    have hdiff : T1 - ∑ n ∈ I, (if j n ∈ S then K (Z n - t (j n)) else 0) =
        ∑ n ∈ I, if j n ∈ S then K (D n - t (j n)) - K (Z n - t (j n)) else 0 := by
      simp only [T1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hdiff]
    calc ‖∑ n ∈ I, if j n ∈ S then K (D n - t (j n)) - K (Z n - t (j n)) else 0‖
      _ ≤ ∑ n ∈ I, ‖if j n ∈ S then K (D n - t (j n)) - K (Z n - t (j n)) else 0‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ I, (B * (d / R)) * (if j n ∈ S then W (Z n - t (j n)) else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          split_ifs with hjn
          · have hdz := hDZ n hn hjn
            have hlip := hKlip (Z n - t (j n)) (D n - Z n) (hdz.trans hde)
            have heq_arg : (Z n - t (j n)) + (D n - Z n) = D n - t (j n) := by ring
            rw [heq_arg] at hlip
            have hbd : B * (|((D n - Z n : ℤ) : ℝ)| / R) * W (Z n - t (j n)) ≤
                B * (d / R) * W (Z n - t (j n)) := by
              refine mul_le_mul_of_nonneg_right ?_ (hW _).1
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdz hR_pos.le) hB
            exact hlip.trans hbd
          · simp
      _ = (B * (d / R)) * SW := by rw [← Finset.mul_sum]
      _ ≤ (B * (d / R)) * (L * P * V + E / R) := by
          refine mul_le_mul_of_nonneg_left hSW_bound ?_
          exact mul_nonneg hB (div_nonneg hd hR_pos.le)
  have htri : ‖T1 - T4‖ ≤ ‖T1 - T2‖ + ‖T2 - T3‖ + ‖T3 - T4‖ := by
    have hsplit : T1 - T4 = (T1 - T2) + (T2 - T3) + (T3 - T4) := by ring
    rw [hsplit]
    linarith [norm_add_le (T1 - T2) (T2 - T3), norm_add_le (T1 - T2 + (T2 - T3)) (T3 - T4)]
  change ‖T1 - T4‖ ≤ L * g + (A / R) * E + B * (d / R) * (L * P * V + E / R)
  linarith
