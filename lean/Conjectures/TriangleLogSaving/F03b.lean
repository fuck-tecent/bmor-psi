import Mathlib

open Finset MeasureTheory

private lemma oneSide {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : ℝ) (hh : 0 < h) (hs : ∀ i j, i ≠ j → h ≤ |f i - f j|)
    (a : ℝ) (ha : 0 ≤ a) (hmin : ∀ i ∈ s, a ≤ f i) :
    (∑ i ∈ s, 1 / (1+f i)^2) ≤ 1/(1+a)^2 + 1/(h*(1+a)) := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases ht : s.Nonempty
    · obtain ⟨k,hk,hm⟩ := s.exists_min_image f ht
      have hn (j) (hj : j ∈ s.erase k) : a+h ≤ f j := by
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hv := hs j k hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hm j hj'))] at hv
        linarith [hmin k hk]
      have hp : 0 < 1+a := by positivity
      rw [← add_sum_erase _ _ hk]
      apply add_le_add
      · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le
          (by linarith [hmin k hk]) _)
      · apply (ih _ (erase_ssubset hk) (a+h) (by positivity) hn).trans
        have hdiff : 1/(h*(1+a)) - 1/(h*(1+(a+h))) =
            1/((1+a)*(1+(a+h))) := by field_simp; ring
        rw [← le_sub_iff_add_le, hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, sum_empty]
      positivity

private lemma manyPoints {m : ℕ} (R N C : ℝ) (Y ω : Fin m → ℝ) (x : ℝ)
    (hr : 0 < R) (hn : 0 < N) (hc : 0 ≤ C)
    (hs : ∀ i j, i ≠ j → 1 / (4 * R ^ 2) ≤ |Y i - Y j|)
    (hw : ∀ i, ω i ≤ C / R^2) :
    (∑ j, ω j / (1 + N * |Y j - x|) ^ 2) ≤ 2*C*(1+4*R^2/N)/R^2 := by
  let f := fun i => N*(Y i-x)
  let h := N / (4*R^2)
  have hh : 0 < h := by unfold h; positivity
  have sep (i j) (hne : i ≠ j) : h ≤ |f i-f j| := by
    unfold f h
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hn]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hs i j hne) hn.le
  let s := univ.filter (fun i => 0 ≤ f i)
  let t := univ.filter (fun i => ¬0 ≤ f i)
  have h₁ := oneSide s f h hh sep 0 le_rfl (fun _ hi => (mem_filter.mp hi).2)
  have h₂ := oneSide t (fun i => -f i) h hh
    (fun i j hj => by rw [neg_sub_neg]; exact sep j i (Ne.symm hj)) 0 le_rfl
    (fun _ hi => neg_nonneg.mpr (lt_of_not_ge (mem_filter.mp hi).2).le)
  have hu : (∑ i, 1/(1+|f i|)^2) ≤ 2*(1+4*R^2/N) := by
    rw [← sum_filter_add_sum_filter_not _ (fun i => 0 ≤ f i)]
    apply le_trans _ ((add_le_add h₁ h₂).trans ?_)
    · exact le_of_eq (congrArg₂ (· + ·)
        (sum_congr rfl fun i hi => by rw [abs_of_nonneg (mem_filter.mp hi).2])
        (sum_congr rfl fun i hi => by rw [abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)]))
    · unfold h
      exact le_of_eq (by field_simp; ring)
  calc
    _ ≤ (C/R^2) * ∑ i, 1/(1+|f i|)^2 := by
      rw [mul_sum]
      refine sum_le_sum (fun i _ => ?_)
      unfold f
      rw [abs_mul, abs_of_pos hn, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hw i) (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C/R^2)).trans_eq (by ring)

private lemma massBound (N a b y : ℝ) (hn : 0 < N) (hab : a ≤ b) :
    (∫ x in a..b, 1/(1 + N*|y-x|)^2) ≤ 4 / N := by
  let g := fun x => 1 / (1+(N*(x-y))^2)
  have hg : Continuous g := by unfold g; fun_prop (disch := intro x; positivity)
  have hf : Continuous (fun x => 1/(1 + N*|y-x|)^2) := by fun_prop (disch := intro x; positivity)
  have he (x : ℝ) : HasDerivAt (fun u => Real.arctan (N*(u-y))/N) (g x) x := by
    have h := ((((hasDerivAt_id' x).sub_const y).const_mul N).arctan).div_const N
    rwa [mul_one, mul_div_cancel_right₀ _ hn.ne'] at h
  apply (intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) (fun x _ => by
      apply one_div_le_one_div_of_le (by positivity)
      rw [abs_sub_comm, show (N*(x-y))^2 = (N*|x-y|)^2 by rw [mul_pow, mul_pow, sq_abs]]
      nlinarith [show 0 ≤ N * |x-y| by positivity])).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    (hg.intervalIntegrable _ _), ← sub_div]
  exact div_le_div_of_nonneg_right (by
    linarith [Real.arctan_lt_pi_div_two (N*(b-y)),
      Real.neg_pi_div_two_lt_arctan (N*(a-y)), Real.pi_lt_four]) hn.le

theorem Conjectures.TriangleLogSaving.F03b : (∀ (R N CΦ Cω a Ilen : ℝ) (m : ℕ) (Y ω : Fin m → ℝ) (Φhat : ℝ → ℂ),
  2 ≤ R → 0 < N → 0 ≤ CΦ → 0 ≤ Cω → 0 ≤ Ilen →
  (∀ i j : Fin m, i ≠ j → 1 / (4 * R ^ 2) ≤ |Y i - Y j|) →
  (∀ i : Fin m, 0 ≤ ω i ∧ ω i ≤ Cω / R ^ 2) →
  (∀ u : ℝ, ‖Φhat u‖ ≤ CΦ / (1 + |u|) ^ 2) →
  (∀ i j : Fin m,
    IntervalIntegrable
      (fun x : ℝ => ‖Φhat (N * (Y i - x)) * Φhat (N * (Y j - x))‖)
      MeasureTheory.volume a (a + Ilen)) →
  (∀ x : ℝ,
    (∑ j : Fin m, ω j / (1 + N * |Y j - x|) ^ 2)
      ≤ 4 * Cω * (1 + 4 * R ^ 2 / N) / R ^ 2) ∧
  (N ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
      ω i * ω j * ∫ x in a..(a + Ilen), ‖Φhat (N * (Y i - x)) * Φhat (N * (Y j - x))‖)
    ≤ 8 * CΦ ^ 2 * Cω * (N / R ^ 2 + 4) * (∑ i : Fin m, ω i)) := by
  intro R N P C a L m Y ω F hr hn hp hc hl hs hw hf hi
  have rp : 0 < R := by linarith
  let B := 2*C*(1+4*R^2/N)/R^2
  let g := fun (i : Fin m) (x : ℝ) => 1/(1+N*|Y i-x|)^2
  have hu (x : ℝ) : (∑ j, ω j / (1+N*|Y j-x|)^2) ≤ B :=
    manyPoints R N C Y ω x rp hn hc hs (fun i => (hw i).2)
  constructor
  · intro x
    exact (hu x).trans (by unfold B; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
                           gcongr; norm_num)
  let W := fun i j x => ω i * ω j * ‖F (N*(Y i-x)) * F (N*(Y j-x))‖
  have hW (i j) : IntervalIntegrable (W i j) volume a (a+L) :=
    (hi i j).const_mul _
  have hab : a ≤ a+L := by linarith
  have row (i) :
      (∑ j, ω i * ω j * ∫ x in a..(a+L), ‖F (N*(Y i-x))*F (N*(Y j-x))‖) ≤
        (P^2 * B * (4/N))*ω i := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun j _ => hW i j)]
    have hj : IntervalIntegrable (fun x => ∑ j, W i j x) volume a (a+L) := by
      rw [show (fun x => ∑ j, W i j x) = ∑ j, W i j by funext x; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum _ (fun j _ => hW i j)
    have hg : Continuous (g i) := by unfold g; fun_prop (disch := intro x; positivity)
    apply (intervalIntegral.integral_mono_on hab hj
      ((hg.intervalIntegrable _ _).const_mul (P^2*B*ω i)) (fun x _ => ?_)).trans
    · rw [intervalIntegral.integral_const_mul, mul_right_comm (P^2*B) (4/N) (ω i)]
      exact mul_le_mul_of_nonneg_left (massBound N a _ (Y i) hn hab)
        (mul_nonneg (by unfold B; positivity) (hw i).1)
    have hF (j) : ‖F (N*(Y j-x))‖ ≤ P/(1+N*|Y j-x|)^2 := by
      simpa only [abs_mul,abs_of_pos hn] using hf (N*(Y j-x))
    have hi' := (hw i).1
    change _ ≤ P^2*B*ω i*g i x
    rw [show P^2*B*ω i*g i x = (P^2*ω i*g i x)*B by ring]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu x) (by unfold g; positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    unfold W g
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (hF i) (hF j)
      (norm_nonneg _) (by positivity)) (mul_nonneg hi' (hw j).1)).trans
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => row i)) (sq_nonneg N)).trans
  rw [← Finset.mul_sum]
  unfold B
  exact le_of_eq (by field_simp; ring)
