import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.EntropyOverlap

open Finset Real
open scoped BigOperators Pointwise
namespace ShortIntervalExceptions.Spectrum
noncomputable section

private def rel (p q : ℝ) := p*(Real.log p-Real.log q)

/-- Finite log-sum inequality with zero mass allowed in both arguments. -/
private lemma log_sum (F : Finset ℤ) (w p q : ℤ → ℝ)
    (hw : ∀ i ∈ F, 0 < w i) (hp : ∀ i ∈ F, 0 ≤ p i) (hq : ∀ i ∈ F, 0 ≤ q i)
    (hac : ∀ i ∈ F, 0 < p i → 0 < q i) :
    rel (∑ i ∈ F, w i*p i) (∑ i ∈ F, w i*q i) ≤ ∑ i ∈ F, w i*rel (p i) (q i) := by
  let P := ∑ i ∈ F, w i*p i
  let Q := ∑ i ∈ F, w i*q i
  have hpn := fun i hi => mul_nonneg (hw i hi).le (hp i hi)
  have hqn := fun i hi => mul_nonneg (hw i hi).le (hq i hi)
  change rel P Q ≤ _
  by_cases hex : ∃ i ∈ F, 0 < p i
  · obtain ⟨i,hi,hip⟩ := hex
    have hP : 0 < P := (mul_pos (hw i hi) hip).trans_le (single_le_sum hpn hi)
    have hQ : 0 < Q := (mul_pos (hw i hi) (hac i hi hip)).trans_le (single_le_sum hqn hi)
    have h (j) (hj : j ∈ F) :
        p j*(Real.log P-Real.log Q)-rel (p j) (q j) ≤ q j*(P/Q)-p j := by
      by_cases hjp : p j=0
      · simp [hjp,rel,mul_nonneg (hq j hj) (div_nonneg hP.le hQ.le)]
      have pp := lt_of_le_of_ne (hp j hj) (Ne.symm hjp)
      have qq := hac j hj pp
      have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos qq hP) (mul_pos pp hQ))
      rw [Real.log_div (by positivity) (by positivity),Real.log_mul qq.ne' hP.ne',
        Real.log_mul pp.ne' hQ.ne'] at hh
      have hh' := mul_le_mul_of_nonneg_left hh pp.le
      have he : p j*(q j*P/(p j*Q)-1) = q j*(P/Q)-p j := by field_simp
      rw [he] at hh'
      dsimp only [rel]
      linarith
    have hh := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj) (hw j hj).le)
    simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at hh
    change P*Real.log P-P*Real.log Q - _ ≤ Q*(P/Q)-P at hh
    rw [show Q*(P/Q)=P by field_simp] at hh
    change P*(Real.log P-Real.log Q) ≤ ∑ x ∈ F,w x*rel (p x) (q x)
    linarith only [hh]
  · push Not at hex
    have hz i (hi : i ∈ F) := le_antisymm (hex i hi) (hp i hi)
    have hP : P=0 := sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero])
    simp [hP,rel,sum_eq_zero (s := F) (f := fun i => w i*(p i*(Real.log (p i)-Real.log (q i))))
      (fun i hi => by simp [hz i hi])]

private lemma weighted_conv (X Y : Law) (f : ℤ → ℝ) :
    ∑ z ∈ atoms (X*Y), wt (X*Y) z*f z =
    ∑ a ∈ atoms X, wt X a*(∑ t ∈ atoms Y, wt Y t*f (a+t)) := by
  let W := atoms X+atoms Y
  calc
    _ = ∑ z ∈ W, wt (X*Y) z*f z :=
      sum_subset (atoms_mul_subset X Y) (fun z _ hz => by rw [atom_zero _ hz,zero_mul])
    _ = ∑ a ∈ atoms X, wt X a*(∑ z ∈ W, wt Y (z-a)*f z) := by
      simp_rw [conv_weight,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun a ha => congrArg (wt X a * ·) (by
      have hh := shift_sum _ (atoms Y) ha (fun t => wt Y t*f (a+t)) (fun t ht => by simp [atom_zero Y ht])
      simpa only [add_sub_cancel] using hh)

private lemma gain (X Y : Law) (hX : total X=1) :
    entropy (X*Y)-entropy Y =
      ∑ a ∈ atoms X, wt X a*(∑ t ∈ atoms Y, rel (wt Y t) (wt (X*Y) (a+t))) := by
  simp only [rel,mul_sub,sum_sub_distrib,← sum_mul]
  rw [← weighted_conv X Y (fun z => Real.log (wt (X*Y) z))]
  change _ = total X * (∑ a ∈ atoms Y, wt Y a*Real.log (wt Y a)) - _
  rw [hX]; dsimp only [entropy]; ring

/-- The entropy gained by an independent summand decreases after smoothing
by any additional independent law. All three distributions are on ℤ. -/
theorem diminishing (X Y W : Law) (hX : total X=1) (hW : total W=1) :
    entropy (X*(W*Y))-entropy (W*Y) ≤ entropy (X*Y)-entropy Y := by
  rw [gain X _ hX,gain X _ hX]
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let U := atoms W+atoms Y
  let f := fun t => rel (wt Y t) (wt (X*Y) (a+t))
  have habs (t) (ht : 0 < wt Y t) : 0 < wt (X*Y) (a+t) := by
    rw [conv_weight]
    have := single_le_sum (s := atoms X) (f := fun b => wt X b*wt Y (a+t-b))
      (fun _ _ => by positivity) ha
    simp only [add_sub_cancel_left] at this
    exact (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha))) ht).trans_le this
  have hpoint (z : ℤ) : rel (wt (W*Y) z) (wt (X*(W*Y)) (a+z)) ≤
      ∑ c ∈ atoms W, wt W c*f (z-c) := by
    rw [mul_left_comm X W Y,conv_weight W Y,conv_weight W (X*Y)]
    simp_rw [add_sub_assoc]
    exact log_sum _ _ _ _ (fun c hc => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc)))
      (fun _ _ => by positivity) (fun _ _ => by positivity) (fun c _ => habs (z-c))
  calc
    _ = ∑ z ∈ U, rel (wt (W*Y) z) (wt (X*(W*Y)) (a+z)) :=
      sum_subset (atoms_mul_subset W Y) fun z _ hz => by simp [atom_zero _ hz,rel]
    _ ≤ ∑ z ∈ U, ∑ c ∈ atoms W, wt W c*f (z-c) := sum_le_sum fun z _ => hpoint z
    _ = ∑ c ∈ atoms W, wt W c*(∑ t ∈ atoms Y, f t) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c hc
      rw [← mul_sum]
      exact congrArg (wt W c * ·) (shift_sum _ _ hc f (fun t ht => by simp [f,rel,atom_zero Y ht]))
    _ = _ := by rw [← sum_mul]; change total W*_ = _; rw [hW,one_mul]

/-- Estimate a long convolution with an extra independent factor using the
pure convolution growth and the cost of adding that factor once. -/
theorem mixed_power_growth (X U : Law) (hX : total X=1) (hU : total U=1) {n : ℕ} (hn : 1 ≤ n) :
    entropy (X^n*U) ≤ entropy (X*U)+(entropy (X^n)-entropy X) := by
  let W := X^(n-1)
  have hh := diminishing U X W hU (total_pow X hX _)
  have he : W*X=X^n := by dsimp only [W]; rw [← pow_succ]; congr 1; omega
  rw [he,mul_comm U (X^n),mul_comm U X] at hh
  linarith

end
end ShortIntervalExceptions.Spectrum
