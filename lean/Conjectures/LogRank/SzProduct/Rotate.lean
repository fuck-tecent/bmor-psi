import Conjectures.LogRank.SzProduct.TraceFirst
import Conjectures.LogRank.SzProduct.Polar

/- Normalization in the trace formulation of Song–Zhang, Lemma 3.5.
The same orthogonal change of coordinates acts on the rows of the first
moment and the first index of the second-moment array. -/
namespace SZC.Trace
open Matrix Finset
noncomputable section
variable {ι τ : Type} [Fintype ι] [Fintype τ]

private def mix (r : ℝ) (U : Matrix ι ι ℝ) (c : ι → τ → ℝ) (i : ι) (t : τ) : ℝ :=
  r * ∑ j, U i j * c j t

private def plane (a : τ → ι → ℝ) (c : ι → τ → ℝ) (x : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => moment₂ a (c i) x j

private lemma mix_rows (r : ℝ) (U : Matrix ι ι ℝ) (a : τ → ι → ℝ) (c : ι → τ → ℝ) :
    rows a (mix r U c) = r • (U * rows a c) := by
  ext i j
  simp only [rows, moment, mix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun t _ => by ring

private lemma mix_plane (r : ℝ) (U : Matrix ι ι ℝ) (a : τ → ι → ℝ)
    (c : ι → τ → ℝ) (x : ι) :
    plane a (mix r U c) x = r • (U * plane a c x) := by
  ext i j
  simp only [plane, moment₂, mix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun t _ => by ring

private lemma sum_plane (J : Matrix ι ι ℝ) (a : τ → ι → ℝ) (c : ι → τ → ℝ) :
    (∑ i, trace (moment₂ a (c i) * J * moment₂ a (c i))) =
      ∑ x, quad J (plane a c x) := by
  simp only [trace, quad, diag_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have eq : moment₂ a (c i) j x = moment₂ a (c i) x j :=
    congrArg (fun M : Matrix ι ι ℝ => M x j) (moment₂_symm a (c i))
  rw [eq]
  rfl

variable [DecidableEq ι]

private lemma gram_mix (r : ℝ) {U : Matrix ι ι ℝ} (hu : Uᵀ * U = 1)
    (B : Matrix ι ι ℝ) :
    (r • (U * B))ᵀ * (r • (U * B)) = (r ^ 2) • (Bᵀ * B) := by
  rw [transpose_smul, transpose_mul, smul_mul_assoc, Matrix.mul_smul,
    ← smul_assoc, smul_eq_mul, sq, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U B,
    hu, Matrix.one_mul]

private lemma hs_mix (r : ℝ) {U : Matrix ι ι ℝ} (hu : Uᵀ * U = 1)
    (B : Matrix ι ι ℝ) :
    hs (r • (U * B)) = r^2 * hs B := by
  rw [hs, gram_mix r hu, trace_smul, smul_eq_mul, hs]

private lemma quad_mix (r : ℝ) {U : Matrix ι ι ℝ} (hu : Uᵀ * U = 1)
    (T B : Matrix ι ι ℝ) :
    quad T (r • (U * B)) = r^2 * quad T B := by
  rw [quad_eq, gram_mix r hu, Matrix.mul_smul, trace_smul, smul_eq_mul, quad_eq]

private lemma scale_small {x z : ℝ} (hz : 0 < z) (h : 10^5 * x < z^2) :
    z⁻¹ ^ 2 * x < 1 / 100000 := by
  rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hz)]
  linarith only [h]

/-- Failure of the simultaneous trace estimate supplies coefficients whose
first moment is positive semidefinite with unit trace, and whose three
costs are separately small. -/
theorem normalize {n k d : ℝ} (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    {T J : Matrix ι ι ℝ} (ht : T.PosSemidef) (hj : J.PosSemidef)
    {a : τ → ι → ℝ} (h : ¬ lists n k d T J a) :
    ∃ c : ι → τ → ℝ, (rows a c).PosSemidef ∧ trace (rows a c) = 1 ∧
      4*n/k * hs (rows a c) < 1/100000 ∧ quad T (rows a c) < 1/100000 ∧
      d * (∑ i, trace (moment₂ a (c i) * J * moment₂ a (c i))) < 1/100000 := by
  obtain ⟨c,hc⟩ := not_forall.mp h
  change ¬ traceEstimate n k d T J (rows a c) (fun i => moment₂ a (c i)) at hc
  unfold traceEstimate at hc
  replace hc := lt_of_not_ge hc
  rw [← quad_eq, sum_plane J a c] at hc
  let B := rows a c
  have hn₁ := mul_nonneg (show 0 ≤ 4*n/k by positivity) (hs_nonneg B)
  have hn₂ := quad_nonneg ht B
  have hn₃ := mul_nonneg hd.le
    (sum_nonneg (s := univ) fun i _ => quad_nonneg hj (plane a c i))
  obtain ⟨U,hu,hp,htr⟩ := SZC.Polar.exists_left B
  let z := trace (U * B)
  have hsq : trace B ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htr 2
  have hpos : 0 < z ^ 2 := by
    apply lt_of_lt_of_le _ hsq
    exact lt_of_le_of_lt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10^5)
      (add_nonneg (add_nonneg hn₁ hn₂) hn₃)) hc
  have hz : 0 < z := by
    refine lt_of_le_of_ne hp.trace_nonneg ?_
    intro hz
    change 0 = z at hz
    rw [← hz] at hpos
    norm_num at hpos
  refine ⟨mix z⁻¹ U c, ?_⟩
  rw [mix_rows, trace_smul, smul_eq_mul, hs_mix _ hu, quad_mix _ hu, sum_plane]
  refine ⟨hp.smul (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne', ?_, ?_, ?_⟩
  · rw [mul_left_comm]
    apply scale_small hz
    apply lt_of_lt_of_le _ hsq
    change 10^5 * (4*n/k * hs (rows a c)) < trace (rows a c) ^ 2
    change 0 ≤ quad T (rows a c) at hn₂
    linarith only [hc,hn₂,hn₃]
  · apply scale_small hz
    apply lt_of_lt_of_le _ hsq
    change 10^5 * quad T (rows a c) < trace (rows a c) ^ 2
    change 0 ≤ 4*n/k * hs (rows a c) at hn₁
    linarith only [hc,hn₁,hn₃]
  · simp only [mix_plane, quad_mix _ hu, ← Finset.mul_sum]
    rw [mul_left_comm]
    apply scale_small hz
    apply lt_of_lt_of_le _ hsq
    change 0 ≤ quad T (rows a c) at hn₂
    change 0 ≤ 4*n/k * hs (rows a c) at hn₁
    unfold B
    linarith only [hc,hn₁,hn₂]

end
end SZC.Trace
