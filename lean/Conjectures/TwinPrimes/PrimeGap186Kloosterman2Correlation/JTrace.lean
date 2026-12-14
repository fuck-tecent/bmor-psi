import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JProjection

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JTrace.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Abstract matrix trace reduction in the j-direction. The diagonal of the
projected tail telescopes, leaving a boundary term that decays geometrically. -/

noncomputable section
namespace Dwork.Birch.JDisk
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R]
    {N Dt Jt Ds Js : Matrix ι ι R} {T : ℕ → ℕ → Matrix ι ι R}
    {q : ℕ} {u v b : ℝ}

theorem summable_U (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJt : ‖Jt‖ ≤ b)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j) (j : ℕ) :
    Summable (fun i => C N Jt i * T i j) := by
  obtain ⟨c, _, hc⟩ := hT
  simpa only [K_zero, zero_add] using summable_row (x := fun i => T i j)
    hu hbu hN hJt (fun i => hc i j) 0

private theorem row_step (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJt : ‖Jt‖ ≤ b)
    (hJT : Jt * Dt = 1)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hint : ∀ i j, T i j * K N j + T i (j+1) * Ds =
        (q : R) • (K N i * T i j + if i = 0 then 0 else Dt * T (i-1) j)) (n j : ℕ) :
    row N Jt (fun i => T i j) n * K N j + row N Jt (fun i => T i (j+1)) n * Ds =
      (q : R) • prev Dt (fun i => T i j) n := by
  obtain ⟨c, _, hc⟩ := hT
  have hs (k : ℕ) := (summable_row (x := fun i => T i k)
    hu hbu hN hJt (fun i => hc i k) n).hasSum
  have hp := (hasSum_row_nabla (x := fun i => T i j)
    hu hbu hN hJt hJT (fun i => hc i j) n).const_smul (q : R)
  refine (((hs j).mul_right (K N j)).add ((hs (j+1)).mul_right Ds)).unique ?_
  refine hp.congr_fun fun t => ?_
  rw [mul_assoc, mul_assoc, ← mul_add, hint, Matrix.mul_smul]
  rfl

theorem U_eq (hu : 0 < u) (hbu : b < u) (hN : ‖N‖ ≤ 1) (hJt : ‖Jt‖ ≤ b)
    (hJT : Jt * Dt = 1) (hSJ : Ds * Js = 1)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hint : ∀ i j, T i j * K N j + T i (j+1) * Ds =
        (q : R) • (K N i * T i j + if i = 0 then 0 else Dt * T (i-1) j)) (j : ℕ) :
    U N Jt T j = U N Jt T 0 * C N Js j := by
  induction j with
  | zero => rw [C_zero, mul_one]
  | succ j ih =>
    have h : U N Jt T j * K N j + U N Jt T (j+1) * Ds = 0 := by
      simpa [U, row_zero, prev] using
        row_step hu hbu hN hJt hJT hT hint 0 j
    have he := congrArg (· * Js) (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h))
    rw [mul_assoc, hSJ, mul_one, ih, neg_mul] at he
    rw [C_succ, he, mul_neg]
    simp only [mul_assoc]

private theorem trace_step (hu : 0 < u) (hbu : b < u)
    (hN : ‖N‖ ≤ 1) (hJt : ‖Jt‖ ≤ b) (hJT : Jt * Dt = 1) (hTJ : Dt * Jt = 1)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hint : ∀ i j, T i j * K N j + T i (j+1) * Dt =
        (q : R) • (K N i * T i j + if i = 0 then 0 else Dt * T (i-1) j)) (n : ℕ) :
    (1 - (q : R)) * Matrix.trace (T n n) =
      Matrix.trace (row N Jt (fun i => T i n) n) -
        Matrix.trace (row N Jt (fun i => T i (n+1)) (n+1)) := by
  have hs := row_step hu hbu hN hJt hJT hT hint (n+1) n
  rw [prev_succ] at hs
  have ht := congrArg (fun X => Matrix.trace (Jt * X)) hs
  rw [mul_add, ← mul_assoc Jt, ← mul_assoc Jt, Matrix.trace_add,
    Matrix.trace_mul_comm (Jt * _), Matrix.trace_mul_cycle Jt _ Dt, hTJ, one_mul,
    ← mul_assoc (K _ _), Matrix.mul_smul, ← mul_assoc Jt Dt, hJT, one_mul,
    Matrix.trace_smul, smul_eq_mul] at ht
  obtain ⟨c, _, hc⟩ := hT
  have hr := row_split (x := fun i => T i n) hu hbu hN hJt (fun i => hc i n) n
  rw [hr, Matrix.trace_sub, sub_mul, one_mul, ← ht]
  abel

omit [DecidableEq ι] [NormOneClass R] in
theorem summable_trace (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j) :
    Summable (fun i => Matrix.trace (T i i)) := by
  obtain ⟨c, _, hc⟩ := hT
  have hg := summable_geometric_of_lt_one (div_nonneg hv.le hu.le) ((div_lt_one hu).mpr hvu)
  refine Summable.of_norm_bounded (hg.mul_left c) fun i => ?_
  rw [div_pow, ← mul_div_assoc]
  exact (norm_trace_le _).trans ((le_div_iff₀ (pow_pos hu _)).mpr (hc i i))

omit [CompleteSpace R] in
private theorem trace_tail (hu : 0 < u) (hv : 0 < v) (hbu : b < u) (hvu : v < u)
    (hN : ‖N‖ ≤ 1) (hJt : ‖Jt‖ ≤ b)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j) :
    Tendsto (fun n => Matrix.trace (row N Jt (fun i => T i n) n)) atTop (𝓝 0) := by
  obtain ⟨c, _, hc⟩ := hT
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hv.le hu.le)
    ((div_lt_one hu).mpr hvu)).const_mul c
  rw [mul_zero] at hg
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hg)
  rw [div_pow, ← mul_div_assoc]
  exact (norm_trace_le _).trans ((le_div_iff₀ (pow_pos hu _)).mpr
    (norm_row_le hu hbu hN hJt n (fun i _ => hc i n)))

theorem trace_eq (hu : 0 < u) (hv : 0 < v) (hbu : b < u) (hvu : v < u)
    (hN : ‖N‖ ≤ 1) (hJt : ‖Jt‖ ≤ b) (hJT : Jt * Dt = 1) (hTJ : Dt * Jt = 1)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hint : ∀ i j, T i j * K N j + T i (j+1) * Dt =
        (q : R) • (K N i * T i j + if i = 0 then 0 else Dt * T (i-1) j)) :
    Matrix.trace (U N Jt T 0) = (1 - (q : R)) * ∑' i, Matrix.trace (T i i) := by
  have hf := (summable_trace hu hv hvu hT).hasSum.tendsto_sum_nat.const_mul (1 - (q : R))
  have hg := (trace_tail hu hv hbu hvu hN hJt hT).const_sub (Matrix.trace (U N Jt T 0))
  rw [sub_zero] at hg
  refine tendsto_nhds_unique hg (hf.congr fun n => ?_)
  rw [Finset.mul_sum]
  simp_rw [trace_step hu hbu hN hJt hJT hTJ hT hint]
  rw [Finset.sum_range_sub' (fun i => Matrix.trace (row N Jt (fun t => T t i) i))]
  rw [row_zero]
  rfl

end Dwork.Birch.JDisk
