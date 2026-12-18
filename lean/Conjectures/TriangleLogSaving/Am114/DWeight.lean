import Conjectures.TriangleLogSaving.Am114.Layer
namespace MEdge
open MeasureTheory Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

def drift (x : ℝ) (n : ℕ) := Real.exp (-|Real.log n-Real.log x|)

theorem drift_le (x : ℝ) (n : ℕ) : drift x n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

theorem drift_lt {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : (n:ℝ) ≤ x) :
    drift x n = (n:ℝ)/x := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [drift,abs_of_nonpos (sub_nonpos.mpr (log_le_log hn0 hx)),neg_neg,
    Real.exp_sub,Real.exp_log hn0,Real.exp_log (hn0.trans_le hx)]

theorem drift_gt {x : ℝ} {n : ℕ} (h : 0 < x) (hx : x ≤ n) :
    drift x n = x/n := by
  rw [drift,abs_of_nonneg (sub_nonneg.mpr (log_le_log h hx)),neg_sub,
    Real.exp_sub,Real.exp_log h,Real.exp_log (h.trans_le hx)]

theorem radial_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    radial x n/x = drift x n ^2 /n := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases le_total (n:ℝ) x with h|h
  · rw [drift_lt hn h,radial,min_eq_left ((le_div_iff₀ hn0).mpr (by linarith)),
       max_eq_left (sub_nonneg.mpr ((div_le_one hx).mpr h))]
    field_simp
    ring
  · rw [drift_gt hx h,radial,min_eq_right ((div_le_one hn0).mpr h),
       max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hx).mpr (by linarith)))]
    field_simp
    ring

theorem log_band {x : ℝ} {n : ℕ} (hn : n ∈ band x) (_hx : 0 < x) :
    0 ≤ Real.log n ∧ Real.log n ≤ 2*Real.log x := by
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hx2 : (n:ℝ) ≤ x^2 := (Nat.le_floor_iff (sq_nonneg _)).mp (mem_Icc.mp hn).2
  refine ⟨Real.log_nonneg hn0,?_⟩
  simpa only [Real.log_pow,Nat.cast_ofNat] using (Real.log_le_log
    (by linarith : (0:ℝ)<n) hx2)

theorem coeff_eq {x : ℝ} {n : ℕ} (hn : n ∈ band x) (hx : 0 < x) :
    coeff x n = Λ n * (drift x n-1/x)/Real.sqrt n := by
  rw [coeff,wing_in (log_band hn hx).1 (log_band hn hx).2,drift,Real.exp_neg (Real.log x),
    Real.exp_log hx,one_div]

theorem coeff_error {x : ℝ} {n : ℕ} (hn : n ∈ band x) (hx : 0 < x) :
    |radial x n*(Λ n)^2/x - coeff x n^2| ≤ (8*Real.log x^2/x)*(n:ℝ)⁻¹ := by
  have hn1 := (mem_Icc.mp hn).1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have ha : 0 ≤ drift x n-1/x := by
    have hw : 0 ≤ wing (Real.log x) (Real.log n) := le_max_left _ _
    rw [wing_in (log_band hn hx).1 (log_band hn hx).2,Real.exp_neg (Real.log x),Real.exp_log hx] at hw
    simpa only [one_div,drift] using hw
  have hb : drift x n ≤ 1 := drift_le x n
  have hc : 0 ≤ drift x n := (Real.exp_pos _).le
  have hd : 0 < 1/x := by positivity
  have hw : |drift x n ^ 2 - (drift x n-1/x)^2| ≤ 2/x := by
    rw [abs_of_nonneg (by nlinarith [mul_nonneg ha hd.le] :
      0 ≤ drift x n ^ 2 - (drift x n-1/x)^2)]
    rw [show 2/x=2*(1/x) by ring]
    nlinarith [mul_le_mul_of_nonneg_right hb hd.le,sq_nonneg (1/x)]
  have hh : (Λ n)^2 ≤ (2*Real.log x)^2 := pow_le_pow_left₀
    ArithmeticFunction.vonMangoldt_nonneg
    (ArithmeticFunction.vonMangoldt_le_log.trans (log_band hn hx).2) 2
  rw [coeff_eq hn hx,div_pow,Real.sq_sqrt hn0.le,mul_pow,
    show radial x n*(Λ n)^2/x = (Λ n)^2*(radial x n/x) by ring,radial_eq hx hn1,
    show (Λ n)^2*(drift x n^2/n) - (Λ n)^2*(drift x n-1/x)^2/n =
      (Λ n)^2*(drift x n^2-(drift x n-1/x)^2)*(n:ℝ)⁻¹ by ring,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Λ n)),abs_of_pos (inv_pos.mpr hn0)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul hh hw (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem total_error {x : ℝ} (hx : 1 ≤ x) :
    |heavy x-diag x| ≤ 8*Real.log x^2/x*(1+2*Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hh : (1:ℕ) ≤ ⌊x^2⌋₊ := (Nat.le_floor_iff (sq_nonneg x)).mpr (by simpa using one_le_pow₀ (n:=2) hx)
  have hn : 0 < (⌊x^2⌋₊:ℝ) := by exact_mod_cast hh
  have hl : Real.log (⌊x^2⌋₊:ℝ) ≤ 2*Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hn (Nat.floor_le (sq_nonneg x))
  have he : (∑ n ∈ band x, (n:ℝ)⁻¹) ≤ 1+2*Real.log x := by
    have hg := harmonic_le_one_add_log ⌊x^2⌋₊
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hg
    simp only [Rat.cast_inv,Rat.cast_natCast] at hg
    exact hg.trans (add_le_add_right hl 1)
  rw [heavy,diag,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun n hn => coeff_error hn hx0)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end MEdge
