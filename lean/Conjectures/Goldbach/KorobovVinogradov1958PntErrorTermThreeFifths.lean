import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open Filter Finset
open scoped Topology

namespace GoldbachKvPnt

theorem bound (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) : (letI := Classical.propDecidable;
∃ (c_kv C_kv X₀ : ℝ),
  0 < c_kv ∧ 0 < C_kv ∧ 16 ≤ X₀ ∧
  ∀ x : ℝ, X₀ ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
      C_kv * x *
        Real.exp (-c_kv * ((Real.log x) ^ ((3 : ℝ) / 5)) *
          ((Real.log (Real.log x)) ^ (-((1 : ℝ) / 5))))) := by
  classical
  obtain ⟨C, hC, hψ⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  have hlogs := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1/4 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hlogs
  refine ⟨1/4, 4*C+1, max 16 (max T (Real.exp (Real.exp 1))), by norm_num, by positivity,
    le_max_left .., ?_⟩
  intro x hx
  have hx16 := (le_max_left ..).trans hx
  have hxT := (le_max_left T _).trans ((le_max_right 16 _).trans hx)
  have hxx := (le_max_right T _).trans ((le_max_right 16 _).trans hx)
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log (Real.log x) := by
    rw [← Real.exp_le_exp, Real.exp_log (Real.log_pos (by linarith))]
    rwa [← Real.exp_le_exp, Real.exp_log hx0]
  have hL : 1 ≤ Real.log x := by linarith [Real.log_le_sub_one_of_pos (Real.log_pos (by linarith : 1 < x))]
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hδ : x - n ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  have hset : range (n+1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h0 := hψ 1 0 n (by decide) (by decide) hn
  simp [hset, Nat.mod_one, Finset.sum_insert, Finset.mem_Icc] at h0
  have hl2 : Real.log (2 * (n:ℝ)) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ x by linarith),
      Real.log_le_log (by positivity : 0 < (n:ℝ)) hnx]
  have hn2 : 1 ≤ 2*(n:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n)
  have hlogpow : (Real.log x)^2 ≤ x ^ (1/4 : ℝ) := by
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hT x hxT
  have herr : |(∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k) - (n:ℝ)| ≤
      4*C * x ^ (3/4 : ℝ) := by
    calc
      _ ≤ C * Real.sqrt n * (Real.log (2 * (n:ℝ)))^2 := h0
      _ ≤ C * Real.sqrt x * (2 * Real.log x)^2 := by
        gcongr
        exact Real.log_nonneg hn2
      _ = 4*C * Real.sqrt x * (Real.log x)^2 := by ring
      _ ≤ 4*C * Real.sqrt x * x ^ (1/4 : ℝ) := by gcongr
      _ = 4*C * x ^ (3/4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx0]
        norm_num
  have hp : (Real.log x) ^ (3/5:ℝ) ≤ Real.log x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (3/5:ℝ) ≤ 1 by norm_num)
  have hq := Real.rpow_le_one_of_one_le_of_nonpos hlog (show -((1:ℝ)/5) ≤ 0 by norm_num)
  have hpq := mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) ((3:ℝ)/5))
  have hexp : x ^ (-(1/4):ℝ) ≤ Real.exp (-(1/4:ℝ) * (Real.log x)^(3/5:ℝ) *
      (Real.log (Real.log x))^(-(1/5):ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    linarith
  have hpow : (1:ℝ) ≤ x ^ (3/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  calc
    _ ≤ |(∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k) - (n:ℝ)| + |(n:ℝ) - x| :=
      abs_sub_le _ _ _
    _ ≤ 4*C*x^(3/4:ℝ) + 1 := by
      exact add_le_add herr (by rw [abs_of_nonpos (sub_nonpos.mpr hnx)]; linarith)
    _ ≤ (4*C+1)*x^(3/4:ℝ) := by linarith
    _ = (4*C+1)*x*x^(-(1/4):ℝ) := by
      rw [mul_assoc, show (3/4:ℝ) = 1 + (-(1/4):ℝ) by norm_num,
        Real.rpow_add hx0, Real.rpow_one]
    _ ≤ _ := by gcongr

end GoldbachKvPnt

theorem Conjectures.Goldbach.KorobovVinogradov1958PntErrorTermThreeFifths : (letI := Classical.propDecidable;
∃ (c_kv C_kv X₀ : ℝ),
  0 < c_kv ∧ 0 < C_kv ∧ 16 ≤ X₀ ∧
  ∀ x : ℝ, X₀ ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
      C_kv * x *
        Real.exp (-c_kv * ((Real.log x) ^ ((3 : ℝ) / 5)) *
          ((Real.log (Real.log x)) ^ (-((1 : ℝ) / 5))))) := by
  exact GoldbachKvPnt.bound LFunction_eq_zero_re
