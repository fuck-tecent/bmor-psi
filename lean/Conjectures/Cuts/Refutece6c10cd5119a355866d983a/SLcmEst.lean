import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SDeletion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SLcmCheck

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma primeCount256 : (Nat.primesLE 256).card = 54 := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma primeCount306 : (Nat.primesLE 306).card = 62 := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma primeCount100 : (Nat.primesLE 100).card = 25 := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma primeCount106 : (Nat.primesLE 106).card = 27 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma primorial_small : ∀ m : Fin 256, primorial m * 3^(m:ℕ) ≤ 8^(m:ℕ) := by decide +kernel
end Step672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma upper (x : ℝ) (a b : ℕ) (hx : 0 < x) (hb : 0 < b)
    (h : x^b < (2.71828:ℝ)^a) : log x < (a:ℝ)/b := by
  have hc : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h' := h.trans_le (pow_le_pow_left₀ (by norm_num) hc a)
  rw [exp_one_pow] at h'
  have h'' := (log_lt_iff_lt_exp (pow_pos hx _)).mpr h'
  rw [log_pow,mul_comm] at h''
  exact (lt_div_iff₀ (by positivity)).mpr h''

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma lower (x : ℝ) (a b : ℕ) (hx : 0 < x) (hb : 0 < b)
    (h : (2.71829:ℝ)^a < x^b) : (a:ℝ)/b < log x := by
  have hc : exp 1 ≤ (2.71829:ℝ) := by linarith [exp_one_lt_d9]
  have h' := (pow_le_pow_left₀ (exp_pos 1).le hc a).trans_lt h
  rw [exp_one_pow] at h'
  have h'' := (lt_log_iff_exp_lt (pow_pos hx _)).mpr h'
  rw [log_pow,mul_comm] at h''
  exact (div_lt_iff₀ (by positivity)).mpr h''

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log11 : log 11 < 2.4 := by
  convert upper 11 12 5 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log628 : log 6.28 > 1.83 := by
  convert lower 6.28 183 100 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log34 : log 34 < 3.55 := by
  convert upper 34 71 20 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log34low : log 34 > 3.5 := by
  convert lower 34 7 2 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log38 : log 38 < 3.64 := by
  convert upper 38 91 25 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log109 : log 109 < 4.7 := by
  convert upper 109 47 10 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log101 : log 101 > 4.6 := by
  convert lower 101 23 5 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log107 : log 107 > 14/3 := by
  convert lower 107 14 3 (by norm_num) (by norm_num) (by norm_num) using 1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log257 : log 257 > 5.5 := by
  convert lower 257 11 2 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log307 : log 307 > 5.7 := by
  convert lower 307 57 10 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log92 : log (9/2) < 1.51 := by
  convert upper (9/2) 151 100 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log163 : log (16/3) < 1.68 := by
  convert upper (16/3) 42 25 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log256 : log 256 < 6 := by
  rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma gamma_lower : 2.35 < eulerMascheroniConstant + log (2*π) := by
  have h := eulerMascheroniSeq_lt_eulerMascheroniConstant 10
  rw [eulerMascheroniSeq, show (harmonic 10 : ℝ) = 7381/2520 by
        norm_num [harmonic_succ, harmonic_zero, show 10 = Nat.succ 9 from rfl]] at h
  have h' : log 6.28 ≤ log (2 * π) := log_le_log (by norm_num) (by linarith [pi_gt_d2])
  norm_num at h
  linarith [log11,log628]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma theta256 {m : ℕ} (hm : m ≤ 255) : Chebyshev.theta m ≤ (m:ℝ) := by
  have hc : primorial m * 3^m ≤ 8^m := primorial_small ⟨m,by omega⟩
  have hm' : (primorial m:ℝ) * 3^m ≤ (8:ℝ)^m := by exact_mod_cast hc
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hp : 0 < (primorial m:ℝ) := by exact_mod_cast primorial_pos m
  rw [log_le_iff_le_exp hp, ← exp_one_pow]
  have he : (8:ℝ) ≤ exp 1 * 3 := by linarith [exp_one_gt_d9]
  have ht := hm'.trans (pow_le_pow_left₀ (by norm_num) he m)
  rw [mul_pow] at ht
  exact le_of_mul_le_mul_right ht (by positivity)

end Step672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma lcm_rough (m : ℕ) (hm : 0 < m) : log m.lcmUpto ≤ 3*(m:ℝ) := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by positivity
  have h2 := log_le_sub_one_of_pos (show 0 < √(m:ℝ)/(8/3) by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt hp.le] at h2
  have he : log (8/3) ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
  have h3 : log m ≤ 0.75 * √(m:ℝ) := by linarith
  have h4 : log 4 < 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le h1).trans
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sqrt_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right h4.le hp.le, sq_sqrt hp.le, hp]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma lcm_sharp (m : ℕ) (hm : m < 185) : log m.lcmUpto ≤ 1.05*(m:ℝ) := by
  have h : (m.lcmUpto:ℝ) * 6^m ≤ (17:ℝ)^m :=
    by exact_mod_cast (show m.lcmUpto * 6^m ≤ 17^m from lcm_small ⟨m,hm⟩)
  have h0 : 0 < (m.lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos m
  have h1 : log (17/6) < 1.05 := by
    convert upper (17/6) 21 20 (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  rw [log_div (by norm_num) (by norm_num)] at h1
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg (α:=ℝ) m)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma lcm_constants {n M : ℕ} (hn : 109 ≤ n) (hm : 0 < M) (hb : M^2 ≤ n^3) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 3 ∧ log M.sqrt.lcmUpto ≤ c*√(M:ℝ) ∧
      2*c*√(3*(n:ℝ)) ≤ 0.35*n := by
  have hM : (M.sqrt:ℝ) ≤ √(M:ℝ) := by
    have h : (M.sqrt:ℝ)^2 ≤ M := by rw [sq]; exact_mod_cast Nat.sqrt_le M
    simpa using (sqrt_le_sqrt h)
  by_cases h : 1024 ≤ n
  · refine ⟨3,by norm_num,le_rfl,(lcm_rough _ (Nat.sqrt_pos.mpr hm)).trans (by gcongr),?_⟩
    have h1 : (1024:ℝ) ≤ n := by exact_mod_cast h
    have h2 : √(3*(n:ℝ)) ≤ n/18 := by
      rw [sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    linarith
  · have hx : M.sqrt < 185 := by
      rw [Nat.sqrt_lt]
      have ht := hb.trans (Nat.pow_le_pow_left (show n ≤ 1023 by omega) 3)
      by_contra! h'
      have := Nat.pow_le_pow_left h' 2
      omega
    refine ⟨1.05,by norm_num,by norm_num,(lcm_sharp _ hx).trans (by gcongr),?_⟩
    have h1 : (109:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : √(3*(n:ℝ)) ≤ n/6 := by
      rw [sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma sqrt_top_upper {n M : ℕ} (hn : 109 ≤ n) (hb : M^2 ≤ n^3) :
    3*√(M:ℝ) ≤ n := by
  have h9 : 9*M ≤ n^2 := by
    rw [← Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)]
    nlinarith only [hb,Nat.mul_le_mul_right (n^3) (show 81 ≤ n by omega)]
  have h : (9:ℝ)*M ≤ (n:ℝ)^2 := by exact_mod_cast h9
  have hs : √(M:ℝ) ≤ n/3 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith⟩
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma base_log_est {x : ℝ} (hx : 109 ≤ x) : log x ≤ 0.05*x := by
  have h0 : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/109 by positivity)
  rw [log_div h0.ne' (by norm_num)] at h
  linarith [log109]

end Step672
end

end
