import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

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

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def size (a d n : ℕ) : ℝ :=
  (a : ℝ)^2 + ((a : ℝ) + n*d)^2 + 2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma size_pos (a d n : ℕ) : 0 < size a d n := by
  unfold size
  positivity

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def metric (n S : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(n : ℂ)^2 * S, -(n : ℂ)*S; -(n : ℂ)*S, 2*(S : ℂ)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem metric_det (n S : ℝ) : (metric n S).det = (↑((n * S)^2) : ℂ) := by
  simp [Matrix.det_fin_two, metric]
  ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def frameCount (n : ℕ) := 2*n - 3 + 5

variable (K : Type) [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def focus (a d n : ℕ) : Fin 2 → 𝓞 K :=
  ![(n : 𝓞 K) * a, (n : 𝓞 K) * d]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def rows (a d n : ℕ) : Fin (frameCount n) → Fin 2 → 𝓞 K :=
  let M : 𝓞 K := (a : 𝓞 K) + n*d
  Matrix.vecCons (focus K a d n) <|
  Matrix.vecCons ![(n : 𝓞 K)*M,-(a : 𝓞 K)-M] <|
  Matrix.vecCons ![(n : 𝓞 K),-1] <|
  Matrix.vecCons ![(n : 𝓞 K)-1,-1] <|
  Matrix.vecCons ![(1 : 𝓞 K),-1] <| fun _ => ![1,0]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def frame (a d n : ℕ) :
    Matrix (Fin (frameCount n) ⊕ Fin 2) (Fin 2) (𝓞 K) :=
  Matrix.of (Sum.elim (rows K a d n) (fun _ => 0))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def firstRow (n : ℕ) : Fin (frameCount n) ⊕ Fin 2 :=
  .inl ⟨0, by unfold frameCount; omega⟩

omit [NumberField K] in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem frame_dummy (a d n : ℕ) (i j : Fin 2) :
    frame K a d n (.inr i) j = 0 := rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem frame_first (a d n : ℕ) (τ : Gal(K/ℚ)) (i : Fin 2) :
    ((frame K a d n (firstRow n) i : 𝓞 K) : K) = τ (focus K a d n i : K) := by
  change (focus K a d n i : K) = _
  fin_cases i <;> simp [focus]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem frame_gram (a d n : ℕ) (hn : 2 ≤ n) (σ : K →+* ℂ) :
    let V := (frame K a d n).map (fun x ↦ σ (x : K))
    (1 + Vᴴ * V) = metric n (size a d n) := by
  have hn' : 3 ≤ 2*n := by omega
  dsimp only
  ext i j : 1
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, frame, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  unfold rows frameCount
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    simp [focus, size, metric, Nat.cast_sub hn'] <;> ring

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
lemma metric_quad (F : Flag) {i : ℕ} (hx : F.α 0 = -(i : ℤ)) (hy : F.α 1 = 1)
    (n S : ℝ) :
    let u : Fin 2 → ℂ := fun j => (F.α j : ℂ)
    (u ᵥ* (metric n S)⁻¹) ⬝ᵥ u =
      (↑((((i:ℝ)^2+(n-i)^2)*S) / (n*S)^2) : ℂ) := by
  dsimp only
  rw [Matrix.inv_def, metric_det, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two, hx, hy, metric, div_eq_mul_inv]
  ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma metric_fee_le (F : Flag) {i n : ℕ} {S : ℝ} (hx : F.α 0 = -(i : ℤ)) (hy : F.α 1 = 1)
    (hn : 0 < n) (hi : i ≤ n) (hs : 0 < S) :
    F.fee (metric n S) ≤ log n / 2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  let Q : ℝ := (i:ℝ)^2 + ((n:ℝ)-i)^2
  have hq : 0 < Q := by
    unfold Q
    have : 0 ≤ (i:ℝ)*((n:ℝ)-i) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg ((n:ℝ)-2*i),sq_pos_of_pos hn']
  have hle : Q ≤ (n:ℝ)^2 := by
    unfold Q
    nlinarith [mul_nonneg (show 0 ≤ (i:ℝ) by positivity) (sub_nonneg.mpr hi')]
  unfold Flag.fee
  dsimp only
  rw [metric_det, metric_quad F hx hy, Complex.norm_of_nonneg (sq_nonneg _),
    Complex.norm_of_nonneg]
  · change log (((n:ℝ)*S)^2) / 4 + log ((Q*S)/((n:ℝ)*S)^2) / 2 ≤ _
    have hf : log Q ≤ log ((n:ℝ)^2) := log_le_log hq hle
    rw [log_pow] at hf
    rw [log_div (by positivity) (by positivity), log_pow, log_mul hn'.ne' hs.ne',
      log_mul hq.ne' hs.ne']
    norm_num at hf ⊢
    linarith
  · exact le_of_lt (div_pos (mul_pos hq hs) (by positivity))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma metric_height (a d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    log ((n:ℝ) * size a d n) - 2*log n ≤
      2*log ((a:ℝ) + n*d) - log ((n:ℝ)/2) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have had : (2:ℝ) ≤ (n:ℝ)*d := by nlinarith
  have ha : 0 ≤ (a:ℝ) := by positivity
  have hsize : size a d n ≤ 2*((a:ℝ)+n*d)^2 := by
    unfold size
    nlinarith [mul_nonneg ha (show (0:ℝ) ≤ (n:ℝ)*d by positivity),
      (show (4:ℝ) ≤ ((n:ℝ)*d)^2 by nlinarith)]
  have hs := size_pos a d n
  have h := log_le_log hs hsize
  rw [log_mul (by norm_num) (by positivity), log_pow] at h
  rw [log_mul (by positivity) hs.ne', log_div (by positivity) (by norm_num)]
  norm_num at h ⊢
  linarith

end Step672
end

end
