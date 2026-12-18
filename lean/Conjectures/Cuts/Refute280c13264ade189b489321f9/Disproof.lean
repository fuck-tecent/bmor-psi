import Conjectures.Cuts.Refute280c13264ade189b489321f9.MomentBounds

/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted to Mathlib 4.36 and split into modules for the platform.
Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
Formalization by Mira Leung, following Tohid Atashbar's disproof.
Original disproof and verification: https://hexagonmath.org/abs/2611.01507v1
-/

namespace StableMarketCounterexample

open Filter StableMarriage.Unbalanced
open scoped Topology

/--
Pittel's second-moment conjecture for a market with exactly one more worker than firm is false:
$\mathbb{E}[S_n] = O(n / \log n)$ while $\mathbb{E}[S_n^2] = \Omega(n^2 / \log n)$, so
$\mathbb{E}[S_n^2] / (\mathbb{E}[S_n])^2 \to \infty$ (Atashbar, 2026).
-/
theorem second_moment_one_extra_worker_proof :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n + 1) ≤
        C * (expectedNumStableMatchings n (n + 1)) ^ 2) := by
  rintro ⟨C, hC_pos, hev_conj⟩
  obtain ⟨C₁, hC₁_pos, hev_first⟩ := eventually_expectedNumStableMatchings_le
  obtain ⟨c₂, hc₂_pos, hev_second⟩ := eventually_secondMoment_ge
  have hev_log : ∀ᶠ n : ℕ in atTop, C * C₁ ^ 2 / c₂ + 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (C * C₁ ^ 2 / c₂ + 1))
  have hev_all :=
    ((hev_conj.and hev_first).and (hev_second.and hev_log)).and (Filter.eventually_ge_atTop 3)
  obtain ⟨n, ⟨⟨hconj, hfirst⟩, ⟨hsecond, hlog_big⟩⟩, hn3⟩ := hev_all.exists
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hE_nn : 0 ≤ expectedNumStableMatchings n (n + 1) := by
    unfold expectedNumStableMatchings
    exact MeasureTheory.integral_nonneg fun p ↦ Nat.cast_nonneg _
  have hsq : (expectedNumStableMatchings n (n + 1)) ^ 2 ≤ (C₁ * (n : ℝ) / Real.log n) ^ 2 :=
    pow_le_pow_left₀ hE_nn hfirst 2
  have hchain : c₂ * (n : ℝ) ^ 2 / Real.log n ≤ C * (C₁ * (n : ℝ) / Real.log n) ^ 2 :=
    hsecond.trans (hconj.trans (mul_le_mul_of_nonneg_left hsq (le_of_lt hC_pos)))
  have hmul_pos : 0 < (Real.log n) ^ 2 / (n : ℝ) ^ 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hchain (le_of_lt hmul_pos)
  have hlhs : c₂ * (n : ℝ) ^ 2 / Real.log n * ((Real.log n) ^ 2 / (n : ℝ) ^ 2) =
      c₂ * Real.log n := by
    field_simp [hn_pos.ne', hlog_pos.ne']
  have hrhs : C * (C₁ * (n : ℝ) / Real.log n) ^ 2 * ((Real.log n) ^ 2 / (n : ℝ) ^ 2) =
      C * C₁ ^ 2 := by
    field_simp [hn_pos.ne', hlog_pos.ne']
  rw [hlhs, hrhs] at hscaled
  have hcontra : C * C₁ ^ 2 / c₂ + 1 ≤ C * C₁ ^ 2 / c₂ := by
    have : Real.log n ≤ C * C₁ ^ 2 / c₂ := (le_div_iff₀ hc₂_pos).mpr (by linarith only [hscaled])
    linarith only [hlog_big, this]
  linarith only [hcontra]

end StableMarketCounterexample
