import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.AnalyticTools.IntegratedPoleTransform

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AnalyticTools.SymmetricPoleKernel (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Filter
open scoped Topology

namespace LixiangAnalyticNumberTheory.AnalyticTools

def symmetricPole (ω : ℂ) (u h : ℝ) : ℂ :=
  Complex.exp (ω*u) * Complex.sinh (ω*h) / ((h : ℂ)*ω^2)

theorem symmetricPole_eq_difference (ω : ℂ) {u h : ℝ} (hp : 0 ≤ u+h) (hm : 0 ≤ u-h) :
    symmetricPole ω u h = (integratedPole ω (u+h) - integratedPole ω (u-h)) / (2*(h : ℂ)) := by
  simp only [symmetricPole, integratedPole, max_eq_left hp, max_eq_left hm, Complex.sinh,
    Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub]
  simp only [sub_eq_add_neg, Complex.exp_add,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_symmetricPole {a : ℕ → ℂ} {b u h : ℝ} (hb : ∀ n, (a n).re ≤ b)
    (hS : Summable fun n => (‖a n‖^2)⁻¹) (hp : 0 ≤ u+h) (hm : 0 ≤ u-h) :
    Summable fun n => symmetricPole (a n) u h := by
  simp_rw [symmetricPole_eq_difference _ hp hm, div_eq_mul_inv]
  exact ((summable_integratedPole hb hS _).sub (summable_integratedPole hb hS _)).mul_right _

theorem tsum_symmetricPole_eq_difference {a : ℕ → ℂ} {b u h : ℝ} (hb : ∀ n, (a n).re ≤ b)
    (hS : Summable fun n => (‖a n‖^2)⁻¹) (hp : 0 ≤ u+h) (hm : 0 ≤ u-h) :
    (∑' n, symmetricPole (a n) u h) =
      ((∑' n, integratedPole (a n) (u+h)) - ∑' n, integratedPole (a n) (u-h)) / (2*(h : ℂ)) := by
  simp_rw [symmetricPole_eq_difference _ hp hm]
  rw [tsum_div_const, (summable_integratedPole hb hS _).tsum_sub (summable_integratedPole hb hS _)]

end LixiangAnalyticNumberTheory.AnalyticTools
