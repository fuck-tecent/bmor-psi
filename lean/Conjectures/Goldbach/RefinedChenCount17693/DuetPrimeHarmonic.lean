import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPrimeHarmonicBlock

/-!
# Reciprocal prime mass for two ordered factors

SPDX-License-Identifier: Apache-2.0

Each bound follows from the prime block limit and a rational upper bound for
the logarithm. The two shorter intervals are widened to cover both the closed
endpoints on one coordinate and the reflected coordinate when the product is
at least the prescribed cutoff.
-/

noncomputable section
namespace DuetMass.Prime

open Finset Filter ChenP3

def full (N : ℕ) : Finset ℕ :=
  primeBlock N (42987/100000) (57013/100000)

def fringe (N : ℕ) : Finset ℕ :=
  primeBlock N (43469/100000) (44811/100000) ∪
    primeBlock N (55189/100000) (56531/100000)

def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

private theorem full_log :
    Real.log ((57013/100000 : ℝ) / (42987/100000)) < 28240/100000 := by
  have h := Real.log_div_le_sum_range_add (x := 14026/100000)
    (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

private theorem lower_log :
    Real.log ((44811/100000 : ℝ) / (43469/100000)) < 3041/100000 := by
  have h := Real.log_div_le_sum_range_add (x := 1342/88280)
    (by norm_num) (by norm_num) 2
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

private theorem upper_log :
    Real.log ((56531/100000 : ℝ) / (55189/100000)) < 2403/100000 := by
  have h := Real.log_div_le_sum_range_add (x := 1342/111720)
    (by norm_num) (by norm_num) 2
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

private theorem block_eventually {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : Real.log (b/a) < c) :
    ∀ᶠ N : ℕ in atTop, harmonic (primeBlock N a b) ≤ c :=
  ((primeBlock_tendsto ha hab).comp tendsto_natCast_atTop_atTop).eventually_le_const hc

theorem full_eventually : ∀ᶠ N : ℕ in atTop, harmonic (full N) ≤ 28240/100000 :=
  block_eventually (by norm_num) (by norm_num) full_log

theorem fringe_eventually : ∀ᶠ N : ℕ in atTop, harmonic (fringe N) ≤ 5444/100000 := by
  filter_upwards [block_eventually (by norm_num) (by norm_num) lower_log,
    block_eventually (by norm_num) (by norm_num) upper_log,
    eventually_gt_atTop (1:ℕ)] with N hlo hhi hN
  have hdis : Disjoint (primeBlock N (43469/100000) (44811/100000))
      (primeBlock N (55189/100000) (56531/100000)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have hle := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN.le : (1:ℝ) ≤ N) (by norm_num : (44811:ℝ)/100000 ≤ 55189/100000)
    exact (mem_primeBlock.mp hp).2.2.not_ge (hle.trans (mem_primeBlock.mp hq).2.1)
  unfold harmonic fringe
  rw [sum_union hdis]
  exact (add_le_add hlo hhi).trans (by norm_num)

/-- The threshold tends to infinity and the upper bound is uniform above it. -/
def ThetaRange (N : ℕ) : Prop :=
  ∀ y : ℝ, (N:ℝ)^(42987/100000:ℝ) ≤ y → Chebyshev.theta y ≤ (10001/10000)*y

theorem theta_eventually : ∀ᶠ N : ℕ in atTop, ThetaRange N := by
  have hu : ∀ᶠ y : ℝ in atTop, Chebyshev.theta y ≤ (10001/10000)*y := by
    filter_upwards [Chebyshev.tendsto_theta_div_atTop.eventually_lt_const
      (by norm_num : (1:ℝ) < 10001/10000),eventually_gt_atTop (0:ℝ)] with y h hy
    exact ((div_lt_iff₀ hy).mp h).le
  obtain ⟨z,hz⟩ := eventually_atTop.1 hu
  have hs : Tendsto (fun N : ℕ => (N:ℝ) ^ (42987/100000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 42987/100000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually (eventually_ge_atTop z)] with N hN y hy
  exact hz y (hN.trans hy)

theorem small_eventually :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(99999/100000:ℝ) * Real.log N ≤ (1/20000)*(N:ℝ) := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).bound
    (by norm_num : (0:ℝ) < 1/20000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_gt_atTop (0:ℕ)]
    with N h hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le (1/100000:ℝ))] at h
  have hle : Real.log N ≤ (1/20000)*(N:ℝ)^(1/100000:ℝ) := (le_abs_self _).trans h
  refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hp,show (99999:ℝ)/100000+1/100000 = 1 by norm_num,
    Real.rpow_one]

end DuetMass.Prime
end
