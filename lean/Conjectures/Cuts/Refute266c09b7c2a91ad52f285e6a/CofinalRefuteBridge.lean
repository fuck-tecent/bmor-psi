import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ExactMaskSpecialization

open Filter Asymptotics
open scoped Topology

theorem eventually_double_log_rpow_lt (k c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, (Real.log (Real.log x)) ^ k < a * (Real.log x) ^ c := by
  have hh := (isLittleO_log_rpow_rpow_atTop k hc).comp_tendsto Real.tendsto_log_atTop
  filter_upwards [hh.def (half_pos ha), Real.tendsto_log_atTop.eventually_gt_atTop 1] with x h h₁
  have h₂ : 0 < Real.log x := by linarith
  have h₃ : 0 < Real.log (Real.log x) := Real.log_pos h₁
  have hp : 0 < (Real.log x) ^ c := Real.rpow_pos_of_pos h₂ _
  have hle : (Real.log (Real.log x)) ^ k ≤ (a / 2) * (Real.log x) ^ c := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos h₃ k).le] using h
  exact hle.trans_lt (mul_lt_mul_of_pos_right (by linarith) hp)

theorem eventually_negative_scale_lt (k c A C : ℝ)
    (hc : 0 < c) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop,
      -A * x / (Real.log (Real.log x)) ^ k < -C * x / (Real.log x) ^ c := by
  filter_upwards [eventually_double_log_rpow_lt k c (A / C) hc (div_pos hA hC),
    Real.tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℝ)] with x h hx hpos
  have hp : 0 < Real.log x := by linarith
  have hpp : 0 < Real.log (Real.log x) := Real.log_pos hx
  have hd : 0 < (Real.log x) ^ c := Real.rpow_pos_of_pos hp _
  have hdd : 0 < (Real.log (Real.log x)) ^ k := Real.rpow_pos_of_pos hpp _
  have h' : (Real.log (Real.log x)) ^ k * C < A * (Real.log x) ^ c := by
    apply (lt_div_iff₀ hC).mp
    simpa only [div_mul_eq_mul_div] using h
  apply (div_lt_div_iff₀ hdd hd).2
  have hm := mul_lt_mul_of_pos_right h' hpos
  nlinarith only [hm]

theorem no_eventual_log_bound_of_double_log_witness
    (Peak : ℕ → ℕ → ℝ) (allowed : ℕ → ℕ → Prop) (k : ℝ)
    (witness : ∃ A : ℝ, 0 < A ∧ ∃ᶠ x : ℕ in atTop,
      ∃ n : ℕ, allowed x n ∧
        Peak x n ≤ -A * x / (Real.log (Real.log x)) ^ k) :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ n : ℕ, allowed x n →
        -C * x / (Real.log x) ^ c ≤ Peak x n := by
  rintro ⟨c, C, hc, hC, hbound⟩
  obtain ⟨A, hA, hA'⟩ := witness
  have hnat := tendsto_natCast_atTop_atTop.eventually
    (eventually_negative_scale_lt k c A C hc hA hC)
  exact frequently_false atTop ((hA'.and_eventually (hbound.and hnat)).mono (by
    intro x hh
    obtain ⟨hw,hx⟩ := hh
    obtain ⟨n, hn, hn'⟩ := hw
    exact (not_lt_of_ge ((hx.1 n hn).trans hn')) hx.2))

open SignedArcs
theorem exact_signed_peak_statement_from_cofinal_analytic_witness
  (hw : ∃ A : ℝ, 0 < A ∧ ∃ᶠ X : ℕ in atTop,
    ∃ n : ℕ, Even n ∧ 9 * X ≤ 10 * n ∧ 10 * n ≤ 11 * X ∧
      (frozenSignedPeak X n).re ≤ -A * X / (Real.log (Real.log X)) ^ (10000 : ℝ)) :
  ¬ (by
  classical
  exact
    let w : ℝ → ℝ := fun x =>
      if (1 / 3 : ℝ) < x ∧ x < 2 / 3 then
        Real.exp (-1 / ((x - 1 / 3) * (2 / 3 - x))) else 0
    let e : ℝ → ℂ := fun x =>
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let primeSum : ℕ → ℝ → ℂ := fun N t =>
      ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime),
        (((Real.log (p : ℝ) * w ((p : ℝ) / (N : ℝ))) : ℝ) : ℂ) * e ((p : ℝ) * t)
    let Q : ℕ → ℕ := fun X => ⌊(Real.log (X : ℝ)) ^ (1000 : ℕ)⌋₊
    let largePart : ℕ → Set ℝ := fun X =>
      {t : ℝ | (X : ℝ) ^ (11 / 20 : ℝ) ≤ ‖primeSum X t‖ ∧
        ¬∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q X : ℝ) / (X : ℝ)}
    let signedPeak : ℕ → ℕ → ℂ := fun X n =>
      intervalIntegral ((largePart X).indicator
        (fun t : ℝ => primeSum X t ^ 2 * e (-(n : ℝ) * t)))
        0 1 MeasureTheory.volume
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ n : ℕ, Even n → 9 * X ≤ 10 * n → 10 * n ≤ 11 * X →
        -(C * (X : ℝ) / (Real.log (X : ℝ)) ^ c) ≤ (signedPeak X n).re) := by
  change ¬ (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X → ∀ n : ℕ, Even n → 9 * X ≤ 10 * n → 10 * n ≤ 11 * X →
      -(C * (X : ℝ) / (Real.log (X : ℝ)) ^ c) ≤ (frozenSignedPeak X n).re)
  rintro ⟨c, C, hc, hC, X₀, _, hb⟩
  have hbad := no_eventual_log_bound_of_double_log_witness (fun X n => (frozenSignedPeak X n).re)
    (fun X n => Even n ∧ 9 * X ≤ 10 * n ∧ 10 * n ≤ 11 * X) 10000
    (by
      obtain ⟨A, hA, hw⟩ := hw
      exact ⟨A, hA, hw.mono (fun _ ⟨n, h₁, h₂, h₃, hp⟩ => ⟨n, ⟨h₁,h₂,h₃⟩,hp⟩)⟩)
  exact hbad ⟨c,C,hc,hC,(eventually_ge_atTop X₀).mono (by
    intro X hX n hn
    simpa only [neg_mul, neg_div] using hb X hX n hn.1 hn.2.1 hn.2.2)⟩
