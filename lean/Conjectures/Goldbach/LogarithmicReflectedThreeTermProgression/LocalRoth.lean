import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalAverage
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.RothCount
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DenseFourier
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.GoodWindow
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceSix

/-! The dense progression bound and the weighted local estimates combine
into a positive lower bound over the full family of windows. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

namespace Roth

variable {q : ℕ} [NeZero q]

theorem avg_eq (f : ZMod q → ℝ) : ShortGT.avg q f = density f := by
  rw [ShortGT.avg, density, Fintype.expect_eq_sum_div_card, ZMod.card]

private theorem progression_shift (f : ZMod q → ℝ) (d : ZMod q) :
    (∑ x : ZMod q, ∏ j ∈ range 3, f (x + (j : ZMod q) * d)) =
      ∑ z : ZMod q, f z * (f (z+d) * f (z-d)) := by
  apply Fintype.sum_equiv (Equiv.addRight d)
  intro x
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, zero_mul,
    Nat.cast_one, add_zero, Nat.cast_ofNat, Equiv.coe_addRight, add_sub_cancel_right]
  rw [two_mul, ← add_assoc]
  ring

theorem apCount_eq (f : ZMod q → ℝ) : ShortGT.apCount 3 q f = countAP f := by
  unfold ShortGT.apCount countAP P
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, ← mul_div_assoc, Finset.mul_sum,
    ← Finset.sum_div]
  rw [sum_comm]
  simp_rw [progression_shift]
  rw [sum_comm]
  ring

theorem density_self_bound (w : ZMod q → ℝ) :
    density w ≤ 3/2 + energy (Δ w) := by
  have h : ‖hat (Δ w) 0‖ ^ 4 ≤ energy (Δ w) := by
    rw [energy_eq]
    exact single_le_sum (f := fun ξ => ‖hat (Δ w) ξ‖^4)
      (fun _ _ => by positivity) (mem_univ 0)
  have hd : density (Δ w) = density w - 1 := by
    simp only [density, Δ, expect_sub_distrib, Fintype.expect_const]
  rw [hat_zero, Complex.norm_real, Real.norm_eq_abs, hd] at h
  have hpoly (x : ℝ) : x ≤ 1/2 + x^4 := by
    nlinarith only [sq_nonneg (x^2 - 1/2), sq_nonneg (x - 1/2)]
  linarith only [le_abs_self (density w - 1), hpoly |density w - 1|, h]

theorem density_bound {w f : ZMod q → ℝ} (hf : ∀ z, f z ≤ w z) :
    density f ≤ 2 + energy (Δ w) := by
  have hf' : density f ≤ density w := expect_le_expect fun z _ => hf z
  linarith only [density_self_bound w, hf']

theorem dense_bound {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hcount : ∀ d : ZMod q → ℝ, (∀ z, 0 ≤ d z ∧ d z ≤ 1) →
      c/4 ≤ ShortGT.avg q d → v ≤ ShortGT.apCount 3 q d)
    {d : ZMod q → ℝ} (hd : ∀ z, 0 ≤ d z ∧ d z ≤ 1) :
    v * density d ≤ countAP d + v*c/4 := by
  by_cases h : c/4 ≤ density d
  · have hle : density d ≤ 1 := expect_le univ_nonempty fun z _ => (hd z).2
    have hge := hcount d hd ((avg_eq d).symm ▸ h)
    rw [apCount_eq] at hge
    linarith only [hge, mul_le_mul_of_nonneg_left hle hv.le, mul_nonneg hv.le hc.le]
  · linarith only [count_nonneg (fun z => (hd z).1),
      mul_le_mul_of_nonneg_left (lt_of_not_ge h).le hv.le]

end Roth

open Roth

theorem avg_density_le_two {q : ℕ} [NeZero q] {ι : Type*} {Ω : Finset ι}
    {w : ι → ZMod q → ℝ} (he : (𝔼 i ∈ Ω, energy (Δ (w i))) ≤ 1/2) :
    (𝔼 i ∈ Ω, density (w i)) ≤ 2 := by
  rcases Ω.eq_empty_or_nonempty with hΩ | hΩ
  · rw [hΩ, expect_empty]
    norm_num
  have h := expect_le_expect (s := Ω) fun i _ => density_self_bound (w i)
  rw [expect_add_distrib, expect_const hΩ] at h
  linarith

theorem local_roth (c : ℝ) (hc : 0 < c) :
    ∃ (v ε : ℝ) (q₀ : ℕ), 0 < v ∧ 0 < ε ∧
      ∀ (q : ℕ) [NeZero q], q.Prime → q₀ ≤ q →
      ∀ {ι : Type*} (Ω : Finset ι) (w F : ι → ZMod q → ℝ),
        (∀ i ∈ Ω, ∀ z, 0 ≤ F i z ∧ F i z ≤ w i z) →
        c ≤ (𝔼 i ∈ Ω, density (F i)) →
        (𝔼 i ∈ Ω, energy (Δ (w i))) ≤ ε →
        (𝔼 i ∈ Ω, errP (w i)) ≤ ε →
        (𝔼 i ∈ Ω, errT (w i)) ≤ ε →
        (𝔼 i ∈ Ω, traceSix (w i)) ≤ ε →
        (𝔼 i ∈ Ω, signedP (w i) (F i)) ≤ ε →
        (𝔼 i ∈ Ω, signedT (w i) (F i)) ≤ ε →
        v ≤ (𝔼 i ∈ Ω, countAP (F i)) := by
  obtain ⟨v, Q, hv, hv'⟩ := ShortGT.varnavides 3 rfl (c/4) (by positivity)
  obtain ⟨σ, l, j, hσ, hσ', hl, hj, hg⟩ := good_penalty hc hv
  obtain ⟨η, hη, hm⟩ := dense_fourier hσ
  let τ := min η (min (σ^4) (σ^6))
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨B, hB, hb⟩ := bad_penalty hc hv hl hj hτ
  refine ⟨v*c/4, (v*c/4)/(l+j+4*B), max 3 Q, by positivity, by positivity, ?_⟩
  intro q _ hp hq ι Ω w F hF hx he hr hs hu hP hT
  have hq' : 2 < q := (le_max_left _ _).trans hq
  have hvq := hv' q hp ((le_max_right _ _).trans hq)
  refine average_transfer hc hv hl hj hB ?_ hx he hr hs hu hP hT
  intro i hi
  have hf := hF i hi
  have hf₀ := fun z => (hf z).1
  have hfw := fun z => (hf z).2
  have hw := fun z => (hf z).1.trans (hf z).2
  have he₀ := energy_nonneg (Δ (w i))
  have hr₀ : 0 ≤ errP (w i) := expect_nonneg fun _ _ => sq_nonneg _
  have hs₀ : 0 ≤ errT (w i) := expect_nonneg fun _ _ => sq_nonneg _
  have hu₀ := traceSix_nonneg hw
  by_cases h : τ ≤ energy (Δ (w i)) + traceSix (w i)
  · exact hb he₀ hr₀ hs₀ hu₀ h (density_bound hfw) (count_nonneg hf₀)
      (signedP_lower hf) (signedT_lower hf)
  · have heτ : energy (Δ (w i)) ≤ τ := by linarith
    have huτ : traceSix (w i) ≤ τ := by linarith
    obtain ⟨d, hd, hfd⟩ := hm q (w i) (F i) (heτ.trans (min_le_left _ _)) hf
    have h4 := heτ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h6 := huτ.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨h1, h2, h3⟩ := good_estimates hp hq' hσ hσ' hf₀ hfw
      (fun z => (hd z).1) (fun z => (hd z).2) h4 h6 hfd
    have hlower := hg (energy_nonneg (F i-d)) h1 h2 h3 (dense_bound hc hv hvq hd)
    exact hlower.trans (le_add_of_nonneg_right (mul_nonneg hB.le
      (add_nonneg (add_nonneg (add_nonneg he₀ hr₀) hs₀) hu₀)))

end ShortAP
