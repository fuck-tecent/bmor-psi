import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfilePrice
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoSmooth
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryChar

/-! Return from signed orbital sums to the natural moduli of the
Kloosterman sum. The normalization is exact on the support of each weight. -/

noncomputable section
open Finset Dwork.Tau.Mean.Geom
open scoped Classical
namespace TDAP.Geo.Grid

theorem target_smooth :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {T Y E Λ : ℝ} {l : ℕ} {σ : ℤ},
      0 < T → 0 < Y → 0 ≤ E → 1 ≤ Λ → (l:ℝ)/T ≤ Λ → |σ| = 1 →
      ∀ (S : Finset ℕ) (B : ℕ → ℝ → ℂ),
      (∀ n ∈ S, (n:ℝ)/Y ≤ Λ) →
      (∀ n ∈ S, Function.support (B n) ⊆ Set.Icc (1/2:ℝ) 3) →
      (∀ n ∈ S, ContDiff ℝ 4 (B n)) →
      (∀ n ∈ S, ∀ z : ℝ, ∀ i : ℕ, i ≤ 4 → ‖iteratedDeriv i (B n) z‖ ≤ E * Λ^i) →
      ∀ n ∈ S, Smooth univ (target B T Y l σ n) (Cs * E * Λ^4) := by
  obtain ⟨Cs, hCs, h⟩ := geo_smooth
  refine ⟨Cs, hCs, ?_⟩
  intro T Y E Λ l σ hT hY hE hΛ hl hσ S B hn hb hc hd n hns
  have ha : |((l:ℤ):ℝ)/T| ≤ Λ := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact hl
  have ha' : |((σ*(n:ℤ):ℤ):ℝ)/Y| ≤ Λ := by
    rw [abs_div, abs_of_pos hY, ← Int.cast_abs, abs_mul, hσ, one_mul, Nat.abs_cast,
      Int.cast_natCast]
    exact hn n hns
  exact Smooth.start (h hE hΛ ha ha' (hb n hns) (hc n hns) (hd n hns))

theorem recover {R s H : ℕ} (hR : 2 ≤ R) (A : ZMod H → Prop) {T Y C : ℝ}
    (hC : 0 < C) (l σ : ℤ) (S : Finset ℕ) (B : ℕ → ℝ → ℂ)
    (hs : ∀ n ∈ S, Function.support (B n) ⊆ Set.Icc (1/2:ℝ) 3) :
    integralSum (crossSet R s H A C) S (coeff R C l σ) (fun c => (c:ℝ)/C)
        (line T Y l σ (target B T Y l σ) (win (-10) 10) (win 0 width)) =
      ((C * Real.sqrt R * width : ℝ):ℂ) *
        ∑ t ∈ (Icc 1 ⌊3*C⌋₊).filter (fun t : ℕ => s ∣ t ∧ R.Coprime t ∧ A (t:ZMod H)),
          ∑ n ∈ S, K R l (σ*n) t * B n ((t:ℝ)/C) / ((t:ℝ) * Real.sqrt R : ℝ) := by
  unfold integralSum
  rw [crossSet_nat hC R s H A _ ?_,mul_sum]
  · refine sum_congr rfl fun t ht => ?_
    have htpos : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
    have hRpos : 0 < R := by omega
    have hr : (Real.sqrt R : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (show 0 < (R:ℝ) by positivity)).ne'
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [win_exact _ _ _ _ _ _ (hs n hn)]
    unfold coeff
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    push_cast
    field_simp
  · intro t ht
    refine sum_eq_zero fun n hn => ?_
    rw [win_exact _ _ _ _ _ _ (hs n hn)]
    have he : B n ((t:ℝ)/C) = 0 := by by_contra h; exact ht (hs n hn h)
    rw [he,zero_mul,mul_zero]

end TDAP.Geo.Grid
end
