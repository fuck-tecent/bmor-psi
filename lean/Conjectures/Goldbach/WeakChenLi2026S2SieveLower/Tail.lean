import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCert

/-! Loss for long initial segments. The only finite computations are 93 or
123 terms of a one-dimensional sum, each bounded by a rational number. -/

open Finset
namespace Wang2.Tail

private theorem log_of_series {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r - 1/10^10)
    (h : x ≤ ∑ i ∈ range 12, (r - 1/10^10)^i / (i.factorial : ℝ)) :
    Real.log x + 1/10^10 ≤ r := by
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp hx]
  exact h.trans (Real.sum_le_exp_of_nonneg hr 12)

theorem bound {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    (hm : Measure P x w 0.16182)
    (h : ∀ s ∈ Fs, s ⊆ P ∧ 8 ≤ s.card ∧ Even s.card ∧
      ∃ p ∈ s, (∀ q ∈ s, x p ≤ x q) ∧
        let t := x p
        let Δ := 0.58002 - ∑ q ∈ s, x q - 2*t
        0 ≤ Δ ∧ 2*Δ ≤ t - 0.0172 ∧
          F s ≤ (∏ q ∈ s, w q) * ((4.01*(Δ/t)+0.009)/(2*t))) :
    (∑ s ∈ Fs, F s) ≤ 0.0028 := by
  refine (grid_cert (θ := 0.58002) hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 172 2243 123 (by norm_num) (by decide)
    ?_ (by norm_num) ?_ ?_ ?_).trans ?_
  · exact log_of_series (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial])
  · rw [edge_nat]; norm_num
  · rw [edge_nat]; norm_num
  · rw [show ((172:ℕ):ℝ)/10000 = 0.0172 by norm_num]
    exact h
  · have hc : ticks 172 2243 123 ≤ 27322927 := by decide +kernel
    have hc' : (ticks 172 2243 123:ℝ) ≤ 27322927 := by exact_mod_cast hc
    linarith


theorem bound_small {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    (hm : Measure P x w 0.15501)
    (h : ∀ s ∈ Fs, s ⊆ P ∧ 8 ≤ s.card ∧ Even s.card ∧
      ∃ p ∈ s, (∀ q ∈ s, x p ≤ x q) ∧
        let t := x p
        let Δ := 0.58002 - ∑ q ∈ s, x q - 2*t
        0 ≤ Δ ∧ 2*Δ ≤ t - 0.0172 ∧
          F s ≤ (∏ q ∈ s, w q) * ((4.01*(Δ/t)+0.009)/(2*t))) :
    (∑ s ∈ Fs, F s) ≤ 0.0024 := by
  refine (grid_cert (θ := 0.58002) hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 172 2200 123 (by norm_num) (by decide)
    ?_ (by norm_num) ?_ ?_ ?_).trans ?_
  · exact log_of_series (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial])
  · rw [edge_nat]; norm_num
  · rw [edge_nat]; norm_num
  · rw [show ((172:ℕ):ℝ)/10000 = 0.0172 by norm_num]
    exact h
  · have hc : ticks 172 2200 123 ≤ 23256643 := by decide +kernel
    have hc' : (ticks 172 2200 123:ℝ) ≤ 23256643 := by exact_mod_cast hc
    linarith


theorem bound_alt {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    (hm : Measure P x w 0.16182)
    (h : ∀ s ∈ Fs, s ⊆ P ∧ 8 ≤ s.card ∧ Even s.card ∧
      ∃ p ∈ s, (∀ q ∈ s, x p ≤ x q) ∧
        let t := x p
        let Δ := 0.57902 - ∑ q ∈ s, x q - 2*t
        0 ≤ Δ ∧ 2*Δ ≤ t - 0.0232 ∧
          F s ≤ (∏ q ∈ s, w q) * ((4.01*(Δ/t)+0.009)/(2*t))) :
    (∑ s ∈ Fs, F s) ≤ 0.001 := by
  refine (grid_cert (θ := 0.57902) hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 232 1944 93 (by norm_num) (by decide)
    ?_ (by norm_num) ?_ ?_ ?_).trans ?_
  · exact log_of_series (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial])
  · rw [edge_nat]; norm_num
  · rw [edge_nat]; norm_num
  · rw [show ((232:ℕ):ℝ)/10000 = 0.0232 by norm_num]
    exact h
  · have hc : ticks 232 1944 93 ≤ 8194299 := by decide +kernel
    have hc' : (ticks 232 1944 93:ℝ) ≤ 8194299 := by exact_mod_cast hc
    linarith

end Wang2.Tail
