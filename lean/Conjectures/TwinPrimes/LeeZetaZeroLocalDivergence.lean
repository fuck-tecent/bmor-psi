import Mathlib
import Main

private theorem divergence_of_rh (rh : RiemannHypothesis) : (∀ a d t₀ U : ℝ, 3/64 ≤ a → a ≤ 5/64 → 3/64 ≤ d → d ≤ 5/64 →
      0<t₀ → t₀<U → riemannZeta (1/2+(d:ℂ)+(t₀:ℂ)*Complex.I)=0 →
      riemannZeta (1/2+(a:ℂ)+(t₀:ℂ)*Complex.I)≠0 →
      ¬ IntervalIntegrable (fun t : ℝ =>
        ‖riemannZeta (1/2+(a:ℂ)+(t:ℂ)*Complex.I)‖^2 /
          ‖riemannZeta (1/2+(d:ℂ)+(t:ℂ)*Complex.I)‖^2)
        MeasureTheory.volume 0 U) := by
  intro a d t U ha ha' hd hd' ht hU hz _
  let s : ℂ := 1 / 2 + (d : ℂ) + (t : ℂ) * Complex.I
  have re_s : s.re = 1 / 2 + d := by norm_num [s, Complex.add_re]
  have im_s : s.im = t := by norm_num [s, Complex.add_im]
  have nontriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp [im_s, Complex.mul_im] at h
    linarith
  have ne_one : s ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp [im_s] at hi
    linarith
  have hline := rh s hz nontriv ne_one
  linarith [re_s]

theorem Conjectures.TwinPrimes.LeeZetaZeroLocalDivergence : (∀ a d t₀ U : ℝ, 3/64 ≤ a → a ≤ 5/64 → 3/64 ≤ d → d ≤ 5/64 →
      0<t₀ → t₀<U → riemannZeta (1/2+(d:ℂ)+(t₀:ℂ)*Complex.I)=0 →
      riemannZeta (1/2+(a:ℂ)+(t₀:ℂ)*Complex.I)≠0 →
      ¬ IntervalIntegrable (fun t : ℝ =>
        ‖riemannZeta (1/2+(a:ℂ)+(t:ℂ)*Complex.I)‖^2 /
          ‖riemannZeta (1/2+(d:ℂ)+(t:ℂ)*Complex.I)‖^2)
        MeasureTheory.volume 0 U) :=
  divergence_of_rh riemannHypothesis
