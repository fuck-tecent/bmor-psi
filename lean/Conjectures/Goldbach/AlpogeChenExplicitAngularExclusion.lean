import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeChenExplicitAngularExclusion.Core

private lemma angularZetaNonzero :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne1 hz
  have hnt : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
        Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat,
        Complex.add_im, Complex.natCast_im, Complex.one_im]
      ring
    have hneg : (-2 * ((n : ℝ) + 1)) ≤ -2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    linarith
  have hhalf := riemannHypothesis s hz hnt hne1
  linarith


theorem Conjectures.Goldbach.AlpogeChenExplicitAngularExclusion : (by
  classical
  exact
    ∀ (N : ℕ) (b : ℝ), Even N → (4600 : ℝ) ≤ Real.log (N : ℝ) →
      (1997/2000 : ℝ) ≤ b → b ≤ (2499/2500 : ℝ) →
      let S := ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let bad := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧
          p + r*q = N ∧ (q : ℝ)^b < (r : ℝ)
      (bad.card : ℝ) ≤ ((20 : ℝ)*(1-b)/b+1/10000)*S*(N : ℝ)/(Real.log (N : ℝ))^2) := by
  intro N b he hL hb hb'
  apply ExplicitAngularProof.AngularExclusion.assembledBound _ N b he hL hb hb'
  exact ExplicitAngularProof.AngularExclusion.endpointFromPsiBounds
    (Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re)
    (Conjectures.Goldbach.RhSchoenfeldPsi angularZetaNonzero)
