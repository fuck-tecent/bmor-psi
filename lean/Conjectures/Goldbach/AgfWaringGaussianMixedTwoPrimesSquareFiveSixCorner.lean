import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AgfWaringGaussianMixedTwoPrimesSquareFiveSixCorner : (by
  classical
  exact
    let isQ1OddPrime : GaussianInt → Prop := fun p =>
      0 < p.re ∧ 0 < p.im ∧ Odd (p.re + p.im) ∧ Prime p
    let isOctOddPrime : GaussianInt → Prop := fun q =>
      0 < q.im ∧ q.im < q.re ∧ Odd (q.re + q.im) ∧ Prime q
    ¬ ∃ p₁ p₂ q : GaussianInt,
      isQ1OddPrime p₁ ∧ isQ1OddPrime p₂ ∧ isOctOddPrime q ∧
      p₁ + p₂ + q ^ 2 = ⟨5, 6⟩) := by
  intro isQ isO
  rintro ⟨p,r,q,⟨hp,hp',⟨u,hu⟩,_⟩,⟨hr,hr',⟨v,hv⟩,_⟩,⟨hq,hq',_⟩,he⟩
  have a := congrArg Zsqrtd.re he
  have b := congrArg Zsqrtd.im he
  simp [pow_two] at a b
  have h1 : 3 ≤ p.re + p.im := by omega
  have h2 : 3 ≤ r.re + r.im := by omega
  have h3 : 2 ≤ q.re := by omega
  nlinarith [mul_nonneg (show 0 ≤ q.re-q.im-1 by omega) (show 0 ≤ q.re+q.im by omega),
    mul_nonneg (show 0 ≤ q.re-2 by omega) hq.le]
