import Conjectures.Goldbach.Hx1454Exceptions.Part045

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

theorem Conjectures.Goldbach.Hx1454Exceptions : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    let bad := fun n : ℕ => Even n ∧ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n
    ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (((Finset.Icc 4 ⌊X⌋₊).filter bad).card:ℝ) ≤ C * X ^ (3/8 + ε)) := by
  classical
  intro hg bad ε hε
  exact (HXEXEndpoint.paper_bounds hg hε).2
