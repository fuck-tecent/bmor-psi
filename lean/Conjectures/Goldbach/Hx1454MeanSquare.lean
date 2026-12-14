import Conjectures.Goldbach.Hx1454MeanSquare.Part045

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

theorem Conjectures.Goldbach.Hx1454MeanSquare : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    let R := fun n : ℕ => ∑ k ∈ Finset.Ico 1 n, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n-k)
    let term := fun (n q : ℕ) => (((ArithmeticFunction.moebius q : ℤ) : ℂ)^2 / (q.totient : ℂ)^2) *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q)
    let S := fun n : ℕ => (∑' q : ℕ+, term n q).re
    ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊, |R n - (n:ℝ)*S n|^2) ≤ C * x ^ (19/8 + ε)) := by
  classical
  intro hg R term S ε hε
  exact (HXMSEndpoint.paper_bounds hg hε).1
