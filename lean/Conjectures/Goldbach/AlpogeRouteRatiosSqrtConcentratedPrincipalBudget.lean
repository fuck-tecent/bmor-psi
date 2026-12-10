import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Main

/- 使用锁定版 Alpöge 的 grh_show_term 中 LFunction_ne_zero_of_half_lt_re及题库的 RhSchoenfeldPsi，与 34052352 版主特征端点相同。 -/

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(sinc u)^2
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (count N) ∧
      |(∑' p : ℕ × ℕ, count N p) -
        (Real.pi/8)*(N : ℝ)^2*(∫ u in Set.Ioi (0 : ℝ), u^2*w u)| /
          ((N : ℝ)*(N.totient : ℝ)) ≤ 1/1024) := by
  apply ConcentratedBudget.conclusion
  exact Conjectures.Goldbach.RhSchoenfeldPsi (fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)))
