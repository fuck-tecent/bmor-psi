import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourClassAnchoredPrimeLaplaceLimit.PartialSums
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourClassAnchoredPrimeLaplaceLimit.Weighted

open FourClassLaplace

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourClassAnchoredPrimeLaplaceLimit : (by
  classical
  exact
    let ap4 := ∀ r : (ZMod 4)ˣ,
      Filter.Tendsto (fun x : ℝ =>
        (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod 4) = (r : ZMod 4)),
           ArithmeticFunction.vonMangoldt n)/x)
        Filter.atTop (nhds (1/2 : ℝ))
    ap4 → ∀ r : (ZMod 4)ˣ,
      let f := fun (x : ℝ) (n : ℕ) =>
        if n.Prime ∧ (n : ZMod 4) = (r : ZMod 4) then
          Real.sqrt (n : ℝ)*Real.log (n : ℝ)*(1-(n : ℝ)^(-79/32 : ℝ))*Real.exp (-(n : ℝ)/x)
        else 0
      (∀ x : ℝ, 0 < x → Summable (f x)) ∧
      Filter.Tendsto (fun x : ℝ => (∑' n : ℕ, f x n)/x^(3/2 : ℝ))
        Filter.atTop (nhds (Real.sqrt Real.pi/4))) := by
  classical
  intro ap4 hAP r f
  let a := fun n => primeTerm r n - loss r n
  have ha (n : ℕ) : 0 ≤ a n := by
    by_cases hn : n=0
    · subst n; simp [a,loss,primeTerm]
    have ht := Real.rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ n by exact_mod_cast (Nat.pos_of_ne_zero hn))
      (show (-79/32:ℝ) ≤ 0 by norm_num)
    exact sub_nonneg.mpr (mul_le_of_le_one_right (prime_nonneg r n) ht)
  have h0 : a 0 = 0 := by simp [a,loss,primeTerm]
  have h := weighted a ha h0 (anchored_limit r (prime_limit r (hAP r)))
  have hf : f = fun (x : ℝ) (n : ℕ) => Real.sqrt n*a n*Real.exp (-(n:ℝ)/x) := by
    funext x n
    dsimp only [f,a,loss,primeTerm]
    split_ifs <;> ring
  rw [hf]
  exact h
