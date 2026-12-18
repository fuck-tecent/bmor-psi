import Conjectures.TriangleLogSaving.SF9.Assembly
import Main

/- S-F9. For small square divisors use finite Fourier orthogonality,
   a gcd parametrization and spacing of reduced fractions. For the
   large divisors apply Mellin analysis and a weighted mean value
   estimate. The split and analytic strategy are inspired by
   O. Gorodetsky, K. Matomäki, M. Radziwiłł and B. Rodgers,
   https://arxiv.org/abs/2006.04060.

   The pinned grh_show_term Main supplies riemannHypothesis,
   due to Levent Alpöge with Claude. Verified community inputs
   are given below with contributor and upstream revision.

   OeisLindelofFromRh by catalogue-admin at 06570219b9
   WeightedMoment84.plancherel by fboostr at 8d4cfd2689
   MontgomeryVaughan1974 by STARDUSTLC666 at 3c520b453c
   Saffari-Vaughan transfer by Haor at 2011d4c9fc
   Sf9Cut2 by KamyuRuri at 532f1d8d78 -/

theorem Conjectures.TriangleLogSaving.SF9 : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ (Z u : ℝ) (a : ℕ),
 2 ≤ Z → 0 < u → u ≤ Z → 1 ≤ a →
 let J := fun (x : ℝ) => Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊
 let B := u^(1/4:ℝ)+u/Z^(39/100:ℝ)
 Summable (fun d : ℕ => c a d/(d:ℝ)) ∧
 (∫ x in Set.Icc Z (2*Z), ((∑ n ∈ J x, (μ n)^2)-6*u/Real.pi^2)^2) ≤ Z*(C*B)^2 ∧
 (u ≤ Z/4 → (∫ x in Set.Icc (Z/2) Z, ((∑ n ∈ J x, v a n)-u*m a)^2)
    ≤ (Z/2)*(C*(a:ℝ)^ξ*B)^2)) := by
  exact SquareWindow.finish (SquareWindow.int_estimate riemannHypothesis)
