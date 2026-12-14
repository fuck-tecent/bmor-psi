import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.DensityApprox
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.MomentPolynomial

open Finset Real
namespace Estermann

theorem density_polynomial (f : ℕ) : ∃ b c : ℝ, ∀ n : ℕ, 0 < n →
    4 * ∑ g ∈ f.divisors, 1/(g:ℝ) * logDensity (Real.sqrt n/g) =
      lead f * (log n)^2 + b * log n + c := by
  obtain ⟨v,w,hpoly⟩ := moment_polynomial
  let a := 6/Real.pi^2
  let bl := fun g : ℕ => 1/(g:ℝ) * (2*v - 4*a*log g)
  let cl := fun g : ℕ => 4*(1/(g:ℝ))*(a*(log g)^2-v*log g+w)
  refine ⟨∑ g ∈ f.divisors, bl g,∑ g ∈ f.divisors, cl g,fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcell (g : ℕ) (hg : g ∈ f.divisors) :
      4*(1/(g:ℝ)*logDensity (Real.sqrt n/g)) =
        a*(1/(g:ℝ))*(log n)^2 + bl g*log n + cl g := by
    have hg' : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hg
    change 4*(1/(g:ℝ)*(∑' r : ℕ, moebiusWeight r*
      (log (Real.sqrt n/g)-log r+eulerMascheroniConstant)^2)) = _
    rw [hpoly,log_div (sqrt_pos_of_pos hn').ne' hg'.ne',sqrt_eq_rpow, log_rpow hn']
    dsimp [a,bl,cl]; ring
  rw [mul_sum]
  calc
    _ = ∑ g ∈ f.divisors, (a*(1/(g:ℝ))*(log n)^2+bl g*log n+cl g) :=
      sum_congr rfl hcell
    _ = _ := by simp only [sum_add_distrib,← sum_mul,← mul_sum,lead,a]

end Estermann
