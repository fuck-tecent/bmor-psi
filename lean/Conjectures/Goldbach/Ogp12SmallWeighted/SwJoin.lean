import Mathlib
import Conjectures.Goldbach.Ogp12SmallWeighted.SwFirst
import Conjectures.Goldbach.Ogp12SmallWeighted.SwSecond
import Conjectures.Goldbach.Ogp12SmallWeighted.SwEnd
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Endpoint
import Conjectures.Goldbach.Ogp12SmallPrimes.Mertens

/- Use the modulus one specialization to control the Euler product.
   The endpoint estimate follows the error budget of jaan1025 in
   Ogp12DiagonalWeighted.Endpoint (23bd594d4), uniformly in b. -/
namespace Ogp12WeightedUniform
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset Filter
noncomputable section

theorem uniform_psi : UniformPsi := by
  intro E
  refine ⟨4, ?_⟩
  have hθ : (0 : ℝ) < 1 / 8 := by norm_num
  have hc := Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.typeI_coefficient_saving
    (Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.series_saving (Nat.cast_nonneg (α := ℝ) E) (Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.root_mertens _)) le_rfl hθ
  filter_upwards [log_large 25, Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.normalizer_bound le_rfl hθ hc] with X hl hh
  intro b hb hbX
  have h := hh b hb (by simpa only [Real.rpow_natCast] using hbX) 1 (by simp [moduli])
  have hn : (1 : ℝ) ≤ Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.parityScale b 1 := by exact_mod_cast Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.parityScale_pos b 1
  have hL : 0 ≤ Real.log X := by linarith
  simp only [Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.normalizer, Nat.totient_one, Nat.cast_one, mul_one, div_one, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.parityScale b 1))] at h
  calc
    psi 1 b 1 ≤ |psi 1 b 1| := le_abs_self _
    _ ≤ (Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse.parityScale b 1 : ℝ) * |psi 1 b 1| :=
      le_mul_of_one_le_left (abs_nonneg _) hn
    _ ≤ 25 * Real.log X ^ 3 := h
    _ ≤ Real.log X ^ 4 := by
      rw [pow_succ (Real.log X) 3, mul_comm 25]
      exact mul_le_mul_of_nonneg_left hl (pow_nonneg hL _)

theorem uniform_endpoint {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hi : UniformFirst θ) (hii : UniformSecond θ) : UniformEndpoint θ := by
  intro E j
  filter_upwards [eventually_ge_atTop 4, log_large 3, cost_negligible 1 1 hθ' (j + 1),
    hi E (j + 1), hii E (j + 1)] with X hx hl he hi' hii'
  intro b hb hbX c
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  refine (endpoint_budget one_pos hb hx (by linarith) hθ hθ' c).trans
    ((add_le_add he (add_le_add (hi' b hb hbX c) (hii' b hb hbX c))).trans ?_)
  rw [pow_succ]
  field_simp
  linarith

end
end Ogp12WeightedUniform
