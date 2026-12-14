import Mathlib

/-! Combining the three contributions on an orbit by Cauchy-Schwarz. -/

noncomputable section
namespace TFI
open Real Finset
open scoped BigOperators

variable {ι : Type} [Fintype ι] [Nonempty ι]

private lemma mean_sq (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, f i ^ 2 := by
  simpa only [one_mul,one_pow,expect_const univ_nonempty] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ => 1) f

private lemma mean_sqrt_sq {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (𝔼 i, √(f i))^2 ≤ 𝔼 i, f i := by
  simpa only [Real.sq_sqrt (hf _)] using mean_sq (fun i => √(f i))

private lemma triple_sq {x y z t : ℝ} (hx : 0 ≤ x) (h : x ≤ y+z+t) :
    x^2 ≤ 3*(y^2 + z^2 + t^2) := by
  refine le_trans (pow_le_pow_left₀ hx h 2) ?_
  nlinarith only [sq_nonneg (y-z),sq_nonneg (z-t),sq_nonneg (t-y)]

theorem orbit_average {q D : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D)
    {a c v : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, 0 ≤ v i)
    (h : q * D ≤ 𝔼 i, (√q * √(a i) + c i * √(a i) +
      √q * (√(c i) * √(3 * √(v i) + 100 * a i / √q)))) :
    (q*D)^2 ≤ 3 * (q * (𝔼 i, a i) + (𝔼 i, c i ^ 2) * (𝔼 i, a i) +
      q * √(𝔼 i, c i ^ 2) * (3 * √(𝔼 i, v i) + 100 * (𝔼 i, a i) / √q)) := by
  let b (i : ι) := 3 * √(v i) + 100 * a i / √q
  have hb (i : ι) : 0 ≤ b i := by
    unfold b
    have := ha i
    positivity
  have hs : (𝔼 i, b i) ≤ 3 * √(𝔼 i, v i) + 100 * (𝔼 i, a i) / √q := by
    simp only [b,div_eq_mul_inv,expect_add_distrib,← expect_mul,← mul_expect]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (mean_sqrt_sq hv))
      (by norm_num)) le_rfl
  have h1 : (𝔼 i, √q * √(a i))^2 ≤ q * (𝔼 i, a i) := by
    rw [← mul_expect,mul_pow,Real.sq_sqrt hq]
    exact mul_le_mul_of_nonneg_left (mean_sqrt_sq ha) hq
  have h2 : (𝔼 i, c i * √(a i))^2 ≤ (𝔼 i, c i ^ 2) * (𝔼 i, a i) := by
    simpa only [Real.sq_sqrt (ha _)] using
      expect_mul_sq_le_sq_mul_sq univ c (fun i => √(a i))
  have h3 : (𝔼 i, √q * (√(c i) * √(b i)))^2 ≤
      q * √(𝔼 i, c i ^ 2) * (3 * √(𝔼 i, v i) + 100 * (𝔼 i, a i) / √q) := by
    rw [← mul_expect,mul_pow,Real.sq_sqrt hq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hq
    refine le_trans (expect_mul_sq_le_sq_mul_sq univ (fun i => √(c i)) (fun i => √(b i))) ?_
    simp only [Real.sq_sqrt (hc _),Real.sq_sqrt (hb _)]
    exact mul_le_mul (Real.le_sqrt_of_sq_le (mean_sq c)) hs (expect_nonneg fun i _ => hb i)
      (Real.sqrt_nonneg _)
  rw [expect_add_distrib,expect_add_distrib] at h
  exact (triple_sq (mul_nonneg hq hD) h).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by norm_num))

end TFI
