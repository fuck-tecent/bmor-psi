import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalExpand

/-! Final mean for injective shifts. Reflect the summation about the target
before averaging, leaving the bounded test independent of the target. -/
noncomputable section
namespace ShortAP.Directional.Scheme
open Finset
open scoped BigOperators Classical

variable {m a b : ℕ} (p : Scheme m a b)

theorem testQuad_le {D : Vec m → ℤ → ℝ} (hd : p.Admissible D) (h k : ℤ)
    (l : Vec m) (y : ℤ) : |p.testQuad D h k l y| ≤ 81 := by
  have ht (v : Vec m) (z : ℤ) : |p.test D v z| ≤ 3 := by
    by_cases hv : v ∈ box m p.q
    · simpa only [test, ite_eq_left hv] using hd.1 v z
    · simp [test, hv]
  have hp (v : Vec m) (z : ℤ) : |p.testPair D h v z| ≤ 9 := by
    rw [testPair, abs_mul, show (9:ℝ) = 3 * 3 by norm_num]
    exact mul_le_mul (ht _ _) (ht _ _) (abs_nonneg _) (by norm_num)
  rw [testQuad, abs_mul, show (81:ℝ) = 9 * 9 by norm_num]
  exact mul_le_mul (hp _ _) (hp _ _) (abs_nonneg _) (by norm_num)

private theorem reflect_kernel (A B : ℤ → ℝ) {n : ℤ} (hn : n ∈ p.E) {h k : ℤ}
    (ha : ∀ x, x ∉ p.overlap h k → A x = 0) :
    (∑ x ∈ p.J, A x * B (n-x)) = ∑ y ∈ p.Y, A (n-y) * B y := by
  refine sum_of_injOn (fun x => n-x) (fun _ _ _ _ he => sub_right_injective he)
    (fun x hx => p.hsub n hn x hx) ?_ ?_
  · intro y _ hy
    have hm : n-y ∉ p.overlap h k := by
      intro hx
      apply hy
      exact ⟨n-y, (mem_filter.mp (mem_filter.mp hx).1).1, sub_sub_cancel n y⟩
    rw [ha _ hm, zero_mul]
  · intro x _
    rw [sub_sub_cancel]

private theorem kernel_cs {δ : ℝ} (hδ : 0 < δ) (A B : ℤ → ℝ)
    (hv : (∑ y ∈ p.Y, (A y)^2) ≤ δ^2 * p.Z) (hb : ∀ y, |B y| ≤ 81) :
    |∑ y ∈ p.Y, A y * B y| ≤ 1000*δ*p.Z := by
  have hb' : (∑ y ∈ p.Y, (B y)^2) ≤ 10*p.Z*81^2 := by
    calc
      _ ≤ ∑ _ ∈ p.Y, (81:ℝ)^2 := by
        refine sum_le_sum fun y _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
      _ = (p.Y.card : ℝ)*81^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right p.hY (sq_nonneg _)
  have hz := p.hZ
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs]
  calc
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq p.Y A B
    _ ≤ δ^2 * p.Z * (10*p.Z*81^2) :=
      mul_le_mul hv hb' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (δ*p.Z)]

theorem generic_last_abs {δ : ℝ} (hδ : 0 < δ) (hv : p.Variance δ)
    {D : Vec m → ℤ → ℝ} (hd : p.Admissible D) {l : Vec m} (hl : l ∈ box m p.q)
    {h k : ℤ} (hh : |h| ≤ (p.q:ℤ)) (hk : |k| ≤ (p.q:ℤ))
    (hi : Function.Injective (formsS2 p.A p.B p.r p.s l h k)) :
    |𝔼 n ∈ p.E, (∑ x ∈ p.J, p.last D n h k l x) / p.Z| ≤ 1000*δ := by
  by_cases ht : h ≠ 0 ∧ Function.Injective (p.pair h l)
  · let A := fun x => if x ∈ p.overlap h k then p.kernel l h k x else 0
    let B := p.testQuad D h k l
    have e (n : ℤ) (hn : n ∈ p.E) :
        (∑ x ∈ p.J, p.last D n h k l x) = ∑ y ∈ p.Y, A (n-y) * B y := by
      simp only [last_eq, ite_eq_left ht]
      exact p.reflect_kernel A B hn (h := h) (k := k) (fun _ hx => ite_eq_right hx)
    rw [← expect_div, expect_congr rfl e, abs_div, abs_of_pos p.hZ, div_le_iff₀ p.hZ,
      expect_sum_comm]
    simp_rw [← expect_mul]
    exact p.kernel_cs hδ (fun y => 𝔼 n ∈ p.E, A (n-y)) B (hv l hl h k hh hk hi)
      (p.testQuad_le hd h k l)
  · simp [last_eq, ht, expect_eq_sum_div_card, hδ.le]

theorem generic_last {δ : ℝ} (hδ : 0 < δ) (hv : p.Variance δ)
    {D : Vec m → ℤ → ℝ} (hd : p.Admissible D) {l : Vec m} (hl : l ∈ box m p.q)
    {h k : ℤ} (hh : |h| ≤ (p.q:ℤ)) (hk : |k| ≤ (p.q:ℤ))
    (hi : Function.Injective (formsS2 p.A p.B p.r p.s l h k)) :
    (𝔼 n ∈ p.E, (∑ x ∈ p.J, p.last D n h k l x) / p.Z) ≤ 1000*δ :=
  (le_abs_self _).trans (p.generic_last_abs hδ hv hd hl hh hk hi)

end ShortAP.Directional.Scheme
