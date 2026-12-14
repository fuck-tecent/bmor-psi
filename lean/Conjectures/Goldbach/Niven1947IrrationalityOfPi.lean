import Mathlib

-- The integral lemmas below are adapted from Mathlib Analysis/Real/Pi/Irrational.lean
-- (Bhavik Mehta), Apache-2.0. The final step is reworked to work with pi squared directly.
namespace NivenAux

open intervalIntegral MeasureTheory.MeasureSpace Set Real Filter
open scoped Nat

noncomputable def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

lemma I_zero (θ : ℝ) : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

lemma recursion' (θ : ℝ) (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma recursion (θ : ℝ) (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' θ (n + 1)]
  push_cast
  ring

lemma I_one (θ : ℝ) : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [Monoid.npow_succ, ← mul_assoc, recursion' θ 0, sub_mul, add_mul, mul_assoc _ (I 0 θ),
    I_zero]
  ring

lemma I_pos (n : ℕ) : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg (I_pos n).le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  have : |1 - x ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  bound [abs_cos_le_one]

/-- Normalised sequence `A n = I n θ * θ ^ (2n+1) / n!` satisfies a two-term recursion. -/
lemma A_rec (θ : ℝ) (n : ℕ) :
    I (n + 2) θ * θ ^ (2 * (n + 2) + 1) / ((n + 2)! : ℝ) =
      2 * (2 * n + 3) * (I (n + 1) θ * θ ^ (2 * (n + 1) + 1) / ((n + 1)! : ℝ)) -
        4 * θ ^ 2 * (I n θ * θ ^ (2 * n + 1) / (n ! : ℝ)) := by
  have h := recursion θ n
  have e1 : ((n + 2)! : ℝ) = (n + 2) * ((n + 1) * n !) := by
    push_cast [Nat.factorial_succ]; ring
  have e2 : ((n + 1)! : ℝ) = (n + 1) * n ! := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  rw [e1, e2]
  field_simp
  linear_combination (θ ^ (2 * n + 3)) * h

/-- Integer sequence; if `π ^ 2 = p / q` then `B n = q ^ n * A n` at `θ = π / 2`. -/
def B (p : ℤ) (q : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => 4 * q
  | n + 2 => 2 * (2 * n + 3) * q * B p q (n + 1) - p * q * B p q n

lemma B_eq (p : ℤ) (q : ℕ) (h : (q : ℝ) * (4 * (π / 2) ^ 2) = p) :
    ∀ n : ℕ, (B p q n : ℝ) =
      (q : ℝ) ^ n * (I n (π / 2) * (π / 2) ^ (2 * n + 1) / (n ! : ℝ))
  | 0 => by simp [B, I_zero]
  | 1 => by simp [B, I_one]; ring
  | n + 2 => by
      rw [B, A_rec]
      push_cast
      rw [B_eq p q h (n + 1), B_eq p q h n]
      linear_combination
        ((q : ℝ) ^ (n + 1) * (I n (π / 2) * (π / 2) ^ (2 * n + 1) / (n ! : ℝ))) * h

lemma not_irrational_exists_rep {x : ℝ} :
    ¬Irrational x → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ x = a / b := by
  rw [Irrational, not_not, mem_range]
  rintro ⟨q, rfl⟩
  exact ⟨q.num, q.den, q.pos, mod_cast (Rat.num_div_den _).symm⟩

theorem pi_sq_irrational : Irrational (π ^ 2) := by
  by_contra h'
  obtain ⟨p, q, hq, h⟩ := not_irrational_exists_rep h'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h4 : (q : ℝ) * (4 * (π / 2) ^ 2) = p := by
    rw [eq_div_iff hqR.ne'] at h
    linear_combination h
  have key := B_eq p q h4
  have hθ : 0 < π / 2 := pi_div_two_pos
  have hlim : Tendsto (fun n : ℕ => 2 * (π / 2) * (((q : ℝ) * (π / 2) ^ 2) ^ n / n !))
      atTop (nhds 0) := by
    simpa using
      (FloorSemiring.tendsto_pow_div_factorial_atTop ((q : ℝ) * (π / 2) ^ 2)).const_mul
        (2 * (π / 2))
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const one_pos).exists
  have hpos : (0 : ℝ) < B p q n := by
    rw [key n]
    have := I_pos n
    positivity
  have hle : (B p q n : ℝ) ≤ 2 * (π / 2) * (((q : ℝ) * (π / 2) ^ 2) ^ n / n !) := by
    rw [key n]
    have := I_le n
    have e : 2 * (π / 2) * (((q : ℝ) * (π / 2) ^ 2) ^ n / n !) =
        (q : ℝ) ^ n * (2 * (π / 2) ^ (2 * n + 1) / (n ! : ℝ)) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [e]
    gcongr
  have h1 : (B p q n : ℝ) < 1 := hle.trans_lt hn
  have a1 : (0 : ℤ) < B p q n := by exact_mod_cast hpos
  have a2 : B p q n < 1 := by exact_mod_cast h1
  omega

end NivenAux

open NivenAux in
theorem Conjectures.Goldbach.Niven1947IrrationalityOfPi : (
letI := Classical.propDecidable;
Irrational Real.pi ∧ Irrational (Real.pi ^ 2)
) := by
  exact ⟨pi_sq_irrational.of_pow 2, pi_sq_irrational⟩
