import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Two074

-- Fixed-residue adaptation of TwoPower.
namespace Pascal.Two

open Finset Goldbach.Dyadic2k.HighModulus
open scoped BigOperators

theorem rectangle_bound_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a q u l₁ r₁ l₂ r₂ : ℕ, 0 < q → a.Coprime q →
      |∑ v₁ ∈ Ioc l₁ r₁, ∑ v₂ ∈ Ioc l₂ r₂, hbKernel a q (u*v₁*v₂)| ≤
        C * (q : ℝ) ^ (1/2 + ε) := by
  let α := ε / 4
  have hα : 0 < α := by positivity
  obtain ⟨M, hM, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow α hα
  let B := 1 + 1 / α
  have hB : 0 < B := by unfold B; positivity
  refine ⟨35 * M^2 * B^2, by positivity, fun a q u l₁ r₁ l₂ r₂ hq ha => ?_⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hqpos : (0 : ℝ) < q := by linarith
  let t := (q : ℝ) ^ α
  have ht : 1 ≤ t := Real.one_le_rpow hq' hα.le
  have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq'
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  rw [show Real.log t = α * Real.log q from Real.log_rpow hqpos _] at hlog
  have hlog' : Real.log (q : ℝ) ≤ t / α := (le_div_iff₀ hα).mpr (by linarith)
  have hBt : B*t = t+t/α := by unfold B; ring
  have hlog'' : 1+Real.log (q : ℝ) ≤ B*t := by rw [hBt]; linarith
  have hdiv' : (q.divisors.card : ℝ) ≤ M*t := hdiv q hq
  have hnn : 0 ≤ (q : ℝ) := hqpos.le
  have ht4 : t^4 = (q : ℝ)^ε := by
    rw [show t^4 = (q : ℝ)^(α*(4 : ℝ)) from (Real.rpow_mul_natCast hnn _ _).symm]
    congr 1
    dsimp [α]
    ring
  calc
    _ ≤ 35 * (q.divisors.card : ℝ)^2 * (1+Real.log q)^2 * Real.sqrt q :=
      rectangle_bound a q u l₁ r₁ l₂ r₂ hq ha
    _ ≤ 35 * (M*t)^2 * (B*t)^2 * Real.sqrt q := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hdiv' 2
      have h2 := pow_le_pow_left₀ (show 0 ≤ 1+Real.log q by positivity) hlog'' 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
          (by positivity)) (Real.sqrt_nonneg _)
    _ = (35*M^2*B^2) * (Real.sqrt q * t^4) := by ring
    _ = _ := by rw [ht4, Real.sqrt_eq_rpow, ← Real.rpow_add hqpos]

end Pascal.Two
