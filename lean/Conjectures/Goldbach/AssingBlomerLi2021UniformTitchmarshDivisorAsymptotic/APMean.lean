import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanProjection

/-! The full-period correlation after removing the low conductors.
The second removal fixes the high-conductor coefficients. -/
namespace TDAP.Mean
open Finset
noncomputable section

variable {a : ℤ} {q₁ q₂ n₁ n₂ : ℕ}

theorem ker_sum (z : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ha₁ : q₁.Coprime a.natAbs) (ha₂ : q₂.Coprime a.natAbs)
    (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂) :
    (∑ m ∈ range (q₁.lcm q₂), ker z a q₁ (m*n₁) * ker z a q₂ (m*n₂)) =
      ((q₁.lcm q₂).totient:ℝ) / ((q₁.totient:ℝ)*q₂.totient) *
        ∑ d ∈ (q₁.gcd q₂).divisors.filter (fun d => z < d), coeff n₁ n₂ d := by
  let I := range (q₁.lcm q₂)
  let c := ((q₁.lcm q₂).totient:ℝ) / ((q₁.totient:ℝ)*q₂.totient)
  let F := coeff n₁ n₂
  have hleft (w : ℕ) (hw : w ∣ q₂) :
      (∑ m ∈ I, ker z a q₁ (m*n₁) * atom a q₂ w (m*n₂)) =
        c * common (tail z F) q₁ w := by
    apply ker_left hq₁ ha₁ z n₁ w I F (fun m => atom a q₂ w (m*n₂)) c
    intro v hv
    have hp := Nat.gcd_pos_of_pos_left w (Nat.pos_of_dvd_of_pos hv hq₁)
    rw [common, show F = coeff n₁ n₂ from rfl, sum_coeff n₁ n₂ _ hp]
    exact atom_sum hq₁ hq₂ ha₁ ha₂ hn₁ hn₂ hv hw
  have hright (w : ℕ) (hw : w ∣ q₂) :
      (∑ m ∈ I, atom a q₂ w (m*n₂) * ker z a q₁ (m*n₁)) =
        c * common (tail z F) w q₁ := by
    rw [common_comm, ← hleft w hw]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hh := ker_left hq₂ ha₂ z n₂ q₁ I (tail z F)
    (fun m => ker z a q₁ (m*n₁)) c hright
  rw [common_comm] at hh
  refine Eq.trans (Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) hh) ?_
  rw [common, sum_filter]
  apply congrArg (c * ·)
  apply sum_congr rfl
  intro d _
  by_cases hd : z < d <;> simp [tail,hd,F]

theorem abs_ker_sum_le (z : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ha₁ : q₁.Coprime a.natAbs) (ha₂ : q₂.Coprime a.natAbs)
    (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂) :
    |∑ m ∈ range (q₁.lcm q₂), ker z a q₁ (m*n₁) * ker z a q₂ (m*n₂)| ≤
      ((q₁.lcm q₂).totient:ℝ) / ((q₁.totient:ℝ)*q₂.totient) *
        ∑ d ∈ (q₁.gcd q₂).divisors.filter (fun d => z < d),
          ∑ h ∈ d.divisors, if (h:ℤ) ∣ (n₁:ℤ) - n₂ then (h:ℝ) else 0 := by
  have hp : 0 ≤ ((q₁.lcm q₂).totient:ℝ) / ((q₁.totient:ℝ)*q₂.totient) := by positivity
  rw [ker_sum z hq₁ hq₂ ha₁ ha₂ hn₁ hn₂, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun d _ => abs_coeff_le n₁ n₂ d)) hp

theorem abs_ker_mean_le (z : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ha₁ : q₁.Coprime a.natAbs) (ha₂ : q₂.Coprime a.natAbs)
    (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂) :
    |(∑ m ∈ range (q₁.lcm q₂), ker z a q₁ (m*n₁) * ker z a q₂ (m*n₂)) / ((q₁.lcm q₂):ℝ)| ≤
      1 / ((q₁.totient:ℝ)*q₂.totient) *
        ∑ d ∈ (q₁.gcd q₂).divisors.filter (fun d => z < d),
          ∑ h ∈ d.divisors, if (h:ℤ) ∣ (n₁:ℤ) - n₂ then (h:ℝ) else 0 := by
  have hp := Nat.cast_nonneg (α:=ℝ) (q₁.lcm q₂)
  rw [abs_div, abs_of_nonneg hp]
  refine (div_le_div_of_nonneg_right (abs_ker_sum_le z hq₁ hq₂ ha₁ ha₂ hn₁ hn₂) hp).trans ?_
  rw [mul_div_right_comm, div_right_comm]
  apply mul_le_mul_of_nonneg_right
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le (q₁.lcm q₂)) hp
  · apply sum_nonneg
    intro d _
    apply sum_nonneg
    intro h _
    split <;> positivity

end
end TDAP.Mean
