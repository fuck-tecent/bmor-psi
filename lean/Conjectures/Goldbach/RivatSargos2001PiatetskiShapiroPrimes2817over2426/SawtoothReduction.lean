import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Reduction
import Conjectures.Cuts.Task31e1f893f221331ee19710f3

namespace RivatSargos2001

open Finset Filter Real
noncomputable section

private def properWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0

private theorem properWeight_nonneg (n : ℕ) : 0 ≤ properWeight n := by
  by_cases h : n.Prime
  · simp [properWeight, h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [properWeight, h]

private theorem total_properWeight (X : ℕ) :
    ∑ n ∈ insert 0 (Ioc 0 X), properWeight n = Chebyshev.psi X - Chebyshev.theta X := by
  classical
  rw [sum_insert (by simp : 0 ∉ Ioc 0 X)]
  simp only [properWeight, ArithmeticFunction.map_zero, Nat.not_prime_zero, ite_false, sub_zero,
    zero_add, sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter]

/-- Removing all nonprime prime powers costs at most ψ(X)-θ(X), for any real
    sieve weight bounded by one and any finite subset of [0,X]. -/
theorem primePower_error_le_psi_sub_theta {X : ℕ} {S : Finset ℕ} (w : ℕ → ℝ)
    (hS : ∀ n ∈ S, n ≤ X) (hw : ∀ n ∈ S, |w n| ≤ 1) :
    |(∑ n ∈ S, ArithmeticFunction.vonMangoldt n * w n) -
      (∑ p ∈ S with p.Prime, Real.log p * w p)| ≤ Chebyshev.psi X - Chebyshev.theta X := by
  classical
  have heq : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * w n) -
      (∑ p ∈ S with p.Prime, Real.log p * w p) = ∑ n ∈ S, properWeight n * w n := by
    rw [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime <;> simp [properWeight, h, sub_mul]
  have hsub : S ⊆ insert 0 (Ioc 0 X) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_Ioc.mpr ⟨h, hS n hn⟩))
  rw [heq, ← total_properWeight]
  calc
    _ ≤ ∑ n ∈ S, |properWeight n * w n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, properWeight n := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_nonneg (properWeight_nonneg n)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw n hn) (properWeight_nonneg n)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => properWeight_nonneg n)

/-- A uniform o(X^γ) bound on the contribution of nonsimple prime powers.
    The sieve and the set of indices can both depend on X. -/
theorem primePower_error_small {γ : ℝ} (hg : 1 / 2 < γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ S, n ≤ X) → (∀ n ∈ S, |w n| ≤ 1) →
      |(∑ n ∈ S, ArithmeticFunction.vonMangoldt n * w n) -
        (∑ p ∈ S with p.Prime, Real.log p * w p)| ≤ ε * (X : ℝ)^γ := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (γ - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hg)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (C / ε))
  refine ⟨max 1 M, ?_⟩
  intro X hX S w hS hw
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hc := (div_le_iff₀ hε).mp (hM X ((le_max_right _ _).trans hX))
  calc
    _ ≤ Chebyshev.psi X - Chebyshev.theta X := primePower_error_le_psi_sub_theta w hS hw
    _ ≤ C * Real.sqrt X := hC X
    _ ≤ ((X : ℝ)^(γ - 1 / 2) * ε) * Real.sqrt X :=
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ = ε * (X : ℝ)^γ := by
      rw [Real.sqrt_eq_rpow, mul_comm ((X : ℝ)^_) ε, mul_assoc, ← Real.rpow_add hx]
      congr 2
      ring

/-- A von Mangoldt-weighted asymptotic passes to actual primes, including when the
    bounded multiplier and the summation support vary with the endpoint. -/
theorem weighted_prime_asymptotic_of_vonMangoldt {γ : ℝ} (hg : 1 / 2 < γ)
    (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (hS : ∀ X n, n ∈ S X → n ≤ X) (hw : ∀ X n, n ∈ S X → |w X n| ≤ 1)
    (hΛ : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |(∑ n ∈ S X, ArithmeticFunction.vonMangoldt n * w X n) - m X| ≤ ε * (X : ℝ)^γ) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |(∑ p ∈ S X with p.Prime, Real.log p * w X p) - m X| ≤ ε * (X : ℝ)^γ := by
  intro ε hε
  obtain ⟨N, hN⟩ := hΛ (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := primePower_error_small hg (ε / 2) (half_pos hε)
  refine ⟨max N K, ?_⟩
  intro X hX
  obtain ⟨hl, hu⟩ := abs_le.mp (hN X ((le_max_left _ _).trans hX))
  obtain ⟨el, eu⟩ := abs_le.mp (hK X ((le_max_right _ _).trans hX) (S X) (w X) (hS X) (hw X))
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu, el, eu]


/-- Adjacent differences of the centered sawtooth are bounded uniformly even at integer endpoints. -/
theorem abs_sawtooth_sub_le (u v : ℝ) :
    |(u - (⌊u⌋ : ℝ) - 1 / 2) - (v - (⌊v⌋ : ℝ) - 1 / 2)| ≤ 1 := by
  obtain hu := Int.floor_le u
  obtain hv := Int.floor_le v
  obtain hu' := Int.lt_floor_add_one u
  obtain hv' := Int.lt_floor_add_one v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end RivatSargos2001

namespace RivatSargos2001

open Finset

/-- Difference of the centered sawtooth evaluated at negative powers.
The minus signs implement the closed lower and open upper inverse endpoints. -/
noncomputable def sawDifference (γ : ℝ) (n : ℕ) : ℝ :=
  PSScratch.PSIndicator.saw (-(((n : ℝ) + 1)^γ)) -
  PSScratch.PSIndicator.saw (-((n : ℝ)^γ))

theorem abs_sawDifference_le (γ : ℝ) (n : ℕ) : |sawDifference γ n| ≤ 1 :=
  abs_sawtooth_sub_le _ _

theorem sampledFlag_sub_powerIncrement {c : ℝ} (hc : 1 < c) {p : ℕ} (hp : 1 ≤ p) :
    sampledFlag c p - powerIncrement (1/c) p = sawDifference (1/c) p := by
  classical
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hγ := one_div_pos.mpr hc0
  have hγ1 : 1/c ≤ 1 := (div_le_one hc0).mpr hc.le
  have h := PSScratch.PSIndicator.indicator_eq_increment_add_saw hγ hγ1 hp
  have hpred : PSScratch.PSIndicator.psWitness (1/c) p ↔ sampled c p := by
    simp [PSScratch.PSIndicator.psWitness, sampled, floorPower]
  rw [propext hpred] at h
  unfold sampledFlag powerIncrement sawDifference
  push_cast
  linarith only [h]

theorem primeDiscrepancy_eq_saw {c : ℝ} (hc : 1 < c) (X : ℕ) :
    primeDiscrepancy c (1/c) X =
    ∑ p ∈ range X with p.Prime, Real.log p * sawDifference (1/c) p := by
  classical
  rw [primeDiscrepancy, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp only [primeLog, ite_eq_left hp, sampledFlag_sub_powerIncrement hc hp.one_le]
  · simp [primeLog, hp]

def MangoldtSawEstimate (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ X ≥ K,
    |∑ n ∈ range X, ArithmeticFunction.vonMangoldt n * sawDifference γ n| ≤ ε*(X : ℝ)^γ

theorem count_of_mangoldt_saw {c : ℝ} (hc : 1 < c) (hc2 : c < 2)
    (hΛ : MangoldtSawEstimate (1/c)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x ≥ X₀,
      |((primeValues c x).card : ℝ) - x^(1/c)/Real.log x| ≤ ε * (x^(1/c)/Real.log x) := by
  have hg : 1/2 < 1/c := (lt_div_iff₀ (zero_lt_one.trans hc)).mpr (by linarith)
  have h := weighted_prime_asymptotic_of_vonMangoldt hg range
    (fun _ n => sawDifference (1/c) n) (fun _ => 0)
    (fun _ _ hn => (mem_range.mp hn).le) (fun _ n _ => abs_sawDifference_le _ n)
    (by simpa only [sub_zero, MangoldtSawEstimate] using hΛ)
  exact count_of_discrepancy hc (by simpa only [sub_zero, primeDiscrepancy_eq_saw hc] using h)

/-- The analytic estimate implies the full frozen expression without endpoint adjustments. -/
theorem frozen_of_mangoldt_saw
    (hΛ : ∀ γ : ℝ, 2426/2817 < γ → γ < 1 → MangoldtSawEstimate γ) :
    (letI := Classical.propDecidable
     ∀ c : ℝ, 1 < c → c < (2817 : ℝ) / 2426 → ∀ ε : ℝ, 0 < ε →
       ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
         |((((Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧
            ∃ n ∈ Icc 2 ⌊x⌋₊, ⌊(n : ℝ)^c⌋₊ = p)).card : ℝ)) -
             x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x)) := by
  classical
  intro c hc hc' ε hε
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlo : (2426/2817 : ℝ) < 1/c := (lt_div_iff₀ hc0).mpr (by linarith only [hc'])
  have hhi : (1/c : ℝ) < 1 := (div_lt_one hc0).mpr hc
  obtain ⟨X₀, hX₀, h⟩ := count_of_mangoldt_saw hc (by linarith only [hc']) (hΛ _ hlo hhi) ε hε
  refine ⟨X₀, hX₀, ?_⟩
  intro x hx
  rw [frozen_eq_primeValues c x]
  exact h x hx

end RivatSargos2001
