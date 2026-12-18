import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Base

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

def pureDigit (q : ℕ) (α : ℝ) (n : ℕ) := eAdd (α * (sumDigits q n : ℝ))
def fHatR (q : ℕ) (α : ℝ) (μ : ℕ) (ξ : ℝ) : ℂ :=
  ((1 : ℂ) / (q ^ μ : ℂ)) *
    ∑ x ∈ range (q ^ μ), pureDigit q α x * eAdd (-ξ * (x : ℝ) / (q ^ μ : ℝ))

def phiC (q : ℕ) (α t : ℝ) : ℂ :=
  ((1 : ℂ) / (q : ℂ)) * ∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))

def phiDigit (q : ℕ) (α t : ℝ) : ℝ := ‖phiC q α t‖

lemma phiC_periodic (q : ℕ) (α t : ℝ) (k : ℤ) :
    phiC q α (t + k) = phiC q α t := by
  unfold phiC
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : (α - (t + (k : ℝ))) * (d : ℝ) = (α - t) * (d : ℝ) + ((-k * (d : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, eAdd_add_int]

lemma phiDigit_periodic (q : ℕ) (α t : ℝ) (k : ℤ) :
    phiDigit q α (t + k) = phiDigit q α t := by
  simp [phiDigit, phiC_periodic]

lemma phiDigit_nonneg (q : ℕ) (α t : ℝ) : 0 ≤ phiDigit q α t := norm_nonneg _

lemma phiDigit_le_one {q : ℕ} (hq : 2 ≤ q) (α t : ℝ) : phiDigit q α t ≤ 1 := by
  unfold phiDigit phiC
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum : ‖∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))‖ ≤ q := by
    calc ‖∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))‖
        ≤ ∑ d ∈ range q, ‖eAdd ((α - t) * (d : ℝ))‖ := norm_sum_le _ _
      _ = q := by simp [norm_eAdd]
  have hqpos : (0 : ℝ) < q := by positivity
  calc 1 / (q : ℝ) * ‖∑ d ∈ range q, eAdd ((α - t) * (d : ℝ))‖
      ≤ 1 / (q : ℝ) * q := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

lemma continuous_eAdd : Continuous eAdd := by
  unfold eAdd
  fun_prop

lemma continuous_sum_finset {ι : Type*} {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (f : ι → ℝ → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t : ℝ => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_prod_finset {ι : Type*} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] (s : Finset ι) (f : ι → ℝ → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t : ℝ => ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun t : ℝ => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_phiDigit (q : ℕ) (α : ℝ) : Continuous (phiDigit q α) := by
  unfold phiDigit phiC
  have h1 : Continuous fun t : ℝ => ∑ d ∈ range q, eAdd ((α - t) * (d : ℝ)) :=
    continuous_sum_finset (range q) (fun d t => eAdd ((α - t) * (d : ℝ)))
      fun d _ => continuous_eAdd.comp (by fun_prop)
  exact (continuous_const.mul h1).norm

lemma fHatR_zero (q : ℕ) (α ξ : ℝ) : fHatR q α 0 ξ = 1 := by
  simp [fHatR, pureDigit, sumDigits_zero, eAdd_zero]

lemma fHatR_succ {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (ξ : ℝ) :
    fHatR q α (μ + 1) ξ = fHatR q α μ ξ * phiC q α (ξ / (q ^ (μ + 1) : ℝ)) := by
  unfold fHatR phiC
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqpow : q ^ (μ + 1) = q ^ μ * q := pow_succ q μ
  rw [hqpow, sum_range_mul]
  have hterm : ∀ b ∈ range (q ^ μ), ∀ d ∈ range q,
      pureDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ)) =
        (pureDigit q α b * eAdd (-ξ * (b : ℝ) / (q ^ μ : ℝ))) *
          eAdd ((α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ)) := by
    intro b _ d hd
    have hdlt : d < q := Finset.mem_range.mp hd
    have hfd : pureDigit q α (b * q + d) = pureDigit q α b * eAdd (α * (d : ℝ)) := by
      unfold pureDigit
      rw [sumDigits_mul_q_add hq b d hdlt, Nat.cast_add, mul_add, eAdd_add]
    rw [hfd]
    have hqpow_ne : (q ^ μ : ℝ) ≠ 0 := pow_ne_zero μ hqRne
    have harg : -ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ) =
        -ξ * (b : ℝ) / (q ^ μ : ℝ) + (-(ξ / ((q ^ (μ + 1) : ℕ) : ℝ))) * (d : ℝ) := by
      rw [hqpow]
      push_cast
      field_simp [hqRne, hqpow_ne]
      ring
    rw [harg, eAdd_add]
    have harg2 : (α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ) =
        α * (d : ℝ) + (-(ξ / ((q ^ (μ + 1) : ℕ) : ℝ))) * (d : ℝ) := by ring
    rw [harg2, eAdd_add]
    ring
  have hsum :
      ∑ b ∈ range (q ^ μ), ∑ d ∈ range q,
        pureDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ)) =
      (∑ b ∈ range (q ^ μ), pureDigit q α b * eAdd (-ξ * (b : ℝ) / (q ^ μ : ℝ))) *
        (∑ d ∈ range q, eAdd ((α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => hterm b hb d hd
  have hcast_lhs :
      ∑ b ∈ range (q ^ μ), ∑ d ∈ range q,
        pureDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q : ℝ) ^ (μ + 1))) =
      ∑ b ∈ range (q ^ μ), ∑ d ∈ range q,
        pureDigit q α (b * q + d) * eAdd (-ξ * ((b * q + d : ℕ) : ℝ) / ((q ^ μ * q : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    congr 2; rw [← Nat.cast_pow, hqpow]
  rw [hcast_lhs, hsum]
  have hcast_phi :
      ∑ d ∈ range q, eAdd ((α - ξ / ((q ^ (μ + 1) : ℕ) : ℝ)) * (d : ℝ)) =
      ∑ d ∈ range q, eAdd ((α - ξ / ((q : ℝ) ^ (μ + 1))) * (d : ℝ)) := by
    simp only [Nat.cast_pow]
  rw [hcast_phi]
  push_cast
  ring

lemma fHatR_eq_prod_phiC {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (ξ : ℝ) :
    fHatR q α μ ξ = ∏ j ∈ range μ, phiC q α (ξ / (q ^ (j + 1) : ℝ)) := by
  induction μ with
  | zero => simp [fHatR_zero]
  | succ μ ih =>
    rw [fHatR_succ hq, ih, Finset.prod_range_succ]

lemma norm_fHatR_eq_prod_phi {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ : ℕ) (ξ : ℝ) :
    ‖fHatR q α μ ξ‖ = ∏ j ∈ range μ, phiDigit q α (ξ / (q ^ (j + 1) : ℝ)) := by
  rw [fHatR_eq_prod_phiC hq, norm_prod]
  rfl

lemma sum_phiDigit_sq_eq_one {q : ℕ} (hq : 2 ≤ q) (α t : ℝ) :
    ∑ d ∈ range q, phiDigit q α (t + (d : ℝ) / (q : ℝ)) ^ 2 = 1 := by
  have hqpos : 0 < q := by omega
  have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqCne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC :
      ((∑ d ∈ range q, phiDigit q α (t + (d : ℝ) / (q : ℝ)) ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    have hterm : ∀ d ∈ range q,
        ((phiDigit q α (t + (d : ℝ) / (q : ℝ)) : ℂ) ^ 2) =
        ((1 : ℂ) / ((q : ℂ) ^ 2)) *
          ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
            eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) := by
      intro d _
      have hsq : ((phiDigit q α (t + (d : ℝ) / (q : ℝ)) : ℂ) ^ 2) =
          phiC q α (t + (d : ℝ) / (q : ℝ)) * star (phiC q α (t + (d : ℝ) / (q : ℝ))) := by
        unfold phiDigit
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hsq]
      unfold phiC
      rw [star_mul', Complex.star_def, map_div₀, map_one, Complex.conj_natCast, map_sum]
      have hmul :
          (1 : ℂ) / (q : ℂ) * (∑ c₁ ∈ range q, eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₁ : ℝ))) *
            (((1 : ℂ) / (q : ℂ)) *
              (∑ c₂ ∈ range q, (starRingEnd ℂ) (eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))))) =
          ((1 : ℂ) / ((q : ℂ) ^ 2)) *
            ((∑ c₁ ∈ range q, eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₁ : ℝ))) *
              (∑ c₂ ∈ range q, eAdd (-((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))))) := by
        have hst : ∀ c₂ ∈ range q,
            (starRingEnd ℂ) (eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))) =
              eAdd (-((α - (t + (d : ℝ) / (q : ℝ))) * (c₂ : ℝ))) := fun c₂ _ => star_eAdd _
        rw [Finset.sum_congr rfl hst]
        ring
      rw [hmul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [← eAdd_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hswap :
        ∑ d ∈ range q, ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
          eAdd ((α - (t + (d : ℝ) / (q : ℝ))) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) =
        ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
          eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
            ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← eAdd_add]
      congr 1
      push_cast
      ring
    rw [hswap]
    have hdiag :
        ∑ c₁ ∈ range q, ∑ c₂ ∈ range q,
          eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
            ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) =
        (q : ℂ) ^ 2 := by
      have h1 : ∀ c₁ ∈ range q,
          ∑ c₂ ∈ range q,
            eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
              ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) = (q : ℂ) := by
        intro c₁ hc₁
        have hc₁lt : c₁ < q := Finset.mem_range.mp hc₁
        have h2 : ∀ c₂ ∈ range q,
            eAdd ((α - t) * ((c₁ : ℤ) - (c₂ : ℤ) : ℝ)) *
              ∑ d ∈ range q, eAdd (((c₂ : ℤ) - (c₁ : ℤ) : ℤ) * (d : ℝ) / (q : ℝ)) =
            if c₂ = c₁ then (q : ℂ) else 0 := by
          intro c₂ hc₂
          have hc₂lt : c₂ < q := Finset.mem_range.mp hc₂
          rw [sum_eAdd_div_eq_ite q hqpos ((c₂ : ℤ) - (c₁ : ℤ))]
          have hdvd : (q : ℤ) ∣ ((c₂ : ℤ) - (c₁ : ℤ)) ↔ c₂ = c₁ := by
            constructor
            · rintro ⟨k, hk⟩
              have hqZ : (0 : ℤ) < (q : ℤ) := by omega
              have hlt1 : -(q : ℤ) < (c₂ : ℤ) - (c₁ : ℤ) := by omega
              have hlt2 : (c₂ : ℤ) - (c₁ : ℤ) < (q : ℤ) := by omega
              have hk0 : k = 0 := by nlinarith
              rw [hk0, mul_zero] at hk
              omega
            · rintro rfl; simp
          by_cases hA : (q : ℤ) ∣ ((c₂ : ℤ) - (c₁ : ℤ))
          · have hB : c₂ = c₁ := hdvd.mp hA
            subst hB
            simp [hA, eAdd_zero]
          · have hB : c₂ ≠ c₁ := fun h => hA (hdvd.mpr h)
            simp [hA, hB]
        rw [Finset.sum_congr rfl h2]
        simp [hc₁]
      rw [Finset.sum_congr rfl h1]
      simp [sq]
    rw [hdiag]
    field_simp [hqCne]
  exact_mod_cast hC

lemma sum_norm_fHatR_sq_eq_one {q : ℕ} (hq : 2 ≤ q) (α : ℝ) :
    ∀ (μ : ℕ) (θ : ℝ), ∑ x ∈ range (q ^ μ), ‖fHatR q α μ ((x : ℝ) + θ)‖ ^ 2 = 1
  | 0, θ => by simp [fHatR_zero]
  | μ + 1, θ => by
    have hqpow : q ^ (μ + 1) = q * q ^ μ := by rw [pow_succ']
    rw [hqpow, sum_range_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ range (q ^ μ),
        ∑ d ∈ range q, ‖fHatR q α (μ + 1) (((d * q ^ μ + r : ℕ) : ℝ) + θ)‖ ^ 2 =
          ‖fHatR q α μ ((r : ℝ) + θ)‖ ^ 2 := by
      intro r _
      have hterm : ∀ d ∈ range q,
          ‖fHatR q α (μ + 1) (((d * q ^ μ + r : ℕ) : ℝ) + θ)‖ ^ 2 =
            ‖fHatR q α μ ((r : ℝ) + θ)‖ ^ 2 *
              phiDigit q α (((r : ℝ) + θ) / ((q ^ (μ + 1) : ℕ) : ℝ) + (d : ℝ) / (q : ℝ)) ^ 2 := by
        intro d _
        rw [norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq, Finset.prod_range_succ, mul_pow]
        have hleft :
            ∏ j ∈ range μ, phiDigit q α ((((d * q ^ μ + r : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ)) =
            ∏ j ∈ range μ, phiDigit q α (((r : ℝ) + θ) / (q ^ (j + 1) : ℝ)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjlt : j < μ := Finset.mem_range.mp hj
          have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqne
          have harg : (((d * q ^ μ + r : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) =
              ((r : ℝ) + θ) / (q ^ (j + 1) : ℝ) + ((d * q ^ (μ - (j + 1)) : ℕ) : ℤ) := by
            have hexp : q ^ μ = q ^ (μ - (j + 1)) * q ^ (j + 1) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hexp]
            push_cast
            field_simp [hpowne]
            ring
          rw [harg, phiDigit_periodic]
        have hright :
            (((d * q ^ μ + r : ℕ) : ℝ) + θ) / (q ^ (μ + 1) : ℝ) =
              ((r : ℝ) + θ) / ((q ^ (μ + 1) : ℕ) : ℝ) + (d : ℝ) / (q : ℝ) := by
          have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hqpowne : (q ^ μ : ℝ) ≠ 0 := pow_ne_zero _ hqne
          push_cast
          rw [pow_succ]
          field_simp [hqne, hqpowne]
          ring
        rw [hleft, hright]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phiDigit_sq_eq_one hq, mul_one]
    rw [Finset.sum_congr rfl hinner, sum_norm_fHatR_sq_eq_one hq α μ θ]

end
end UniformTM
