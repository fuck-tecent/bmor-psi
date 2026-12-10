import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Basic
import Conjectures.Goldbach.KcShiftLem113HybridMeanValue
import Conjectures.Goldbach.KcShiftLem31DivisorProgression

/-! Block H-B, the analytic inputs in the form used in Section 4:
the weighted mean value theorem of Lemma 4.2 (from KcShiftLem113 with `q = 1`), the second
divisor moment (from KcShiftLem31 with modulus 1), and the product of two Dirichlet polynomials
as one Dirichlet polynomial with coefficients bounded by the divisor function. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

lemma dirichlet_one_apply (ψ : DirichletCharacter ℂ 1) (u : ℕ) : ψ (u : ZMod 1) = 1 := by
  have h : (u : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h, map_one]

/-- Lemma 4.2 with the weight, and its tail (KcShiftLem113 with `q = 1`). -/
theorem mv_weighted (U : ℝ) (hU : 1 ≤ U) (c : ℕ → ℂ) (T σ₀ : ℝ) (hT : 0 < T) :
    (∫ τ, wt T σ₀ τ * ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
      80 * (T + U) * ∑ u ∈ Icc 1 ⌊U⌋₊, ‖c u‖ ^ 2) ∧
    ∀ D : ℝ, T ≤ D →
      ∫ τ in {τ : ℝ | D < |τ - σ₀|},
          wt T σ₀ τ * ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
        304 * (T / D) ^ 3 * (T + U) * ∑ u ∈ Icc 1 ⌊U⌋₊, ‖c u‖ ^ 2 := by
  have h := (Conjectures.Goldbach.KcShiftLem113HybridMeanValue 1 0 0 U le_rfl hU c).2 T σ₀ hT
  simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at h
  have hP : ∀ (ψ : DirichletCharacter ℂ 1) (τ : ℝ),
      ∑ u ∈ Icc 1 ⌊U⌋₊, c u * ψ (u : ZMod 1) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) =
        ∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro ψ τ
    refine sum_congr rfl fun u _ => ?_
    rw [dirichlet_one_apply, mul_one]
  simp only [hP] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine le_trans ?_ h1
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun ψ : DirichletCharacter ℂ 1 =>
      ∫ τ : ℝ, (1 + |τ - σ₀| / T) ^ (-(4 : ℝ)) *
        ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2)
      (fun ψ _ => integral_nonneg fun τ => mul_nonneg (wt_nonneg hT σ₀ τ) (by positivity))
      (mem_univ 1))
    rfl
  · intro D hD
    refine le_trans ?_ (h2 D hD)
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun ψ : DirichletCharacter ℂ 1 =>
      ∫ τ in {τ : ℝ | D < |τ - σ₀|}, (1 + |τ - σ₀| / T) ^ (-(4 : ℝ)) *
        ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2)
      (fun ψ _ => setIntegral_nonneg
        (measurableSet_lt measurable_const ((measurable_id.sub_const _).abs))
        fun τ _ => mul_nonneg (wt_nonneg hT σ₀ τ) (by positivity))
      (mem_univ 1))
    rfl

/-- The second divisor moment: `Σ_{u ≤ y} τ(u)² ≤ C y (log y)³` (KcShiftLem31 with `ℓ = 1`). -/
theorem divisor_moment : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
    ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C * y * Real.log y ^ 3 := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.KcShiftLem31DivisorProgression
  refine ⟨C, hC, fun y hy => ?_⟩
  have h1 := h y hy 1 le_rfl (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)) 0
  have hf : (Icc 1 ⌊y⌋₊).filter (fun u : ℕ => (u : ℤ) % ((1 : ℕ) : ℤ) = (0 : ℤ) % ((1 : ℕ) : ℤ)) =
      Icc 1 ⌊y⌋₊ := by
    apply filter_true_of_mem
    intro u _
    simp
  rw [hf] at h1
  have hd : (∑ d₁ ∈ (1 : ℕ).divisors, ∑ d₂ ∈ ((1 : ℕ) / d₁).divisors,
      ((((1 : ℕ) / (d₁ * d₂)).divisors).card : ℝ)) = 1 := by
    simp
  rw [hd] at h1
  simpa using h1

/-- The product of two Dirichlet polynomials. -/
def conv (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂, if m * n = u then f m * g n else 0

theorem conv_eq (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (U : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ U) (τ : ℝ) :
    (∑ m ∈ I₁, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
        (∑ n ∈ I₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ u ∈ Icc 1 U, conv I₁ I₂ f g u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  symm
  calc ∑ u ∈ Icc 1 U, conv I₁ I₂ f g u * (u : ℂ) ^ (Complex.I * (τ : ℂ))
      = ∑ u ∈ Icc 1 U, ∑ m ∈ I₁, ∑ n ∈ I₂,
          (if m * n = u then f m * g n * (u : ℂ) ^ (Complex.I * (τ : ℂ)) else 0) := by
        refine sum_congr rfl fun u _ => ?_
        simp only [conv, Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ u ∈ Icc 1 U,
          (if m * n = u then f m * g n * (u : ℂ) ^ (Complex.I * (τ : ℂ)) else 0) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m ∈ I₁, ∑ n ∈ I₂, f m * g n * ((m * n : ℕ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
        refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
        rw [Finset.sum_ite_eq (Icc 1 U) (m * n), if_pos (mem_Icc.mpr (hI m hm n hn))]
    _ = _ := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun n _ => ?_
        push_cast
        rw [Complex.natCast_mul_natCast_cpow]
        ring

theorem norm_conv_le (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ m, ‖f m‖ ≤ K) (hg : ∀ n, ‖g n‖ ≤ K) (u : ℕ) (hu : 1 ≤ u) :
    ‖conv I₁ I₂ f g u‖ ≤ K ^ 2 * u.divisors.card := by
  unfold conv
  have h1 : ∀ m ∈ I₁, ‖∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖ ≤
      K ^ 2 * (if m ∣ u then 1 else 0) := by
    intro m _
    by_cases hm : m ∣ u
    · obtain ⟨n₀, hn₀⟩ := hm
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn₀; omega
      rw [if_pos ⟨n₀, hn₀⟩, mul_one]
      calc ‖∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖
          ≤ ∑ n ∈ I₂, ‖(if m * n = u then f m * g n else 0)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ I₂, (if n = n₀ then K ^ 2 else 0) := by
            refine sum_le_sum fun n _ => ?_
            by_cases h : m * n = u
            · have hn : n = n₀ := by
                have : m * n = m * n₀ := by rw [h, hn₀]
                exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) this
              rw [if_pos h, if_pos hn, norm_mul, sq]
              exact mul_le_mul (hf m) (hg n) (norm_nonneg _) hK
            · rw [if_neg h, norm_zero]
              split_ifs <;> positivity
        _ ≤ K ^ 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · positivity
    · rw [if_neg hm, mul_zero, Finset.sum_eq_zero]
      · simp
      · intro n _
        rw [if_neg]
        rintro rfl
        exact hm ⟨n, rfl⟩
  calc ‖∑ m ∈ I₁, ∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖
      ≤ ∑ m ∈ I₁, ‖∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ I₁, K ^ 2 * (if m ∣ u then 1 else 0) := sum_le_sum h1
    _ = K ^ 2 * ((I₁.filter (· ∣ u)).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_ite, sum_const_zero, add_zero, sum_const,
          nsmul_eq_mul, mul_one]
    _ ≤ K ^ 2 * u.divisors.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast card_le_card (fun m hm => by
          rw [mem_filter] at hm
          exact Nat.mem_divisors.mpr ⟨hm.2, by omega⟩)

end KcShiftTII.HB
