import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Side
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Inputs

/-! Block H-B, Steps 6 and 7 of Section 4 with the concrete Dirichlet polynomials
`M(τ) = Σ_{a < m ≤ b} f(m) m^(iτ)` and `N(τ) = Σ_{c₂ < n ≤ d₂} g(n) n^(iτ)`: the product is a
Dirichlet polynomial of length `4X` with coefficients bounded by `K² τ(u)`, so its second moment
is at most `K⁴ C (4X) (log 4X)³`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

lemma continuous_natCpowI {n : ℕ} (hn : 0 < n) :
    Continuous fun τ : ℝ => (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have := continuous_cpowI (w := (n : ℝ)) (by exact_mod_cast hn)
  simpa using this

lemma continuous_dpoly (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (f : ℕ → ℂ) :
    Continuous fun τ : ℝ => ∑ n ∈ I, f n * (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  refine continuous_finsetSum _ fun n hn => ?_
  exact continuous_const.mul (continuous_natCpowI (hI n hn))

lemma norm_dpoly_le (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (f : ℕ → ℂ) (τ : ℝ) :
    ‖∑ n ∈ I, f n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ ∑ n ∈ I, ‖f n‖ := by
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_natCpowI (hI n hn), mul_one]

theorem side_concrete {x K CB KM ρ mT KN T : ℝ} {M₁ M₂ a b c₂ d₂ : ℕ}
    (hx : 2 ≤ x) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM) (hρ : 0 ≤ ρ) (hT : 0 < T) (hTx : T ≤ x ^ 2)
    (C31 : ℝ) (hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y →
      ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (Bs : ℝ → ℂ) (hBc : Continuous Bs) (hB : ∀ τ, ‖Bs τ‖ ≤ CB)
    (f g : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ K) (hg : ∀ n, ‖g n‖ ≤ K)
    (P : ℝ → ℂ)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖(∑ m ∈ Ioc a b, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
      (∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ)))‖)
    (hM : ∀ τ : ℝ, |τ| ≤ x ^ 3 → ‖∑ m ∈ Ioc a b, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM)
    (hExc : ∀ s, volume.real (excSet x s ρ Bs) ≤ mT)
    (hLS : ∀ T₀ : ℝ, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) →
      volume.real E ≤ mT →
        ∫ τ in E, ‖∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN) :
    (∀ s, ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (80 * (T + ((4 * M₁ * M₂ : ℕ) : ℝ)) *
        (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3)))) ∧
    (∀ s, |s| ≤ x → ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + ((4 * M₁ * M₂ : ℕ) : ℝ)) *
        (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))) +
      ρ ^ 2 * (80 * (T + ((4 * M₁ * M₂ : ℕ) : ℝ)) *
        (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))) +
      CB ^ 2 * KM ^ 2 * KN) := by
  set U : ℕ := 4 * M₁ * M₂ with hU
  set S := K ^ 4 * (C31 * (U : ℝ) * Real.log (U : ℝ) ^ 3) with hS
  set Ms : ℝ → ℂ := fun τ => ∑ m ∈ Ioc a b, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ)) with hMs
  set Ns : ℝ → ℂ := fun τ => ∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ)) with hNs
  have hI1 : ∀ m ∈ Ioc a b, 0 < m := fun m hm => by have := (mem_Ioc.mp hm).1; omega
  have hI2 : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun n hn => by have := (mem_Ioc.mp hn).1; omega
  have hMc : Continuous Ms := continuous_dpoly _ hI1 f
  have hNc : Continuous Ns := continuous_dpoly _ hI2 g
  have hUI : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ U := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = U := by rw [hU]; ring
  have hconv : ∀ τ, Ms τ * Ns τ =
      ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, conv (Ioc a b) (Ioc c₂ d₂) f g u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro τ
    rw [Nat.floor_natCast]
    exact conv_eq _ _ f g U hUI τ
  have hU1 : (1 : ℝ) ≤ U := by
    have : 1 ≤ U := by rw [hU]; nlinarith
    exact_mod_cast this
  have hU3 : (3 : ℝ) ≤ U := by
    have : 4 ≤ U := by rw [hU]; nlinarith
    have : (4 : ℝ) ≤ U := by exact_mod_cast this
    linarith
  have hS2 : ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ S := by
    calc ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2
        ≤ ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by
          refine sum_le_sum fun u hu => ?_
          have h1 := norm_conv_le (Ioc a b) (Ioc c₂ d₂) f g K hK hf hg u (mem_Icc.mp hu).1
          calc ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ (K ^ 2 * u.divisors.card) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by ring
      _ = K ^ 4 * ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ((u.divisors.card : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ S := mul_le_mul_of_nonneg_left (hdiv U hU3) (by positivity)
  have hS0 : 0 ≤ ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have hMV : ∀ s, ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤ 80 * (T + U) * S := by
    intro s
    have h := (mv_weighted (U : ℝ) hU1 (conv (Ioc a b) (Ioc c₂ d₂) f g) T (s / 2) hT).1
    simp_rw [hconv]
    refine le_trans h (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hTail : ∀ s, ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤
      304 * (T / x ^ 2) ^ 3 * (T + U) * S := by
    intro s
    have h := (mv_weighted (U : ℝ) hU1 (conv (Ioc a b) (Ioc c₂ d₂) f g) T (s / 2) hT).2
      (x ^ 2) hTx
    simp_rw [hconv]
    refine le_trans h (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ (∑ m ∈ Ioc a b, ‖f m‖) * ∑ n ∈ Ioc c₂ d₂, ‖g n‖ := by
    intro τ
    rw [norm_mul]
    exact mul_le_mul (norm_dpoly_le _ hI1 f τ) (norm_dpoly_le _ hI2 g τ) (norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · exact side_big hT hCB s Bs Ms Ns P hBc hMc hNc hP hB _ hMNb (hMV s)
  · exact side_small hT hCB hKM hρ hx hTx s hs Bs Ms Ns P hBc hMc hNc hP hB _ hMNb (hMV s)
      (hTail s) hM (hExc s) KN hLS

end KcShiftTII.HB
