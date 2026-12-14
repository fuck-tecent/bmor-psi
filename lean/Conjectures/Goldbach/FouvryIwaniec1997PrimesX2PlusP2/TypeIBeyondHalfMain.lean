import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalf

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Box-Averaging Operator `boxAvg δ` and Exact Smoothed Periodized Indicators -/

/-- Box averaging operator `(boxAvg δ f)(x) = (1/δ) ∫_{-δ/2}^{δ/2} f(x - u) du`. -/
def boxAvg (δ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / δ : ℝ) : ℂ) * ∫ u in (-(δ / 2))..(δ / 2), f (x - u)

/-- Sinc Fourier multiplier of `boxAvg δ` at integer frequency `h`. -/
def boxMult (δ : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 1
  else ((Real.sin (Real.pi * (h : ℝ) * δ) / (Real.pi * (h : ℝ) * δ) : ℝ) : ℂ)

lemma integral_e1_box (δ : ℝ) (hδ : 0 < δ) (h : ℤ) :
    ((1 / δ : ℝ) : ℂ) * (∫ u in (-(δ / 2))..(δ / 2), e1 (-(h : ℝ) * u)) = boxMult δ h := by
  by_cases hh : h = 0
  · subst hh
    simp only [boxMult, ↓reduceIte, Int.cast_zero, neg_zero, zero_mul]
    have he0 : e1 0 = 1 := by simp [e1]
    simp only [he0, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hlen : δ / 2 - -(δ / 2) = δ := by ring
    rw [hlen, Complex.real_smul, mul_one, ← Complex.ofReal_mul, one_div_mul_cancel hδ.ne',
      Complex.ofReal_one]
  · simp only [boxMult, hh, ↓reduceIte]
    have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    have hc : (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hhr
    have hrew : (∫ u in (-(δ / 2))..(δ / 2), e1 (-(h : ℝ) * u)) =
        ∫ u in (-(δ / 2))..(δ / 2),
          Complex.exp ((((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold e1; congr 1; push_cast; ring
    rw [hrew, integral_exp_mul_complex hc]
    -- Evaluate exp(-i * θ) - exp(i * θ) = -2 i sin θ where θ = π * h * δ
    set θ : ℝ := Real.pi * (h : ℝ) * δ
    have hθ_ne : (θ : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero hhr) hδ.ne'
    have h1 : (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * ((δ / 2 : ℝ) : ℂ) =
        -((θ : ℂ) * Complex.I) := by dsimp only [θ]; push_cast; ring
    have h2 : (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * ((-(δ / 2) : ℝ) : ℂ) =
        (θ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
    rw [h1, h2]
    have hsin : Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I) =
        -2 * Complex.I * Complex.sin (θ : ℂ) := by
      rw [Complex.sin]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hsin, ← Complex.ofReal_sin]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    have hden : (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * (δ : ℂ) =
        -2 * Complex.I * (θ : ℂ) := by dsimp only [θ]; push_cast; ring
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
    calc (δ : ℂ)⁻¹ * (-2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) /
            (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I))
        = (-2 * Complex.I * ((Real.sin θ : ℝ) : ℂ)) /
            (((((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I)) * (δ : ℂ)) := by
          field_simp [hδc, hc]
      _ = (-2 * Complex.I * ((Real.sin θ : ℝ) : ℂ)) / (-2 * Complex.I * (θ : ℂ)) := by rw [hden]
      _ = ((Real.sin θ : ℝ) : ℂ) / (θ : ℂ) := by
          have h2I : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
          exact mul_div_mul_left _ _ h2I
      _ = ((Real.sin θ / θ : ℝ) : ℂ) := by rw [Complex.ofReal_div]

lemma norm_boxMult_le_one (δ : ℝ) (hδ : 0 < δ) (h : ℤ) : ‖boxMult δ h‖ ≤ 1 := by
  by_cases hh : h = 0
  · subst hh; simp [boxMult]
  · simp only [boxMult, hh, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hθ : 0 < |Real.pi * (h : ℝ) * δ| := by
      have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast hh
      exact abs_pos.2 (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hhr) hδ.ne')
    rw [div_le_one hθ]
    exact Real.abs_sin_le_abs

lemma norm_boxMult_le_inv (δ : ℝ) (hδ : 0 < δ) {h : ℤ} (hh : h ≠ 0) :
    ‖boxMult δ h‖ ≤ 1 / (Real.pi * |(h : ℝ)| * δ) := by
  simp only [boxMult, hh, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have habs : |Real.pi * (h : ℝ) * δ| = Real.pi * |(h : ℝ)| * δ := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hδ]
  rw [habs]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Periodized real indicator of the half-open interval `(a, b]`: `∑_{n ∈ ℤ} 1_{(a, b]}(x + n)`. -/
def stepPer (a b x : ℝ) : ℝ :=
  if a < b then ((Finset.Icc (⌊a - x⌋ + 1) ⌊b - x⌋).card : ℝ) else 0

lemma stepPer_nonneg (a b x : ℝ) : 0 ≤ stepPer a b x := by
  unfold stepPer; split_ifs <;> positivity

lemma stepPer_periodic (a b x : ℝ) : stepPer a b (x + 1) = stepPer a b x := by
  unfold stepPer
  split_ifs with hab
  · congr 1
    refine Finset.card_bij (fun n _ => n + 1) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      have h1 : ⌊a - (x + 1)⌋ = ⌊a - x⌋ - 1 := by
        rw [show a - (x + 1) = (a - x) - 1 by ring, Int.floor_sub_one]
      have h2 : ⌊b - (x + 1)⌋ = ⌊b - x⌋ - 1 := by
        rw [show b - (x + 1) = (b - x) - 1 by ring, Int.floor_sub_one]
      omega
    · intro n1 _ n2 _ h; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have h1 : ⌊a - (x + 1)⌋ = ⌊a - x⌋ - 1 := by
        rw [show a - (x + 1) = (a - x) - 1 by ring, Int.floor_sub_one]
      have h2 : ⌊b - (x + 1)⌋ = ⌊b - x⌋ - 1 := by
        rw [show b - (x + 1) = (b - x) - 1 by ring, Int.floor_sub_one]
      refine ⟨m - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · rfl

lemma stepPer_mono {a₁ a₂ b₁ b₂ x : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    stepPer a₁ b₁ x ≤ stepPer a₂ b₂ x := by
  unfold stepPer
  split_ifs with h1 h2
  · have hsub : Finset.Icc (⌊a₁ - x⌋ + 1) ⌊b₁ - x⌋ ⊆ Finset.Icc (⌊a₂ - x⌋ + 1) ⌊b₂ - x⌋ := by
      intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      have hfl1 : ⌊a₂ - x⌋ ≤ ⌊a₁ - x⌋ := Int.floor_mono (by linarith)
      have hfl2 : ⌊b₁ - x⌋ ≤ ⌊b₂ - x⌋ := Int.floor_mono (by linarith)
      omega
    exact_mod_cast Finset.card_le_card hsub
  · exfalso; linarith
  · positivity
  · exact le_rfl

/-- Exact count of integers `k ∈ [1, M]` with `k ≡ a (mod d)` equals `stepPer 0 (M / d) (a / d)`. -/
lemma card_Icc_mod_eq_stepPer (M d a : ℕ) (hd : 1 ≤ d) :
    (((Finset.Icc 1 M).filter (fun k => k % d = a % d)).card : ℝ) =
      stepPer 0 ((M : ℝ) / (d : ℝ)) ((a : ℝ) / (d : ℝ)) := by
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  by_cases hM0 : M = 0
  · subst hM0
    simp [stepPer]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    have hpos : (0 : ℝ) < (M : ℝ) / (d : ℝ) := div_pos (by exact_mod_cast hMpos) hdR
    unfold stepPer
    rw [if_pos hpos]
    congr 1
    refine Finset.card_bij (fun k _ => ((k : ℤ) - (a : ℤ)) / (d : ℤ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hdvd : (d : ℤ) ∣ (k : ℤ) - (a : ℤ) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hk.2, sub_self, Int.zero_emod]
      have hmul : (((k : ℤ) - (a : ℤ)) / (d : ℤ)) * (d : ℤ) = (k : ℤ) - (a : ℤ) :=
        Int.ediv_mul_cancel hdvd
      set n : ℤ := ((k : ℤ) - (a : ℤ)) / (d : ℤ)
      have hn_eq : (n : ℝ) * (d : ℝ) = (k : ℝ) - (a : ℝ) := by exact_mod_cast hmul
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have hgt : 0 - (a : ℝ) / (d : ℝ) < (n : ℝ) := by
          rw [zero_sub, ← neg_div, div_lt_iff₀ hdR]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
          linarith
        have hfl := Int.floor_lt.2 hgt
        omega
      · have hle : (n : ℝ) ≤ (M : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) := by
          rw [← sub_div, le_div_iff₀ hdR]
          have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.1.2
          linarith
        exact Int.le_floor.2 hle
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      have h1 : (d : ℤ) ∣ (k1 : ℤ) - (a : ℤ) := Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hk1.2, sub_self, Int.zero_emod])
      have h2 : (d : ℤ) ∣ (k2 : ℤ) - (a : ℤ) := Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hk2.2, sub_self, Int.zero_emod])
      have hm1 := Int.ediv_mul_cancel h1
      have hm2 := Int.ediv_mul_cancel h2
      rw [heq] at hm1
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hgt : 0 - (a : ℝ) / (d : ℝ) < (n : ℝ) := by
        have h1 : (⌊0 - (a : ℝ) / (d : ℝ)⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
        linarith [Int.lt_floor_add_one (0 - (a : ℝ) / (d : ℝ))]
      have hle : (n : ℝ) ≤ (M : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) :=
        (by exact_mod_cast hn.2 : (n : ℝ) ≤ (⌊(M : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ)⌋ : ℝ)).trans (Int.floor_le _)
      have hnd_gt : (0 : ℝ) < (n : ℝ) * (d : ℝ) + (a : ℝ) := by
        rw [zero_sub, ← neg_div, div_lt_iff₀ hdR] at hgt
        linarith
      have hnd_le : (n : ℝ) * (d : ℝ) + (a : ℝ) ≤ (M : ℝ) := by
        rw [← sub_div, le_div_iff₀ hdR] at hle
        linarith
      have hndZ_pos : (0 : ℤ) < n * (d : ℤ) + (a : ℤ) := by exact_mod_cast hnd_gt
      have hndZ_le : n * (d : ℤ) + (a : ℤ) ≤ (M : ℤ) := by exact_mod_cast hnd_le
      let k : ℕ := (n * (d : ℤ) + (a : ℤ)).toNat
      have hk_cast : (k : ℤ) = n * (d : ℤ) + (a : ℤ) := Int.toNat_of_nonneg (by omega)
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have hmodZ : ((k % d : ℕ) : ℤ) = ((a % d : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod, hk_cast, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
        exact_mod_cast hmodZ
      · rw [hk_cast, add_sub_cancel_right]
        exact Int.mul_ediv_cancel n (by exact_mod_cast (by omega : d ≠ 0))

/-- Fourier coefficient of `stepPer a b` at integer frequency `h`. -/
def stepCoeff (a b : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then ((b - a : ℝ) : ℂ)
  else (e1 (-(h : ℝ) * b) - e1 (-(h : ℝ) * a)) / (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I)

lemma norm_stepCoeff_le (a b : ℝ) {h : ℤ} (hh : h ≠ 0) :
    ‖stepCoeff a b h‖ ≤ 1 / (Real.pi * |(h : ℝ)|) := by
  simp only [stepCoeff, hh, ↓reduceIte, norm_div]
  have hnum : ‖e1 (-(h : ℝ) * b) - e1 (-(h : ℝ) * a)‖ ≤ 2 := by
    calc ‖e1 (-(h : ℝ) * b) - e1 (-(h : ℝ) * a)‖
        ≤ ‖e1 (-(h : ℝ) * b)‖ + ‖e1 (-(h : ℝ) * a)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e1, norm_e1]; norm_num
  have hden : ‖(((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi * |(h : ℝ)| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rw [hden]
  have hhr : 0 < |(h : ℝ)| := abs_pos.2 (by exact_mod_cast hh)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ Real.pi * |(h : ℝ)| by positivity)
  linarith

/-- Helper: integral of `stepPer a b x * e1 (-h x)` over `[0, 1]` equals `stepCoeff a b h` when `a ≤ b`. -/
lemma integral_stepPer_mul_e1 {a b : ℝ} (hab : a ≤ b) (h : ℤ) :
    ∫ x in (0 : ℝ)..1, ((stepPer a b x : ℝ) : ℂ) * e1 (-(h : ℝ) * x) = stepCoeff a b h := by
  by_cases hlt : a = b
  · subst hlt
    have h0 : ∀ x, stepPer a a x = 0 := fun x => by simp [stepPer]
    simp only [h0, Complex.ofReal_zero, zero_mul, intervalIntegral.integral_zero]
    unfold stepCoeff; split_ifs <;> simp
  · have hab' : a < b := lt_of_le_of_ne hab hlt
    -- Rewrite stepPer a b x as ∑_{n ∈ Icc (⌊a⌋ - 1) (⌈b⌉ + 1)} 1_{(a, b]}(x + n) for x ∈ [0, 1]
    let N1 : ℤ := ⌊a⌋ - 1
    let N2 : ℤ := ⌈b⌉ + 1
    have hstep_sum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        stepPer a b x = ∑ n ∈ Finset.Icc N1 N2, (if a < x + (n : ℝ) ∧ x + (n : ℝ) ≤ b then (1 : ℝ) else 0) := by
      intro x hx
      unfold stepPer
      rw [if_pos hab', Finset.sum_boole]
      congr 2
      ext n
      simp only [Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hn
        have hgt : a < x + (n : ℝ) := by
          have h1 : (⌊a - x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
          linarith [Int.lt_floor_add_one (a - x)]
        have hle : x + (n : ℝ) ≤ b := by
          have h2 : (n : ℝ) ≤ (⌊b - x⌋ : ℝ) := by exact_mod_cast hn.2
          linarith [Int.floor_le (b - x)]
        have hn1 : N1 ≤ n := by
          have : (⌊a⌋ : ℝ) - 1 < (n : ℝ) := by linarith [Int.floor_le a, hx.2]
          have : N1 < n := by exact_mod_cast this
          omega
        have hn2 : n ≤ N2 := by
          have : (n : ℝ) ≤ (⌈b⌉ : ℝ) + 1 := by linarith [Int.le_ceil b, hx.1]
          have : n ≤ N2 := by exact_mod_cast this
          omega
        exact ⟨⟨hn1, hn2⟩, hgt, hle⟩
      · rintro ⟨_, hgt, hle⟩
        have hfl1 : ⌊a - x⌋ < n := Int.floor_lt.2 (by linarith)
        have hfl2 : n ≤ ⌊b - x⌋ := Int.le_floor.2 (by linarith)
        omega
    have hcongr : ∫ x in (0 : ℝ)..1, ((stepPer a b x : ℝ) : ℂ) * e1 (-(h : ℝ) * x) =
        ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.Icc N1 N2,
          ((Set.Ioc a b).indicator (fun t : ℝ => e1 (-(h : ℝ) * t)) (x + (n : ℝ))) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [hstep_sum x hx, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hmem : a < x + (n : ℝ) ∧ x + (n : ℝ) ≤ b
      · have hIoc : x + (n : ℝ) ∈ Set.Ioc a b := hmem
        rw [if_pos hmem, Set.indicator_of_mem hIoc, Complex.ofReal_one, one_mul]
        have he : e1 (-(h : ℝ) * (x + (n : ℝ))) = e1 (-(h : ℝ) * x) := by
          rw [mul_add, e1_add]
          have : e1 (-(h : ℝ) * (n : ℝ)) = 1 := by
            have := e1_int (-h * n)
            simpa [Int.cast_mul, Int.cast_neg] using this
          rw [this, mul_one]
        exact he.symm
      · have hIoc : x + (n : ℝ) ∉ Set.Ioc a b := hmem
        rw [if_neg hmem, Set.indicator_of_notMem hIoc, Complex.ofReal_zero, zero_mul]
    rw [hcongr]
    have hint_n : ∀ n ∈ Finset.Icc N1 N2,
        IntervalIntegrable (fun x : ℝ => (Set.Ioc a b).indicator (fun t : ℝ => e1 (-(h : ℝ) * t)) (x + (n : ℝ)))
          volume 0 1 := by
      intro n _
      have hmeas : Measurable (fun x : ℝ => (Set.Ioc a b).indicator (fun t : ℝ => e1 (-(h : ℝ) * t)) (x + (n : ℝ))) :=
        ((continuous_e1.comp (continuous_const.mul continuous_id)).measurable.indicator measurableSet_Ioc).comp
          (measurable_id.add_const (n : ℝ))
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ))) hmeas.aestronglyMeasurable ?_
      filter_upwards with x
      by_cases hm : x + (n : ℝ) ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hm, norm_e1, Real.norm_eq_abs, abs_one]
      · rw [Set.indicator_of_notMem hm, norm_zero, Real.norm_eq_abs, abs_one]; norm_num
    rw [intervalIntegral_finset_sum hint_n]
    -- Shift each integral ∫_0^1 f(x + n) dx = ∫_n^{n+1} f(t) dt and sum to ∫_{N1}^{N2+1} f(t) dt = ∫_a^b e1(-h t) dt!
    have hshift : ∀ n ∈ Finset.Icc N1 N2,
        (∫ x in (0 : ℝ)..1, (Set.Ioc a b).indicator (fun t : ℝ => e1 (-(h : ℝ) * t)) (x + (n : ℝ))) =
        ∫ t in (n : ℝ)..((n + 1 : ℤ) : ℝ), (Set.Ioc a b).indicator (fun t : ℝ => e1 (-(h : ℝ) * t)) t := by
      intro n _
      have hc := intervalIntegral.integral_comp_add_right
        (fun t : ℝ => (Set.Ioc a b).indicator (fun u : ℝ => e1 (-(h : ℝ) * u)) t) (n : ℝ) (a := 0) (b := 1)
      simpa [add_comm] using hc
    rw [Finset.sum_congr rfl hshift]
    -- Combine adjacent intervals from N1 to N2 + 1
    let g : ℝ → ℂ := (Set.Ioc a b).indicator (fun t : ℝ => e1 (-(h : ℝ) * t))
    have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := by
      intro u v
      have hmeas : Measurable g :=
        (continuous_e1.comp (continuous_const.mul continuous_id)).measurable.indicator measurableSet_Ioc
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ))) hmeas.aestronglyMeasurable ?_
      filter_upwards with x
      by_cases hm : x ∈ Set.Ioc a b
      · simp [g, Set.indicator_of_mem hm, norm_e1]
      · simp [g, Set.indicator_of_notMem hm]
    have hsum_adj : ∑ n ∈ Finset.Icc N1 N2, ∫ t in (n : ℝ)..((n + 1 : ℤ) : ℝ), g t =
        ∫ t in (N1 : ℝ)..((N2 + 1 : ℤ) : ℝ), g t := by
      have hlen : 0 ≤ N2 - N1 + 1 := by
        have : ⌊a⌋ ≤ ⌈b⌉ := by
          have : (⌊a⌋ : ℝ) ≤ (⌈b⌉ : ℝ) := (Int.floor_le a).trans (hab.trans (Int.le_ceil b))
          exact_mod_cast this
        omega
      let K : ℕ := (N2 - N1 + 1).toNat
      have hK : (K : ℤ) = N2 - N1 + 1 := Int.toNat_of_nonneg hlen
      have hbij : ∑ n ∈ Finset.Icc N1 N2, ∫ t in (n : ℝ)..((n + 1 : ℤ) : ℝ), g t =
          ∑ k ∈ Finset.range K, ∫ t in ((N1 + (k : ℤ) : ℤ) : ℝ)..((N1 + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ), g t := by
        refine Finset.sum_bij (fun n _ => (n - N1).toNat) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
        · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Icc] at hn1 hn2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨N1 + (k : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn
          congr 2
          · exact_mod_cast (by omega : n = N1 + ((n - N1).toNat : ℤ))
          · exact_mod_cast (by omega : n + 1 = N1 + (((n - N1).toNat + 1 : ℕ) : ℤ))
      rw [hbij]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ => ((N1 + (k : ℤ) : ℤ) : ℝ)) (f := g) (μ := volume) (n := K)
        (fun k _ => hg_int _ _)
      rw [hadj]
      congr 1
      · simp
      · exact_mod_cast (by omega : N1 + (K : ℤ) = N2 + 1)
    rw [hsum_adj]
    -- Split ∫_{N1}^{N2+1} g = ∫_{N1}^a g + ∫_a^b g + ∫_b^{N2+1} g = 0 + ∫_a^b e1(-ht) dt + 0!
    have hN1_lt : (N1 : ℝ) ≤ a := by
      dsimp only [N1]; push_cast; linarith [Int.floor_le a]
    have hb_lt : b ≤ ((N2 + 1 : ℤ) : ℝ) := by
      dsimp only [N2]; push_cast; linarith [Int.le_ceil b]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hg_int (N1 : ℝ) a) (hg_int a b)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hg_int (N1 : ℝ) b) (hg_int b ((N2 + 1 : ℤ) : ℝ))
    have hzero1 : ∫ t in (N1 : ℝ)..a, g t = 0 := by
      rw [intervalIntegral.integral_of_le hN1_lt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      exact Set.indicator_of_notMem (fun hm => by linarith [ht.2, hm.1]) _
    have hzero2 : ∫ t in b..((N2 + 1 : ℤ) : ℝ), g t = 0 := by
      rw [intervalIntegral.integral_of_le hb_lt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      exact Set.indicator_of_notMem (fun hm => by linarith [ht.1, hm.2]) _
    have hmid : ∫ t in a..b, g t = ∫ t in a..b, e1 (-(h : ℝ) * t) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => Set.indicator_of_mem ht _
    have htot : ∫ t in (N1 : ℝ)..((N2 + 1 : ℤ) : ℝ), g t = ∫ t in a..b, e1 (-(h : ℝ) * t) := by
      rw [← hsp2, ← hsp1, hzero1, hzero2, zero_add, add_zero, hmid]
    rw [htot]
    by_cases hh : h = 0
    · subst hh
      simp only [stepCoeff, ↓reduceIte, Int.cast_zero, neg_zero, zero_mul]
      have he0 : e1 0 = 1 := by simp [e1]
      simp [he0, Complex.real_smul]
    · simp only [stepCoeff, hh, ↓reduceIte]
      have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast hh
      have hc : (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero ?_ Complex.I_ne_zero
        rw [Complex.ofReal_ne_zero]
        exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hhr
      have hrew : (∫ t in a..b, e1 (-(h : ℝ) * t)) =
          ∫ t in a..b, Complex.exp ((((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        unfold e1; congr 1; push_cast; ring
      rw [hrew, integral_exp_mul_complex hc]
      have he1 : Complex.exp ((((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * (b : ℂ)) = e1 (-(h : ℝ) * b) := by
        unfold e1; congr 1; push_cast; ring
      have he2 : Complex.exp ((((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) * (a : ℂ)) = e1 (-(h : ℝ) * a) := by
        unfold e1; congr 1; push_cast; ring
      rw [he1, he2]

/-! ### Part 2: 4-Fold Box Smoothing `smoothStep4` and Exact Fourier Expansion -/

/-- `n`-fold box average of a complex function on `ℝ`. -/
def boxAvgIter (δ : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n + 1, f => boxAvg δ (boxAvgIter δ n f)

/-- 4-fold box-smoothed periodized interval indicator. -/
def smoothStep4 (a b δ : ℝ) : ℝ → ℂ :=
  boxAvgIter δ 4 (fun x => ((stepPer a b x : ℝ) : ℂ))

lemma boxAvg_periodic {δ : ℝ} {f : ℝ → ℂ} (hper : ∀ x, f (x + 1) = f x) (x : ℝ) :
    boxAvg δ f (x + 1) = boxAvg δ f x := by
  unfold boxAvg; congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show x + 1 - u = (x - u) + 1 by ring, hper]

lemma boxAvgIter_periodic {δ : ℝ} {f : ℝ → ℂ} (hper : ∀ x, f (x + 1) = f x) (n : ℕ) (x : ℝ) :
    boxAvgIter δ n f (x + 1) = boxAvgIter δ n f x := by
  induction n generalizing x with
  | zero => exact hper x
  | succ k ih => exact boxAvg_periodic ih x

/-- `boxAvg δ f` is continuous whenever `f` is locally bounded and measurable. -/
lemma boxAvg_continuous_of_bounded {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℂ}
    (hm : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    Continuous (boxAvg δ f) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- Rewrite boxAvg δ f x = (1/δ) * ∫ t in (x - δ/2)..(x + δ/2), f t (via u = x - t)
  have hrew : ∀ x : ℝ, boxAvg δ f x = ((1 / δ : ℝ) : ℂ) * ∫ t in (x - δ / 2)..(x + δ / 2), f t := by
    intro x
    unfold boxAvg; congr 1
    have hc := intervalIntegral.integral_comp_sub_left f x (a := -(δ / 2)) (b := δ / 2)
    simpa [sub_neg_eq_add] using hc
  have hint_all : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    exact IntervalIntegrable.mono_fun (intervalIntegrable_const (c := M)) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg hM0]; exact hM t)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (δ / 2) (ε * δ / (4 * (M + 1))), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx
  have hdx : |x - x₀| < ε * δ / (4 * (M + 1)) := lt_of_lt_of_le hx (min_le_right _ _)
  rw [dist_eq_norm, hrew x, hrew x₀, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos zero_lt_one hδ)]
  -- Difference of ∫_{x-δ/2}^{x+δ/2} f - ∫_{x₀-δ/2}^{x₀+δ/2} f = ∫_{x₀+δ/2}^{x+δ/2} f - ∫_{x₀-δ/2}^{x-δ/2} f
  have hdiff : (∫ t in (x - δ / 2)..(x + δ / 2), f t) - (∫ t in (x₀ - δ / 2)..(x₀ + δ / 2), f t) =
      (∫ t in (x₀ + δ / 2)..(x + δ / 2), f t) - (∫ t in (x₀ - δ / 2)..(x - δ / 2), f t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_all (x₀ - δ / 2) (x - δ / 2))
      (hint_all (x - δ / 2) (x + δ / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_all (x₀ - δ / 2) (x₀ + δ / 2))
      (hint_all (x₀ + δ / 2) (x + δ / 2))
    linear_combination h1 - h2
  rw [hdiff]
  have hb1 : ‖∫ t in (x₀ + δ / 2)..(x + δ / 2), f t‖ ≤ M * |x - x₀| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := x₀ + δ / 2) (b := x + δ / 2)
      (C := M) (fun t _ => hM t)
    simpa [show (x + δ / 2) - (x₀ + δ / 2) = x - x₀ by ring, abs_sub_comm] using h
  have hb2 : ‖∫ t in (x₀ - δ / 2)..(x - δ / 2), f t‖ ≤ M * |x - x₀| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := x₀ - δ / 2) (b := x - δ / 2)
      (C := M) (fun t _ => hM t)
    simpa [show (x - δ / 2) - (x₀ - δ / 2) = x - x₀ by ring, abs_sub_comm] using h
  have htri : ‖(∫ t in (x₀ + δ / 2)..(x + δ / 2), f t) - (∫ t in (x₀ - δ / 2)..(x - δ / 2), f t)‖ ≤
      2 * M * |x - x₀| := by
    calc _ ≤ ‖∫ t in (x₀ + δ / 2)..(x + δ / 2), f t‖ + ‖∫ t in (x₀ - δ / 2)..(x - δ / 2), f t‖ := norm_sub_le _ _
      _ ≤ M * |x - x₀| + M * |x - x₀| := add_le_add hb1 hb2
      _ = 2 * M * |x - x₀| := by ring
  calc (1 / δ) * ‖(∫ t in (x₀ + δ / 2)..(x + δ / 2), f t) - (∫ t in (x₀ - δ / 2)..(x - δ / 2), f t)‖
      ≤ (1 / δ) * (2 * M * |x - x₀|) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ (1 / δ) * (2 * (M + 1) * |x - x₀|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [abs_nonneg (x - x₀)]
    _ < (1 / δ) * (2 * (M + 1) * (ε * δ / (4 * (M + 1)))) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdx (by positivity)) (by positivity)
    _ = ε / 2 := by field_simp [hδ.ne', (show M + 1 ≠ 0 by linarith)]; ring
    _ < ε := by linarith

lemma boxAvg_norm_le {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : ℝ) :
    ‖boxAvg δ f x‖ ≤ M := by
  unfold boxAvg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hδ)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => f (x - u))
    (a := -(δ / 2)) (b := δ / 2) (C := M) (fun u _ => hM (x - u))
  have hlen : |δ / 2 - -(δ / 2)| = δ := by rw [show δ / 2 - -(δ / 2) = δ by ring, abs_of_pos hδ]
  rw [hlen] at h
  calc (1 / δ) * ‖∫ u in (-(δ / 2))..(δ / 2), f (x - u)‖
      ≤ (1 / δ) * (M * δ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by field_simp [hδ.ne']

/-- Fourier coefficient of `boxAvg δ f` multiplies by `boxMult δ h` (by Fubini on `[0, 1] × [-δ/2, δ/2]`). -/
lemma integral_boxAvg_mul_e1 {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℂ}
    (hm : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hper : ∀ x, f (x + 1) = f x) (h : ℤ) :
    ∫ x in (0 : ℝ)..1, boxAvg δ f x * e1 (-(h : ℝ) * x) =
      boxMult δ h * ∫ x in (0 : ℝ)..1, f x * e1 (-(h : ℝ) * x) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hrew : (∫ x in (0 : ℝ)..1, boxAvg δ f x * e1 (-(h : ℝ) * x)) =
      ((1 / δ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..1, ∫ u in (-(δ / 2))..(δ / 2),
        f (x - u) * e1 (-(h : ℝ) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold boxAvg
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  rw [hrew]
  -- Swap ∫_0^1 and ∫_{-δ/2}^{δ/2} using Fubini on the product set Ioc 0 1 × Ioc (-δ/2) (δ/2)!
  have hswap : (∫ x in (0 : ℝ)..1, ∫ u in (-(δ / 2))..(δ / 2), f (x - u) * e1 (-(h : ℝ) * x)) =
      ∫ u in (-(δ / 2))..(δ / 2), ∫ x in (0 : ℝ)..1, f (x - u) * e1 (-(h : ℝ) * x) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by linarith : -(δ / 2) ≤ δ / 2)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -(δ / 2) ≤ δ / 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hint_prod : Integrable (Function.uncurry fun x u : ℝ => f (x - u) * e1 (-(h : ℝ) * x))
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc (-(δ / 2)) (δ / 2)))) := by
      have hmeas : Measurable (Function.uncurry fun x u : ℝ => f (x - u) * e1 (-(h : ℝ) * x)) := by
        have h1 : Measurable (fun p : ℝ × ℝ => f (p.1 - p.2)) := hm.comp (measurable_fst.sub measurable_snd)
        have h2 : Measurable (fun p : ℝ × ℝ => e1 (-(h : ℝ) * p.1)) :=
          (continuous_e1.comp (continuous_const.mul continuous_fst)).measurable
        exact h1.mul h2
      have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (-(δ / 2)) (δ / 2)))) := by
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (-(δ / 2)) (δ / 2))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        infer_instance
      refine Integrable.mono' (integrable_const M) hmeas.aestronglyMeasurable ?_
      filter_upwards with p
      change ‖f (p.1 - p.2) * e1 (-(h : ℝ) * p.1)‖ ≤ M
      rw [norm_mul, norm_e1, mul_one]; exact hM _
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap]
  -- For each u, shift x ↦ x - u using 1-periodicity of x ↦ f x * e1 (-h x)!
  have hinner : ∀ u : ℝ, (∫ x in (0 : ℝ)..1, f (x - u) * e1 (-(h : ℝ) * x)) =
      e1 (-(h : ℝ) * u) * ∫ x in (0 : ℝ)..1, f x * e1 (-(h : ℝ) * x) := by
    intro u
    have hsplit : ∀ x : ℝ, f (x - u) * e1 (-(h : ℝ) * x) =
        e1 (-(h : ℝ) * u) * (f (x - u) * e1 (-(h : ℝ) * (x - u))) := by
      intro x
      have he : e1 (-(h : ℝ) * x) = e1 (-(h : ℝ) * u) * e1 (-(h : ℝ) * (x - u)) := by
        rw [← e1_add]; congr 1; ring
      rw [he]; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul]
    have hshift_eq : ∫ x in (0 : ℝ)..1, f (x - u) * e1 (-(h : ℝ) * (x - u)) =
        ∫ x in (0 : ℝ)..1, f x * e1 (-(h : ℝ) * x) := by
      have hcomp := intervalIntegral.integral_comp_sub_right (fun y => f y * e1 (-(h : ℝ) * y)) u (a := 0) (b := 1)
      rw [hcomp]
      have hper_g : Function.Periodic (fun y => f y * e1 (-(h : ℝ) * y)) 1 := by
        intro y
        dsimp only
        rw [hper y, mul_add, mul_one, e1_add]
        have : e1 (-(h : ℝ)) = 1 := by simpa using e1_int (-h)
        rw [this, mul_one]
      have hsh := hper_g.intervalIntegral_add_eq (0 - u) 0
      simpa [show (0 - u) + 1 = 1 - u by ring, show -u + 1 = 1 - u by ring] using hsh
    rw [hshift_eq]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, integral_e1_box δ hδ h]

/-- Exact real-part pointwise upper/lower bounds and Fourier series of `smoothStep4`. -/
lemma smoothStep4_eq_tsum {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (x : ℝ) :
    smoothStep4 a b δ x = ∑' h : ℤ, stepCoeff a b h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  -- Measurability & boundedness of stepPer a b
  have hstep_bd : ∀ y : ℝ, ‖((stepPer a b y : ℝ) : ℂ)‖ ≤ max 0 (b - a) + 2 := by
    intro y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (stepPer_nonneg a b y)]
    unfold stepPer
    split_ifs with hlt
    · have hcard : (Finset.Icc (⌊a - y⌋ + 1) ⌊b - y⌋).card ≤ ⌊b - a⌋₊ + 2 := by
        rw [Int.card_Icc]
        have h1 : (⌊b - y⌋ : ℝ) - (⌊a - y⌋ : ℝ) ≤ (b - a) + 1 := by
          linarith [Int.floor_le (b - y), Int.lt_floor_add_one (a - y)]
        have h2 : (b - a) ≤ (⌊b - a⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (b - a)).le
        have h3 : (⌊b - y⌋ - ⌊a - y⌋ : ℤ) ≤ (⌊b - a⌋₊ : ℤ) + 2 := by
          have : ((⌊b - y⌋ - ⌊a - y⌋ : ℤ) : ℝ) ≤ ((⌊b - a⌋₊ + 2 : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        omega
      have hfl : (⌊b - a⌋₊ : ℝ) ≤ max 0 (b - a) := (Nat.floor_le (by linarith)).trans (le_max_right _ _)
      have hcR : ((Finset.Icc (⌊a - y⌋ + 1) ⌊b - y⌋).card : ℝ) ≤ (⌊b - a⌋₊ : ℝ) + 2 := by exact_mod_cast hcard
      linarith
    · positivity
  have hstep_meas : Measurable (fun y : ℝ => ((stepPer a b y : ℝ) : ℂ)) := by
    have hstep_r : Measurable (stepPer a b) := by
      unfold stepPer
      by_cases hlt : a < b
      · simp only [hlt, ↓reduceIte]
        have hrew : (fun y : ℝ => ((Finset.Icc (⌊a - y⌋ + 1) ⌊b - y⌋).card : ℝ)) =
            fun y : ℝ => (((⌊b - y⌋ - ⌊a - y⌋).toNat : ℕ) : ℝ) := by
          ext y; rw [Int.card_Icc]; congr 2; omega
        rw [hrew]
        have hm1 : Measurable (fun y : ℝ => ⌊a - y⌋) := Int.measurable_floor.comp (measurable_const.sub measurable_id)
        have hm2 : Measurable (fun y : ℝ => ⌊b - y⌋) := Int.measurable_floor.comp (measurable_const.sub measurable_id)
        exact (measurable_of_countable (fun z : ℤ => ((z.toNat : ℕ) : ℝ))).comp (hm2.sub hm1)
      · simp only [hlt, ↓reduceIte]; exact measurable_const
    exact Complex.continuous_ofReal.measurable.comp hstep_r
  -- Continuity, periodicity, and Fourier coefficients of smoothStep4
  set M := max 0 (b - a) + 2
  have hper0 : ∀ y, ((stepPer a b (y + 1) : ℝ) : ℂ) = ((stepPer a b y : ℝ) : ℂ) := fun y => by
    rw [stepPer_periodic]
  have hc1 : Continuous (boxAvgIter δ 1 (fun y => ((stepPer a b y : ℝ) : ℂ))) :=
    boxAvg_continuous_of_bounded hδ hstep_meas hstep_bd
  have hb1 : ∀ y, ‖boxAvgIter δ 1 (fun y => ((stepPer a b y : ℝ) : ℂ)) y‖ ≤ M :=
    boxAvg_norm_le hδ hstep_bd
  have hc2 : Continuous (boxAvgIter δ 2 (fun y => ((stepPer a b y : ℝ) : ℂ))) :=
    boxAvg_continuous_of_bounded hδ hc1.measurable hb1
  have hb2 : ∀ y, ‖boxAvgIter δ 2 (fun y => ((stepPer a b y : ℝ) : ℂ)) y‖ ≤ M :=
    boxAvg_norm_le hδ hb1
  have hc3 : Continuous (boxAvgIter δ 3 (fun y => ((stepPer a b y : ℝ) : ℂ))) :=
    boxAvg_continuous_of_bounded hδ hc2.measurable hb2
  have hb3 : ∀ y, ‖boxAvgIter δ 3 (fun y => ((stepPer a b y : ℝ) : ℂ)) y‖ ≤ M :=
    boxAvg_norm_le hδ hb2
  have hc4 : Continuous (smoothStep4 a b δ) :=
    boxAvg_continuous_of_bounded hδ hc3.measurable hb3
  have hper4 : Function.Periodic (smoothStep4 a b δ) 1 := boxAvgIter_periodic hper0 4
  have hfc4 : ∀ h : ℤ, ∫ y in (0 : ℝ)..1, smoothStep4 a b δ y * e1 (-(h : ℝ) * y) =
      stepCoeff a b h * (boxMult δ h) ^ 4 := by
    intro h
    have h4 : ∫ y in (0 : ℝ)..1, smoothStep4 a b δ y * e1 (-(h : ℝ) * y) =
        boxMult δ h * ∫ y in (0 : ℝ)..1, boxAvgIter δ 3 (fun y => ((stepPer a b y : ℝ) : ℂ)) y * e1 (-(h : ℝ) * y) :=
      integral_boxAvg_mul_e1 hδ hc3.measurable hb3 (boxAvgIter_periodic hper0 3) h
    have h3 : ∫ y in (0 : ℝ)..1, boxAvgIter δ 3 (fun y => ((stepPer a b y : ℝ) : ℂ)) y * e1 (-(h : ℝ) * y) =
        boxMult δ h * ∫ y in (0 : ℝ)..1, boxAvgIter δ 2 (fun y => ((stepPer a b y : ℝ) : ℂ)) y * e1 (-(h : ℝ) * y) :=
      integral_boxAvg_mul_e1 hδ hc2.measurable hb2 (boxAvgIter_periodic hper0 2) h
    have h2 : ∫ y in (0 : ℝ)..1, boxAvgIter δ 2 (fun y => ((stepPer a b y : ℝ) : ℂ)) y * e1 (-(h : ℝ) * y) =
        boxMult δ h * ∫ y in (0 : ℝ)..1, boxAvgIter δ 1 (fun y => ((stepPer a b y : ℝ) : ℂ)) y * e1 (-(h : ℝ) * y) :=
      integral_boxAvg_mul_e1 hδ hc1.measurable hb1 (boxAvgIter_periodic hper0 1) h
    have h1 : ∫ y in (0 : ℝ)..1, boxAvgIter δ 1 (fun y => ((stepPer a b y : ℝ) : ℂ)) y * e1 (-(h : ℝ) * y) =
        boxMult δ h * ∫ y in (0 : ℝ)..1, ((stepPer a b y : ℝ) : ℂ) * e1 (-(h : ℝ) * y) :=
      integral_boxAvg_mul_e1 hδ hstep_meas hstep_bd hper0 h
    rw [h4, h3, h2, h1, integral_stepPer_mul_e1 hab h]
    ring
  -- Lift to C(AddCircle (1 : ℝ), ℂ) and apply has_pointwise_sum_fourier_series_of_summable!
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hper4.lift, hc4.quotient_liftOn' _⟩
  have hcoeff_F : ∀ h : ℤ, fourierCoeff F h = stepCoeff a b h * (boxMult δ h) ^ 4 := by
    intro h
    rw [fourierCoeff_eq_intervalIntegral F h 0]
    simp only [zero_add, div_one, one_smul]
    have hcongr : ∀ y : ℝ, fourier (-h) (y : AddCircle (1 : ℝ)) • F (y : AddCircle (1 : ℝ)) =
        smoothStep4 a b δ y * e1 (-(h : ℝ) * y) := by
      intro y
      simp only [F, ContinuousMap.coe_mk, Function.Periodic.lift_coe, fourier_coe_apply, smul_eq_mul,
        e1, div_one]
      rw [mul_comm]; congr 2; push_cast; ring
    rw [intervalIntegral.integral_congr fun y _ => hcongr y]
    exact hfc4 h
  have hsumm : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = fun h => stepCoeff a b h * (boxMult δ h) ^ 4 from funext hcoeff_F]
    -- Bound ‖stepCoeff a b h * (boxMult δ h)^4‖ ≤ C / h^2 for h ≠ 0, summable over ℤ!
    refine Summable.of_norm_bounded_eventually (g := fun h : ℤ => (1 / (Real.pi ^ 5 * δ ^ 4)) * ((h : ℝ) ^ 2)⁻¹) ?_ ?_
    · have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simpa [Real.rpow_two] using Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)
      have hz : Summable (fun h : ℤ => ((h : ℝ) ^ 2)⁻¹) := by
        rw [summable_int_iff_summable_nat_and_neg]
        exact ⟨hp, by simpa using hp⟩
      exact hz.mul_left _
    · rw [Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun h hh => ?_
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hh ⊢
      by_contra hne
      apply hh
      rw [norm_mul, norm_pow]
      have h1 := norm_stepCoeff_le a b hne
      have h2 := norm_boxMult_le_inv δ hδ hne
      have hhr : (1 : ℝ) ≤ |(h : ℝ)| := by
        have h1 : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hne)
        have h2 : (1 : ℝ) ≤ ((h.natAbs : ℤ) : ℝ) := by exact_mod_cast h1
        rwa [Int.natCast_natAbs, Int.cast_abs] at h2
      have h3 : (1 / (Real.pi * |(h : ℝ)|)) * (1 / (Real.pi * |(h : ℝ)| * δ)) ^ 4 ≤
          1 / (Real.pi ^ 5 * δ ^ 4) * ((h : ℝ) ^ 2)⁻¹ := by
        have habs_sq : |(h : ℝ)| ^ 2 = (h : ℝ) ^ 2 := sq_abs _
        have hpow5 : |(h : ℝ)| ^ 2 ≤ |(h : ℝ)| ^ 5 := by
          have : 1 ≤ |(h : ℝ)| ^ 3 := one_le_pow₀ hhr
          nlinarith [sq_nonneg |(h : ℝ)|]
        have hrew5 : (1 / (Real.pi * |(h : ℝ)|)) * (1 / (Real.pi * |(h : ℝ)| * δ)) ^ 4 =
            (1 / (Real.pi ^ 5 * δ ^ 4)) * (|(h : ℝ)| ^ 5)⁻¹ := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hh0 : |(h : ℝ)| ≠ 0 := by linarith
          field_simp [hpi, hh0, hδ.ne']
        rw [hrew5]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← habs_sq]
        exact inv_anti₀ (by positivity) hpow5
      exact (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 4) (by positivity) (by positivity)).trans h3
  have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (x : AddCircle (1 : ℝ))
  have hval : F (x : AddCircle (1 : ℝ)) = smoothStep4 a b δ x := by
    change hper4.lift (x : AddCircle (1 : ℝ)) = smoothStep4 a b δ x
    exact hper4.lift_coe x
  rw [hval] at hsum
  have hterm : (fun h : ℤ => fourierCoeff F h • fourier h (x : AddCircle (1 : ℝ))) =
      fun h : ℤ => stepCoeff a b h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x) := by
    ext h
    rw [hcoeff_F h, fourier_coe_apply, smul_eq_mul, e1]
    congr 2; push_cast; ring
  rw [hterm] at hsum
  exact hsum.tsum_eq.symm

end

end FouvryIwaniec1997
