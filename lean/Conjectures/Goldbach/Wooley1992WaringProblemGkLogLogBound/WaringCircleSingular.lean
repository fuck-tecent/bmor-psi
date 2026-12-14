import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore

/-!
# Singular Series and Singular Integral for Wooley (1992)

Proves:
- Section 3: Absolute convergence, tail decay, multiplicativity, local-factor
  positivity (via Hensel lifting + orbit-size bound for `m = 4 * k`), and
  uniform positivity of the Waring singular series `S_{k, 4k}(n)`.
- Section 4: Oscillatory integral decay `‖v(β; P)‖ ≤ 4 P / (1 + P^k |β|)^(1/k)`
  and uniform positivity of the singular integral `J_{k, 4k}(ξ)` for `ξ ∈ [1, 3]`
  via Gaussian mollification.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 3: Singular Series Convergence and Uniform Positivity for `m = 4 * k` -/

/-- The `q`-th term `A(q, n)` of the singular series for `m` `k`-th powers. -/
noncomputable def singularTerm (k m q n : ℕ) : ℂ :=
  ((q : ℂ)⁻¹) ^ m *
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      completeSum k q (a : ℤ) ^ m * eAdd (-(a : ℝ) * (n : ℝ) / (q : ℝ))

/-- The singular series `S(n) = ∑_{q ≥ 1} A(q, n)`. -/
noncomputable def singularSeries (k m n : ℕ) : ℂ :=
  ∑' q : ℕ, if q = 0 then 0 else singularTerm k m q n

/-- The `p`-adic local factor `χ_p(n) = ∑_{l ≥ 0} A(p^l, n)`. -/
noncomputable def localFactor (k m p n : ℕ) : ℂ :=
  ∑' l : ℕ, singularTerm k m (p ^ l) n

/-- Partial sum of `A(q, n)` for `1 ≤ q ≤ Q`. -/
noncomputable def singularSeriesPartial (k m Q n : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, singularTerm k m q n

/-- `A(1, n) = 1`. -/
theorem singularTerm_one (k m n : ℕ) : singularTerm k m 1 n = 1 := by
  unfold singularTerm completeSum
  simp [eAdd_zero]

/-- Decay bound for `A(q, n)` when `m = 4 * k`: `‖A(q, n)‖ ≤ C / q^2`. -/
theorem exists_norm_singularTerm_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (n : ℕ),
      ‖singularTerm k (4 * k) q n‖ ≤ C / ((q : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε : (0 : ℝ) < 1 / (4 * (k : ℝ)) := by positivity
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_completeSum_le_rpow hk hε
  refine ⟨C₁ ^ (4 * k), pow_pos hC₁_pos (4 * k), fun q hq n => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold singularTerm
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          completeSum k q (a : ℤ) ^ (4 * k) * eAdd (-(a : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤
        (q : ℝ) * (C₁ * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ)))) ^ (4 * k) := by
    calc
      ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          completeSum k q (a : ℤ) ^ (4 * k) * eAdd (-(a : ℝ) * (n : ℝ) / (q : ℝ))‖
          ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖completeSum k q (a : ℤ) ^ (4 * k) * eAdd (-(a : ℝ) * (n : ℝ) / (q : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (C₁ * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ)))) ^ (4 * k) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        rw [norm_mul, norm_pow, norm_eAdd, mul_one]
        have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
        have hgcd : Int.gcd (a : ℤ) q = 1 := by
          simpa [Int.gcd] using hcop
        exact pow_le_pow_left₀ (norm_nonneg _) (hC₁ q hq (a : ℤ) hgcd) (4 * k)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
            (C₁ * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ)))) ^ (4 * k) := by
        simp
      _ ≤ (q : ℝ) * (C₁ * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ)))) ^ (4 * k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card ≤ q := by
          simpa [Finset.card_range] using Finset.card_filter_le (Finset.range q) (fun a => Nat.Coprime a q)
        exact_mod_cast hcard
  have hexp_eq : ((q : ℝ)⁻¹) ^ (4 * k) *
      ((q : ℝ) * (C₁ * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ)))) ^ (4 * k)) =
      C₁ ^ (4 * k) / ((q : ℝ) ^ 2) := by
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _) (4 * k), ← Real.rpow_mul hq_pos.le]
    have hpow_simp : (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ))) * ((4 * k : ℕ) : ℝ) =
        ((4 * k : ℕ) : ℝ) - 3 := by
      push_cast
      field_simp [hk_pos.ne']
      ring
    rw [hpow_simp, Real.rpow_sub hq_pos, Real.rpow_natCast,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hq_pos.ne']
    rw [one_div_pow, one_div_mul_cancel (pow_ne_zero (4 * k) hq_pos.ne')]
  calc
    ((q : ℝ)⁻¹) ^ (4 * k) *
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            completeSum k q (a : ℤ) ^ (4 * k) * eAdd (-(a : ℝ) * (n : ℝ) / (q : ℝ))‖
        ≤ ((q : ℝ)⁻¹) ^ (4 * k) *
            ((q : ℝ) * (C₁ * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (4 * (k : ℝ)))) ^ (4 * k)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C₁ ^ (4 * k) / ((q : ℝ) ^ 2) := hexp_eq

/-- The singular series is summable for `m = 4 * k`. -/
theorem summable_singularTerm {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else singularTerm k (4 * k) q n) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_singularTerm_le hk
  refine Summable.of_norm_bounded (g := fun q : ℕ => C / ((q : ℝ) ^ 2)) ?_ ?_
  · exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C |>.congr (fun q => by ring)
  · intro q
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp only [hq0, ↓reduceIte]
      exact hC q (by omega) n

/-- Uniform tail bound for the singular series: `‖S(n) - ∑_{1 ≤ q ≤ Q} A(q, n)‖ ≤ C / Q`. -/
theorem exists_singularSeries_tail_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (n : ℕ),
      ‖singularSeries k (4 * k) n - singularSeriesPartial k (4 * k) Q n‖ ≤ C / (Q : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_singularTerm_le hk
  refine ⟨2 * C₁, by positivity, fun Q hQ n => ?_⟩
  set f : ℕ → ℂ := fun q => if q = 0 then 0 else singularTerm k (4 * k) q n
  have hsum : Summable f := summable_singularTerm hk n
  have hpart : singularSeriesPartial k (4 * k) Q n = ∑ q ∈ Finset.range (Q + 1), f q := by
    unfold singularSeriesPartial
    have h0 : 0 ∈ Finset.range (Q + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [f, ↓reduceIte, zero_add]
    refine Finset.sum_bij (fun q _ => q) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_erase, Finset.mem_range]; omega
    · intro _ _ _ _ h; exact h
    · intro q hq
      rw [Finset.mem_erase, Finset.mem_range] at hq
      exact ⟨q, Finset.mem_Icc.mpr (by omega), rfl⟩
    · intro q hq
      rw [Finset.mem_Icc] at hq
      have hne : q ≠ 0 := by omega
      simp [hne]
  have hdiff : singularSeries k (4 * k) n - singularSeriesPartial k (4 * k) Q n =
      ∑' r : ℕ, f (r + (Q + 1)) := by
    unfold singularSeries
    rw [hpart]
    have hsplit := hsum.sum_add_tsum_nat_add (Q + 1)
    linear_combination hsplit.symm
  rw [hdiff]
  have hsum_shift : Summable (fun r : ℕ => f (r + (Q + 1))) :=
    (summable_nat_add_iff (Q + 1)).mpr hsum
  have htele_sum : Summable (fun r : ℕ => 1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ)) := by
    have hle : ∀ r : ℕ, 0 ≤ 1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ) := by
      intro r
      have h1 : (0 : ℝ) < ((r + Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + Q)
      have h2 : ((r + Q : ℕ) : ℝ) ≤ ((r + Q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + Q ≤ r + Q + 1)
      linarith [one_div_le_one_div_of_le h1 h2]
    have hbound : ∀ r : ℕ, 1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ) ≤
        1 / (((r + Q : ℕ) : ℝ) ^ 2) := by
      intro r
      have h1 : (0 : ℝ) < ((r + Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + Q)
      have h2 : (0 : ℝ) < ((r + Q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + Q + 1)
      have hcast : ((r + Q + 1 : ℕ) : ℝ) = ((r + Q : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsub : 1 / ((r + Q : ℕ) : ℝ) - 1 / (((r + Q : ℕ) : ℝ) + 1) =
          1 / (((r + Q : ℕ) : ℝ) * (((r + Q : ℕ) : ℝ) + 1)) := by
        field_simp [h1.ne', (by linarith : ((r + Q : ℕ) : ℝ) + 1 ≠ 0)]
        ring
      rw [hsub]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    have hsq : Summable (fun r : ℕ => 1 / (((r + Q : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff Q).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact Summable.of_nonneg_of_le hle hbound hsq
  have htele_val : (∑' r : ℕ, (1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ))) = 1 / (Q : ℝ) := by
    refine HasSum.tsum_eq ?_
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart_eq : ∀ N : ℕ,
          (∑ r ∈ Finset.range N, (1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ))) =
          1 / (Q : ℝ) - 1 / ((N + Q : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have : N + 1 + Q = N + Q + 1 := by omega
          rw [this]
          ring
      simp_rw [hpart_eq]
      have htend : Filter.Tendsto (fun N : ℕ => 1 / ((N + Q : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => ((N + Q : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
          exact_mod_cast (by omega : N ≤ N + Q)
        simpa [one_div] using tendsto_const_nhds.div_atTop (a := (1 : ℝ)) h1
      simpa using tendsto_const_nhds.sub htend
    · intro r
      have h1 : (0 : ℝ) < ((r + Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + Q)
      have h2 : ((r + Q : ℕ) : ℝ) ≤ ((r + Q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + Q ≤ r + Q + 1)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hterm_le : ∀ r : ℕ, ‖f (r + (Q + 1))‖ ≤
      2 * C₁ * (1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ)) := by
    intro r
    have hne : r + (Q + 1) ≠ 0 := by omega
    simp only [f, hne, ↓reduceIte]
    have h1 := hC₁ (r + (Q + 1)) (by omega) n
    have hpos : (0 : ℝ) < ((r + Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + Q)
    have hcast : ((r + (Q + 1) : ℕ) : ℝ) = ((r + Q : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((r + Q + 1 : ℕ) : ℝ) = ((r + Q : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1
    rw [hcast2]
    have hsub : 1 / ((r + Q : ℕ) : ℝ) - 1 / (((r + Q : ℕ) : ℝ) + 1) =
        1 / (((r + Q : ℕ) : ℝ) * (((r + Q : ℕ) : ℝ) + 1)) := by
      field_simp [hpos.ne', (by linarith : ((r + Q : ℕ) : ℝ) + 1 ≠ 0)]
      ring
    rw [hsub]
    have hle_den : ((r + Q : ℕ) : ℝ) * (((r + Q : ℕ) : ℝ) + 1) ≤
        (((r + Q : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
    have hinv : 1 / ((((r + Q : ℕ) : ℝ) + 1) ^ 2) ≤
        1 / (((r + Q : ℕ) : ℝ) * (((r + Q : ℕ) : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) hle_den
    have hstep : C₁ / ((((r + Q : ℕ) : ℝ) + 1) ^ 2) ≤
        2 * C₁ * (1 / (((r + Q : ℕ) : ℝ) * (((r + Q : ℕ) : ℝ) + 1))) := by
      have : C₁ / ((((r + Q : ℕ) : ℝ) + 1) ^ 2) = C₁ * (1 / ((((r + Q : ℕ) : ℝ) + 1) ^ 2)) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hinv hC₁_pos.le,
        show (0 : ℝ) ≤ 1 / (((r + Q : ℕ) : ℝ) * (((r + Q : ℕ) : ℝ) + 1)) by positivity]
    exact le_trans h1 hstep
  calc
    ‖∑' r : ℕ, f (r + (Q + 1))‖ ≤ ∑' r : ℕ, ‖f (r + (Q + 1))‖ :=
      norm_tsum_le_tsum_norm hsum_shift.norm
    _ ≤ ∑' r : ℕ, 2 * C₁ * (1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ)) :=
      Summable.tsum_le_tsum hterm_le hsum_shift.norm (htele_sum.mul_left (2 * C₁))
    _ = 2 * C₁ * ∑' r : ℕ, (1 / ((r + Q : ℕ) : ℝ) - 1 / ((r + Q + 1 : ℕ) : ℝ)) := tsum_mul_left
    _ = 2 * C₁ * (1 / (Q : ℝ)) := by rw [htele_val]
    _ = 2 * C₁ / (Q : ℝ) := by ring

/-- `completeSum k q a` depends only on `a mod q`. -/
lemma completeSum_eq_of_modEq {k q : ℕ} (hq : 0 < q) {a b : ℤ} (hab : a ≡ b [ZMOD (q : ℤ)]) :
    completeSum k q a = completeSum k q b := by
  unfold completeSum
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hmod := hab.mul_right ((r ^ k : ℕ) : ℤ)
  have heq := eAdd_div_eq_of_modEq hq hmod
  simpa only [Int.cast_mul, Int.cast_natCast] using heq

/-- Multiplicativity of `singularTerm` for coprime moduli `q₁, q₂`. -/
theorem singularTerm_mul_coprime {k m q₁ q₂ : ℕ} (hk : 1 ≤ k) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (n : ℕ) :
    singularTerm k m (q₁ * q₂) n = singularTerm k m q₁ n * singularTerm k m q₂ n := by
  unfold singularTerm
  have hq₁0 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
  have hq₂0 : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne'
  have hpref : (((q₁ * q₂ : ℕ) : ℂ)⁻¹) ^ m = ((q₁ : ℂ)⁻¹) ^ m * ((q₂ : ℂ)⁻¹) ^ m := by
    rw [Nat.cast_mul, mul_inv, mul_pow]
  rw [hpref]
  have hring : ((q₁ : ℂ)⁻¹) ^ m * ((q₂ : ℂ)⁻¹) ^ m *
      (∑ a ∈ (Finset.range (q₁ * q₂)).filter (fun a => Nat.Coprime a (q₁ * q₂)),
        completeSum k (q₁ * q₂) (a : ℤ) ^ m * eAdd (-(a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
      ((q₁ : ℂ)⁻¹) ^ m *
        (∑ a₁ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
          completeSum k q₁ (a₁ : ℤ) ^ m * eAdd (-(a₁ : ℝ) * (n : ℝ) / (q₁ : ℝ))) *
      (((q₂ : ℂ)⁻¹) ^ m *
        (∑ a₂ ∈ (Finset.range q₂).filter (fun a => Nat.Coprime a q₂),
          completeSum k q₂ (a₂ : ℤ) ^ m * eAdd (-(a₂ : ℝ) * (n : ℝ) / (q₂ : ℝ)))) := by
    suffices hsum :
        (∑ a ∈ (Finset.range (q₁ * q₂)).filter (fun a => Nat.Coprime a (q₁ * q₂)),
          completeSum k (q₁ * q₂) (a : ℤ) ^ m * eAdd (-(a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
        (∑ a₁ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
          completeSum k q₁ (a₁ : ℤ) ^ m * eAdd (-(a₁ : ℝ) * (n : ℝ) / (q₁ : ℝ))) *
        (∑ a₂ ∈ (Finset.range q₂).filter (fun a => Nat.Coprime a q₂),
          completeSum k q₂ (a₂ : ℤ) ^ m * eAdd (-(a₂ : ℝ) * (n : ℝ) / (q₂ : ℝ))) by
      rw [hsum]; ring
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    -- Bijection (a₁, a₂) ↦ (a₁ * q₂ + a₂ * q₁) % (q₁ * q₂)
    symm
    refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos hq₁ hq₂), ?_⟩
      have hmod12 : (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂) ≡ p.1 * q₂ + p.2 * q₁ [MOD q₁ * q₂] :=
        Nat.mod_modEq _ _
      rw [Nat.coprime_iff_gcd_eq_one, hmod12.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
      rw [Nat.coprime_mul_iff_right]
      refine ⟨?_, ?_⟩
      · have h1 : p.1 * q₂ + p.2 * q₁ ≡ p.1 * q₂ [MOD q₁] := by
          simp [Nat.ModEq, Nat.add_mul_mod_self_right]
        rw [Nat.coprime_iff_gcd_eq_one, h1.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
        exact hp.1.2.mul_left hcop.symm
      · have h2 : p.1 * q₂ + p.2 * q₁ ≡ p.2 * q₁ [MOD q₂] := by
          simp [Nat.ModEq]
        rw [Nat.coprime_iff_gcd_eq_one, h2.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
        exact hp.2.2.mul_left hcop
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hmod : p₁.1 * q₂ + p₁.2 * q₁ ≡ p₂.1 * q₂ + p₂.2 * q₁ [MOD q₁ * q₂] := heq
      have h1 : p₁.1 * q₂ ≡ p₂.1 * q₂ [MOD q₁] := by
        have h := hmod.of_dvd (dvd_mul_right q₁ q₂)
        simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using h
      have h2 : p₁.2 * q₁ ≡ p₂.2 * q₁ [MOD q₂] := by
        have h := hmod.of_dvd (dvd_mul_left q₂ q₁)
        simpa [Nat.ModEq, Nat.add_comm, Nat.add_mul_mod_self_right] using h
      have hv1 : p₁.1 = p₂.1 := by
        have h := Nat.ModEq.cancel_right_of_coprime hcop h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at h
        exact h
      have hv2 : p₁.2 = p₂.2 := by
        have h := Nat.ModEq.cancel_right_of_coprime hcop.symm h2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hp₁.2.1, Nat.mod_eq_of_lt hp₂.2.1] at h
        exact h
      exact Prod.ext hv1 hv2
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have : NeZero q₁ := ⟨hq₁.ne'⟩
      have : NeZero q₂ := ⟨hq₂.ne'⟩
      let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
      let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
      let a₁ : ℕ := ((a : ZMod q₁) * (u₂⁻¹ : (ZMod q₁)ˣ)).val
      let a₂ : ℕ := ((a : ZMod q₂) * (u₁⁻¹ : (ZMod q₂)ˣ)).val
      have ha₁_lt : a₁ < q₁ := ZMod.val_lt _
      have ha₂_lt : a₂ < q₂ := ZMod.val_lt _
      have ha₁_mod : a₁ * q₂ ≡ a [MOD q₁] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        have h1 : (a₁ : ZMod q₁) = (a : ZMod q₁) * (u₂⁻¹ : (ZMod q₁)ˣ) := ZMod.natCast_zmod_val _
        have h2 : (q₂ : ZMod q₁) = (u₂ : (ZMod q₁)ˣ) := by simp [u₂]
        rw [h1, h2, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      have ha₂_mod : a₂ * q₁ ≡ a [MOD q₂] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        have h1 : (a₂ : ZMod q₂) = (a : ZMod q₂) * (u₁⁻¹ : (ZMod q₂)ˣ) := ZMod.natCast_zmod_val _
        have h2 : (q₁ : ZMod q₂) = (u₁ : (ZMod q₂)ˣ) := by simp [u₁]
        rw [h1, h2, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      have ha₁_cop : Nat.Coprime a₁ q₁ := by
        have ha_q1 : Nat.Coprime a q₁ := (Nat.coprime_mul_iff_right.mp ha.2).1
        have hprod : Nat.Coprime (a₁ * q₂) q₁ := by
          rw [Nat.coprime_iff_gcd_eq_one, ha₁_mod.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
          exact ha_q1
        exact (Nat.coprime_mul_iff_left.mp hprod).1
      have ha₂_cop : Nat.Coprime a₂ q₂ := by
        have ha_q2 : Nat.Coprime a q₂ := (Nat.coprime_mul_iff_right.mp ha.2).2
        have hprod : Nat.Coprime (a₂ * q₁) q₂ := by
          rw [Nat.coprime_iff_gcd_eq_one, ha₂_mod.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
          exact ha_q2
        exact (Nat.coprime_mul_iff_left.mp hprod).1
      refine ⟨(a₁, a₂), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨ha₁_lt, ha₁_cop⟩, ⟨ha₂_lt, ha₂_cop⟩⟩
      · have hmod1 : a₁ * q₂ + a₂ * q₁ ≡ a [MOD q₁] := by
          have : a₁ * q₂ + a₂ * q₁ ≡ a₁ * q₂ [MOD q₁] := by simp [Nat.ModEq, Nat.add_mul_mod_self_right]
          exact this.trans ha₁_mod
        have hmod2 : a₁ * q₂ + a₂ * q₁ ≡ a [MOD q₂] := by
          have : a₁ * q₂ + a₂ * q₁ ≡ a₂ * q₁ [MOD q₂] := by
            simp [Nat.ModEq, Nat.add_comm, Nat.add_mul_mod_self_right]
          exact this.trans ha₂_mod
        have hmod12 : a₁ * q₂ + a₂ * q₁ ≡ a [MOD q₁ * q₂] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1] at hmod12
        exact hmod12
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
      set a : ℕ := (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
      have ha_mod : (a : ℤ) ≡ (p.1 : ℤ) * (q₂ : ℤ) + (p.2 : ℤ) * (q₁ : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
        exact_mod_cast Nat.mod_modEq (p.1 * q₂ + p.2 * q₁) (q₁ * q₂)
      -- First rewrite completeSum k (q₁ * q₂) a via completeSum_mul_coprime
      rw [completeSum_mul_coprime hk hq₁ hq₂ hcop (a : ℤ), mul_pow]
      -- Show completeSum k q₁ (a * q₂^(k-1)) = completeSum k q₁ p.1 by reindexing r ↦ r * q₂
      have hS1 : completeSum k q₁ ((a : ℤ) * (q₂ : ℤ) ^ (k - 1)) = completeSum k q₁ (p.1 : ℤ) := by
        have hmod1 : (a : ℤ) ≡ (p.1 : ℤ) * (q₂ : ℤ) [ZMOD (q₁ : ℤ)] := by
          have h1 := ha_mod.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_right q₁ q₂))
          have h2 : (p.1 : ℤ) * (q₂ : ℤ) + (p.2 : ℤ) * (q₁ : ℤ) ≡ (p.1 : ℤ) * (q₂ : ℤ) [ZMOD (q₁ : ℤ)] := by
            rw [Int.modEq_iff_dvd]; exact ⟨-(p.2 : ℤ), by ring⟩
          exact h1.trans h2
        have hmod1' : (a : ℤ) * (q₂ : ℤ) ^ (k - 1) ≡ (p.1 : ℤ) * (q₂ : ℤ) ^ k [ZMOD (q₁ : ℤ)] := by
          have := hmod1.mul_right ((q₂ : ℤ) ^ (k - 1))
          have hk_eq : (q₂ : ℤ) * (q₂ : ℤ) ^ (k - 1) = (q₂ : ℤ) ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          simpa [mul_assoc, hk_eq] using this
        rw [completeSum_eq_of_modEq hq₁ hmod1']
        have : NeZero q₁ := ⟨hq₁.ne'⟩
        rw [completeSum_eq_sum_zmod, completeSum_eq_sum_zmod]
        let u : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
        have hbij1 : Function.Bijective (fun r : ZMod q₁ => (u : ZMod q₁) * r) :=
          Function.bijective_iff_has_inverse.mpr
            ⟨fun r => ((u⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * r,
             fun r => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul],
             fun r => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
        refine Fintype.sum_bijective (fun r : ZMod q₁ => (u : ZMod q₁) * r) hbij1 _ _ (fun r => ?_)
        have hmod_r : ((p.1 : ℤ) * (q₂ : ℤ) ^ k * ((r.val ^ k : ℕ) : ℤ)) ≡
            ((p.1 : ℤ) * ((((u : ZMod q₁) * r).val ^ k : ℕ) : ℤ)) [ZMOD (q₁ : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_pow]
          have hu : (q₂ : ZMod q₁) = (u : ZMod q₁) := by simp [u]
          rw [hu]; ring
        have heq := eAdd_div_eq_of_modEq hq₁ hmod_r
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using heq
      have hS2 : completeSum k q₂ ((a : ℤ) * (q₁ : ℤ) ^ (k - 1)) = completeSum k q₂ (p.2 : ℤ) := by
        have hmod2 : (a : ℤ) ≡ (p.2 : ℤ) * (q₁ : ℤ) [ZMOD (q₂ : ℤ)] := by
          have h1 := ha_mod.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left q₂ q₁))
          have h2 : (p.1 : ℤ) * (q₂ : ℤ) + (p.2 : ℤ) * (q₁ : ℤ) ≡ (p.2 : ℤ) * (q₁ : ℤ) [ZMOD (q₂ : ℤ)] := by
            rw [Int.modEq_iff_dvd]; exact ⟨-(p.1 : ℤ), by ring⟩
          exact h1.trans h2
        have hmod2' : (a : ℤ) * (q₁ : ℤ) ^ (k - 1) ≡ (p.2 : ℤ) * (q₁ : ℤ) ^ k [ZMOD (q₂ : ℤ)] := by
          have := hmod2.mul_right ((q₁ : ℤ) ^ (k - 1))
          have hk_eq : (q₁ : ℤ) * (q₁ : ℤ) ^ (k - 1) = (q₁ : ℤ) ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          simpa [mul_assoc, hk_eq] using this
        rw [completeSum_eq_of_modEq hq₂ hmod2']
        have : NeZero q₂ := ⟨hq₂.ne'⟩
        rw [completeSum_eq_sum_zmod, completeSum_eq_sum_zmod]
        let u : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
        have hbij2 : Function.Bijective (fun r : ZMod q₂ => (u : ZMod q₂) * r) :=
          Function.bijective_iff_has_inverse.mpr
            ⟨fun r => ((u⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * r,
             fun r => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul],
             fun r => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
        refine Fintype.sum_bijective (fun r : ZMod q₂ => (u : ZMod q₂) * r) hbij2 _ _ (fun r => ?_)
        have hmod_r : ((p.2 : ℤ) * (q₁ : ℤ) ^ k * ((r.val ^ k : ℕ) : ℤ)) ≡
            ((p.2 : ℤ) * ((((u : ZMod q₂) * r).val ^ k : ℕ) : ℤ)) [ZMOD (q₂ : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_pow]
          have hu : (q₁ : ZMod q₂) = (u : ZMod q₂) := by simp [u]
          rw [hu]; ring
        have heq := eAdd_div_eq_of_modEq hq₂ hmod_r
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using heq
      -- Exponential factor
      have he_eq : eAdd (-(a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
          eAdd (-(p.1 : ℝ) * (n : ℝ) / (q₁ : ℝ)) * eAdd (-(p.2 : ℝ) * (n : ℝ) / (q₂ : ℝ)) := by
        rw [← eAdd_add]
        have hmod_e : (-(a : ℤ) * (n : ℤ)) ≡
            (-((p.1 : ℤ) * (q₂ : ℤ) + (p.2 : ℤ) * (q₁ : ℤ)) * (n : ℤ)) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] :=
          (ha_mod.neg).mul_right (n : ℤ)
        have heq := eAdd_div_eq_of_modEq (Nat.mul_pos hq₁ hq₂) hmod_e
        have hcast : (-(a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
            (((-(a : ℤ) * (n : ℤ) : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
          push_cast; rfl
        rw [hcast, heq]
        congr 1
        push_cast
        field_simp [hq₁0, hq₂0]
        ring
      rw [hS1, hS2, he_eq]
      ring
  exact hring

/-- The Hensel lifting threshold exponent `γ(k, p)`: `v_2(k) + 2` for `p = 2`, `v_p(k) + 1` for odd `p`. -/
def henselGamma (k p : ℕ) : ℕ :=
  if p = 2 then k.factorization 2 + 2 else k.factorization p + 1

/-- For `p` odd and `x ≡ 1 (mod p)`, `x^(p^τ) ≡ 1 (mod p^(τ+1))`. -/
lemma pow_prime_pow_modEq_one {p : ℕ} (hp : p.Prime) :
    ∀ (τ : ℕ) (x : ℕ), x ≡ 1 [MOD p] → x ^ (p ^ τ) ≡ 1 [MOD p ^ (τ + 1)] := by
  intro τ
  induction τ with
  | zero => intro x hx; simpa using hx
  | succ τ ih =>
    intro x hx
    have hstep := ih x hx
    have hpow_eq : x ^ (p ^ (τ + 1)) = (x ^ (p ^ τ)) ^ p := by rw [pow_succ, pow_mul]
    rw [hpow_eq]
    set y : ℕ := x ^ (p ^ τ)
    -- y ≡ 1 (mod p^(τ+1)), so y = 1 + t * p^(τ+1) or 1 = y + ...; work in ℤ
    have hZ : (y : ℤ) ≡ 1 [ZMOD ((p ^ (τ + 1) : ℕ) : ℤ)] := by exact_mod_cast hstep
    rw [Int.modEq_iff_dvd] at hZ
    obtain ⟨t, ht⟩ := hZ
    have hy_eq : (y : ℤ) = 1 - ((p ^ (τ + 1) : ℕ) : ℤ) * t := by linarith
    have hpowZ : (y : ℤ) ^ p ≡ 1 [ZMOD ((p ^ (τ + 2) : ℕ) : ℤ)] := by
      have hcomm : (1 + -(((p ^ (τ + 1) : ℕ) : ℤ) * t)) ^ p =
          ∑ i ∈ Finset.range (p + 1), (-(((p ^ (τ + 1) : ℕ) : ℤ) * t)) ^ i * 1 ^ (p - i) * (Nat.choose p i : ℤ) := by
        rw [add_comm, add_pow]
      rw [hy_eq, sub_eq_add_neg, hcomm]
      have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 := by
        rw [Finset.mem_erase, Finset.mem_range]; have := hp.two_le; omega
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have ht0 : (-(((p ^ (τ + 1) : ℕ) : ℤ) * t)) ^ 0 * 1 ^ (p - 0) * (Nat.choose p 0 : ℤ) = 1 := by simp
      have ht1 : (-(((p ^ (τ + 1) : ℕ) : ℤ) * t)) ^ 1 * 1 ^ (p - 1) * (Nat.choose p 1 : ℤ) =
          -((p ^ (τ + 2) : ℕ) : ℤ) * t := by
        simp only [pow_one, one_pow, mul_one, Nat.choose_one_right, Nat.cast_pow]
        rw [pow_succ]; ring
      rw [ht0, ht1]
      have hdvd_tail : ((p ^ (τ + 2) : ℕ) : ℤ) ∣
          ∑ i ∈ ((Finset.range (p + 1)).erase 0).erase 1,
            (-(((p ^ (τ + 1) : ℕ) : ℤ) * t)) ^ i * 1 ^ (p - i) * (Nat.choose p i : ℤ) := by
        refine Finset.dvd_sum (fun i hi => ?_)
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        have hi2 : 2 ≤ i := by omega
        have hle : τ + 2 ≤ (τ + 1) * i := by nlinarith
        have hd1 : ((p ^ (τ + 2) : ℕ) : ℤ) ∣ ((p ^ ((τ + 1) * i) : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hle)
        have hd2 : ((p ^ ((τ + 1) * i) : ℕ) : ℤ) ∣ (-(((p ^ (τ + 1) : ℕ) : ℤ) * t)) ^ i := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_mul]
          push_cast
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hd1.trans hd2) _) _
      obtain ⟨s, hs⟩ := hdvd_tail
      rw [hs, Int.modEq_iff_dvd]
      exact ⟨t - s, by ring⟩
    exact_mod_cast hpowZ

/-- Iterative sumset `A r` in `ZMod M` starting from `H` and adding `insert 0 H`. -/
private def reachableSet {M : ℕ} (H : Finset (ZMod M)) : ℕ → Finset (ZMod M)
  | 0 => H
  | r + 1 => (reachableSet H r).biUnion (fun a => (insert 0 H).image (fun s => a + s))

/-- Non-singular solvability modulo `p^(henselGamma k p)` for `m = 4 * k` variables:
every `n : ℕ` can be written as `∑ i : Fin (4 * k), (x i)^k ≡ n [MOD p^γ]` with `¬ p ∣ x ⟨0, _⟩`. -/
theorem exists_nonsingular_sol_mod_primePow {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (n : ℕ) :
    ∃ x : Fin (4 * k) → ℕ, ¬ p ∣ x ⟨0, by omega⟩ ∧
      (∑ i : Fin (4 * k), (x i) ^ k) ≡ n [MOD p ^ (henselGamma k p)] := by
  set τ : ℕ := k.factorization p
  set γ : ℕ := henselGamma k p
  have hptau_dvd : p ^ τ ∣ k := Nat.ordProj_dvd k p
  have hptau_le : p ^ τ ≤ k := Nat.le_of_dvd (by omega) hptau_dvd
  by_cases hp2 : p = 2
  · -- Case p = 2: 2^γ = 4 * 2^τ ≤ 4 * k, use r copies of 1 and (4*k - r) copies of 0
    subst hp2
    have hγ : γ = τ + 2 := by simp [γ, henselGamma, τ]
    have hM_le : 2 ^ γ ≤ 4 * k := by
      rw [hγ, pow_add]
      have : 2 ^ 2 = 4 := by norm_num
      rw [this]
      omega
    have hM_pos : 0 < 2 ^ γ := pow_pos (by norm_num) γ
    set r : ℕ := if n % 2 ^ γ = 0 then 2 ^ γ else n % 2 ^ γ
    have hr1 : 1 ≤ r := by
      dsimp only [r]
      split_ifs with h0
      · exact hM_pos
      · omega
    have hr_le : r ≤ 4 * k := by
      dsimp only [r]
      split_ifs
      · exact hM_le
      · exact le_trans (Nat.mod_lt n hM_pos).le hM_le
    have hr_mod : r ≡ n [MOD 2 ^ γ] := by
      dsimp only [r]
      split_ifs with h0
      · rw [Nat.ModEq, Nat.mod_self, h0]
      · exact Nat.mod_modEq n (2 ^ γ)
    refine ⟨fun i => if i.val < r then 1 else 0, ?_, ?_⟩
    · have h0lt : (0 : ℕ) < r := by omega
      simp [h0lt]
    · have hsum : (∑ i : Fin (4 * k), (if i.val < r then 1 else 0) ^ k) = r := by
        have hterm : ∀ i : Fin (4 * k), (if i.val < r then 1 else 0) ^ k = if i.val < r then 1 else 0 := by
          intro i; split_ifs <;> simp [zero_pow (by omega : k ≠ 0)]
        simp_rw [hterm]
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter (fun i : Fin (4 * k) => i.val < r)).card = r := by
          have hbij : (Finset.univ.filter (fun i : Fin (4 * k) => i.val < r)).card =
              (Finset.range r).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro j hj
              rw [Finset.mem_range] at hj
              exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
          rw [hbij, Finset.card_range]
        exact_mod_cast hcard
      rw [hsum]
      exact hr_mod
  · -- Case p odd: orbit-size argument on ZMod (p^(τ+1))
    have hγ : γ = τ + 1 := by simp [γ, henselGamma, hp2, τ]
    set M : ℕ := p ^ γ
    have hM_pos : 0 < M := pow_pos hp.pos γ
    have : NeZero M := ⟨hM_pos.ne'⟩
    have : Fact p.Prime := ⟨hp⟩
    -- Define the subgroup H of k-th powers of units in ZMod M
    let H : Finset (ZMod M) := Finset.univ.image (fun u : (ZMod M)ˣ => ((u : ZMod M) ^ k))
    have hone_H : (1 : ZMod M) ∈ H :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
    have hH_mul : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H := by
      intro h₁ hh₁ h₂ hh₂
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hh₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hh₂
      refine Finset.mem_image.mpr ⟨u₁ * u₂, Finset.mem_univ _, ?_⟩
      simp [mul_pow]
    have hH_unit : ∀ h ∈ H, IsUnit h := by
      intro h hh
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hh
      exact (Units.isUnit u).pow k
    -- Every h ∈ H satisfies h^(p - 1) = 1 in ZMod M
    have hH_pow_pm1 : ∀ h ∈ H, h ^ (p - 1) = 1 := by
      intro h hh
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hh
      rw [← pow_mul]
      have htot : Nat.totient M = p ^ τ * (p - 1) := by
        have hM_eq : M = p ^ (τ + 1) := by dsimp only [M]; rw [hγ]
        rw [hM_eq, Nat.totient_prime_pow hp (by omega)]
        simp
      obtain ⟨c, hc⟩ := hptau_dvd
      have hmul : k * (p - 1) = Nat.totient M * c := by rw [htot, hc]; ring
      rw [hmul, pow_mul, ← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one, one_pow]
    -- Reduction mod p is injective on H
    have hH_inj_mod_p : ∀ h₁ ∈ H, ∀ h₂ ∈ H,
        (h₁.val : ℤ) ≡ (h₂.val : ℤ) [ZMOD (p : ℤ)] → h₁ = h₂ := by
      intro h₁ hh₁ h₂ hh₂ hmod
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hh₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hh₂
      let w : (ZMod M)ˣ := (u₁ ^ k) * (u₂ ^ k)⁻¹
      have hw_mem : (w : ZMod M) ∈ H := by
        refine Finset.mem_image.mpr ⟨u₁ * u₂⁻¹, Finset.mem_univ _, ?_⟩
        simp [w, mul_pow]
      have hw_pm1 : (w : ZMod M) ^ (p - 1) = 1 := hH_pow_pm1 _ hw_mem
      have hw_mod1 : ((w : ZMod M).val : ℕ) ≡ 1 [MOD p] := by
        have h1 : ((u₁ ^ k : (ZMod M)ˣ) : ZMod M).val ≡ ((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val [MOD p] := by
          exact_mod_cast hmod
        have h2 : ((w : ZMod M).val : ℕ) * ((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val ≡
            ((u₁ ^ k : (ZMod M)ˣ) : ZMod M).val [MOD p] := by
          have hM : ((w : ZMod M).val : ℕ) * ((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val ≡
              ((u₁ ^ k : (ZMod M)ˣ) : ZMod M).val [MOD M] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val]
            simp [w]
          exact hM.of_dvd (dvd_pow_self p (by omega : γ ≠ 0))
        have h3 : ((w : ZMod M).val : ℕ) * ((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val ≡
            1 * ((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val [MOD p] := by
          rw [one_mul]; exact h2.trans h1
        have hcop_u2 : Nat.Coprime (((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val) p := by
          have hcopM : Nat.Coprime (((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val) M := by
            have := ZMod.isUnit_iff_coprime (((u₂ ^ k : (ZMod M)ˣ) : ZMod M).val) M
            rw [ZMod.natCast_zmod_val] at this
            exact this.mp (Units.isUnit (u₂ ^ k))
          exact Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : γ ≠ 0)) hcopM
        exact Nat.ModEq.cancel_right_of_coprime hcop_u2.symm h3
      have hw_ptau : (w : ZMod M) ^ (p ^ τ) = 1 := by
        have h1 := pow_prime_pow_modEq_one hp τ ((w : ZMod M).val) hw_mod1
        rw [← hγ] at h1
        rw [← ZMod.natCast_eq_natCast_iff] at h1
        simpa [ZMod.natCast_zmod_val] using h1
      have hcop_exp : Nat.Coprime (p ^ τ) (p - 1) := by
        have h1 : Nat.Coprime p (p - 1) := by
          have : p = (p - 1) + 1 := by have := hp.two_le; omega
          rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
        exact h1.pow_left τ
      have hw_u : w = 1 := by
        have h1 : orderOf w ∣ p ^ τ := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hw_ptau))
        have h2 : orderOf w ∣ p - 1 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hw_pm1))
        have h3 : orderOf w ∣ Nat.gcd (p ^ τ) (p - 1) := Nat.dvd_gcd h1 h2
        rw [hcop_exp.gcd_eq_one, Nat.dvd_one] at h3
        exact orderOf_eq_one_iff.mp h3
      have hEq : u₁ ^ k = u₂ ^ k := by
        have := congrArg (· * u₂ ^ k) hw_u
        simpa [w] using this
      simpa using congrArg Units.val hEq
    -- Lower bound on |H|: |H| ≥ (p - 1) / gcd(k, p - 1)
    have hH_card : (p - 1) / Nat.gcd k (p - 1) ≤ H.card := by
      set d : ℕ := Nat.gcd k (p - 1)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (p - 1) (by omega)
      have hd_dvd : d ∣ (p - 1) := Nat.gcd_dvd_right k (p - 1)
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
      -- Map j ∈ range ((p - 1) / d) to ((g^j).val : ZMod M)^k ∈ H
      let ψ : ℕ → ZMod M := fun j => ((((g ^ j : (ZMod p)ˣ) : ZMod p).val : ZMod M)) ^ k
      have hψ_mem : ∀ j ∈ Finset.range ((p - 1) / d), ψ j ∈ H := by
        intro j _
        have hcop_j : Nat.Coprime (((g ^ j : (ZMod p)ˣ) : ZMod p).val) M := by
          have hne : ((g ^ j : (ZMod p)ˣ) : ZMod p).val ≠ 0 :=
            fun hz => Units.ne_zero (g ^ j) ((ZMod.val_eq_zero _).mp hz)
          have hlt : ((g ^ j : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt _
          have hnd : ¬ p ∣ ((g ^ j : (ZMod p)ˣ) : ZMod p).val := Nat.not_dvd_of_pos_of_lt (by omega) hlt
          exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right γ
        refine Finset.mem_image.mpr ⟨ZMod.unitOfCoprime _ hcop_j, Finset.mem_univ _, ?_⟩
        simp [ψ]
      have hψ_inj : Set.InjOn ψ (Finset.range ((p - 1) / d) : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        -- Reduce heq mod p
        have hmodp : (((g ^ j₁ : (ZMod p)ˣ) : ZMod p).val ^ k : ℕ) ≡
            (((g ^ j₂ : (ZMod p)ˣ) : ZMod p).val ^ k : ℕ) [MOD p] := by
          have hM : (((g ^ j₁ : (ZMod p)ˣ) : ZMod p).val ^ k : ℕ) ≡
              (((g ^ j₂ : (ZMod p)ˣ) : ZMod p).val ^ k : ℕ) [MOD M] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simpa [ψ] using heq
          exact hM.of_dvd (dvd_pow_self p (by omega : γ ≠ 0))
        have hg_eq : (g ^ j₁) ^ k = (g ^ j₂) ^ k := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
          have h1 := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmodp
          simpa [ZMod.natCast_zmod_val] using h1
        rw [← pow_mul, ← pow_mul] at hg_eq
        have hmod_ord := (pow_inj_mod (x := g) (n := j₁ * k) (m := j₂ * k)).mp hg_eq
        rw [hord] at hmod_ord
        have hmodeq : j₁ * k ≡ j₂ * k [MOD p - 1] := hmod_ord
        have h1 : j₁ * (k / d) ≡ j₂ * (k / d) [MOD (p - 1) / d] := by
          have hmul_d : (j₁ * (k / d)) * d ≡ (j₂ * (k / d)) * d [MOD ((p - 1) / d) * d] := by
            have hk_d : (k / d) * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k (p - 1))
            have hp_d : ((p - 1) / d) * d = p - 1 := Nat.div_mul_cancel hd_dvd
            simpa [mul_assoc, hk_d, hp_d] using hmodeq
          exact Nat.ModEq.mul_right_cancel' hd_pos.ne' hmul_d
        have hcop_kd : Nat.Coprime (k / d) ((p - 1) / d) := Nat.coprime_div_gcd_div_gcd hd_pos
        have h2 := Nat.ModEq.cancel_right_of_coprime hcop_kd.symm h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at h2
        exact h2
      have hle := Finset.card_le_card_of_injOn ψ hψ_mem hψ_inj
      simpa [Finset.card_range] using hle
    -- Every nonzero H-orbit has size H.card
    have horbit_card : ∀ x : ZMod M, x ≠ 0 → (H.image (fun h => h * x)).card = H.card := by
      intro x hx0
      rw [Finset.card_image_of_injOn]
      intro h₁ hh₁ h₂ hh₂ heq
      apply hH_inj_mod_p h₁ hh₁ h₂ hh₂
      have hdiff : (h₁ - h₂) * x = 0 := by linear_combination heq
      have hM_dvd : M ∣ ((h₁.val : ℤ) - (h₂.val : ℤ)).natAbs * x.val := by
        have hZ : ((M : ℤ) ∣ ((h₁.val : ℤ) - (h₂.val : ℤ)) * (x.val : ℤ)) := by
          rw [← Int.modEq_zero_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact hdiff
        have hnat := Int.ofNat_dvd_left.mp hZ
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
        exact hnat
      have hx_ndvd : ¬ M ∣ x.val := by
        intro hdvd
        have hlt : x.val < M := ZMod.val_lt x
        have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun hz => hx0 ((ZMod.val_eq_zero x).mp hz))
        exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
      have hp_dvd_diff : p ∣ ((h₁.val : ℤ) - (h₂.val : ℤ)).natAbs := by
        by_contra hnd
        have hcop_diff : Nat.Coprime ((h₁.val : ℤ) - (h₂.val : ℤ)).natAbs M :=
          (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right γ
        exact hx_ndvd (hcop_diff.symm.dvd_of_dvd_mul_left hM_dvd)
      have hpZ : (p : ℤ) ∣ ((h₁.val : ℤ) - (h₂.val : ℤ)) := Int.ofNat_dvd_left.mpr hp_dvd_diff
      exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hpZ)
    -- Define reachable sets A r (sums of r+1 elements: first in H, rest in H ∪ {0})
    let A : ℕ → Finset (ZMod M) := reachableSet H
    have hA_zero : A 0 = H := rfl
    have hA_succ : ∀ r, A (r + 1) = (A r).biUnion (fun a => (insert 0 H).image (fun s => a + s)) :=
      fun _ => rfl
    have hA_sub : ∀ r, A r ⊆ A (r + 1) := by
      intro r a ha
      rw [hA_succ]
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, by simp⟩⟩
    have hA_inv : ∀ r, ∀ h ∈ H, ∀ a ∈ A r, h * a ∈ A r := by
      intro r
      induction r with
      | zero => intro h hh a ha; rw [hA_zero] at ha ⊢; exact hH_mul h hh a ha
      | succ r ih =>
        intro h hh a ha
        rw [hA_succ] at ha ⊢
        obtain ⟨a', ha', hs'⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
        refine Finset.mem_biUnion.mpr ⟨h * a', ih h hh a' ha', ?_⟩
        rw [mul_add]
        refine Finset.mem_image.mpr ⟨h * s, ?_, rfl⟩
        rcases Finset.mem_insert.mp hs with rfl | hsH
        · simp
        · exact Finset.mem_insert_of_mem (hH_mul h hh s hsH)
    -- Representation lemma for A r
    have hA_rep : ∀ r : ℕ, ∀ z ∈ A r, ∃ x : Fin (r + 1) → ℕ,
        ¬ p ∣ x ⟨0, by omega⟩ ∧ (∑ i : Fin (r + 1), ((x i : ZMod M) ^ k)) = z := by
      intro r
      induction r with
      | zero =>
        intro z hz
        rw [hA_zero] at hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        refine ⟨fun _ => (u : ZMod M).val, ?_, ?_⟩
        · have hcopM : Nat.Coprime ((u : ZMod M).val) M := by
            have := ZMod.isUnit_iff_coprime ((u : ZMod M).val) M
            rw [ZMod.natCast_zmod_val] at this
            exact this.mp (Units.isUnit u)
          have hcop_p : Nat.Coprime ((u : ZMod M).val) p :=
            Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : γ ≠ 0)) hcopM
          exact hp.coprime_iff_not_dvd.mp hcop_p.symm
        · simp
      | succ r ih =>
        intro z hz
        rw [hA_succ] at hz
        obtain ⟨a', ha', hs'⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
        obtain ⟨x', hx0, hsum'⟩ := ih a' ha'
        have hs_rep : ∃ y : ℕ, ((y : ZMod M) ^ k) = s := by
          rcases Finset.mem_insert.mp hs with rfl | hsH
          · exact ⟨0, by simp [zero_pow (by omega : k ≠ 0)]⟩
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hsH
            exact ⟨(u : ZMod M).val, by simp⟩
        obtain ⟨y, hy⟩ := hs_rep
        refine ⟨Fin.snoc x' y, ?_, ?_⟩
        · have h0eq : (⟨0, by omega⟩ : Fin (r + 1 + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
          rw [h0eq, Fin.snoc_castSucc]
          exact hx0
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hsum', hy]
    -- Growth of (A r).card
    have hA_growth : ∀ r : ℕ, A r = Finset.univ ∨
        (A (r + 1)).card ≥ (A r).card + (if (0 : ZMod M) ∈ A (r + 1) \ A r ∧
            (A (r + 1) \ A r).card = 1 then 1 else H.card) := by
      intro r
      by_cases huniv : A r = Finset.univ
      · exact Or.inl huniv
      · right
        have hdiff_ne : (A (r + 1) \ A r).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          -- Then A r is closed under + 1
          have hclosed : ∀ a ∈ A r, a + 1 ∈ A r := by
            intro a ha
            apply hempty
            rw [hA_succ]
            exact Finset.mem_biUnion.mpr ⟨a, ha,
              Finset.mem_image.mpr ⟨1, Finset.mem_insert_of_mem hone_H, rfl⟩⟩
          have hone_Ar : (1 : ZMod M) ∈ A r := by
            have hall1 : ∀ j, (1 : ZMod M) ∈ A j := by
              intro j
              induction j with
              | zero => exact hone_H
              | succ j ih' => exact hA_sub j ih'
            exact hall1 r
          have hall : ∀ t : ℕ, ((t + 1 : ℕ) : ZMod M) ∈ A r := by
            intro t
            induction t with
            | zero => simpa using hone_Ar
            | succ t iht =>
              have h := hclosed _ iht
              have heq : (((t + 1 + 1 : ℕ) : ZMod M)) = ((t + 1 : ℕ) : ZMod M) + 1 := by
                push_cast; ring
              rwa [heq]
          apply huniv
          ext z
          simp only [Finset.mem_univ, iff_true]
          have hmem := hall (z.val + M - 1)
          have heq : ((z.val + M - 1 + 1 : ℕ) : ZMod M) = z := by
            have : z.val + M - 1 + 1 = z.val + M := by omega
            rw [this, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
          rwa [heq] at hmem
        have hcard_eq : (A (r + 1)).card = (A r).card + (A (r + 1) \ A r).card := by
          have := Finset.card_sdiff_add_card_eq_card (hA_sub r)
          omega
        rw [hcard_eq]
        split_ifs with h0only
        · omega
        · -- There exists a nonzero x ∈ A (r + 1) \ A r
          have hex_nz : ∃ x ∈ A (r + 1) \ A r, x ≠ 0 := by
            by_contra hno
            push Not at hno
            obtain ⟨x, hx⟩ := hdiff_ne
            have hx0 : x = 0 := hno x hx
            subst hx0
            have hsub : A (r + 1) \ A r = {0} := by
              ext y; simp only [Finset.mem_singleton]
              exact ⟨fun hy => hno y hy, fun hy => hy ▸ hx⟩
            exact h0only ⟨hx, by rw [hsub, Finset.card_singleton]⟩
          obtain ⟨x, hx, hx0⟩ := hex_nz
          have horb_sub : H.image (fun h => h * x) ⊆ A (r + 1) \ A r := by
            intro y hy
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
            rw [Finset.mem_sdiff] at hx ⊢
            refine ⟨hA_inv (r + 1) h hh x hx.1, fun hmem => hx.2 ?_⟩
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hh
            have hinv_mem : ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ k ∈ H :=
              Finset.mem_image.mpr ⟨u⁻¹, Finset.mem_univ _, rfl⟩
            have hback := hA_inv r _ hinv_mem _ hmem
            have hcancel : (((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ k) * (((u : ZMod M) ^ k) * x) = x := by
              rw [← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_mul]
            rwa [hcancel] at hback
          have hle := Finset.card_le_card horb_sub
          rw [horbit_card x hx0] at hle
          omega
    -- Deduce A (4 * k - 1) = Finset.univ
    have hA_full : A (4 * k - 1) = Finset.univ := by
      by_contra hne
      have hne_all : ∀ r ≤ 4 * k - 1, A r ≠ Finset.univ := by
        intro r hr heq
        apply hne
        have hsub : A r ⊆ A (4 * k - 1) := by
          have : ∀ d, A r ⊆ A (r + d) := by
            intro d; induction d with
            | zero => exact Subset.rfl
            | succ d ih => exact Subset.trans ih (hA_sub (r + d))
          simpa [Nat.add_sub_of_le hr] using this (4 * k - 1 - r)
        rw [heq] at hsub
        exact Finset.eq_univ_iff_forall.mpr (fun z => hsub (Finset.mem_univ z))
      -- At most one r has 0 ∈ A (r + 1) \ A r
      have hcard_lower : ∀ r ≤ 4 * k - 1,
          (A r).card ≥ (r + 1) * H.card - (if (0 : ZMod M) ∈ A r then H.card else 0) := by
        intro r
        induction r with
        | zero =>
          intro _
          have h0not : (0 : ZMod M) ∉ H := fun h0 => by
            have hu := hH_unit 0 h0
            have hM1 : 1 < M := one_lt_pow₀ hp.one_lt (by omega)
            have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
            exact not_isUnit_zero hu
          rw [hA_zero]
          simp [h0not]
        | succ r ih =>
          intro hr
          have hih := ih (by omega)
          have hstep := (hA_growth r).resolve_left (hne_all r (by omega))
          by_cases h0r : (0 : ZMod M) ∈ A r
          · have h0r1 : (0 : ZMod M) ∈ A (r + 1) := hA_sub r h0r
            have hnot_sdiff : ¬ ((0 : ZMod M) ∈ A (r + 1) \ A r) := by
              rw [Finset.mem_sdiff]; intro h; exact h.2 h0r
            simp only [hnot_sdiff, false_and, ↓reduceIte] at hstep
            simp only [h0r, h0r1, ↓reduceIte] at hih ⊢
            have : (r + 1 + 1) * H.card = (r + 1) * H.card + H.card := by ring
            omega
          · by_cases h0r1 : (0 : ZMod M) ∈ A (r + 1)
            · simp only [h0r, h0r1, ↓reduceIte] at hih ⊢
              have : (r + 1 + 1) * H.card - H.card = (r + 1) * H.card := by
                have h1 : (r + 1 + 1) * H.card = (r + 1) * H.card + H.card := by ring
                omega
              omega
            · have hnot_sdiff : ¬ ((0 : ZMod M) ∈ A (r + 1) \ A r) := by
                rw [Finset.mem_sdiff]; intro h; exact h0r1 h.1
              simp only [hnot_sdiff, false_and, ↓reduceIte] at hstep
              simp only [h0r, h0r1, ↓reduceIte] at hih ⊢
              have : (r + 1 + 1) * H.card = (r + 1) * H.card + H.card := by ring
              omega
      have hlast := hcard_lower (4 * k - 1) le_rfl
      have hcard_le_M : (A (4 * k - 1)).card ≤ M := by
        simpa [ZMod.card] using Finset.card_le_univ (A (4 * k - 1))
      -- Show (4 * k - 1) * H.card > M
      have hM_lt : M < (4 * k - 1) * H.card := by
        set d : ℕ := Nat.gcd k (p - 1)
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (p - 1) (by omega)
        have hcop_pd : Nat.Coprime (p ^ τ) d := by
          have h1 : Nat.Coprime p (p - 1) := by
            have : p = (p - 1) + 1 := by have := hp.two_le; omega
            rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
          exact (h1.pow_left τ).coprime_dvd_right (Nat.gcd_dvd_right k (p - 1))
        have hmul_dvd : p ^ τ * d ∣ k := hcop_pd.mul_dvd_of_dvd_of_dvd hptau_dvd (Nat.gcd_dvd_left k (p - 1))
        have hmul_le : p ^ τ * d ≤ k := Nat.le_of_dvd (by omega) hmul_dvd
        have hM_eq : M = p ^ τ * p := by dsimp only [M]; rw [hγ, pow_succ]
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hstep1 : M * d ≤ k * p := by rw [hM_eq]; nlinarith
        have hstep2 : k * p < (4 * k - 1) * (p - 1) := by
          zify [show 1 ≤ 4 * k by omega, show 1 ≤ p by omega]
          nlinarith
        have hstep3 : M * d < (4 * k - 1) * (p - 1) := lt_of_le_of_lt hstep1 hstep2
        have hdiv_eq : ((p - 1) / d) * d = p - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right k (p - 1))
        have hstep4 : M * d < (4 * k - 1) * ((p - 1) / d) * d := by
          rw [mul_assoc, hdiv_eq]; exact hstep3
        have hstep5 : M < (4 * k - 1) * ((p - 1) / d) := Nat.lt_of_mul_lt_mul_right hstep4
        exact lt_of_lt_of_le hstep5 (Nat.mul_le_mul_left (4 * k - 1) hH_card)
      have hH_le_sub : (4 * k - 1) * H.card ≤ (4 * k - 1 + 1) * H.card - H.card := by
        have h1 : (4 * k - 1 + 1) * H.card = (4 * k - 1) * H.card + H.card := by ring
        omega
      split_ifs at hlast <;> omega
    -- Extract the solution for (n : ZMod M) ∈ A (4 * k - 1)
    have hn_mem : (n : ZMod M) ∈ A (4 * k - 1) := by rw [hA_full]; exact Finset.mem_univ _
    obtain ⟨x, hx0, hsum⟩ := hA_rep (4 * k - 1) (n : ZMod M) hn_mem
    have h4k : 4 * k - 1 + 1 = 4 * k := by omega
    refine ⟨fun i => x ⟨i.val, by omega⟩, ?_, ?_⟩
    · simpa using hx0
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hsum_eq : (∑ i : Fin (4 * k), ((x ⟨i.val, by omega⟩ : ZMod M) ^ k)) =
          ∑ i : Fin (4 * k - 1 + 1), ((x i : ZMod M) ^ k) := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hsum_eq, hsum]

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
