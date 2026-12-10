import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Sieve
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.Vaughan
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.MainTerm
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Prop83Main

/-!
Deduction of Theorem 1.6 under Theorem 1.20(iii) (`k > 6 + 4*(D + gamma)`) from:
- GRH (`KcThm16.GRHHyp`),
- Proposition 10.3(ii) (`Prop103iiStmt`),
- Proposition 8.3 (`TypeI.prop83_typeI_log`),
- Vaughan's identity (`Inputs.vaughan_tenth`),
- Upper-bound sieves (`Sieve.varsigma_primes_le`, `Sieve.prime_pair_interval_sieve`),
- Main term evaluation (`Inputs.lem105_main_term`).

Follows Karalis-Cleveland Zenodo v4, Section 10.3 (Prop 10.4(ii), Cor 10.6(ii)),
Section 10.4, and Section 17.4 Part (iii).
-/

namespace KcThm16

open Finset Filter Topology ArithmeticFunction KcThm16.MinRed KcThm16.TypeI
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

open Classical

/-- Proposition 10.3(ii) sharp bilinear interface (discharged by `BilinearSharp.prop103_ii_of_34`). -/
def Prop103iiStmt : Prop :=
  GRHHyp → GoldbachQuasiRh.q7f (1 / 2 : ℝ) →
  ∀ (θ₂ ζ ϱ ι δ C E γ₀ : ℝ),
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 0 < E + 4 * C - 2 * ζ → 1 ≤ γ₀ →
  ∀ k : ℕ, 1 ≤ k →
    2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ) →
    (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) →
  ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      ∀ (lam : ℕ → ℝ), Family N k lam B₀' θ₂ →
      ∀ (M₁ M₂ : ℕ), Ranges103 N δ γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
      ∀ (β : ℕ → ℂ),
        (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)) →
        (∀ n, ‖β n‖ ≤ L ^ C) →
      ∀ (u₁ u₂ : ℕ), 1 ≤ u₁ → u₁ ≤ u₂ → u₂ < N →
      ∀ (c : ℕ → ℂ), (∀ q, ‖c q‖ ≤ 1) →
        let α₀ : ℕ → ℂ := fun m =>
          if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
            ((μ m : ℤ) : ℂ)
          else 0
        let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
        ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            if u₁ ≤ m * n ∧ m * n ≤ u₂ then
              α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ))
            else 0‖ ≤
          K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
            (varsigma N c + L ^ (-1 : ℝ)) * Real.log L

/-! ### GRH bridges: `RHHyp`, `q7f (1/2)`, and PNT on intervals -/

/-- `GRHHyp` implies `RHHyp` (zero-free half-plane `Re s > 1/2` for `riemannZeta`). -/
theorem rh_of_grh (hGRH : GRHHyp) : RHHyp := by
  intro s hs_re hs1 hzero
  by_cases hge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hge1 hzero
  · push Not at hge1
    have hL0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
      haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
      rw [DirichletCharacter.LFunction_modOne_eq]
      exact hzero
    have hhalf := hGRH 1 (1 : DirichletCharacter ℂ 1) s (by linarith) hge1 hL0
    linarith

/-- `GRHHyp` implies `GoldbachQuasiRh.q7f (1/2)`. -/
theorem q7f_of_grh (hGRH : GRHHyp) : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := by
  intro Q _ χ s _ hs0 hs1 hz
  exact (hGRH Q χ s hs0 hs1 hz).le

/-- Interval Chebyshev theta estimate from `GrhProgressionError` at modulus `1`:
    `|sum_{q prime, u1 <= N - a*q <= u2} log q - (u2 - u1) / a| <= C * sqrt(N/a) * (log(2N))^2 + 6 * log N`. -/
theorem theta_interval_grh (hGRH : GRHHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N a u₁ u₂ : ℕ), 3 ≤ N → 1 ≤ a → 1 ≤ u₁ → u₁ ≤ u₂ → u₂ < N →
      let Ia := (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)
      |∑ q ∈ Ia.filter Nat.Prime, Real.log (q : ℝ) - ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| ≤
        C * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 + 6 * Real.log (N : ℝ) := by
  obtain ⟨C₀, hC₀, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨2 * C₀ + 4, by linarith, ?_⟩
  intro N a u₁ u₂ hN ha hu₁ hu12 hu₂
  dsimp only
  set q₁ := (N - u₂ + a - 1) / a
  set q₂ := (N - u₁) / a
  have hIa_eq : (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂) =
      Finset.Icc q₁ q₂ := Ia_eq_Icc ha hu₁ hu₂
  rw [hIa_eq]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_ge1 : 1 ≤ Real.log (N : ℝ) := (one_lt_log_of_three_le hN).le
  -- Bound |(q2 + 1 - q1) - (u2 - u1)/a| <= 2
  have hq₂_nat : q₂ * a ≤ N - u₁ := Nat.div_mul_le_self (N - u₁) a
  have hq₂_le : (q₂ : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos]
    have h : q₂ * a ≤ N := hq₂_nat.trans (Nat.sub_le N u₁)
    exact_mod_cast h
  have hq₂_bounds : ((N - u₁ : ℕ) : ℝ) / (a : ℝ) - 1 < (q₂ : ℝ) ∧
      (q₂ : ℝ) ≤ ((N - u₁ : ℕ) : ℝ) / (a : ℝ) := by
    constructor
    · have hlt : N - u₁ < a * (q₂ + 1) := Nat.lt_mul_div_succ (N - u₁) ha
      have h1 : ((N - u₁ : ℕ) : ℝ) < (a : ℝ) * ((q₂ : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ ha_pos]
      linarith
    · rw [le_div_iff₀ ha_pos]; exact_mod_cast hq₂_nat
  have hq₁_bounds : ((N - u₂ : ℕ) : ℝ) / (a : ℝ) ≤ (q₁ : ℝ) ∧
      (q₁ : ℝ) < ((N - u₂ : ℕ) : ℝ) / (a : ℝ) + 1 := by
    constructor
    · rw [div_le_iff₀ ha_pos]
      have h1 : N - u₂ ≤ q₁ * a := by
        have hlt : N - u₂ + a - 1 < a * (q₁ + 1) := Nat.lt_mul_div_succ (N - u₂ + a - 1) ha
        rw [Nat.mul_add, Nat.mul_one] at hlt
        rw [Nat.mul_comm]
        omega
      exact_mod_cast h1
    · have h1 : q₁ * a ≤ N - u₂ + a - 1 := Nat.div_mul_le_self (N - u₂ + a - 1) a
      have h1' : q₁ * a + 1 ≤ N - u₂ + a := by omega
      have h1r : (q₁ : ℝ) * (a : ℝ) + 1 ≤ ((N - u₂ : ℕ) : ℝ) + (a : ℝ) := by exact_mod_cast h1'
      have h2 : (q₁ : ℝ) - 1 < ((N - u₂ : ℕ) : ℝ) / (a : ℝ) := by
        rw [lt_div_iff₀ ha_pos]; linarith
      linarith
  have hlen_diff : |((q₂ : ℝ) - (q₁ : ℝ)) - ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| ≤ 2 := by
    have hsub : ((N - u₁ : ℕ) : ℝ) - ((N - u₂ : ℕ) : ℝ) = ((u₂ - u₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hu12]; ring
    rw [abs_le]
    have hdiv_sub : ((N - u₁ : ℕ) : ℝ) / (a : ℝ) - ((N - u₂ : ℕ) : ℝ) / (a : ℝ) =
        ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ) := by rw [← sub_div, hsub]
    constructor <;> linarith [hq₂_bounds.1, hq₂_bounds.2, hq₁_bounds.1, hq₁_bounds.2]
  by_cases hq12 : q₁ ≤ q₂
  swap
  · have hemp : Finset.Icc q₁ q₂ = ∅ := by
      ext q; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ha_pos.le)]
    have hdiff : ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ) ≤ 2 := by
      have h1 : (q₂ : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : q₂ < q₁)
      have := (abs_le.mp hlen_diff).1
      linarith
    have hnn : 0 ≤ (2 * C₀ + 4) * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by positivity
    linarith
  by_cases hq₂2 : 2 ≤ q₂
  swap
  · have hq₂_le1 : q₂ ≤ 1 := by omega
    have hzero : ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hpr := (Finset.mem_filter.mp hq).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      have := hpr.two_le; omega
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ha_pos.le)]
    have hdiff : ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ) ≤ 3 := by
      have h1 : (q₂ : ℝ) ≤ 1 := by exact_mod_cast hq₂_le1
      have h2 : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
      have := (abs_le.mp hlen_diff).1
      linarith
    have hnn : 0 ≤ (2 * C₀ + 4) * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by positivity
    linarith
  -- Main case: q1 <= q2 and 2 <= q2
  have hpp := vonMangoldt_sub_primes_Icc_le q₁ q₂ (fun _ => (1 : ℝ)) 1 (fun _ => ⟨zero_le_one, le_rfl⟩) hq₂2
  simp only [mul_one] at hpp
  have hpsi_X : ∀ X : ℕ, X ≤ q₂ →
      |∑ q ∈ Finset.range (X + 1), Λ q - (X : ℝ)| ≤
        C₀ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 + 1 := by
    intro X hX
    by_cases hX2 : 2 ≤ X
    · have hp := hprog 1 0 X one_pos (Nat.coprime_one_right 0) hX2
      have hfilt : (Finset.range (X + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (X + 1) :=
        Finset.filter_true_of_mem (fun k _ => by omega)
      rw [hfilt, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hp
      have hX_le : (X : ℝ) ≤ (N : ℝ) / (a : ℝ) :=
        (show (X : ℝ) ≤ (q₂ : ℝ) by exact_mod_cast hX).trans hq₂_le
      have hX_le_N : (X : ℝ) ≤ (N : ℝ) := hX_le.trans (div_le_self hN_pos.le (by exact_mod_cast ha))
      have hlog : Real.log (2 * (X : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * X)) (by linarith)
      have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
      have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt ((N : ℝ) / (a : ℝ)) := Real.sqrt_le_sqrt hX_le
      calc _ ≤ C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := hp
        _ ≤ C₀ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by gcongr
        _ ≤ _ := by linarith
    · have hX1 : X ≤ 1 := by omega
      have h0 : ∑ q ∈ Finset.range (X + 1), Λ q = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have : q ≤ 1 := by have := Finset.mem_range.mp hq; omega
        interval_cases q <;> simp
      rw [h0, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg X)]
      have h1 : (X : ℝ) ≤ 1 := by exact_mod_cast hX1
      have hnn : 0 ≤ C₀ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by positivity
      linarith
  have hq₁_pos : 1 ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (by rw [hIa_eq]; exact Finset.mem_Icc.mpr ⟨le_rfl, hq12⟩ : q₁ ∈ (Finset.Icc 1 N).filter _)).1).1
  have hIcc_split : ∑ q ∈ Finset.Icc q₁ q₂, Λ q =
      ∑ q ∈ Finset.range (q₂ + 1), Λ q - ∑ q ∈ Finset.range ((q₁ - 1) + 1), Λ q := by
    have heq : Finset.Icc q₁ q₂ = Finset.range (q₂ + 1) \ Finset.range ((q₁ - 1) + 1) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
    rw [heq, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))]
  have hpsi_diff : |∑ q ∈ Finset.Icc q₁ q₂, Λ q - ((q₂ : ℝ) - (q₁ : ℝ) + 1)| ≤
      2 * C₀ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 + 2 := by
    rw [hIcc_split]
    have h1 := hpsi_X q₂ le_rfl
    have h2 := hpsi_X (q₁ - 1) (by omega)
    have hq1_cast : ((q₁ - 1 : ℕ) : ℝ) = (q₁ : ℝ) - 1 := by rw [Nat.cast_sub hq₁_pos, Nat.cast_one]
    rw [hq1_cast] at h2
    have hrew : (∑ q ∈ Finset.range (q₂ + 1), Λ q - ∑ q ∈ Finset.range (q₁ - 1 + 1), Λ q) -
          ((q₂ : ℝ) - (q₁ : ℝ) + 1) =
        (∑ q ∈ Finset.range (q₂ + 1), Λ q - (q₂ : ℝ)) -
        (∑ q ∈ Finset.range (q₁ - 1 + 1), Λ q - ((q₁ : ℝ) - 1)) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  have hpp' : |∑ q ∈ Finset.Icc q₁ q₂, Λ q - ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ)| ≤
      2 * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by
    have hq2N : (q₂ : ℝ) ≤ (N : ℝ) := hq₂_le.trans (div_le_self hN_pos.le (by exact_mod_cast ha))
    have hlog : Real.log (q₂ : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < q₂)) (by linarith)
    have hlog_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
    have hsq : Real.sqrt (q₂ : ℝ) ≤ Real.sqrt ((N : ℝ) / (a : ℝ)) := Real.sqrt_le_sqrt hq₂_le
    calc _ ≤ 2 * Real.sqrt (q₂ : ℝ) * (Real.log (q₂ : ℝ)) ^ 2 := hpp
      _ ≤ 2 * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by gcongr
  have htri : |∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) - ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| ≤
      |∑ q ∈ Finset.Icc q₁ q₂, Λ q - ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ)| +
      |∑ q ∈ Finset.Icc q₁ q₂, Λ q - ((q₂ : ℝ) - (q₁ : ℝ) + 1)| +
      |((q₂ : ℝ) - (q₁ : ℝ)) - ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| + 1 := by
    set A1 := ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ)
    set A2 := ∑ q ∈ Finset.Icc q₁ q₂, Λ q
    set D1 := (q₂ : ℝ) - (q₁ : ℝ)
    set D2 := ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)
    have heq : A1 - D2 = -(A2 - A1) + (A2 - (D1 + 1)) + (D1 - D2) + 1 := by ring
    rw [heq]
    calc _ ≤ |-(A2 - A1) + (A2 - (D1 + 1)) + (D1 - D2)| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ |-(A2 - A1) + (A2 - (D1 + 1))| + |D1 - D2| + 1 := by rw [abs_one]; linarith [abs_add_le (-(A2 - A1) + (A2 - (D1 + 1))) (D1 - D2)]
      _ ≤ |A2 - A1| + |A2 - (D1 + 1)| + |D1 - D2| + 1 := by linarith [abs_add_le (-(A2 - A1)) (A2 - (D1 + 1)), abs_neg (A2 - A1)]
  have hnn_sq : 0 ≤ Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by positivity
  linarith [hL_ge1, hnn_sq, htri, hpp', hpsi_diff, hlen_diff]

/-! ### Elementary bounds for `cor106_ii` -/

/-- Normalized logarithmic prime weight `c_log(q) = (log q / log N) * 1_{q prime, q <= N}`. -/
def cLog (N q : ℕ) : ℂ :=
  if q.Prime ∧ q ≤ N then ((Real.log (q : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) else 0

lemma cLog_norm_le_one {N : ℕ} (hN : 3 ≤ N) (q : ℕ) : ‖cLog N q‖ ≤ 1 := by
  unfold cLog
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h.1.one_le
    have hq_leN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
    have hlog_le : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast h.1.pos) hq_leN
    rw [abs_of_nonneg (div_nonneg hlog_nn hL_pos.le), div_le_one hL_pos]
    exact hlog_le
  · rw [norm_zero]; norm_num

lemma cLog_eq_zero_of_not_prime (N q : ℕ) (hq : ¬ q.Prime) : cLog N q = 0 := by
  unfold cLog; simp [hq]

lemma Gext_cLog_eq_Flog {N k u₁ u₂ v : ℕ} {lam : ℕ → ℝ}
    (hN : 3 ≤ N) (hu₁ : 1 ≤ u₁) (hu₂ : u₂ < N) (hv1 : u₁ ≤ v) (hv2 : v ≤ u₂) :
    ((Real.log (N : ℝ) : ℝ) : ℂ) * Gext N k lam (cLog N) ((N : ℤ) - (v : ℤ)) =
      (((Vmass N k lam)⁻¹ * ∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam), Fa N a u₁ u₂ v : ℝ) : ℂ) := by
  have hv_lt : v < N := lt_of_le_of_lt hv2 hu₂
  have hpos : (0 : ℤ) < (N : ℤ) - (v : ℤ) := by omega
  have htoNat : ((N : ℤ) - (v : ℤ)).toNat = N - v := by omega
  have hL_ne : ((Real.log (N : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  unfold Gext
  rw [ite_eq_left hpos, htoNat, one_div]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  have hfilt : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ N - v) =
      ((Finset.Icc 1 N).filter (InA N k lam)).filter (fun a => a ∣ N - v) := by
    ext a; simp only [Finset.mem_filter]; tauto
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  unfold Fa cLog
  by_cases hdvd : a ∣ N - v
  · by_cases hpr : ((N - v) / a).Prime
    · have hqN : (N - v) / a ≤ N := (Nat.div_le_self (N - v) a).trans (Nat.sub_le N v)
      rw [ite_eq_left hdvd, ite_eq_left ⟨hpr, hqN⟩,
        ite_eq_left ⟨hv1, hv2, hv_lt, hdvd, hpr⟩]
      rw [Complex.ofReal_div]
      field_simp [hL_ne]
    · rw [ite_eq_left hdvd, ite_eq_right (fun h => hpr h.1),
        ite_eq_right (fun h => hpr h.2.2.2.2), mul_zero, Complex.ofReal_zero]
  · rw [ite_eq_right hdvd,
      ite_eq_right (fun h => hdvd h.2.2.2.1), Complex.ofReal_zero]

/-- Elementary divisor bound `v.divisors.card ≤ 2 * √v`. -/
lemma divisors_card_le_two_sqrt (g : ℕ) : (g.divisors.card : ℝ) ≤ 2 * Real.sqrt g := by
  classical
  let small := g.divisors.filter (fun d => d * d ≤ g)
  have cover : g.divisors ⊆ small ∪ small.image (fun d => g / d) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have gne : g ≠ 0 := Nat.ne_zero_of_mem_divisors hd
    by_cases hsmall : d * d ≤ g
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hsmall⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨g / d, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdg, gne⟩
      · have hprod : d * (g / d) = g := Nat.mul_div_cancel' hdg
        have hlt : g / d < d := by
          by_contra hcon
          have : d * d ≤ d * (g / d) := Nat.mul_le_mul_left d (not_lt.mp hcon)
          omega
        calc g / d * (g / d) ≤ d * (g / d) := Nat.mul_le_mul_right _ hlt.le
          _ = g := hprod
      · exact Nat.div_div_self hdg gne
  have smallCard : small.card ≤ Nat.sqrt g := by
    have sub : small ⊆ Icc 1 (Nat.sqrt g) := by
      intro d hd
      obtain ⟨hdiv, hsq⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, Nat.le_sqrt.mpr hsq⟩
    simpa using card_le_card sub
  have total : g.divisors.card ≤ 2 * Nat.sqrt g := by
    calc g.divisors.card ≤ (small ∪ small.image (fun d => g / d)).card := card_le_card cover
      _ ≤ small.card + (small.image (fun d => g / d)).card := card_union_le _ _
      _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
      _ ≤ 2 * Nat.sqrt g := by omega
  calc (g.divisors.card : ℝ) ≤ ((2 * Nat.sqrt g : ℕ) : ℝ) := by exact_mod_cast total
    _ = 2 * (Nat.sqrt g : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt g := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

/-- Prime-factor count bound `N.primeFactors.card ≤ 2 * Real.log N` for `N ≥ 3`. -/
lemma primeFactors_card_le_two_log {N : ℕ} (hN : 3 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  exact KcThm16.MinRed.primeFactors_card_le_two_log (by omega)

/-- Crude upper bound `Sval N ≤ 4 * N^(1/4)` and `Sa N a ≤ 4 * 2^k * N^(1/4)` for odd `a`
    with `k` prime factors. -/
lemma Sval_le_four_rpow {N : ℕ} (hN : 1 ≤ N) :
    KcThm16.Sval N ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold KcThm16.Sval
  have hC2_le1 : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
    apply tprod_le_of_prod_le' le_rfl
    intro s
    apply Finset.prod_le_one₀
    · intro p _
      split_ifs with h
      · have hp : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        have hd : 1 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        exact sub_nonneg.mpr (div_le_one_of_le₀ hd (sq_nonneg _))
      · exact zero_le_one
    · intro p _
      split_ifs
      · exact sub_le_self _ (by positivity)
      · exact le_rfl
  have hC2_nn : 0 ≤ (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    apply tprod_nonneg; intro p; split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    · norm_num
  have hNprod : (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpt : ∀ p ∈ N.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
          (if p = 3 then (2 : ℝ) else 1) * (p : ℝ) ^ ((1 : ℝ) / 4) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by exact_mod_cast hpr.one_le) (by norm_num)
      by_cases hp3 : p = 3
      · subst hp3; simp only [show (2 : ℕ) < 3 by omega, ite_true]; norm_num; linarith
      · rw [ite_eq_right hp3, one_mul]
        by_cases hp2 : 2 < p
        · rw [ite_eq_left hp2]
          have hp5 : 5 ≤ p := by
            have := hpr.two_le
            have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
            omega
          have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hrat : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 4 / 3 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hpow4 : (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 4 ≤ (p : ℝ) := by
            calc (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
                  pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hrat 4
              _ ≤ 5 := by norm_num
              _ ≤ (p : ℝ) := hp5r
          have h4 := Real.rpow_le_rpow (by positivity) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by linarith) (by linarith)),
            show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h4
        · rw [ite_eq_right hp2]; exact hp1
    have hprod_le : (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
        (∏ p ∈ N.primeFactors, if p = 3 then (2 : ℝ) else 1) *
          (∏ p ∈ N.primeFactors, (p : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun p _ => by
        split_ifs with h
        · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          exact div_nonneg (by linarith) (by linarith)
        · norm_num) hpt
    have h3_le : (∏ p ∈ N.primeFactors, if p = 3 then (2 : ℝ) else 1) ≤ 2 := by
      rw [Finset.prod_ite_eq' N.primeFactors 3 (fun _ => (2 : ℝ))]
      split_ifs <;> norm_num
    have hpr_le : (∏ p ∈ N.primeFactors, (p : ℝ) ^ ((1 : ℝ) / 4)) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow (s : Finset ℕ) :
          (∏ p ∈ s, (p : ℝ) ^ ((1 : ℝ) / 4)) = ((∏ p ∈ s, p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
      rw [hpow]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)) (by norm_num)
    exact hprod_le.trans (mul_le_mul h3_le hpr_le (by positivity) (by norm_num))
  have hNprod_nn : 0 ≤ (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) :=
    Finset.prod_nonneg fun p _ => by
      split_ifs with h
      · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
      · norm_num
  nlinarith

lemma Sa_le_bound {N a k : ℕ} (hN : 1 ≤ N) (hEven : Even N)
    (hcop : Nat.Coprime a N) (hcard : a.primeFactors.card = k) :
    KcThm16.Sa N a ≤ 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold KcThm16.Sa
  have hS := Sval_le_four_rpow hN
  have hS_nn : 0 ≤ KcThm16.Sval N := by
    unfold KcThm16.Sval
    refine mul_nonneg (mul_nonneg (by norm_num) (tprod_nonneg fun p => ?_)) (Finset.prod_nonneg fun p _ => ?_)
    · split_ifs with h
      · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      · norm_num
    · split_ifs with h
      · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
      · norm_num
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
  have ha_prod : (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (2 : ℝ) ^ k := by
    have hpt : ∀ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        have h2a := Nat.dvd_of_mem_primeFactors hp
        have := Nat.dvd_gcd h2a h2N
        rw [hcop.gcd_eq_one] at this; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      rw [div_le_iff₀ (by linarith)]; linarith
    calc (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hne2 : p ≠ 2 := by
              intro h2; subst h2
              have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
              rw [hcop.gcd_eq_one] at this; omega
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
            exact div_nonneg (by linarith) (by linarith)) hpt
      _ = (2 : ℝ) ^ k := by rw [Finset.prod_const, hcard]
  have ha_nn : 0 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
        rw [hcop.gcd_eq_one] at this; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      exact div_nonneg (by linarith) (by linarith)
  calc KcThm16.Sval N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) * (2 : ℝ) ^ k := mul_le_mul hS ha_prod ha_nn (by positivity)
    _ = 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) := by ring

/-- Positive lower bound `1 / 2 ≤ KcThm16.Sval N` for every `N`. -/
lemma Sval_ge_half (N : ℕ) : (1 / 2 : ℝ) ≤ KcThm16.Sval N := by
  classical
  let f (p : ℕ) : ℝ :=
    if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hpart (n : ℕ) :
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) ≤ ∏ p ∈ Finset.range (n + 3), f p := by
    induction n with
    | zero =>
      norm_num [f, Finset.prod_range_succ]
    | succ n ih =>
      rw [show n.succ + 3 = (n + 3) + 1 by omega, Finset.prod_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hf : 1 - 1 / ((n : ℝ) + 2) ^ 2 ≤ f (n + 3) := by
        dsimp only [f]
        split_ifs
        · push_cast
          ring_nf <;> exact le_rfl
        · exact sub_le_self _ (by positivity)
      have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) ^ 2 := by
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
      calc
        ((n.succ : ℝ) + 2) / (2 * ((n.succ : ℝ) + 1)) =
            (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 2) ^ 2) := by
              push_cast
              rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
              field_simp [h1.ne', h2.ne'] <;> ring
        _ ≤ _ := mul_le_mul ih hf hnn (le_trans (by positivity) ih)
  have hC : (1 / 2 : ℝ) ≤ ∏' p : ℕ, f p := by
    by_cases hm : Multipliable f
    · apply ge_of_tendsto' (hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 3))
      intro n
      apply le_trans _ (hpart n)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · rw [tprod_eq_one_of_not_multipliable hm]
      norm_num
  have hN : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hp : (2 : ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith)).mpr (by linarith)
    · exact le_rfl
  change _ ≤ (2 * ∏' p : ℕ, f p) * _
  have h2 : (1 : ℝ) ≤ 2 * ∏' p : ℕ, f p := by linarith
  exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) (one_le_mul_of_one_le_of_one_le h2 hN)

/-! ### Dyadic partition and Proposition 10.4(ii) / Corollary 10.6(ii) -/

/-- Exact dyadic cover of `Icc (U + 1) N` by disjoint intervals `Ioc (U * 2^j) (2 * (U * 2^j))`
    for `j ∈ Finset.range (Nat.log 2 N + 1)`. -/
lemma dyadic_partition_sum {α : Type*} [AddCommMonoid α] {U N : ℕ} (hU : 1 ≤ U) (f : ℕ → α)
    (hf0 : ∀ d, N < d → f d = 0) :
    ∑ d ∈ Finset.Icc (U + 1) N, f d =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1), ∑ d ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)), f d := by
  classical
  let J := Nat.log 2 N + 1
  have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_Ioc] at hd1 hd2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 * (U * 2 ^ j₁) ≤ U * 2 ^ j₂ := by nlinarith
      omega
    · have hpow : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
      have : 2 * (U * 2 ^ j₂) ≤ U * 2 ^ j₁ := by nlinarith
      omega
  rw [← Finset.sum_biUnion hdisj]
  have hsub : Finset.Icc (U + 1) N ⊆
      (Finset.range J).biUnion (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hq_pos : 1 ≤ (d - 1) / U := Nat.div_pos (by omega) hU
    let j := Nat.log 2 ((d - 1) / U)
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : (d - 1) / U ≤ N := (Nat.div_le_self (d - 1) U).trans (by omega)
      have hlog_le : j ≤ Nat.log 2 N := Nat.log_mono_right hle
      omega
    · rw [Finset.mem_Ioc]
      have hlo : 2 ^ j ≤ (d - 1) / U := Nat.pow_log_le_self 2 (by omega)
      have hhi : (d - 1) / U < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((d - 1) / U)
      have h1 : U * 2 ^ j ≤ d - 1 := by
        calc U * 2 ^ j ≤ U * ((d - 1) / U) := Nat.mul_le_mul_left U hlo
          _ ≤ d - 1 := Nat.mul_div_le (d - 1) U
      have h2 : d - 1 < U * 2 ^ (j + 1) := by
        have := (Nat.div_lt_iff_lt_mul hU).mp hhi
        rw [mul_comm] at this; exact this
      have hpow2 : U * 2 ^ (j + 1) = 2 * (U * 2 ^ j) := by rw [pow_succ]; ring
      omega
  refine Finset.sum_subset hsub ?_
  intro d hd hnot
  obtain ⟨j, _, hdj⟩ := Finset.mem_biUnion.mp hd
  have hd_gt : U < d := by
    have h1 : U ≤ U * 2 ^ j := Nat.le_mul_of_pos_right U (pow_pos (by norm_num) j)
    have h2 := (Finset.mem_Ioc.mp hdj).1
    omega
  have hd_gtN : N < d := by
    by_contra hle
    exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact hf0 d hd_gtN

/-- Count of active dyadic boxes `(j, s)` with `u₁ ≤ 4 * (U * 2^j) * (U * 2^s)` and
    `(U * 2^j) * (U * 2^s) < N` is at most `4 * (γ₀ + 3) * L * log L`. -/
lemma active_dyadic_boxes_card_le {N U u₁ : ℕ} {γ₀ : ℝ}
    (hN : 3 ≤ N) (hU : 1 ≤ U) (hγ₀ : 1 ≤ γ₀)
    (hL_ge : Real.exp 2 ≤ Real.log (N : ℝ))
    (hu₁ : Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ≤ (u₁ : ℝ)) :
    let J := Nat.log 2 N + 1
    let active := (Finset.range J ×ˢ Finset.range J).filter
      (fun js => u₁ ≤ 4 * (U * 2 ^ js.1) * (U * 2 ^ js.2) ∧ (U * 2 ^ js.1) * (U * 2 ^ js.2) < N)
    (active.card : ℝ) ≤ 4 * (γ₀ + 3) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
  dsimp only
  set L := Real.log (N : ℝ)
  set J := Nat.log 2 N + 1
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL_ge
  have hL_ge4 : 4 ≤ L := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  have hlogL_ge2 : 2 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 2) hL_ge
    rwa [Real.log_exp] at this
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp hsq
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have hJ_le : (J : ℝ) ≤ 2 * L := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h1 : (Nat.log 2 N : ℝ) ≤ 2 * L - 1 := by
      -- Wait: log N / log 2 <= 1.45 * L <= 2 * L - 1 since L >= 4!
      have hlog2_tight : (2 / 3 : ℝ) ≤ Real.log 2 := by
        have h2 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
          have hcube : Real.exp (2 / 3 : ℝ) ^ 3 ≤ 2 ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
            have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [he2]
            calc Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
              _ ≤ 8 := by norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hcube
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      nlinarith
    push_cast [J]; linarith
  -- For each fixed j, bound the number of active s
  have hslice : ∀ j ∈ Finset.range J,
      (((Finset.range J).filter (fun s =>
        u₁ ≤ 4 * (U * 2 ^ j) * (U * 2 ^ s) ∧ (U * 2 ^ j) * (U * 2 ^ s) < N)).card : ℝ) ≤
        2 * (γ₀ + 3) * Real.log L := by
    intro j _
    set S := (Finset.range J).filter (fun s =>
      u₁ ≤ 4 * (U * 2 ^ j) * (U * 2 ^ s) ∧ (U * 2 ^ j) * (U * 2 ^ s) < N)
    by_cases hS : S.Nonempty
    · let s₁ := S.min' hS
      let s₂ := S.max' hS
      have hs₁ := Finset.mem_filter.mp (S.min'_mem hS)
      have hs₂ := Finset.mem_filter.mp (S.max'_mem hS)
      have hs12 : s₁ ≤ s₂ := S.min'_le s₂ (S.max'_mem hS)
      have hcard_le : S.card ≤ s₂ - s₁ + 1 := by
        have hsub : S ⊆ Finset.Icc s₁ s₂ := fun s hs =>
          Finset.mem_Icc.mpr ⟨S.min'_le s hs, S.le_max' s hs⟩
        calc S.card ≤ (Finset.Icc s₁ s₂).card := Finset.card_le_card hsub
          _ = s₂ - s₁ + 1 := by rw [Nat.card_Icc]; omega
      have hpow_diff : (2 : ℝ) ^ (s₂ - s₁) ≤ 4 * L ^ γ₀ := by
        have h1 : L ^ (-γ₀) * (N : ℝ) ≤ 4 * ((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₁ : ℕ) : ℝ) := by
          have := hs₁.2.1
          have hr : (u₁ : ℝ) ≤ 4 * ((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₁ : ℕ) : ℝ) := by exact_mod_cast this
          exact hu₁.trans hr
        have h2 : ((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₂ : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast hs₂.2.2.le
        have hsplit : ((U * 2 ^ s₂ : ℕ) : ℝ) = ((U * 2 ^ s₁ : ℕ) : ℝ) * (2 : ℝ) ^ (s₂ - s₁) := by
          push_cast
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hs12]
        rw [hsplit] at h2
        have hposA : (0 : ℝ) < ((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₁ : ℕ) : ℝ) := by positivity
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hLg_pos : 0 < L ^ γ₀ := Real.rpow_pos_of_pos hL_pos γ₀
        have hprod1 : (N : ℝ) ≤ 4 * L ^ γ₀ * (((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₁ : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h1 hLg_pos.le
          rw [← mul_assoc, ← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero, one_mul] at this
          linarith
        have hprod2 : (((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₁ : ℕ) : ℝ)) * (2 : ℝ) ^ (s₂ - s₁) ≤
            (((U * 2 ^ j : ℕ) : ℝ) * ((U * 2 ^ s₁ : ℕ) : ℝ)) * (4 * L ^ γ₀) := by linarith
        exact le_of_mul_le_mul_left hprod2 hposA
      have hlog_diff : ((s₂ - s₁ : ℕ) : ℝ) * Real.log 2 ≤ Real.log 4 + γ₀ * Real.log L := by
        have h := Real.log_le_log (by positivity) hpow_diff
        rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL_pos γ₀).ne',
          Real.log_rpow hL_pos] at h
        exact h
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        have := Real.log_le_log (by norm_num) h4
        rwa [Real.log_exp] at this
      have hcard_r : (S.card : ℝ) ≤ ((s₂ - s₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Sum slice bounds over j in range J
  have hcard_eq : (((Finset.range J ×ˢ Finset.range J).filter
      (fun js => u₁ ≤ 4 * (U * 2 ^ js.1) * (U * 2 ^ js.2) ∧ (U * 2 ^ js.1) * (U * 2 ^ js.2) < N)).card : ℝ) =
      ∑ j ∈ Finset.range J, (((Finset.range J).filter (fun s =>
        u₁ ≤ 4 * (U * 2 ^ j) * (U * 2 ^ s) ∧ (U * 2 ^ j) * (U * 2 ^ s) < N)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hcard_eq]
  calc ∑ j ∈ Finset.range J, (((Finset.range J).filter (fun s =>
          u₁ ≤ 4 * (U * 2 ^ j) * (U * 2 ^ s) ∧ (U * 2 ^ j) * (U * 2 ^ s) < N)).card : ℝ)
      ≤ ∑ _j ∈ Finset.range J, (2 * (γ₀ + 3) * Real.log L) := Finset.sum_le_sum hslice
    _ = (J : ℝ) * (2 * (γ₀ + 3) * Real.log L) := by simp
    _ ≤ (2 * L) * (2 * (γ₀ + 3) * Real.log L) := mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 4 * (γ₀ + 3) * L * Real.log L := by ring

/-- Non-coprime Type II residual bound: if `p ∣ N` divides `d * r` and `a ∈ Fam` has
    `a ∣ N - d*r` with `(N - d*r)/a` prime, then `(N - d*r)/a = p` so `d*r = N - a*p`. -/
lemma noncoprime_typeII_bound {N k u₁ u₂ U₁ : ℕ} {lam : ℕ → ℝ} {z : ℝ}
    (hN : 3 ≤ N) (hU₁ : 1 ≤ U₁) (hu₁ : 1 ≤ u₁) (hu₂ : u₂ < N)
    (hV_pos : 0 < Vmass N k lam)
    (hFam_cop : ∀ a ∈ (Finset.Icc 1 N).filter (InA N k lam), Nat.Coprime a N) :
    let Fam := (Finset.Icc 1 N).filter (InA N k lam)
    let Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
    let ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
    let cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
      ((Λ ℓ : ℝ) : ℂ)
    let F : ℕ → ℂ := fun v => if u₁ ≤ v ∧ v ≤ u₂ then Gext N k lam (cLog N) ((N : ℤ) - (v : ℤ)) else 0
    ‖∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
      (Vmass N k lam)⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  dsimp only
  set Fam := (Finset.Icc 1 N).filter (InA N k lam)
  set Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
  set ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
  set cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
    ((Λ ℓ : ℝ) : ℂ)
  set F : ℕ → ℂ := fun v => if u₁ ≤ v ∧ v ≤ u₂ then Gext N k lam (cLog N) ((N : ℤ) - (v : ℤ)) else 0
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  -- Pointwise norm bounds on ν, Rz, cV
  have hRz_le : ∀ n, ‖Rz n‖ ≤ 1 := fun n => by dsimp only [Rz]; split_ifs <;> simp
  have hν_le : ∀ n, ‖ν n‖ ≤ 1 := fun n => by
    dsimp only [ν]
    rw [norm_mul]
    have hmu : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    calc ‖((μ n : ℤ) : ℂ)‖ * ‖Rz n‖ ≤ 1 * 1 := mul_le_mul hmu (hRz_le n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcV_le : ∀ r ∈ Finset.Icc 1 N, ‖cV r‖ ≤ Real.log (N : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrN : r ≤ N := (Finset.mem_Icc.mp hr).2
    dsimp only [cV]
    calc ‖∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ((Λ ℓ : ℝ) : ℂ)‖
        ≤ ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ‖((Λ ℓ : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ r.divisors, Λ ℓ := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)).trans_eq ?_
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrN)
  -- Pointwise bound on non-coprime terms by indicator of d * r = N - a * p
  have hterm : ∀ d ∈ Finset.Icc (U₁ + 1) N, ∀ r ∈ Finset.Icc (U₁ + 1) N,
      ‖if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
        (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
          ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
            if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
    intro d hd r hr
    by_cases hnc : ¬ (Nat.Coprime d N ∧ Nat.Coprime r N)
    · rw [if_pos hnc]
      have hnc_mul : ¬ Nat.Coprime (d * r) N := fun hc =>
        hnc ⟨Nat.Coprime.coprime_mul_right hc, Nat.Coprime.coprime_mul_left hc⟩
      have hr1N : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
      have hcoef : ‖ν d * cV r * Rz r‖ ≤ Real.log (N : ℝ) := by
        rw [norm_mul, norm_mul]
        calc ‖ν d‖ * ‖cV r‖ * ‖Rz r‖
            ≤ 1 * Real.log (N : ℝ) * 1 :=
              mul_le_mul (mul_le_mul (hν_le d) (hcV_le r hr1N) (norm_nonneg _) zero_le_one)
                (hRz_le r) (norm_nonneg _) (by rw [one_mul]; exact hL_pos.le)
          _ = Real.log (N : ℝ) := by ring
      rw [norm_mul]
      have hF_le : ‖F (d * r)‖ ≤ (Vmass N k lam)⁻¹ *
          ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
            if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
        dsimp only [F]
        split_ifs with hrange
        · have hv_lt : d * r < N := lt_of_le_of_lt hrange.2 hu₂
          have hpos : (0 : ℤ) < (N : ℤ) - ((d * r : ℕ) : ℤ) := by omega
          have htoNat : ((N : ℤ) - ((d * r : ℕ) : ℤ)).toNat = N - d * r := by omega
          unfold Gext
          rw [ite_eq_left hpos, htoNat, one_div, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hV_pos]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
          have hfilt : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ N - d * r) =
              Fam.filter (fun a => a ∣ N - d * r) := by
            ext a; simp only [Fam, Finset.mem_filter]; tauto
          rw [hfilt, Finset.sum_filter]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          split_ifs with hdvd
          · by_cases hqpr : ((N - d * r) / a).Prime
            · have hcnorm : ‖cLog N ((N - d * r) / a)‖ ≤ 1 := cLog_norm_le_one hN _
              -- Find prime p dividing gcd(d*r, N)
              have hgcd_gt1 : Nat.gcd (d * r) N ≠ 1 := hnc_mul
              obtain ⟨p, hp_pr, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hgcd_gt1
              have hp_dr : p ∣ d * r := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
              have hp_N : p ∣ N := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
              have hp_sub : p ∣ N - d * r := Nat.dvd_sub hp_N hp_dr
              have hprod_eq : a * ((N - d * r) / a) = N - d * r := Nat.mul_div_cancel' hdvd
              rw [← hprod_eq] at hp_sub
              have hp_not_a : ¬ p ∣ a := by
                intro hpa
                have := Nat.dvd_gcd hpa hp_N
                rw [(hFam_cop a ha).gcd_eq_one] at this
                exact hp_pr.not_dvd_one this
              have hp_dvd_q : p ∣ (N - d * r) / a :=
                (hp_pr.dvd_mul.mp hp_sub).resolve_left hp_not_a
              have hp_eq_q : p = (N - d * r) / a :=
                (Nat.prime_dvd_prime_iff_eq hp_pr hqpr).mp hp_dvd_q
              have hdr_eq : d * r = N - a * p ∧ a * p < N := by
                rw [hp_eq_q, hprod_eq]
                have h1 : 1 ≤ d * r := le_trans hu₁ hrange.1
                omega
              have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_N, by omega⟩
              have h1_le : (1 : ℝ) ≤ ∑ q ∈ N.primeFactors,
                  if d * r = N - a * q ∧ a * q < N then (1 : ℝ) else 0 := by
                calc (1 : ℝ) = (if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) :=
                      (ite_eq_left hdr_eq).symm
                  _ ≤ _ := Finset.single_le_sum (f := fun q => if d * r = N - a * q ∧ a * q < N then (1 : ℝ) else 0)
                      (fun q _ => by split_ifs <;> norm_num) hp_mem
              exact hcnorm.trans h1_le
            · rw [cLog_eq_zero_of_not_prime N _ hqpr, norm_zero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · rw [norm_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · rw [norm_zero]
          refine mul_nonneg (inv_nonneg.mpr hV_pos.le)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      calc ‖ν d * cV r * Rz r‖ * ‖F (d * r)‖
          ≤ Real.log (N : ℝ) * ((Vmass N k lam)⁻¹ *
              ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
                if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) :=
            mul_le_mul hcoef hF_le (norm_nonneg _) hL_pos.le
        _ = (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
              ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
                if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by ring
    · rw [if_neg hnc, norm_zero]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hV_pos.le) hL_pos.le)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  -- Sum hterm over d, r and exchange sums with a, p
  have hsum_le : ‖∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
      (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
        ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
          ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
    calc _ ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
              ‖if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => norm_sum_le _ _)
      _ ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
              ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
                if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => hterm d hd r hr
      _ = (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
            ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
              ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
                if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            calc _ = ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
                    ∑ r ∈ Finset.Icc (U₁ + 1) N,
                      (if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = _ := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  -- Bound the inner count of (d, r) with d * r = v by v.divisors.card ≤ 2 * √N
  have hinner_le : ∀ a ∈ Fam, ∀ p ∈ N.primeFactors,
      (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) ≤ 2 * Real.sqrt (N : ℝ) := by
    intro a _ p _
    by_cases hap : a * p < N
    · set v := N - a * p
      have hv_pos : 0 < v := by omega
      have hv_le : v ≤ N := Nat.sub_le N (a * p)
      have hcnt : (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if d * r = v ∧ a * p < N then (1 : ℝ) else 0) ≤ (v.divisors.card : ℝ) := by
        have hstep : ∀ d ∈ Finset.Icc (U₁ + 1) N,
            (∑ r ∈ Finset.Icc (U₁ + 1) N, if d * r = v ∧ a * p < N then (1 : ℝ) else 0) ≤
              if d ∈ v.divisors then (1 : ℝ) else 0 := by
          intro d hd
          have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
          by_cases hdvd : d ∣ v
          · have hmem : d ∈ v.divisors := Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
            rw [ite_eq_left hmem]
            have hle1 : (∑ r ∈ Finset.Icc (U₁ + 1) N, if d * r = v ∧ a * p < N then (1 : ℝ) else 0) ≤
                ∑ r ∈ Finset.Icc (U₁ + 1) N, if r = v / d then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun r _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2; rw [← h1.1, Nat.mul_div_cancel_left r hd_pos]
              · norm_num
              · exact le_rfl
            refine hle1.trans ?_
            rw [Finset.sum_ite_eq']
            split_ifs <;> norm_num
          · rw [ite_eq_right (fun hm => hdvd (Nat.mem_divisors.mp hm).1)]
            refine le_of_eq (Finset.sum_eq_zero fun r _ => ?_)
            rw [ite_eq_right (fun h => hdvd ⟨r, h.1.symm⟩)]
        calc _ ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, if d ∈ v.divisors then (1 : ℝ) else 0 :=
              Finset.sum_le_sum hstep
          _ ≤ ∑ d ∈ v.divisors, (1 : ℝ) := by
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).2)
                (fun _ _ _ => zero_le_one)
          _ = (v.divisors.card : ℝ) := by simp
      calc _ ≤ (v.divisors.card : ℝ) := hcnt
        _ ≤ 2 * Real.sqrt (v : ℝ) := divisors_card_le_two_sqrt v
        _ ≤ 2 * Real.sqrt (N : ℝ) := by gcongr
    · have h0 : (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
          if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        rw [ite_eq_right (fun h => hap h.2)]
      rw [h0]; positivity
  calc _ ≤ (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
            ∑ a ∈ Fam, ∑ p ∈ N.primeFactors,
              ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
                if d * r = N - a * p ∧ a * p < N then (1 : ℝ) else 0 := hsum_le
    _ ≤ (Vmass N k lam)⁻¹ * Real.log (N : ℝ) *
          ∑ _a ∈ Fam, ∑ _p ∈ N.primeFactors, (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun p hp => hinner_le a ha p hp)
            (by positivity)
    _ = (Vmass N k lam)⁻¹ * Real.log (N : ℝ) * ((Fam.card : ℝ) * ((N.primeFactors.card : ℝ) * (2 * Real.sqrt (N : ℝ)))) := by
          simp [nsmul_eq_mul]
    _ ≤ (Vmass N k lam)⁻¹ * Real.log (N : ℝ) * ((Fam.card : ℝ) * ((2 * Real.log (N : ℝ)) * (2 * Real.sqrt (N : ℝ)))) := by
          have hpf := primeFactors_card_le_two_log hN
          gcongr
    _ = (Vmass N k lam)⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring

set_option maxHeartbeats 2400000 in
/-- Corollary 10.6(ii): Weighted prime-pair sum on an interior integer interval `[u₁, u₂]`
    evaluated via Vaughan's identity (`U₀ = V₀ = N^(1/10)`), Proposition 8.3 (Type I),
    GRH Chebyshev theta on intervals, and Proposition 10.3(ii) (Type II on `O(L log L)` dyadic boxes). -/
theorem cor106_ii (hGRH : GRHHyp) (hP103 : Prop103iiStmt)
    {θ₂ ζ ϱ ι C E γ₀ : ℝ} {k : ℕ}
    (hθ₂0 : 0 < θ₂) (hθ₂half : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι0 : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hC0 : 0 < C) (hE0 : 0 < E) (hECζ : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k)
    (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        ∀ (lam : ℕ → ℝ), Family N k lam B₀' θ₂ →
        ∀ (u₁ u₂ : ℕ), L ^ (-γ₀) * (N : ℝ) ≤ (u₁ : ℝ) → u₁ ≤ u₂ → (u₂ : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) →
          let Fam := (Finset.Icc 1 N).filter (InA N k lam)
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          |(Vmass N k lam)⁻¹ * ∑ a ∈ Fam,
              ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
                Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) -
            (Vmass N k lam)⁻¹ * (∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)| ≤
            K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
  have hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := q7f_of_grh hGRH
  have hRH : RHHyp := rh_of_grh hGRH
  set A : ℝ := E / 2 + C + 10
  have hA : 0 < A := by positivity
  obtain ⟨B₀', K₁, hB₀', hK₁, N₁, h103⟩ := hP103 hGRH hQ7f θ₂ ζ ϱ ι (1 / 11 : ℝ) C E γ₀
    hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 (by norm_num) (by norm_num) hC0 hE0 hECζ hγ₀ k hk hk1 hk2
  obtain ⟨N₂, hP83⟩ := TypeI.prop83_typeI_log hGRH hQ7f hk hB₀' hθ₂0 hθ₂half hθζ hζ1
    (by linarith : 0 < γ₀) hA
  obtain ⟨C_θ, hC_θ, hθ⟩ := theta_interval_grh hGRH
  obtain ⟨N₃, _, hvarsig⟩ := Sieve.varsigma_primes_le hRH
  -- Eventually large N conditions
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_base : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₂) (max N₃ 1024) ≤ N ∧ Real.exp 20 ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop _).and (hL_tend.eventually_ge_atTop (Real.exp 20))
  have hev_u1 : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ∧
      2 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ∧
      (N : ℝ) ^ ((1 : ℝ) / 10) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      Real.exp (Real.log (N : ℝ) ^ ζ) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
    have hpow1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 110)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 110)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 2] with N hN h2
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      calc (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 11)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 110) * (N : ℝ) ^ ((1 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hNpos]; norm_num
    have hlog_pow : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) ^ γ₀ < (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
        Real.log (N : ℝ) ^ ζ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      have h1 := ((isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (by norm_num : (0 : ℝ) < 1 / 4))
      have h2 := ((tendsto_rpow_atTop (sub_pos.mpr hζ1)).comp hL_tend).eventually (eventually_ge_atTop (4 : ℝ))
      filter_upwards [eventually_ge_atTop 4,
        tendsto_natCast_atTop_atTop.eventually h1, h2] with N hN h1' h2'
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h1'
      have h2'' : Real.log (N : ℝ) ^ ζ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hLpos.le ζ)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      exact ⟨by linarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)], h2''⟩
    filter_upwards [eventually_ge_atTop 1024, hpow1, hlog_pow] with N hN hp1 ⟨hlg, hlz⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hN11_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 11) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hfl_ge : (N : ℝ) ^ ((1 : ℝ) / 10) - 1 < (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 10))]
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by linarith
    have h2 : 2 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ := by
      refine Nat.le_floor ?_
      calc (2 : ℝ) = (2 : ℝ) * 1 := by ring
        _ ≤ (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 11) := by linarith
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := hp1
    have hLg_pos : 0 < Real.log (N : ℝ) ^ γ₀ := Real.rpow_pos_of_pos hLpos γ₀
    have hN_half_lt : (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
      rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, lt_div_iff₀ hLg_pos]
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
      nlinarith
    have hN10_lt : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hexp_le : Real.exp (Real.log (N : ℝ) ^ ζ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hN14_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  have hev_err : ∀ᶠ N : ℕ in atTop,
      ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
        (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
    have h1 := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually
      (eventually_ge_atTop (24 : ℝ))
    have h2 := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1 / 8)).bound
      (show (0 : ℝ) < 1 / (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) by positivity)
    filter_upwards [eventually_ge_atTop 4, h1, tendsto_natCast_atTop_atTop.eventually h2] with N hN h1' h2'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1'' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hLpos.le θ₂)
      dsimp only [Function.comp] at hmul
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h2'
    have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hLA : ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.log (N : ℝ) ^ (A + 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have hpos : (0 : ℝ) < ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h2' hpos.le
      calc _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * (1 / (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * (N : ℝ) ^ ((1 : ℝ) / 8)) := this
        _ = (N : ℝ) ^ ((1 : ℝ) / 8) := by field_simp [hpos.ne']
    have hLA_pos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ hLA_pos]
    have hL4 : Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A = Real.log (N : ℝ) ^ (A + 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1; push_cast; ring
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    calc ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A
        = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * (Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A)) *
            (N : ℝ) ^ ((3 : ℝ) / 4) := by ring
      _ = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.log (N : ℝ) ^ (A + 4)) *
            (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hL4]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 4) := by gcongr
      _ = (N : ℝ) := hNpow
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_base.and (hev_u1.and hev_err))
  refine ⟨B₀', 12 * (γ₀ + 3) * K₁ + 4, hB₀', by positivity, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hL20⟩, ⟨⟨hU11, hU2, hV0_lt, hz_lt, hu1_ge1⟩, herr_abs⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set U₁ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNmax
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNmax
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hN1024 : 1024 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL_ge4 : 4 ≤ L := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h20 : Real.exp 2 ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hL_ge_e2 : Real.exp 2 ≤ L := le_trans (Real.exp_le_exp.mpr (by norm_num)) hL20
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  intro lam hF u₁ u₂ hu₁_lo hu12 hu₂_hi
  set Fam := (Finset.Icc 1 N).filter (InA N k lam)
  set V := Vmass N k lam
  set Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
  have hu₁ : 1 ≤ u₁ := by exact_mod_cast (hu1_ge1.trans hu₁_lo)
  have hu₂ : u₂ < N := by
    have hsub : (1 - L ^ (-γ₀)) * (N : ℝ) < (N : ℝ) := by
      have : 0 < L ^ (-γ₀) * (N : ℝ) := by positivity
      linarith
    exact_mod_cast lt_of_le_of_lt hu₂_hi hsub
  obtain ⟨ha_props, hcard_Fam, hsum_inv, hV_lo, _⟩ :=
    family_basic_bounds hk hB₀' hθ₂0 hθ₂half (by omega) hL20 hF
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hV_inv_le : V⁻¹ ≤ (30 : ℝ) ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = ((30 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo
    exact inv_le_of_inv_le₀ (by positivity) hV_lo
  have hΛ_ge3 : (3 : ℝ) ≤ Λsum / Real.log 2 + 3 := by
    have hlam_nn : ∀ i : Fin k, 0 ≤ lam ((i : ℕ) + 1) := fun i => by
      have h1 := lam_one_pos hF (by linarith) (by omega : 3 ≤ N)
      have h2 := lam_one_le hF (by linarith) (by omega : 3 ≤ N) ((i : ℕ) + 1) (by omega) (by omega)
      linarith
    have hsum_nn : 0 ≤ Λsum := Finset.sum_nonneg fun i _ => hlam_nn i
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Λsum / Real.log 2 := div_nonneg hsum_nn hlog2_pos.le
    linarith
  have hLA_le_main : (N : ℝ) * L ^ (-A) ≤
      (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
    have hexp_le : L ^ (-A) ≤ L ^ (5 / 2 - C - E / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [A]; linarith)
    have hlogsq : (1 : ℝ) ≤ (Real.log L) ^ 2 := one_le_pow₀ hlogL_ge1
    have h1 : (N : ℝ) * L ^ (-A) ≤ (N : ℝ) * L ^ (5 / 2 - C - E / 2) :=
      mul_le_mul_of_nonneg_left hexp_le hNpos.le
    have hX_nn : 0 ≤ (N : ℝ) * L ^ (5 / 2 - C - E / 2) :=
      mul_nonneg hNpos.le (Real.rpow_nonneg hLpos.le _)
    have h2 : (1 : ℝ) * ((N : ℝ) * L ^ (5 / 2 - C - E / 2)) * 1 ≤
        (Λsum / Real.log 2 + 3) * ((N : ℝ) * L ^ (5 / 2 - C - E / 2)) * (Real.log L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hΛ_ge3]) hX_nn) hlogsq zero_le_one
        (mul_nonneg (by linarith only [hΛ_ge3]) hX_nn)
    linarith only [h1, h2]
  -- Define F and Flog, and apply Vaughan's identity at U₀ = V₀ = N^(1/10)
  let F : ℕ → ℂ := fun v => if u₁ ≤ v ∧ v ≤ u₂ then Gext N k lam (cLog N) ((N : ℤ) - (v : ℤ)) else 0
  let Flog : ℕ → ℝ := fun v => V⁻¹ * ∑ a ∈ Fam, Fa N a u₁ u₂ v
  have hF_supp : ∀ v : ℕ, F v ≠ 0 → (N : ℝ) ^ ((1 : ℝ) / 10) < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ) := by
    intro v hv
    by_cases hr : u₁ ≤ v ∧ v ≤ u₂
    · have hv1 : (u₁ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hr.1
      have hv2 : (v : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast hr.2
      exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hV0_lt hu₁_lo) hv1, hv2.trans (by exact_mod_cast hu₂.le)⟩
    · exact absurd (ite_eq_right hr) hv
  have hvaugh := KcThm16.Inputs.vaughan_tenth ζ (lt_trans hθ₂0 hθζ) hζ1 N (by omega) hEven F hF_supp
  dsimp only at hvaugh
  -- Relate (L : ℂ) * F v to (Flog v : ℂ) for ALL v
  have hLF : ∀ v : ℕ, ((L : ℝ) : ℂ) * F v = (Flog v : ℂ) := by
    intro v
    dsimp only [F, Flog]
    by_cases hr : u₁ ≤ v ∧ v ≤ u₂
    · rw [ite_eq_left hr]
      exact Gext_cLog_eq_Flog (by omega) hu₁ hu₂ hr.1 hr.2
    · rw [ite_eq_right hr, mul_zero]
      have h0 : ∑ a ∈ Fam, Fa N a u₁ u₂ v = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        unfold Fa; rw [ite_eq_right (fun h => hr ⟨h.1, h.2.1⟩)]
      rw [h0, mul_zero, Complex.ofReal_zero]
  set Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
  set ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
  set cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
    ((Λ ℓ : ℝ) : ℂ)
  have hRz_cast : ∀ n : ℕ, Rz n = ((RzR z n : ℝ) : ℂ) := fun n => by
    dsimp only [Rz]; unfold RzR; split_ifs <;> simp
  -- Multiply Vaughan identity by (L : ℂ) and separate real LHS, Type I, and complex Type II
  set LHS_R := ∑ v ∈ Finset.Icc 1 N, Λ v * RzR z v * Flog v
  set T1_R := ∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
      ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Flog (d * g)
  set T2_R := ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
      ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Flog (d * ℓ * g)
  set T3_C := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
      ν d * cV r * Rz r * F (d * r)
  have hvaugh_mul : ((LHS_R - (T1_R - T2_R) : ℝ) : ℂ) = ((L : ℝ) : ℂ) * T3_C := by
    have hmul := congrArg (fun x : ℂ => ((L : ℝ) : ℂ) * x) hvaugh
    have hLHS_eq : ((L : ℝ) : ℂ) * (∑ v ∈ Finset.Icc 1 N, ((Λ v : ℝ) : ℂ) * Rz v * F v) = (LHS_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show ((L : ℝ) : ℂ) * (((Λ v : ℝ) : ℂ) * Rz v * F v) =
          ((Λ v : ℝ) : ℂ) * Rz v * (((L : ℝ) : ℂ) * F v) by ring, hLF v, hRz_cast v]
      push_cast; ring
    have hT1_eq : ((L : ℝ) : ℂ) * (∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
        ν d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) = (T1_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [ν]
      rw [show ((L : ℝ) : ℂ) * (((μ d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) =
          ((μ d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * (((L : ℝ) : ℂ) * F (d * g)) by ring,
        hLF (d * g), hRz_cast d, hRz_cast g]
      push_cast; ring
    have hT2_eq : ((L : ℝ) : ℂ) * (∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * F (d * ℓ * g)) = (T2_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show ((L : ℝ) : ℂ) * (((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * F (d * ℓ * g)) =
          ((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * (((L : ℝ) : ℂ) * F (d * ℓ * g)) by ring,
        hLF (d * ℓ * g), hRz_cast (d * ℓ), hRz_cast g]
      push_cast; ring
    rw [mul_add, mul_sub, hLHS_eq, hT1_eq, hT2_eq] at hmul
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination hmul
  have hLHS_sub_T12 : |LHS_R - (T1_R - T2_R)| = L * ‖T3_C‖ := by
    have h := congrArg norm hvaugh_mul
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hLpos] at h
    exact h
  -- Step 1: Bound L * ‖T3_C‖ by splitting coprime + noncoprime and dyadic boxes
  have hT3_bound : L * ‖T3_C‖ ≤
      12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 +
        (N : ℝ) * L ^ (-A) := by
    set T3_cop := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0
    set T3_nc := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0
    have hsplit_T3 : T3_C = T3_cop + T3_nc := by
      dsimp only [T3_C, T3_cop, T3_nc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hc : Nat.Coprime d N ∧ Nat.Coprime r N <;> simp [hc]
    have hnc_le : L * ‖T3_nc‖ ≤ (N : ℝ) * L ^ (-A) := by
      have hnc0 := noncoprime_typeII_bound (N := N) (k := k) (u₁ := u₁) (u₂ := u₂) (U₁ := U₁)
        (lam := lam) (z := z) (by omega) (by omega) hu₁ hu₂ hV_pos (fun a ha => (ha_props a ha).2.2.1)
      have h1 : L * ‖T3_nc‖ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := by
        calc L * ‖T3_nc‖ ≤ L * (V⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2)) :=
              mul_le_mul_of_nonneg_left hnc0 hLpos.le
          _ ≤ L * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 2)) := by gcongr
          _ = (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := by ring
      have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hL3_le : L ^ 3 ≤ L ^ 4 := by
        have : (1 : ℝ) ≤ L := by linarith
        exact pow_le_pow_right₀ this (by norm_num)
      have h2k_le : (30 : ℝ) ^ k * 4 ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hc : 4 ≤ (2 : ℝ) ^ k * (256 * (C_θ + 1)) :=
          (show (4 : ℝ) ≤ 1 * (256 * (C_θ + 1)) by linarith only [hC_θ]).trans
            (mul_le_mul_of_nonneg_right hpow (by positivity))
        linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (30 : ℝ) ^ k by positivity)]
      calc L * ‖T3_nc‖ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := h1
        _ = ((30 : ℝ) ^ k * 4) * Real.exp (3 * L ^ θ₂) * Real.sqrt (N : ℝ) * L ^ 3 := by ring
        _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 4 := by gcongr
        _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
    -- Dyadic decomposition of T3_cop
    set J := Nat.log 2 N + 1
    set active := (Finset.range J ×ˢ Finset.range J).filter
      (fun js => u₁ ≤ 4 * (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) ∧ (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) < N)
    have hcop_dyad : T3_cop = ∑ js ∈ active,
        ∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
          ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
      have hstep1 : T3_cop = ∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)),
          ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
        refine dyadic_partition_sum (by omega : 1 ≤ U₁) _ fun d hdN => ?_
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have hdr_gt : u₂ < d * r := by nlinarith
        have hF0 : F (d * r) = 0 := by dsimp only [F]; rw [ite_eq_right (fun h => by omega)]
        simp [hF0]
      have hstep2 : ∀ j ∈ Finset.range J, ∀ d ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)),
          (∑ r ∈ Finset.Icc (U₁ + 1) N,
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0) =
          ∑ s ∈ Finset.range J, ∑ r ∈ Finset.Ioc (U₁ * 2 ^ s) (2 * (U₁ * 2 ^ s)),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
        intro j _ d hd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        refine dyadic_partition_sum (by omega : 1 ≤ U₁) _ fun r hrN => ?_
        have hdr_gt : u₂ < d * r := by nlinarith
        have hF0 : F (d * r) = 0 := by dsimp only [F]; rw [ite_eq_right (fun h => by omega)]
        simp [hF0]
      rw [hstep1]
      have hstep3 : (∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)),
            ∑ r ∈ Finset.Icc (U₁ + 1) N,
              if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0) =
          ∑ js ∈ Finset.range J ×ˢ Finset.range J,
            ∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
              ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
                if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_congr rfl fun d hd => hstep2 j hj d hd, Finset.sum_comm]
      rw [hstep3]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun js _ hnot => ?_
      have hfail : ¬ (u₁ ≤ 4 * (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) ∧ (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) < N) := by
        intro h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      have hdI := Finset.mem_Ioc.mp hd
      have hrI := Finset.mem_Ioc.mp hr
      have hF0 : F (d * r) = 0 := by
        dsimp only [F]
        refine ite_eq_right fun h => hfail ⟨?_, ?_⟩
        · have : d * r ≤ (2 * (U₁ * 2 ^ js.1)) * (2 * (U₁ * 2 ^ js.2)) := Nat.mul_le_mul hdI.2 hrI.2
          linarith
        · have : (U₁ * 2 ^ js.1) * (U₁ * 2 ^ js.2) < d * r := Nat.mul_lt_mul'' hdI.1 hrI.1
          omega
      simp [hF0]
    -- Apply Prop103iiStmt on each active box
    have hbox_le : ∀ js ∈ active,
        L * ‖∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
          ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
          3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L := by
      intro js hjs
      have hact := (Finset.mem_filter.mp hjs).2
      set M₁ := U₁ * 2 ^ js.1
      set M₂ := U₁ * 2 ^ js.2
      have hM₁_ge : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (M₁ : ℝ) := by
        have h1 : U₁ ≤ M₁ := Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _)
        exact hU11.trans (by exact_mod_cast h1)
      have hM₂_ge : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (M₂ : ℝ) := by
        have h1 : U₁ ≤ M₂ := Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _)
        exact hU11.trans (by exact_mod_cast h1)
      have hM₁M₂_lo : (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
        have h1 : L ^ (-γ₀) * (N : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
          have hr : (u₁ : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
            have := hact.1; exact_mod_cast (by linarith : u₁ ≤ 4 * (M₁ * M₂))
          exact hu₁_lo.trans hr
        have h2 : L ^ (-γ₀ - 1) = L ^ (-γ₀) * L⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hLpos, Real.rpow_neg_one]
        have hinv : L⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hL_ge4
        rw [h2]
        calc (N : ℝ) * (L ^ (-γ₀) * L⁻¹) = (L ^ (-γ₀) * (N : ℝ)) * L⁻¹ := by ring
          _ ≤ (4 * ((M₁ : ℝ) * (M₂ : ℝ))) * (1 / 4) := mul_le_mul h1 hinv (by positivity) (by positivity)
          _ = (M₁ : ℝ) * (M₂ : ℝ) := by ring
      have hM₁M₂_hi : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hact.2.le
      have h2M₂_le_N : 2 * M₂ ≤ N := by
        have hM₁_ge2 : 2 ≤ M₁ := le_trans hU2 (Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
        have : 2 * M₂ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ hM₁_ge2
        omega
      have hrng : Ranges103 N (1 / 11 : ℝ) γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) :=
        ⟨hM₁_ge, hM₂_ge, hM₁M₂_lo, hM₁M₂_hi, le_rfl, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
      let β : ℕ → ℂ := fun n =>
        if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) then
          ((L ^ (C - 1) : ℝ) : ℂ) * cV n
        else 0
      have hβ_supp : ∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
        intro n hn; by_contra h; exact hn (ite_eq_right h)
      have hβ_norm : ∀ n, ‖β n‖ ≤ L ^ C := by
        intro n; dsimp only [β]
        split_ifs with h
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _)]
          have hn1 : 1 ≤ n := by omega
          have hnN : n ≤ N := h.2.1.trans h2M₂_le_N
          have hcVn : ‖cV n‖ ≤ L := by
            dsimp only [cV]
            calc ‖∑ ℓ ∈ n.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ((Λ ℓ : ℝ) : ℂ)‖
                ≤ ∑ ℓ ∈ n.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ‖((Λ ℓ : ℝ) : ℂ)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ ℓ ∈ n.divisors, Λ ℓ := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => norm_nonneg _)).trans_eq ?_
                  refine Finset.sum_congr rfl fun ℓ _ => ?_
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              _ = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_sum
              _ ≤ L := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
          calc L ^ (C - 1) * ‖cV n‖ ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcVn (by positivity)
            _ = L ^ C := by
                conv_lhs => arg 2; rw [← Real.rpow_one L]
                rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have h103_box := h103 N hN1 hEven lam hF M₁ M₂ hrng β hβ_supp hβ_norm u₁ u₂ hu₁ hu12 hu₂
        (cLog N) (cLog_norm_le_one (by omega))
      dsimp only at h103_box
      -- Relate the raw box sum to L^(1 - C) * (Prop103 box sum)
      have hscale : (∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
            if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0) =
          ((L ^ (1 - C) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            if u₁ ≤ m * n ∧ m * n ≤ u₂ then
              (if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
                ((μ m : ℤ) : ℂ) else 0) * β n * Gext N k lam (cLog N) ((N : ℤ) - (m : ℤ) * (n : ℤ))
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hdI := Finset.mem_Ioc.mp hd
        have hrI := Finset.mem_Ioc.mp hr
        have hLcancel : ((L ^ (1 - C) : ℝ) : ℂ) * ((L ^ (C - 1) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add hLpos, show (1 - C) + (C - 1) = 0 by ring,
            Real.rpow_zero, Complex.ofReal_one]
        dsimp only [ν, Rz, F, β]
        by_cases hrange : u₁ ≤ d * r ∧ d * r ≤ u₂
        · by_cases hcd : Nat.Coprime d N
          · by_cases hcr : Nat.Coprime r N
            · by_cases hzd : ∀ p ∈ d.primeFactors, z < (p : ℝ)
              · by_cases hzr : ∀ p ∈ r.primeFactors, z < (p : ℝ)
                · simp only [if_pos (And.intro hcd hcr), if_pos hzd, if_pos hzr, if_pos hrange,
                    if_pos (show M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧ ∀ p ∈ d.primeFactors, z < (p : ℝ)
                      from ⟨hdI.1, hdI.2, hcd, hzd⟩),
                    if_pos (show M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧ ∀ p ∈ r.primeFactors, z < (p : ℝ)
                      from ⟨hrI.1, hrI.2, hcr, hzr⟩),
                    mul_one, Nat.cast_mul]
                  linear_combination (-(((μ d : ℤ) : ℂ) * cV r *
                    Gext N k lam (cLog N) ((N : ℤ) - (d : ℤ) * (r : ℤ)))) * hLcancel
                · simp only [if_pos (And.intro hcd hcr), if_pos hzd, if_neg hzr, if_pos hrange,
                    if_neg (show ¬ (M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧
                      ∀ p ∈ r.primeFactors, z < (p : ℝ)) from fun h => hzr h.2.2.2),
                    mul_zero, zero_mul, ite_self]
              · simp only [if_pos (And.intro hcd hcr), if_neg hzd, if_pos hrange,
                  if_neg (show ¬ (M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧
                    ∀ p ∈ d.primeFactors, z < (p : ℝ)) from fun h => hzd h.2.2.2),
                  mul_zero, zero_mul, ite_self]
            · simp only [if_neg (fun h : Nat.Coprime d N ∧ Nat.Coprime r N => hcr h.2), if_pos hrange,
                if_neg (show ¬ (M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧
                  ∀ p ∈ r.primeFactors, z < (p : ℝ)) from fun h => hcr h.2.2.1),
                mul_zero, zero_mul, ite_self]
          · simp only [if_neg (fun h : Nat.Coprime d N ∧ Nat.Coprime r N => hcd h.1), if_pos hrange,
              if_neg (show ¬ (M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧
                ∀ p ∈ d.primeFactors, z < (p : ℝ)) from fun h => hcd h.2.2.1),
              mul_zero, zero_mul, ite_self]
        · simp only [if_neg hrange, mul_zero, ite_self]
      have hvs := hvarsig N hN3 (cLog N) (cLog_norm_le_one (by omega)) (cLog_eq_zero_of_not_prime N)
      have hvs_add : varsigma N (cLog N) + L ^ (-1 : ℝ) ≤ 3 * L ^ (-(1 : ℝ) / 2) := by
        have h1 : L ^ (-1 : ℝ) ≤ L ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _)]
      have hLpow : L * L ^ (1 - C) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2) = L ^ (3 / 2 - C - E / 2) := by
        conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1; ring
      calc L * (L ^ (1 - C) * ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂), _‖)
          ≤ L * (L ^ (1 - C) * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (varsigma N (cLog N) + L ^ (-1 : ℝ)) * Real.log L)) := by gcongr
        _ ≤ L * (L ^ (1 - C) * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (3 * L ^ (-(1 : ℝ) / 2)) * Real.log L)) := by gcongr
        _ = 3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              (L * L ^ (1 - C) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2)) * Real.log L := by ring
        _ = 3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L := by
            rw [hLpow]
    have hcop_le : L * ‖T3_cop‖ ≤
        12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
      have hact_card := active_dyadic_boxes_card_le (N := N) (U := U₁) (u₁ := u₁) (γ₀ := γ₀)
        (by omega) (by omega) hγ₀ hL_ge_e2 hu₁_lo
      have hLpow : L * L ^ (3 / 2 - C - E / 2) = L ^ (5 / 2 - C - E / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hcop_dyad]
      calc L * ‖∑ js ∈ active, _‖
          ≤ L * ∑ js ∈ active, ‖∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
              ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
                if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hLpos.le
        _ = ∑ js ∈ active, L * ‖∑ d ∈ Finset.Ioc (U₁ * 2 ^ js.1) (2 * (U₁ * 2 ^ js.1)),
              ∑ r ∈ Finset.Ioc (U₁ * 2 ^ js.2) (2 * (U₁ * 2 ^ js.2)),
                if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0‖ :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _js ∈ active, (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L) :=
            Finset.sum_le_sum hbox_le
        _ = (active.card : ℝ) * (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L) := by
            simp
        _ ≤ (4 * (γ₀ + 3) * L * Real.log L) *
              (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (3 / 2 - C - E / 2) * Real.log L) :=
            mul_le_mul_of_nonneg_right hact_card (by positivity)
        _ = 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              (L * L ^ (3 / 2 - C - E / 2)) * (Real.log L) ^ 2 := by ring
        _ = 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
            rw [hLpow]
    calc L * ‖T3_C‖ = L * ‖T3_cop + T3_nc‖ := by rw [hsplit_T3]
      _ ≤ L * (‖T3_cop‖ + ‖T3_nc‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hLpos.le
      _ = L * ‖T3_cop‖ + L * ‖T3_nc‖ := by ring
      _ ≤ _ := add_le_add hcop_le hnc_le
  -- Step 2: Type I evaluation from prop83_typeI_log
  have hT12_eval : |(T1_R - T2_R) - V⁻¹ * ∑ a ∈ Fam, KcThm16.Sa N a *
        ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
          Real.log (q : ℝ)| ≤ (N : ℝ) * L ^ (-A) :=
    hP83 N hN2 hEven lam hF u₁ u₂ hu₁_lo hu12 hu₂_hi
  -- Step 3: Replace inner prime-log sum by (u₂ - u₁) / a via theta_interval_grh
  have htheta_err : |V⁻¹ * ∑ a ∈ Fam, KcThm16.Sa N a *
        (∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
          Real.log (q : ℝ)) -
      V⁻¹ * (∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)| ≤ (N : ℝ) * L ^ (-A) := by
    have hrew : V⁻¹ * ∑ a ∈ Fam, KcThm16.Sa N a *
          (∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
            Real.log (q : ℝ)) -
        V⁻¹ * (∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ) =
        V⁻¹ * ∑ a ∈ Fam, KcThm16.Sa N a *
          ((∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
            Real.log (q : ℝ)) - ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)) := by
      rw [mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have hSa_nn : ∀ a ∈ Fam, 0 ≤ KcThm16.Sa N a := fun a ha => by
      have ha_p := ha_props a ha
      have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
      unfold KcThm16.Sa
      refine mul_nonneg (by linarith [Sval_ge_half N]) (Finset.prod_nonneg fun p hp => ?_)
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
        rw [ha_p.2.2.1.gcd_eq_one] at this; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      exact div_nonneg (by linarith) (by linarith)
    have hterm_th : ∀ a ∈ Fam,
        |KcThm16.Sa N a * ((∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
            Real.log (q : ℝ)) - ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ))| ≤
          (4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) *
            ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2) := by
      intro a ha
      have ha_p := ha_props a ha
      have ha_card : a.primeFactors.card = k := (Finset.mem_filter.mp ha).2.2.1
      have hSa_le := Sa_le_bound (by omega : 1 ≤ N) hEven ha_p.2.2.1 ha_card
      have hth_a := hθ N a u₁ u₂ (by omega) ha_p.1 hu₁ hu12 hu₂
      have hsq_le : Real.sqrt ((N : ℝ) / (a : ℝ)) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (div_le_self hNpos.le (by exact_mod_cast ha_p.1))
      have hlogsq : (Real.log (2 * (N : ℝ))) ^ 2 ≤ 4 * L ^ 2 := by
        have hnn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
        nlinarith
      have hsq_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt zero_le_one hNpos.le]; exact_mod_cast (by omega : 1 ≤ N)
      have hth_bd : C_θ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 + 6 * L ≤
          (4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2 := by
        have h1 : C_θ * Real.sqrt ((N : ℝ) / (a : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 ≤
            4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 := by
          calc _ ≤ C_θ * Real.sqrt (N : ℝ) * (4 * L ^ 2) := by gcongr
            _ = 4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 := by ring
        have h2 : 6 * L ≤ 6 * Real.sqrt (N : ℝ) * L ^ 2 := by
          have : L ≤ Real.sqrt (N : ℝ) * L ^ 2 := by nlinarith
          linarith
        linarith
      rw [abs_mul, abs_of_nonneg (hSa_nn a ha)]
      exact mul_le_mul hSa_le (hth_a.trans hth_bd) (abs_nonneg _) (by positivity)
    have hN34 : (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hconst_le : (30 : ℝ) ^ k * (4 * (2 : ℝ) ^ k * (4 * C_θ + 6)) ≤
        ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
      have hc : 4 * (4 * C_θ + 6) ≤ 256 * (C_θ + 1) := by linarith only [hC_θ]
      linarith only [mul_le_mul_of_nonneg_left hc
        (show 0 ≤ (30 : ℝ) ^ k * (2 : ℝ) ^ k by positivity)]
    calc V⁻¹ * |∑ a ∈ Fam, _|
        ≤ V⁻¹ * ∑ a ∈ Fam, |KcThm16.Sa N a * _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hV_pos.le)
      _ ≤ (30 : ℝ) ^ k * ∑ _a ∈ Fam, ((4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) *
            ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2)) :=
          mul_le_mul hV_inv_le (Finset.sum_le_sum hterm_th)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = (30 : ℝ) ^ k * (Fam.card : ℝ) *
            ((4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) * ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2)) := by
          simp [nsmul_eq_mul]; ring
      _ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) *
            ((4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4)) * ((4 * C_θ + 6) * Real.sqrt (N : ℝ) * L ^ 2)) := by
          gcongr
      _ = ((30 : ℝ) ^ k * (4 * (2 : ℝ) ^ k * (4 * C_θ + 6))) * Real.exp (3 * L ^ θ₂) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ)) * L ^ 2 := by ring
      _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 4 := by
          rw [hN34]; gcongr
      _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
  -- Step 4: Compare LHS_R with the target prime sum S_prime
  set S_prime := V⁻¹ * ∑ a ∈ Fam,
      ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hS_prime_eq : S_prime = ∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Real.log (v : ℝ) * Flog v := by
    dsimp only [S_prime, Flog]
    rw [Finset.mul_sum]
    have hswap : (∑ a ∈ Fam, V⁻¹ * ∑ p ∈ (Finset.Icc u₁ u₂).filter
          (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) =
        ∑ a ∈ Fam, ∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Real.log (v : ℝ) * (V⁻¹ * Fa N a u₁ u₂ v) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      have hfilt : (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime) =
          ((Finset.Icc u₁ u₂).filter Nat.Prime).filter (fun p => a ∣ (N - p) ∧ ((N - p) / a).Prime) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvI := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
      have hv_lt : v < N := lt_of_le_of_lt hvI.2 hu₂
      unfold Fa
      by_cases hcond : a ∣ (N - v) ∧ ((N - v) / a).Prime
      · rw [ite_eq_left hcond, ite_eq_left ⟨hvI.1, hvI.2, hv_lt, hcond.1, hcond.2⟩]; ring
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.2.2.2.1, h.2.2.2.2⟩)]; ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hLHS_prime_err : |S_prime - LHS_R| ≤ (N : ℝ) * L ^ (-A) := by
    have hLHS_Icc : LHS_R = ∑ v ∈ Finset.Icc u₁ u₂, Λ v * RzR z v * Flog v := by
      dsimp only [LHS_R]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc hu₁ hu₂.le) fun v _ hnot => ?_
      have hnot_r : ¬ (u₁ ≤ v ∧ v ≤ u₂) := fun h => hnot (Finset.mem_Icc.mpr h)
      have hF0 : Flog v = 0 := by
        dsimp only [Flog]
        have : ∑ a ∈ Fam, Fa N a u₁ u₂ v = 0 := Finset.sum_eq_zero fun a _ => by
          unfold Fa; rw [ite_eq_right (fun h => hnot_r ⟨h.1, h.2.1⟩)]
        rw [this, mul_zero]
      rw [hF0, mul_zero]
    have hFlog_bounds : ∀ v, 0 ≤ Flog v ∧ Flog v ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L := by
      intro v; dsimp only [Flog]
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hV_pos.le) (Finset.sum_nonneg fun a _ => ?_)
        unfold Fa; split_ifs with h
        · exact Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le)
        · exact le_rfl
      · have hFa_le : ∀ a ∈ Fam, Fa N a u₁ u₂ v ≤ L := fun a ha => by
          unfold Fa; split_ifs with h
          · have hqN : (N - v) / a ≤ N := (Nat.div_le_self (N - v) a).trans (Nat.sub_le N v)
            exact Real.log_le_log (by exact_mod_cast h.2.2.2.2.pos) (by exact_mod_cast hqN)
          · exact hLpos.le
        calc V⁻¹ * ∑ a ∈ Fam, Fa N a u₁ u₂ v
            ≤ (30 : ℝ) ^ k * ∑ _a ∈ Fam, L :=
              mul_le_mul hV_inv_le (Finset.sum_le_sum hFa_le)
                (Finset.sum_nonneg fun a _ => by
                  unfold Fa; split_ifs with h
                  · exact Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le)
                  · exact le_rfl) (by positivity)
          _ = (30 : ℝ) ^ k * (Fam.card : ℝ) * L := by simp [nsmul_eq_mul]; ring
          _ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L := by gcongr
    have hsplit_prime : ∑ v ∈ Finset.Icc u₁ u₂, Λ v * RzR z v * Flog v =
        S_prime + ∑ v ∈ (Finset.Icc u₁ u₂).filter (fun v => ¬ v.Prime), Λ v * RzR z v * Flog v := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc u₁ u₂) Nat.Prime]
      congr 1
      rw [hS_prime_eq]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvI := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
      have hv_pr := (Finset.mem_filter.mp hv).2
      have hRz1 : RzR z v = 1 := by
        unfold RzR; refine ite_eq_left fun p hp => ?_
        rw [hv_pr.primeFactors, Finset.mem_singleton] at hp; subst hp
        exact lt_of_lt_of_le (lt_of_lt_of_le hz_lt hu₁_lo) (by exact_mod_cast hvI.1)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hv_pr, hRz1, mul_one]
    rw [hLHS_Icc, hsplit_prime, sub_add_cancel_left, abs_neg]
    have hnonpr_nn : 0 ≤ ∑ v ∈ (Finset.Icc u₁ u₂).filter (fun v => ¬ v.Prime), Λ v * RzR z v * Flog v :=
      Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (by unfold RzR; split_ifs <;> norm_num)) (hFlog_bounds v).1
    have hnonpr_le : ∑ v ∈ (Finset.Icc u₁ u₂).filter (fun v => ¬ v.Prime), Λ v * RzR z v * Flog v ≤
        ∑ v ∈ (Finset.Icc u₁ u₂).filter (fun v => ¬ v.Prime), Λ v * Flog v := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hRz_le1 : RzR z v ≤ 1 := by unfold RzR; split_ifs <;> norm_num
      have h1 : Λ v * RzR z v ≤ Λ v * 1 := mul_le_mul_of_nonneg_left hRz_le1 ArithmeticFunction.vonMangoldt_nonneg
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (hFlog_bounds v).1
    have hdiff_eq : ∑ v ∈ (Finset.Icc u₁ u₂).filter (fun v => ¬ v.Prime), Λ v * Flog v =
        (∑ v ∈ Finset.Icc u₁ u₂, Λ v * Flog v) -
          (∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Real.log (v : ℝ) * Flog v) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc u₁ u₂) Nat.Prime (fun v => Λ v * Flog v)).symm
      have h2 : ∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Λ v * Flog v =
          ∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Real.log (v : ℝ) * Flog v :=
        Finset.sum_congr rfl fun v hv => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hv).2]
      linarith
    have hu₂_ge2 : 2 ≤ u₂ := by
      have h1 : (2 : ℝ) < (u₁ : ℝ) := by
        have hN10_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) :=
          le_trans (by exact_mod_cast hU2) (Nat.floor_le (by positivity))
        linarith
      have : 2 < u₁ := by exact_mod_cast h1
      omega
    have hpp := vonMangoldt_sub_primes_Icc_le u₁ u₂ Flog ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L)
      hFlog_bounds hu₂_ge2
    have hu₂_leN : (u₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu₂.le
    have hlog_u₂ : Real.log (u₂ : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < u₂)) hu₂_leN
    have hlog_u₂_nn : 0 ≤ Real.log (u₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u₂))
    have hsq_u₂ : Real.sqrt (u₂ : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc Real.sqrt (u₂ : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hu₂_leN
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2k_le : 2 * (30 : ℝ) ^ k ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hc : 2 ≤ (2 : ℝ) ^ k * (256 * (C_θ + 1)) :=
        (show (2 : ℝ) ≤ 1 * (256 * (C_θ + 1)) by linarith only [hC_θ]).trans
          (mul_le_mul_of_nonneg_right hpow (by positivity))
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (30 : ℝ) ^ k by positivity)]
    rw [abs_of_nonneg hnonpr_nn]
    calc _ ≤ (∑ v ∈ Finset.Icc u₁ u₂, Λ v * Flog v) -
              (∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Real.log (v : ℝ) * Flog v) := by
            rw [← hdiff_eq]; exact hnonpr_le
      _ ≤ |∑ v ∈ Finset.Icc u₁ u₂, Λ v * Flog v -
            ∑ v ∈ (Finset.Icc u₁ u₂).filter Nat.Prime, Real.log (v : ℝ) * Flog v| := le_abs_self _
      _ ≤ 2 * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) * Real.sqrt (u₂ : ℝ) * (Real.log (u₂ : ℝ)) ^ 2 := hpp
      _ ≤ (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 3 := by
            have : (Real.log (u₂ : ℝ)) ^ 2 ≤ L ^ 2 := by nlinarith
            calc 2 * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) * Real.sqrt (u₂ : ℝ) * (Real.log (u₂ : ℝ)) ^ 2
                = (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * Real.sqrt (u₂ : ℝ) * (L * (Real.log (u₂ : ℝ)) ^ 2) := by ring
              _ ≤ (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * (L * L ^ 2) := by gcongr
              _ = (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 3 := by ring
      _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * Real.exp (3 * L ^ θ₂) * (N : ℝ) ^ ((3 : ℝ) / 4) * L ^ 4 := by gcongr
      _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
  -- Step 5: Final 4-way triangle inequality
  set MT := V⁻¹ * (∑ a ∈ Fam, KcThm16.Sa N a / (a : ℝ)) * ((u₂ - u₁ : ℕ) : ℝ)
  set I_q := V⁻¹ * ∑ a ∈ Fam, KcThm16.Sa N a *
      ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)).filter Nat.Prime,
        Real.log (q : ℝ)
  have htri : |S_prime - MT| ≤ |S_prime - LHS_R| + |LHS_R - (T1_R - T2_R)| + |(T1_R - T2_R) - I_q| + |I_q - MT| := by
    have heq : S_prime - MT = (S_prime - LHS_R) + (LHS_R - (T1_R - T2_R)) + ((T1_R - T2_R) - I_q) + (I_q - MT) := by ring
    rw [heq]
    calc _ ≤ |(S_prime - LHS_R) + (LHS_R - (T1_R - T2_R)) + ((T1_R - T2_R) - I_q)| + |I_q - MT| := abs_add_le _ _
      _ ≤ |(S_prime - LHS_R) + (LHS_R - (T1_R - T2_R))| + |(T1_R - T2_R) - I_q| + |I_q - MT| := by
          linarith [abs_add_le ((S_prime - LHS_R) + (LHS_R - (T1_R - T2_R))) ((T1_R - T2_R) - I_q)]
      _ ≤ |S_prime - LHS_R| + |LHS_R - (T1_R - T2_R)| + |(T1_R - T2_R) - I_q| + |I_q - MT| := by
          linarith [abs_add_le (S_prime - LHS_R) (LHS_R - (T1_R - T2_R))]
  rw [hLHS_sub_T12] at htri
  linarith [htri, hLHS_prime_err, hT3_bound, hT12_eval, htheta_err, hLA_le_main]

end

end KcThm16
