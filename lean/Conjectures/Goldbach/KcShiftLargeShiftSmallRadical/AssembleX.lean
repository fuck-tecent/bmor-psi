import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Defs
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Basic
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.TypeII.TypeIIX
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Lhs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Assemble

/-!
# Final assembly of Proposition 14.8 (size-x shifts)

Proves `lhsX_bound` uniformly for all `0 < |N| <= x / 1000`, and assembles the exact
frozen statement of `Conjectures.Goldbach.KcShiftLargeShiftSmallRadical` from:
- `KcShiftP71.vaughanRough` (`U₀ = x^(3/50)`, `V₀ = x^(2/5)`),
- `TypeIPartXStmt` (`T₁ - T₂ = V⁻¹ main148 + O(x L^(-A))`),
- `TypeIIPartXStmt` (`T₃ = O(Scl x L^(3/2 - C - E/2) log L)`).
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148

open KcShift148.TypeII KcShiftTII KcShiftP71

/-- Left-hand side of Proposition 14.8. -/
def lhs148 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ AsetX x N k lam, ∑ p ∈ rng x N, ∑ q ∈ rng x N,
    if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    then Real.log (p : ℝ) * W (q : ℝ) else 0

/-- Main term of Proposition 14.8. -/
def main148 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ AsetX x N k lam, Sa N a * ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-- Type I block interface matching `KcShift148.TypeI.typeIX_bound`. -/
def TypeIPartXStmt : Prop :=
  ∀ (θ₂ ζ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 1 ≤ k →
  ∀ (B₀ : ℝ), 2 ≤ B₀ → ∀ (A : ℝ), 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJX x N k lam W u v →
    |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ))
        (F148 x N k lam W u v) -
      T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ))
        (F148 x N k lam W u v) -
      (1 / VmassX x N k lam) * main148 x N k lam W u v| ≤
      C₀ * x * Real.log x ^ (-A)

lemma AsetX_empty_of_V_zero (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (hV : VmassX x N k lam = 0) :
    AsetX x N k lam = ∅ := by
  classical
  unfold VmassX at hV
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hV
  have hemp : markSetX x N k lam i = ∅ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hi
    apply Finset.eq_empty_of_forall_notMem
    intro ℓ hℓ
    have h1 := hi ℓ hℓ
    have hp : Nat.Prime ℓ := (mem_markSetX.mp hℓ).2.1
    have : (0 : ℝ) < 1 / (ℓ : ℝ) := by
      have : (0 : ℝ) < ℓ := by exact_mod_cast hp.pos
      positivity
    linarith
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  have h := ((Finset.mem_filter.mp ha).2).2.2 i
  rw [hemp] at h
  simp at h

lemma F148_supportX {x : ℝ} (hx : 1 ≤ x) {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hWJ : WJX x N k lam W u v) :
    ∀ n, F148 x N k lam W u v n ≠ 0 →
      x ^ (2 / 5 : ℝ) < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ Nat.floor x := by
  intro n hn
  unfold F148 at hn
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a := by
    by_contra h
    exact hq (if_neg h)
  obtain ⟨hu, _, hv⟩ := hWJ.2.2 a ha
  have hu4 : 4 * x ^ (3 / 4 : ℝ) ≤ u a := le_trans (le_max_left _ _) hu
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (2 / 5 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hpos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  refine ⟨by linarith [hc.2.2.1], ?_, Nat.le_floor (by linarith [hc.2.2.2])⟩
  have : (0 : ℝ) < n := by linarith [hc.2.2.1]
  exact_mod_cast this

lemma lhsX_bound (ζ : ℝ) (hζ1 : ζ < 1) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, (N.natAbs : ℝ) ≤ x →
    ∀ (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ), WJX x N k lam W u v →
      |VmassX x N k lam * (∑ n ∈ Finset.Icc 1 (Nat.floor x),
          ArithmeticFunction.vonMangoldt n * Rz (Real.exp (Real.log x ^ ζ)) n *
            F148 x N k lam W u v n) - lhs148 x N k lam W u v| ≤ x ^ (2 / 3 : ℝ) := by
  classical
  obtain ⟨Cτ, hCτ, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 24) (by norm_num)
  set M : ℝ := (4 / 3 : ℝ) ^ ((1 - ζ)⁻¹) with hM
  refine ⟨max (Real.exp M) (max 3 ((100 * Cτ + 1) ^ 24)),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro x hx N hxN k lam W u v hWJ
  obtain ⟨hWb, _, hJ⟩ := hWJ
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxM : Real.exp M ≤ x := le_trans (le_max_left _ _) hx
  have hxC : (100 * Cτ + 1) ^ 24 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hLM : M ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxM
  have hz := z_lt ζ hζ1 x (by linarith) hLM
  set z := Real.exp (Real.log x ^ ζ) with hzdef
  set A := AsetX x N k lam with hAdef
  have hA1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  set g : ℕ → ℝ := fun n => ∑ a ∈ A, ∑ q ∈ rng x N,
    (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0) with hgdef
  have hg : ∀ n : ℕ, 0 ≤ g n ∧ g n ≤ ((((n : ℤ) - N).natAbs.divisors.card : ℕ) : ℝ) := fun n =>
    sum_g_le A hA1 ((n : ℤ) - N) (fun a => u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) W hWb (rng x N)
  by_cases hV : VmassX x N k lam = 0
  · have hAe : A = ∅ := AsetX_empty_of_V_zero x N k lam hV
    have hl : lhs148 x N k lam W u v = 0 := by
      unfold lhs148; rw [← hAdef, hAe, Finset.sum_empty]
    rw [hV, hl]
    simp only [zero_mul, sub_self, abs_zero]
    exact Real.rpow_nonneg hx0.le _
  have hVF : VmassX x N k lam * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n *
      F148 x N k lam W u v n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n * g n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [F148, hgdef, ← hAdef]
    field_simp
  rw [hVF]
  have hprime : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * Rz z n * g n =
      lhs148 x N k lam W u v := by
    unfold lhs148
    rw [← hAdef]
    simp only [hgdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm (s := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) (t := rng x N),
      Finset.sum_comm (s := rng x N) (t := rng x N)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ rng x N := by
      intro n hn
      have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [rng, Finset.mem_range]
      have : ⌊x⌋₊ ≤ ⌊x + (N.natAbs : ℝ)⌋₊ := Nat.floor_le_floor (by
        have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _; linarith)
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnp : Nat.Prime n := (Finset.mem_filter.mp hn).2
      by_cases hc : (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      · have hRz : Rz z n = 1 := by
          unfold Rz
          rw [if_pos]
          right
          rw [Nat.Prime.minFac_eq hnp]
          have := le_trans (le_max_left _ _) (hJ a ha).1
          linarith [hc.2.2.1]
        rw [if_pos hc, if_pos ⟨hnp, hc.1, hc.2.2.1, hc.2.2.2, by linarith [hc.2.1]⟩, hRz,
          ArithmeticFunction.vonMangoldt_apply_prime hnp]
        ring
      · rw [if_neg hc, if_neg]
        · ring
        · rintro ⟨_, hq, h1, h2, h3⟩; exact hc ⟨hq, by linarith, h1, h2⟩
    · intro p _ hpn
      rw [if_neg]
      rintro ⟨hpp, _, _, h2, _⟩
      apply hpn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.one_lt.le, Nat.le_floor (le_trans h2 (hJ a ha).2.2)⟩, hpp⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime, hprime, add_sub_cancel_left]
  set D := ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
    ArithmeticFunction.vonMangoldt n * Rz z n * g n with hD
  have hτx : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, g n ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    refine le_trans (hg n).2 (le_trans (hτ _) ?_)
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn'.2) (Nat.floor_le hx0.le)
    have : (((n : ℤ) - N).natAbs : ℝ) = |(n : ℝ) - (N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
    rw [this]
    have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    calc |(n : ℝ) - (N : ℝ)| ≤ |(n : ℝ)| + |(N : ℝ)| := abs_sub _ _
      _ ≤ 2 * x := by rw [abs_of_nonneg (Nat.cast_nonneg n), hNabs]; linarith
  have hD0 : 0 ≤ D := by
    refine Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_) (hg n).1
    unfold Rz; split_ifs <;> norm_num
  have hDle : D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [← sum_nonprime_vonMangoldt, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hR : 0 ≤ Rz z n ∧ Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
    have hgn := hτx n (Finset.mem_filter.mp hn).1
    have hg0 := (hg n).1
    calc ArithmeticFunction.vonMangoldt n * Rz z n * g n ≤ ArithmeticFunction.vonMangoldt n * 1 * g n := by
          apply mul_le_mul_of_nonneg_right _ hg0
          exact mul_le_mul_of_nonneg_left hR.2 hΛ
      _ ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * ArithmeticFunction.vonMangoldt n := by
          rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hgn hΛ
  obtain ⟨_, hψθ⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (by linarith : (2 : ℝ) ≤ x)
  set y := x ^ (1 / 24 : ℝ) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hpow : ∀ r : ℕ, x ^ ((r : ℝ) / 24) = y ^ r := by
    intro r; rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hsq : Real.sqrt x = y ^ 12 := by rw [Real.sqrt_eq_rpow, ← hpow 12]; norm_num
  have h13 : x ^ (1 / 3 : ℝ) = y ^ 8 := by rw [← hpow 8]; norm_num
  have h23 : x ^ (2 / 3 : ℝ) = y ^ 16 := by rw [← hpow 16]; norm_num
  have hlog : Real.log x ≤ 24 * y := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 24)
    rw [← hydef] at this; linarith
  have h2x : (2 * x) ^ (1 / 24 : ℝ) ≤ 2 * y := by
    rw [Real.mul_rpow (by norm_num) hx0.le, ← hydef]
    apply mul_le_mul_of_nonneg_right _ hy0.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 24 : ℝ) ≤ 1)
    simpa using this
  have hyC : 100 * Cτ + 1 ≤ y := by
    have := Real.rpow_le_rpow (by positivity) hxC (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rw [← hydef] at this
    have e : ((100 * Cτ + 1) ^ 24) ^ (1 / 24 : ℝ) = 100 * Cτ + 1 := by
      have := Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 100 * Cτ + 1) (by norm_num : (24 : ℕ) ≠ 0)
      rw [show ((24 : ℕ) : ℝ)⁻¹ = 1 / 24 by norm_num] at this
      exact this
    rw [e] at this; exact this
  have hy1 : 1 ≤ y := by linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  rw [abs_of_nonneg hD0, h23]
  rw [hsq, h13] at hψθ
  have hψθ' : Chebyshev.psi x - Chebyshev.theta x ≤ 50 * y ^ 13 := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have e1 : Real.log 4 * y ^ 12 ≤ 2 * y ^ 13 := by
      have : y ^ 12 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 12 := by positivity
      nlinarith
    have e2 : 2 * y ^ 8 * Real.log x ≤ 48 * y ^ 13 := by
      have : y ^ 9 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 8 := by positivity
      calc 2 * y ^ 8 * Real.log x ≤ 2 * y ^ 8 * (24 * y) := by gcongr
        _ = 48 * y ^ 9 := by ring
        _ ≤ 48 * y ^ 13 := by linarith
    linarith
  have hpt : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [← sum_nonprime_vonMangoldt]
    exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := hDle
    _ ≤ Cτ * (2 * y) * (50 * y ^ 13) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2x hCτ.le) hψθ' hpt (by positivity)
    _ = (100 * Cτ) * y ^ 14 := by ring
    _ ≤ y * y ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ y ^ 16 := by
        have : y ^ 15 ≤ y ^ 16 := pow_le_pow_right₀ hy1 (by norm_num)
        calc y * y ^ 14 = y ^ 15 := by ring
          _ ≤ y ^ 16 := this

set_option maxHeartbeats 1000000 in
/-- Assembly of the exact frozen statement of `KcShiftProp148WeightedCountSizeX`
from `TypeIPartXStmt` and `TypeIIPartXStmt`. -/
theorem prop148_of_blocks (hI : TypeIPartXStmt) (hII : TypeIIPartXStmt) :
    (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ;
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 5 / 6 ≤ ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
    let F := E + 4 * C - 2 * ζ;
    F > 0 →
    ∀ k : ℕ, 1 ≤ k →
      2 * F < ι * (k : ℝ) → F + ϱ < ι * (k : ℝ) →
        let δ := 1 / 20;
      let t := F + min 1 ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - F) (ι * (k : ℝ) - ϱ - F));
      let A₀ := t + 1;
      let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
      let Es := E + 9 * A₀ + 1;
      let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
        let B₀ := max (max (50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3)) (200 * (2 * t + 2 * c₀ + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20))) (1000 * (8 * D₁ + 4 * (k : ℝ) + 5));
      ∀ A : ℝ, 0 < A →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 → ¬ bad x ζ A₀ N.natAbs →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) := by
  intro bad θ₂ ζ ι ϱ hθ hθ' hθζ hζ hζ56 hι hιϱ hϱ C E hC hE F hF k hk h2F hFϱ δ t A₀ c₀ Es D₁ B₀ A hA
  have hFeq : F = Fpar C E ζ ζ := by dsimp only [F, Fpar]; ring
  have hteq : t = tparX C E ζ ζ ι ϱ k := by dsimp only [t, tparX]; rw [hFeq]
  have hA0def : A₀ = A0parX C E ζ ζ ι ϱ k := by dsimp only [A₀, A0parX]; rw [hteq]
  have hBdef : B₀ = B0parX C E ζ ζ ι ϱ k := by
    dsimp only [B₀, B0parX, c₀, c0parX, Es, EsParX, D₁, D1ParX]
    rw [← hA0def, ← hteq]
  have hP : ParamHypX θ₂ ζ ι ϱ C E ζ k :=
    ⟨hθ, hθ', hθζ, hζ, hζ56, hι, hιϱ, hϱ, hC, hE, Or.inr rfl, hFeq ▸ hF, hk,
      ⟨hFeq ▸ h2F, hFeq ▸ hFϱ⟩⟩
  have hpf := paramHypX_facts hP
  have hB1000 : 1000 ≤ B₀ := hBdef ▸ hpf.2.2.2.2.2.2.2.2.2
  have hB2 : 2 ≤ B₀ := by linarith only [hB1000]
  have hBpos : 0 < B₀ := by linarith only [hB1000]
  obtain ⟨C₂, hC₂, x₂, hx₂, H2⟩ := hII θ₂ ζ ι ϱ C E k hP
  obtain ⟨C₁, hC₁, x₁, hx₁, H1⟩ := hI θ₂ ζ k hθ hθ' hθζ hζ hk B₀ hB2 A hA
  obtain ⟨xL, hxL, HL⟩ := lhsX_bound ζ hζ
  obtain ⟨x₃, hx₃, H3⟩ := eventually_pow_le A hA
  set cK : ℝ := (6 : ℝ) ^ k with hcK
  have hcK0 : 0 ≤ cK := by positivity
  refine ⟨cK * C₂ + cK * C₁ + 1, by positivity,
    max (max (max x₁ x₂) (max xL x₃)) (Real.exp (Real.exp 1)),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx L Ser Sa N hN hNe hNx1000 hnb lam h1 h2 h3 P inA Aset Scl W hW1 hW2 u v huv
  have hAs : Aset = AsetX x N k lam := by
    ext a
    simp only [Aset, AsetX, Finset.mem_filter, inA, InAX, P, markSetX]
  rw [hAs] at huv ⊢
  have hfam : Family x k lam B₀ θ₂ := ⟨h1, h2, h3⟩
  have hWJ : WJX x N k lam W u v := ⟨hW1, hW2, huv⟩
  show |lhs148 x N k lam W u v - main148 x N k lam W u v| ≤ (cK * C₂ + cK * C₁ + 1) *
    (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
      x * Real.log x ^ (-A))
  have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
  have hxm := le_trans (le_max_left _ _) hx
  have hx1' : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxm
  have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxm
  have hxL' : xL ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm
  have hx3' : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLe1 : Real.exp 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hLgt1 : 1 < Real.log x := lt_of_lt_of_le (by linarith only [Real.exp_one_gt_d9]) hLe1
  have hlogL1 : 1 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hLgt1])]; exact hLe1
  have hlam40 : 40 ≤ lam 1 := by nlinarith only [h1, hB1000, hlogL1]
  have hV0 : 0 ≤ VmassX x N k lam := VmassX_nonneg x N k lam
  have hVK : VmassX x N k lam ≤ cK := VmassX_upper hfam hBpos hLgt1 hlam40
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith only [hNx1000, hx0]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (KcShiftTII.HA.lam_one_pos hfam hBpos hLgt1).le
      (KcShiftTII.HA.lam_one_le hfam hBpos hLgt1 i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hScl3 : 3 ≤ Scl71 k lam := by
    unfold Scl71
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdn := div_nonneg hsuml0 hlog2.le
    linarith only [hdn]
  have hX1 : 0 ≤ Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) := by
    have : 0 ≤ Real.log x ^ (3 / 2 - C - E / 2) := Real.rpow_nonneg (by linarith only [hLgt1]) _
    have : 0 ≤ Scl71 k lam := by linarith only [hScl3]
    positivity
  have hX2 : 0 ≤ x * Real.log x ^ (-A) := by
    have : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith only [hLgt1]) _
    positivity
  by_cases hVz : VmassX x N k lam = 0
  · have hAe := AsetX_empty_of_V_zero x N k lam hVz
    have e1 : lhs148 x N k lam W u v = 0 := by unfold lhs148; rw [hAe]; simp
    have e2 : main148 x N k lam W u v = 0 := by unfold main148; rw [hAe]; simp
    rw [e1, e2, sub_zero, abs_zero]
    positivity
  have hVpos : 0 < VmassX x N k lam := lt_of_le_of_ne hV0 (Ne.symm hVz)
  set V := VmassX x N k lam with hVdef
  set z := Real.exp (Real.log x ^ ζ) with hz
  set Fn := F148 x N k lam W u v with hFn
  have hx1 : (1 : ℝ) ≤ x := by
    linarith only [hxe, Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)]
  have hU1 : (1 : ℝ) ≤ x ^ (3 / 50 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hV1 : (1 : ℝ) ≤ x ^ (2 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hS := vaughanRough (Nat.floor x) z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) hU1 hV1 Fn
    (F148_supportX hx1 hWJ)
  have hLb := HL x hxL' N hNx k lam W u v hWJ
  have h1b := H1 x hx1' N hN hNe hNx1000 lam hfam W u v hWJ
  have hnb' : ¬ badShift x ζ (A0parX C E ζ ζ ι ϱ k) N.natAbs := hA0def ▸ hnb
  have h2b := H2 x hx2' N hN hNe hNx1000 hnb' lam (hBdef ▸ hfam) W u v hWJ
  have h3b := H3 x hx3'
  set Sv := ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n * Rz z n * Fn n
  set a1 := V * Sv - lhs148 x N k lam W u v
  set b1 := T1 (Nat.floor x) z (x ^ (3 / 50 : ℝ)) Fn -
    T2 (Nat.floor x) z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) Fn - (1 / V) * main148 x N k lam W u v
  set c1 := T3 (Nat.floor x) z (x ^ (3 / 50 : ℝ)) (x ^ (2 / 5 : ℝ)) Fn
  have hdec : lhs148 x N k lam W u v - main148 x N k lam W u v = -a1 + V * b1 + V * c1 := by
    have hVV : V * (1 / V) = 1 := by field_simp
    simp only [a1, b1, c1]
    rw [hS]
    linear_combination (main148 x N k lam W u v) * hVV
  rw [hdec]
  have ha : |a1| ≤ x * Real.log x ^ (-A) := le_trans hLb h3b
  have hb : V * |b1| ≤ cK * (C₁ * x * Real.log x ^ (-A)) :=
    mul_le_mul hVK h1b (abs_nonneg _) hcK0
  have hc' : V * |c1| ≤ cK * (C₂ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
      Real.log (Real.log x)) := mul_le_mul hVK h2b (abs_nonneg _) hcK0
  calc |-a1 + V * b1 + V * c1| ≤ |a1| + V * |b1| + V * |c1| := by
        have e1 := abs_add_le (-a1 + V * b1) (V * c1)
        have e2 := abs_add_le (-a1) (V * b1)
        rw [abs_neg] at e2
        rw [abs_mul, abs_of_pos hVpos] at e1 e2
        linarith only [e1, e2]
    _ ≤ (cK * C₂ + cK * C₁ + 1) *
        (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
          x * Real.log x ^ (-A)) := by
        nlinarith only [ha, hb, hc', hX1, hX2, mul_nonneg hcK0 hC₂.le, mul_nonneg hcK0 hC₁.le]

end KcShift148
