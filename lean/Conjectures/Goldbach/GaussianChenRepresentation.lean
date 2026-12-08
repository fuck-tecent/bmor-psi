import Mathlib
import Conjectures.Goldbach.GaussianEvenCharacterization
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianBombieriVinogradov
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianChenSieveCore

/-!
# Gaussian Chen Representation Theorem

Proves `Conjectures.Goldbach.GaussianChenRepresentation`: every sufficiently large
even-norm Gaussian integer `w ∈ ℤ[i]` admits a representation `w = p + q` where `p`
is a Gaussian prime and `q` is a Gaussian `P₂` (unit, prime, or product of two primes
up to a unit).
-/

namespace GaussianChen

open Filter Topology Finset BigOperators

noncomputable section

open Classical

/-- Sifting product `V_w(u) = ∏_{p ∈ chenSiftPrimes w u} (1 - 1 / (N(p) - 1))`. -/
def chenV (w : GaussianInt) (u : ℕ) : ℝ :=
  ∏ p ∈ chenSiftPrimes w u, (1 - 1 / ((gnorm p : ℝ) - 1))

/-! ### Part 1: Eventual Parameter Bounds and `chenV` Comparison -/

private lemma eventually_mul_rpow_le_rpow {α β : ℝ} (hαβ : α < β) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ α ≤ x ^ β := by
  have h1 := tendsto_rpow_atTop (sub_pos.2 hαβ)
  filter_upwards [h1.eventually (eventually_ge_atTop (max C 1)), eventually_ge_atTop (1 : ℝ)] with x hx h1x
  have hpos : 0 < x := by linarith only [h1x]
  have hsplit : x ^ β = x ^ (β - α) * x ^ α := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_left C 1) hx) (Real.rpow_nonneg hpos.le α)

private lemma eventually_log_rpow_le_rpow (B α : ℝ) (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ B ≤ x ^ α := by
  have hB' : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hε : 0 < α / (2 * max B 1) := by positivity
  have hC : ∀ᶠ x : ℝ in atTop, ((1 / (α / (2 * max B 1))) ^ (max B 1)) * x ^ (α / 2) ≤ x ^ α :=
    eventually_mul_rpow_le_rpow (by linarith only [hα]) _
  filter_upwards [hC, eventually_ge_atTop (Real.exp 1)] with x hx hexp
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexp
  have hlog_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
  have hlog_le : Real.log x ≤ (1 / (α / (2 * max B 1))) * x ^ (α / (2 * max B 1)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (α / (2 * max B 1)))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (α / (2 * max B 1)) * Real.log x ≤ x ^ (α / (2 * max B 1)) := by linarith only [h1]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]; exact h2
  calc (Real.log x) ^ B ≤ (Real.log x) ^ (max B 1) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_max_left B 1)
    _ ≤ ((1 / (α / (2 * max B 1))) * x ^ (α / (2 * max B 1))) ^ (max B 1) :=
        Real.rpow_le_rpow (by linarith only [hlog_ge1]) hlog_le hB'.le
    _ = (1 / (α / (2 * max B 1))) ^ (max B 1) * x ^ (α / 2) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
        congr 2; field_simp [hB'.ne']
    _ ≤ x ^ α := hx

/-- Unified eventual parameter bounds for `X = 1000000 * m`, `Xtilde = 1002001 * m`,
`z = ⌊X^(1/8)⌋₊`, `z' = ⌊X^(1/4)⌋₊`, `y = ⌊((1003/1000) * X)^(1/3)⌋₊`, `D = √X / (log X)^B`. -/
private lemma chen_param_asymptotics (B : ℝ) (hB : 1 ≤ B) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      ∀ (X Xtilde z z' y : ℕ) (D : ℝ),
      X = 1000000 * m →
      Xtilde = 1002001 * m →
      z = ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊ →
      z' = ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ →
      y = ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊ →
      D = Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
      10 ≤ z ∧ z < z' ∧ z' < y ∧ y < X ∧ Xtilde < y ^ 3 ∧
      (Xtilde : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) ∧ (y : ℝ) ≤ (Xtilde : ℝ) ^ (9 / 10 : ℝ) ∧
      (X : ℝ) ^ chenTLo ≤ (z : ℝ) ∧ (y : ℝ) ≤ (X : ℝ) ^ chenTHi ∧
      (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ) ∧ (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi ∧
      (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ) ∧
      Real.exp 2 ≤ (X : ℝ) ∧ 2 ≤ (X : ℝ) ^ chenTLo ∧ 2 ≤ (Xtilde : ℝ) ^ chenULo ∧
      1 ≤ ⌊D⌋₊ ∧ ⌊D⌋₊ ≤ X ∧ (z : ℝ) * (y : ℝ) ≤ D ∧ (z' : ℝ) ≤ D ∧
      ⌊D⌋₊ < z ^ 5 ∧ X ≤ z ^ 9 ∧
      (4 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z : ℝ) ∧ Real.log D / Real.log (z : ℝ) ≤ 4 ∧
      (2 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z' : ℝ) ∧ Real.log D / Real.log (z' : ℝ) ≤ 2 ∧
      (1 / 8 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) ∧
      Real.log (z : ℝ) ≤ Real.log (X : ℝ) / 8 ∧
      (1 / 4 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z' : ℝ) ∧
      Real.log (z' : ℝ) ≤ Real.log (X : ℝ) / 4 ∧
      Real.log (X : ℝ) / 8 ≤ Real.log (D / (y : ℝ)) ∧
      (∀ q : ℕ, z ≤ q → q < y →
        (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
          (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000)) := by
  have hBpos : 0 < B := by linarith only [hB]
  have hev_all : ∀ᶠ x : ℝ in atTop,
      Real.exp (max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)) ≤ x ∧
      (Real.log x) ^ B ≤ x ^ (1 / 1000 : ℝ) ∧
      2 * (2 * x) ^ (1 / 10 : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      2 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) ∧
      2 * x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      2 * (2 * x) ^ chenTLo ≤ x ^ (1 / 8 : ℝ) ∧
      2 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ x ^ chenTHi ∧
      2 * (2 * x) ^ chenULo ≤ ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ∧
      ((10025 / 10000 : ℝ) * x) ^ (1 / 3 : ℝ) + 1 ≤ ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ∧
      4 ≤ x ^ (1 / 100000 : ℝ) ∧
      1000 ≤ x ^ (1 / 8 : ℝ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp (max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)) ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ B ≤ x ^ (1 / 1000 : ℝ) :=
      eventually_log_rpow_le_rpow B (1 / 1000) (by norm_num)
    have h3 : ∀ᶠ x : ℝ in atTop, (2 * (2 : ℝ) ^ (1 / 10 : ℝ)) * x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h4 : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h5 : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h6 : ∀ᶠ x : ℝ in atTop, (2 * (2 : ℝ) ^ chenTLo) * x ^ chenTLo ≤ x ^ (1 / 8 : ℝ) :=
      eventually_mul_rpow_le_rpow (by unfold chenTLo; norm_num) _
    have h7 : ∀ᶠ x : ℝ in atTop, (2 * (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) ≤ x ^ chenTHi :=
      eventually_mul_rpow_le_rpow (by unfold chenTHi; norm_num) _
    have h8 : ∀ᶠ x : ℝ in atTop,
        (2 * (2 : ℝ) ^ chenULo / (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ)) * x ^ chenULo ≤ x ^ (1 / 3 : ℝ) :=
      eventually_mul_rpow_le_rpow (by unfold chenULo; norm_num) _
    have h9 : ∀ᶠ x : ℝ in atTop,
        ((10025 / 10000 : ℝ) * x) ^ (1 / 3 : ℝ) + 1 ≤ ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) := by
      have hc : (10025 / 10000 : ℝ) ^ (1 / 3 : ℝ) < (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 < (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) - (10025 / 10000 : ℝ) ^ (1 / 3 : ℝ) := sub_pos.2 hc
      have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually
        (eventually_ge_atTop (1 / ((1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) - (10025 / 10000 : ℝ) ^ (1 / 3 : ℝ))))
      filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x hx h1x
      rw [Real.mul_rpow (by norm_num) (by linarith only [h1x]),
        Real.mul_rpow (by norm_num) (by linarith only [h1x])]
      have hmul := (div_le_iff₀ hpos).1 hx
      nlinarith only [hmul]
    have h10 : ∀ᶠ x : ℝ in atTop, 4 ≤ x ^ (1 / 100000 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).eventually (eventually_ge_atTop 4)
    have h11 : ∀ᶠ x : ℝ in atTop, 1000 ≤ x ^ (1 / 8 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually (eventually_ge_atTop 1000)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with
      x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
    refine ⟨hx1, hx2, ?_, hx4, hx5, ?_, ?_, ?_, hx9, hx10, hx11⟩
    · rw [Real.mul_rpow (by norm_num) hx_pos.le]; linarith only [hx3]
    · rw [Real.mul_rpow (by norm_num) hx_pos.le]; linarith only [hx6]
    · rw [Real.mul_rpow (by norm_num) hx_pos.le]; linarith only [hx7]
    · rw [Real.mul_rpow (by norm_num) hx_pos.le, Real.mul_rpow (by norm_num) hx_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hx8 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1003 / 1000) (1 / 3 : ℝ))
      have hrew : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) *
          (2 * (2 : ℝ) ^ chenULo / (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) * x ^ chenULo) =
          2 * ((2 : ℝ) ^ chenULo * x ^ chenULo) := by
        have hp : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hp]
      linarith only [hmul, hrew]
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨X0, hX0⟩ := hev_all
  refine ⟨max 100 (⌈X0⌉₊ + 1), le_max_left _ _, fun m hm X Xtilde z z' y D hXeq hXteq hzeq hz'eq hyeq hDeq => ?_⟩
  subst hXeq hXteq hzeq hz'eq hyeq hDeq
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B
  have hX_ge_X0 : X0 ≤ (X : ℝ) := by
    have hm_ge : (⌈X0⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌈X0⌉₊ ≤ m)
    have h1 : X0 ≤ (⌈X0⌉₊ : ℝ) := Nat.le_ceil X0
    have h2 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [hm_ge, h1, h2]
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩ := hX0 (X : ℝ) hX_ge_X0
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx1
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ))
    linarith only [this, le_max_right (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)]) hx1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := hX_gt1.le
  have hlogX_ge : max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hx1; rwa [Real.log_exp] at this
  have hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_big]
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast (by omega : X ≤ Xtilde)
  have hXt_le_2X : (Xtilde : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : Xtilde ≤ 2 * X)
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos hXt_ge_X)
  -- Floor bounds
  have hz_le : (z : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hz_ge_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
  have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by linarith only [hz_ge_sub, hx11]
  have hz_ge10 : 10 ≤ z := by
    have : (10 : ℝ) ≤ (z : ℝ) := by linarith only [hz_ge_half, hx11]
    exact_mod_cast this
  have hz'_le : (z' : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hz'_ge_sub : (X : ℝ) ^ (1 / 4 : ℝ) - 1 ≤ (z' : ℝ) := by linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))]
  have hz'_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (z' : ℝ) := by linarith only [hz'_ge_sub, hx5, hx11]
  have hy_le : (y : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hy_ge_sub : ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) - 1 ≤ (y : ℝ) := by
    linarith only [Nat.lt_floor_add_one (((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ))]
  have hy_ge_half : ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) / 2 ≤ (y : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le (by linarith only [hX_pos]) (by norm_num)
    linarith only [hy_ge_sub, h1, hx4, hx5, hx11]
  have hz_lt_z' : z < z' := by
    have : (z : ℝ) < (z' : ℝ) := by linarith only [hz_le, hz'_ge_sub, hx5, hx11]
    exact_mod_cast this
  have hz'_lt_y : z' < y := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le (by linarith only [hX_pos]) (by norm_num)
    have : (z' : ℝ) < (y : ℝ) := by linarith only [hz'_le, hy_ge_sub, h1, hx4, hx5, hx11]
    exact_mod_cast this
  have hy_le_XTHi : (y : ℝ) ≤ (X : ℝ) ^ chenTHi :=
    hy_le.trans (by linarith only [hx7, (by positivity : 0 ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ))])
  have hy_lt_X : y < X := by
    have h2 : (X : ℝ) ^ chenTHi < (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by unfold chenTHi; norm_num)
    rw [Real.rpow_one] at h2
    exact_mod_cast (lt_of_le_of_lt hy_le_XTHi h2)
  have hXt_lt_y3 : Xtilde < y ^ 3 := by
    have h1 : ((10025 / 10000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by linarith only [hx9, hy_ge_sub]
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have h3 : (Xtilde : ℝ) < (10025 / 10000 : ℝ) * (X : ℝ) := by
      dsimp only [Xtilde, X]; push_cast
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      nlinarith only [hm_pos]
    exact_mod_cast (lt_of_lt_of_le h3 h2)
  have hXt10_le_z : (Xtilde : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) := by
    have h1 : (Xtilde : ℝ) ^ (1 / 10 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow hXt_pos.le hXt_le_2X (by norm_num)
    linarith only [h1, hx3, hz_ge_half]
  have hy_le_Xt910 : (y : ℝ) ≤ (Xtilde : ℝ) ^ (9 / 10 : ℝ) := by
    have h2 : (X : ℝ) ^ chenTHi ≤ (X : ℝ) ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTHi; norm_num)
    have h3 : (X : ℝ) ^ (9 / 10 : ℝ) ≤ (Xtilde : ℝ) ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le hXt_ge_X (by norm_num)
    exact hy_le_XTHi.trans (h2.trans h3)
  have hXtTLo_le_z : (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ) := by
    have h1 : (Xtilde : ℝ) ^ chenTLo ≤ (2 * (X : ℝ)) ^ chenTLo :=
      Real.rpow_le_rpow hXt_pos.le hXt_le_2X (by unfold chenTLo; norm_num)
    linarith only [h1, hx6, hz_ge_half]
  have hXTLo_le_z : (X : ℝ) ^ chenTLo ≤ (z : ℝ) :=
    (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTLo; norm_num)).trans hXtTLo_le_z
  have hy_le_XtTHi : (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi :=
    hy_le_XTHi.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTHi; norm_num))
  have hXtULo_le_y : (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ) := by
    have h1 : (Xtilde : ℝ) ^ chenULo ≤ (2 * (X : ℝ)) ^ chenULo :=
      Real.rpow_le_rpow hXt_pos.le hXt_le_2X (by unfold chenULo; norm_num)
    linarith only [h1, hx8, hy_ge_half]
  have hExp2_le_X : Real.exp 2 ≤ (X : ℝ) :=
    (Real.exp_le_exp.2 (by linarith only [le_max_right (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)])).trans hx1
  have h2_le_XTLo : 2 ≤ (X : ℝ) ^ chenTLo := by
    have h1 : (X : ℝ) ^ (1 / 100000 : ℝ) ≤ (X : ℝ) ^ chenTLo :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTLo; norm_num)
    linarith only [hx10, h1]
  have h2_le_XtULo : 2 ≤ (Xtilde : ℝ) ^ chenULo := by
    have h1 : (X : ℝ) ^ chenTLo ≤ (X : ℝ) ^ chenULo :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTLo chenULo; norm_num)
    have h2 : (X : ℝ) ^ chenULo ≤ (Xtilde : ℝ) ^ chenULo :=
      Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenULo; norm_num)
    linarith only [h2_le_XTLo, h1, h2]
  -- D bounds
  have hD_ge : (X : ℝ) ^ (499 / 1000 : ℝ) ≤ D := by
    dsimp only [D]
    rw [Real.sqrt_eq_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hX_pos.le (499 / 1000 : ℝ))
    rw [← Real.rpow_add hX_pos, show (499 / 1000 : ℝ) + 1 / 1000 = 1 / 2 by norm_num] at hmul
    exact hmul
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hD_ge
  have hzy_le_D : (z : ℝ) * (y : ℝ) ≤ D := by
    have h1 : (z : ℝ) * (y : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ chenTHi :=
      mul_le_mul hz_le hy_le_XTHi (Nat.cast_nonneg _) (Real.rpow_nonneg hX_pos.le _)
    rw [← Real.rpow_add hX_pos] at h1
    have h2 : (X : ℝ) ^ ((1 / 8 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTHi; norm_num)
    exact h1.trans (h2.trans hD_ge)
  have hz'_le_D : (z' : ℝ) ≤ D := by
    have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact hz'_le.trans (h1.trans hD_ge)
  have hD_ge1 : 1 ≤ ⌊D⌋₊ := (Nat.one_le_floor_iff D).2 (le_trans (by exact_mod_cast (by omega : 1 ≤ z')) hz'_le_D)
  have hD_le_X : ⌊D⌋₊ ≤ X := by
    have h1 : D ≤ (X : ℝ) := by
      dsimp only [D]
      have hlog1 : 1 ≤ (Real.log (X : ℝ)) ^ B := Real.one_le_rpow (by linarith only [hlogX_big]) hBpos.le
      have hdiv : Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B ≤ Real.sqrt (X : ℝ) :=
        div_le_self (Real.sqrt_nonneg _) hlog1
      have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨hX_pos.le, by nlinarith only [hX_ge1]⟩
      exact hdiv.trans hsq
    exact Nat.floor_le_of_le h1
  have hD_lt_z5 : ⌊D⌋₊ < z ^ 5 := by
    have hD_le_sqrt : D ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [D]
      rw [Real.sqrt_eq_rpow]
      exact div_le_self (Real.rpow_nonneg hX_pos.le _) (Real.one_le_rpow (by linarith only [hlogX_big]) hBpos.le)
    have h1 : ((X : ℝ) ^ chenTLo) ^ 5 ≤ (z : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hXTLo_le_z 5
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
    have h2 : (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) ^ (chenTLo * ((5 : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by unfold chenTLo; norm_num)
    have h3 : (⌊D⌋₊ : ℝ) < (z ^ 5 : ℕ) := by
      push_cast; exact (Nat.floor_le hD_pos.le).trans_lt (hD_le_sqrt.trans_lt (h2.trans_le h1))
    exact_mod_cast h3
  have hX_le_z9 : X ≤ z ^ 9 := by
    have h1 : ((X : ℝ) ^ chenTLo) ^ 9 ≤ (z : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hXTLo_le_z 9
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
    have h2 : (X : ℝ) ^ (1 : ℝ) ≤ (X : ℝ) ^ (chenTLo * ((9 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTLo; norm_num)
    rw [Real.rpow_one] at h2
    exact_mod_cast (h2.trans h1)
  -- Log bounds
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) / 8 := by
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hlogz_ge : (1 / 8 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ (1 / 8 : ℝ) / 2) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by positivity) hz_ge_half
    rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num), Real.log_rpow hX_pos] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    linarith only [h1, hlog2_le, hlogX_big]
  have hlogz'_le : Real.log (z' : ℝ) ≤ Real.log (X : ℝ) / 4 := by
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z')) hz'_le
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hlogz'_ge : (1 / 4 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z' : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ≤ Real.log (z' : ℝ) :=
      Real.log_le_log (by positivity) hz'_ge_half
    rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num), Real.log_rpow hX_pos] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    linarith only [h1, hlog2_le, hlogX_big]
  have hlogD_eq : Real.log D = Real.log (X : ℝ) / 2 - B * Real.log (Real.log (X : ℝ)) := by
    dsimp only [D]
    rw [Real.log_div (Real.sqrt_pos.2 hX_pos).ne' (Real.rpow_pos_of_pos hlogX_pos _).ne',
      Real.log_sqrt hX_pos.le, Real.log_rpow hlogX_pos]
  have hBll_le : B * Real.log (Real.log (X : ℝ)) ≤ (1 / 10000000 : ℝ) * Real.log (X : ℝ) := by
    have h1 : 10 ^ 16 * (B + 1) ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
    have hsq : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hlogX_pos)
      rw [Real.log_sqrt hlogX_pos.le] at h; linarith only [h]
    have hsq2 : (Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt hlogX_pos.le
    have hB_le : 2 * B ≤ (1 / 10 ^ 7 : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
      have hsq_b : (2 * 10 ^ 7 * B) ^ 2 ≤ Real.log (X : ℝ) := by nlinarith only [h1, hBpos]
      have hsr := Real.sqrt_le_sqrt hsq_b
      rw [Real.sqrt_sq (by positivity)] at hsr
      linarith only [hsr]
    have hmul := mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg (Real.log (X : ℝ)))
    have hmul2 := mul_le_mul_of_nonneg_left hsq hBpos.le
    nlinarith only [hmul, hmul2, hsq2]
  have hBll_ge1 : (1 : ℝ) ≤ B * Real.log (Real.log (X : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.log (X : ℝ) := by
      have := Real.exp_one_lt_d9; linarith only [this, hlogX_big]
    have h2 : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    nlinarith only [hB, h2]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_big]
  have hlogz'_pos : 0 < Real.log (z' : ℝ) := by linarith only [hlogz'_ge, hlogX_big]
  have hs1_ge : (4 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z : ℝ) := by
    rw [le_div_iff₀ hlogz_pos, hlogD_eq]
    nlinarith only [hlogz_le, hBll_le, hlogX_big]
  have hs1_le : Real.log D / Real.log (z : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hlogz_pos, hlogD_eq]
    have hz_pos_r : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hdiff_z : Real.log (X : ℝ) / 8 - Real.log (z : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 8 : ℝ) := by
      have hl : Real.log ((X : ℝ) ^ (1 / 8 : ℝ)) = Real.log (X : ℝ) / 8 := by rw [Real.log_rpow hX_pos]; ring
      rw [← hl, ← Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' hz_pos_r.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) hz_pos_r)
      have h2 : (X : ℝ) ^ (1 / 8 : ℝ) / (z : ℝ) - 1 ≤ 1 / (z : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one hz_pos_r.ne', div_le_div_iff_of_pos_right hz_pos_r]
        linarith only [hz_ge_sub]
      have h3 : 1 / (z : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 8 : ℝ) := by
        rw [div_le_div_iff₀ hz_pos_r (Real.rpow_pos_of_pos hX_pos _)]
        linarith only [hz_ge_half]
      linarith only [h1, h2, h3]
    have hsmall : 2 / (X : ℝ) ^ (1 / 8 : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]; linarith only [hx11]
    linarith only [hdiff_z, hsmall, hBll_ge1]
  have hs2_ge : (2 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z' : ℝ) := by
    rw [le_div_iff₀ hlogz'_pos, hlogD_eq]
    nlinarith only [hlogz'_le, hBll_le, hlogX_big]
  have hs2_le : Real.log D / Real.log (z' : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hlogz'_pos, hlogD_eq]
    have hz'_pos_r : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
    have hdiff_z' : Real.log (X : ℝ) / 4 - Real.log (z' : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hl : Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) = Real.log (X : ℝ) / 4 := by rw [Real.log_rpow hX_pos]; ring
      rw [← hl, ← Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' hz'_pos_r.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ)) hz'_pos_r)
      have h2 : (X : ℝ) ^ (1 / 4 : ℝ) / (z' : ℝ) - 1 ≤ 1 / (z' : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one hz'_pos_r.ne', div_le_div_iff_of_pos_right hz'_pos_r]
        linarith only [hz'_ge_sub]
      have h3 : 1 / (z' : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_div_iff₀ hz'_pos_r (Real.rpow_pos_of_pos hX_pos _)]
        linarith only [hz'_ge_half]
      linarith only [h1, h2, h3]
    have hsmall : 2 / (X : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]; linarith only [hx5, hx11]
    linarith only [hdiff_z', hsmall, hBll_ge1]
  have hlogDy : Real.log (X : ℝ) / 8 ≤ Real.log (D / (y : ℝ)) := by
    have hy_pos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have h1 : (X : ℝ) ^ (1 / 8 : ℝ) ≤ D / (y : ℝ) := by
      rw [le_div_iff₀ hy_pos_r]
      have h2 : (X : ℝ) ^ (1 / 8 : ℝ) * (y : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ chenTHi :=
        mul_le_mul_of_nonneg_left hy_le_XTHi (Real.rpow_nonneg hX_pos.le _)
      rw [← Real.rpow_add hX_pos] at h2
      have h3 : (X : ℝ) ^ ((1 / 8 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTHi; norm_num)
      exact h2.trans (h3.trans hD_ge)
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) h1
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hsqrt_q : ∀ q : ℕ, z ≤ q → q < y →
      (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000) := by
    intro q hqz hqy
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsqrt_eq : Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) =
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hXt_pos hq_pos),
        Real.rpow_def_of_pos hXt_pos, Real.log_div hXt_pos.ne' hq_pos.ne']
      congr 1; field_simp [hlogXt_pos.ne']
    have hsqrt_ge1 : 1 ≤ Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) := by
      rw [Real.one_le_sqrt, one_le_div hq_pos]
      exact_mod_cast (show q ≤ Xtilde by omega)
    have h4_Xt : (4 : ℝ) ≤ (Xtilde : ℝ) ^ (1 / 100000 : ℝ) :=
      hx10.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by norm_num))
    rw [Real.rpow_add hXt_pos, ← hsqrt_eq]
    nlinarith only [hsqrt_ge1, h4_Xt]
  exact ⟨hz_ge10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, hXt10_le_z, hy_le_Xt910,
    hXTLo_le_z, hy_le_XTHi, hXtTLo_le_z, hy_le_XtTHi, hXtULo_le_y, hExp2_le_X, h2_le_XTLo,
    h2_le_XtULo, hD_ge1, hD_le_X, hzy_le_D, hz'_le_D, hD_lt_z5, hX_le_z9, hs1_ge, hs1_le,
    hs2_ge, hs2_le, hlogz_ge, hlogz_le, hlogz'_ge, hlogz'_le, hlogDy, hsqrt_q⟩

/-- Lower bound on `chenV w z` and ratio upper bound `chenV w z' ≤ (1/2 + 1/5000) * chenV w z`. -/
private lemma chen_V_bounds :
    ∃ c_M : ℝ, 0 < c_M ∧ ∃ N : ℕ, 100 ≤ N ∧ ∀ w : GaussianInt,
      Even (gnorm w) → N ≤ gnorm w →
      let X : ℕ := 1000000 * gnorm w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
      0 < chenV w z ∧
      c_M / Real.log (z : ℝ) ≤ chenV w z ∧
      chenV w z' ≤ (1 / 2 + 1 / 5000 : ℝ) * chenV w z := by
  obtain ⟨c_M, hcM, hlow⟩ := gMertens_prod_lower
  obtain ⟨C_m, hCm, hmert⟩ := gMertens_sum_inv_error
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics 1 le_rfl
  -- Additional threshold so exp(C_m / log z) ≤ 1 + 1/10000 and (1 - 2/z)^8 ≥ 1 - 1/10000
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp (C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) ≤ 1 + 1 / 10000 ∧
      160000 ≤ x ^ (1 / 8 : ℝ) / 2 := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)))
        atTop (nhds (Real.exp 0)) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have hden : Tendsto (fun x : ℝ => (1 / 8 - 1 / 1000000 : ℝ) * Real.log x) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop
      exact tendsto_const_nhds.div_atTop hden
    rw [Real.exp_zero] at h1
    have h1' := h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 1 + 1 / 10000))
    have h2' := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually (eventually_ge_atTop (320000 : ℝ))
    filter_upwards [h1', h2'] with x hx1 hx2
    exact ⟨hx1.le, by linarith only [hx2]⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨c_M, hcM, max N₀ (⌈X1⌉₊ + 1), le_trans hN₀ (le_max_left _ _), fun w heven hw_ge => ?_⟩
  set m := gnorm w
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hp := hpar m (le_trans (le_max_left _ _) hw_ge) X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', _, _, _, _, _, _, _, _, _, _, hExp2, _, _, _, _, _, _, _, hX_le_z9,
    _, _, _, _, hlogz_ge, hlogz_le, hlogz'_ge, hlogz'_le, _, _⟩
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ _) hw_ge; omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨hexp_Cm, hz_big⟩ := hX1 (X : ℝ) hX_ge_X1
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
  have hlogz'_pos : 0 < Real.log (z' : ℝ) := by linarith only [hlogz'_ge, hlogX_pos]
  -- 1. Lower bound on chenV w z
  have hsub_low : chenSiftPrimes w z ⊆ (gPrimaryPrimes (z - 1)).filter (fun p => 5 ≤ gnorm p) := by
    intro p hp
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
    exact Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp, by omega⟩,
      five_le_gnorm_of_not_dvd_even heven hpp hnd⟩
  have hfac_in : ∀ p ∈ (gPrimaryPrimes (z - 1)).filter (fun p => 5 ≤ gnorm p),
      0 < 1 - 1 / ((gnorm p : ℝ) - 1) ∧ 1 - 1 / ((gnorm p : ℝ) - 1) ≤ 1 := by
    intro p hp
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    have h0 : 0 ≤ 1 / ((gnorm p : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [h5])
    exact ⟨by linarith only [h1], by linarith only [h0]⟩
  have hV_ge_all : ∏ p ∈ (gPrimaryPrimes (z - 1)).filter (fun p => 5 ≤ gnorm p), (1 - 1 / ((gnorm p : ℝ) - 1)) ≤
      chenV w z := by
    unfold chenV
    rw [← Finset.prod_sdiff hsub_low]
    have hdiff_le1 : ∏ p ∈ ((gPrimaryPrimes (z - 1)).filter (fun p => 5 ≤ gnorm p)) \ chenSiftPrimes w z,
        (1 - 1 / ((gnorm p : ℝ) - 1)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun p hp => (hfac_in p (Finset.mem_sdiff.1 hp).1).1.le)
        (fun p hp => (hfac_in p (Finset.mem_sdiff.1 hp).1).2)
    have hV_nn : 0 ≤ ∏ p ∈ chenSiftPrimes w z, (1 - 1 / ((gnorm p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => (hfac_in p (hsub_low hp)).1.le
    nlinarith only [hdiff_le1, hV_nn]
  have hV_low : c_M / Real.log (z : ℝ) ≤ chenV w z := (hlow z (by omega)).trans hV_ge_all
  have hV_pos : 0 < chenV w z := lt_of_lt_of_le (div_pos hcM hlogz_pos) hV_low
  -- 2. Ratio upper bound chenV w z' ≤ (1/2 + 1/5000) * chenV w z
  have hsub_zz' : chenSiftPrimes w z ⊆ chenSiftPrimes w z' := fun p hp => by
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
    exact (mem_chenSiftPrimes (by omega)).2 ⟨hpp, by omega, hnd⟩
  have hsdiff_eq : chenSiftPrimes w z' \ chenSiftPrimes w z = (gPrimeAnnulus z z').filter (fun p => ¬ p ∣ w) := by
    ext p
    simp only [Finset.mem_sdiff, mem_chenSiftPrimes (by omega : 1 ≤ z'), mem_chenSiftPrimes (by omega : 1 ≤ z),
      Finset.mem_filter, gPrimeAnnulus, mem_gPrimaryPrimes]
    constructor
    · rintro ⟨⟨hpp, hlt', hnd⟩, hnot⟩
      have hge : z ≤ gnorm p := by by_contra hlt; push Not at hlt; exact hnot ⟨hpp, hlt, hnd⟩
      exact ⟨⟨⟨hpp, by omega⟩, hge⟩, hnd⟩
    · rintro ⟨⟨⟨hpp, hle'⟩, hge⟩, hnd⟩
      exact ⟨⟨hpp, by omega, hnd⟩, fun ⟨_, hlt, _⟩ => by omega⟩
  have hV_split : chenV w z' =
      (∏ p ∈ (gPrimeAnnulus z z').filter (fun p => ¬ p ∣ w), (1 - 1 / ((gnorm p : ℝ) - 1))) * chenV w z := by
    unfold chenV
    rw [← hsdiff_eq, Finset.prod_sdiff hsub_zz']
  -- Split gPrimeAnnulus z z' into ¬ p ∣ w and p ∣ w
  have hann_split : (∏ p ∈ gPrimeAnnulus z z', (1 - 1 / ((gnorm p : ℝ) - 1))) =
      (∏ p ∈ (gPrimeAnnulus z z').filter (fun p => ¬ p ∣ w), (1 - 1 / ((gnorm p : ℝ) - 1))) *
      (∏ p ∈ (gPrimeAnnulus z z').filter (fun p => p ∣ w), (1 - 1 / ((gnorm p : ℝ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (gPrimeAnnulus z z') (fun p => ¬ p ∣ w)]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, not_not]
  -- Upper bound on full annulus product via 1 - 1/(N-1) ≤ exp(-1/N) and Mertens
  have hann_le : ∏ p ∈ gPrimeAnnulus z z', (1 - 1 / ((gnorm p : ℝ) - 1)) ≤
      (Real.log (z : ℝ) / Real.log (z' : ℝ)) * Real.exp (C_m / Real.log (z : ℝ)) := by
    have hpt : ∀ p ∈ gPrimeAnnulus z z',
        1 - 1 / ((gnorm p : ℝ) - 1) ≤ Real.exp (-(1 : ℝ) / (gnorm p : ℝ)) := by
      intro p hp
      have hge : (10 : ℝ) ≤ (gnorm p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by omega : 10 ≤ gnorm p)
      have h1 : 1 / (gnorm p : ℝ) ≤ 1 / ((gnorm p : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith only [hge]) (by linarith only [hge])
      have h2 := Real.add_one_le_exp (-(1 : ℝ) / (gnorm p : ℝ))
      have hneg : -(1 : ℝ) / (gnorm p : ℝ) = -(1 / (gnorm p : ℝ)) := by ring
      linarith only [h1, h2, hneg]
    have hprod_le : ∏ p ∈ gPrimeAnnulus z z', (1 - 1 / ((gnorm p : ℝ) - 1)) ≤
        ∏ p ∈ gPrimeAnnulus z z', Real.exp (-(1 : ℝ) / (gnorm p : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) hpt
      have hge : (10 : ℝ) ≤ (gnorm p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by omega : 10 ≤ gnorm p)
      have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hge])
      linarith only [h1]
    rw [← Real.exp_sum] at hprod_le
    have hsum_neg : ∑ p ∈ gPrimeAnnulus z z', -(1 : ℝ) / (gnorm p : ℝ) =
        -(∑ p ∈ gPrimeAnnulus z z', (1 : ℝ) / (gnorm p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_neg] at hprod_le
    have hm := (abs_le.1 (hmert z z' (by omega) hz_lt_z'.le)).1
    have hneg_le : -(∑ p ∈ gPrimeAnnulus z z', (1 : ℝ) / (gnorm p : ℝ)) ≤
        -Real.log (Real.log (z' : ℝ) / Real.log (z : ℝ)) + C_m / Real.log (z : ℝ) := by linarith only [hm]
    refine hprod_le.trans ((Real.exp_le_exp.2 hneg_le).trans ?_)
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hlogz'_pos hlogz_pos), inv_div]
  -- Lower bound on dividing-w factor: at most 8 primes in gPrimeAnnulus z z' divide w!
  set S_div := (gPrimeAnnulus z z').filter (fun p => p ∣ w)
  have hSdiv_card : S_div.card ≤ 8 := by
    have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by have := le_trans (le_max_left _ _) hw_ge; omega)
    have hsub_pf : S_div ⊆ gPrimeFactors w := fun p hp => by
      have h1 := Finset.mem_filter.1 hp
      exact mem_gPrimeFactors.2 ⟨hw0, (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 h1.1).1).1, h1.2⟩
    have hpow : z ^ S_div.card ≤ m := by
      calc z ^ S_div.card = ∏ _p ∈ S_div, z := by simp
        _ ≤ ∏ p ∈ S_div, gnorm p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
        _ ≤ ∏ p ∈ S_div, gnorm p ^ gVal w p := Finset.prod_le_prod' fun p hp => by
            have hpm := mem_gPrimeFactors.1 (hsub_pf hp)
            have hv : 1 ≤ gVal w p := (gVal_pos_iff hw0 hpm.2.1.2).2 hpm.2.2
            calc gnorm p = gnorm p ^ 1 := (pow_one _).symm
              _ ≤ gnorm p ^ gVal w p := Nat.pow_le_pow_right (by have := gnorm_prime_ge_two hpm.2.1.2; omega) hv
        _ ≤ ∏ p ∈ gPrimeFactors w, gnorm p ^ gVal w p := by
            rw [← Finset.prod_sdiff hsub_pf]
            have h1 : 1 ≤ ∏ p ∈ gPrimeFactors w \ S_div, gnorm p ^ gVal w p :=
              Finset.one_le_prod' fun p hp =>
                Nat.one_le_pow _ _ (by have := gnorm_prime_ge_two (mem_gPrimeFactors.1 (Finset.mem_sdiff.1 hp).1).2.1.2; omega)
            exact Nat.le_mul_of_pos_left _ h1
        _ = m := (gnorm_eq_prod_gPrimeFactors hw0).symm
    have hlt : m < z ^ 9 := lt_of_lt_of_le (by omega : m < X) hX_le_z9
    by_contra hgt; push Not at hgt
    have hge9 : z ^ 9 ≤ z ^ S_div.card := Nat.pow_le_pow_right (by omega) hgt
    omega
  have hz_ge_160k : (160000 : ℝ) ≤ (z : ℝ) := by
    have hz_ge_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
    linarith only [hz_ge_sub, hz_big]
  have hSdiv_ge : (1 - 1 / 10000 : ℝ) ≤ ∏ p ∈ S_div, (1 - 1 / ((gnorm p : ℝ) - 1)) := by
    have hpt : ∀ p ∈ S_div, (1 - 2 / (z : ℝ) : ℝ) ≤ 1 - 1 / ((gnorm p : ℝ) - 1) := by
      intro p hp
      have hge : (z : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / ((z : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith only [hz_ge_160k]) (by linarith only [hge])
      have h2 : 1 / ((z : ℝ) - 1) ≤ 2 / (z : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hz_ge_160k]) (by linarith only [hz_ge_160k])]
        linarith only [hz_ge_160k]
      linarith only [h1, h2]
    have hbase_nn : (0 : ℝ) ≤ 1 - 2 / (z : ℝ) := by
      have : 2 / (z : ℝ) ≤ 1 / 80000 := by rw [div_le_iff₀ (by linarith only [hz_ge_160k])]; linarith only [hz_ge_160k]
      linarith only [this]
    have hbase_le1 : 1 - 2 / (z : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 2 / (z : ℝ) := by positivity
      linarith only [this]
    have hprod_ge : (1 - 2 / (z : ℝ)) ^ S_div.card ≤ ∏ p ∈ S_div, (1 - 1 / ((gnorm p : ℝ) - 1)) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hbase_nn) hpt
    have hpow_ge : (1 - 2 / (z : ℝ)) ^ 8 ≤ (1 - 2 / (z : ℝ)) ^ S_div.card :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hSdiv_card
    have h2z : 2 / (z : ℝ) ≤ 1 / 80000 := by
      rw [div_le_iff₀ (by linarith only [hz_ge_160k])]; linarith only [hz_ge_160k]
    have hnum : (1 - 1 / 10000 : ℝ) ≤ (1 - 1 / 80000 : ℝ) ^ 8 := by norm_num
    have h8 : (1 - 1 / 80000 : ℝ) ^ 8 ≤ (1 - 2 / (z : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h2z]) 8
    exact hnum.trans (h8.trans (hpow_ge.trans hprod_ge))
  -- Combine into chenV w z' / chenV w z ≤ 1/2 + 1/5000
  have hlog_ratio : Real.log (z : ℝ) / Real.log (z' : ℝ) ≤ 1 / 2 + 1 / 100000 := by
    rw [div_le_iff₀ hlogz'_pos]
    nlinarith only [hlogz_le, hlogz'_ge, hlogX_pos]
  have hexp_le : Real.exp (C_m / Real.log (z : ℝ)) ≤ 1 + 1 / 10000 := by
    refine (Real.exp_le_exp.2 (div_le_div_of_nonneg_left hCm.le
      (by linarith only [hlogX_pos] : 0 < (1 / 8 - 1 / 1000000 : ℝ) * Real.log (X : ℝ)) hlogz_ge)).trans hexp_Cm
  have hprod_notw_le : ∏ p ∈ (gPrimeAnnulus z z').filter (fun p => ¬ p ∣ w), (1 - 1 / ((gnorm p : ℝ) - 1)) ≤
      1 / 2 + 1 / 5000 := by
    have hSdiv_pos : 0 < ∏ p ∈ S_div, (1 - 1 / ((gnorm p : ℝ) - 1)) := lt_of_lt_of_le (by norm_num) hSdiv_ge
    have hmul_le : (∏ p ∈ (gPrimeAnnulus z z').filter (fun p => ¬ p ∣ w), (1 - 1 / ((gnorm p : ℝ) - 1))) *
        (1 - 1 / 10000 : ℝ) ≤ (1 / 2 + 1 / 100000) * (1 + 1 / 10000) := by
      have hnn_notw : 0 ≤ ∏ p ∈ (gPrimeAnnulus z z').filter (fun p => ¬ p ∣ w), (1 - 1 / ((gnorm p : ℝ) - 1)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hge : (10 : ℝ) ≤ (gnorm p : ℝ) := by
          have := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2; exact_mod_cast (by omega : 10 ≤ gnorm p)
        have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hge])
        linarith only [h1]
      have h1 := mul_le_mul_of_nonneg_left hSdiv_ge hnn_notw
      rw [← hann_split] at h1
      have h2 := mul_le_mul hlog_ratio hexp_le (Real.exp_pos _).le (by norm_num)
      exact h1.trans (hann_le.trans h2)
    nlinarith only [hmul_le]
  refine ⟨hV_pos, hV_low, ?_⟩
  rw [hV_split]
  exact mul_le_mul_of_nonneg_right hprod_notw_le hV_pos.le

/-! ### Part 2: Term 1 Lower Bound and Term 2 Upper Bound -/

/-- Helper: coprimality of `w` with any squarefree `d` whose prime factors lie in `chenSiftPrimes w u`. -/
private lemma isCoprime_of_sift_factors {w d : GaussianInt} {u : ℕ}
    (hw0 : w ≠ 0) (hd_p : IsPrimary d) (hpf : ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w u) :
    IsCoprime w d := by
  have hd0 := isPrimary_ne_zero hd_p
  refine (gCoprime_iff_isCoprime hw0 hd0).1 ⟨hw0, hd0, Finset.disjoint_right.2 fun p hpd hpw => ?_⟩
  exact (Finset.mem_filter.1 (hpf p hpd)).2 (mem_gPrimeFactors.1 hpw).2.2

/-- Term 1 lower bound: `S(A, P_w(z)) ≥ (4 * gPi X) * chenV w z * ((sieveConst / 8) * (log 9 - 1/1000)) - C₁ * X / (log X)^20`. -/
private lemma chen_term1_lower :
    ∃ B₁ C₁ : ℝ, 1 ≤ B₁ ∧ 0 < C₁ ∧ ∃ N : ℕ, 100 ≤ N ∧ ∀ w : GaussianInt,
      Even (gnorm w) → N ≤ gnorm w →
      let X : ℕ := 1000000 * gnorm w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let S1 := ((gPrimeBall X).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
      (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) -
          C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ (S1 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := gaussian_linear_sieve_lower
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := gaussian_bv_primeBall_count 20 (by norm_num)
  let B₁ : ℝ := max B_bv 1
  have hB₁ : 1 ≤ B₁ := le_max_right _ _
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics B₁ hB₁
  -- Eventual threshold so Cs * (log D)^(-1/10) ≤ 1 / 10000
  have hev : ∀ᶠ x : ℝ in atTop, Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := by
    have h1 : Tendsto (fun x : ℝ => Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds (Cs * 0)) := by
      refine tendsto_const_nhds.mul ?_
      refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp ?_
      exact Real.tendsto_log_atTop.atTop_div_const (by norm_num)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with x hx
    exact hx.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨B₁, C_bv, hB₁, hCbv, max N₀ (⌈X1⌉₊ + 1), le_trans hN₀ (le_max_left _ _), fun w heven hw_ge => ?_⟩
  set m := gnorm w
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₁
  have hp := hpar m (le_trans (le_max_left _ _) hw_ge) X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, _, _, _, _, _, _, _, _, _, hExp2, _, _, hD_ge1, hD_le_X,
    hzy_le_D, hz'_le_D, _, _, hs1_ge, hs1_le, _, _, hlogz_ge, _, _, _, hlogDy, _⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by have := le_trans (le_max_left _ _) hw_ge; omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ _) hw_ge; omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  have hCs_small : Cs * (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := hX1 (X : ℝ) hX_ge_X1
  have hz_le_D : (z : ℝ) ≤ D := le_trans (by exact_mod_cast hz_lt_z'.le) hz'_le_D
  have hlow := hsieve (gPrimeBall X) (fun p => w - p) (chenSiftPrimes w z) (4 * (gPi X : ℝ)) D (z : ℝ)
    (by positivity) (by exact_mod_cast (by omega : 2 ≤ z)) hz_le_D
    (fun p hp => by
      rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
      exact ⟨hpp, five_le_gnorm_of_not_dvd_even heven hpp hnd, by exact_mod_cast hlt.le⟩)
  -- Bound sieve remainder by gaussian_bv_primeBall_count
  have hrem_le : ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z),
        |(((gPrimeBall X).filter (fun p => d ∣ w - p)).card : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤
      C_bv * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
    have hsub : (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z) ⊆
        (gPrimaryBall ⌊D⌋₊).filter (fun d => IsCoprime w d) := fun d hd => by
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hpf⟩
      exact Finset.mem_filter.2 ⟨hdb, isCoprime_of_sift_factors hw0 (mem_gPrimaryBall.1 hdb).1 hpf⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
    have hD_le_Bbv : (⌊D⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_bv := by
      refine (Nat.floor_le (by linarith only [hz_le_D, (by exact_mod_cast (by omega : 0 ≤ z) : (0 : ℝ) ≤ z)])).trans ?_
      dsimp only [D]
      have hlog1 : 1 ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlogX_pos _)
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
    exact hbv X (by omega) ⌊D⌋₊ hD_ge1 hD_le_X hD_le_Bbv w (by omega)
  -- Lower bound main sieve factor: sievef s₁ - Cs * (log D)^(-1/10) * sieveHMinus s₁ ≥ (sieveConst / 8) * (log 9 - 1/1000)
  set s₁ := Real.log D / Real.log (z : ℝ)
  have hf_eq : sievef s₁ = sieveConst * Real.log (s₁ - 1) / s₁ :=
    sievef_Icc_two_four (by linarith only [hs1_ge]) hs1_le
  have hlog_s1 : Real.log 3 - 1 / 10000 ≤ Real.log (s₁ - 1) := by
    have h1 : Real.log 3 - Real.log (s₁ - 1) ≤ 1 / 10000 := by
      rw [← Real.log_div (by norm_num) (by linarith only [hs1_ge])]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) (by linarith only [hs1_ge] : 0 < s₁ - 1))
      have hb : 3 / (s₁ - 1) - 1 ≤ 1 / 10000 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [hs1_ge])]
        linarith only [hs1_ge]
      linarith only [ha, hb]
    linarith only [h1]
  have hf_ge : (sieveConst / 8) * (Real.log 9 - 2 / 10000) ≤ sievef s₁ := by
    rw [hf_eq]
    have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hsC_pos : 0 < sieveConst := by linarith only [sieveConst_bounds.1]
    have hlog_nn : 0 ≤ Real.log (s₁ - 1) := Real.log_nonneg (by linarith only [hs1_ge])
    have hdiv_ge : sieveConst * Real.log (s₁ - 1) / 4 ≤ sieveConst * Real.log (s₁ - 1) / s₁ :=
      div_le_div_of_nonneg_left (mul_nonneg hsC_pos.le hlog_nn) (by linarith only [hs1_ge]) hs1_le
    have h1 := mul_le_mul_of_nonneg_left hlog_s1 (div_nonneg hsC_pos.le (by norm_num : (0 : ℝ) ≤ 4))
    have hrew1 : sieveConst / 4 * Real.log (s₁ - 1) = sieveConst * Real.log (s₁ - 1) / 4 := by ring
    have hrew2 : sieveConst / 4 * (Real.log 3 - 1 / 10000) = (sieveConst / 8) * (2 * Real.log 3 - 2 / 10000) := by ring
    rw [hlog9]; linarith only [hdiv_ge, h1, hrew1, hrew2]
  have herr_le : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁ ≤ (sieveConst / 8) * (8 / 10000) := by
    have hD_ge_Dy : Real.log (X : ℝ) / 8 ≤ Real.log D := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have h1 : D / (y : ℝ) ≤ D := div_le_self (by linarith only [hz_le_D, (by exact_mod_cast (by omega : 0 ≤ z) : (0 : ℝ) ≤ z)]) hy1
      exact hlogDy.trans (Real.log_le_log (div_pos (by linarith only [hz_le_D, (by exact_mod_cast (by omega : 0 < z) : (0 : ℝ) < z)]) (by linarith only [hy1])) h1)
    have hrpow_le : (Real.log D) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg (by linarith only [hD_ge_Dy, hlogX_pos]), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hD_ge_Dy (by norm_num))
    have hHm_le1 : sieveHMinus s₁ ≤ 1 := by
      unfold sieveHMinus; rw [Real.exp_le_one_iff]; linarith only [hs1_ge]
    have h1 : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁ ≤ Cs * (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hrpow_le (by linarith only [hCs] : 0 ≤ Cs)
      have hb := mul_le_mul_of_nonneg_left hHm_le1
        (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
          (Real.rpow_nonneg (by linarith only [hD_ge_Dy, hlogX_pos] : 0 ≤ Real.log D) (-(1 / 10 : ℝ))))
      linarith only [ha, hb]
    have hsc3 := sieveConst_bounds.1
    linarith only [h1, hCs_small, hsc3]
  have hV_nn : 0 ≤ chenV w z := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, hnd⟩
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast five_le_gnorm_of_not_dvd_even heven hpp hnd
    have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    linarith only [h1]
  have hmain_ge : (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) ≤
      (4 * (gPi X : ℝ)) * chenV w z * (sievef s₁ - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hV_nn)
    have hsc_pos : 0 ≤ sieveConst / 8 := by linarith only [sieveConst_bounds.1]
    nlinarith only [hf_ge, herr_le, hsc_pos]
  change (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) -
      C_bv * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ _
  change (4 * (gPi X : ℝ)) * chenV w z * (sievef s₁ - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁) -
      ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z),
        |(((gPrimeBall X).filter (fun p => d ∣ w - p)).card : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤ _ at hlow
  linarith only [hlow, hmain_ge, hrem_le]

/-- Term 2 upper bound:
`(1/2) * ∑ q ∈ Q_w, S(A_q, P_w(z)) ≤ (4 * gPi X) * chenV w z * ((sieveConst/8) * (4 * I₂ + 3/1000)) + 2 * C_bv * X / (log X)^20`. -/
private lemma chen_term2_upper :
    ∃ B₂ C₂ : ℝ, 1 ≤ B₂ ∧ 0 < C₂ ∧ ∃ N : ℕ, 100 ≤ N ∧ ∀ w : GaussianInt,
      Even (gnorm w) → N ≤ gnorm w →
      let X : ℕ := 1000000 * gnorm w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      let Qw := (gPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
      let S2 := fun q => (((gPrimeBall X).filter (fun p => q ∣ w - p)).filter
        (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
      (1 / 2 : ℝ) * (∑ q ∈ Qw, (S2 q : ℝ)) ≤
        (4 * (gPi X : ℝ)) * chenV w z *
          ((sieveConst / 8) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := gaussian_linear_sieve_upper
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := gaussian_bv_primeBall_count 20 (by norm_num)
  obtain ⟨C_b, hCb, hbuck⟩ := sum_gPrimeAnnulus_comp_le
  obtain ⟨C_m, hCm, hmert⟩ := gMertens_sum_inv_error
  let B₂ : ℝ := max B_bv 1
  have hB₂ : 1 ≤ B₂ := le_max_right _ _
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics B₂ hB₂
  -- Fixed bucket count M = 20000; eventual threshold for all small errors
  have hev : ∀ᶠ x : ℝ in atTop,
      (20000 : ℝ) * (1 + 8 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)) ≤ 1 / 10000 ∧
      3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 100000 ∧
      C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x) ≤ 1 / 10 ∧
      160 / (x ^ (1 / 8 : ℝ) / 2) ≤ 1 / 100000 := by
    have h1 : Tendsto (fun x : ℝ => (20000 : ℝ) * (1 + 8 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)))
        atTop (nhds 0) := by
      have hden : Tendsto (fun x : ℝ => chenTLo * Real.log x) atTop atTop :=
        Tendsto.const_mul_atTop (by unfold chenTLo; norm_num) Real.tendsto_log_atTop
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hden)
    have h2 : Tendsto (fun x : ℝ => 3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
    have h3 : Tendsto (fun x : ℝ => C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop)
    have h4 : Tendsto (fun x : ℝ => 160 / (x ^ (1 / 8 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).atTop_div_const (by norm_num))
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000)),
      h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      h4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))] with x hx1 hx2 hx3 hx4
    exact ⟨hx1.le, hx2.le, hx3.le, hx4.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨B₂, 2 * C_bv, hB₂, by positivity, max N₀ (⌈X1⌉₊ + 1), le_trans hN₀ (le_max_left _ _), fun w heven hw_ge => ?_⟩
  set m := gnorm w
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₂
  set Qw := (gPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
  have hp := hpar m (le_trans (le_max_left _ _) hw_ge) X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, hy_lt_X, _, _, _, hXTLo_le_z, hy_le_XTHi, _, _, _,
    hExp2, h2_le_XTLo, _, hD_ge1, hD_le_X, hzy_le_D, _, hD_lt_z5, _, hs1_ge, hs1_le, _, _,
    hlogz_ge, hlogz_le, _, _, hlogDy, _⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by have := le_trans (le_max_left _ _) hw_ge; omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ _) hw_ge; omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨hbuck_err, hCs_err, hCm_err, hsq_err⟩ := hX1 (X : ℝ) hX_ge_X1
  -- Apply gaussian_linear_sieve_upper for each q ∈ Qw
  have hper_q : ∀ q ∈ Qw,
      ((((gPrimeBall X).filter (fun p => q ∣ w - p)).filter
        (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card : ℝ) ≤
      (4 * (gPi X : ℝ) / ((gnorm q : ℝ) - 1)) * chenV w z *
        (sieveF (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)) +
          Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
            sieveHPlus (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ))) +
      ∑ d ∈ (gPrimaryBall ⌊D / (gnorm q : ℝ)⌋₊).filter
          (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z),
        |((((gPrimeBall X).filter (fun p => q ∣ w - p)).filter (fun p => d ∣ w - p)).card : ℝ) -
          (4 * (gPi X : ℝ) / ((gnorm q : ℝ) - 1)) / (gPhi d : ℝ)| := by
    intro q hq
    have hqa := (Finset.mem_filter.1 hq).1
    have hq_ge : z ≤ gnorm q := (Finset.mem_filter.1 hqa).2
    have hq_lt : gnorm q < y := by have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hqa).1).2; omega
    have hq_pos : (0 : ℝ) < (gnorm q : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q)
    have hz_le_Dq : (z : ℝ) ≤ D / (gnorm q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_lt.le) (Nat.cast_nonneg _)).trans hzy_le_D
    have hq10 : (10 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (by omega : 10 ≤ gnorm q)
    exact hsieve ((gPrimeBall X).filter (fun p => q ∣ w - p)) (fun p => w - p) (chenSiftPrimes w z)
      (4 * (gPi X : ℝ) / ((gnorm q : ℝ) - 1)) (D / (gnorm q : ℝ)) (z : ℝ)
      (div_nonneg (by positivity) (by linarith only [hq10]))
      (by exact_mod_cast (by omega : 2 ≤ z)) hz_le_Dq
      (fun p hp => by
        rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
        exact ⟨hpp, five_le_gnorm_of_not_dvd_even heven hpp hnd, by exact_mod_cast hlt.le⟩)
  have hsum_q := Finset.sum_le_sum hper_q
  rw [Finset.sum_add_distrib] at hsum_q
  -- Part A: Bound total remainder by 4 * C_bv * X / (log X)^20 via fiberwise grouping d' = primary (q * d)
  set Dq_set : GaussianInt → Finset GaussianInt := fun q =>
    (gPrimaryBall ⌊D / (gnorm q : ℝ)⌋₊).filter
      (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z)
  have hrem_tot : ∑ q ∈ Qw, ∑ d ∈ Dq_set q,
        |((((gPrimeBall X).filter (fun p => q ∣ w - p)).filter (fun p => d ∣ w - p)).card : ℝ) -
          (4 * (gPi X : ℝ) / ((gnorm q : ℝ) - 1)) / (gPhi d : ℝ)| ≤
      4 * (C_bv * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ)) := by
    rw [Finset.sum_sigma']
    set Pairs := Qw.sigma Dq_set
    set Target := (gPrimaryBall ⌊D⌋₊).filter (fun d' => IsCoprime w d')
    let φ : (Σ _ : GaussianInt, GaussianInt) → GaussianInt := fun s => primary (s.1 * s.2)
    have hmaps : ∀ s ∈ Pairs, φ s ∈ Target ∧
        |((((gPrimeBall X).filter (fun p => s.1 ∣ w - p)).filter (fun p => s.2 ∣ w - p)).card : ℝ) -
          (4 * (gPi X : ℝ) / ((gnorm s.1 : ℝ) - 1)) / (gPhi s.2 : ℝ)| =
        |(gPiCong X (φ s) w : ℝ) - 4 * (gPi X : ℝ) / (gPhi (φ s) : ℝ)| := by
      rintro ⟨q, d⟩ hs
      rcases Finset.mem_sigma.1 hs with ⟨hq, hd⟩
      have hqa := (Finset.mem_filter.1 hq).1
      have hq_nd : ¬ q ∣ w := (Finset.mem_filter.1 hq).2
      have hq_pp : IsPrimaryPrime q := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hqa).1).1
      have hq_ge : z ≤ gnorm q := (Finset.mem_filter.1 hqa).2
      have hq0 := isPrimary_ne_zero hq_pp.1
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hdpf⟩
      have hd_p : IsPrimary d := (mem_gPrimaryBall.1 hdb).1
      have hd_le : gnorm d ≤ ⌊D / (gnorm q : ℝ)⌋₊ := (mem_gPrimaryBall.1 hdb).2
      have hd0 := isPrimary_ne_zero hd_p
      have hq_pos : (0 : ℝ) < (gnorm q : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q)
      have hD_pos : 0 < D := by
        have h1 : (0 : ℝ) < (z : ℝ) * (y : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < z) (by omega : 0 < y)
        linarith only [h1, hzy_le_D]
      have hqd_gn : gnorm (primary (q * d)) ≤ ⌊D⌋₊ := by
        rw [gnorm_primary, gnorm_mul]
        refine Nat.le_floor ?_
        have hd_r : (gnorm d : ℝ) ≤ D / (gnorm q : ℝ) :=
          (by exact_mod_cast hd_le : (gnorm d : ℝ) ≤ (⌊D / (gnorm q : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (div_nonneg hD_pos.le hq_pos.le))
        rw [Nat.cast_mul]
        have hmul := mul_le_mul_of_nonneg_left hd_r hq_pos.le
        have heq : (gnorm q : ℝ) * (D / (gnorm q : ℝ)) = D := by field_simp [hq_pos.ne']
        linarith only [hmul, heq]
      have hcop_qd : gCoprime q d := ⟨hq0, hd0, Finset.disjoint_left.2 fun r hrq hrd => by
        rw [gPrimeFactors_prime hq_pp, Finset.mem_singleton] at hrq
        rcases hrq with rfl
        have hlt := ((mem_chenSiftPrimes (by omega)).1 (hdpf r hrd)).2.1
        omega⟩
      have hicop_qd : IsCoprime q d := (gCoprime_iff_isCoprime hq0 hd0).1 hcop_qd
      have hcop_w : IsCoprime w (primary (q * d)) := by
        have hqd0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hq0 hd0))
        refine (gCoprime_iff_isCoprime hw0 hqd0).1 ⟨hw0, hqd0, Finset.disjoint_right.2 fun r hrd hrw => ?_⟩
        rw [gPrimeFactors_primary, gPrimeFactors_mul hq0 hd0, gPrimeFactors_prime hq_pp,
          Finset.mem_union, Finset.mem_singleton] at hrd
        rcases hrd with rfl | hrd'
        · exact hq_nd (mem_gPrimeFactors.1 hrw).2.2
        · exact (Finset.mem_filter.1 (hdpf r hrd')).2 (mem_gPrimeFactors.1 hrw).2.2
      refine ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hq0 hd0), hqd_gn⟩, hcop_w⟩, ?_⟩
      have hcard_eq : (((gPrimeBall X).filter (fun p => q ∣ w - p)).filter (fun p => d ∣ w - p)).card =
          gPiCong X (primary (q * d)) w := by
        unfold gPiCong; congr 1; ext p
        simp only [Finset.mem_filter, and_assoc]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hqd1, hqd2⟩
          exact (primary_associated (q * d)).dvd_iff_dvd_left.2 (hicop_qd.mul_dvd hqd1 hqd2)
        · intro hdvd
          have h1 : q * d ∣ w - p := (primary_associated (q * d)).dvd_iff_dvd_left.1 hdvd
          exact ⟨dvd_trans (dvd_mul_right q d) h1, dvd_trans (dvd_mul_left d q) h1⟩
      have hphi_eq : (gPhi (primary (q * d)) : ℝ) = ((gnorm q : ℝ) - 1) * (gPhi d : ℝ) := by
        rw [gPhi_primary, gPhi_mul_of_gCoprime hcop_qd, gPhi_prime hq_pp.2, Nat.cast_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcard_eq, hphi_eq, div_div]
    have hcongr : ∑ s ∈ Pairs,
          |((((gPrimeBall X).filter (fun p => s.1 ∣ w - p)).filter (fun p => s.2 ∣ w - p)).card : ℝ) -
            (4 * (gPi X : ℝ) / ((gnorm s.1 : ℝ) - 1)) / (gPhi s.2 : ℝ)| =
        ∑ s ∈ Pairs, |(gPiCong X (φ s) w : ℝ) - 4 * (gPi X : ℝ) / (gPhi (φ s) : ℝ)| :=
      Finset.sum_congr rfl fun s hs => (hmaps s hs).2
    rw [hcongr, ← Finset.sum_fiberwise_of_maps_to (fun s hs => (hmaps s hs).1)]
    have hfib : ∀ m' ∈ Target,
        ∑ s ∈ Pairs.filter (fun s => φ s = m'), |(gPiCong X (φ s) w : ℝ) - 4 * (gPi X : ℝ) / (gPhi (φ s) : ℝ)| ≤
        4 * |(gPiCong X m' w : ℝ) - 4 * (gPi X : ℝ) / (gPhi m' : ℝ)| := by
      intro m' hm'
      have hsum_eq : ∑ s ∈ Pairs.filter (fun s => φ s = m'),
            |(gPiCong X (φ s) w : ℝ) - 4 * (gPi X : ℝ) / (gPhi (φ s) : ℝ)| =
          ((Pairs.filter (fun s => φ s = m')).card : ℝ) *
            |(gPiCong X m' w : ℝ) - 4 * (gPi X : ℝ) / (gPhi m' : ℝ)| := by
        have h1 : ∑ s ∈ Pairs.filter (fun s => φ s = m'),
              |(gPiCong X (φ s) w : ℝ) - 4 * (gPi X : ℝ) / (gPhi (φ s) : ℝ)| =
            ∑ _s ∈ Pairs.filter (fun s => φ s = m'),
              |(gPiCong X m' w : ℝ) - 4 * (gPi X : ℝ) / (gPhi m' : ℝ)| :=
          Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      -- Fiber cardinality ≤ 4 because s.1 ∈ (gPrimeFactors m').filter (z ≤ gnorm ·) determines s.2 uniquely!
      have hm'_p : IsPrimary m' := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1
      have hm'_le : gnorm m' ≤ ⌊D⌋₊ := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).2
      have hm'0 := isPrimary_ne_zero hm'_p
      have hfib_le_pf : (Pairs.filter (fun s => φ s = m')).card ≤
          ((gPrimeFactors m').filter (fun r => z ≤ gnorm r)).card := by
        refine Finset.card_le_card_of_injOn (fun s => s.1) ?_ ?_
        · rintro ⟨q, d⟩ hs
          simp only [Pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hs ⊢
          rcases hs with ⟨⟨hq, hd⟩, hφ⟩
          have hqa := (Finset.mem_filter.1 hq).1
          have hq_pp : IsPrimaryPrime q := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hqa).1).1
          have hq_ge : z ≤ gnorm q := (Finset.mem_filter.1 hqa).2
          have hqd : q ∣ m' := by
            rw [← hφ]; exact (primary_associated (q * d)).dvd_iff_dvd_right.2 (dvd_mul_right q d)
          exact ⟨mem_gPrimeFactors.2 ⟨hm'0, hq_pp, hqd⟩, hq_ge⟩
        · rintro ⟨q₁, d₁⟩ h1 ⟨q₂, d₂⟩ h2 hqeq
          simp only [Pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at h1 h2
          dsimp only at hqeq
          subst hqeq
          have hq0 : q₁ ≠ 0 := isPrimary_ne_zero (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h1.1.1).1).1).1.1
          have hd1_p : IsPrimary d₁ := (mem_gPrimaryBall.1 (Finset.mem_filter.1 h1.1.2).1).1
          have hd2_p : IsPrimary d₂ := (mem_gPrimaryBall.1 (Finset.mem_filter.1 h2.1.2).1).1
          have hass : Associated (q₁ * d₁) (q₁ * d₂) :=
            associated_iff_primary_eq.2 (h1.2.trans h2.2.symm)
          rcases hass with ⟨u, hu⟩
          have hd_ass : Associated d₁ d₂ := ⟨u, mul_left_cancel₀ hq0 (by rw [← mul_assoc]; exact hu)⟩
          have hd_eq : d₁ = d₂ := primary_unique hd1_p hd2_p hd_ass
          subst hd_eq; rfl
      have hpf_le4 : ((gPrimeFactors m').filter (fun r => z ≤ gnorm r)).card ≤ 4 := by
        set S := (gPrimeFactors m').filter (fun r => z ≤ gnorm r)
        have hsub_pf : S ⊆ gPrimeFactors m' := Finset.filter_subset _ _
        have hpow : z ^ S.card ≤ gnorm m' := by
          calc z ^ S.card = ∏ _r ∈ S, z := by simp
            _ ≤ ∏ r ∈ S, gnorm r := Finset.prod_le_prod' fun r hr => (Finset.mem_filter.1 hr).2
            _ ≤ ∏ r ∈ S, gnorm r ^ gVal m' r := Finset.prod_le_prod' fun r hr => by
                have hrm := mem_gPrimeFactors.1 (hsub_pf hr)
                have hv : 1 ≤ gVal m' r := (gVal_pos_iff hm'0 hrm.2.1.2).2 hrm.2.2
                calc gnorm r = gnorm r ^ 1 := (pow_one _).symm
                  _ ≤ gnorm r ^ gVal m' r := Nat.pow_le_pow_right (by have := gnorm_prime_ge_two hrm.2.1.2; omega) hv
            _ ≤ ∏ r ∈ gPrimeFactors m', gnorm r ^ gVal m' r := by
                rw [← Finset.prod_sdiff hsub_pf]
                have h1 : 1 ≤ ∏ r ∈ gPrimeFactors m' \ S, gnorm r ^ gVal m' r :=
                  Finset.one_le_prod' fun r hr =>
                    Nat.one_le_pow _ _ (by have := gnorm_prime_ge_two (mem_gPrimeFactors.1 (Finset.mem_sdiff.1 hr).1).2.1.2; omega)
                exact Nat.le_mul_of_pos_left _ h1
            _ = gnorm m' := (gnorm_eq_prod_gPrimeFactors hm'0).symm
        by_contra hgt; push Not at hgt
        have hge5 : z ^ 5 ≤ z ^ S.card := Nat.pow_le_pow_right (by omega) hgt
        omega
      exact_mod_cast (hfib_le_pf.trans hpf_le4)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hD_le_Bbv : (⌊D⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_bv := by
      have hD_nn : 0 ≤ D := by
        have hzy_pos : (0 : ℝ) < (z : ℝ) * (y : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < z) (by omega : 0 < y)
        linarith only [hzy_pos, hzy_le_D]
      refine (Nat.floor_le hD_nn).trans ?_
      dsimp only [D]
      have hlog1 : 1 ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlogX_pos _)
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
    exact hbv X (by omega) ⌊D⌋₊ hD_ge1 hD_le_X hD_le_Bbv w (by omega)
  -- Part B: Bound main sum over q ∈ Qw using sum_gPrimeAnnulus_comp_le!
  have hmain_sum : ∑ q ∈ Qw, (1 / ((gnorm q : ℝ) - 1)) *
        (sieveF (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)) +
          Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
            sieveHPlus (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ))) ≤
      (sieveConst / 4) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) := by
    have hD_pos : 0 < D := by
      have hzy_pos : (0 : ℝ) < (z : ℝ) * (y : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < z) (by omega : 0 < y)
      linarith only [hzy_pos, hzy_le_D]
    have hpt_q : ∀ q ∈ Qw,
        (1 / ((gnorm q : ℝ) - 1)) *
          (sieveF (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)) +
            Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
              sieveHPlus (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ))) ≤
        (sieveConst * (1 + 1 / 5000)) * ((1 / (gnorm q : ℝ)) * (1 / (4 - 8 * (Real.log (gnorm q : ℝ) / Real.log (X : ℝ))))) +
        (2 * sieveConst) * (1 / ((gnorm q : ℝ) ^ 2)) +
        (1 / 100000 : ℝ) * (1 / (gnorm q : ℝ) + 2 / ((gnorm q : ℝ) ^ 2)) := by
      intro q hq
      have hqa := (Finset.mem_filter.1 hq).1
      have hq_ge : z ≤ gnorm q := (Finset.mem_filter.1 hqa).2
      have hq_lt : gnorm q < y := by have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hqa).1).2; omega
      have hq_pos : (0 : ℝ) < (gnorm q : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q)
      have hq10 : (10 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (by omega : 10 ≤ gnorm q)
      set sq := Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)
      set tq := Real.log (gnorm q : ℝ) / Real.log (X : ℝ)
      have htq_lo : chenTLo ≤ tq := by
        dsimp only [tq]; rw [le_div_iff₀ hlogX_pos]
        have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _)
          (hXTLo_le_z.trans (by exact_mod_cast hq_ge : (z : ℝ) ≤ (gnorm q : ℝ)))
        rwa [Real.log_rpow hX_pos] at h
      have htq_hi : tq ≤ chenTHi := by
        dsimp only [tq]; rw [div_le_iff₀ hlogX_pos]
        have h := Real.log_le_log hq_pos ((by exact_mod_cast hq_lt.le : (gnorm q : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi)
        rwa [Real.log_rpow hX_pos] at h
      have h4m8 : (5 / 4 : ℝ) ≤ 4 - 8 * tq := by unfold chenTHi at htq_hi; linarith only [htq_hi]
      have hsq_eq : sq = Real.log D / Real.log (z : ℝ) - Real.log (gnorm q : ℝ) / Real.log (z : ℝ) := by
        dsimp only [sq]; rw [Real.log_div hD_pos.ne' hq_pos.ne', sub_div]
      have hsq_le3 : sq ≤ 3 := by
        rw [hsq_eq]
        have h1 : 1 ≤ Real.log (gnorm q : ℝ) / Real.log (z : ℝ) :=
          (one_le_div hlogz_pos).2 (Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hq_ge))
        linarith only [hs1_le, h1]
      have hsq_ge : (4 - 8 * tq) * (1 - 1 / 10000) ≤ sq := by
        rw [hsq_eq]
        have hdiv_le : Real.log (gnorm q : ℝ) / Real.log (z : ℝ) ≤ tq / (1 / 8 - 1 / 1000000) := by
          have hrew : tq / (1 / 8 - 1 / 1000000) = Real.log (gnorm q : ℝ) / ((1 / 8 - 1 / 1000000) * Real.log (X : ℝ)) := by
            dsimp only [tq]; field_simp [hlogX_pos.ne']
          rw [hrew]
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith only [hq10]))
            (by linarith only [hlogX_pos]) hlogz_ge
        have htq_le1 : tq ≤ 1 / 3 + 1 / 1000 := by unfold chenTHi at htq_hi; linarith only [htq_hi]
        have htq_nn : 0 ≤ tq := by unfold chenTLo at htq_lo; linarith only [htq_lo]
        have h8tq : tq / (1 / 8 - 1 / 1000000 : ℝ) ≤ 8 * tq + 4 / 100000 := by
          have hrew : tq / (1 / 8 - 1 / 1000000 : ℝ) = (1 / (1 / 8 - 1 / 1000000 : ℝ)) * tq := by ring
          have hnum : (1 / (1 / 8 - 1 / 1000000 : ℝ) : ℝ) ≤ 8 + 1 / 10000 := by norm_num
          nlinarith only [hrew, hnum, htq_le1, htq_nn]
        linarith only [hs1_ge, hdiv_le, h8tq, h4m8]
      have hsq_ge1 : 1 ≤ sq := by nlinarith only [hsq_ge, h4m8]
      have hF_eq : sieveF sq = sieveConst / sq := sieveF_Icc_one_three hsq_ge1 hsq_le3
      have hinv_sq : 1 / sq ≤ (1 + 1 / 5000) * (1 / (4 - 8 * tq)) := by
        have h1 : 1 / sq ≤ 1 / ((4 - 8 * tq) * (1 - 1 / 10000)) :=
          one_div_le_one_div_of_le (by linarith only [h4m8]) hsq_ge
        have h2 : 1 / ((4 - 8 * tq) * (1 - 1 / 10000)) = (1 / (1 - 1 / 10000)) * (1 / (4 - 8 * tq)) := by
          rw [mul_comm (4 - 8 * tq), one_div_mul_one_div]
        have h3 : (1 / (1 - 1 / 10000) : ℝ) ≤ 1 + 1 / 5000 := by norm_num
        have hnn : 0 ≤ 1 / (4 - 8 * tq) := by positivity
        nlinarith only [h1, h2, h3, hnn]
      have hF_le : sieveF sq ≤ sieveConst * (1 + 1 / 5000) * (1 / (4 - 8 * tq)) := by
        rw [hF_eq, div_eq_mul_inv, ← one_div]
        have hmul := mul_le_mul_of_nonneg_left hinv_sq (by linarith only [sieveConst_bounds.1])
        linarith only [hmul]
      have hF_le_sc : sieveF sq ≤ sieveConst := by
        rw [hF_eq]; exact div_le_self (by linarith only [sieveConst_bounds.1]) hsq_ge1
      have hDq_log_ge : Real.log (X : ℝ) / 8 ≤ Real.log (D / (gnorm q : ℝ)) := by
        have h1 : D / (y : ℝ) ≤ D / (gnorm q : ℝ) :=
          div_le_div_of_nonneg_left hD_pos.le hq_pos (by exact_mod_cast hq_lt.le)
        exact hlogDy.trans (Real.log_le_log (div_pos hD_pos (by exact_mod_cast (by omega : 0 < y))) h1)
      have herr_q : Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus sq ≤ 1 / 100000 := by
        have hH_le3 : sieveHPlus sq ≤ 3 := by
          unfold sieveHPlus
          rw [if_pos hsq_le3]
          have hdiv3 : 3 / sq ≤ 3 := div_le_self (by norm_num) hsq_ge1
          have he3 : Real.exp (-3) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
          nlinarith only [hdiv3, he3, Real.exp_pos (-3 : ℝ)]
        have hrp : (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
          rw [Real.rpow_neg (by linarith only [hDq_log_ge, hlogX_pos]), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hDq_log_ge (by norm_num))
        have h1 : Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus sq ≤
            3 * Cs * (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_left hH_le3
            (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
              (Real.rpow_nonneg (by linarith only [hDq_log_ge, hlogX_pos] : 0 ≤ Real.log (D / (gnorm q : ℝ))) (-(1 / 10 : ℝ))))
          have hb := mul_le_mul_of_nonneg_left hrp (by linarith only [hCs] : 0 ≤ Cs)
          nlinarith only [ha, hb]
        exact h1.trans hCs_err
      have hinv_split : 1 / ((gnorm q : ℝ) - 1) ≤ 1 / (gnorm q : ℝ) + 2 / ((gnorm q : ℝ) ^ 2) := by
        have hdiff : 1 / ((gnorm q : ℝ) - 1) - 1 / (gnorm q : ℝ) = 1 / ((gnorm q : ℝ) * ((gnorm q : ℝ) - 1)) := by
          field_simp [hq_pos.ne', (show (gnorm q : ℝ) - 1 ≠ 0 by linarith only [hq10])]; ring
        have h2 : 1 / ((gnorm q : ℝ) * ((gnorm q : ℝ) - 1)) ≤ 2 / ((gnorm q : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by nlinarith only [hq10]) (by positivity)]; nlinarith only [hq10]
        linarith only [hdiff, h2]
      have hF_nn : 0 ≤ sieveF sq := by rw [hF_eq]; exact div_nonneg (by linarith only [sieveConst_bounds.1]) (by linarith only [hsq_ge1])
      have h1 : (1 / ((gnorm q : ℝ) - 1)) * sieveF sq ≤
          (1 / (gnorm q : ℝ)) * (sieveConst * (1 + 1 / 5000) * (1 / (4 - 8 * tq))) +
          (2 / ((gnorm q : ℝ) ^ 2)) * sieveConst := by
        have ha := mul_le_mul_of_nonneg_right hinv_split hF_nn
        have hb := mul_le_mul_of_nonneg_left hF_le (by positivity : (0 : ℝ) ≤ 1 / (gnorm q : ℝ))
        have hc := mul_le_mul_of_nonneg_left hF_le_sc (by positivity : (0 : ℝ) ≤ 2 / ((gnorm q : ℝ) ^ 2))
        linarith only [ha, hb, hc]
      have h2 : (1 / ((gnorm q : ℝ) - 1)) * (Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus sq) ≤
          (1 / 100000 : ℝ) * (1 / (gnorm q : ℝ) + 2 / ((gnorm q : ℝ) ^ 2)) := by
        have ha := mul_le_mul_of_nonneg_left herr_q (div_nonneg zero_le_one (by linarith only [hq10] : 0 ≤ (gnorm q : ℝ) - 1))
        have hb := mul_le_mul_of_nonneg_left hinv_split (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        have hcomm : (1 / ((gnorm q : ℝ) - 1)) * (1 / 100000 : ℝ) = (1 / 100000 : ℝ) * (1 / ((gnorm q : ℝ) - 1)) := mul_comm _ _
        linarith only [ha, hb, hcomm]
      have hrew1 : (1 / (gnorm q : ℝ)) * (sieveConst * (1 + 1 / 5000) * (1 / (4 - 8 * tq))) =
          (sieveConst * (1 + 1 / 5000)) * ((1 / (gnorm q : ℝ)) * (1 / (4 - 8 * tq))) := by ring
      have hrew2 : (2 / ((gnorm q : ℝ) ^ 2)) * sieveConst = (2 * sieveConst) * (1 / ((gnorm q : ℝ) ^ 2)) := by ring
      linarith only [h1, h2, hrew1, hrew2]
    -- Sum hpt_q over Qw ⊆ gPrimeAnnulus z y
    have hsum1 : ∑ q ∈ Qw, (1 / ((gnorm q : ℝ) - 1)) *
          (sieveF (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)) +
            Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
              sieveHPlus (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ))) ≤
        (sieveConst * (1 + 1 / 5000)) *
          ∑ q ∈ gPrimeAnnulus z y, (1 / (gnorm q : ℝ)) * (1 / (4 - 8 * (Real.log (gnorm q : ℝ) / Real.log (X : ℝ)))) +
        (2 * sieveConst + 2 / 100000) * ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / ((gnorm q : ℝ) ^ 2) +
        (1 / 100000 : ℝ) * ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q : ℝ) := by
      refine (Finset.sum_le_sum hpt_q).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      have hsub_ann : Qw ⊆ gPrimeAnnulus z y := Finset.filter_subset _ _
      have hsA : ∑ q ∈ Qw, (1 / (gnorm q : ℝ)) * (1 / (4 - 8 * (Real.log (gnorm q : ℝ) / Real.log (X : ℝ)))) ≤
          ∑ q ∈ gPrimeAnnulus z y, (1 / (gnorm q : ℝ)) * (1 / (4 - 8 * (Real.log (gnorm q : ℝ) / Real.log (X : ℝ)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ann fun q hq _ => by
          have hq_lt : gnorm q < y := by have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hq).1).2; omega
          have hq_pos : (0 : ℝ) < (gnorm q : ℝ) := by have := (Finset.mem_filter.1 hq).2; exact_mod_cast (by omega : 0 < gnorm q)
          have ht_hi : Real.log (gnorm q : ℝ) / Real.log (X : ℝ) ≤ chenTHi := by
            rw [div_le_iff₀ hlogX_pos]
            have h := Real.log_le_log hq_pos ((by exact_mod_cast hq_lt.le : (gnorm q : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi)
            rwa [Real.log_rpow hX_pos] at h
          have hden : 0 < 4 - 8 * (Real.log (gnorm q : ℝ) / Real.log (X : ℝ)) := by unfold chenTHi at ht_hi; linarith only [ht_hi]
          exact mul_nonneg (by positivity) (div_nonneg zero_le_one hden.le)
      have hsB : ∑ q ∈ Qw, (1 : ℝ) / ((gnorm q : ℝ) ^ 2) ≤ ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / ((gnorm q : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ann fun _ _ _ => by positivity
      have hsC : ∑ q ∈ Qw, (1 : ℝ) / (gnorm q : ℝ) ≤ ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ann fun _ _ _ => by positivity
      have hsB' : ∑ q ∈ Qw, (2 : ℝ) / ((gnorm q : ℝ) ^ 2) = 2 * ∑ q ∈ Qw, (1 : ℝ) / ((gnorm q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsB']
      have hsc_nn : 0 ≤ sieveConst := by linarith only [sieveConst_bounds.1]
      have hm1 := mul_le_mul_of_nonneg_left hsA (by linarith only [hsc_nn] : 0 ≤ sieveConst * (1 + 1 / 5000))
      have hm2 := mul_le_mul_of_nonneg_left hsB (by linarith only [hsc_nn] : 0 ≤ 2 * sieveConst + 2 / 100000)
      have hm3 := mul_le_mul_of_nonneg_left hsC (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      linarith only [hm1, hm2, hm3]
    -- Apply sum_gPrimeAnnulus_comp_le to f₂(t) = 1 / (4 - 8 * t) on [chenTLo, chenTHi] with M = 20000!
    have hbuck2 := hbuck (X : ℝ) chenTLo chenTHi 1 8 20000 z y hExp2
      (by unfold chenTLo; norm_num) (by unfold chenTLo chenTHi; norm_num) h2_le_XTLo hXTLo_le_z hy_le_XTHi
      (by norm_num) (by norm_num) (by norm_num) (fun t => 1 / (4 - 8 * t))
      (fun t ht => by
        have hden : (1 : ℝ) ≤ 4 - 8 * t := by unfold chenTHi at ht; linarith only [ht.2]
        exact ⟨div_nonneg zero_le_one (by linarith only [hden]), div_le_one_of_le₀ hden (by linarith only [hden])⟩)
      (fun x hx y' hy' => by
        have hx1 : (1 : ℝ) ≤ 4 - 8 * x := by unfold chenTHi at hx; linarith only [hx.2]
        have hy1 : (1 : ℝ) ≤ 4 - 8 * y' := by unfold chenTHi at hy'; linarith only [hy'.2]
        have hdiff : 1 / (4 - 8 * x) - 1 / (4 - 8 * y') = 8 * (x - y') / ((4 - 8 * x) * (4 - 8 * y')) := by
          field_simp [(show 4 - 8 * x ≠ 0 by linarith only [hx1]), (show 4 - 8 * y' ≠ 0 by linarith only [hy1])]; ring
        rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (show 0 < (4 - 8 * x) * (4 - 8 * y') by nlinarith only [hx1, hy1])]
        exact div_le_self (by positivity) (by nlinarith only [hx1, hy1]))
    have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 1 := by
      have hexp : chenTHi / chenTLo ≤ Real.exp 1 := by
        unfold chenTHi chenTLo; have := Real.exp_one_gt_d9; linarith only [this]
      have h := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp
      rwa [Real.log_exp] at h
    have hbuck_num : 2 * 8 * ((chenTHi - chenTLo) / (20000 : ℝ)) * Real.log (chenTHi / chenTLo) ≤ 2 / 10000 := by
      have h1 : 2 * 8 * ((chenTHi - chenTLo) / (20000 : ℝ)) ≤ 2 / 10000 := by unfold chenTLo chenTHi; norm_num
      have hnn : 0 ≤ 2 * 8 * ((chenTHi - chenTLo) / (20000 : ℝ)) := by unfold chenTLo chenTHi; norm_num
      have h2 := mul_le_mul_of_nonneg_left hlog_ra hnn
      linarith only [h1, h2]
    have hbuck_tot : ∑ q ∈ gPrimeAnnulus z y, (1 / (gnorm q : ℝ)) * (1 / (4 - 8 * (Real.log (gnorm q : ℝ) / Real.log (X : ℝ)))) ≤
        (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 10000 := by
      simp only [Nat.cast_ofNat] at hbuck2
      linarith only [hbuck2, hbuck_num, hbuck_err]
    -- Bound the 1/N^2 and 1/N sums on gPrimeAnnulus z y
    have hsq_tot : ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / ((gnorm q : ℝ) ^ 2) ≤ 1 / 100000 := by
      have h1 := sum_gPrimeAnnulus_inv_sq_le z y (by omega) (by omega)
      have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by
        have hz_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
        have hz_pos : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
        linarith only [hz_sub, hz_pos]
      have h2 : 80 / (z : ℝ) ≤ 160 / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) := by
        have h3 : 80 / (z : ℝ) ≤ 80 / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hz_ge_half
        have h4 : 80 / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) ≤ 160 / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h3, h4]
      exact h1.trans (h2.trans hsq_err)
    have hinv_tot : ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q : ℝ) ≤ 2 := by
      have hm := (abs_le.1 (hmert z y (by omega) (by omega))).2
      have hlogy_le : Real.log (y : ℝ) ≤ chenTHi * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le_XTHi
        rwa [Real.log_rpow hX_pos] at h
      have hratio : Real.log (y : ℝ) / Real.log (z : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hlogz_pos]; unfold chenTHi at hlogy_le; nlinarith only [hlogy_le, hlogz_ge, hlogX_pos]
      have hlog3 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ 3 / 2 := by
        have h1 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ Real.log 3 :=
          Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < y))) hlogz_pos) hratio
        have h2 : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
          have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          norm_num at h; linarith only [h]
        have h3 := Real.log_le_log (by norm_num) h2
        rw [Real.log_exp] at h3; linarith only [h1, h3]
      have hCm_le : C_m / Real.log (z : ℝ) ≤ 1 / 10 :=
        (div_le_div_of_nonneg_left hCm.le (by linarith only [hlogX_pos]) hlogz_ge).trans hCm_err
      linarith only [hm, hlog3, hCm_le]
    have hI2_le : ∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t ≤ 1 := by
      have h4 := chen_term2_integral_eq
      have hlog_le : Real.log ((chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo))) ≤ 4 := by
        have h1 : (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) ≤ 7 := by
          unfold chenTLo chenTHi; norm_num
        have h2 : (7 : ℝ) ≤ Real.exp 4 := by
          have h := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          norm_num at h; linarith only [h]
        have h3 := Real.log_le_log (by unfold chenTLo chenTHi; norm_num) (h1.trans h2)
        rwa [Real.log_exp] at h3
      linarith only [h4, hlog_le]
    have hsc_lo := sieveConst_bounds.1
    have hsc_hi := sieveConst_bounds.2
    have h1 := mul_le_mul_of_nonneg_left hbuck_tot (by linarith only [hsc_lo] : 0 ≤ sieveConst * (1 + 1 / 5000))
    have h2 := mul_le_mul_of_nonneg_left hsq_tot (by linarith only [hsc_lo] : 0 ≤ 2 * sieveConst + 2 / 100000)
    have h3 := mul_le_mul_of_nonneg_left hinv_tot (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    nlinarith only [hsum1, h1, h2, h3, hI2_le, hsc_lo, hsc_hi]
  -- Combine Part A and Part B with factor (1/2)
  have hV_nn : 0 ≤ chenV w z := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, hnd⟩
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast five_le_gnorm_of_not_dvd_even heven hpp hnd
    have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    linarith only [h1]
  have hfac_pull : ∑ q ∈ Qw, (4 * (gPi X : ℝ) / ((gnorm q : ℝ) - 1)) * chenV w z *
        (sieveF (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)) +
          Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
            sieveHPlus (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ))) =
      (4 * (gPi X : ℝ)) * chenV w z *
        ∑ q ∈ Qw, (1 / ((gnorm q : ℝ) - 1)) *
          (sieveF (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ)) +
            Cs * (Real.log (D / (gnorm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
              sieveHPlus (Real.log (D / (gnorm q : ℝ)) / Real.log (z : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfac_pull] at hsum_q
  dsimp only [Dq_set] at hrem_tot
  have hmain_mul := mul_le_mul_of_nonneg_left hmain_sum (mul_nonneg (by positivity) hV_nn)
  have htot : ∑ q ∈ Qw, ((((gPrimeBall X).filter (fun p => q ∣ w - p)).filter
        (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card : ℝ) ≤
      (4 * (gPi X : ℝ)) * chenV w z *
        ((sieveConst / 4) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
      4 * (C_bv * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ)) :=
    hsum_q.trans (by gcongr)
  have hhalf : (1 / 2 : ℝ) * ((4 * (gPi X : ℝ)) * chenV w z *
      ((sieveConst / 4) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
      4 * (C_bv * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ))) =
    (4 * (gPi X : ℝ)) * chenV w z *
      ((sieveConst / 8) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
    (2 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by ring
  change (1 / 2 : ℝ) * (∑ q ∈ Qw, ((((gPrimeBall X).filter (fun p => q ∣ w - p)).filter
    (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card : ℝ)) ≤ _
  nlinarith only [htot, hhalf]

/-! ### Part 3: Term 3 Bilinear Total Upper Bound and Sieve Upper Bound -/

/-- Elementary upper bound `∫_{chenTLo}^{chenTHi} chenOuterFn t / t ≤ 1` deduced from `chen_integral_margin`. -/
private lemma chen_outer_integral_le_one :
    ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := by
  have hmar := chen_integral_margin
  have hlog9_le : Real.log (9 : ℝ) ≤ 23 / 10 := by
    have h1 : (9 : ℝ) ≤ Real.exp (23 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (23 / 10 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith only [h]
    have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
  have hI2_ge : (17 / 10 : ℝ) ≤ 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) := by
    rw [chen_term2_integral_eq]
    have hexp : Real.exp (17 / 10 : ℝ) ≤ (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) := by
      have hb := Real.exp_bound (x := (17 / 20 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      norm_num at hup
      have hsq : Real.exp (17 / 10 : ℝ) = (Real.exp (17 / 20 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      have hsq_le : (Real.exp (17 / 20 : ℝ)) ^ 2 ≤ (24 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hup]) 2
      have hrat : (24 / 10 : ℝ) ^ 2 ≤ (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) := by
        unfold chenTLo chenTHi; norm_num
      linarith only [hsq, hsq_le, hrat]
    have h := Real.log_le_log (Real.exp_pos _) hexp; rwa [Real.log_exp] at h
  linarith only [hmar, hlog9_le, hI2_ge]

/-- Inner sum bound for Chen's bilinear total: for each `q₁ ∈ gPrimeAnnulus z y`,
`∑_{y ≤ N(q₂) ≤ √(Xtilde / N(q₁))} gPi(Xtilde / (N(q₁) N(q₂))) ≤ (1 + 1/2500) (Xtilde / log Xtilde) * (1 / N(q₁)) * (chenOuterFn t₁ + 1/1000)`. -/
private lemma chen_bilin_inner_bound {C_pi C_b : ℝ}
    (hCpi : 0 < C_pi) (hpi : ∀ X : ℕ, 3 ≤ X → |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| ≤ C_pi * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
    (hCb : 1 ≤ C_b)
    (hbuck : ∀ (Y a b F_max L : ℝ) (M w_lo w_hi : ℕ),
      Real.exp 2 ≤ Y → 0 < a → a ≤ b → 2 ≤ Y ^ a → Y ^ a ≤ (w_lo : ℝ) → (w_hi : ℝ) ≤ Y ^ b →
      1 ≤ M → 0 ≤ F_max → 0 ≤ L → ∀ f : ℝ → ℝ,
      (∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ F_max) →
      (∀ x ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, |f x - f y'| ≤ L * |x - y'|) →
      ∑ p ∈ gPrimeAnnulus w_lo w_hi, (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) ≤
        (∫ t in a..b, f t / t) + 2 * L * ((b - a) / (M : ℝ)) * Real.log (b / a) +
        (M : ℝ) * (F_max + L * ((b - a) / (M : ℝ))) * (C_b / (a * Real.log Y)))
    {X Xtilde z y : ℕ}
    (hz10 : 10 ≤ z) (hz_lt_y : z < y)
    (hX_le_Xt : X ≤ Xtilde) (hExp2 : Real.exp 2 ≤ (X : ℝ))
    (hy_le_XTHi : (y : ℝ) ≤ (X : ℝ) ^ chenTHi)
    (hXtTLo_le_z : (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ))
    (hy_le_XtTHi : (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi)
    (hXtULo_le_y : (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ))
    (h2_le_XtULo : 2 ≤ (Xtilde : ℝ) ^ chenULo)
    (hpi_in_err : C_pi / (Real.log (X : ℝ) / 5) ≤ 1 / 10000)
    (hN3_err : 1 / ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ≤ 1 / 100000)
    (hbuck_in_err : (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log (X : ℝ))) ≤ 1 / 10000)
    (hsqrt_q : ∀ q : ℕ, z ≤ q → q < y →
      (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000))
    {q₁ : GaussianInt} (hq₁ : q₁ ∈ gPrimeAnnulus z y) :
    ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
        (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
    (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
      ((1 / (gnorm q₁ : ℝ)) * (chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast hX_le_Xt
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hExp2_Xt : Real.exp 2 ≤ (Xtilde : ℝ) := hExp2.trans hXt_ge_X
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) := Real.log_le_log hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos hlogXt_ge
  have hq₁_ge : z ≤ gnorm q₁ := (Finset.mem_filter.1 hq₁).2
  have hq₁_lt : gnorm q₁ < y := by have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hq₁).1).2; omega
  have hq₁_pos : (0 : ℝ) < (gnorm q₁ : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q₁)
  set t₁ : ℝ := Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)
  have ht₁_lo : chenTLo ≤ t₁ := by
    dsimp only [t₁]; rw [le_div_iff₀ hlogXt_pos]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hXt_pos _)
      (hXtTLo_le_z.trans (by exact_mod_cast hq₁_ge : (z : ℝ) ≤ (gnorm q₁ : ℝ)))
    rwa [Real.log_rpow hXt_pos] at h
  have ht₁_hi : t₁ ≤ chenTHi := by
    dsimp only [t₁]; rw [div_le_iff₀ hlogXt_pos]
    have h := Real.log_le_log hq₁_pos ((by exact_mod_cast hq₁_lt.le : (gnorm q₁ : ℝ) ≤ (y : ℝ)).trans hy_le_XtTHi)
    rwa [Real.log_rpow hXt_pos] at h
  have h1mt₁ : 1 / 2 ≤ 1 - t₁ := by unfold chenTHi at ht₁_hi; linarith only [ht₁_hi]
  set w₂ := ⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1
  by_cases hemp : w₂ ≤ y
  · have hempty : gPrimeAnnulus y w₂ = ∅ := by
      ext q₂; simp only [gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpp, h1⟩, h2⟩; have := gnorm_prime_ge_two hpp.2; omega
    rw [hempty, Finset.sum_empty]
    have houter_nn : 0 ≤ chenOuterFn t₁ := by
      unfold chenOuterFn
      have h1 : 1 ≤ (1 - t₁ - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht₁_hi]
      exact div_nonneg (Real.log_nonneg h1) (by linarith only [h1mt₁])
    have hnn : 0 ≤ chenOuterFn t₁ + 1 / 1000 := by linarith only [houter_nn]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hnn)
  have hterm_q₂ : ∀ q₂ ∈ gPrimeAnnulus y w₂,
      (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
      (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
        ((1 / (gnorm q₂ : ℝ)) * (1 / (1 - t₁ - Real.log (gnorm q₂ : ℝ) / Real.log (Xtilde : ℝ)))) := by
    intro q₂ hq₂
    have hq₂_ge : y ≤ gnorm q₂ := (Finset.mem_filter.1 hq₂).2
    have hq₂_le_fl : gnorm q₂ ≤ ⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ := by
      have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hq₂).1).2; omega
    have hq₂_le_sq : (gnorm q₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) :=
      (by exact_mod_cast hq₂_le_fl : (gnorm q₂ : ℝ) ≤ (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hq₂_pos : (0 : ℝ) < (gnorm q₂ : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q₂)
    set t₂ : ℝ := Real.log (gnorm q₂ : ℝ) / Real.log (Xtilde : ℝ)
    have ht₂_le : t₂ ≤ (1 - t₁) / 2 := by
      dsimp only [t₂, t₁]
      rw [div_le_iff₀ hlogXt_pos]
      have h1 := Real.log_le_log hq₂_pos hq₂_le_sq
      rw [Real.log_sqrt (by positivity), Real.log_div hXt_pos.ne' hq₁_pos.ne'] at h1
      have hrew : (1 - Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) / 2 * Real.log (Xtilde : ℝ) =
          (Real.log (Xtilde : ℝ) - Real.log (gnorm q₁ : ℝ)) / 2 := by field_simp [hlogXt_pos.ne']
      linarith only [h1, hrew]
    have hden_ge : 1 / 4 ≤ 1 - t₁ - t₂ := by linarith only [h1mt₁, ht₂_le]
    set R₃ : ℝ := (Xtilde : ℝ) / ((gnorm q₁ : ℝ) * (gnorm q₂ : ℝ))
    set N₃ : ℕ := Xtilde / (gnorm q₁ * gnorm q₂)
    have hR₃_ge : (X : ℝ) ^ (1 / 4 : ℝ) ≤ R₃ := by
      have h1 : (gnorm q₁ : ℝ) * (gnorm q₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hq₂_le_sq hq₁_pos.le
        have heq : (gnorm q₁ : ℝ) * Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) =
            Real.sqrt ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) := by
          rw [Real.sqrt_div hXt_pos.le, Real.sqrt_mul hXt_pos.le]
          have hsq := Real.mul_self_sqrt hq₁_pos.le
          field_simp [(Real.sqrt_pos.2 hq₁_pos).ne']; nlinarith only [hsq]
        linarith only [h, heq]
      have h2 : Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) ≤ R₃ := by
        dsimp only [R₃]
        rw [le_div_iff₀ (mul_pos hq₁_pos hq₂_pos)]
        have hsq : Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) * Real.sqrt ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) = (Xtilde : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have heq : (Xtilde : ℝ) / (gnorm q₁ : ℝ) * ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) = (Xtilde : ℝ) ^ 2 := by
            field_simp [hq₁_pos.ne']
          rw [heq, Real.sqrt_sq hXt_pos.le]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ((Xtilde : ℝ) / (gnorm q₁ : ℝ)))
        linarith only [hmul, hsq]
      have h3 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) := by
        rw [Real.le_sqrt (Real.rpow_nonneg hX_pos.le _) (by positivity), le_div_iff₀ hq₁_pos]
        have hsq : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        rw [hsq]
        have h4 : (X : ℝ) ^ (1 / 2 : ℝ) * (gnorm q₁ : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ chenTHi :=
          mul_le_mul_of_nonneg_left ((by exact_mod_cast hq₁_lt.le : (gnorm q₁ : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi) (by positivity)
        rw [← Real.rpow_add hX_pos] at h4
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]) hExp2
        have h5 : (X : ℝ) ^ ((1 / 2 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by unfold chenTHi; norm_num)
        rw [Real.rpow_one] at h5
        exact h4.trans (h5.trans hXt_ge_X)
      exact h3.trans h2
    have hN₃_le : (N₃ : ℝ) ≤ R₃ := by
      dsimp only [N₃, R₃]
      rw [le_div_iff₀ (mul_pos hq₁_pos hq₂_pos)]
      exact_mod_cast Nat.div_mul_le_self Xtilde (gnorm q₁ * gnorm q₂)
    have hN₃_ge_sub : R₃ - 1 ≤ (N₃ : ℝ) := by
      dsimp only [N₃, R₃]
      have hlt : Xtilde < (Xtilde / (gnorm q₁ * gnorm q₂) + 1) * (gnorm q₁ * gnorm q₂) := by
        have := Nat.lt_div_mul_add (a := Xtilde) (Nat.mul_pos (by omega : 0 < gnorm q₁) (by omega : 0 < gnorm q₂))
        linarith only [this]
      have hlt_r : (Xtilde : ℝ) < ((Xtilde / (gnorm q₁ * gnorm q₂) : ℕ) + 1 : ℝ) * ((gnorm q₁ : ℝ) * (gnorm q₂ : ℝ)) := by
        exact_mod_cast hlt
      have hdiv := (div_lt_iff₀ (mul_pos hq₁_pos hq₂_pos)).2 hlt_r
      linarith only [hdiv]
    have hX14_big : (100000 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≥ 100000 := by
        have hpos : 0 < (X : ℝ) ^ (1 / 4 : ℝ) / 2 := by positivity
        rw [ge_iff_le]
        have := (div_le_iff₀ hpos).1 hN3_err; linarith only [this]
      linarith only [h1]
    have hN₃_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (N₃ : ℝ) := by linarith only [hR₃_ge, hN₃_ge_sub, hX14_big]
    have hN₃_ge3 : 3 ≤ N₃ := by
      have : (3 : ℝ) ≤ (N₃ : ℝ) := by linarith only [hN₃_ge_half, hX14_big]
      exact_mod_cast this
    have hN₃_pos : (0 : ℝ) < (N₃ : ℝ) := by exact_mod_cast (by omega : 0 < N₃)
    have hR₃_pos : 0 < R₃ := by linarith only [hR₃_ge, hX14_big]
    have hlogR₃ : Real.log R₃ = (1 - t₁ - t₂) * Real.log (Xtilde : ℝ) := by
      dsimp only [R₃, t₁, t₂]
      rw [Real.log_div hXt_pos.ne' (mul_pos hq₁_pos hq₂_pos).ne', Real.log_mul hq₁_pos.ne' hq₂_pos.ne']
      field_simp [hlogXt_pos.ne']; ring
    have hlogN₃_ge : (1 - 1 / 100000) * Real.log R₃ ≤ Real.log (N₃ : ℝ) := by
      have hdiff : Real.log R₃ - Real.log (N₃ : ℝ) ≤ 1 / (N₃ : ℝ) := by
        rw [← Real.log_div hR₃_pos.ne' hN₃_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hR₃_pos hN₃_pos)
        have h2 : R₃ / (N₃ : ℝ) - 1 ≤ 1 / (N₃ : ℝ) := by
          rw [sub_le_iff_le_add, div_add_one hN₃_pos.ne', div_le_div_iff_of_pos_right hN₃_pos]
          linarith only [hN₃_ge_sub]
        linarith only [h1, h2]
      have hinv : 1 / (N₃ : ℝ) ≤ 1 / 100000 :=
        (one_div_le_one_div_of_le (by positivity) hN₃_ge_half).trans hN3_err
      have hlogR₃_ge1 : 1 ≤ Real.log R₃ := by
        rw [hlogR₃]
        have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by
          have h1 := Real.log_le_log (by norm_num) hX14_big
          rw [Real.log_rpow hX_pos] at h1
          have h2 : (1 : ℝ) ≤ Real.log 100000 := by
            have he : Real.exp 1 ≤ 100000 := by have := Real.exp_one_lt_d9; linarith only [this]
            have := Real.log_le_log (Real.exp_pos 1) he; rwa [Real.log_exp] at this
          linarith only [h1, h2]
        nlinarith only [hden_ge, hlogXt_ge, hlogX_ge4]
      nlinarith only [hdiff, hinv, hlogR₃_ge1]
    have hlogN₃_ge5 : Real.log (X : ℝ) / 5 ≤ Real.log (N₃ : ℝ) := by
      have h1 : (1 - 1 / 100000) * ((1 / 4) * Real.log (X : ℝ)) ≤ (1 - 1 / 100000) * Real.log R₃ := by
        rw [hlogR₃]; nlinarith only [hden_ge, hlogXt_ge, hlogX_pos]
      nlinarith only [hlogN₃_ge, h1, hlogX_pos]
    have hlogN₃_pos : 0 < Real.log (N₃ : ℝ) := by linarith only [hlogN₃_ge5, hlogX_pos]
    have hpi_bd := (abs_le.1 (hpi N₃ hN₃_ge3)).2
    have hpi_le : (gPi N₃ : ℝ) ≤ (1 + 1 / 10000) * ((N₃ : ℝ) / Real.log (N₃ : ℝ)) := by
      have h1 : C_pi * (N₃ : ℝ) / (Real.log (N₃ : ℝ)) ^ 2 = (C_pi / Real.log (N₃ : ℝ)) * ((N₃ : ℝ) / Real.log (N₃ : ℝ)) := by ring
      have h2 : C_pi / Real.log (N₃ : ℝ) ≤ 1 / 10000 :=
        (div_le_div_of_nonneg_left hCpi.le (by positivity) hlogN₃_ge5).trans hpi_in_err
      have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg hN₃_pos.le hlogN₃_pos.le)
      linarith only [hpi_bd, h1, h3]
    have hdiv_le : (N₃ : ℝ) / Real.log (N₃ : ℝ) ≤ (1 / (1 - 1 / 100000)) * (R₃ / Real.log R₃) := by
      have hlogR₃_pos : 0 < Real.log R₃ := by rw [hlogR₃]; exact mul_pos (by linarith only [hden_ge]) hlogXt_pos
      have h1 : (N₃ : ℝ) / Real.log (N₃ : ℝ) ≤ R₃ / ((1 - 1 / 100000) * Real.log R₃) :=
        div_le_div₀ hR₃_pos.le hN₃_le (mul_pos (by norm_num) hlogR₃_pos) hlogN₃_ge
      have h2 : R₃ / ((1 - 1 / 100000) * Real.log R₃) = (1 / (1 - 1 / 100000)) * (R₃ / Real.log R₃) := by ring
      linarith only [h1, h2]
    have hR₃_rew : R₃ / Real.log R₃ =
        ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
          ((1 / (gnorm q₂ : ℝ)) * (1 / (1 - t₁ - t₂))) := by
      rw [hlogR₃]; dsimp only [R₃]
      have hden0 : 1 - t₁ - t₂ ≠ 0 := by linarith only [hden_ge]
      field_simp [hq₁_pos.ne', hq₂_pos.ne', hlogXt_pos.ne', hden0]
    have hcoef_le : (1 + 1 / 10000 : ℝ) * (1 / (1 - 1 / 100000 : ℝ)) ≤ 1 + 1 / 2500 := by norm_num
    have hR₃_nn : 0 ≤ R₃ / Real.log R₃ := by rw [hR₃_rew]; positivity
    have h1 := hpi_le.trans (mul_le_mul_of_nonneg_left hdiv_le (by norm_num))
    rw [← mul_assoc] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hcoef_le hR₃_nn)
    rw [hR₃_rew] at h2
    linarith only [h2]
  set b₂ : ℝ := (1 - t₁) / 2 + 1 / 100000
  have hlo_b2 : chenULo ≤ b₂ := by dsimp only [b₂]; unfold chenULo chenTHi at *; linarith only [ht₁_hi]
  have hw2_le_b2 : (w₂ : ℝ) ≤ (Xtilde : ℝ) ^ b₂ := by
    have h1 : (w₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) + 1 := by
      dsimp only [w₂]; push_cast
      have := Nat.floor_le (Real.sqrt_nonneg ((Xtilde : ℝ) / (gnorm q₁ : ℝ)))
      linarith only [this]
    exact h1.trans (hsqrt_q (gnorm q₁) hq₁_ge hq₁_lt)
  have hbuck_in := hbuck (Xtilde : ℝ) chenULo b₂ 4 16 20000 y w₂ hExp2_Xt
    (by unfold chenULo; norm_num) hlo_b2 h2_le_XtULo hXtULo_le_y hw2_le_b2
    (by norm_num) (by norm_num) (by norm_num) (fun t₂ => 1 / (1 - t₁ - t₂))
    (fun t₂ ht₂ => by
      have hden : (1 / 4 : ℝ) ≤ 1 - t₁ - t₂ := by
        dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]
      exact ⟨div_nonneg zero_le_one (by linarith only [hden]),
        (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)⟩)
    (fun x hx y' hy' => by
      have hx1 : (1 / 4 : ℝ) ≤ 1 - t₁ - x := by dsimp only [b₂] at hx; unfold chenTHi at ht₁_hi; linarith only [hx.2, ht₁_hi]
      have hy1 : (1 / 4 : ℝ) ≤ 1 - t₁ - y' := by dsimp only [b₂] at hy'; unfold chenTHi at ht₁_hi; linarith only [hy'.2, ht₁_hi]
      have hdiff : 1 / (1 - t₁ - x) - 1 / (1 - t₁ - y') = (x - y') / ((1 - t₁ - x) * (1 - t₁ - y')) := by
        field_simp [(show 1 - t₁ - x ≠ 0 by linarith only [hx1]), (show 1 - t₁ - y' ≠ 0 by linarith only [hy1])]; ring
      rw [hdiff, abs_div, abs_of_pos (show 0 < (1 - t₁ - x) * (1 - t₁ - y') by nlinarith only [hx1, hy1])]
      rw [div_le_iff₀ (show 0 < (1 - t₁ - x) * (1 - t₁ - y') by nlinarith only [hx1, hy1])]
      have hprod : (1 / 16 : ℝ) ≤ (1 - t₁ - x) * (1 - t₁ - y') := by nlinarith only [hx1, hy1]
      nlinarith only [hprod, abs_nonneg (x - y')])
  simp only [Nat.cast_ofNat] at hbuck_in
  have hint_in_le : ∫ t₂ in chenULo..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ chenOuterFn t₁ + 16 / 100000 := by
    have hmid_ge : chenULo ≤ (1 - t₁) / 2 := by unfold chenULo chenTHi at *; linarith only [ht₁_hi]
    have hmid_le : (1 - t₁) / 2 ≤ b₂ := by dsimp only [b₂]; linarith only
    have hcont_in : ContinuousOn (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) (Set.Icc chenULo b₂) := by
      refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t₂ ht₂ => by
        change 1 - t₁ - t₂ ≠ 0; dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]).div
        continuousOn_id fun t₂ ht₂ => by change t₂ ≠ 0; unfold chenULo at ht₂; linarith only [ht₂.1]
    have hi1 : IntervalIntegrable (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) MeasureTheory.volume chenULo ((1 - t₁) / 2) :=
      (hcont_in.mono (by rw [Set.uIcc_of_le hmid_ge]; exact Set.Icc_subset_Icc le_rfl hmid_le)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) MeasureTheory.volume ((1 - t₁) / 2) b₂ :=
      (hcont_in.mono (by rw [Set.uIcc_of_le hmid_le]; exact Set.Icc_subset_Icc hmid_ge le_rfl)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, chen_term3_inner_integral_eq ht₁_lo ht₁_hi]
    have htail : ∫ t₂ in ((1 - t₁) / 2)..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ 16 / 100000 := by
      have h1 : ∫ t₂ in ((1 - t₁) / 2)..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ ∫ _t₂ in ((1 - t₁) / 2)..b₂, (16 : ℝ) := by
        refine intervalIntegral.integral_mono_on hmid_le hi2 intervalIntegrable_const fun t₂ ht₂ => ?_
        have hden1 : (1 / 4 : ℝ) ≤ 1 - t₁ - t₂ := by
          dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]
        have hden2 : (1 / 4 : ℝ) ≤ t₂ := by
          have : chenULo ≤ t₂ := le_trans hmid_ge ht₂.1; unfold chenULo at this; linarith only [this]
        rw [div_div, div_le_iff₀ (mul_pos (by linarith only [hden1]) (by linarith only [hden2]))]
        nlinarith only [hden1, hden2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsub : b₂ - (1 - t₁) / 2 = 1 / 100000 := by dsimp only [b₂]; ring
      rw [hsub] at h1; linarith only [h1]
    linarith only [htail]
  have hb2_le : b₂ ≤ 1 / 2 := by dsimp only [b₂]; unfold chenTLo at ht₁_lo; linarith only [ht₁_lo]
  have hlog_in_le : Real.log (b₂ / chenULo) ≤ 1 := by
    have h1 : b₂ / chenULo ≤ 2 := by unfold chenULo; linarith only [hb2_le]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have h := Real.log_le_log (div_pos (by unfold chenULo at hlo_b2; linarith only [hlo_b2]) (by unfold chenULo; norm_num)) (h1.trans h2)
    rwa [Real.log_exp] at h
  have hdisc_in : 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) * Real.log (b₂ / chenULo) ≤ 4 / 10000 := by
    have h1 : 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) ≤ 4 / 10000 := by unfold chenULo; linarith only [hb2_le]
    have hnn : 0 ≤ 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) := by
      exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.2 hlo_b2) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left hlog_in_le hnn
    linarith only [h1, h2]
  have hmert_in : (20000 : ℝ) * (4 + 16 * ((b₂ - chenULo) / (20000 : ℝ))) * (C_b / (chenULo * Real.log (Xtilde : ℝ))) ≤
      1 / 10000 := by
    have h1 : (20000 : ℝ) * (4 + 16 * ((b₂ - chenULo) / (20000 : ℝ))) ≤
        (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / (20000 : ℝ))) := by linarith only [hb2_le]
    have h2 : C_b / (chenULo * Real.log (Xtilde : ℝ)) ≤ C_b / (chenULo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith only [hCb]) (mul_pos (by unfold chenULo; norm_num) hlogX_pos)
        (mul_le_mul_of_nonneg_left hlogXt_ge (by unfold chenULo; norm_num))
    have h3 := mul_le_mul h1 h2 (by unfold chenULo; positivity) (by unfold chenULo; norm_num)
    exact h3.trans hbuck_in_err
  have hsum_q₂ : ∑ q₂ ∈ gPrimeAnnulus y w₂, (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
      (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
        (chenOuterFn t₁ + 1 / 1000) := by
    refine (Finset.sum_le_sum hterm_q₂).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hbuck_in, hint_in_le, hdisc_in, hmert_in]
  have hrew : (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
      (chenOuterFn t₁ + 1 / 1000) =
    (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
      ((1 / (gnorm q₁ : ℝ)) * (chenOuterFn t₁ + 1 / 1000)) := by ring
  linarith only [hsum_q₂, hrew]

/-- Asymptotic upper bound on Chen's triple-prime total `gChenBilinTotal Xtilde z y`. -/
private lemma chen_bilin_total_upper :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      let X : ℕ := 1000000 * m
      let Xtilde : ℕ := 1002001 * m
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      (gChenBilinTotal Xtilde z y : ℝ) ≤
        (4 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ) *
          ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000) := by
  obtain ⟨C_pi, hCpi, hpi⟩ := gPi_asymp
  obtain ⟨C_b, hCb, hbuck⟩ := sum_gPrimeAnnulus_comp_le
  obtain ⟨C_m, hCm, hmert⟩ := gMertens_sum_inv_error
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics 1 le_rfl
  have hev : ∀ᶠ x : ℝ in atTop,
      C_pi / (Real.log x / 5) ≤ 1 / 10000 ∧
      C_pi / Real.log x ≤ 1 / 10000 ∧
      1 / (x ^ (1 / 4 : ℝ) / 2) ≤ 1 / 100000 ∧
      (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log x)) ≤ 1 / 10000 ∧
      (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)) ≤ 1 / 10000 ∧
      C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x) ≤ 1 / 10 := by
    have h1 : Tendsto (fun x : ℝ => C_pi / (Real.log x / 5)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
    have h2 : Tendsto (fun x : ℝ => C_pi / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h3 : Tendsto (fun x : ℝ => 1 / (x ^ (1 / 4 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).atTop_div_const (by norm_num))
    have h4 : Tendsto (fun x : ℝ => (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log x)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by unfold chenULo; norm_num) Real.tendsto_log_atTop))
    have h5 : Tendsto (fun x : ℝ => (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by unfold chenTLo; norm_num) Real.tendsto_log_atTop))
    have h6 : Tendsto (fun x : ℝ => C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop)
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000)),
      h4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h6.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with x hx1 hx2 hx3 hx4 hx5 hx6
    exact ⟨hx1.le, hx2.le, hx3.le, hx4.le, hx5.le, hx6.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨max N₀ (⌈X1⌉₊ + 1), le_trans hN₀ (le_max_left _ _), fun m hm => ?_⟩
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hp := hpar m (le_trans (le_max_left _ _) hm) X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, _, _, hXTLo_le_z, hy_le_XTHi,
    hXtTLo_le_z, hy_le_XtTHi, hXtULo_le_y, hExp2, h2_le_XTLo, h2_le_XtULo, _, _, _, _, _, _,
    _, _, _, _, hlogz_ge, _, _, _, _, hsqrt_q⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast (by omega : X ≤ Xtilde)
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hExp2_Xt : Real.exp 2 ≤ (Xtilde : ℝ) := hExp2.trans hXt_ge_X
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) := Real.log_le_log hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos hlogXt_ge
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ _) hm; omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨hpi_in_err, hpi_X_err, hN3_err, hbuck_in_err, hbuck_out_err, hCm_err⟩ := hX1 (X : ℝ) hX_ge_X1
  -- Step 1: Combinatorial upper bound on gChenBilinTotal via triples (q₁, q₂, q₃)
  have hcomb_nat : gChenBilinTotal Xtilde z y ≤
      4 * ∑ q₁ ∈ gPrimeAnnulus z y,
        ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          gPi (Xtilde / (gnorm q₁ * gnorm q₂)) := by
    unfold gChenBilinTotal
    refine Nat.mul_le_mul_left 4 ?_
    set S_tgt := (gPrimaryBall Xtilde ×ˢ gPrimaryBall y).filter (fun t =>
      IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
      gnorm t.1 * gnorm t.2 ≤ Xtilde)
    set T_src := (gPrimeAnnulus z y).sigma fun q₁ =>
      (gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1)).sigma fun q₂ =>
        gPrimaryPrimes (Xtilde / (gnorm q₁ * gnorm q₂))
    have hcard_T : T_src.card = ∑ q₁ ∈ gPrimeAnnulus z y,
        ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          gPi (Xtilde / (gnorm q₁ * gnorm q₂)) := by
      simp only [T_src, Finset.card_sigma, gPi]
    rw [← hcard_T]
    refine Finset.card_le_card_of_surjOn (fun s => (primary (s.2.1 * s.2.2), s.1)) ?_
    rintro ⟨m', q₁⟩ ht
    simp only [Finset.mem_coe, S_tgt, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨_, _⟩, ⟨_, q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, hm_eq⟩, hq₁_pp, hq₁_ge, hq₁_lt, hprod_le⟩
    have hgn_m : gnorm m' = gnorm q₂ * gnorm q₃ := by rw [hm_eq, gnorm_primary, gnorm_mul]
    rw [hgn_m] at hprod_le
    have hq₁_pos : 0 < gnorm q₁ := by omega
    have hq₂_sq : gnorm q₂ ^ 2 * gnorm q₁ ≤ Xtilde := by
      calc gnorm q₂ ^ 2 * gnorm q₁ = gnorm q₂ * gnorm q₂ * gnorm q₁ := by ring
        _ ≤ gnorm q₂ * gnorm q₃ * gnorm q₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq₂₃)
        _ ≤ Xtilde := hprod_le
    have hq₂_le_sqrt : gnorm q₂ ≤ ⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), le_div_iff₀ (by exact_mod_cast hq₁_pos)]
      exact_mod_cast hq₂_sq
    have hq₃_le : gnorm q₃ ≤ Xtilde / (gnorm q₁ * gnorm q₂) := by
      refine Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pos (by omega)) |>.2 ?_
      linarith only [hprod_le]
    refine ⟨⟨q₁, ⟨q₂, q₃⟩⟩, ?_, Prod.ext hm_eq.symm rfl⟩
    simp only [Finset.mem_coe, T_src, Finset.mem_sigma, gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes]
    exact ⟨⟨⟨hq₁_pp, by omega⟩, hq₁_ge⟩, ⟨⟨hq₂_pp, by omega⟩, hq₂_ge⟩, ⟨hq₃_pp, hq₃_le⟩⟩
  have hcomb_r : (gChenBilinTotal Xtilde z y : ℝ) ≤
      4 * ∑ q₁ ∈ gPrimeAnnulus z y,
        ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) := by
    exact_mod_cast hcomb_nat
  -- Step 2: Bound inner sum over q₂ via chen_bilin_inner_bound
  have hinner : ∀ q₁ ∈ gPrimeAnnulus z y,
      ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
      (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
        ((1 / (gnorm q₁ : ℝ)) * (chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000)) :=
    fun q₁ hq₁ => chen_bilin_inner_bound hCpi hpi hCb hbuck hz10 (by omega) (by omega) hExp2
      hy_le_XTHi hXtTLo_le_z hy_le_XtTHi hXtULo_le_y h2_le_XtULo hpi_in_err hN3_err hbuck_in_err hsqrt_q hq₁
  -- Step 3: Sum over q₁ ∈ gPrimeAnnulus z y and apply sum_gPrimeAnnulus_comp_le to chenOuterFn!
  have hsum_outer := hcomb_r.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num))
  rw [← Finset.mul_sum] at hsum_outer
  have hsplit_q₁ : ∑ q₁ ∈ gPrimeAnnulus z y, (1 / (gnorm q₁ : ℝ)) *
        (chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000) =
      (∑ q₁ ∈ gPrimeAnnulus z y, (1 / (gnorm q₁ : ℝ)) * chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ))) +
      (1 / 1000 : ℝ) * ∑ q₁ ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q₁ : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit_q₁] at hsum_outer
  have hbuck_out := hbuck (Xtilde : ℝ) chenTLo chenTHi 2 12 20000 z y hExp2_Xt
    (by unfold chenTLo; norm_num) (by unfold chenTLo chenTHi; norm_num)
    (h2_le_XTLo.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTLo; norm_num)))
    hXtTLo_le_z hy_le_XtTHi (by norm_num) (by norm_num) (by norm_num) chenOuterFn
    (fun t ht => by
      unfold chenOuterFn
      have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
      have h2 : (1 - t - chenULo) / chenULo ≤ 2 := by unfold chenULo chenTLo at *; linarith only [ht.1]
      have h1mt : 1 / 2 ≤ 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
      have hlog_le : Real.log ((1 - t - chenULo) / chenULo) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by linarith only [h1] : 0 < (1 - t - chenULo) / chenULo)
        linarith only [h, h2]
      exact ⟨div_nonneg (Real.log_nonneg h1) (by linarith only [h1mt]),
        by rw [div_le_iff₀ (by linarith only [h1mt])]; linarith only [hlog_le, h1mt]⟩)
    (fun x hx y' hy' => by
      -- Elementary Lipschitz bound |chenOuterFn x - chenOuterFn y'| ≤ 12 * |x - y'|
      have hlip_le : ∀ a b : ℝ, a ∈ Set.Icc chenTLo chenTHi → b ∈ Set.Icc chenTLo chenTHi → a ≤ b →
          |chenOuterFn a - chenOuterFn b| ≤ 12 * (b - a) := by
        intro a b ha hb hab
        unfold chenOuterFn
        set Aa := (1 - a - chenULo) / chenULo
        set Ab := (1 - b - chenULo) / chenULo
        have hAb1 : 1 ≤ Ab := by dsimp only [Ab]; unfold chenULo chenTHi at *; linarith only [hb.2]
        have hAb2 : Ab ≤ 2 := by dsimp only [Ab]; unfold chenULo chenTLo at *; linarith only [hb.1]
        have hAa_ge : Ab ≤ Aa := by dsimp only [Aa, Ab]; unfold chenULo; linarith only [hab]
        have h1ma : 1 / 2 ≤ 1 - a := by unfold chenTHi at ha; linarith only [ha.2]
        have h1mb : 1 / 2 ≤ 1 - b := by unfold chenTHi at hb; linarith only [hb.2]
        have hlog_diff : |Real.log Aa - Real.log Ab| ≤ 4 * (b - a) := by
          have hAa_pos : 0 < Aa := by linarith only [hAb1, hAa_ge]
          have hAb_pos : 0 < Ab := by linarith only [hAb1]
          rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hAb_pos hAa_ge)),
            ← Real.log_div hAa_pos.ne' hAb_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hAa_pos hAb_pos)
          have h2 : Aa / Ab - 1 = (Aa - Ab) / Ab := by field_simp [hAb_pos.ne']
          have h3 : (Aa - Ab) / Ab ≤ Aa - Ab := div_le_self (by linarith only [hAa_ge]) hAb1
          have h4 : Aa - Ab = (b - a) / chenULo := by dsimp only [Aa, Ab]; ring
          have h5 : (b - a) / chenULo ≤ 4 * (b - a) := by unfold chenULo; linarith only [hab]
          linarith only [h1, h2, h3, h4, h5]
        have hlogAb_le : |Real.log Ab| ≤ 1 := by
          rw [abs_of_nonneg (Real.log_nonneg hAb1)]
          have := Real.log_le_sub_one_of_pos (by linarith only [hAb1] : 0 < Ab); linarith only [this, hAb2]
        have hinv_diff : |1 / (1 - a) - 1 / (1 - b)| ≤ 4 * (b - a) := by
          have h1 : 1 / (1 - a) - 1 / (1 - b) = -(b - a) / ((1 - a) * (1 - b)) := by
            field_simp [(show 1 - a ≠ 0 by linarith only [h1ma]), (show 1 - b ≠ 0 by linarith only [h1mb])]; ring
          rw [h1, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.2 hab),
            abs_of_pos (show 0 < (1 - a) * (1 - b) by nlinarith only [h1ma, h1mb]),
            div_le_iff₀ (show 0 < (1 - a) * (1 - b) by nlinarith only [h1ma, h1mb])]
          have hprod : (1 / 4 : ℝ) ≤ (1 - a) * (1 - b) := by nlinarith only [h1ma, h1mb]
          nlinarith only [hprod, hab]
        have hsplit : Real.log Aa / (1 - a) - Real.log Ab / (1 - b) =
            (Real.log Aa - Real.log Ab) / (1 - a) + Real.log Ab * (1 / (1 - a) - 1 / (1 - b)) := by ring
        rw [hsplit]
        have htri := abs_add_le ((Real.log Aa - Real.log Ab) / (1 - a)) (Real.log Ab * (1 / (1 - a) - 1 / (1 - b)))
        rw [abs_div, abs_of_pos (show 0 < 1 - a by linarith only [h1ma]), abs_mul] at htri
        have ht1 : |Real.log Aa - Real.log Ab| / (1 - a) ≤ 8 * (b - a) := by
          rw [div_le_iff₀ (by linarith only [h1ma])]; nlinarith only [hlog_diff, h1ma, hab]
        have ht2 : |Real.log Ab| * |1 / (1 - a) - 1 / (1 - b)| ≤ 4 * (b - a) := by
          have := mul_le_mul hlogAb_le hinv_diff (abs_nonneg _) (by norm_num); linarith only [this]
        linarith only [htri, ht1, ht2]
      rcases le_total x y' with hxy | hyx
      · rw [abs_sub_comm x y', abs_of_nonneg (sub_nonneg.2 hxy)]; exact hlip_le x y' hx hy' hxy
      · rw [abs_sub_comm (chenOuterFn x), abs_of_nonneg (sub_nonneg.2 hyx)]; exact hlip_le y' x hy' hx hyx)
  simp only [Nat.cast_ofNat] at hbuck_out
  -- Bound discretization + Mertens errors of hbuck_out and ∑ 1/q₁
  have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 1 := by
    have hexp : chenTHi / chenTLo ≤ Real.exp 1 := by unfold chenTHi chenTLo; have := Real.exp_one_gt_d9; linarith only [this]
    have h := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp; rwa [Real.log_exp] at h
  have hdisc_out : 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) * Real.log (chenTHi / chenTLo) ≤ 3 / 10000 := by
    have h1 : 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) ≤ 3 / 10000 := by unfold chenTLo chenTHi; norm_num
    have hnn : 0 ≤ 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) := by unfold chenTLo chenTHi; norm_num
    have h2 := mul_le_mul_of_nonneg_left hlog_ra hnn; linarith only [h1, h2]
  have hmert_out : (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / (20000 : ℝ))) *
      (C_b / (chenTLo * Real.log (Xtilde : ℝ))) ≤ 1 / 10000 := by
    have h1 : C_b / (chenTLo * Real.log (Xtilde : ℝ)) ≤ C_b / (chenTLo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith only [hCb]) (mul_pos (by unfold chenTLo; norm_num) hlogX_pos)
        (mul_le_mul_of_nonneg_left hlogXt_ge (by unfold chenTLo; norm_num))
    exact (mul_le_mul_of_nonneg_left h1 (by unfold chenTLo chenTHi; norm_num)).trans hbuck_out_err
  have hinv_q₁ : ∑ q₁ ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q₁ : ℝ) ≤ 2 := by
    have hm := (abs_le.1 (hmert z y (by omega) (by omega))).2
    have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
    have hlogy_le : Real.log (y : ℝ) ≤ chenTHi * Real.log (X : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le_XTHi
      rwa [Real.log_rpow hX_pos] at h
    have hratio : Real.log (y : ℝ) / Real.log (z : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hlogz_pos]; unfold chenTHi at hlogy_le; nlinarith only [hlogy_le, hlogz_ge, hlogX_pos]
    have hlog3 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ 3 / 2 := by
      have h1 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ Real.log 3 :=
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < y))) hlogz_pos) hratio
      have h2 : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith only [h]
      have h3 := Real.log_le_log (by norm_num) h2
      rw [Real.log_exp] at h3; linarith only [h1, h3]
    have hCm_le : C_m / Real.log (z : ℝ) ≤ 1 / 10 :=
      (div_le_div_of_nonneg_left hCm.le (by linarith only [hlogX_pos]) hlogz_ge).trans hCm_err
    linarith only [hm, hlog3, hCm_le]
  -- Compare 4 * (Xtilde / log Xtilde) to (4 * gPi X) * (1002001 / 1000000)
  have hpi_X_ge : (1 - 1 / 10000) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (gPi X : ℝ) := by
    have h1 := (abs_le.1 (hpi X (by omega))).1
    have h2 : C_pi * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 = (C_pi / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have h3 := mul_le_mul_of_nonneg_right hpi_X_err (div_nonneg hX_pos.le hlogX_pos.le)
    linarith only [h1, h2, h3]
  have hXt_div_le : (Xtilde : ℝ) / Real.log (Xtilde : ℝ) ≤
      (1002001 / 1000000 : ℝ) * (1 / (1 - 1 / 10000)) * (gPi X : ℝ) := by
    have h1 : (Xtilde : ℝ) / Real.log (Xtilde : ℝ) ≤ (Xtilde : ℝ) / Real.log (X : ℝ) :=
      div_le_div_of_nonneg_left hXt_pos.le hlogX_pos hlogXt_ge
    have h2 : (Xtilde : ℝ) / Real.log (X : ℝ) = (1002001 / 1000000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
      dsimp only [Xtilde, X]; push_cast; ring
    have h3 : (X : ℝ) / Real.log (X : ℝ) ≤ (1 / (1 - 1 / 10000)) * (gPi X : ℝ) := by
      nlinarith only [hpi_X_ge]
    nlinarith only [h1, h2, h3]
  have hI_chen_le1 : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := chen_outer_integral_le_one
  have hI_chen_nn : 0 ≤ ∫ t in chenTLo..chenTHi, chenOuterFn t / t := by
    refine intervalIntegral.integral_nonneg (by unfold chenTLo chenTHi; norm_num) fun t ht => ?_
    unfold chenOuterFn
    have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    exact div_nonneg (div_nonneg (Real.log_nonneg h1) h1mt.le) ht_pos.le
  have houter_bd : (∑ q₁ ∈ gPrimeAnnulus z y, (1 / (gnorm q₁ : ℝ)) * chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ))) +
      (1 / 1000 : ℝ) * ∑ q₁ ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q₁ : ℝ) ≤
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000 := by
    linarith only [hbuck_out, hdisc_out, hmert_out, hinv_q₁]
  rw [← mul_assoc] at hsum_outer
  have h1 := hsum_outer.trans (mul_le_mul_of_nonneg_left houter_bd (by positivity))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXt_div_le (by norm_num : (0 : ℝ) ≤ 4 * (1 + 1 / 2500)))
    (by linarith only [hI_chen_nn] : 0 ≤ (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000)
  have hrew : 4 * (1 + 1 / 2500) * ((1002001 / 1000000 : ℝ) * (1 / (1 - 1 / 10000)) * (gPi X : ℝ)) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) =
    (4 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ) *
      (((1 + 1 / 2500) / (1 - 1 / 10000)) * ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000)) := by ring
  have hcoef : ((1 + 1 / 2500 : ℝ) / (1 - 1 / 10000)) * ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) ≤
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000 := by
    nlinarith only [hI_chen_le1, hI_chen_nn]
  have h3 := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ (4 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ))
  have hrew0 : 4 * ((1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ))) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) =
    4 * (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) := by ring
  linarith only [h1, h2, hrew, hrew0, h3]

/-- Term 3 upper bound:
`(1/2) * S(B̃, P_w(z')) ≤ (4 * gPi X) * chenV w z * ((sieveConst/8) * ((1002001/1000000) * I_chen + 6/1000)) + C₃ * Xtilde / (log Xtilde)^20`. -/
private lemma chen_term3_upper :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N : ℕ, 100 ≤ N ∧ ∀ w : GaussianInt,
      Even (gnorm w) → N ≤ gnorm w →
      let X : ℕ := 1000000 * gnorm w
      let Xtilde : ℕ := 1002001 * gnorm w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      let S3 := ((chenBilinIdx Xtilde z y).filter
        (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.1.1 * t.1.2 * t.2)).card
      (1 / 2 : ℝ) * (S3 : ℝ) ≤
        (4 * (gPi X : ℝ)) * chenV w z *
          ((sieveConst / 8) * ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) +
        C₃ * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := gaussian_linear_sieve_upper
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := gaussian_bv_chen_bilinear 20 (by norm_num)
  obtain ⟨_, _, N_V, hNV, hVbds⟩ := chen_V_bounds
  obtain ⟨N_tot, hNtot, htot_bd⟩ := chen_bilin_total_upper
  let B₃ : ℝ := B_bv + 10
  have hB₃ : 1 ≤ B₃ := by dsimp only [B₃]; linarith only [hBbv]
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics B₃ hB₃
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ B_bv ≤ (Real.log x) ^ (10 : ℝ) ∧
      3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => 3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
    filter_upwards [h1.eventually (eventually_ge_atTop ((2 : ℝ) ^ B_bv)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with x hx1 hx2
    exact ⟨hx1, hx2.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨C_bv / 2, by positivity, max (max N₀ N_V) (max N_tot (⌈X1⌉₊ + 1)),
    le_trans hN₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun w heven hw_ge => ?_⟩
  set m := gnorm w
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₃
  have hm_N0 : N₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw_ge
  have hm_NV : N_V ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw_ge
  have hm_Ntot : N_tot ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  have hp := hpar m hm_N0 X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, _, _, hXt10_le_z, hy_le_Xt910, _, _, _, _, _,
    hExp2, _, _, hD_ge1, hD_le_X, _, hz'_le_D, _, _, _, _, hs2_ge, hs2_le, _, _, _, _, hlogDy, _⟩
  obtain ⟨hVz_pos, _, hVz'_le⟩ := hVbds w heven hm_NV
  have htot := htot_bd m hm_Ntot
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast (by omega : X ≤ Xtilde)
  have hXt_le_2X : (Xtilde : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : Xtilde ≤ 2 * X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
      exact_mod_cast (by omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨h2B_le, hCs_small⟩ := hX1 (X : ℝ) hX_ge_X1
  have hup := hsieve (chenBilinIdx Xtilde z y) (fun t => w - t.1.1 * t.1.2 * t.2)
    (chenSiftPrimes w z') (gChenBilinTotal Xtilde z y : ℝ) D (z' : ℝ)
    (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 ≤ z')) hz'_le_D
    (fun p hp => by
      rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
      exact ⟨hpp, five_le_gnorm_of_not_dvd_even heven hpp hnd, by exact_mod_cast hlt.le⟩)
  -- Bound remainder via gaussian_bv_chen_bilinear
  have hrem_le : ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
        |(((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card : ℝ) -
          (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| ≤
      C_bv * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) := by
    have hcongr : ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
          |(((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card : ℝ) -
            (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| =
        ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
          |(gChenBilinCount Xtilde z y d w : ℝ) - (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hcard : ((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card =
          gChenBilinCount Xtilde z y d w := by
        unfold chenBilinIdx gChenBilinCount; congr 1; ext t; simp only [Finset.mem_filter]; tauto
      rw [hcard]
    rw [hcongr]
    have hsub : (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z') ⊆
        (gPrimaryBall ⌊D⌋₊).filter (fun d => IsCoprime w d) := fun d hd => by
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hpf⟩
      exact Finset.mem_filter.2 ⟨hdb, isCoprime_of_sift_factors hw0 (mem_gPrimaryBall.1 hdb).1 hpf⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
    have hD_le_bv : (⌊D⌋₊ : ℝ) ≤ Real.sqrt (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ B_bv := by
      refine (Nat.floor_le (by linarith only [hz'_le_D, (by exact_mod_cast (by omega : 0 ≤ z') : (0 : ℝ) ≤ z')])).trans ?_
      dsimp only [D]
      have hlogXt_le : Real.log (Xtilde : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have h1 : Real.log (Xtilde : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (lt_of_lt_of_le hX_pos hXt_ge_X) hXt_le_2X
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        have hlogX_ge2 : 2 ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (Real.exp_pos 2) hExp2; rwa [Real.log_exp] at this
        linarith only [h1, hlog2, hlogX_ge2]
      have hpow_le : (Real.log (Xtilde : ℝ)) ^ B_bv ≤ (Real.log (X : ℝ)) ^ B₃ := by
        have h1 : (Real.log (Xtilde : ℝ)) ^ B_bv ≤ (2 * Real.log (X : ℝ)) ^ B_bv :=
          Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Xtilde))) hlogXt_le hBbv.le
        rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h1
        have h2 : (2 : ℝ) ^ B_bv * (Real.log (X : ℝ)) ^ B_bv ≤ (Real.log (X : ℝ)) ^ (10 : ℝ) * (Real.log (X : ℝ)) ^ B_bv :=
          mul_le_mul_of_nonneg_right h2B_le (Real.rpow_nonneg hlogX_pos.le _)
        rw [← Real.rpow_add hlogX_pos, add_comm] at h2
        exact h1.trans h2
      have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt (Xtilde : ℝ) := Real.sqrt_le_sqrt hXt_ge_X
      exact div_le_div₀ (Real.sqrt_nonneg _) hsq (Real.rpow_pos_of_pos (lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos hXt_ge_X)) _) hpow_le
    exact hbv Xtilde (by omega) ⌊D⌋₊ hD_ge1 (by omega) hD_le_bv z y hXt10_le_z hy_le_Xt910 w
  -- Upper bound sieveF s₂ + Cs * (log D)^(-1/10) * sieveHPlus s₂ ≤ (sieveConst / 2) * (1 + 1 / 5000)
  set s₂ := Real.log D / Real.log (z' : ℝ)
  have hF2_le : sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ ≤
      (sieveConst / 2) * (1 + 1 / 2000) := by
    have hF_eq : sieveF s₂ = sieveConst / s₂ := sieveF_Icc_one_three (by linarith only [hs2_ge]) (by linarith only [hs2_le])
    have hF_bd : sieveF s₂ ≤ (sieveConst / 2) * (1 + 1 / 5000) := by
      rw [hF_eq, div_le_iff₀ (by linarith only [hs2_ge])]
      have hsc_pos : 0 < sieveConst := by linarith only [sieveConst_bounds.1]
      nlinarith only [hs2_ge, hsc_pos]
    have hD_ge_Dy : Real.log (X : ℝ) / 8 ≤ Real.log D := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have hD_pos : 0 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z')) hz'_le_D
      exact hlogDy.trans (Real.log_le_log (div_pos hD_pos (by linarith only [hy1])) (div_le_self hD_pos.le hy1))
    have hH_le3 : sieveHPlus s₂ ≤ 3 := by
      unfold sieveHPlus; rw [if_pos (by linarith only [hs2_le])]
      have hdiv : 3 / s₂ ≤ 3 := div_le_self (by norm_num) (by linarith only [hs2_ge])
      have he3 : Real.exp (-3) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      nlinarith only [hdiv, he3, Real.exp_pos (-3 : ℝ)]
    have hrp : (Real.log D) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg (by linarith only [hD_ge_Dy, hlogX_pos]), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hD_ge_Dy (by norm_num))
    have herr_bd : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ ≤ 1 / 10000 := by
      have h1 := mul_le_mul_of_nonneg_left hH_le3
        (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
          (Real.rpow_nonneg (by linarith only [hD_ge_Dy, hlogX_pos] : 0 ≤ Real.log D) (-(1 / 10 : ℝ))))
      have h2 := mul_le_mul_of_nonneg_left hrp (by linarith only [hCs] : 0 ≤ Cs)
      linarith only [h1, h2, hCs_small]
    have hsc3 := sieveConst_bounds.1
    linarith only [hF_bd, herr_bd, hsc3]
  -- Assemble Term 3 with factor 1/2
  have hI_chen_le1 : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := chen_outer_integral_le_one
  have hI_chen_nn : 0 ≤ ∫ t in chenTLo..chenTHi, chenOuterFn t / t := by
    refine intervalIntegral.integral_nonneg (by unfold chenTLo chenTHi; norm_num) fun t ht => ?_
    unfold chenOuterFn
    have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    exact div_nonneg (div_nonneg (Real.log_nonneg h1) h1mt.le) ht_pos.le
  have hVz'_nn : 0 ≤ chenV w z' := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, hnd⟩
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast five_le_gnorm_of_not_dvd_even heven hpp hnd
    have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    linarith only [h1]
  have hmain_le : (1 / 2 : ℝ) * ((gChenBilinTotal Xtilde z y : ℝ) * chenV w z' *
        (sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂)) ≤
      (4 * (gPi X : ℝ)) * chenV w z *
        ((sieveConst / 8) * ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) := by
    have hprod_le := mul_le_mul (mul_le_mul htot hVz'_le hVz'_nn (by positivity)) hF2_le
      (by
        have hFnn : 0 ≤ sieveF s₂ := by rw [sieveF_Icc_one_three (by linarith only [hs2_ge]) (by linarith only [hs2_le])]; exact div_nonneg (by linarith only [sieveConst_bounds.1]) (by linarith only [hs2_ge])
        have hEnn : 0 ≤ Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ :=
          mul_nonneg (mul_nonneg (by linarith only [hCs]) (Real.rpow_nonneg (by
            have hD_pos : 0 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z')) hz'_le_D
            have : (1 : ℝ) ≤ D := le_trans (by exact_mod_cast (by omega : 1 ≤ z')) hz'_le_D
            exact Real.log_nonneg this) _)) (sieveHPlus_pos (by linarith only [hs2_ge])).le
        linarith only [hFnn, hEnn])
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hVz_pos.le))
    have h1 := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrew : (1 / 2 : ℝ) * ((4 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ) *
        ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000) *
        ((1 / 2 + 1 / 5000 : ℝ) * chenV w z) * ((sieveConst / 2) * (1 + 1 / 2000))) =
      (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) *
        ((1002001 / 1000000 : ℝ) * ((1 + 2 / 5000) * (1 + 1 / 2000)) *
          ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000))) := by ring
    rw [hrew] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by linarith only [sieveConst_bounds.1] : 0 ≤ sieveConst / 8)) (mul_nonneg (by positivity) hVz_pos.le))
    nlinarith only [hI_chen_le1, hI_chen_nn]
  change (1 / 2 : ℝ) * _ ≤ _
  change _ ≤ (gChenBilinTotal Xtilde z y : ℝ) * chenV w z' *
        (sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂) +
      ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
        |(((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card : ℝ) -
          (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| at hup
  have hdiv2 : (1 / 2 : ℝ) * (C_bv * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ)) =
      (C_bv / 2) * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) := by ring
  nlinarith only [hup, hmain_le, hrem_le, hdiv2]

end

end GaussianChen

/-! ### Part 4: Main Theorem `Conjectures.Goldbach.GaussianChenRepresentation` -/

open GaussianChen Filter

theorem Conjectures.Goldbach.GaussianChenRepresentation : (by
    classical
    exact ∃ N : ℕ, ∀ w : GaussianInt, Even (w.norm).natAbs → N ≤ (w.norm).natAbs →
      ∃ p q : GaussianInt, Prime p ∧ w = p + q ∧
        (∃ u : GaussianInt, IsUnit u ∧
          (q = u ∨ (∃ a : GaussianInt, Prime a ∧ q = u * a) ∨
            (∃ a b : GaussianInt, Prime a ∧ Prime b ∧ q = u * a * b)))) := by
  classical
  obtain ⟨c_M, hcM, N_V, hNV, hVbds⟩ := chen_V_bounds
  obtain ⟨B₁, C₁, hB₁, hC₁, N₁, hN₁, ht1⟩ := chen_term1_lower
  obtain ⟨B₂, C₂, hB₂, hC₂, N₂, hN₂, ht2⟩ := chen_term2_upper
  obtain ⟨C₃, hC₃, N₃, hN₃, ht3⟩ := chen_term3_upper
  obtain ⟨C_pi, hCpi, hpi⟩ := gPi_asymp
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics 1 le_rfl
  -- Eventual threshold so main term c₀ * X / (log X)^2 strictly dominates BV remainders + chenBad
  let c₀ : ℝ := 3 * c_M / 50
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      C_pi / Real.log x ≤ 1 / 2 ∧
      (C₁ + C₂ + 2 * C₃) / (Real.log x) ^ (18 : ℝ) < c₀ / 2 ∧
      (1 + 81 * x ^ (1 / 4 : ℝ) + 8 * Real.log x + 640 * x ^ (7 / 8 : ℝ) +
        400 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) +
        580 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ)) < (c₀ / 2) * (x / (Real.log x) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => C_pi / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => (C₁ + C₂ + 2 * C₃) / (Real.log x) ^ (18 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18)).comp Real.tendsto_log_atTop)
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
      eventually_log_rpow_le_rpow 2 (1 / 16) (by norm_num)
    have h4 : ∀ᶠ x : ℝ in atTop, (6000 / c₀) * x ^ (7 / 8 : ℝ) ≤ x ^ (15 / 16 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h5 : ∀ᶠ x : ℝ in atTop, Real.exp 10 ≤ x := eventually_ge_atTop _
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (gt_mem_nhds (by positivity : 0 < c₀ / 2)), h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx5
    have hx_ge1 : 1 ≤ x := le_trans (by have := Real.add_one_le_exp (10 : ℝ); linarith only [this]) hx5
    have hlog_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos 10) hx5; rw [Real.log_exp] at this; linarith only [this]
    refine ⟨hx1.le, hx2, ?_⟩
    -- Bound LHS ≤ 2000 * x^(7/8) and RHS ≥ (c₀ / 2) * x^(15/16)
    have h1_le : (1 : ℝ) ≤ x ^ (7 / 8 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
    have h14_le : x ^ (1 / 4 : ℝ) ≤ x ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    have hlog_le : Real.log x ≤ x ^ (7 / 8 : ℝ) := by
      have ha : Real.log x ≤ x ^ (1 / 2 : ℝ) * 2 := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx_pos)
        rw [Real.log_sqrt hx_pos.le, Real.sqrt_eq_rpow] at h; linarith only [h]
      have hb : x ^ (1 / 2 : ℝ) ≤ x ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      have hc : (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) := hx3
      rw [Real.rpow_two] at hc
      have hsq : Real.log x ≤ (Real.log x) ^ 2 := by
        have h10 : 10 ≤ Real.log x := by have := Real.log_le_log (Real.exp_pos 10) hx5; rwa [Real.log_exp] at this
        nlinarith only [h10]
      exact hsq.trans (hc.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)))
    have h13_le : ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have hc : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow (by norm_num) (by norm_num : (1003 / 1000 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
        linarith only [this, h8]
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
    have hprod_le : ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) ≤ 2 * x ^ (7 / 8 : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right h13_le (Real.rpow_nonneg hx_pos.le (3 / 8 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hx_pos] at h1'
      have h2' : x ^ ((1 / 3 : ℝ) + 3 / 8) ≤ x ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      linarith only [h1', h2']
    have h13_78 : ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ 2 * x ^ (7 / 8 : ℝ) :=
      h13_le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)) (by norm_num))
    have hlhs_le : 1 + 81 * x ^ (1 / 4 : ℝ) + 8 * Real.log x + 640 * x ^ (7 / 8 : ℝ) +
        400 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) +
        580 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ 2700 * x ^ (7 / 8 : ℝ) := by
      have h400 : 400 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) =
          400 * (((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ)) := by ring
      nlinarith only [h1_le, h14_le, hlog_le, hprod_le, h13_78, h400]
    have hrhs_ge : (c₀ / 2) * x ^ (15 / 16 : ℝ) ≤ (c₀ / 2) * (x / (Real.log x) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      rw [Real.rpow_two] at hx3
      have h1' := mul_le_mul_of_nonneg_left hx3 (Real.rpow_nonneg hx_pos.le (15 / 16 : ℝ))
      rw [← Real.rpow_add hx_pos, show (15 / 16 : ℝ) + 1 / 16 = 1 by norm_num, Real.rpow_one] at h1'
      exact h1'
    have h6000 : 3000 * x ^ (7 / 8 : ℝ) ≤ (c₀ / 2) * x ^ (15 / 16 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hx4 (by positivity : 0 ≤ c₀ / 2)
      have hrew : (c₀ / 2) * ((6000 / c₀) * x ^ (7 / 8 : ℝ)) = 3000 * x ^ (7 / 8 : ℝ) := by
        field_simp [hc₀.ne']; ring
      linarith only [h, hrew]
    have hx78_pos : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hx_pos (7 / 8 : ℝ)
    linarith only [hlhs_le, hrhs_ge, h6000, hx78_pos]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_all : ℕ := max (max (max N₀ N_V) (max N₁ N₂)) (max N₃ (⌈X1⌉₊ + 1))
  refine ⟨N_all, fun w heven_abs hw_ge => ?_⟩
  have heven : Even (gnorm w) := heven_abs
  set m := gnorm w
  have hm_N0 : N₀ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hw_ge
  have hm_NV : N_V ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hw_ge
  have hm_N1 : N₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hw_ge
  have hm_N2 : N₂ ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hw_ge
  have hm_N3 : N₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  have hm_X1 : ⌈X1⌉₊ + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hp := hpar m hm_N0 X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, _, _, _, _, _, _, _, hExp2, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hlogz_le, _, _, _, _⟩
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨hpi_half, hbv_small, hbad_small⟩ := hX1 (X : ℝ) hX_ge_X1
  -- Pull all 5 pieces together!
  have hcomb := chen_weighted_sieve_ineq w X Xtilde z z' y hw0 (by omega) (by omega) hXt_lt_y3
    (fun p hp => gnorm_sub_le_Xtilde (mem_gPrimeBall.1 hp).2)
  have h1 := ht1 w heven hm_N1
  have h2 := ht2 w heven hm_N2
  have h3 := ht3 w heven hm_N3
  have hbad := chen_bad_card_bound w X z z' y (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hVz_pos, hVz_low, _⟩ := hVbds w heven hm_NV
  have hmar := chen_integral_margin
  -- Lower bound on net main term: ≥ c₀ * X / (log X)^2
  have hpi_ge : (1 / 2 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (gPi X : ℝ) := by
    have h := (abs_le.1 (hpi X (by omega))).1
    have hrew : C_pi * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 = (C_pi / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hpi_half (div_nonneg hX_pos.le hlogX_pos.le)
    linarith only [h, hrew, hmul]
  have hVz_ge : 8 * c_M / Real.log (X : ℝ) ≤ chenV w z := by
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have h1' : c_M / (Real.log (X : ℝ) / 8) ≤ c_M / Real.log (z : ℝ) :=
      div_le_div_of_nonneg_left hcM.le hlogz_pos hlogz_le
    have hrew : c_M / (Real.log (X : ℝ) / 8) = 8 * c_M / Real.log (X : ℝ) := by ring
    linarith only [hVz_low, h1', hrew]
  have hmain_pos : c₀ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
      (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) *
        ((Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000))) := by
    have hnet_ge : (1 / 100 : ℝ) ≤
        (Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000) := by
      linarith only [hmar]
    have hsc3 : (3 : ℝ) ≤ sieveConst := sieveConst_bounds.1
    have hfac_ge : (3 / 800 : ℝ) ≤ (sieveConst / 8) *
        ((Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) := by
      nlinarith only [hnet_ge, hsc3]
    have h4pi : 2 * ((X : ℝ) / Real.log (X : ℝ)) ≤ 4 * (gPi X : ℝ) := by linarith only [hpi_ge]
    have hmul1 : (2 * ((X : ℝ) / Real.log (X : ℝ))) * (8 * c_M / Real.log (X : ℝ)) ≤
        (4 * (gPi X : ℝ)) * chenV w z :=
      mul_le_mul h4pi hVz_ge (by positivity) (by positivity)
    have hmul2 := mul_le_mul hmul1 hfac_ge (by norm_num) (mul_nonneg (by positivity) hVz_pos.le)
    have hrew : 2 * ((X : ℝ) / Real.log (X : ℝ)) * (8 * c_M / Real.log (X : ℝ)) * (3 / 800) =
        c₀ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by dsimp only [c₀]; ring
    linarith only [hmul2, hrew]
  -- Upper bound on total BV remainder: < (c₀ / 2) * X / (log X)^2
  have hbv_tot_lt : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₃ * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) <
      (c₀ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hXt_le_2X : (Xtilde : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : Xtilde ≤ 2 * X)
    have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast (by omega : X ≤ Xtilde))
    have h3_le : C₃ * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) ≤
        (2 * C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
      have h1' : C₃ * (Xtilde : ℝ) ≤ (2 * C₃) * (X : ℝ) := by nlinarith only [hXt_le_2X, hC₃]
      have h2' : (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) :=
        Real.rpow_le_rpow hlogX_pos.le hlogXt_ge (by norm_num)
      exact div_le_div₀ (by positivity) h1' (Real.rpow_pos_of_pos hlogX_pos _) h2'
    have hsum_eq : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        (2 * C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) =
      ((C₁ + C₂ + 2 * C₃) / (Real.log (X : ℝ)) ^ (18 : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hpow : (Real.log (X : ℝ)) ^ (20 : ℝ) = (Real.log (X : ℝ)) ^ (18 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hlogX_pos]; norm_num
      rw [hpow]; ring
    have hlt := mul_lt_mul_of_pos_right hbv_small (div_pos hX_pos (sq_pos_of_pos hlogX_pos))
    linarith only [h3_le, hsum_eq, hlt]
  -- Upper bound on chenBad: < (c₀ / 2) * X / (log X)^2
  have hbad_lt : ((chenBad w X z z' y).card : ℝ) < (c₀ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hz'_le : (z' : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hy_le : (y : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by
      have hz_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
      have hz_pos : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
      linarith only [hz_sub, hz_pos]
    have h320 : 320 * (X : ℝ) / (z : ℝ) ≤ 640 * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h1' : 320 * (X : ℝ) / (z : ℝ) ≤ 320 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge_half
      have h2' : 320 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) = 640 * (X : ℝ) ^ (7 / 8 : ℝ) := by
        have hsplit : (X : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hX_pos, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]
        calc 320 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2)
            = 320 * ((X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) := by rw [← hsplit]
          _ = 640 * (X : ℝ) ^ (7 / 8 : ℝ) := by
            field_simp [(Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)).ne']; ring
      linarith only [h1', h2']
    have h200 : 200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) ≤
        400 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
      have h1' : 200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) ≤
          200 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le (by norm_num)) (Real.sqrt_nonneg _))
          (by positivity) hz_ge_half
      have h2' : 200 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) =
          400 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
        have hsplit : Real.sqrt (X : ℝ) = (X : ℝ) ^ (3 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
        rw [hsplit]; field_simp [(Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)).ne']; ring
      linarith only [h1', h2']
    linarith only [hbad, hz'_le, hy_le, h320, h200, hbad_small]
  -- Conclude 0 < P2!
  have hP2_pos : (0 : ℝ) < (((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))).card : ℝ) := by
    have hdist : (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) -
        (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) -
        (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) =
      (4 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) *
        ((Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000))) := by ring
    dsimp only at hcomb h1 h2 h3
    linarith only [hcomb, h1, h2, h3, hdist, hmain_pos, hbv_tot_lt, hbad_lt]
  have hP2_ne : ((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast hP2_pos)
  obtain ⟨p, hp⟩ := hP2_ne
  rcases Finset.mem_filter.1 hp with ⟨hpB, hpP2⟩
  refine ⟨p, w - p, (mem_gPrimeBall.1 hpB).1, by ring, hpP2⟩
