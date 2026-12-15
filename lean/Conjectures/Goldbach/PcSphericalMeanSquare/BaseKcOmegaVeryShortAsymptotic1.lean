import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic

namespace SphMS
/-!
# Basic definitions and elementary bounds for `KcOmegaVeryShortAsymptotic`

Contains:
- Shared arithmetic definitions (`C2`, `Sstar`, `sN`, `varpi`, `piJ`, `piJb`, `rho`, `rfun`,
  `rflat`, `Phib`, `Phi`, `Gb`, `G`, `ee`).
- Elementary positive lower bound `1 / 2 ≤ C2` and `1 ≤ Sstar N`.
- Largest prime factor decomposition `m = e * q` (`q = maxPrimeFactor m`, `¬ q^2 ∣ m`)
  with uniqueness and `cardFactors` / `Squarefree` transfer.
- Chebyshev / dyadic Mertens upper bound and Rankin's trick bound on `Y`-smooth numbers.
- Short-interval small-`ω(N)` bound on `Icc a (a + len)` for `len ≥ X ^ (8 / 33 + ε)`.
- Elementary bounds on `sN N` and `m ^ r' / r'!`.
-/

namespace KcOmegaVeryShortAsymptotic.Basic

open Finset Real Complex Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Twin prime constant `C₂ = ∏'_{p > 2 prime} (1 - 1 / (p - 1)^2)`. -/
def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- Singular series factor `S*(N)`. -/
def Sstar (N : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Reciprocal sum of odd prime factors of `N`. -/
def sN (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)

/-- Parity offset `ϖ(N)`: `0` if `N` is even, `1` if `N` is odd. -/
def varpi (N : ℕ) : ℕ :=
  if Even N then 0 else 1

/-- Count of primes `p < N` with `Ω(N - p) = j`. -/
def piJ (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card

/-- Count of primes `p < N` with `N - p` squarefree and `ω(N - p) = j`. -/
def piJb (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p =>
    Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card

/-- Multiplicative weight `ρ(d) = ∏_{p ∣ d, p > 2} (p - 1)/(p - 2)`. -/
def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Target-coprime weight `r_fun(N, d)`. -/
def rfun (N d : ℕ) : ℝ :=
  if Nat.Coprime d N ∧ Even (N * d) then rho d else 0

/-- Squarefree target-coprime weight `r_fl(N, d)`. -/
def rflat (N d : ℕ) : ℝ :=
  (if Squarefree d then 1 else 0) * rfun N d

/-- Local Euler factor `Φ^♭_N(ξ, p)`. -/
def Phib (N : ℕ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ))
  else if p = 2 then (if Even N then 1 else 1 / 2)
  else 1

/-- Local Euler factor `Φ_N(ξ, p)`. -/
def Phi (N : ℕ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ))
  else if p = 2 then (if Even N then 1 else 1 / (2 - ξ))
  else 1

/-- Partial Euler product `G^♭_N(ξ, y)`. -/
def Gb (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p

/-- Partial Euler product `G_N(ξ, y)`. -/
def G (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p

/-- Additive character `e(x) = exp(2πi x)`. -/
def ee (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  simp only [ee, Complex.ofReal_add]
  rw [mul_add, Complex.exp_add]

lemma ee_neg (x : ℝ) : ee (-x) = (ee x)⁻¹ := by
  simp only [ee, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma ee_int (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_nat (n : ℕ) : ee (n : ℝ) = 1 := by
  simpa using ee_int (n : ℤ)

lemma ee_add_int (x : ℝ) (n : ℤ) : ee (x + (n : ℝ)) = ee x := by
  rw [ee_add, ee_int, mul_one]

/-! ### Elementary product helpers on `ℝ` -/

lemma prod_le_one_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun b hb => h0 b (Finset.mem_insert_of_mem hb))
      (fun b hb => h1 b (Finset.mem_insert_of_mem hb))
    have hs0 : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => h0 b (Finset.mem_insert_of_mem hb)
    nlinarith

lemma one_le_prod_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (h1 : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun b hb => h1 b (Finset.mem_insert_of_mem hb))
    nlinarith

lemma prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsg := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      (fun b hb => hfg b (Finset.mem_insert_of_mem hb))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

lemma sum_biUnion_le_real {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

lemma rpow_finset_prod_real {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Real.mul_rpow ha0 hs0, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

/-! ### Telescoping lower bound for `C2` and `Sstar` -/

lemma prod_one_sub_inv_sq (n : ℕ) (hn : 2 ≤ n) :
    ∏ k ∈ Finset.Icc 2 n, (1 - 1 / (k : ℝ) ^ 2) = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
    norm_num
  | succ m hm ih =>
    have hmem : m + 1 ∉ Finset.Icc 2 m := by simp
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hmem, ih]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma prod_C2_factor_ge_half (s : Finset ℕ) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ s, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  let N := max 2 (s.sup id)
  have hsub : s.filter (fun p => Nat.Prime p ∧ 2 < p) ⊆ Finset.Icc 3 N := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    refine ⟨by omega, le_trans (Finset.le_sup (f := id) hp.1) (le_max_right _ _)⟩
  have hfac_pos : ∀ p ∈ Finset.Icc 3 N, (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hfac_le1 : ∀ p ∈ Finset.Icc 3 N, 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p _
    have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  have h1 : ∏ p ∈ s, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      ∏ p ∈ s.filter (fun p => Nat.Prime p ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_filter]
  rw [h1]
  have h2 : ∏ p ∈ Finset.Icc 3 N, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
      ∏ p ∈ s.filter (fun p => Nat.Prime p ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    have hdiff : Finset.Icc 3 N = (s.filter (fun p => Nat.Prime p ∧ 2 < p)) ∪
        (Finset.Icc 3 N \ s.filter (fun p => Nat.Prime p ∧ 2 < p)) :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hdiff, Finset.prod_union Finset.disjoint_sdiff]
    have hrest_le1 : ∏ p ∈ Finset.Icc 3 N \ s.filter (fun p => Nat.Prime p ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
      prod_le_one_real _ _ (fun p hp => (hfac_pos p (Finset.sdiff_subset hp)).le)
        (fun p hp => hfac_le1 p (Finset.sdiff_subset hp))
    have hA_nn : 0 ≤ ∏ p ∈ s.filter (fun p => Nat.Prime p ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
      Finset.prod_nonneg (fun p hp => (hfac_pos p (hsub hp)).le)
    nlinarith
  have h3 : (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.Icc 3 N, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    by_cases hN3 : N < 3
    · have hempty : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.prod_empty]; norm_num
    · have hshift : ∏ p ∈ Finset.Icc 3 N, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
          ∏ k ∈ Finset.Icc 2 (N - 1), (1 - 1 / (k : ℝ) ^ 2) := by
        refine Finset.prod_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
        · intro p hp; rw [Finset.mem_Icc] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Icc] at hp₁ hp₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro p hp
          rw [Finset.mem_Icc] at hp
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hshift, prod_one_sub_inv_sq (N - 1) (by omega)]
      have hpos : (0 : ℝ) < 2 * ((N - 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N - 1 by omega)
        linarith
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
      linarith
  exact h3.trans h2

lemma multipliable_C2_factor :
    Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_pos : ∀ p, 0 < f p := by
    intro p; dsimp [f]; split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · norm_num
  have hlog_sum : Summable (fun p : ℕ => Real.log (f p)) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp [one_div]
    have hcomp : Summable (fun p : ℕ => if 2 < p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
      rw [← summable_nat_add_iff 3]
      have heq : (fun n : ℕ => if 2 < n + 3 then (2 : ℝ) / (((n + 3 : ℕ) : ℝ) - 1) ^ 2 else 0) =
          (fun n : ℕ => 2 * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)) := by
        ext n; simp; ring
      rw [heq]
      exact (h2.comp_injective (fun a b h => by omega)).mul_left 2
    refine Summable.of_norm_bounded hcomp fun p => ?_
    dsimp [f]
    split_ifs with h1 h2
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h1.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := le_trans (one_div_le_one_div_of_le (by norm_num) hsq) (by norm_num)
      have hlog_neg : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hlog_ge : -(2 * x) ≤ Real.log (1 - x) := by
        have h1' : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
          rw [inv_le_iff_one_le_mul₀' (by linarith)]
          nlinarith [Real.add_one_le_exp (2 * x)]
        have h2' := Real.log_le_log (inv_pos.mpr (by linarith)) h1'
        rw [Real.log_inv, Real.log_exp] at h2'
        linarith
      rw [abs_of_nonpos hlog_neg]
      dsimp [x] at hlog_ge ⊢
      have h2x : 2 * (1 / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 := by ring
      linarith
    · exfalso; exact h2 h1.2
    · simp; positivity
    · simp
  refine ⟨Real.exp (∑' p : ℕ, Real.log (f p)), ?_⟩
  have hexp := hlog_sum.hasSum.rexp
  refine hexp.congr_fun fun p => ?_
  exact (Real.exp_log (hf_pos p)).symm

lemma C2_ge_half : (1 / 2 : ℝ) ≤ C2 := by
  unfold C2
  exact ge_of_tendsto' multipliable_C2_factor.hasProd prod_C2_factor_ge_half

lemma C2_le_one : C2 ≤ 1 := by
  unfold C2
  refine le_of_tendsto' multipliable_C2_factor.hasProd (fun s => ?_)
  refine prod_le_one_real s _ (fun p _ => ?_) (fun p _ => ?_)
  · split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · norm_num
  · split_ifs
    · have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · norm_num

lemma rho_ge_one (d : ℕ) : (1 : ℝ) ≤ rho d := by
  unfold rho
  refine one_le_prod_real _ _ fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
  rw [one_le_div (by linarith)]
  linarith

lemma Sstar_ge_one (N : ℕ) : (1 : ℝ) ≤ Sstar N := by
  unfold Sstar
  have h1 : (1 : ℝ) ≤ 2 * C2 := by linarith [C2_ge_half]
  have h2 : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    rho_ge_one N
  nlinarith

lemma Sstar_pos (N : ℕ) : (0 : ℝ) < Sstar N := lt_of_lt_of_le zero_lt_one (Sstar_ge_one N)

/-! ### Largest prime factor decomposition `m = e * q` -/

/-- Largest prime factor of `n`, or `0` if `n ≤ 1`. -/
def maxPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

lemma maxPrimeFactor_mem {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  unfold maxPrimeFactor
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.max'_mem _ hne

lemma maxPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFactor n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFactor_mem hn)

lemma maxPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFactor_mem hn)

lemma le_maxPrimeFactor {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ maxPrimeFactor n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  unfold maxPrimeFactor
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_max' _ p hp

lemma maxPrimeFactor_le_iff {n : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    (maxPrimeFactor n : ℝ) ≤ Y ↔ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y := by
  constructor
  · intro h p hp
    exact le_trans (by exact_mod_cast le_maxPrimeFactor hp) h
  · intro h
    by_cases hne : n.primeFactors.Nonempty
    · unfold maxPrimeFactor; rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact h _ (Finset.max'_mem _ hne)
    · unfold maxPrimeFactor; rw [dite_eq_right_of_eq_false (eq_false hne), Nat.cast_zero]
      exact hY

lemma maxPrimeFactor_mul_eq_right {e q : ℕ} (he : 1 ≤ e) (hq : q.Prime)
    (hlt : maxPrimeFactor e < q) :
    maxPrimeFactor (e * q) = q := by
  have hne : (e * q).primeFactors.Nonempty :=
    ⟨q, Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q e, mul_ne_zero (by omega) hq.ne_zero⟩⟩
  apply le_antisymm
  · have hmem : maxPrimeFactor (e * q) ∈ (e * q).primeFactors := by
      unfold maxPrimeFactor; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.max'_mem _ hne
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact le_trans (le_maxPrimeFactor h1) hlt.le
    · rw [hq.primeFactors, Finset.mem_singleton] at h2
      exact le_of_eq h2
  · exact le_maxPrimeFactor (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q e, mul_ne_zero (by omega) hq.ne_zero⟩)

lemma not_dvd_of_maxPrimeFactor_lt {e q : ℕ} (he : 1 ≤ e) (hq : q.Prime)
    (hlt : maxPrimeFactor e < q) : ¬ q ∣ e := by
  intro hd
  have hmem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩
  have := le_maxPrimeFactor hmem
  omega

lemma coprime_of_maxPrimeFactor_lt {e q : ℕ} (he : 1 ≤ e) (hq : q.Prime)
    (hlt : maxPrimeFactor e < q) : Nat.Coprime e q :=
  (hq.coprime_iff_not_dvd.mpr (not_dvd_of_maxPrimeFactor_lt he hq hlt)).symm

lemma eq_of_mul_maxPrimeFactor {e₁ q₁ e₂ q₂ : ℕ}
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h1 : maxPrimeFactor e₁ < q₁) (h2 : maxPrimeFactor e₂ < q₂)
    (heq : e₁ * q₁ = e₂ * q₂) : e₁ = e₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    have := congrArg maxPrimeFactor heq
    rw [maxPrimeFactor_mul_eq_right he₁ hq₁ h1, maxPrimeFactor_mul_eq_right he₂ hq₂ h2] at this
    exact this
  subst hq
  exact ⟨Nat.eq_of_mul_eq_mul_right hq₁.pos heq, rfl⟩

lemma cardFactors_mul_prime {e q : ℕ} (he : 1 ≤ e) (hq : q.Prime) :
    ArithmeticFunction.cardFactors (e * q) = ArithmeticFunction.cardFactors e + 1 := by
  rw [ArithmeticFunction.cardFactors_mul (by omega) hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hq]

lemma squarefree_mul_prime_iff {e q : ℕ} (he : 1 ≤ e) (hq : q.Prime)
    (hlt : maxPrimeFactor e < q) :
    Squarefree (e * q) ↔ Squarefree e := by
  rw [Nat.squarefree_mul (coprime_of_maxPrimeFactor_lt he hq hlt)]
  simp [hq.squarefree]

lemma primeFactors_card_mul_prime {e q : ℕ} (he : 1 ≤ e) (hq : q.Prime)
    (hlt : maxPrimeFactor e < q) :
    (e * q).primeFactors.card = e.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul (by omega) hq.ne_zero, hq.primeFactors]
  have hnot : q ∉ e.primeFactors := fun h => not_dvd_of_maxPrimeFactor_lt he hq hlt (Nat.dvd_of_mem_primeFactors h)
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnot]

lemma card_large_prime_sq_dvd (M : ℕ) {Y : ℝ} (hY : 2 ≤ Y) :
    (((Finset.Icc 1 M).filter (fun m => ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧ q ^ 2 ∣ m)).card : ℝ) ≤
      2 * (M : ℝ) / Y := by
  let Qset := (Finset.Icc (Nat.floor Y + 1) M).filter Nat.Prime
  have hsub : (Finset.Icc 1 M).filter (fun m => ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧ q ^ 2 ∣ m) ⊆
      Qset.biUnion (fun q => (Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmI, q, hqp, hqY, hqdvd⟩ := hm
    rw [Finset.mem_Icc] at hmI
    rw [Finset.mem_biUnion]
    refine ⟨q, ?_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hmI, hqdvd⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hqle : q ≤ M :=
      le_trans (le_trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) q) (Nat.le_of_dvd (by omega) hqdvd)) hmI.2
    have hqgt : Nat.floor Y < q := (Nat.floor_lt (by linarith)).mpr hqY
    exact ⟨⟨by omega, hqle⟩, hqp⟩
  have hcard1 : ((Finset.Icc 1 M).filter (fun m => ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧ q ^ 2 ∣ m)).card ≤
      ∑ q ∈ Qset, ((Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hdiv_card : ∀ q ∈ Qset, (((Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m)).card : ℝ) ≤
      (M : ℝ) / (q : ℝ) ^ 2 := by
    intro q hq
    have hqpos : 0 < q ^ 2 := by have := (Finset.mem_filter.mp hq).2.pos; positivity
    have hbij : ((Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m)).card ≤ M / q ^ 2 := by
      let f : ℕ → ℕ := fun k => k * q ^ 2
      have hsub2 : (Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m) ⊆
          (Finset.Icc 1 (M / q ^ 2)).image f := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, hmM⟩, k, hk⟩ := hm
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by dsimp [f]; linarith⟩
        · by_contra hk0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk; omega
        · exact (Nat.le_div_iff_mul_le hqpos).mpr (by linarith)
      calc _ ≤ ((Finset.Icc 1 (M / q ^ 2)).image f).card := Finset.card_le_card hsub2
        _ ≤ (Finset.Icc 1 (M / q ^ 2)).card := Finset.card_image_le
        _ = M / q ^ 2 := by simp
    calc (((Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m)).card : ℝ)
        ≤ ((M / q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hbij
      _ ≤ (M : ℝ) / ((q ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (M : ℝ) / (q : ℝ) ^ 2 := by push_cast; rfl
  have hsum_inv : ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / Y := by
    let a := Nat.floor Y + 1
    have ha2 : 2 ≤ a := by
      have : 2 ≤ Nat.floor Y := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hY)
      omega
    have hQsub : Qset ⊆ Finset.Icc a M := Finset.filter_subset _ _
    have htele : ∀ n : ℕ, 2 ≤ n → (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      rw [div_sub_div _ _ hn1.ne' hn0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdirect : ∀ m : ℕ, a ≤ m →
        ∑ n ∈ Finset.Icc a m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]
      | succ j hj ihj =>
        have hmj : j + 1 ∉ Finset.Icc a j := by simp
        have hIj : Finset.Icc a (j + 1) = insert (j + 1) (Finset.Icc a j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIj, Finset.sum_insert hmj, ihj]; push_cast; ring
    have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
      linarith
    have hIcc_tele : ∑ n ∈ Finset.Icc a M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / ((a : ℝ) - 1) := by
      by_cases haM : M < a
      · rw [Finset.Icc_eq_empty (not_le.mpr haM), Finset.sum_empty]
        positivity
      · rw [hdirect M (not_lt.mp haM)]
        have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith
    have hYle : Y ≤ 2 * ((a : ℝ) - 1) := by
      have hfl : Y < (Nat.floor Y : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hfl2 : (2 : ℝ) ≤ (Nat.floor Y : ℝ) := by
        exact_mod_cast (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hY)
      have ha_eq : (a : ℝ) - 1 = (Nat.floor Y : ℝ) := by dsimp [a]; push_cast; ring
      rw [ha_eq]; linarith
    calc ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ) ^ 2
        ≤ ∑ q ∈ Finset.Icc a M, (1 : ℝ) / (q : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc a M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum (fun n hn => htele n (le_trans ha2 (Finset.mem_Icc.mp hn).1))
      _ ≤ 1 / ((a : ℝ) - 1) := hIcc_tele
      _ ≤ 2 / Y := by rw [div_le_div_iff₀ ha1_pos (by linarith)]; linarith
  calc (((Finset.Icc 1 M).filter (fun m => ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧ q ^ 2 ∣ m)).card : ℝ)
      ≤ ∑ q ∈ Qset, (((Finset.Icc 1 M).filter (fun m => q ^ 2 ∣ m)).card : ℝ) := by exact_mod_cast hcard1
    _ ≤ ∑ q ∈ Qset, (M : ℝ) / (q : ℝ) ^ 2 := Finset.sum_le_sum hdiv_card
    _ = (M : ℝ) * ∑ q ∈ Qset, (1 : ℝ) / (q : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    _ ≤ (M : ℝ) * (2 / Y) := mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg M)
    _ = 2 * (M : ℝ) / Y := by ring

/-! ### Rankin's trick for `Y`-smooth integers -/

/-- Set of `Y`-smooth integers in `Icc 1 M`. -/
def smoothSet (M : ℕ) (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun m => ∀ p ∈ m.primeFactors, (p : ℝ) ≤ Y)

/-- Induction helper: sum of `m ^ (-σ)` over integers `m ∈ S` whose prime factors all lie in `P`
is bounded by `∏_{p ∈ P} (1 - p ^ (-σ))⁻¹`. -/
lemma sum_rpow_le_euler_of_primeFactors_subset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (hS1 : ∀ m ∈ S, 1 ≤ m) (hSp : ∀ m ∈ S, m.primeFactors ⊆ P)
    {σ : ℝ} (hσ0 : 0 < σ) :
    ∑ m ∈ S, ((m : ℝ) ^ (-σ)) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  induction P using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub1 : S ⊆ {1} := by
      intro m hm
      rw [Finset.mem_singleton]
      have hm1 := hS1 m hm
      have hpf : m.primeFactors = ∅ := Finset.subset_empty.mp (hSp m hm)
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      rw [hpf] at hmem
      exact Finset.notMem_empty p hmem
    calc ∑ m ∈ S, ((m : ℝ) ^ (-σ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), ((m : ℝ) ^ (-σ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert p P' hp_not ih =>
    rw [Finset.prod_insert hp_not]
    have hpp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    let K := (S.sup id) + 1
    -- Partition S by exponent k = m.factorization p
    have hpart : ∑ m ∈ S, ((m : ℝ) ^ (-σ)) =
        ∑ k ∈ Finset.range K, ∑ m ∈ S.filter (fun m => m.factorization p = k), ((m : ℝ) ^ (-σ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m.factorization p) (t := Finset.range K)]
      intro m hm
      rw [Finset.mem_range]
      have hm1 := hS1 m hm
      have hm_le : m ≤ S.sup id := Finset.le_sup (f := id) hm
      have hpow : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
      have hle : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd (by omega) hpow
      have hlt : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
      have h2le : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) := Nat.pow_le_pow_left hpp.two_le _
      omega
    rw [hpart]
    have hfiber : ∀ k ∈ Finset.range K,
        ∑ m ∈ S.filter (fun m => m.factorization p = k), ((m : ℝ) ^ (-σ)) ≤
          ((p : ℝ) ^ (-σ)) ^ k * ∏ q ∈ P', (1 - (q : ℝ) ^ (-σ))⁻¹ := by
      intro k _
      let Sk := (S.filter (fun m => m.factorization p = k)).image (fun m => m / p ^ k)
      have hSk1 : ∀ n ∈ Sk, 1 ≤ n := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        have hm1 := hS1 m (Finset.mem_filter.mp hm).1
        have hfk := (Finset.mem_filter.mp hm).2
        have hdvd : p ^ k ∣ m := hfk ▸ Nat.ordProj_dvd m p
        have hle : p ^ k ≤ m := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hle (pow_pos hpp.pos k)
      have hSkp : ∀ n ∈ Sk, n.primeFactors ⊆ P' := by
        intro n hn q hq
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        have hmf := Finset.mem_filter.mp hm
        have hm1 := hS1 m hmf.1
        have hfk := hmf.2
        have hdvd : p ^ k ∣ m := hfk ▸ Nat.ordProj_dvd m p
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqdvd_n : q ∣ m / p ^ k := Nat.dvd_of_mem_primeFactors hq
        have hqdvd_m : q ∣ m := dvd_trans hqdvd_n (Nat.div_dvd_of_dvd hdvd)
        have hq_in : q ∈ insert p P' := hSp m hmf.1 (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd_m, by omega⟩)
        rcases Finset.mem_insert.mp hq_in with hqeq | hqP'
        · subst hqeq
          exfalso
          have hmul : q ^ (k + 1) ∣ m := by
            obtain ⟨c, hc⟩ := hqdvd_n
            have hm_eq : m = q ^ k * (m / q ^ k) := (Nat.mul_div_cancel' hdvd).symm
            refine ⟨c, ?_⟩
            rw [hm_eq, hc, pow_succ]; ring
          have hle_fac := (hpp.pow_dvd_iff_le_factorization (by omega)).mp hmul
          omega
        · exact hqP'
      have hsum_eq : ∑ m ∈ S.filter (fun m => m.factorization p = k), ((m : ℝ) ^ (-σ)) =
          ((p : ℝ) ^ (-σ)) ^ k * ∑ n ∈ Sk, ((n : ℝ) ^ (-σ)) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun n _ => n * p ^ k) ?_ ?_ ?_ ?_
        · intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have hmf := Finset.mem_filter.mp hm
          have hdvd : p ^ k ∣ m := hmf.2 ▸ Nat.ordProj_dvd m p
          rwa [Nat.div_mul_cancel hdvd]
        · intro n₁ _ n₂ _ heq
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hpp.pos k) heq
        · intro m hm
          have hmf := Finset.mem_filter.mp hm
          have hdvd : p ^ k ∣ m := hmf.2 ▸ Nat.ordProj_dvd m p
          exact ⟨m / p ^ k, Finset.mem_image_of_mem _ hm, Nat.div_mul_cancel hdvd⟩
        · intro n _
          push_cast
          rw [Real.mul_rpow (Nat.cast_nonneg n) (by positivity), mul_comm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity)]
          congr 1; ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left
        (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)) Sk hSk1 hSkp) (by positivity)
    have hgeom : ∑ k ∈ Finset.range K, ((p : ℝ) ^ (-σ)) ^ k ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      have hlt1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hσ0)
      have hnn : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
      rw [geom_sum_eq hlt1.ne]
      have hden : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
      have hrew : (((p : ℝ) ^ (-σ)) ^ K - 1) / ((p : ℝ) ^ (-σ) - 1) =
          (1 - ((p : ℝ) ^ (-σ)) ^ K) / (1 - (p : ℝ) ^ (-σ)) := by
        have : (p : ℝ) ^ (-σ) - 1 = -(1 - (p : ℝ) ^ (-σ)) := by ring
        rw [this, div_neg]; ring
      rw [hrew, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hnn K]) hden.le
    have hP'_nn : 0 ≤ ∏ q ∈ P', (1 - (q : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_nonneg fun q hq => ?_
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hP q (Finset.mem_insert_of_mem hq)).two_le
      have : (q : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hσ0)
      positivity
    calc ∑ k ∈ Finset.range K, ∑ m ∈ S.filter (fun m => m.factorization p = k), ((m : ℝ) ^ (-σ))
        ≤ ∑ k ∈ Finset.range K, ((p : ℝ) ^ (-σ)) ^ k * ∏ q ∈ P', (1 - (q : ℝ) ^ (-σ))⁻¹ :=
          Finset.sum_le_sum hfiber
      _ = (∑ k ∈ Finset.range K, ((p : ℝ) ^ (-σ)) ^ k) * ∏ q ∈ P', (1 - (q : ℝ) ^ (-σ))⁻¹ := by
          rw [Finset.sum_mul]
      _ ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ * ∏ q ∈ P', (1 - (q : ℝ) ^ (-σ))⁻¹ :=
          mul_le_mul_of_nonneg_right hgeom hP'_nn

lemma sum_smooth_rpow_le_euler (M : ℕ) {Y σ : ℝ} (hY : 2 ≤ Y) (hσ0 : 0 < σ) :
    ∑ m ∈ smoothSet M Y, ((m : ℝ) ^ (-σ)) ≤
      ∏ p ∈ (Finset.Icc 2 (Nat.floor Y)).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  refine sum_rpow_le_euler_of_primeFactors_subset _ (fun p hp => (Finset.mem_filter.mp hp).2)
    (smoothSet M Y) (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) ?_ hσ0
  intro m hm p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpY := (Finset.mem_filter.mp hm).2 p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, (Nat.le_floor_iff (by linarith)).mpr hpY⟩, hpp⟩

lemma card_smoothSet_rankin (M : ℕ) {Y σ : ℝ} (hM : 1 ≤ M) (hY : 2 ≤ Y) (hσ0 : 0 < σ) :
    ((smoothSet M Y).card : ℝ) ≤
      (M : ℝ) ^ σ * ∏ p ∈ (Finset.Icc 2 (Nat.floor Y)).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have h1 : ((smoothSet M Y).card : ℝ) * (M : ℝ) ^ (-σ) ≤
      ∑ m ∈ smoothSet M Y, ((m : ℝ) ^ (-σ)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Nat.cast_one, one_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) σ) (Real.rpow_le_rpow (by linarith) hmM hσ0.le)
  have h2 := h1.trans (sum_smooth_rpow_le_euler M hY hσ0)
  have hMpos : (0 : ℝ) < (M : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hM) σ
  have h3 := mul_le_mul_of_nonneg_left h2 hMpos.le
  have hcancel : (M : ℝ) ^ σ * (((smoothSet M Y).card : ℝ) * (M : ℝ) ^ (-σ)) =
      ((smoothSet M Y).card : ℝ) := by
    rw [← mul_assoc, mul_comm ((M : ℝ) ^ σ), mul_assoc, ← Real.rpow_add (by exact_mod_cast hM),
        show σ + -σ = 0 by ring, Real.rpow_zero, mul_one]
  rwa [hcancel] at h3

lemma sum_inv_Icc_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hmem]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
          -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := by
        rw [Real.log_div hkpos.ne' hk1pos.ne']; push_cast; ring
      rw [hlog]
      have hle := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hsub] at hle
      linarith
    linarith

lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  nlinarith [Real.add_one_le_exp (2 * x)]

lemma sN_le_one_add_log_omega (N : ℕ) :
    sN N ≤ 1 + Real.log ((N.primeFactors.card + 1 : ℕ) : ℝ) := by
  unfold sN
  let S := N.primeFactors.filter (fun p => 2 < p)
  let e := S.orderEmbOfFin rfl
  have hge_nat : ∀ k : ℕ, ∀ hk : k < S.card, k + 1 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : e ⟨0, hk⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩
      have hgt := (Finset.mem_filter.mp hmem).2
      omega
    | succ j ih =>
      intro hk
      have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hk⟩ := e.strictMono (show (⟨j, by omega⟩ : Fin S.card) < ⟨j + 1, hk⟩ from Nat.lt_succ_self j)
      have hj := ih (by omega)
      omega
  have hge : ∀ i : Fin S.card, i.1 + 1 ≤ e i := fun i => hge_nat i.1 i.2
  have hsum_eq : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) = ∑ i : Fin S.card, (1 : ℝ) / ((e i : ℕ) : ℝ) := by
    rw [← Finset.sum_coe_sort S]
    symm
    exact Fintype.sum_equiv (Finset.orderIsoOfFin S rfl).toEquiv _ _ (fun _ => rfl)
  rw [hsum_eq]
  have hsum_le : ∑ i : Fin S.card, (1 : ℝ) / ((e i : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (S.card + 1), (1 : ℝ) / (k : ℝ) := by
    have h1 : ∑ i : Fin S.card, (1 : ℝ) / ((e i : ℕ) : ℝ) ≤
        ∑ i : Fin S.card, (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i _ =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge i)
    have h2 : ∑ i : Fin S.card, (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 S.card, (1 : ℝ) / (k : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ))]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have h3 : ∑ k ∈ Finset.Icc 1 S.card, (1 : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (S.card + 1), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ _))
        (fun _ _ _ => by positivity)
    exact h1.trans (h2 ▸ h3)
  have h4 := sum_inv_Icc_le_one_add_log (S.card + 1) (by omega)
  have hScard : S.card ≤ N.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hlog : Real.log ((S.card + 1 : ℕ) : ℝ) ≤ Real.log ((N.primeFactors.card + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hScard 1)
  linarith

lemma m_pow_div_factorial_ge {m L2 R : ℝ} {r' : ℕ} (hR : 0 < R) (hL2 : 1 ≤ L2)
    (hm : L2 / 2 ≤ m) (hr' : (r' : ℝ) ≤ R * L2) :
    Real.exp (-(R * Real.log (2 * R + 2)) * L2) ≤ m ^ r' / (Nat.factorial r' : ℝ) := by
  have hm_pos : 0 < m := by linarith
  by_cases hr0 : r' = 0
  · subst hr0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    apply Real.exp_le_one_iff.mpr
    have hlog_pos : 0 ≤ Real.log (2 * R + 2) := Real.log_nonneg (by linarith)
    nlinarith
  · have hfac : (Nat.factorial r' : ℝ) ≤ (r' : ℝ) ^ r' := by exact_mod_cast Nat.factorial_le_pow r'
    have hr_pos : (0 : ℝ) < r' := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hratio : 1 / (2 * R + 2) ≤ m / (r' : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hr_pos]; nlinarith
    have h1 : (1 / (2 * R + 2)) ^ r' ≤ m ^ r' / (Nat.factorial r' : ℝ) := by
      calc (1 / (2 * R + 2)) ^ r'
          ≤ (m / (r' : ℝ)) ^ r' := pow_le_pow_left₀ (by positivity) hratio r'
        _ = m ^ r' / (r' : ℝ) ^ r' := div_pow m (r' : ℝ) r'
        _ ≤ m ^ r' / (Nat.factorial r' : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg hm_pos.le r') (by positivity) hfac
    have h2 : Real.exp (-(R * Real.log (2 * R + 2)) * L2) ≤ (1 / (2 * R + 2)) ^ r' := by
      have hbase_pos : 0 < 2 * R + 2 := by linarith
      have hlog_nn : 0 ≤ Real.log (2 * R + 2) := Real.log_nonneg (by linarith)
      rw [one_div, inv_pow, ← Real.exp_log (pow_pos hbase_pos r'), Real.log_pow, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      nlinarith
    exact h2.trans h1

/-! ### Chebyshev & Mertens elementary upper bound -/

lemma prime_dvd_choose_two_mul_add_one {m p : ℕ} (hp : p.Prime) (hlo : m + 1 < p) (hhi : p ≤ 2 * m + 1) :
    p ∣ Nat.choose (2 * m + 1) m := by
  have hmul : Nat.choose (2 * m + 1) m * (m.factorial * (m + 1).factorial) = (2 * m + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h; linarith
  have hdvd_num : p ∣ (2 * m + 1).factorial := hp.dvd_factorial.mpr hhi
  rw [← hmul] at hdvd_num
  rcases hp.dvd_mul.mp hdvd_num with h1 | h2
  · exact h1
  · exfalso
    rcases hp.dvd_mul.mp h2 with h3 | h4
    · have := hp.dvd_factorial.mp h3; omega
    · have := hp.dvd_factorial.mp h4; omega

def chebTheta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)

lemma chebTheta_step (m : ℕ) :
    chebTheta (2 * m + 1) - chebTheta (m + 1) ≤ (2 * m + 1 : ℝ) * Real.log 2 := by
  let S := (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime
  have hdiff : chebTheta (2 * m + 1) - chebTheta (m + 1) = ∑ p ∈ S, Real.log (p : ℝ) := by
    unfold chebTheta
    have hsub : (Finset.range (m + 2)).filter Nat.Prime ⊆ (Finset.range (2 * m + 2)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hsdiff : ((Finset.range (2 * m + 2)).filter Nat.Prime) \
        ((Finset.range (m + 2)).filter Nat.Prime) = S := by
      ext p; simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h1, hp⟩, h2⟩
        refine ⟨⟨?_, by omega⟩, hp⟩
        by_contra hle; exact h2 ⟨by omega, hp⟩
      · intro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun ⟨h3, _⟩ => by omega⟩
    rw [← Finset.sum_sdiff hsub, hsdiff]; ring
  rw [hdiff]
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * m + 1) m := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hI := Finset.mem_Ioc.mp hmem.1
    exact prime_dvd_choose_two_mul_add_one hmem.2 hI.1 hI.2
  have hchoose_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
  have hchoose_le : Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m + 1) := by
    calc Nat.choose (2 * m + 1) m
        ≤ ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * m + 1) := Nat.sum_range_choose (2 * m + 1)
  have hprod_nat : ∏ p ∈ S, p ≤ 2 ^ (2 * m + 1) := le_trans (Nat.le_of_dvd hchoose_pos hdvd) hchoose_le
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ (2 : ℝ) ^ (2 * m + 1) := by
    have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    simpa [Nat.cast_prod] using this
  have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)]
  calc Real.log (∏ p ∈ S, (p : ℝ))
      ≤ Real.log ((2 : ℝ) ^ (2 * m + 1)) := Real.log_le_log hprod_pos hprod_le
    _ = ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * m + 1)
    _ = (2 * m + 1 : ℝ) * Real.log 2 := by push_cast; rfl

lemma chebTheta_mono : Monotone chebTheta := by
  intro a b hab
  unfold chebTheta
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.add_le_add_right hab 1)))
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))

lemma chebTheta_le (n : ℕ) : chebTheta n ≤ 4 * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n ≤ 4
    · have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 2 n := by
        intro p hp; rw [Finset.mem_filter, Finset.mem_range] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
      have hlog_le : ∀ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ 4 := by
        intro p hp
        have hp4 : (p : ℝ) ≤ 4 := by
          have := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1); exact_mod_cast (by omega : p ≤ 4)
        have hlt : Real.log (p : ℝ) ≤ (p : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
        linarith
      calc chebTheta n
          ≤ ∑ _p ∈ (Finset.range (n + 1)).filter Nat.Prime, (4 : ℝ) := Finset.sum_le_sum hlog_le
        _ = (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) * 4 := by simp
        _ ≤ (n : ℝ) * 4 := by
            have hc : ((Finset.range (n + 1)).filter Nat.Prime).card ≤ n := by
              calc _ ≤ (Finset.Icc 2 n).card := Finset.card_le_card hsub
                _ = n + 1 - 2 := Nat.card_Icc 2 n
                _ ≤ n := by omega
            have hcR : (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) ≤ n := by exact_mod_cast hc
            linarith
        _ = 4 * (n : ℝ) := by ring
    · push Not at hn4
      let m := n / 2
      have hm1 : m + 1 < n := by omega
      have hn_le : n ≤ 2 * m + 1 := by omega
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h1 := chebTheta_mono hn_le
      have h2 := chebTheta_step m
      have h3 := ih (m + 1) hm1
      have hmR : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
        have hnat : 2 * m ≤ n := by omega
        have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        push_cast; linarith
      have h2m1 : (2 * m + 1 : ℝ) ≤ (n : ℝ) + 1 := by
        have hnat : 2 * m ≤ n := by omega
        have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

lemma sum_inv_primes_le_mertens (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      12 * Real.log (Real.log (N : ℝ)) + 30 := by
  let K := Nat.log 2 N + 1
  have hlog2_23 : (2 / 3 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (2 / 3 : ℝ) < 2 := by
      have hcube : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have he2 : Real.exp 2 < 8 := by
        have := Real.exp_one_lt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have hpos : 0 < Real.exp (2 / 3 : ℝ) := Real.exp_pos _
      by_contra hge; push Not at hge
      have h2 : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      norm_num at h2; linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    by_cases hp2 : p = 2
    · subst hp2; exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      let k := Nat.log 2 (p - 1)
      have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hklo : 2 ^ k < p := by
        have h := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
        dsimp [k]; omega
      have hkhi : p ≤ 2 ^ (k + 1) := by
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
        dsimp [k]; omega
      have hkK : k ≤ K := by
        have : Nat.log 2 (p - 1) ≤ Nat.log 2 N := Nat.log_mono_right (by omega); omega
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hklo, hkhi⟩, hp.2⟩⟩
  have hblock12 : ∀ k ∈ Finset.Icc 1 K,
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 12 / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k * ((k : ℝ) * Real.log 2) := by positivity
    have hterm : ∀ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2)) := by
      intro p hp
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hp_ge : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hI.1.le
      have hlogp : (k : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
        calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
          _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hp_ge
      rw [div_le_div_iff₀ (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) hden_pos]
      have hmul_le := mul_le_mul hp_ge hlogp (by positivity) (by positivity)
      linarith
    have hsum1 : ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2)) := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum hterm
    have hsum_le_th : ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        chebTheta (2 ^ (k + 1)) := by
      unfold chebTheta
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
      intro p hp; rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2⟩
    calc ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ chebTheta (2 ^ (k + 1)) / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2)) :=
          hsum1.trans (div_le_div_of_nonneg_right hsum_le_th hden_pos.le)
      _ ≤ (4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2)) :=
          div_le_div_of_nonneg_right (chebTheta_le _) hden_pos.le
      _ = 8 / ((k : ℝ) * Real.log 2) := by
          push_cast; rw [pow_succ]; field_simp; ring
      _ ≤ 12 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith
  have hK_le : (K : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    dsimp [K]; push_cast; nlinarith
  have hlogN1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hN3
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h3
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log (N : ℝ)) + Real.log 3 := by
    have hKpos : (0 : ℝ) < K := by dsimp [K]; positivity
    have hK3 : (K : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    calc Real.log (K : ℝ) ≤ Real.log (3 * Real.log (N : ℝ)) := Real.log_le_log hKpos hK3
      _ = Real.log 3 + Real.log (Real.log (N : ℝ)) := Real.log_mul (by norm_num) (by linarith)
      _ = Real.log (Real.log (N : ℝ)) + Real.log 3 := by ring
  have hlog3_12 : Real.log 3 ≤ 1.2 := by
    have hlt : (3 : ℝ) < Real.exp 1.2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
      have heq : Real.exp (1.2 : ℝ) = Real.exp 1 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
      rw [heq]; nlinarith
    simpa [Real.log_exp] using (Real.log_lt_log (by norm_num) hlt).le
  have h1 : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 K, 12 / (k : ℝ) := by
    calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ insert 2 ((Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)),
            (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 : ℝ) / 2 + ∑ p ∈ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) := by
          by_cases h2 : 2 ∈ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)
          · rw [Finset.insert_eq_of_mem h2]; linarith
          · rw [Finset.sum_insert h2]; norm_num
      _ ≤ (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 K,
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          gcongr
          exact sum_biUnion_le_real (Finset.Icc 1 K)
            (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)
            (fun p => (1 : ℝ) / (p : ℝ)) (fun _ => by positivity)
      _ ≤ (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 K, 12 / (k : ℝ) := by
          gcongr with k hk; exact hblock12 k hk
  have h2 : ∑ k ∈ Finset.Icc 1 K, (12 : ℝ) / (k : ℝ) =
      12 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have h3 := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log K (by dsimp [K]; omega)) (by norm_num : (0 : ℝ) ≤ 12)
  linarith

lemma card_smoothSet_quant (M : ℕ) {Y : ℝ} (hM : 3 ≤ M) (hY : 16 ≤ Y) :
    let u : ℝ := Real.log (M : ℝ) / Real.log Y
    ((smoothSet M Y).card : ℝ) ≤
      Real.exp 130 * (M : ℝ) * Real.exp (-u / 2) * (Real.log Y) ^ 48 := by
  intro u
  have hlogY_gt2 : (2 : ℝ) < Real.log Y := by
    have h1 : Real.exp 2 < 16 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 hY)
  have hlogY_pos : 0 < Real.log Y := by linarith
  let σ : ℝ := 1 - 1 / (2 * Real.log Y)
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by
    dsimp [σ]
    have : 1 / (2 * Real.log Y) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hσ_pos : 0 < σ := by linarith
  have hrank := card_smoothSet_rankin M (by omega) (by linarith : (2 : ℝ) ≤ Y) hσ_pos
  have hMpow : (M : ℝ) ^ σ = (M : ℝ) * Real.exp (-u / 2) := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    rw [Real.rpow_def_of_pos hMpos]
    dsimp [σ, u]
    have hsplit : Real.log (M : ℝ) * (1 - 1 / (2 * Real.log Y)) =
        Real.log (M : ℝ) + -(Real.log (M : ℝ) / Real.log Y) / 2 := by
      field_simp; ring
    rw [hsplit, Real.exp_add, Real.exp_log hMpos]
  let P := (Finset.Icc 2 (Nat.floor Y)).filter Nat.Prime
  let Psmall := P.filter (fun p => p ≤ 4)
  let Plarge := P.filter (fun p => 4 < p)
  have hPsplit : ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ =
      (∏ p ∈ Psmall, (1 - (p : ℝ) ^ (-σ))⁻¹) * (∏ p ∈ Plarge, (1 - (p : ℝ) ^ (-σ))⁻¹) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 4)]
    congr 1; refine Finset.prod_congr ?_ (fun _ _ => rfl); ext p; simp [Plarge]
  have hsmall_le : ∏ p ∈ Psmall, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 16 := by
    have hfac : ∀ p ∈ Psmall, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 4 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      have hpow : (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by linarith)]
        have h1 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
          have hpow4 : ((4 / 3 : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
        have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) ^ σ :=
          le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_ge)
            (Real.rpow_le_rpow (by norm_num) hp2 hσ_pos.le)
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hcard : Psmall.card ≤ 2 := by
      have hsub : Psmall ⊆ {2, 3} := by
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h3 := h2.two_le
        have hnot4 : p ≠ 4 := fun h => by subst h; exact absurd h2 (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans (by decide)
    calc ∏ p ∈ Psmall, (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ _p ∈ Psmall, (4 : ℝ) :=
          prod_le_prod_real _ _ _ (fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
            have : (p : ℝ) ^ (-σ) < 1 := by
              rw [Real.rpow_neg (by linarith)]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hσ_pos)
            positivity) hfac
      _ = (4 : ℝ) ^ Psmall.card := by simp
      _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
      _ = 16 := by norm_num
  have hlarge_le : ∏ p ∈ Plarge, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (4 * ∑ p ∈ Plarge, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      have : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hσ_pos)
      positivity
    · have hp_gt4 : 4 < p := (Finset.mem_filter.mp hp).2
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      have hpY : (p : ℝ) ≤ Y := by
        have hfl := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
        exact le_trans (by exact_mod_cast hfl) (Nat.floor_le (by linarith))
      have hpow_le : (p : ℝ) ^ (-σ) ≤ 2 / (p : ℝ) := by
        have hdecomp : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 / (2 * Real.log Y)) / (p : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add (by linarith)]
          congr 1; dsimp [σ]; ring
        rw [hdecomp]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        rw [Real.rpow_def_of_pos (by linarith)]
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log Y := Real.log_le_log (by linarith) hpY
        have hexp_arg : Real.log (p : ℝ) * (1 / (2 * Real.log Y)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr hexp_arg).trans hhalf
      have hhalf : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
        have : 2 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact hpow_le.trans this
      calc (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := inv_one_sub_le_exp_two_mul (by positivity) hhalf
        _ ≤ Real.exp (2 * (2 / (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (4 * (1 / (p : ℝ))) := by congr 1; ring
  have hsum_mert : ∑ p ∈ Plarge, (1 : ℝ) / (p : ℝ) ≤ 12 * Real.log (Real.log Y) + 30 := by
    have hfl3 : 3 ≤ Nat.floor Y := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
    have hsub : Plarge ⊆ (Finset.range (Nat.floor Y + 1)).filter Nat.Prime := by
      intro p hp
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp h1.1).2; omega), h1.2⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_primes_le_mertens (Nat.floor Y) hfl3)
    have hlog_le : Real.log (Real.log (Nat.floor Y : ℝ)) ≤ Real.log (Real.log Y) := by
      have hfl_ge3 : (3 : ℝ) ≤ (Nat.floor Y : ℝ) := by exact_mod_cast hfl3
      have hlogfl_pos : 0 < Real.log (Nat.floor Y : ℝ) := Real.log_pos (by linarith)
      exact Real.log_le_log hlogfl_pos (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))
    linarith
  have hprod_bound : ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp 130 * (Real.log Y) ^ 48 := by
    rw [hPsplit]
    have h16 : (16 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
      have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h4le : Real.exp 4 ≤ Real.exp 10 := Real.exp_le_exp.mpr (by norm_num)
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hexp_large : Real.exp (4 * ∑ p ∈ Plarge, (1 : ℝ) / (p : ℝ)) ≤
        Real.exp 120 * (Real.log Y) ^ 48 := by
      calc Real.exp (4 * ∑ p ∈ Plarge, (1 : ℝ) / (p : ℝ))
          ≤ Real.exp (4 * (12 * Real.log (Real.log Y) + 30)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 120 * Real.exp (48 * Real.log (Real.log Y)) := by rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp 120 * (Real.log Y) ^ 48 := by
            rw [show (48 : ℝ) * Real.log (Real.log Y) = ((48 : ℕ) : ℝ) * Real.log (Real.log Y) by norm_num,
                ← Real.log_pow, Real.exp_log (pow_pos hlogY_pos 48)]
    have hprod_nn : 0 ≤ ∏ p ∈ Plarge, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      have : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hσ_pos)
      positivity
    calc (∏ p ∈ Psmall, (1 - (p : ℝ) ^ (-σ))⁻¹) * (∏ p ∈ Plarge, (1 - (p : ℝ) ^ (-σ))⁻¹)
        ≤ Real.exp 10 * (Real.exp 120 * (Real.log Y) ^ 48) :=
          mul_le_mul (hsmall_le.trans h16) (hlarge_le.trans hexp_large) hprod_nn (by positivity)
      _ = Real.exp 130 * (Real.log Y) ^ 48 := by rw [← mul_assoc, ← Real.exp_add]; norm_num
  calc ((smoothSet M Y).card : ℝ)
      ≤ (M : ℝ) ^ σ * ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := hrank
    _ = ((M : ℝ) * Real.exp (-u / 2)) * ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by rw [hMpow]
    _ ≤ ((M : ℝ) * Real.exp (-u / 2)) * (Real.exp 130 * (Real.log Y) ^ 48) :=
        mul_le_mul_of_nonneg_left hprod_bound (by positivity)
    _ = Real.exp 130 * (M : ℝ) * Real.exp (-u / 2) * (Real.log Y) ^ 48 := by ring

/-! ### Short-interval small-`ω(N)` exceptional bound -/

lemma card_large_primeFactors_le {N M K : ℕ} {y : ℝ} (hN1 : 1 ≤ N) (hNM : N ≤ M)
    (hy : 1 < y) (hyK : (M : ℝ) < y ^ K) :
    (N.primeFactors.filter (fun p : ℕ => y < (p : ℝ))).card ≤ K := by
  by_contra hgt
  push Not at hgt
  let S := N.primeFactors.filter (fun p : ℕ => y < (p : ℝ))
  have hprod_dvd : (∏ p ∈ S, p) ∣ N := by
    refine Finset.prod_primes_dvd N (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime) ?_
    intro p hp; exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ (N : ℝ) := by
    have hnat : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd (by omega) hprod_dvd
    have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_prod] using this
  have hprod_gt : y ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    calc y ^ S.card = ∏ _p ∈ S, y := by simp
      _ ≤ ∏ p ∈ S, (p : ℝ) := prod_le_prod_real _ _ _ (fun _ _ => by linarith) (fun p hp => (Finset.mem_filter.mp hp).2.le)
  have hy_pow : y ^ K ≤ y ^ S.card := pow_le_pow_right₀ hy.le hgt.le
  have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  linarith

lemma sum_inv_powersetCard_primes_le (P : Finset ℕ) (r : ℕ) :
    ∑ S ∈ P.powersetCard r, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) := by
  have hmul : (Nat.factorial r : ℝ) * ∑ S ∈ P.powersetCard r, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r := by
    induction r with
    | zero => simp
    | succ k ih =>
      have hstep : ((k + 1 : ℕ) : ℝ) *
          ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
          ∑ p ∈ P, (1 : ℝ) / (p : ℝ) *
            ∑ S' ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ) := by
        have hL : ((k + 1 : ℕ) : ℝ) *
            ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
            ∑ S ∈ P.powersetCard (k + 1), ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
        rw [hL]
        have hswap : ∑ S ∈ P.powersetCard (k + 1), ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) =
            ∑ p ∈ P, ∑ S ∈ (P.powersetCard (k + 1)).filter (fun S => p ∈ S),
              (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := by
          trans ∑ S ∈ P.powersetCard (k + 1), ∑ p ∈ P, if p ∈ S then (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) else 0
          · refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_filter]
            have hsub := (Finset.mem_powersetCard.mp hS).1
            have hfeq : P.filter (fun p => p ∈ S) = S := by
              ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [hfeq]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter]
        rw [hswap]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.erase p) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.erase_subset_erase p hS.1.1, ?_⟩
          rw [Finset.card_erase_of_mem hS.2, hS.1.2]; omega
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
        · intro S' hS'
          rw [Finset.mem_powersetCard] at hS'
          have hpnot : p ∉ S' := fun h => (Finset.mem_erase.mp (hS'.1 h)).1 rfl
          refine ⟨insert p S', ?_, Finset.erase_insert hpnot⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset hp (hS'.1.trans (Finset.erase_subset p P)), ?_⟩,
            Finset.mem_insert_self p S'⟩
          rw [Finset.card_insert_of_notMem hpnot, hS'.2]
        · intro S hS
          rw [Finset.mem_filter] at hS
          have hprod : (∏ q ∈ S, q) = p * (∏ q ∈ S.erase p, q) :=
            (Finset.mul_prod_erase S id hS.2).symm
          rw [hprod]; push_cast; ring
      have hrec : ((k + 1).factorial : ℝ) *
          ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
          (k.factorial : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) *
            ∑ S' ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) *
              ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)
            = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) *
                ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hstep]
      rw [hrec, Finset.mul_sum]
      calc ∑ p ∈ P, (k.factorial : ℝ) * ((1 : ℝ) / (p : ℝ) *
              ∑ S' ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ))
          ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) * ((k.factorial : ℝ) *
              ∑ S' ∈ P.powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hle : ∑ S' ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ) ≤
                ∑ S' ∈ P.powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (Finset.erase_subset p P))
                (fun _ _ _ => by positivity)
            have hfac_hp : 0 ≤ (k.factorial : ℝ) * ((1 : ℝ) / (p : ℝ)) := by positivity
            have hmul_le := mul_le_mul_of_nonneg_left hle hfac_hp
            linarith
        _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * ((k.factorial : ℝ) *
              ∑ S' ∈ P.powersetCard k, (1 : ℝ) / ((∏ q ∈ S', q : ℕ) : ℝ)) := by rw [Finset.sum_mul]
        _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (k + 1) := by rw [pow_succ']
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r)]
  linarith

lemma card_multiples_Icc_le (a len d : ℕ) (hd : 1 ≤ d) :
    (((Finset.Icc a (a + len)).filter (fun N => d ∣ N)).card : ℝ) ≤ (len : ℝ) / (d : ℝ) + 1 := by
  let f : ℕ → ℕ := fun N => (N - a) / d
  have hmaps : ∀ N ∈ (Finset.Icc a (a + len)).filter (fun N => d ∣ N), f N ∈ Finset.range (len / d + 1) := by
    intro N hN
    rw [Finset.mem_filter, Finset.mem_Icc] at hN
    rw [Finset.mem_range]
    have hle : N - a ≤ len := by omega
    have hdiv := Nat.div_le_div_right (c := d) hle
    dsimp [f]; omega
  have hinj : Set.InjOn f ((Finset.Icc a (a + len)).filter (fun N => d ∣ N)) := by
    intro N₁ h₁ N₂ h₂ heq
    have h1 := Finset.mem_filter.mp h₁
    have h2 := Finset.mem_filter.mp h₂
    have h1I := Finset.mem_Icc.mp h1.1
    have h2I := Finset.mem_Icc.mp h2.1
    dsimp [f] at heq
    obtain ⟨k₁, hk₁⟩ := h1.2
    obtain ⟨k₂, hk₂⟩ := h2.2
    have hmod1 : (N₁ - a) / d * d ≤ N₁ - a := Nat.div_mul_le_self _ d
    have hlt1 : N₁ - a < ((N₁ - a) / d + 1) * d := by
      have hdm := Nat.div_add_mod (N₁ - a) d
      have hml := Nat.mod_lt (N₁ - a) (by omega : 0 < d)
      nlinarith
    have hmod2 : (N₂ - a) / d * d ≤ N₂ - a := Nat.div_mul_le_self _ d
    have hlt2 : N₂ - a < ((N₂ - a) / d + 1) * d := by
      have hdm := Nat.div_add_mod (N₂ - a) d
      have hml := Nat.mod_lt (N₂ - a) (by omega : 0 < d)
      nlinarith
    rw [heq] at hmod1 hlt1
    have hexp1 : ((N₂ - a) / d + 1) * d = (N₂ - a) / d * d + d := by ring
    rw [hexp1] at hlt1 hlt2
    have hdiff1 : N₁ < N₂ + d := by omega
    have hdiff2 : N₂ < N₁ + d := by omega
    rw [hk₁, hk₂] at hdiff1 hdiff2 ⊢
    have hk : k₁ = k₂ := by nlinarith
    rw [hk]
  have hcard : ((Finset.Icc a (a + len)).filter (fun N => d ∣ N)).card ≤ len / d + 1 := by
    calc _ ≤ (Finset.range (len / d + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = len / d + 1 := Finset.card_range _
  calc (((Finset.Icc a (a + len)).filter (fun N => d ∣ N)).card : ℝ)
      ≤ ((len / d + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((len / d : ℕ) : ℝ) + 1 := by push_cast; rfl
    _ ≤ (len : ℝ) / (d : ℝ) + 1 := by linarith [Nat.cast_div_le (m := len) (n := d) (α := ℝ)]

lemma pow_div_exp_le_factorial (r : ℕ) :
    ((r : ℝ) / Real.exp 1) ^ r ≤ (Nat.factorial r : ℝ) := by
  have hterm : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos (r : ℝ))]
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos r)] at hterm
  linarith

set_option maxHeartbeats 400000 in
lemma small_omega_short_interval (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ Kω : ℝ, 1 ≤ Kω ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ a len : ℕ, X ≤ a → a + len ≤ 2 * X → (X : ℝ) ^ ((8 : ℝ) / 33 + ε) ≤ (len : ℝ) →
        (((Finset.Icc a (a + len)).filter (fun N =>
            Kω * Real.log (Real.log (X : ℝ)) < (N.primeFactors.card : ℝ))).card : ℝ) ≤
          2 * (len : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let Mpar : ℝ := max (10 * A) 10
  have hMpar10 : 10 ≤ Mpar := le_max_right _ _
  have hMparA : 10 * A ≤ Mpar := le_max_left _ _
  let Kω : ℝ := 1200 * Mpar
  refine ⟨Kω, by dsimp [Kω]; linarith, ?_⟩
  have hL_lim : Filter.Tendsto (fun x : ℝ => Real.log x / Real.log (Real.log x)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.exp u / u) Filter.atTop Filter.atTop := by
      simpa [Real.rpow_one] using Real.tendsto_exp_div_pow_atTop 1
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    refine (h1.comp h2).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
    have hlogx : 0 < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 1) hx
      rw [Real.log_exp] at h; linarith
    simp only [Function.comp_apply, Real.exp_log hlogx]
  have hpow_lim : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ A / x ^ ((1 : ℝ) / 30)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 30 by norm_num)).tendsto_div_nhds_zero
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hL_lim.eventually_ge_atTop (10000 * Mpar))
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (hpow_lim.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num)))
  let X₀ : ℕ := max 16 (max (⌈Real.exp (Real.exp 100)⌉₊ + 1) (max (⌈X1⌉₊ + 1) (⌈X2⌉₊ + 1)))
  refine ⟨X₀, le_max_left _ _, fun X hX a len haX halen hlen => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ee : Real.exp (Real.exp 100) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 100)⌉₊ ≤ X := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX); omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hX_X1 : X1 ≤ (X : ℝ) := by
    have h1 : ⌈X1⌉₊ ≤ X := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)); omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hX_X2 : X2 ≤ (X : ℝ) := by
    have h1 : ⌈X2⌉₊ ≤ X := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)); omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  set L : ℝ := Real.log (X : ℝ)
  set L2 : ℝ := Real.log L
  have hL_ge : Real.exp 100 ≤ L := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX_ee
  have hL2_ge : (100 : ℝ) ≤ L2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_ge
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 100) hL_ge
  have hL2_pos : 0 < L2 := by linarith
  have hL_div : 10000 * Mpar ≤ L / L2 := hX1 (X : ℝ) hX_X1
  let y : ℝ := (X : ℝ) ^ (1 / (1000 * Mpar * L2))
  let r : ℕ := ⌈100 * Mpar * L2⌉₊
  let Kbig : ℕ := ⌈1000 * Mpar * L2⌉₊ + 1
  have hr_ge : 100 * Mpar * L2 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ 100 * Mpar * L2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hr_pos : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hlogy : Real.log y = L / (1000 * Mpar * L2) := by
    dsimp [y]; rw [Real.log_rpow hXpos]; ring
  have hlogy_ge : (10 : ℝ) ≤ Real.log y := by
    rw [hlogy, le_div_iff₀ (by positivity)]
    have h1 : 10000 * Mpar * L2 ≤ L := (le_div_iff₀ hL2_pos).mp hL_div
    linarith
  have hy_gt1 : 1 < y := (Real.log_pos_iff (by dsimp [y]; positivity)).mp (by linarith)
  have hy_ge16 : 16 ≤ y := by
    have h1 : Real.log 16 ≤ Real.log y := by
      have : Real.log 16 ≤ 4 := by
        have hlt : (16 : ℝ) ≤ Real.exp 4 := by
          have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2.le 4
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) hlt
      linarith
    exact (Real.log_le_log_iff (by norm_num) (by dsimp [y]; positivity)).mp h1
  have hyKbig : ((2 * X : ℕ) : ℝ) < y ^ Kbig := by
    have hlog2X : Real.log ((2 * X : ℕ) : ℝ) < (Kbig : ℝ) * Real.log y := by
      have hKbig_ge : 1000 * Mpar * L2 + 1 ≤ (Kbig : ℝ) := by
        dsimp [Kbig]; push_cast; linarith [Nat.le_ceil (1000 * Mpar * L2)]
      have hlog2 : Real.log 2 < 10 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hmul : (Kbig : ℝ) * Real.log y ≥ L + 10 := by
        rw [hlogy]
        calc (Kbig : ℝ) * (L / (1000 * Mpar * L2))
            ≥ (1000 * Mpar * L2 + 1) * (L / (1000 * Mpar * L2)) :=
              mul_le_mul_of_nonneg_right hKbig_ge (by positivity)
          _ = L + L / (1000 * Mpar * L2) := by field_simp
          _ ≥ L + 10 := by linarith [hlogy_ge, hlogy]
      have h2X : Real.log ((2 * X : ℕ) : ℝ) = Real.log 2 + L := by
        push_cast; rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith
    have h1 := Real.exp_lt_exp.mpr hlog2X
    rw [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (pow_pos (by linarith) Kbig)] at h1
    exact h1
  let Bad := (Finset.Icc a (a + len)).filter (fun N => Kω * L2 < (N.primeFactors.card : ℝ))
  let P := (Finset.Icc 2 (Nat.floor y)).filter Nat.Prime
  have hbad_small : ∀ N ∈ Bad, r ≤ (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card := by
    intro N hN
    rw [Finset.mem_filter, Finset.mem_Icc] at hN
    have hN1 : 1 ≤ N := by omega
    have hN2X : N ≤ 2 * X := by omega
    have hbig := card_large_primeFactors_le hN1 hN2X hy_gt1 hyKbig
    have hsplit : N.primeFactors.card =
        (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card +
        (N.primeFactors.filter (fun p : ℕ => y < (p : ℝ))).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := N.primeFactors) (p := fun p : ℕ => (p : ℝ) ≤ y)
      rw [← h1]; congr 2; ext p; simp [not_le]
    have hKbig_le : (Kbig : ℝ) ≤ 1000 * Mpar * L2 + 2 := by
      dsimp [Kbig]; push_cast
      linarith [(Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1000 * Mpar * L2)).le]
    have hsmall_gt : (r : ℝ) ≤ ((N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) := by
      have hspR : (N.primeFactors.card : ℝ) =
          ((N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
          ((N.primeFactors.filter (fun p : ℕ => y < (p : ℝ))).card : ℝ) := by exact_mod_cast hsplit
      have hbigR : ((N.primeFactors.filter (fun p : ℕ => y < (p : ℝ))).card : ℝ) ≤ (Kbig : ℝ) := by exact_mod_cast hbig
      dsimp [Kω] at hN
      nlinarith
    exact_mod_cast hsmall_gt
  have hbad_sub : Bad ⊆ (P.powersetCard r).biUnion (fun S =>
      (Finset.Icc a (a + len)).filter (fun N => (∏ p ∈ S, p) ∣ N)) := by
    intro N hN
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hbad_small N hN)
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩, ?_⟩
    · intro p hp
      have hpf := Finset.mem_filter.mp (hSsub hp)
      have hpp := Nat.prime_of_mem_primeFactors hpf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, (Nat.le_floor_iff (by linarith)).mpr hpf.2⟩, hpp⟩
    · rw [Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp hN).1, ?_⟩
      refine Finset.prod_primes_dvd N (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hSsub hp)).1).prime) ?_
      intro p hp; exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hSsub hp)).1
  have hbad_card : (Bad.card : ℝ) ≤
      ∑ S ∈ P.powersetCard r, ((len : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) + 1) := by
    have h1 : Bad.card ≤ ∑ S ∈ P.powersetCard r,
        ((Finset.Icc a (a + len)).filter (fun N => (∏ p ∈ S, p) ∣ N)).card :=
      (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    calc (Bad.card : ℝ)
        ≤ ∑ S ∈ P.powersetCard r,
            (((Finset.Icc a (a + len)).filter (fun N => (∏ p ∈ S, p) ∣ N)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ S ∈ P.powersetCard r, ((len : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) + 1) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hpos : 1 ≤ ∏ p ∈ S, p := by
            have h0 : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
              (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS).1 hp)).2.pos
            omega
          exact card_multiples_Icc_le a len (∏ p ∈ S, p) hpos
  rw [Finset.sum_add_distrib] at hbad_card
  have hsum1 : ∑ S ∈ P.powersetCard r, (len : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (len : ℝ) / L ^ A := by
    have hpull : ∑ S ∈ P.powersetCard r, (len : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
        (len : ℝ) * ∑ S ∈ P.powersetCard r, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    rw [hpull]
    have hinv := sum_inv_powersetCard_primes_le P r
    have hPsum : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 25 * L2 := by
      have hsubP : P ⊆ (Finset.range (Nat.floor y + 1)).filter Nat.Prime := by
        intro p hp; rw [Finset.mem_filter, Finset.mem_Icc] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2⟩
      have hfl3 : 3 ≤ Nat.floor y := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => by positivity)).trans
        (sum_inv_primes_le_mertens (Nat.floor y) hfl3)
      have hlogfl : Real.log (Nat.floor y : ℝ) ≤ L := by
        have hyleX : y ≤ (X : ℝ) := by
          dsimp [y]
          have h1e : 1 / (1000 * Mpar * L2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          calc (X : ℝ) ^ (1 / (1000 * Mpar * L2)) ≤ (X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) h1e
            _ = (X : ℝ) := Real.rpow_one _
        exact Real.log_le_log (by exact_mod_cast (show 0 < Nat.floor y by omega)) ((Nat.floor_le (by linarith)).trans hyleX)
      have hlogfl_pos : 0 < Real.log (Nat.floor y : ℝ) := by
        have : (3 : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hfl3
        exact Real.log_pos (by linarith)
      have hlog2_le : Real.log (Real.log (Nat.floor y : ℝ)) ≤ L2 := Real.log_le_log hlogfl_pos hlogfl
      linarith
    have hfrac : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) ≤ (3 / 4 : ℝ) ^ r := by
      have h1 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r ≤ (25 * L2) ^ r :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPsum r
      have h2 := pow_div_exp_le_factorial r
      have hratio : 25 * L2 * Real.exp 1 / (r : ℝ) ≤ 3 / 4 := by
        rw [div_le_iff₀ (by exact_mod_cast hr_pos)]
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith
      calc (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ)
          ≤ (25 * L2) ^ r / ((r : ℝ) / Real.exp 1) ^ r :=
            div_le_div₀ (by positivity) h1 (pow_pos (div_pos (by exact_mod_cast hr_pos) (Real.exp_pos 1)) r) h2
        _ = (25 * L2 * Real.exp 1 / (r : ℝ)) ^ r := by
            rw [div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]
        _ ≤ (3 / 4 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hratio r
    have h34_le : (3 / 4 : ℝ) ^ r ≤ 1 / L ^ A := by
      have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4); linarith
      have hexp_le : (r : ℝ) * Real.log (3 / 4 : ℝ) ≤ -A * L2 := by nlinarith
      have h1 := Real.exp_le_exp.mpr hexp_le
      rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num) r)] at h1
      have h2 : Real.exp (-A * L2) = 1 / L ^ A := by
        rw [one_div, ← Real.rpow_neg hL_pos.le, Real.rpow_def_of_pos hL_pos]
        congr 1; dsimp [L2]; ring
      rwa [h2] at h1
    have hbound : ∑ S ∈ P.powersetCard r, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ 1 / L ^ A :=
      hinv.trans (hfrac.trans h34_le)
    calc (len : ℝ) * ∑ S ∈ P.powersetCard r, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)
        ≤ (len : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg len)
      _ = (len : ℝ) / L ^ A := by ring
  have hsum2 : ∑ _S ∈ P.powersetCard r, (1 : ℝ) ≤ (len : ℝ) / L ^ A := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hPcard : (P.card : ℝ) ≤ y := by
      have hsub : P ⊆ Finset.Icc 1 (Nat.floor y) := fun p hp =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      calc (P.card : ℝ) ≤ ((Finset.Icc 1 (Nat.floor y)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (Nat.floor y : ℝ) := by simp
        _ ≤ y := Nat.floor_le (by linarith)
    have hcard_le : ((P.powersetCard r).card : ℝ) ≤ y ^ r := by
      have h1 : ((P.powersetCard r).card : ℝ) ≤ (P.card : ℝ) ^ r := by
        rw [Finset.card_powersetCard]
        calc ((P.card.choose r : ℕ) : ℝ) ≤ (P.card : ℝ) ^ r / (Nat.factorial r : ℝ) :=
              Nat.choose_le_pow_div r P.card
          _ ≤ (P.card : ℝ) ^ r := div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r)
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hPcard r)
    have hyr_le : y ^ r ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : 1 / (1000 * Mpar * L2) * (r : ℝ) ≤ 1 / 5 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; nlinarith
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) h1
    have hX15_le : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (len : ℝ) / L ^ A := by
      have hball := hX2 (X : ℝ) hX_X2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
      have hLA : L ^ A ≤ (X : ℝ) ^ ((1 : ℝ) / 30) := by
        have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hXpos _)).mp hball
        linarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 30)]
      have hexp : (1 : ℝ) / 5 + 1 / 30 ≤ 8 / 33 + ε := by linarith
      have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos A)]
      calc (X : ℝ) ^ ((1 : ℝ) / 5) * L ^ A
          ≤ (X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 30) :=
            mul_le_mul_of_nonneg_left hLA (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 5 + 1 / 30) := (Real.rpow_add hXpos _ _).symm
        _ ≤ (X : ℝ) ^ ((8 : ℝ) / 33 + ε) := Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp
        _ ≤ (len : ℝ) := hlen
    exact hcard_le.trans (hyr_le.trans hX15_le)
  have hfinal : (Bad.card : ℝ) ≤ (len : ℝ) / L ^ A + (len : ℝ) / L ^ A := by linarith
  have h2eq : (len : ℝ) / L ^ A + (len : ℝ) / L ^ A = 2 * (len : ℝ) / L ^ A := by ring
  rw [h2eq] at hfinal
  exact hfinal

end
end KcOmegaVeryShortAsymptotic.Basic
end SphMS
