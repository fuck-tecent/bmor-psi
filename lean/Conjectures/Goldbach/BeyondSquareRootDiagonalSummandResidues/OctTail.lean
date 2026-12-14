import Mathlib

/-!
Removing small primes and proper prime powers from the von Mangoldt weight.
We use ordinary Chebyshev estimates after embedding the residue progression
in an interval. The loss may depend on W, which is fixed before m.
-/

namespace GBDiag.Oct
open Finset ArithmeticFunction Filter

private theorem trunc_loss (m n : ℕ) :
    |vonMangoldt n - (if m < n then (if n.Prime then Real.log (n : ℝ) else 0) else 0)| ≤
      (if n ≤ m then vonMangoldt n else 0) + (if 0 < n ∧ ¬ n.Prime then vonMangoldt n else 0) := by
  by_cases h : m < n
  · rw [ite_eq_left h, ite_eq_right h.not_ge, zero_add]
    by_cases hp : n.Prime
    · simp [hp, vonMangoldt_apply_prime hp]
    · simp [hp, Nat.zero_lt_of_lt h, abs_of_nonneg vonMangoldt_nonneg]
  · rw [ite_eq_right h, sub_zero, abs_of_nonneg vonMangoldt_nonneg, ite_eq_left (le_of_not_gt h)]
    exact le_add_of_nonneg_right (ite_nonneg vonMangoldt_nonneg le_rfl)

theorem progression_bound {W P b : ℕ} [NeZero P] (hb : b < W) (x : ZMod P) :
    W * x.val + b ≤ W * P := by
  calc
    _ ≤ W * (x.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ W * P := Nat.mul_le_mul_left W (ZMod.val_lt x)

private theorem trunc_sum {W : ℕ} (hW : 0 < W) :
    ∃ D : ℝ, ∀ (P b m : ℕ) [NeZero P], b < W → m ^ 2 ≤ P →
      (∑ x : ZMod P, |vonMangoldt (W * x.val + b) - (if m < W * x.val + b then
        (if (W * x.val + b).Prime then Real.log ((W * x.val + b : ℕ) : ℝ) else 0) else 0)|)
        ≤ D * Real.sqrt (P : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨Real.log 4 + 4 + C * Real.sqrt (W : ℝ), ?_⟩
  intro P b m _ hb hm
  let q : ZMod P → ℕ := fun x => W * x.val + b
  have hq : Function.Injective q := fun _ _ h =>
    ZMod.val_injective P (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel h))
  have hsmall : (∑ x : ZMod P, if q x ≤ m then vonMangoldt (q x) else 0) ≤
      (Real.log 4 + 4) * Real.sqrt (P : ℝ) := by
    rw [← sum_filter]
    calc
      _ ≤ Chebyshev.psi (m : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        refine sum_le_sum_of_injOn q hq.injOn ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => vonMangoldt_nonneg)
        exact image_subset_iff.mpr fun _ hx => mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hx).2⟩
      _ ≤ (Real.log 4 + 4) * (m : ℝ) := Chebyshev.psi_le_const_mul_self (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by exact_mod_cast hm))
        (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  have hlarge : (∑ x : ZMod P, if 0 < q x ∧ ¬ (q x).Prime then vonMangoldt (q x) else 0) ≤
      C * Real.sqrt (W : ℝ) * Real.sqrt (P : ℝ) := by
    rw [← sum_filter]
    calc
      _ ≤ Chebyshev.psi ((W * P : ℕ) : ℝ) - Chebyshev.theta ((W * P : ℕ) : ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
        refine sum_le_sum_of_injOn q hq.injOn (image_subset_iff.mpr ?_) (fun _ _ => le_rfl)
          (fun _ _ _ => vonMangoldt_nonneg)
        intro x hx
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_filter.mp hx).2.1, progression_bound hb x⟩,
          (mem_filter.mp hx).2.2⟩
      _ ≤ C * Real.sqrt ((W * P : ℕ) : ℝ) := hC _
      _ = _ := by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg W), mul_assoc]
  rw [add_mul]
  refine (sum_le_sum (s := univ) fun x _ => trunc_loss m (q x)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hsmall hlarge

theorem trunc_tail {W : ℕ} (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ [NeZero P], ∀ b m : ℕ, b < W → m ^ 2 ≤ P →
      (∑ x : ZMod P, |vonMangoldt (W * x.val + b) - (if m < W * x.val + b then
        (if (W * x.val + b).Prime then Real.log ((W * x.val + b : ℕ) : ℝ) else 0) else 0)|)
        ≤ ε * P := by
  obtain ⟨D, hD⟩ := trunc_sum hW
  filter_upwards [eventually_ge_atTop ⌈(D / ε)^2⌉₊] with P hP
  intro _ b m hb hm
  have hDP := Real.le_sqrt_of_sq_le ((Nat.le_ceil ((D / ε)^2)).trans
    (Nat.cast_le.mpr hP : (⌈(D / ε)^2⌉₊ : ℝ) ≤ (P : ℝ)))
  have hD' : D ≤ ε * Real.sqrt P := (div_le_iff₀' hε).mp hDP
  refine (hD P b m hb hm).trans ?_
  calc
    _ ≤ ε * Real.sqrt P * Real.sqrt P := mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end GBDiag.Oct
