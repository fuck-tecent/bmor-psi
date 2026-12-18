import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.TriangleLogSaving.Mbr16Proof

open Finset BigOperators Polynomial
open scoped Classical

noncomputable section

/-! ### Part 1: Pairwise difference distribution and product-measure identities -/

def diffMass {m : ℕ} (P : Fin (m + 1) → ℝ) (d : ℤ) : ℝ :=
  ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
    if (x.val : ℤ) - (y.val : ℤ) = d then P x * P y else 0

lemma diffMass_nonneg {m : ℕ} {P : Fin (m + 1) → ℝ} (hP : ∀ i, 0 ≤ P i) (d : ℤ) :
    0 ≤ diffMass P d := by
  unfold diffMass
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hP x) (hP y)
  · exact le_rfl

lemma diffMass_eq_zero_of_not_mem {m : ℕ} (P : Fin (m + 1) → ℝ) {d : ℤ}
    (hd : d ∉ Finset.Icc (-(m : ℤ)) (m : ℤ)) : diffMass P d = 0 := by
  unfold diffMass
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  have hne : (x.val : ℤ) - (y.val : ℤ) ≠ d := by
    intro h
    apply hd
    rw [Finset.mem_Icc]
    have hx : (x.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
    have hy : (y.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp y.isLt
    omega
  rw [ite_eq_right hne]

lemma sum_diffMass {m : ℕ} {P : Fin (m + 1) → ℝ} (hP1 : (∑ i, P i) = 1) :
    (∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), diffMass P d) = 1 := by
  unfold diffMass
  rw [Finset.sum_comm]
  have h1 : (∑ x : Fin (m + 1), ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      ∑ y : Fin (m + 1), if (x.val : ℤ) - (y.val : ℤ) = d then P x * P y else 0) =
      ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          if (x.val : ℤ) - (y.val : ℤ) = d then P x * P y else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h1]
  have h2 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
      ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        if (x.val : ℤ) - (y.val : ℤ) = d then P x * P y else 0) =
      ∑ x : Fin (m + 1), ∑ y : Fin (m + 1), P x * P y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hmem : (x.val : ℤ) - (y.val : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      rw [Finset.mem_Icc]
      have hx : (x.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
      have hy : (y.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp y.isLt
      omega
    rw [Finset.sum_eq_single ((x.val : ℤ) - (y.val : ℤ))]
    · simp
    · intro d _ hne; exact ite_eq_right hne.symm
    · intro h; exact (h hmem).elim
  rw [h2, ← Finset.sum_mul_sum, hP1, mul_one]

lemma obs_eq_sum_diffMass {m k : ℕ} (P : Fin (m + 1) → ℝ) (A : Set (Fin k → ℤ)) :
    (∑ x : Fin k → Fin (m + 1), ∑ y : Fin k → Fin (m + 1),
      if (fun i => ((x i).val : ℤ) - (y i).val) ∈ A then ∏ i, P (x i) * P (y i) else 0) =
    ∑ v ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(m : ℤ)) (m : ℤ)),
      if v ∈ A then ∏ i, diffMass P (v i) else 0 := by
  let D : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hprod : ∀ v : Fin k → ℤ,
      (∏ i : Fin k, diffMass P (v i)) =
      ∑ x : Fin k → Fin (m + 1), ∑ y : Fin k → Fin (m + 1),
        if (fun i => ((x i).val : ℤ) - (y i).val) = v then ∏ i, P (x i) * P (y i) else 0 := by
    intro v
    have h1 : (∏ i : Fin k, diffMass P (v i)) =
        ∏ i : Fin k, ∑ p : Fin (m + 1) × Fin (m + 1),
          if (p.1.val : ℤ) - (p.2.val : ℤ) = v i then P p.1 * P p.2 else 0 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold diffMass
      rw [← Fintype.sum_prod_type']
    rw [h1, Fintype.prod_sum]
    let e : (Fin k → Fin (m + 1) × Fin (m + 1)) ≃ (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun f => by ext i <;> rfl
        right_inv := fun p => by ext i <;> rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : (fun i => ((x i).val : ℤ) - (y i).val) = v
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : ((x i).val : ℤ) - (y i).val = v i := congrFun h i
      exact ite_eq_left hi
    · rw [ite_eq_right h]
      have hex : ∃ i : Fin k, ((x i).val : ℤ) - (y i).val ≠ v i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hrhs : (∑ v ∈ Fintype.piFinset (fun _ : Fin k => D),
      if v ∈ A then ∏ i, diffMass P (v i) else 0) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin k => D),
        ∑ x : Fin k → Fin (m + 1), ∑ y : Fin k → Fin (m + 1),
          if (fun i => ((x i).val : ℤ) - (y i).val) = v ∧ v ∈ A
          then ∏ i, P (x i) * P (y i) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ A
    · rw [ite_eq_left hv, hprod v]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : (fun i => ((x i).val : ℤ) - (y i).val) = v
      · simp [hxy, hv]
      · simp [hxy, hv]
    · rw [ite_eq_right hv]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      simp [hv]
  rw [hrhs]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let v0 : Fin k → ℤ := fun i => ((x i).val : ℤ) - (y i).val
  have hv0_mem : v0 ∈ Fintype.piFinset (fun _ : Fin k => D) := by
    rw [Fintype.mem_piFinset]
    intro i
    dsimp only [D, v0]
    rw [Finset.mem_Icc]
    have hx : ((x i).val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x i).isLt
    have hy : ((y i).val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y i).isLt
    omega
  rw [Finset.sum_eq_single v0]
  · by_cases hA : v0 ∈ A
    · simp [v0, hA]
    · simp [v0, hA]
  · intro v _ hne
    have : ¬ (v0 = v ∧ v ∈ A) := fun h => hne h.1.symm
    exact ite_eq_right this
  · intro h; exact (h hv0_mem).elim

/-! ### Part 2: Lower bound on k via even/odd split of Bin(m, 1/2) -/

lemma sum_choose_even_odd (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range (m + 1), if i % 2 = 0 then (Nat.choose m i : ℝ) else 0) = (2 : ℝ) ^ (m - 1) ∧
    (∑ i ∈ Finset.range (m + 1), if i % 2 = 1 then (Nat.choose m i : ℝ) else 0) = (2 : ℝ) ^ (m - 1) := by
  have hsum : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ)) = (2 : ℝ) ^ m := by
    have h := Nat.sum_range_choose m
    exact_mod_cast h
  have halt : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ)) = 0 := by
    have hbin : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ)) =
        ((-1 : ℝ) + (1 : ℝ)) ^ m := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one]
    rw [hbin, neg_add_cancel, zero_pow (by omega)]
  have hsplit_p : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ)) =
      (∑ i ∈ Finset.range (m + 1), if i % 2 = 0 then (Nat.choose m i : ℝ) else 0) +
      (∑ i ∈ Finset.range (m + 1), if i % 2 = 1 then (Nat.choose m i : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  have hsplit_m : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ)) =
      (∑ i ∈ Finset.range (m + 1), if i % 2 = 0 then (Nat.choose m i : ℝ) else 0) -
      (∑ i ∈ Finset.range (m + 1), if i % 2 = 1 then (Nat.choose m i : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hev : Even i := Nat.even_iff.mpr h
      simp [h, hev.neg_one_pow]
    · have hodd : Odd i := Nat.odd_iff.mpr h
      simp [h, hodd.neg_one_pow]
  have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  constructor <;> linarith

lemma binomial_variance_le (m : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * ((i : ℝ) - (m : ℝ) / 2) ^ 2) =
      (m : ℝ) * (2 : ℝ) ^ (m - 2) := by
  have h0 : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have hmul_choose : ∀ a b : ℕ, (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
    intro a
    induction a with
    | zero =>
      intro b
      cases b with
      | zero => simp
      | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 1 + 1)]
    | succ a ih =>
      intro b
      cases b with
      | zero => simp [Nat.choose_one_right]
      | succ b =>
        rw [Nat.choose_succ_succ (a + 1) (b + 1), Nat.choose_succ_succ a b, mul_add]
        have h1 := ih (b + 1)
        have h2 := ih b
        have h4 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) := Nat.choose_succ_succ a b
        have h3 : (b + 1 + 1) * Nat.choose (a + 1) (b + 1) =
            (b + 1) * Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 1) := by ring
        simp only [Nat.succ_eq_add_one] at *
        rw [← h4, h3, h2, h1, h4]
        ring
  have h1 : (∑ i ∈ Finset.range (m + 1), (i : ℝ) * (Nat.choose m i : ℝ)) =
      (m : ℝ) * (2 : ℝ) ^ (m - 1) := by
    have hnat : (∑ i ∈ Finset.range (m + 1), i * Nat.choose m i) = m * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Finset.sum_range_succ']
      simp only [zero_mul, add_zero]
      have hterm : ∀ i ∈ Finset.range (m - 1 + 1),
          (i + 1) * Nat.choose (m - 1 + 1) (i + 1) = (m - 1 + 1) * Nat.choose (m - 1) i := by
        intro i _
        exact hmul_choose (m - 1) i
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose, ← hm1]
    exact_mod_cast hnat
  have h2 : (∑ i ∈ Finset.range (m + 1), (i : ℝ) * ((i : ℝ) - 1) * (Nat.choose m i : ℝ)) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 : ℝ) ^ (m - 2) := by
    have hm2 : m = (m - 2) + 2 := by omega
    have hnat : (∑ i ∈ Finset.range (m + 1), i * (i - 1) * Nat.choose m i) =
        m * (m - 1) * 2 ^ (m - 2) := by
      conv_lhs => rw [hm2, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_mul, Nat.sub_self, mul_zero, add_zero]
      have hterm : ∀ i ∈ Finset.range (m - 2 + 1),
          (i + 1 + 1) * (i + 1 + 1 - 1) * Nat.choose (m - 2 + 2) (i + 1 + 1) =
          (m - 2 + 2) * (m - 2 + 1) * Nat.choose (m - 2) i := by
        intro i _
        have ha := hmul_choose (m - 2 + 1) (i + 1)
        have hb := hmul_choose (m - 2) i
        have hsub : i + 1 + 1 - 1 = i + 1 := by omega
        rw [hsub]
        have hmul := congrArg (fun x => (m - 2 + 2) * x) hb
        have h1 : m - 2 + 1 + 1 = m - 2 + 2 := by omega
        rw [h1] at ha
        nlinarith
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [← hm2, h1]
    have hr : (∑ i ∈ Finset.range (m + 1), (i : ℝ) * ((i : ℝ) - 1) * (Nat.choose m i : ℝ)) =
        ((∑ i ∈ Finset.range (m + 1), i * (i - 1) * Nat.choose m i : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i with
      | zero => simp
      | succ k =>
        push_cast
        ring
    rw [hr, hnat]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    simp
  have hexp : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * ((i : ℝ) - (m : ℝ) / 2) ^ 2) =
      (∑ i ∈ Finset.range (m + 1), (i : ℝ) * ((i : ℝ) - 1) * (Nat.choose m i : ℝ)) +
      (1 - (m : ℝ)) * (∑ i ∈ Finset.range (m + 1), (i : ℝ) * (Nat.choose m i : ℝ)) +
      ((m : ℝ) ^ 2 / 4) * (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, h0, h1, h2]
  have hp1 : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  have hp2 : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
    ring
  rw [hp1, hp2]
  ring

lemma binom_alt_conv (m : ℕ) (hmev : Even m) (d : ℤ) :
    (∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
      if (x : ℤ) - (y : ℤ) = d then (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m y : ℝ)
      else 0) =
    if d % 2 = 0 ∧ -(m : ℤ) ≤ d ∧ d ≤ (m : ℤ) ∧ (m : ℤ) % 2 = 0 then
      (-1 : ℝ) ^ ((m + d).toNat / 2) * (Nat.choose m ((m + d).toNat / 2) : ℝ)
    else if d % 2 = 0 ∧ -(m : ℤ) ≤ d ∧ d ≤ (m : ℤ) then
      0
    else 0 := by
  have hm_mod2 : (m : ℤ) % 2 = 0 := by rcases hmev with ⟨t, ht⟩; omega
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k
    exact map_sum (Polynomial.lcoeff ℝ k) f s
  -- Only need the Even m case, so prove the general polynomial coefficient identity directly
  have hpoly : ((1 : Polynomial ℝ) - Polynomial.X) ^ m * ((1 : Polynomial ℝ) + Polynomial.X) ^ m =
      ((1 : Polynomial ℝ) - Polynomial.X ^ 2) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  -- Check coefficient at n = (m + d).toNat when -m <= d <= m
  by_cases hrange : -(m : ℤ) ≤ d ∧ d ≤ (m : ℤ)
  · set n : ℕ := (m + d).toNat
    have hn_eq : (n : ℤ) = (m : ℤ) + d := Int.toNat_of_nonneg (by omega)
    have hcoeff_lhs : (((1 : Polynomial ℝ) - Polynomial.X) ^ m *
        ((1 : Polynomial ℝ) + Polynomial.X) ^ m).coeff n =
        ∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
          if (x : ℤ) - (y : ℤ) = d then
            (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m y : ℝ) else 0 := by
      rw [Polynomial.coeff_mul]
      have h1 : ∀ a : ℕ, (((1 : Polynomial ℝ) - Polynomial.X) ^ m).coeff a =
          (-1 : ℝ) ^ a * (Nat.choose m a : ℝ) := by
        intro a
        rw [sub_eq_add_neg, add_pow, hcoeff_sum]
        by_cases ham : a ≤ m
        · rw [Finset.sum_eq_single (m - a)]
          · rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow]
            have hsub : m - (m - a) = a := by omega
            rw [hsub, Nat.choose_symm ham]
            have hC : (-1 : Polynomial ℝ) ^ a * Polynomial.X ^ a * (Nat.choose m a : Polynomial ℝ) =
                Polynomial.C ((-1 : ℝ) ^ a * (Nat.choose m a : ℝ)) * Polynomial.X ^ a := by
              rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
            rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          · intro j hj hne
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow]
            have hC : (-1 : Polynomial ℝ) ^ (m - j) * Polynomial.X ^ (m - j) *
                (Nat.choose m j : Polynomial ℝ) =
                Polynomial.C ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * Polynomial.X ^ (m - j) := by
              rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
            rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow]
          have hC : (-1 : Polynomial ℝ) ^ (m - j) * Polynomial.X ^ (m - j) *
              (Nat.choose m j : Polynomial ℝ) =
              Polynomial.C ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * Polynomial.X ^ (m - j) := by
            rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
          rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
      have h2 : ∀ b : ℕ, (((1 : Polynomial ℝ) + Polynomial.X) ^ m).coeff b =
          (Nat.choose m b : ℝ) := by
        intro b
        rw [add_pow, hcoeff_sum]
        by_cases hbm : b ≤ m
        · rw [Finset.sum_eq_single (m - b)]
          · rw [one_pow, one_mul]
            have hsub : m - (m - b) = b := by omega
            rw [hsub, Nat.choose_symm hbm]
            have hC : Polynomial.X ^ b * (Nat.choose m b : Polynomial ℝ) =
                Polynomial.C (Nat.choose m b : ℝ) * Polynomial.X ^ b := by
              rw [map_natCast]; ring
            rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          · intro j hj hne
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [one_pow, one_mul]
            have hC : Polynomial.X ^ (m - j) * (Nat.choose m j : Polynomial ℝ) =
                Polynomial.C (Nat.choose m j : ℝ) * Polynomial.X ^ (m - j) := by
              rw [map_natCast]; ring
            rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [one_pow, one_mul]
          have hC : Polynomial.X ^ (m - j) * (Nat.choose m j : Polynomial ℝ) =
              Polynomial.C (Nat.choose m j : ℝ) * Polynomial.X ^ (m - j) := by
            rw [map_natCast]; ring
          rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
      simp_rw [h1, h2]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (-1 : ℝ) ^ a * (Nat.choose m a : ℝ) * (Nat.choose m b : ℝ))]
      symm
      have hinner : ∀ x ∈ Finset.range (m + 1),
          (∑ y ∈ Finset.range (m + 1),
            if (x : ℤ) - (y : ℤ) = d then
              (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m y : ℝ) else 0) =
          if x ≤ n ∧ n - x ≤ m then
            (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m (n - x) : ℝ) else 0 := by
        intro x _
        by_cases hcond : x ≤ n ∧ n - x ≤ m
        · rw [ite_eq_left hcond]
          have hy_val : m - (n - x) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (m - (n - x))]
          · have heq : (x : ℤ) - ((m - (n - x) : ℕ) : ℤ) = d := by omega
            rw [ite_eq_left heq, Nat.choose_symm hcond.2]
          · intro y hy hne
            have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
            exact ite_eq_right (by omega)
          · intro h; exact (h hy_val).elim
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
          exact ite_eq_right (by omega)
      rw [Finset.sum_congr rfl hinner]
      have hmatch : (∑ x ∈ Finset.range (m + 1),
          if x ≤ n ∧ n - x ≤ m then
            (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m (n - x) : ℝ) else 0) =
          ∑ x ∈ Finset.range (m + 1),
            if x ≤ n then
              (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m (n - x) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxn : x ≤ n
        · by_cases hnm : n - x ≤ m
          · simp [hxn, hnm]
          · simp [hxn, hnm, Nat.choose_eq_zero_of_lt (by omega : m < n - x)]
        · simp [hxn]
      rw [hmatch]
      calc
        (∑ x ∈ Finset.range (m + 1),
            if x ≤ n then (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m (n - x) : ℝ) else 0)
          = (∑ x ∈ Finset.range (max m n + 1),
            if x ≤ n then (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m (n - x) : ℝ) else 0) := by
              refine Finset.sum_subset (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega) fun x _ hx => ?_
              rw [Finset.mem_range] at hx
              by_cases hxn : x ≤ n
              · rw [ite_eq_left hxn, Nat.choose_eq_zero_of_lt (by omega : m < x), Nat.cast_zero,
                    mul_zero, zero_mul]
              · exact ite_eq_right hxn
        _ = (∑ x ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m (n - x) : ℝ)) := by
              symm
              refine Finset.sum_subset_zero_on_sdiff
                (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega)
                (fun x hx => by
                  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hx
                  exact ite_eq_right (by omega))
                (fun x hx => by
                  rw [Finset.mem_range] at hx
                  exact (ite_eq_left (by omega : x ≤ n)).symm)
    have hcoeff_rhs : (((1 : Polynomial ℝ) - Polynomial.X ^ 2) ^ m).coeff n =
        if n % 2 = 0 then (-1 : ℝ) ^ (n / 2) * (Nat.choose m (n / 2) : ℝ) else 0 := by
      rw [sub_eq_add_neg, add_pow, hcoeff_sum]
      by_cases hne : n % 2 = 0
      · rw [ite_eq_left hne]
        have hn2 : n / 2 ≤ m := by omega
        rw [Finset.sum_eq_single (m - n / 2)]
        · rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
          have hsub : m - (m - n / 2) = n / 2 := by omega
          have h2n : 2 * (n / 2) = n := by omega
          rw [hsub, h2n, Nat.choose_symm hn2]
          have hC : (-1 : Polynomial ℝ) ^ (n / 2) * Polynomial.X ^ n *
              (Nat.choose m (n / 2) : Polynomial ℝ) =
              Polynomial.C ((-1 : ℝ) ^ (n / 2) * (Nat.choose m (n / 2) : ℝ)) * Polynomial.X ^ n := by
            rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
          rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro j hj hneq
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
          have hC : (-1 : Polynomial ℝ) ^ (m - j) * Polynomial.X ^ (2 * (m - j)) *
              (Nat.choose m j : Polynomial ℝ) =
              Polynomial.C ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) *
                Polynomial.X ^ (2 * (m - j)) := by
            rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
          rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        have hC : (-1 : Polynomial ℝ) ^ (m - j) * Polynomial.X ^ (2 * (m - j)) *
            (Nat.choose m j : Polynomial ℝ) =
            Polynomial.C ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) *
              Polynomial.X ^ (2 * (m - j)) := by
          rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
        rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    rw [← hcoeff_lhs, hpoly, hcoeff_rhs]
    by_cases hcond : d % 2 = 0 ∧ -(m : ℤ) ≤ d ∧ d ≤ (m : ℤ) ∧ (m : ℤ) % 2 = 0
    · rw [ite_eq_left hcond]
      have hn_ev : n % 2 = 0 := by omega
      rw [ite_eq_left hn_ev]
    · rw [ite_eq_right hcond]
      have hn_odd : n % 2 ≠ 0 := by omega
      rw [ite_eq_right hn_odd]
      split_ifs <;> rfl
  · have hzero : (∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
        if (x : ℤ) - (y : ℤ) = d then
          (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m y : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      have hxm : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      exact ite_eq_right (by omega)
    rw [hzero]
    split_ifs <;> first | rfl | omega

lemma sum_piFinset_prod {α : Type*} [DecidableEq α] (D : Finset α) :
    ∀ (k : ℕ) (g : Fin k → α → ℝ),
      (∑ v ∈ Fintype.piFinset (fun _ : Fin k => D), ∏ i : Fin k, g i (v i)) =
        ∏ i : Fin k, ∑ d ∈ D, g i d := by
  intro k
  induction k with
  | zero =>
    intro g
    simp
  | succ k ih =>
    intro g
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext <;> simp }
    have hsplit : (∑ v ∈ Fintype.piFinset (fun _ : Fin (k + 1) => D), ∏ i : Fin (k + 1), g i (v i)) =
        ∑ a ∈ D, ∑ w ∈ Fintype.piFinset (fun _ : Fin k => D),
          g 0 a * ∏ i : Fin k, g i.succ (w i) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun v _ => e v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_product, Fintype.mem_piFinset]
        rw [Fintype.mem_piFinset] at hv
        exact ⟨hv 0, fun i => hv i.succ⟩
      · intro v1 _ v2 _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hp.1
        · intro j; exact hp.2 j
      · intro v _
        exact Fin.prod_univ_succ (fun i => g i (v i))
    rw [hsplit, Fin.prod_univ_succ, ← ih (fun i => g i.succ)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

lemma product_l1_subadd {α : Type*} [DecidableEq α] (D : Finset α) (k : ℕ) (μ ν : α → ℝ)
    (hμ_nn : ∀ a ∈ D, 0 ≤ μ a) (hν_nn : ∀ a ∈ D, 0 ≤ ν a)
    (hμ1 : (∑ a ∈ D, μ a) = 1) (hν1 : (∑ a ∈ D, ν a) = 1) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin k => D), |∏ i, μ (v i) - ∏ i, ν (v i)|) ≤
      (k : ℝ) * ∑ a ∈ D, |μ a - ν a| := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let S := Fintype.piFinset (fun _ : Fin (k + 1) => D)
    let Sk := Fintype.piFinset (fun _ : Fin k => D)
    have hsplit : (∑ v ∈ S, |∏ i : Fin (k + 1), μ (v i) - ∏ i : Fin (k + 1), ν (v i)|) =
        ∑ a ∈ D, ∑ w ∈ Sk, |μ a * (∏ i : Fin k, μ (w i)) - ν a * (∏ i : Fin k, ν (w i))| := by
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun v => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by
            ext
            · simp
            · simp }
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun v _ => e v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_product, Fintype.mem_piFinset]
        rw [Fintype.mem_piFinset] at hv
        exact ⟨hv 0, fun i => hv i.succ⟩
      · intro v1 _ v2 _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hp.1
        · intro j; exact hp.2 j
      · intro v _
        change |∏ i : Fin (k + 1), μ (v i) - ∏ i : Fin (k + 1), ν (v i)| =
          |μ (v 0) * (∏ i : Fin k, μ (v i.succ)) - ν (v 0) * (∏ i : Fin k, ν (v i.succ))|
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rw [hsplit]
    have htri : (∑ a ∈ D, ∑ w ∈ Sk, |μ a * (∏ i : Fin k, μ (w i)) - ν a * (∏ i : Fin k, ν (w i))|) ≤
        (∑ a ∈ D, ∑ w ∈ Sk, |μ a - ν a| * (∏ i : Fin k, μ (w i))) +
        (∑ a ∈ D, ∑ w ∈ Sk, ν a * |∏ i : Fin k, μ (w i) - ∏ i : Fin k, ν (w i)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w hw => ?_
      have hμw_nn : 0 ≤ ∏ i : Fin k, μ (w i) :=
        Finset.prod_nonneg fun i _ => hμ_nn (w i) (Fintype.mem_piFinset.mp hw i)
      have hνa_nn : 0 ≤ ν a := hν_nn a ha
      have h1 : μ a * (∏ i : Fin k, μ (w i)) - ν a * (∏ i : Fin k, ν (w i)) =
          (μ a - ν a) * (∏ i : Fin k, μ (w i)) +
          ν a * ((∏ i : Fin k, μ (w i)) - (∏ i : Fin k, ν (w i))) := by ring
      rw [h1]
      calc
        |(μ a - ν a) * (∏ i : Fin k, μ (w i)) +
            ν a * ((∏ i : Fin k, μ (w i)) - (∏ i : Fin k, ν (w i)))|
          ≤ |(μ a - ν a) * (∏ i : Fin k, μ (w i))| +
            |ν a * ((∏ i : Fin k, μ (w i)) - (∏ i : Fin k, ν (w i)))| := abs_add_le _ _
        _ = |μ a - ν a| * (∏ i : Fin k, μ (w i)) +
            ν a * |∏ i : Fin k, μ (w i) - ∏ i : Fin k, ν (w i)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hμw_nn, abs_of_nonneg hνa_nn]
    have hprod_sum : (∑ w ∈ Sk, ∏ i : Fin k, μ (w i)) = 1 := by
      dsimp only [Sk]
      rw [sum_piFinset_prod D k (fun _ => μ)]
      exact Finset.prod_eq_one fun _ _ => hμ1
    have hterm1 : (∑ a ∈ D, ∑ w ∈ Sk, |μ a - ν a| * (∏ i : Fin k, μ (w i))) =
        ∑ a ∈ D, |μ a - ν a| := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, hprod_sum, mul_one]
    have hterm2 : (∑ a ∈ D, ∑ w ∈ Sk, ν a * |∏ i : Fin k, μ (w i) - ∏ i : Fin k, ν (w i)|) =
        ∑ w ∈ Sk, |∏ i : Fin k, μ (w i) - ∏ i : Fin k, ν (w i)| := by
      have h1 : (∑ a ∈ D, ∑ w ∈ Sk, ν a * |∏ i : Fin k, μ (w i) - ∏ i : Fin k, ν (w i)|) =
          (∑ a ∈ D, ν a) * (∑ w ∈ Sk, |∏ i : Fin k, μ (w i) - ∏ i : Fin k, ν (w i)|) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [h1, hν1, one_mul]
    rw [hterm1, hterm2] at htri
    push_cast
    linarith

/-! ### Part 3: Upper bound on k via Chebyshev polynomials + Lagrange interpolation + Chebyshev ineq -/

lemma prod_nat_dist_ge_fact {r : ℕ} (S : Finset ℕ) (hS_card : S.card = r + 1)
    {k : ℕ} (hk : k ∈ S) :
    ((r.factorial : ℝ) / (2 : ℝ) ^ r) ≤ ∏ j ∈ S.erase k, |((k : ℝ) - (j : ℝ))| := by
  let L := (S.erase k).filter (fun j => j < k)
  let R := (S.erase k).filter (fun j => k < j)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    have h1 := (Finset.mem_filter.mp hjL).2
    have h2 := (Finset.mem_filter.mp hjR).2
    omega
  have hunion : L ∪ R = S.erase k := by
    ext j
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨hne, hjS⟩
      by_cases hlt : j < k
      · left; exact ⟨⟨hne, hjS⟩, hlt⟩
      · right; exact ⟨⟨hne, hjS⟩, by omega⟩
  have hcard_sum : L.card + R.card = r := by
    have h1 : (L ∪ R).card = (S.erase k).card := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hk, hS_card] at h1
    omega
  have hfact_prod : ∀ (T : Finset ℕ), (∀ j ∈ T, 1 ≤ j) →
      (T.card.factorial : ℝ) ≤ ∏ j ∈ T, (j : ℝ) := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hpos
      by_cases hemp : T = ∅
      · subst hemp; simp
      · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        let mx := T.max' hne
        have hmx_mem : mx ∈ T := Finset.max'_mem T hne
        have hsub : T.erase mx ⊂ T := Finset.erase_ssubset hmx_mem
        have hih := ih (T.erase mx) hsub (fun j hj => hpos j (Finset.mem_of_mem_erase hj))
        have hmx_ge : T.card ≤ mx := by
          have hsub_icc : T ⊆ Finset.Icc 1 mx := fun j hj =>
            Finset.mem_Icc.mpr ⟨hpos j hj, Finset.le_max' T j hj⟩
          have hc := Finset.card_le_card hsub_icc
          rw [Nat.card_Icc] at hc
          omega
        have hcard_e : (T.erase mx).card + 1 = T.card := by
          rw [Finset.card_erase_of_mem hmx_mem]
          have := hne.card_pos; omega
        rw [← Finset.mul_prod_erase T (fun j => (j : ℝ)) hmx_mem]
        have hfac : (T.card.factorial : ℝ) = (T.card : ℝ) * ((T.erase mx).card.factorial : ℝ) := by
          have hcard_r : (T.card : ℝ) = ((T.erase mx).card : ℝ) + 1 := by exact_mod_cast hcard_e.symm
          conv_lhs => rw [← hcard_e, Nat.factorial_succ]
          rw [hcard_r]
          push_cast
          ring
        rw [hfac]
        have hle1 : (T.card : ℝ) ≤ (mx : ℝ) := by exact_mod_cast hmx_ge
        exact mul_le_mul hle1 hih (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hL_prod : (L.card.factorial : ℝ) ≤ ∏ j ∈ L, |((k : ℝ) - (j : ℝ))| := by
    let TL := L.image (fun j => k - j)
    have hinj : Set.InjOn (fun j => k - j) L := by
      intro a ha b hb hab
      dsimp only at hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      omega
    have hcard_eq : TL.card = L.card := Finset.card_image_of_injOn hinj
    have h1 := hfact_prod TL (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have := (Finset.mem_filter.mp hj).2; omega)
    rw [hcard_eq, Finset.prod_image hinj] at h1
    refine h1.trans_eq (Finset.prod_congr rfl fun j hj => ?_)
    have hlt : j < k := (Finset.mem_filter.mp hj).2
    have hlt_r : (j : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_sub hlt.le, abs_of_pos (by linarith)]
  have hR_prod : (R.card.factorial : ℝ) ≤ ∏ j ∈ R, |((k : ℝ) - (j : ℝ))| := by
    let TR := R.image (fun j => j - k)
    have hinj : Set.InjOn (fun j => j - k) R := by
      intro a ha b hb hab
      dsimp only at hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      omega
    have hcard_eq : TR.card = R.card := Finset.card_image_of_injOn hinj
    have h1 := hfact_prod TR (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have := (Finset.mem_filter.mp hj).2; omega)
    rw [hcard_eq, Finset.prod_image hinj] at h1
    refine h1.trans_eq (Finset.prod_congr rfl fun j hj => ?_)
    have hlt : k < j := (Finset.mem_filter.mp hj).2
    have hlt_r : (k : ℝ) < (j : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_sub hlt.le, abs_of_neg (by linarith)]
    ring
  rw [← hunion, Finset.prod_union hdisj]
  have hmul := mul_le_mul hL_prod hR_prod (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hcho : (r.factorial : ℝ) / (2 : ℝ) ^ r ≤ (L.card.factorial : ℝ) * (R.card.factorial : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnat1 : Nat.choose r L.card * (L.card.factorial * R.card.factorial) = r.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show L.card ≤ r by omega)
      have hsub : r - L.card = R.card := by omega
      rw [hsub] at h
      linarith
    have hnat2 : Nat.choose r L.card ≤ 2 ^ r := by
      have h := Finset.single_le_sum (f := fun j => Nat.choose r j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : L.card < r + 1))
      rw [Nat.sum_range_choose] at h
      exact h
    have hnat3 : r.factorial ≤ L.card.factorial * R.card.factorial * 2 ^ r := by
      calc
        r.factorial = Nat.choose r L.card * (L.card.factorial * R.card.factorial) := hnat1.symm
        _ ≤ 2 ^ r * (L.card.factorial * R.card.factorial) := Nat.mul_le_mul_right _ hnat2
        _ = L.card.factorial * R.card.factorial * 2 ^ r := by ring
    exact_mod_cast hnat3
  exact hcho.trans hmul

lemma poly_product_sup_lower (r : ℕ) (hr : 1 ≤ r) (A B : Polynomial ℝ)
    (hAdeg : A.natDegree ≤ r) (hBdeg : B.natDegree ≤ r)
    (hA1 : |A.eval 1| = 2) (hBm1 : |B.eval (-1)| = 2) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1,
      (4 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r) ≤ |A.eval u * B.eval u| := by
  let δ : ℝ := (4 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r)
  have hδ_pos : 0 < δ := by positivity
  by_contra hlt
  push Not at hlt
  let ufn : ℕ → ℝ := fun k => -1 + (k : ℝ) / (r : ℝ)
  have hufn_mem : ∀ k ∈ Finset.range (2 * r + 1), ufn k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k hk
    have hkle : k ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hkl : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hkle
    dsimp only [ufn]
    constructor
    · have : (0 : ℝ) ≤ (k : ℝ) / (r : ℝ) := by positivity
      linarith
    · have : (k : ℝ) / (r : ℝ) ≤ 2 := by rw [div_le_iff₀ hrp]; linarith
      linarith
  have hufn_inj : Function.Injective ufn := by
    intro a b hab
    dsimp only [ufn] at hab
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h1 : (a : ℝ) / (r : ℝ) = (b : ℝ) / (r : ℝ) := by linarith
    have h2 : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hrp.ne').mp h1
    exact_mod_cast h2
  let SA := (Finset.range (2 * r + 1)).filter (fun k => |A.eval (ufn k)| ≤ Real.sqrt δ)
  let SB := (Finset.range (2 * r + 1)).filter (fun k => |B.eval (ufn k)| ≤ Real.sqrt δ)
  have hcov : SA ∪ SB = Finset.range (2 * r + 1) := by
    ext k
    simp only [SA, SB, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have hprod := hlt (ufn k) (hufn_mem k hk)
      rw [abs_mul] at hprod
      by_cases hA : |A.eval (ufn k)| ≤ Real.sqrt δ
      · left; exact ⟨hk, hA⟩
      · right
        refine ⟨hk, ?_⟩
        push Not at hA
        by_contra hB
        push Not at hB
        have hmul := mul_lt_mul'' hA hB (Real.sqrt_nonneg δ) (Real.sqrt_nonneg δ)
        rw [Real.mul_self_sqrt hδ_pos.le] at hmul
        linarith
  have hcard_or : r + 1 ≤ SA.card ∨ r + 1 ≤ SB.card := by
    have h1 : 2 * r + 1 ≤ SA.card + SB.card := by
      have := Finset.card_union_le SA SB
      rw [hcov, Finset.card_range] at this
      exact this
    omega
  have hinterp_contra : ∀ (F : Polynomial ℝ) (S0 : Finset ℕ) (x0 : ℝ),
      F.natDegree ≤ r → r + 1 ≤ S0.card →
      (∀ k ∈ S0, k ∈ Finset.range (2 * r + 1) ∧ |F.eval (ufn k)| ≤ Real.sqrt δ) →
      x0 ∈ Set.Icc (-1 : ℝ) 1 → |F.eval x0| = 2 → False := by
    intro F S0 x0 hFdeg hS0_card hS0_prop hx0 hFx0
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS0_card
    have hinjS : Set.InjOn ufn S := fun a _ b _ h => hufn_inj h
    have hdeg_lt : F.degree < S.card := by
      rw [hS_card]
      by_cases hF0 : F = 0
      · rw [hF0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hF0]
        exact WithBot.coe_lt_coe.mpr (show F.natDegree < r + 1 by omega)
    have hF_eq : F = Lagrange.interpolate S ufn (fun k => F.eval (ufn k)) :=
      Lagrange.eq_interpolate hinjS hdeg_lt
    have heval : F.eval x0 = ∑ k ∈ S, F.eval (ufn k) * (Lagrange.basis S ufn k).eval x0 := by
      conv_lhs => rw [hF_eq]
      rw [Lagrange.interpolate_apply]
      change (Polynomial.evalRingHom x0) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        change (Polynomial.C (F.eval (ufn k)) * Lagrange.basis S ufn k).eval x0 = _
        rw [Polynomial.eval_mul, Polynomial.eval_C]
    have hfact_exp : (r : ℝ) ^ r ≤ (r.factorial : ℝ) * Real.exp (r : ℝ) := by
      have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) by positivity) (r + 1)
      have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
      have h3 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := h2.trans h1
      have h4 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mp h3
      linarith
    have hbasis_bd : ∀ k ∈ S, |(Lagrange.basis S ufn k).eval x0| ≤ (4 * Real.exp 1) ^ r := by
      intro k hk
      unfold Lagrange.basis
      rw [Polynomial.eval_prod, Finset.abs_prod]
      have hprod_eq : (∏ j ∈ S.erase k, |(Lagrange.basisDivisor (ufn k) (ufn j)).eval x0|) =
          (∏ j ∈ S.erase k, |x0 - ufn j|) / (∏ j ∈ S.erase k, |ufn k - ufn j|) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        unfold Lagrange.basisDivisor
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, abs_mul, abs_inv, inv_mul_eq_div]
      rw [hprod_eq]
      have hnum : (∏ j ∈ S.erase k, |x0 - ufn j|) ≤ (2 : ℝ) ^ r := by
        have hprod_bound : ∀ T : Finset ℕ, (∀ j ∈ T, |x0 - ufn j| ≤ 2) →
            (∏ j ∈ T, |x0 - ufn j|) ≤ (2 : ℝ) ^ T.card := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hle
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hle a (Finset.mem_insert_self a s))
              (ih fun j hj => hle j (Finset.mem_insert_of_mem hj))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        have h1 := hprod_bound (S.erase k) fun j hj => by
          have hj_mem := hufn_mem j (hS0_prop j (hS_sub (Finset.mem_of_mem_erase hj))).1
          rw [abs_le]
          constructor <;> linarith [hx0.1, hx0.2, hj_mem.1, hj_mem.2]
        rw [Finset.card_erase_of_mem hk, hS_card] at h1
        simpa using h1
      have hden_eq : (∏ j ∈ S.erase k, |ufn k - ufn j|) =
          (∏ j ∈ S.erase k, |((k : ℝ) - (j : ℝ))|) / (r : ℝ) ^ r := by
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have h1 : ∀ j ∈ S.erase k, |ufn k - ufn j| = |((k : ℝ) - (j : ℝ))| / (r : ℝ) := by
          intro j _
          dsimp only [ufn]
          rw [show (-1 + (k : ℝ) / (r : ℝ)) - (-1 + (j : ℝ) / (r : ℝ)) =
            ((k : ℝ) - (j : ℝ)) / (r : ℝ) by ring, abs_div, abs_of_pos hrp]
        rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const,
            Finset.card_erase_of_mem hk, hS_card]
        simp
      have hden_lo : (1 : ℝ) / (2 * Real.exp 1) ^ r ≤ ∏ j ∈ S.erase k, |ufn k - ufn j| := by
        rw [hden_eq]
        have hnat := prod_nat_dist_ge_fact S hS_card hk
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have h1 : ((r.factorial : ℝ) / (2 : ℝ) ^ r) / (r : ℝ) ^ r ≤
            (∏ j ∈ S.erase k, |((k : ℝ) - (j : ℝ))|) / (r : ℝ) ^ r :=
          div_le_div_of_nonneg_right hnat (by positivity)
        refine le_trans ?_ h1
        have hexp_r : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        rw [mul_pow, ← hexp_r]
        have hmul := mul_le_mul_of_nonneg_left hfact_exp (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
        linarith [show (2 : ℝ) ^ r * ((r.factorial : ℝ) * Real.exp (r : ℝ)) =
          (r.factorial : ℝ) * ((2 : ℝ) ^ r * Real.exp (r : ℝ)) by ring]
      have hden_pos : 0 < ∏ j ∈ S.erase k, |ufn k - ufn j| :=
        lt_of_lt_of_le (by positivity) hden_lo
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hden_lo (by positivity : (0 : ℝ) ≤ (4 * Real.exp 1) ^ r)
      have hcancel : (4 * Real.exp 1) ^ r * (1 / (2 * Real.exp 1) ^ r) = (2 : ℝ) ^ r := by
        rw [mul_one_div, ← div_pow]
        have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h42 : 4 * Real.exp 1 / (2 * Real.exp 1) = 2 := by field_simp [he1]; ring
        rw [h42]
      linarith
    have hbound : |F.eval x0| ≤ ((r : ℝ) + 1) * Real.sqrt δ * (4 * Real.exp 1) ^ r := by
      rw [heval]
      calc
        |∑ k ∈ S, F.eval (ufn k) * (Lagrange.basis S ufn k).eval x0|
          ≤ ∑ k ∈ S, |F.eval (ufn k) * (Lagrange.basis S ufn k).eval x0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ S, Real.sqrt δ * (4 * Real.exp 1) ^ r := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul]
            exact mul_le_mul (hS0_prop k (hS_sub hk)).2 (hbasis_bd k hk) (abs_nonneg _)
              (Real.sqrt_nonneg _)
        _ = (S.card : ℝ) * (Real.sqrt δ * (4 * Real.exp 1) ^ r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((r : ℝ) + 1) * Real.sqrt δ * (4 * Real.exp 1) ^ r := by
            rw [hS_card]; push_cast; ring
    have hlt2 : ((r : ℝ) + 1) * Real.sqrt δ * (4 * Real.exp 1) ^ r < 2 := by
      have hsq_lt : (((r : ℝ) + 1) * Real.sqrt δ * (4 * Real.exp 1) ^ r) ^ 2 < 2 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ_pos.le]
        dsimp only [δ]
        have hpow_eq : ((4 * Real.exp 1) ^ r) ^ 2 = (16 * Real.exp 2) ^ r := by
          rw [← pow_mul, mul_comm r 2, pow_mul, mul_pow, ← Real.exp_nat_mul]
          norm_num
        rw [hpow_eq]
        have h16_lt : (16 * Real.exp 2) ^ r < (64 * Real.exp 2) ^ r :=
          pow_lt_pow_left₀ (by have := Real.exp_pos 2; linarith) (by positivity) (by omega)
        have hden_pos : 0 < ((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r := by positivity
        have hr1_ne : ((r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        have h64_ne : (64 * Real.exp 2) ^ r ≠ 0 := by positivity
        have hrew : ((r : ℝ) + 1) ^ 2 * (4 / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r)) *
            (16 * Real.exp 2) ^ r = 4 * ((16 * Real.exp 2) ^ r / (64 * Real.exp 2) ^ r) := by
          field_simp [hr1_ne, h64_ne]
        rw [hrew]
        have hrat : (16 * Real.exp 2) ^ r / (64 * Real.exp 2) ^ r < 1 :=
          (div_lt_one (by positivity)).mpr h16_lt
        linarith
      nlinarith [show (0 : ℝ) ≤ ((r : ℝ) + 1) * Real.sqrt δ * (4 * Real.exp 1) ^ r by positivity]
    linarith
  rcases hcard_or with hA_c | hB_c
  · exact hinterp_contra A SA 1 hAdeg hA_c
      (fun k hk => Finset.mem_filter.mp hk) ⟨by norm_num, le_rfl⟩ hA1
  · exact hinterp_contra B SB (-1) hBdeg hB_c
      (fun k hk => Finset.mem_filter.mp hk) ⟨le_rfl, by norm_num⟩ hBm1

lemma tv_lower_bound {m : ℕ} (hm : 4 ≤ m) (hmev : Even m) {P Q : Fin (m + 1) → ℝ}
    (_hP_nn : ∀ i, 0 ≤ P i) (hP_sym : ∀ i, P i = P (Fin.rev i))
    (hP_par : ∀ i, P i ≠ 0 → i.val % 2 = 0) (hP1 : (∑ i, P i) = 1)
    (_hQ_nn : ∀ i, 0 ≤ Q i) (hQ_sym : ∀ i, Q i = Q (Fin.rev i))
    (hQ_par : ∀ i, Q i ≠ 0 → i.val % 2 = 1) (hQ1 : (∑ i, Q i) = 1) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc (-(m : ℤ)) (m : ℤ) ∧
      (1 : ℝ) / (((m / 2 : ℕ) + 1 : ℝ) ^ 2 * (64 * Real.exp 2) ^ (m / 2)) ≤
        |∑ d ∈ S, (diffMass P d - diffMass Q d)| := by
  set r : ℕ := m / 2
  have hm2r : m = 2 * r := by rcases hmev with ⟨t, ht⟩; omega
  have hr1 : 1 ≤ r := by omega
  let A : Polynomial ℝ :=
    ∑ i : Fin (m + 1), Polynomial.C (P i + Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))
  let B : Polynomial ℝ :=
    ∑ i : Fin (m + 1), Polynomial.C (P i - Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))
  have hAdeg : A.natDegree ≤ r := by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le r, fun i _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    have hi : i.val ≤ 2 * r := by omega
    omega
  have hBdeg : B.natDegree ≤ r := by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le r, fun i _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    have hi : i.val ≤ 2 * r := by omega
    omega
  have hA1 : |A.eval 1| = 2 := by
    change |(Polynomial.evalRingHom (1 : ℝ)) A| = 2
    dsimp only [A]
    rw [map_sum]
    have hterm : ∀ i : Fin (m + 1),
        (Polynomial.evalRingHom (1 : ℝ))
          (Polynomial.C (P i + Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))) =
        P i + Q i := by
      intro i
      change (Polynomial.C (P i + Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))).eval 1 = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← Real.cos_zero,
          Polynomial.Chebyshev.T_real_cos, mul_zero, Real.cos_zero, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, hP1, hQ1]
    norm_num
  have hBm1 : |B.eval (-1)| = 2 := by
    change |(Polynomial.evalRingHom (-1 : ℝ)) B| = 2
    dsimp only [B]
    rw [map_sum]
    have hterm : ∀ i : Fin (m + 1),
        (Polynomial.evalRingHom (-1 : ℝ))
          (Polynomial.C (P i - Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))) =
        (-1 : ℝ) ^ r * (P i + Q i) := by
      intro i
      change (Polynomial.C (P i - Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))).eval (-1) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      conv_lhs => rw [← Real.cos_pi, Polynomial.Chebyshev.T_real_cos]
      have hcos : Real.cos ((((i.val : ℤ) - (r : ℤ)) : ℤ) * Real.pi) =
          (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ r := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul, Real.cos_sub,
            Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
        ring
      rw [hcos]
      by_cases hPi : P i = 0
      · by_cases hQi : Q i = 0
        · simp [hPi, hQi]
        · have hodd : Odd i.val := Nat.odd_iff.mpr (hQ_par i hQi)
          rw [hPi, hodd.neg_one_pow]
          ring
      · have hev : Even i.val := Nat.even_iff.mpr (hP_par i hPi)
        have hQi : Q i = 0 := by
          by_contra hQne
          have h1 := hP_par i hPi
          have h2 := hQ_par i hQne
          omega
        rw [hQi, hev.neg_one_pow]
        ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hP1, hQ1, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
    norm_num
  obtain ⟨u, hu, hAB_lo⟩ := poly_product_sup_lower r hr1 A B hAdeg hBdeg hA1 hBm1
  let θ : ℝ := Real.arccos u
  have hcosθ : Real.cos θ = u := Real.cos_arccos hu.1 hu.2
  -- Show A(cos θ) * B(cos θ) = ∑ d, (diffMass P d - diffMass Q d) * cos(d * θ)
  have hsin_zero : ∀ (F : Fin (m + 1) → ℝ), (∀ i, F i = F (Fin.rev i)) →
      (∑ i : Fin (m + 1), F i * Real.sin (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) = 0 := by
    intro F hFsym
    have hneg : (∑ i : Fin (m + 1), F i * Real.sin (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) =
        -(∑ i : Fin (m + 1), F i * Real.sin (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) := by
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change F (Fin.rev i) * Real.sin ((((Fin.rev i).val : ℤ) - (r : ℤ) : ℝ) * θ) = _
      rw [← hFsym i]
      have hrev : ((Fin.rev i).val : ℝ) - (r : ℝ) = -((i.val : ℝ) - (r : ℝ)) := by
        have h1 : (Fin.rev i).val + i.val = 2 * r := by
          simp only [Fin.val_rev]; omega
        have h2 : ((Fin.rev i).val : ℝ) + (i.val : ℝ) = 2 * (r : ℝ) := by exact_mod_cast h1
        linarith
      have hcast1 : (((Fin.rev i).val : ℤ) - (r : ℤ) : ℝ) = ((Fin.rev i).val : ℝ) - (r : ℝ) := by
        push_cast; ring
      have hcast2 : (((i.val : ℤ) - (r : ℤ)) : ℝ) = (i.val : ℝ) - (r : ℝ) := by
        push_cast; ring
      rw [hcast1, hcast2, hrev, neg_mul, Real.sin_neg]
      ring
    linarith
  have hsq_id : ∀ (F : Fin (m + 1) → ℝ), (∀ i, F i = F (Fin.rev i)) →
      (∑ i : Fin (m + 1), F i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) ^ 2 =
      ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), diffMass F d * Real.cos ((d : ℝ) * θ) := by
    intro F hFsym
    have hs := hsin_zero F hFsym
    have h1 : (∑ i : Fin (m + 1), F i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) ^ 2 =
        (∑ i : Fin (m + 1), F i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) ^ 2 +
        (∑ i : Fin (m + 1), F i * Real.sin (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) ^ 2 := by
      rw [hs, zero_pow (by norm_num), add_zero]
    rw [h1, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    have h2 : (∑ x : Fin (m + 1),
        ((∑ y : Fin (m + 1), F x * Real.cos (((x.val : ℤ) - (r : ℤ) : ℝ) * θ) *
            (F y * Real.cos (((y.val : ℤ) - (r : ℤ) : ℝ) * θ))) +
         (∑ y : Fin (m + 1), F x * Real.sin (((x.val : ℤ) - (r : ℤ) : ℝ) * θ) *
            (F y * Real.sin (((y.val : ℤ) - (r : ℤ) : ℝ) * θ))))) =
        ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
          F x * F y * Real.cos ((((x.val : ℤ) - (y.val : ℤ)) : ℝ) * θ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : (((x.val : ℤ) - (y.val : ℤ)) : ℝ) * θ =
          (((x.val : ℤ) - (r : ℤ) : ℝ) * θ) - (((y.val : ℤ) - (r : ℤ) : ℝ) * θ) := by ring
      rw [harg, Real.cos_sub]
      ring
    rw [h2]
    unfold diffMass
    have hrhs_swap : (∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
          if (x.val : ℤ) - (y.val : ℤ) = d then F x * F y else 0) * Real.cos ((d : ℝ) * θ)) =
        ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
          ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (if (x.val : ℤ) - (y.val : ℤ) = d then F x * F y else 0) * Real.cos ((d : ℝ) * θ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hrhs_swap]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hmem : (x.val : ℤ) - (y.val : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      rw [Finset.mem_Icc]
      have hx : (x.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
      have hy : (y.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp y.isLt
      omega
    rw [Finset.sum_eq_single ((x.val : ℤ) - (y.val : ℤ))]
    · simp
    · intro d _ hne; rw [ite_eq_right hne.symm, zero_mul]
    · intro h; exact (h hmem).elim
  have hAB_eq : A.eval u * B.eval u =
      ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (diffMass P d - diffMass Q d) * Real.cos ((d : ℝ) * θ) := by
    rw [← hcosθ]
    have hAe : A.eval (Real.cos θ) =
        (∑ i : Fin (m + 1), P i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) +
        (∑ i : Fin (m + 1), Q i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) := by
      dsimp only [A]
      change (Polynomial.evalRingHom (Real.cos θ)) _ = _
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Polynomial.C (P i + Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))).eval (Real.cos θ) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
      push_cast; ring
    have hBe : B.eval (Real.cos θ) =
        (∑ i : Fin (m + 1), P i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) -
        (∑ i : Fin (m + 1), Q i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) := by
      dsimp only [B]
      change (Polynomial.evalRingHom (Real.cos θ)) _ = _
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Polynomial.C (P i - Q i) * Polynomial.Chebyshev.T ℝ ((i.val : ℤ) - (r : ℤ))).eval (Real.cos θ) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
      push_cast; ring
    rw [hAe, hBe]
    have hdiff_sq :
        ((∑ i : Fin (m + 1), P i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) +
         (∑ i : Fin (m + 1), Q i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ))) *
        ((∑ i : Fin (m + 1), P i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) -
         (∑ i : Fin (m + 1), Q i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ))) =
        (∑ i : Fin (m + 1), P i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) ^ 2 -
        (∑ i : Fin (m + 1), Q i * Real.cos (((i.val : ℤ) - (r : ℤ) : ℝ) * θ)) ^ 2 := by ring
    rw [hdiff_sq, hsq_id P hP_sym, hsq_id Q hQ_sym, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hl1_lo : (4 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r) ≤
      ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |diffMass P d - diffMass Q d| := by
    refine hAB_lo.trans ?_
    rw [hAB_eq]
    calc
      |∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (diffMass P d - diffMass Q d) * Real.cos ((d : ℝ) * θ)|
        ≤ ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |(diffMass P d - diffMass Q d) * Real.cos ((d : ℝ) * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |diffMass P d - diffMass Q d| := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  -- Split Icc (-m) m into S+ = {d | diffMass P d >= diffMass Q d} and S-
  let D := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let Sp := D.filter (fun d => diffMass Q d ≤ diffMass P d)
  let Sm := D.filter (fun d => ¬ (diffMass Q d ≤ diffMass P d))
  have hsum_zero : (∑ d ∈ D, (diffMass P d - diffMass Q d)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_diffMass hP1, sum_diffMass hQ1, sub_self]
  have hsplit_abs : (∑ d ∈ D, |diffMass P d - diffMass Q d|) =
      (∑ d ∈ Sp, (diffMass P d - diffMass Q d)) - (∑ d ∈ Sm, (diffMass P d - diffMass Q d)) := by
    rw [← Finset.sum_filter_add_sum_filter_not D (fun d => diffMass Q d ≤ diffMass P d)]
    have hp : (∑ d ∈ Sp, |diffMass P d - diffMass Q d|) = ∑ d ∈ Sp, (diffMass P d - diffMass Q d) :=
      Finset.sum_congr rfl fun d hd => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hd).2)
    have hm' : (∑ d ∈ Sm, |diffMass P d - diffMass Q d|) = -(∑ d ∈ Sm, (diffMass P d - diffMass Q d)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hlt : diffMass P d < diffMass Q d := not_le.mp (Finset.mem_filter.mp hd).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    dsimp only [Sp, Sm] at hp hm' ⊢
    linarith
  have hsplit_zero : (∑ d ∈ Sp, (diffMass P d - diffMass Q d)) +
      (∑ d ∈ Sm, (diffMass P d - diffMass Q d)) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not D (fun d => diffMass Q d ≤ diffMass P d), hsum_zero]
  have hSp_val : ∑ d ∈ Sp, (diffMass P d - diffMass Q d) =
      (1 / 2 : ℝ) * ∑ d ∈ D, |diffMass P d - diffMass Q d| := by linarith
  refine ⟨Sp, Finset.filter_subset _ _, ?_⟩
  have hSp_nn : 0 ≤ ∑ d ∈ Sp, (diffMass P d - diffMass Q d) :=
    Finset.sum_nonneg fun d hd => sub_nonneg.mpr (Finset.mem_filter.mp hd).2
  rw [abs_of_nonneg hSp_nn, hSp_val]
  have hcast_eq : ((m / 2 : ℕ) + 1 : ℝ) = (r : ℝ) + 1 := by rfl
  rw [hcast_eq]
  have hhalf : (1 / 2 : ℝ) * ((4 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r)) =
      2 * ((1 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r)) := by ring
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r) := by positivity
  linarith

lemma chebyshev_product_sep {m k : ℕ} (hk : 1 ≤ k) {P Q : Fin (m + 1) → ℝ}
    (hP_nn : ∀ i, 0 ≤ P i) (hP1 : (∑ i, P i) = 1)
    (hQ_nn : ∀ i, 0 ≤ Q i) (hQ1 : (∑ i, Q i) = 1)
    {S : Finset ℤ} (hS_sub : S ⊆ Finset.Icc (-(m : ℤ)) (m : ℤ))
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ |∑ d ∈ S, (diffMass P d - diffMass Q d)|)
    (hk_ge : 4 / δ ^ 2 ≤ (k : ℝ)) :
    ∃ A : Set (Fin k → ℤ),
      |(∑ x : Fin k → Fin (m + 1), ∑ y : Fin k → Fin (m + 1),
          if (fun i => ((x i).val : ℤ) - (y i).val) ∈ A then ∏ i, P (x i) * P (y i) else 0) -
       (∑ x : Fin k → Fin (m + 1), ∑ y : Fin k → Fin (m + 1),
          if (fun i => ((x i).val : ℤ) - (y i).val) ∈ A then ∏ i, Q (x i) * Q (y i) else 0)| ≥
        1 / 2 := by
  let D : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let Sk := Fintype.piFinset (fun _ : Fin k => D)
  let p : ℝ := ∑ d ∈ S, diffMass P d
  let q : ℝ := ∑ d ∈ S, diffMass Q d
  have hp_bd : 0 ≤ p ∧ p ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun d _ => diffMass_nonneg hP_nn d, ?_⟩
    calc
      p ≤ ∑ d ∈ D, diffMass P d :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d _ _ => diffMass_nonneg hP_nn d
      _ = 1 := sum_diffMass hP1
  have hq_bd : 0 ≤ q ∧ q ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun d _ => diffMass_nonneg hQ_nn d, ?_⟩
    calc
      q ≤ ∑ d ∈ D, diffMass Q d :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d _ _ => diffMass_nonneg hQ_nn d
      _ = 1 := sum_diffMass hQ1
  -- For any law μ on D with mass mS on S, Chebyshev bound on ∑_i (1_{v_i ∈ S} - mS)^2
  have hvar : ∀ (μ : ℤ → ℝ), (∀ d ∈ D, 0 ≤ μ d) → (∑ d ∈ D, μ d) = 1 →
      let mS : ℝ := ∑ d ∈ S, μ d
      (∑ v ∈ Sk, (∏ i : Fin k, μ (v i)) *
        ((∑ i : Fin k, (if v i ∈ S then (1 : ℝ) else 0)) - (k : ℝ) * mS) ^ 2) =
      (k : ℝ) * mS * (1 - mS) := by
    intro μ hμ_nn hμ1 mS
    have hprod1 : ∀ (_T : Finset (Fin k)) (g : Fin k → ℤ → ℝ),
        (∑ v ∈ Sk, ∏ i : Fin k, g i (v i)) = ∏ i : Fin k, ∑ d ∈ D, g i d := by
      intro _T g
      exact sum_piFinset_prod D k g
    -- Expand square: ∑_i (Z_i - mS)^2 + ∑_{i ≠ j} (Z_i - mS)(Z_j - mS)
    have hexp : ∀ v : Fin k → ℤ,
        ((∑ i : Fin k, (if v i ∈ S then (1 : ℝ) else 0)) - (k : ℝ) * mS) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k,
          ((if v i ∈ S then (1 : ℝ) else 0) - mS) * ((if v j ∈ S then (1 : ℝ) else 0) - mS) := by
      intro v
      have hsub : (∑ i : Fin k, (if v i ∈ S then (1 : ℝ) else 0)) - (k : ℝ) * mS =
          ∑ i : Fin k, ((if v i ∈ S then (1 : ℝ) else 0) - mS) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsub, sq, Finset.sum_mul_sum]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ i : Fin k, ∑ v ∈ Sk, ∑ j : Fin k,
        (∏ l : Fin k, μ (v l)) *
          (((if v i ∈ S then (1 : ℝ) else 0) - mS) * ((if v j ∈ S then (1 : ℝ) else 0) - mS))) =
        ∑ i : Fin k, ∑ j : Fin k, ∑ v ∈ Sk,
          (∏ l : Fin k, μ (v l)) *
            (((if v i ∈ S then (1 : ℝ) else 0) - mS) * ((if v j ∈ S then (1 : ℝ) else 0) - mS)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hmean0 : (∑ d ∈ D, μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS)) = 0 := by
      have h1 : (∑ d ∈ D, μ d * (if d ∈ S then (1 : ℝ) else 0)) = mS := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        have hflt : D.filter (fun d => d ∈ S) = S := by
          ext d; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
        rw [hflt]
      have h2 : (∑ d ∈ D, μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS)) =
          (∑ d ∈ D, μ d * (if d ∈ S then (1 : ℝ) else 0)) - (∑ d ∈ D, μ d) * mS := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [h2, h1, hμ1, one_mul, sub_self]
    have hvar1 : (∑ d ∈ D, μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS) ^ 2) = mS * (1 - mS) := by
      have h1 : (∑ d ∈ D, μ d * (if d ∈ S then (1 : ℝ) else 0)) = mS := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        have hflt : D.filter (fun d => d ∈ S) = S := by
          ext d; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
        rw [hflt]
      have h2 : (∑ d ∈ D, μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS) ^ 2) =
          (1 - 2 * mS) * (∑ d ∈ D, μ d * (if d ∈ S then (1 : ℝ) else 0)) +
          mS ^ 2 * (∑ d ∈ D, μ d) := by
        have ht1 : (1 - 2 * mS) * (∑ d ∈ D, μ d * (if d ∈ S then (1 : ℝ) else 0)) =
            ∑ d ∈ D, (1 - 2 * mS) * (μ d * (if d ∈ S then (1 : ℝ) else 0)) := Finset.mul_sum _ _ _
        have ht2 : mS ^ 2 * (∑ d ∈ D, μ d) = ∑ d ∈ D, mS ^ 2 * μ d := Finset.mul_sum _ _ _
        rw [ht1, ht2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
      rw [h2, h1, hμ1]
      ring
    have hpair : ∀ i j : Fin k,
        (∑ v ∈ Sk, (∏ l : Fin k, μ (v l)) *
          (((if v i ∈ S then (1 : ℝ) else 0) - mS) * ((if v j ∈ S then (1 : ℝ) else 0) - mS))) =
        if i = j then mS * (1 - mS) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        let g : Fin k → ℤ → ℝ := fun l d =>
          if l = i then μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS) ^ 2 else μ d
        have heq_g : ∀ v ∈ Sk,
            (∏ l : Fin k, μ (v l)) *
              (((if v i ∈ S then (1 : ℝ) else 0) - mS) * ((if v i ∈ S then (1 : ℝ) else 0) - mS)) =
            ∏ l : Fin k, g l (v l) := by
          intro v _
          rw [← sq, ← Finset.mul_prod_erase Finset.univ (fun l => g l (v l)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun l => μ (v l)) (Finset.mem_univ i)]
          dsimp only [g]
          rw [ite_eq_left rfl]
          have hp : (∏ l ∈ Finset.univ.erase i, if l = i then μ (v l) *
              ((if v l ∈ S then (1 : ℝ) else 0) - mS) ^ 2 else μ (v l)) =
              ∏ l ∈ Finset.univ.erase i, μ (v l) :=
            Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1
          rw [hp]; ring
        rw [Finset.sum_congr rfl heq_g, hprod1 Finset.univ g,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        dsimp only [g]
        simp only [↓reduceIte]
        rw [hvar1]
        have hp : (∏ l ∈ Finset.univ.erase i, ∑ d ∈ D,
            if l = i then μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS) ^ 2 else μ d) = 1 := by
          refine Finset.prod_eq_one fun l hl => ?_
          have hne : l ≠ i := (Finset.mem_erase.mp hl).1
          simp_rw [ite_eq_right hne]
          exact hμ1
        rw [hp, mul_one]
      · rw [ite_eq_right hij]
        let g : Fin k → ℤ → ℝ := fun l d =>
          if l = i then μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS)
          else if l = j then μ d * ((if d ∈ S then (1 : ℝ) else 0) - mS)
          else μ d
        have heq_g : ∀ v ∈ Sk,
            (∏ l : Fin k, μ (v l)) *
              (((if v i ∈ S then (1 : ℝ) else 0) - mS) * ((if v j ∈ S then (1 : ℝ) else 0) - mS)) =
            ∏ l : Fin k, g l (v l) := by
          intro v _
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun l => g l (v l)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => g l (v l)) hj_mem,
              ← Finset.mul_prod_erase Finset.univ (fun l => μ (v l)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => μ (v l)) hj_mem]
          dsimp only [g]
          rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
          have hp : (∏ l ∈ (Finset.univ.erase i).erase j,
              if l = i then μ (v l) * ((if v l ∈ S then (1 : ℝ) else 0) - mS)
              else if l = j then μ (v l) * ((if v l ∈ S then (1 : ℝ) else 0) - mS)
              else μ (v l)) = ∏ l ∈ (Finset.univ.erase i).erase j, μ (v l) := by
            refine Finset.prod_congr rfl fun l hl => ?_
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
            rw [ite_eq_right hli, ite_eq_right hlj]
          rw [hp]; ring
        rw [Finset.sum_congr rfl heq_g, hprod1 Finset.univ g]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [g]
        simp only [↓reduceIte]
        exact hmean0
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  -- Pick threshold T = k * (p + q) / 2 and event A = {v | ∑ 1_{v_i ∈ S} ≥ T}
  let T : ℝ := (k : ℝ) * (p + q) / 2
  let A : Set (Fin k → ℤ) := {v | T ≤ ∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0}
  refine ⟨A, ?_⟩
  rw [obs_eq_sum_diffMass P A, obs_eq_sum_diffMass Q A]
  have hcheb : ∀ (μ : ℤ → ℝ), (∀ d ∈ D, 0 ≤ μ d) → (∑ d ∈ D, μ d) = 1 →
      let mS : ℝ := ∑ d ∈ S, μ d
      (∑ v ∈ Sk, if |((∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * mS)| ≥
          (k : ℝ) * δ / 2 then ∏ i : Fin k, μ (v i) else 0) ≤ 1 / 4 := by
    intro μ hμ_nn hμ1 mS
    have hmS_bd : 0 ≤ mS ∧ mS ≤ 1 := by
      refine ⟨Finset.sum_nonneg fun d hd => hμ_nn d (hS_sub hd), ?_⟩
      calc
        mS ≤ ∑ d ∈ D, μ d := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d hd _ => hμ_nn d hd
        _ = 1 := hμ1
    have hvar_bd : mS * (1 - mS) ≤ 1 / 4 := by nlinarith [sq_nonneg (mS - 1 / 2)]
    have hstep : ((k : ℝ) * δ / 2) ^ 2 * (∑ v ∈ Sk,
        if |((∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * mS)| ≥
          (k : ℝ) * δ / 2 then ∏ i : Fin k, μ (v i) else 0) ≤ (k : ℝ) / 4 := by
      rw [Finset.mul_sum]
      calc
        ∑ v ∈ Sk, ((k : ℝ) * δ / 2) ^ 2 *
            (if |((∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * mS)| ≥
              (k : ℝ) * δ / 2 then ∏ i : Fin k, μ (v i) else 0)
          ≤ ∑ v ∈ Sk, (∏ i : Fin k, μ (v i)) *
              ((∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * mS) ^ 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hp_nn : 0 ≤ ∏ i : Fin k, μ (v i) :=
              Finset.prod_nonneg fun i _ => hμ_nn (v i) (Fintype.mem_piFinset.mp hv i)
            split_ifs with hge
            · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) * δ / 2) hge 2
              rw [sq_abs] at hsq
              have hmul := mul_le_mul_of_nonneg_left hsq hp_nn
              linarith
            · rw [mul_zero]; positivity
        _ = (k : ℝ) * mS * (1 - mS) := hvar μ hμ_nn hμ1
        _ ≤ (k : ℝ) * (1 / 4) := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
        _ = (k : ℝ) / 4 := by ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkd_pos : 0 < ((k : ℝ) * δ / 2) ^ 2 := by positivity
    have hkd_ge : (k : ℝ) ≤ ((k : ℝ) * δ / 2) ^ 2 := by
      have h1 : 4 ≤ (k : ℝ) * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hk_ge (sq_nonneg δ)
        have hc : 4 / δ ^ 2 * δ ^ 2 = 4 := by field_simp [hδ.ne']
        linarith
      nlinarith [show ((k : ℝ) * δ / 2) ^ 2 = (k : ℝ) * ((k : ℝ) * δ ^ 2) / 4 by ring]
    have hsum_nn : 0 ≤ ∑ v ∈ Sk,
        if |((∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * mS)| ≥
          (k : ℝ) * δ / 2 then ∏ i : Fin k, μ (v i) else 0 := by
      refine Finset.sum_nonneg fun v hv => ?_
      split_ifs
      · exact Finset.prod_nonneg fun i _ => hμ_nn (v i) (Fintype.mem_piFinset.mp hv i)
      · exact le_rfl
    nlinarith
  have hsum_P_tot : (∑ v ∈ Sk, ∏ i : Fin k, diffMass P (v i)) = 1 := by
    have h := obs_eq_sum_diffMass P (Set.univ : Set (Fin k → ℤ))
    simp only [Set.mem_univ, ↓reduceIte] at h
    rw [show (∑ v ∈ Sk, ∏ i : Fin k, diffMass P (v i)) =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(m : ℤ)) (m : ℤ)),
          ∏ i, diffMass P (v i) from rfl, ← h]
    simp only [Finset.prod_mul_distrib]
    rw [← Finset.sum_mul_sum, ← Fintype.prod_sum]
    simp [hP1]
  have hsum_Q_tot : (∑ v ∈ Sk, ∏ i : Fin k, diffMass Q (v i)) = 1 := by
    have h := obs_eq_sum_diffMass Q (Set.univ : Set (Fin k → ℤ))
    simp only [Set.mem_univ, ↓reduceIte] at h
    rw [show (∑ v ∈ Sk, ∏ i : Fin k, diffMass Q (v i)) =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(m : ℤ)) (m : ℤ)),
          ∏ i, diffMass Q (v i) from rfl, ← h]
    simp only [Finset.prod_mul_distrib]
    rw [← Finset.sum_mul_sum, ← Fintype.prod_sum]
    simp [hQ1]
  have hgap' : δ ≤ |p - q| := by
    dsimp only [p, q]; rwa [← Finset.sum_sub_distrib]
  have hPc := hcheb (diffMass P) (fun d _ => diffMass_nonneg hP_nn d) (sum_diffMass hP1)
  have hQc := hcheb (diffMass Q) (fun d _ => diffMass_nonneg hQ_nn d) (sum_diffMass hQ1)
  rcases le_or_gt q p with hqp | hpq
  · have hpq_gap : δ ≤ p - q := by rwa [abs_of_nonneg (sub_nonneg.mpr hqp)] at hgap'
    have hP_miss : (∑ v ∈ Sk, if v ∉ A then ∏ i : Fin k, diffMass P (v i) else 0) ≤ 1 / 4 := by
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) hPc
      have hnn : 0 ≤ ∏ i : Fin k, diffMass P (v i) :=
        Finset.prod_nonneg fun i _ => diffMass_nonneg hP_nn (v i)
      by_cases hvA : v ∈ A
      · rw [ite_eq_right (by simp [hvA])]
        split_ifs <;> linarith
      · rw [ite_eq_left hvA]
        have hlt : (∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) < T := not_le.mp hvA
        have hge : (k : ℝ) * δ / 2 ≤ |(∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * p| := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          rw [abs_of_neg (by dsimp only [T] at hlt; nlinarith)]
          dsimp only [T] at hlt; nlinarith
        rw [ite_eq_left hge]
    have hQ_hit : (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass Q (v i) else 0) ≤ 1 / 4 := by
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) hQc
      have hnn : 0 ≤ ∏ i : Fin k, diffMass Q (v i) :=
        Finset.prod_nonneg fun i _ => diffMass_nonneg hQ_nn (v i)
      by_cases hvA : v ∈ A
      · rw [ite_eq_left hvA]
        have hge : (k : ℝ) * δ / 2 ≤ |(∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * q| := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : T ≤ ∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0 := hvA
          rw [abs_of_nonneg (by dsimp only [T] at h1; nlinarith)]
          dsimp only [T] at h1; nlinarith
        rw [ite_eq_left hge]
      · rw [ite_eq_right hvA]
        split_ifs <;> linarith
    have hP_hit : 3 / 4 ≤ ∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass P (v i) else 0 := by
      have htot : (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass P (v i) else 0) +
          (∑ v ∈ Sk, if v ∉ A then ∏ i : Fin k, diffMass P (v i) else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        trans (∑ v ∈ Sk, ∏ i : Fin k, diffMass P (v i))
        · refine Finset.sum_congr rfl fun v _ => by by_cases h : v ∈ A <;> simp [h]
        · exact hsum_P_tot
      linarith
    have hdiff : 1 / 2 ≤ (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass P (v i) else 0) -
        (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass Q (v i) else 0) := by linarith
    exact hdiff.trans (le_abs_self _)
  · have hqp_gap : δ ≤ q - p := by
      rw [abs_of_neg (sub_neg.mpr hpq), neg_sub] at hgap'
      exact hgap'
    have hQ_miss : (∑ v ∈ Sk, if v ∉ A then ∏ i : Fin k, diffMass Q (v i) else 0) ≤ 1 / 4 := by
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) hQc
      have hnn : 0 ≤ ∏ i : Fin k, diffMass Q (v i) :=
        Finset.prod_nonneg fun i _ => diffMass_nonneg hQ_nn (v i)
      by_cases hvA : v ∈ A
      · rw [ite_eq_right (by simp [hvA])]
        split_ifs <;> linarith
      · rw [ite_eq_left hvA]
        have hlt : (∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) < T := not_le.mp hvA
        have hge : (k : ℝ) * δ / 2 ≤ |(∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * q| := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          rw [abs_of_neg (by dsimp only [T] at hlt; nlinarith)]
          dsimp only [T] at hlt; nlinarith
        rw [ite_eq_left hge]
    have hP_hit : (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass P (v i) else 0) ≤ 1 / 4 := by
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) hPc
      have hnn : 0 ≤ ∏ i : Fin k, diffMass P (v i) :=
        Finset.prod_nonneg fun i _ => diffMass_nonneg hP_nn (v i)
      by_cases hvA : v ∈ A
      · rw [ite_eq_left hvA]
        have hge : (k : ℝ) * δ / 2 ≤ |(∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0) - (k : ℝ) * p| := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : T ≤ ∑ i : Fin k, if v i ∈ S then (1 : ℝ) else 0 := hvA
          rw [abs_of_nonneg (by dsimp only [T] at h1; nlinarith)]
          dsimp only [T] at h1; nlinarith
        rw [ite_eq_left hge]
      · rw [ite_eq_right hvA]
        split_ifs <;> linarith
    have hQ_hit : 3 / 4 ≤ ∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass Q (v i) else 0 := by
      have htot : (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass Q (v i) else 0) +
          (∑ v ∈ Sk, if v ∉ A then ∏ i : Fin k, diffMass Q (v i) else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        trans (∑ v ∈ Sk, ∏ i : Fin k, diffMass Q (v i))
        · refine Finset.sum_congr rfl fun v _ => by by_cases h : v ∈ A <;> simp [h]
        · exact hsum_Q_tot
      linarith
    have hdiff : 1 / 2 ≤ (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass Q (v i) else 0) -
        (∑ v ∈ Sk, if v ∈ A then ∏ i : Fin k, diffMass P (v i) else 0) := by linarith
    exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)

lemma mbr16_main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → Even m →
      let ok := fun (P : Fin (m + 1) → ℝ) (b : ℕ) =>
        (∀ i, 0 ≤ P i ∧ P i = P (Fin.rev i) ∧ (P i ≠ 0 → i.val % 2 = b)) ∧
        (∑ i, P i) = 1 ∧ (∑ i, P i * ((i.val : ℝ) - (m : ℝ) / 2) ^ 2) ≤ (m : ℝ)
      let sep := fun k : ℕ =>
        let obs := fun (P : Fin (m + 1) → ℝ) (A : Set (Fin k → ℤ)) =>
          ∑ x : Fin k → Fin (m + 1), ∑ y : Fin k → Fin (m + 1),
            if (fun i => ((x i).val : ℤ) - (y i).val) ∈ A then ∏ i, P (x i) * P (y i) else 0
        ∀ P Q, ok P 0 → ok Q 1 → ∃ A, |obs P A - obs Q A| ≥ 1 / 2
      (∃ k, 1 ≤ k ∧ sep k ∧ (k : ℝ) ≤ Real.exp (C * m)) ∧
      ∀ k, 1 ≤ k → sep k → Real.exp (c * m) ≤ (k : ℝ) := by
  refine ⟨1 / 4, 12, by norm_num, by norm_num, 8, by norm_num, fun m hm hmev => ?_⟩
  dsimp only
  set r : ℕ := m / 2
  have hm2r : m = 2 * r := by rcases hmev with ⟨t, ht⟩; omega
  have hr4 : 4 ≤ r := by omega
  constructor
  · -- Upper bound on k
    let δ : ℝ := (1 : ℝ) / (((r : ℝ) + 1) ^ 2 * (64 * Real.exp 2) ^ r)
    have hδ_pos : 0 < δ := by positivity
    let k : ℕ := ⌈4 / δ ^ 2⌉₊
    have hk_ge : 4 / δ ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
    have hk1 : 1 ≤ k := by
      have h1 : 1 ≤ 4 / δ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
        have hδ_le1 : δ ≤ 1 := by
          dsimp only [δ]
          rw [div_le_one (by positivity)]
          have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
            have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
            nlinarith
          have h2 : (1 : ℝ) ≤ (64 * Real.exp 2) ^ r :=
            one_le_pow₀ (by have := Real.exp_pos 2; linarith [Real.add_one_le_exp (2 : ℝ)])
          nlinarith
        nlinarith
      exact_mod_cast (h1.trans hk_ge)
    refine ⟨k, hk1, ?_, ?_⟩
    · intro P Q hP hQ
      obtain ⟨S, hS_sub, hS_gap⟩ := tv_lower_bound (by omega) hmev
        (fun i => (hP.1 i).1) (fun i => (hP.1 i).2.1) (fun i => (hP.1 i).2.2) hP.2.1
        (fun i => (hQ.1 i).1) (fun i => (hQ.1 i).2.1) (fun i => (hQ.1 i).2.2) hQ.2.1
      have hgap' : δ ≤ |∑ d ∈ S, (diffMass P d - diffMass Q d)| := hS_gap
      exact chebyshev_product_sep hk1 (fun i => (hP.1 i).1) hP.2.1
        (fun i => (hQ.1 i).1) hQ.2.1 hS_sub hδ_pos hgap' hk_ge
    · have hk_lt : (k : ℝ) < 4 / δ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hinv_δ : 1 / δ ^ 2 = ((r : ℝ) + 1) ^ 4 * (64 * Real.exp 2) ^ m := by
        dsimp only [δ]
        rw [div_pow, one_pow, one_div_div, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, ← hm2r]
        norm_num
      have h41 : 4 / δ ^ 2 + 1 ≤ 5 * ((r : ℝ) + 1) ^ 4 * (64 * Real.exp 2) ^ m := by
        have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 * (64 * Real.exp 2) ^ m := by
          have ha : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
          have hb : (1 : ℝ) ≤ (64 * Real.exp 2) ^ m :=
            one_le_pow₀ (by linarith [Real.add_one_le_exp (2 : ℝ)])
          nlinarith
        have hrew : 4 / δ ^ 2 = 4 * (1 / δ ^ 2) := by ring
        rw [hrew, hinv_δ]
        linarith
      have hr1_exp : ((r : ℝ) + 1) ^ 4 ≤ Real.exp (2 * (m : ℝ)) := by
        have h1 : (r : ℝ) + 1 ≤ Real.exp (r : ℝ) := by
          have := Real.add_one_le_exp (r : ℝ); linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 4
        rw [← Real.exp_nat_mul] at h2
        have hmcast : (m : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hm2r
        have heq : (4 : ℕ) * (r : ℝ) = 2 * (m : ℝ) := by push_cast; linarith
        rwa [heq] at h2
      have h5_exp : (5 : ℝ) ≤ Real.exp (2 * (m : ℝ)) := by
        have hm_ge : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [Real.add_one_le_exp (2 * (m : ℝ))]
      have h64_exp : (64 * Real.exp 2) ^ m ≤ Real.exp (8 * (m : ℝ)) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h64 : (64 : ℝ) ≤ Real.exp 6 := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2e 6
          rw [← Real.exp_nat_mul] at h
          norm_num at h
          exact h
        have h64e : 64 * Real.exp 2 ≤ Real.exp 8 := by
          have h := mul_le_mul_of_nonneg_right h64 (Real.exp_pos 2).le
          rw [← Real.exp_add] at h
          norm_num at h
          exact h
        have hpow := pow_le_pow_left₀ (by positivity) h64e m
        rw [← Real.exp_nat_mul] at hpow
        simpa [mul_comm] using hpow
      calc
        (k : ℝ) ≤ 4 / δ ^ 2 + 1 := hk_lt.le
        _ ≤ 5 * ((r : ℝ) + 1) ^ 4 * (64 * Real.exp 2) ^ m := h41
        _ ≤ Real.exp (2 * (m : ℝ)) * Real.exp (2 * (m : ℝ)) * Real.exp (8 * (m : ℝ)) := by
            have h1 := mul_le_mul h5_exp hr1_exp (by positivity) (Real.exp_pos _).le
            exact mul_le_mul h1 h64_exp (by positivity) (by positivity)
        _ = Real.exp (12 * (m : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
  · -- Lower bound on k via even/odd split of Bin(m, 1/2)
    intro k hk1 hsep
    let P0 : Fin (m + 1) → ℝ := fun i =>
      if i.val % 2 = 0 then (Nat.choose m i.val : ℝ) / (2 : ℝ) ^ (m - 1) else 0
    let Q0 : Fin (m + 1) → ℝ := fun i =>
      if i.val % 2 = 1 then (Nat.choose m i.val : ℝ) / (2 : ℝ) ^ (m - 1) else 0
    have hP0_nn : ∀ i, 0 ≤ P0 i := fun i => by dsimp only [P0]; split_ifs <;> positivity
    have hQ0_nn : ∀ i, 0 ≤ Q0 i := fun i => by dsimp only [Q0]; split_ifs <;> positivity
    have hP0_sum : (∑ i, P0 i) = 1 := by
      dsimp only [P0]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i % 2 = 0 then (Nat.choose m i : ℝ) / (2 : ℝ) ^ (m - 1) else 0)]
      have hrew : (∑ i ∈ Finset.range (m + 1), if i % 2 = 0 then (Nat.choose m i : ℝ) / (2 : ℝ) ^ (m - 1) else 0) =
          (∑ i ∈ Finset.range (m + 1), if i % 2 = 0 then (Nat.choose m i : ℝ) else 0) / (2 : ℝ) ^ (m - 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hrew, (sum_choose_even_odd m (by omega)).1, div_self (by positivity)]
    have hQ0_sum : (∑ i, Q0 i) = 1 := by
      dsimp only [Q0]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i % 2 = 1 then (Nat.choose m i : ℝ) / (2 : ℝ) ^ (m - 1) else 0)]
      have hrew : (∑ i ∈ Finset.range (m + 1), if i % 2 = 1 then (Nat.choose m i : ℝ) / (2 : ℝ) ^ (m - 1) else 0) =
          (∑ i ∈ Finset.range (m + 1), if i % 2 = 1 then (Nat.choose m i : ℝ) else 0) / (2 : ℝ) ^ (m - 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hrew, (sum_choose_even_odd m (by omega)).2, div_self (by positivity)]
    have hP0_ok : (∀ i, 0 ≤ P0 i ∧ P0 i = P0 (Fin.rev i) ∧ (P0 i ≠ 0 → i.val % 2 = 0)) ∧
        (∑ i, P0 i) = 1 ∧ (∑ i, P0 i * ((i.val : ℝ) - (m : ℝ) / 2) ^ 2) ≤ (m : ℝ) := by
      refine ⟨fun i => ⟨hP0_nn i, ?_, ?_⟩, hP0_sum, ?_⟩
      · dsimp only [P0]
        have hrev : (Fin.rev i).val = m - i.val := by simp [Fin.val_rev]
        have hmod : (m - i.val) % 2 = i.val % 2 := by omega
        rw [hrev, hmod, Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)]
      · intro hne; dsimp only [P0] at hne; by_contra h0; exact hne (ite_eq_right h0)
      · have hle : (∑ i : Fin (m + 1), P0 i * ((i.val : ℝ) - (m : ℝ) / 2) ^ 2) ≤
            (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * ((i : ℝ) - (m : ℝ) / 2) ^ 2) /
              (2 : ℝ) ^ (m - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun i =>
            (if i % 2 = 0 then (Nat.choose m i : ℝ) / (2 : ℝ) ^ (m - 1) else 0) *
              ((i : ℝ) - (m : ℝ) / 2) ^ 2), Finset.sum_div]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · rw [div_mul_eq_mul_div]
          · rw [zero_mul]; positivity
        rw [binomial_variance_le m (by omega)] at hle
        have hdiv : (m : ℝ) * (2 : ℝ) ^ (m - 2) / (2 : ℝ) ^ (m - 1) = (m : ℝ) / 2 := by
          have hp : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
            ring
          rw [hp]
          have hne : (2 : ℝ) ^ (m - 2) ≠ 0 := by positivity
          field_simp [hne]
        linarith
    have hQ0_ok : (∀ i, 0 ≤ Q0 i ∧ Q0 i = Q0 (Fin.rev i) ∧ (Q0 i ≠ 0 → i.val % 2 = 1)) ∧
        (∑ i, Q0 i) = 1 ∧ (∑ i, Q0 i * ((i.val : ℝ) - (m : ℝ) / 2) ^ 2) ≤ (m : ℝ) := by
      refine ⟨fun i => ⟨hQ0_nn i, ?_, ?_⟩, hQ0_sum, ?_⟩
      · dsimp only [Q0]
        have hrev : (Fin.rev i).val = m - i.val := by simp [Fin.val_rev]
        have hmod : (m - i.val) % 2 = i.val % 2 := by omega
        rw [hrev, hmod, Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)]
      · intro hne; dsimp only [Q0] at hne; by_contra h1; exact hne (ite_eq_right h1)
      · have hle : (∑ i : Fin (m + 1), Q0 i * ((i.val : ℝ) - (m : ℝ) / 2) ^ 2) ≤
            (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * ((i : ℝ) - (m : ℝ) / 2) ^ 2) /
              (2 : ℝ) ^ (m - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun i =>
            (if i % 2 = 1 then (Nat.choose m i : ℝ) / (2 : ℝ) ^ (m - 1) else 0) *
              ((i : ℝ) - (m : ℝ) / 2) ^ 2), Finset.sum_div]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · rw [div_mul_eq_mul_div]
          · rw [zero_mul]; positivity
        rw [binomial_variance_le m (by omega)] at hle
        have hdiv : (m : ℝ) * (2 : ℝ) ^ (m - 2) / (2 : ℝ) ^ (m - 1) = (m : ℝ) / 2 := by
          have hp : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
            ring
          rw [hp]
          have hne : (2 : ℝ) ^ (m - 2) ≠ 0 := by positivity
          field_simp [hne]
        linarith
    obtain ⟨A, hA⟩ := hsep P0 Q0 hP0_ok hQ0_ok
    rw [obs_eq_sum_diffMass P0 A, obs_eq_sum_diffMass Q0 A] at hA
    let D := Finset.Icc (-(m : ℤ)) (m : ℤ)
    let Sk := Fintype.piFinset (fun _ : Fin k => D)
    have htv_le : |(∑ v ∈ Sk, if v ∈ A then ∏ i, diffMass P0 (v i) else 0) -
        (∑ v ∈ Sk, if v ∈ A then ∏ i, diffMass Q0 (v i) else 0)| ≤
        ∑ v ∈ Sk, |∏ i, diffMass P0 (v i) - ∏ i, diffMass Q0 (v i)| := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      by_cases hv : v ∈ A <;> simp [hv]
    have hsub := product_l1_subadd D k (diffMass P0) (diffMass Q0)
      (fun d _ => diffMass_nonneg hP0_nn d) (fun d _ => diffMass_nonneg hQ0_nn d)
      (sum_diffMass hP0_sum) (sum_diffMass hQ0_sum)
    -- Compute ∑ d ∈ D, |diffMass P0 d - diffMass Q0 d| = 4 / 2^m
    have hdiff_eq : ∀ d ∈ D, diffMass P0 d - diffMass Q0 d =
        if d % 2 = 0 then
          (4 / (4 : ℝ) ^ m) * ((-1 : ℝ) ^ ((m + d).toNat / 2) * (Nat.choose m ((m + d).toNat / 2) : ℝ))
        else 0 := by
      intro d hd
      have hdr := Finset.mem_Icc.mp hd
      unfold diffMass
      rw [← Finset.sum_sub_distrib]
      by_cases hdev : d % 2 = 0
      · rw [ite_eq_left hdev]
        have hrew : (∑ x : Fin (m + 1),
            ((∑ y : Fin (m + 1), if (x.val : ℤ) - (y.val : ℤ) = d then P0 x * P0 y else 0) -
             (∑ y : Fin (m + 1), if (x.val : ℤ) - (y.val : ℤ) = d then Q0 x * Q0 y else 0))) =
            (4 / (4 : ℝ) ^ m) * ∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
              if (x : ℤ) - (y : ℤ) = d then
                (-1 : ℝ) ^ x * (Nat.choose m x : ℝ) * (Nat.choose m y : ℝ) else 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun x =>
            (∑ y : Fin (m + 1), if (x : ℤ) - (y.val : ℤ) = d then
              (if x % 2 = 0 then (Nat.choose m x : ℝ) / (2 : ℝ) ^ (m - 1) else 0) * P0 y else 0) -
            (∑ y : Fin (m + 1), if (x : ℤ) - (y.val : ℤ) = d then
              (if x % 2 = 1 then (Nat.choose m x : ℝ) / (2 : ℝ) ^ (m - 1) else 0) * Q0 y else 0)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib,
              Fin.sum_univ_eq_sum_range (fun y =>
                (if (x : ℤ) - (y : ℤ) = d then
                  (if x % 2 = 0 then (Nat.choose m x : ℝ) / (2 : ℝ) ^ (m - 1) else 0) *
                  (if y % 2 = 0 then (Nat.choose m y : ℝ) / (2 : ℝ) ^ (m - 1) else 0) else 0) -
                (if (x : ℤ) - (y : ℤ) = d then
                  (if x % 2 = 1 then (Nat.choose m x : ℝ) / (2 : ℝ) ^ (m - 1) else 0) *
                  (if y % 2 = 1 then (Nat.choose m y : ℝ) / (2 : ℝ) ^ (m - 1) else 0) else 0)),
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : (x : ℤ) - (y : ℤ) = d
          · rw [ite_eq_left hxy, ite_eq_left hxy, ite_eq_left hxy]
            have hpow : (4 : ℝ) / (4 : ℝ) ^ m = (1 / (2 : ℝ) ^ (m - 1)) * (1 / (2 : ℝ) ^ (m - 1)) := by
              have h4 : (4 : ℝ) ^ m = 4 * ((2 : ℝ) ^ (m - 1)) ^ 2 := by
                have h24 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                rw [h24, ← pow_mul, ← pow_mul, ← pow_add]
                congr 1; omega
              rw [h4]
              have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
              field_simp [hne]
            rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
            · have hy0 : y % 2 = 0 := by omega
              have hev : Even x := Nat.even_iff.mpr hx0
              simp only [hx0, hy0, ↓reduceIte, zero_ne_one, zero_mul, sub_zero, hev.neg_one_pow, one_mul]
              rw [hpow]; ring
            · have hy1 : y % 2 = 1 := by omega
              have hodd : Odd x := Nat.odd_iff.mpr hx1
              simp only [hx1, hy1, ↓reduceIte, one_ne_zero, zero_mul, zero_sub, hodd.neg_one_pow]
              rw [hpow]; ring
          · simp [hxy]
        rw [hrew, binom_alt_conv m hmev d]
        have hcond : d % 2 = 0 ∧ -(m : ℤ) ≤ d ∧ d ≤ (m : ℤ) ∧ (m : ℤ) % 2 = 0 := ⟨hdev, hdr.1, hdr.2, by omega⟩
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hdev]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : (x.val : ℤ) - (y.val : ℤ) = d
        · rw [ite_eq_left hxy, ite_eq_left hxy]
          dsimp only [P0, Q0]
          rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1
          · have hy1 : y.val % 2 = 1 := by omega
            simp [hx0, hy1]
          · have hy0 : y.val % 2 = 0 := by omega
            simp [hx1, hy0]
        · simp [hxy]
    have hl1_eq : (∑ d ∈ D, |diffMass P0 d - diffMass Q0 d|) = 4 / (2 : ℝ) ^ m := by
      have h1 : (∑ d ∈ D, |diffMass P0 d - diffMass Q0 d|) =
          ∑ d ∈ D, if d % 2 = 0 then (4 / (4 : ℝ) ^ m) * (Nat.choose m ((m + d).toNat / 2) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hdiff_eq d hd]
        split_ifs
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / (4 : ℝ) ^ m), abs_mul, abs_pow,
              abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        · simp
      rw [h1, ← Finset.sum_filter]
      have hbij : (∑ d ∈ D.filter (fun d => d % 2 = 0),
          (4 / (4 : ℝ) ^ m) * (Nat.choose m ((m + d).toNat / 2) : ℝ)) =
          (4 / (4 : ℝ) ^ m) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => (m + d).toNat / 2) ?_ ?_ ?_ ?_
        · intro d hd
          have hdm := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          rw [Finset.mem_range]; omega
        · intro a ha b hb heq
          have ham := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
          have hbm := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
          have hae := (Finset.mem_filter.mp ha).2
          have hbe := (Finset.mem_filter.mp hb).2
          omega
        · intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          refine ⟨2 * (j : ℤ) - (m : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hsum2 : (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hsum2]
      have h42 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      rw [h42]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    have hk_lo : (2 : ℝ) ^ m / 8 ≤ (k : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ (k : ℝ) * (4 / (2 : ℝ) ^ m) := by
        have h := hA.trans (htv_le.trans hsub)
        rwa [hl1_eq] at h
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1 h2m_pos.le
      have hcancel : (k : ℝ) * (4 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = 4 * (k : ℝ) := by
        field_simp [h2m_pos.ne']
      linarith
    have hexp_le : Real.exp ((1 / 4 : ℝ) * (m : ℝ)) ≤ (2 : ℝ) ^ m / 8 := by
      have h2m3 : (2 : ℝ) ^ (m - 3) = (2 : ℝ) ^ m / 8 := by
        have hp : (2 : ℝ) ^ m = 8 * (2 : ℝ) ^ (m - 3) := by
          conv_lhs => rw [show m = 3 + (m - 3) by omega, pow_add]
          norm_num
        rw [hp]; ring
      rw [← h2m3]
      have hr_le : r ≤ m - 3 := by omega
      have h2r_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (m - 3) := pow_le_pow_right₀ (by norm_num) hr_le
      have hexp_half : Real.exp ((1 / 2 : ℝ)) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h1]
          linarith [Real.exp_one_lt_d9]
        exact le_of_sq_le_sq hsq (by norm_num)
      have hpow : Real.exp ((1 / 4 : ℝ) * (m : ℝ)) ≤ (2 : ℝ) ^ r := by
        have hpow_r := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half r
        rw [← Real.exp_nat_mul] at hpow_r
        have hmcast : (m : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hm2r
        have heq : (1 / 4 : ℝ) * (m : ℝ) = (r : ℝ) * (1 / 2 : ℝ) := by linarith
        rwa [heq]
      exact hpow.trans h2r_le
    exact hexp_le.trans hk_lo

end

end Conjectures.TriangleLogSaving.Mbr16Proof

theorem Conjectures.TriangleLogSaving.Mbr16 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → Even m →
let ok := fun (P : Fin (m+1) → ℝ) (b : ℕ) =>
 (∀ i, 0 ≤ P i ∧ P i = P (Fin.rev i) ∧ (P i ≠ 0 → i.val % 2 = b)) ∧
 (∑ i, P i) = 1 ∧ (∑ i, P i * ((i.val:ℝ)-(m:ℝ)/2)^2) ≤ (m:ℝ)
let sep := fun k : ℕ =>
 let obs := fun (P : Fin (m+1) → ℝ) (A : Set (Fin k → ℤ)) =>
  ∑ x : Fin k → Fin (m+1), ∑ y : Fin k → Fin (m+1),
   if (fun i => ((x i).val:ℤ)-(y i).val) ∈ A then ∏ i, P (x i) * P (y i) else 0
 ∀ P Q, ok P 0 → ok Q 1 → ∃ A, |obs P A-obs Q A| ≥ 1/2
(∃ k, 1 ≤ k ∧ sep k ∧ (k:ℝ) ≤ Real.exp (C*m)) ∧
∀ k, 1 ≤ k → sep k → Real.exp (c*m) ≤ (k:ℝ)) :=
  Conjectures.TriangleLogSaving.Mbr16Proof.mbr16_main

