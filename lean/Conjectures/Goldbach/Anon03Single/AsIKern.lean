import Conjectures.Goldbach.Anon03Single.AsIDefs

open Finset
namespace ASingle.TI

/-- Within one residue class the quotient determines the integer.
The zero quotient costs at most d / R, and positive quotients give a harmonic sum. -/
private lemma residue_sum {X R : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) (p d : ℕ) :
    (∑ q ∈ P.filter (fun q => p % d = q % d), (d : ℝ) / q) ≤ (d : ℝ) / R + Lg X := by
  let w (k : ℕ) : ℝ := if k = 0 then (d : ℝ) / R else 1 / (k : ℝ)
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  calc
    _ ≤ ∑ k ∈ insert 0 (Icc 1 X), w k := by
      refine sum_le_sum_of_injOn (fun q => q / d) ?_ ?_ ?_ ?_
      · intro a ha b hb he
        have hm := (mem_filter.mp (mem_coe.mp ha)).2.symm.trans (mem_filter.mp (mem_coe.mp hb)).2
        change a / d = b / d at he
        calc
          a = a % d + d * (a / d) := (Nat.mod_add_div a d).symm
          _ = b % d + d * (b / d) := by rw [hm, he]
          _ = b := Nat.mod_add_div b d
      · intro k hk
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
        have hqX := (mem_Ioc.mp (hP (mem_filter.mp hq).1)).2
        by_cases hk : q / d = 0
        · exact mem_insert.mpr (.inl hk)
        · exact mem_insert.mpr (.inr (mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero hk, (Nat.div_le_self q d).trans hqX⟩))
      · intro q hq
        have hRq := (mem_Ioc.mp (hP (mem_filter.mp hq).1)).1
        have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_trans hR hRq)
        dsimp only [w]
        split_ifs with hk
        · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hRp (Nat.cast_le.mpr hRq.le)
        · rw [div_le_div_iff₀ hqpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)), one_mul]
          exact_mod_cast Nat.mul_div_le q d
      · intro k _ _
        dsimp only [w]
        split_ifs <;> positivity
    _ = (d : ℝ) / R + ∑ k ∈ Icc 1 X, (1 : ℝ) / k := by
      rw [sum_insert (by simp), show w 0 = (d : ℝ) / R by simp [w]]
      refine congrArg (_ + ·) (sum_congr rfl fun k hk => ?_)
      exact ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1)
    _ ≤ _ := add_le_add le_rfl (ChowlaCore.harmonic_sum_le X hX)

/-- A uniform harmonic bound for the weighted congruence kernel. -/
lemma kern_bound {X R : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R) (P : Finset ℕ) (hP : P ⊆ Ioc R X)
    {r : ℕ} (hr : R < r) :
    (∑ p ∈ P, ∑ q ∈ P, kern r p q / ((p : ℝ) * q)) ≤
      6 * Lg X ^ 2 * (r.divisors.card : ℝ) * (r : ℝ) / (R : ℝ) := by
  have hLg : 1 ≤ Lg X :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hX))
  have hL0 : 0 < Lg X := zero_lt_one.trans_le hLg
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hratio : 1 ≤ (r : ℝ) / R := (one_le_div hRp).mpr (Nat.cast_le.mpr hr.le)
  have hinner (p : ℕ) (d : ℕ) (hd : d ∈ r.divisors) :
      (∑ q ∈ P.filter (fun q => p % d = q % d), (d : ℝ) / q) ≤
        6 * Lg X * ((r : ℝ) / R) := by
    have hdr : (d : ℝ) ≤ r :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.lt_trans hR hr) (Nat.mem_divisors.mp hd).1)
    calc
      _ ≤ (d : ℝ) / R + Lg X := residue_sum hX hR P hP p d
      _ ≤ (r : ℝ) / R + Lg X := by gcongr
      _ ≤ _ := by nlinarith
  have hsum : (∑ p ∈ P, (1 : ℝ) / p) ≤ Lg X := by
    have hsub : P ⊆ Icc 1 X := by
      intro p hp
      have h := mem_Ioc.mp (hP hp)
      exact mem_Icc.mpr ⟨hR.trans h.1.le, h.2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (ChowlaCore.harmonic_sum_le X hX)
  calc
    _ = ∑ p ∈ P, (1 / (p : ℝ)) * ∑ d ∈ r.divisors,
        ∑ q ∈ P.filter (fun q => p % d = q % d), (d : ℝ) / q := by
      refine sum_congr rfl fun p _ => ?_
      simp_rw [kern, sum_filter]
      rw [sum_comm (s := r.divisors), mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) * ∑ _d ∈ r.divisors,
        6 * Lg X * ((r : ℝ) / R) := by
      refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_le_sum (hinner p)
    _ = (∑ p ∈ P, (1 : ℝ) / p) *
        ((r.divisors.card : ℝ) * (6 * Lg X * ((r : ℝ) / R))) := by
      rw [← sum_mul, sum_const, nsmul_eq_mul]
    _ ≤ Lg X * ((r.divisors.card : ℝ) * (6 * Lg X * ((r : ℝ) / R))) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

end ASingle.TI
