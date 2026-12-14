import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
open Finset

theorem Conjectures.Erdos.SmoothTriplesLagDivisorRegroup : (by
  classical
  exact
    ∀ (H D K : ℕ) (b : ℕ → ℝ) (ok : ℕ → Prop),
    (∑ d ∈ Finset.Icc 2 D, if ok d then
      (∑ h ∈ Finset.Ico 1 K, ((K : ℝ)-h) *
        ∑ q ∈ Finset.Icc 1 (H/d-h), b (d*q) * b (d*(q+h))) else 0) =
    ∑ u ∈ Finset.Icc 1 (D*(K-1)), ∑ t ∈ Finset.Icc 1 (H-u),
      (∑ d ∈ (Nat.gcd t u).divisors.filter
        (fun d => 2 ≤ d ∧ d ≤ D ∧ u/d < K ∧ ok d), ((K : ℝ) - (u/d : ℕ))) *
          b t * b (t+u)) := by
  classical
  intro H D K b ok
  rw [← Finset.sum_filter]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun a => ⟨a.1*a.2.1, a.1*a.2.2, a.1⟩)
    (fun z => ⟨z.2.2, z.1/z.2.2, z.2.1/z.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,h,q⟩
    simp only [mem_sigma, mem_filter, mem_Icc, mem_Ico, Nat.mem_divisors]
    rintro ⟨⟨⟨hd,hu⟩,ho⟩,⟨hh,hk⟩,hq,hb⟩
    have dp : 0 < d := by omega
    have pos : 0 < d*q := Nat.mul_pos dp hq
    have hsum : d*q+d*h ≤ H := by
      rw [← Nat.mul_add, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le dp).mp (by omega)
    exact ⟨⟨Nat.mul_pos dp hh, Nat.mul_le_mul hu (by omega)⟩, ⟨pos,by omega⟩,
      ⟨Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _),
        (Nat.gcd_pos_of_pos_left _ pos).ne'⟩,
      hd,hu,by rwa [Nat.mul_div_cancel_left _ dp],ho⟩
  · rintro ⟨u,t,d⟩
    simp only [mem_sigma, mem_filter, mem_Icc, mem_Ico, Nat.mem_divisors]
    rintro ⟨⟨hu,_⟩,⟨ht,hb⟩,⟨hg,_⟩,hd,hd',hk,ho⟩
    have dp : 0 < d := by omega
    have dt := dvd_trans hg (Nat.gcd_dvd_left t u)
    have du := dvd_trans hg (Nat.gcd_dvd_right t u)
    have hsum : t/d+u/d ≤ H/d := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      rw [Nat.add_mul,Nat.div_mul_cancel dt,Nat.div_mul_cancel du]
      omega
    exact ⟨⟨⟨hd,hd'⟩,ho⟩, ⟨Nat.div_pos (Nat.le_of_dvd hu du) dp,hk⟩,
      Nat.div_pos (Nat.le_of_dvd ht dt) dp,by omega⟩
  · rintro ⟨d,h,q⟩
    simp only [mem_sigma,mem_filter,mem_Icc]
    rintro ⟨⟨⟨hd,_⟩,_⟩,_⟩
    simp only [Nat.mul_div_cancel_left _ (show 0 < d by omega)]
  · rintro ⟨u,t,d⟩
    simp only [mem_sigma,mem_filter,Nat.mem_divisors]
    rintro ⟨_,_,⟨hg,_⟩,_⟩
    simp only [Nat.mul_div_cancel' (dvd_trans hg (Nat.gcd_dvd_right t u)),
      Nat.mul_div_cancel' (dvd_trans hg (Nat.gcd_dvd_left t u))]
  · rintro ⟨d,h,q⟩
    simp only [mem_sigma, mem_filter, mem_Icc]
    rintro ⟨⟨⟨hd,_⟩,_⟩,_⟩
    rw [Nat.mul_div_cancel_left _ (show 0 < d by omega), Nat.mul_add, mul_assoc]
