import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Conjectures.Goldbach.AlpogeWangRamanujanReciprocalTotientHarmonic (skayla).
namespace SpBWA
namespace TotientHarmonic

open Finset

private noncomputable def w (p : ℕ) : ℝ := (((p-1 : ℕ) : ℝ))⁻¹

private theorem w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  positivity

private theorem w_eq {p : ℕ} (hp : 1 ≤ p) : w p = ((p : ℝ)-1)⁻¹ := by
  unfold w
  rw [Nat.cast_sub hp,Nat.cast_one]

private theorem reciprocal_product {n : ℕ} (hn : 0 < n) :
    ((n.totient : ℝ))⁻¹ = (n : ℝ)⁻¹ * ∏ p ∈ n.primeFactors, (1+w p) := by
  have h : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors n)
    simpa only [map_mul,map_prod,map_sub,map_inv₀,map_one,map_natCast] using hq
  rw [h, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp' : (p : ℝ)-1 ≠ 0 := by linarith
  have hp'' : (1 : ℝ)-(p : ℝ)⁻¹ ≠ 0 := by
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).ne'
  rw [w_eq (Nat.prime_of_mem_primeFactors hp).one_lt.le]
  field_simp
  <;> ring

private theorem harmonic_bound (R : ℕ) :
    (∑ n ∈ Icc 1 R, (n : ℝ)⁻¹) ≤ 1 + Real.log (R : ℝ) := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log R

private theorem multiples_bound (R d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Icc 1 R).filter (fun n => d ∣ n), (n : ℝ)⁻¹) ≤
      (d : ℝ)⁻¹ * (1+Real.log (R : ℝ)) := by
  have hIm : (Icc 1 R).filter (fun n => d ∣ n) =
      (((Icc 1 R).filter (fun k => d*k ≤ R)).image (fun k => d*k)) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn',⟨k,rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn'
      have hk : 1 ≤ k := by
        by_contra! h
        interval_cases k
        simp at h₁
      have hdk : k ≤ d*k := by simpa using Nat.mul_le_mul_right k hd
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hdk.trans h₂⟩,h₂⟩,rfl⟩
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      obtain ⟨hk',hR⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by have := (mem_Icc.mp hk').1; omega)),hR⟩,
        dvd_mul_right _ _⟩
  rw [hIm, Finset.sum_image]
  · simp only [Nat.cast_mul,mul_inv]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (harmonic_bound R)
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd hab

private theorem telescope (R : ℕ) (hR : 1 ≤ R) :
    (∑ p ∈ Icc 2 R, (((p : ℝ)-1)⁻¹-(p : ℝ)⁻¹)) = 1-(R : ℝ)⁻¹ := by
  induction R with
  | zero => omega
  | succ R ih =>
    by_cases h : R = 0
    · subst R
      norm_num [show (Icc 2 1 : Finset ℕ) = ∅ by decide]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      push_cast
      ring_nf

private theorem euler_bound (R : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ R)
    (hR : 1 ≤ R) :
    (∏ p ∈ P, (1 + w p * (p : ℝ)⁻¹)) ≤ Real.exp 1 := by
  have hsub : P ⊆ Icc 2 R := fun p hp => mem_Icc.mpr ⟨(hP p hp).1.two_le,(hP p hp).2⟩
  have hsum : (∑ p ∈ P, w p * (p : ℝ)⁻¹) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ Icc 2 R, w p*(p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => mul_nonneg (w_nonneg p) (by positivity))
      _ = ∑ p ∈ Icc 2 R, (((p : ℝ)-1)⁻¹-(p : ℝ)⁻¹) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
        rw [w_eq (by have := (mem_Icc.mp hp).1; omega)]
        field_simp
        <;> ring
      _ ≤ 1 := by rw [telescope R hR]; exact sub_le_self _ (by positivity)
  exact (Real.prod_one_add_le_exp_sum P (f := fun p => w p * (p : ℝ)⁻¹)
    (fun p => mul_nonneg (w_nonneg p) (by positivity))).trans
    (Real.exp_le_exp.mpr hsum)

private theorem main (R : ℕ) (hR : 0 < R) :
    (∑ n ∈ Icc 1 R, (n.totient : ℝ)⁻¹) ≤ Real.exp 1*(1+Real.log (R : ℝ)) := by
  classical
  let P := (Icc 2 R).filter Nat.Prime
  let I := Icc 1 R
  let A (S : Finset ℕ) := ∏ p ∈ S, w p
  let d (S : Finset ℕ) := ∏ p ∈ S, p
  have hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ R :=
    fun p hp => ⟨(mem_filter.mp hp).2,(mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hS (n : ℕ) (hn : n ∈ I) : n.primeFactors ⊆ P := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hpr.two_le,(Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega)
        (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp hn).2⟩,hpr⟩
  have hIdentity (n : ℕ) (hn : n ∈ I) : (n.totient : ℝ)⁻¹ =
      ∑ S ∈ P.powerset, A S * (if d S ∣ n then (n : ℝ)⁻¹ else 0) := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    rw [reciprocal_product hn0, Finset.prod_one_add, Finset.mul_sum]
    have he : (n.primeFactors.powerset) = (P.powerset).filter (fun S => d S ∣ n) := by
      ext S
      simp only [mem_powerset,mem_filter]
      constructor
      · intro h
        exact ⟨h.trans (hS n hn),
          (Finset.prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd n)⟩
      · rintro ⟨h,hD⟩ p hp
        exact Nat.mem_primeFactors.mpr ⟨(hP p (h hp)).1,
          (Finset.dvd_prod_of_mem id hp).trans hD,hn0.ne'⟩
    rw [he,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hSp
    split_ifs <;> simp [A,mul_comm]
  calc
    _ = ∑ n ∈ I, ∑ S ∈ P.powerset, A S * (if d S ∣ n then (n : ℝ)⁻¹ else 0) :=
      Finset.sum_congr rfl hIdentity
    _ = ∑ S ∈ P.powerset, A S * ∑ n ∈ I.filter (fun n => d S ∣ n), (n : ℝ)⁻¹ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    _ ≤ ∑ S ∈ P.powerset, A S * ((d S : ℝ)⁻¹*(1+Real.log (R : ℝ))) := by
      apply Finset.sum_le_sum
      intro S hSp
      have hd : 0 < d S := Finset.prod_pos fun p hp => (hP p (mem_powerset.mp hSp hp)).1.pos
      exact mul_le_mul_of_nonneg_left (multiples_bound R (d S) hd)
        (Finset.prod_nonneg (fun p _ => w_nonneg p))
    _ = (∏ p ∈ P, (1+w p*(p : ℝ)⁻¹))*(1+Real.log (R : ℝ)) := by
      rw [Finset.prod_one_add, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hSp
      rw [← mul_assoc]
      congr 1
      unfold A d
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right (euler_bound R P hP (by omega)) (by
      have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith [Real.log_nonneg h])

end TotientHarmonic


theorem harmonicBound : (by
  classical
  exact
    ∀ (R : ℕ), 0 < R →
      (∑ r ∈ Finset.Icc 1 R, (1 : ℝ)/(r.totient : ℝ)) ≤
        Real.exp 1 * (1+Real.log (R : ℝ))) := by
  intro R hR
  simpa only [one_div] using TotientHarmonic.main R hR

end SpBWA
