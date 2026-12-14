import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Point
import Conjectures.Goldbach.Anon03Single.AsAtypicalPools

open private ASingle.Atypical.card_subsets_lt ASingle.Atypical.pool_count from Conjectures.Goldbach.Anon03Single.AsAtypicalPools
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


open ChowlaPoolTypeI ASingle ASingle.Atypical

lemma mass_union (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  have hs : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter
  rw [← hs]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => by positivity)

lemma mass_biUnion (J : Finset ℕ) (F : ℕ → Finset ℕ) {B : ℝ}
    (h : ∀ j, mass (F j) ≤ B) : mass (J.biUnion F) ≤ J.card * B := by
  induction J using Finset.induction_on with
  | empty => simp [mass]
  | @insert j J hj ih =>
    rw [biUnion_insert,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (mass_union _ _).trans (add_le_add (h j) ih)

lemma shell_mass {C w : ℝ} (hm : Mertens C) (hw : 1 ≤ w) :
    mass (primes (Real.exp (2*w)) \ primes (Real.exp w)) ≤ 1+2*C := by
  have h2 : 2 ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have h3 := Real.exp_le_exp.mpr (by linarith : w ≤ 2*w)
  have hs := (abs_le.mp (hm _ h2)).1
  have ht := (abs_le.mp (hm _ (h2.trans h3))).2
  rw [Real.log_exp] at hs
  rw [Real.log_exp,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (zero_lt_one.trans_le hw).ne'] at ht
  have he : mass (primes (Real.exp (2*w)) \ primes (Real.exp w)) + mass (primes (Real.exp w)) =
      mass (primes (Real.exp (2*w))) := sum_sdiff (primes_mono h3)
  linarith only [he,ht,hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma pool_mass {C e : ℝ} {H : ℕ} (hm : Mertens C) (he : 0 < e)
    (hl : 1 ≤ Real.log H) (j : ℕ) : mass (poolH e H j) ≤ 1+2*C := by
  have hw : 1 ≤ poolBound e H j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      (Real.one_le_rpow hl (by positivity))
  apply le_trans _ (shell_mass hm hw)
  apply mass_mono
  intro p hp
  obtain ⟨hr,hp,_⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
  exact mem_sdiff.mpr ⟨ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hp,hb⟩,
    fun h => ha.not_ge (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp h).2⟩

def sets (e : ℝ) (H k : ℕ) := (options e H k).image fun J => J.biUnion (poolH e H)
def allowance (C : ℝ) (k : ℕ) : ℝ := (3*k:ℕ) * (1+2*C)
def choices (k : ℕ) : ℝ := (3*k:ℕ) * (2:ℝ)^(3*k)

lemma sets_mass {C e : ℝ} {H k : ℕ} (hc : 1 ≤ C) (hm : Mertens C) (he : 0 < e)
    (hl : 1 ≤ Real.log H) {S : Finset ℕ} (hs : S ∈ sets e H k) :
    mass S ≤ allowance C k := by
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hs
  exact (mass_biUnion J _ (pool_mass hm he hl)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp hj).2.le) (by linarith))

lemma sets_card {e L : ℝ} {H : ℕ} (he : 0 < e) (he1 : e < 1) (hl : 1 ≤ L) (hl' : L ≤ Real.log H)
    (hu : Real.log H ≤ 2*L) (k : ℕ) :
    ((sets e H k).card:ℝ) ≤ choices k * (1+Real.log L)^(3*k) := by
  have hh := (ASingle.Atypical.pool_count he he1 (hl.trans hl')).1
  have hb := Real.log_le_log (zero_lt_one.trans_le (hl.trans hl')) hu
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (zero_lt_one.trans_le hl).ne'] at hb
  have hj : ((poolB e H:ℝ)+1) ≤ 2*(1+Real.log L) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),Real.log_nonneg hl]
  have h : (sets e H k).card ≤ 3*k * (poolB e H + 1)^(3*k) :=
    card_image_le.trans (ASingle.Atypical.card_subsets_lt _ _)
  refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,choices,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj _) (by positivity)
end Ogp.Amp
