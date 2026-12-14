import Conjectures.Goldbach.Ogp14SecondUnion14.Scales
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.Mertens
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.BrunTitchmarshConstant

open Finset Filter Topology FiniteLevel LixiangAnalyticNumberTheory.SieveMethods
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def band (base low high : ℕ) := (Ioc (base^low) (base^high)).filter Nat.Prime

def massAt (base low high : ℕ) := ∑ ell ∈ band base low high, (1 : ℝ) / ell

theorem band_mass {low high : ℕ} (pos : 0 < low) (lt : low < high) :
    Tendsto (fun base => massAt base low high) atTop (𝓝 (Real.log high - Real.log low)) := by
  have hlog : Tendsto (fun base : ℕ => Real.log ((base^low : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop pos.ne'))
  have zero := tendsto_const_nhds (x := (25 : ℝ)) |>.div_atTop hlog
  apply Metric.tendsto_nhds.mpr
  intro eps he
  filter_upwards [eventually_ge_atTop 3,zero.eventually (gt_mem_nhds he)] with base hb small
  have lo := Nat.le_self_pow pos.ne' base
  have one : 1 < base := by omega
  have diff := ZArith.reciprocal_prime_sum_interval (base^low) (base^high) (hb.trans lo)
    (Nat.pow_lt_pow_right one lt)
  have lb := Real.log_pos (by exact_mod_cast one : (1 : ℝ) < base)
  have eq (power : ℕ) (hp : 0 < power) : Real.log (Real.log ((base^power : ℕ) : ℝ)) =
      Real.log power + Real.log (Real.log base) := by
    rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by positivity) lb.ne']
  rw [eq _ pos,eq _ (pos.trans lt)] at diff
  change 25 / Real.log ((base^low : ℕ) : ℝ) < eps at small
  rw [Real.dist_eq,abs_lt]
  unfold massAt band
  constructor <;> linarith [diff.1,diff.2]

def residues (bound ell : ℕ) := (primesTo bound).filter fun prime => prime ≡ 1 [MOD ell]

set_option maxHeartbeats 500000 in
theorem progression_bound : ∀ᶠ bound : ℕ in atTop, ∀ ell : ℕ, ell.Prime → ell^2 ≤ bound →
    ((residues bound ell).card : ℝ) ≤ 16 * (primesTo bound).card * (1 / (ell : ℝ)) := by
  obtain ⟨threshold,ht,bt⟩ := brun_titchmarsh_two_eventually
  filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (threshold^2))] with bound hb large
  intro ell prime size
  have bp : (4 : ℝ) ≤ bound := by exact_mod_cast hb
  have ep : (2 : ℝ) ≤ ell := by exact_mod_cast prime.two_le
  have be : (ell : ℝ)^2 ≤ bound := by exact_mod_cast size
  have pe : 0 < (ell : ℝ) := by linarith
  have pb : 0 < (bound : ℝ) := by linarith
  have tq : threshold ≤ (bound : ℝ) / ell := by
    rw [le_div_iff₀ pe]
    nlinarith [sq_nonneg (threshold - ell)]
  have ub := bt (a := 1) (x := 0) le_rfl prime.pos tq
  rw [piAP_sub_eq_card_interval _ _ pb.le,zero_add,Nat.floor_natCast,Nat.floor_zero,
    Nat.totient_prime prime,Nat.cast_sub prime.pos,Nat.cast_one] at ub
  have eq : residues bound ell = (Ioc 0 bound).filter fun prime => prime.Prime ∧ prime ≡ 1 [MOD ell] := by
    ext val
    simp only [residues,primesTo,mem_filter,mem_Icc,mem_Ioc]
    exact ⟨fun hh => ⟨⟨hh.1.2.pos,hh.1.1.2⟩,hh.1.2,hh.2⟩,
      fun hh => ⟨⟨⟨hh.2.1.two_le,hh.1.2⟩,hh.2.1⟩,hh.2.2⟩⟩
  rw [eq,primes_count]
  have lb := Real.log_pos (show (1 : ℝ) < bound by linarith)
  have le := Real.log_le_log (by positivity) be
  rw [Real.log_pow] at le
  norm_num at le
  have lp := Real.log_pos (ht.trans_le tq)
  refine ub.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Chebyshev.pi_ge_of_four_le hb) (by norm_num : (0 : ℝ) ≤ 16))
    (by positivity)))
  calc
    _ ≤ 2 * (bound : ℝ) / ((ell / 2 : ℝ) * (Real.log bound / 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
      rw [Real.log_div pb.ne' pe.ne']
      linarith
    _ = 16 * (bound * (1/2 : ℝ) / Real.log bound) * (1 / (ell : ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith [Real.log_two_gt_d9]

def nearTorsion (base depth bound : ℕ) :=
  (band base depth (depth+2)).biUnion (residues bound)

lemma near_limit : Tendsto (fun depth : ℕ => Real.log ((depth+2 : ℕ) : ℝ) - Real.log depth)
    atTop (𝓝 0) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have log := ht.log (by norm_num)
  rw [add_zero,Real.log_one] at log
  refine log.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with depth pos
  change Real.log (1 + 2 / (depth : ℝ)) = _
  rw [← Real.log_div (by positivity) (by positivity)]
  push_cast
  congr 1
  field_simp

theorem near_bound {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ depth : ℕ in atTop, ∀ᶠ bound : ℕ in atTop,
      ((nearTorsion (baseAt depth bound) depth bound).card : ℝ) ≤ eps * (primesTo bound).card := by
  filter_upwards [eventually_ge_atTop 1,near_limit.eventually (gt_mem_nhds
    (show (0 : ℝ) < eps/16 by positivity))] with depth hd hs
  have tiny := (band_mass hd (by omega : depth < depth+2)).eventually (gt_mem_nhds hs)
  filter_upwards [progression_bound,base_window depth,(base_growth depth).eventually tiny,
    (base_growth depth).eventually (eventually_ge_atTop 1)] with bound hbt win mass pos
  let base := baseAt depth bound
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ ell ∈ band base depth (depth+2), 16 * (primesTo bound).card * (1 / (ell : ℝ)) := by
      apply sum_le_sum
      intro ell mem
      obtain ⟨hl,prime⟩ := mem_filter.mp mem
      apply hbt ell prime
      refine (Nat.pow_le_pow_left (mem_Ioc.mp hl).2 2).trans ?_
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right pos (by omega : (depth+2)*2 ≤ 4*depth+3)).trans win.2.1
    _ = (16 * massAt base depth (depth+2)) * (primesTo bound).card := by
      rw [← mul_sum]; unfold massAt; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold base; linarith) (by positivity)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
