import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Weight

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


lemma card_pf {N : ℕ} (hn : 0 < N) : (N.primeFactors.card : ℝ) ≤ 2 * log N := by
  have hb : 2^N.primeFactors.card ≤ N := by
    refine LE.le.trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p h => (Nat.mem_primeFactors.mp h).1.two_le)
  have h : (2:ℝ)^N.primeFactors.card ≤ (N:ℝ) := by exact_mod_cast hb
  have hi := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left (show 1/2 ≤ log (2:ℝ) by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) N.primeFactors.card)]

def badSet (N : ℕ) (L : ℝ) :=
  (N.primeFactors ×ˢ range (⌊2050*L⌋₊ + 1)).image (fun x => x.1^x.2)

lemma pow_log {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k:ℝ) ≤ 2*log (↑(p^k):ℝ) := by
  rw [Nat.cast_pow,Real.log_pow]
  have hi := Real.log_le_log (by norm_num : 0 < (2:ℝ)) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
  linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ log (p:ℝ) by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) k)]

lemma badSet_mem (hn : 0 < N) {L : ℝ} (hL : 0 < L) {n : ℕ}
    (h : tw m w L n ≠ 0) (hc : ¬ n.Coprime N) : n ∈ badSet N L := by
  have h1 : IsPrimePow n := by
    by_contra hh
    exact h (by rw [tw,vonMangoldt_eq_zero_iff.mpr hh,zero_mul])
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp h1
  have hd : p ∣ N := by
    by_contra hh
    exact hc ((hp.coprime_iff_not_dvd.mpr hh).pow_left _)
  have ht := tw_log hL h
  refine mem_image.mpr ⟨(p,k),mem_product.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,hd,hn.ne'⟩,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))⟩,rfl⟩
  change (k:ℝ) ≤ 2050*L
  linarith only [pow_log hp k,ht]

set_option maxRecDepth 4096 in
lemma Stage.bad_card (s : Stage w N m H T) : ((badSet N (H^200)).card:ℝ) ≤ H^401 := by
  have hp := s.pos
  have hc := card_pf s.np
  rw [s.logN] at hc
  have hL : 1 ≤ H^200 := le_trans (by norm_num) s.logP
  have hr : ((range (⌊2050*H^200⌋₊+1)).card:ℝ) ≤ 2051*H^200 := by
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ 2050*H^200)]
  unfold badSet
  refine LE.le.trans (Nat.cast_le.mpr card_image_le) ?_
  rw [card_product,Nat.cast_mul]
  refine (mul_le_mul hc hr (by positivity) (by positivity)).trans ?_
  rw [show 2*H^200*(2051*H^200) = H^400*4102 by ring]
  exact (mul_le_mul_of_nonneg_left (le_trans (by norm_num) s.huge)
    (by positivity)).trans_eq (pow_succ H 400).symm

end SmoothCOne
