import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.SieveBase

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Paid.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Sieve Mine41 Real Residues

def meetZ (z : R) (p : Idl) (a : R) := red p a = red p z
def divides (p : Idl) (a : R) := red p a = 0

theorem safe_meetZ (s : Finset Idl) (z a : R) :
    safe (meetZ z) s a ↔ Avoid s (prin (z-a)) := by
  simp only [safe,meetZ,Avoid,← red_iff_dvd,map_sub,sub_eq_zero]
  exact forall_congr' fun _ => forall_congr' fun _ => not_congr eq_comm

namespace Channel

variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem center_sum (a : Weight R) (z : R) (s : Finset Idl) (t : ℝ) :
    bill (err a (center (meetZ z) freq) (fun _ => 0) (a (fun _ => 1))) 16 ell s t ≤
      ∑ q ∈ (cut ell s t).filter Finset.Nonempty, toll q * |a (Residues.test q z)| := by
  unfold bill
  rw [sum_filter]
  refine sum_le_sum fun q hq => ?_
  by_cases h : q.Nonempty
  · have he : coeff (fun _ : Idl => (0:ℝ)) q = 0 := prod_eq_zero h.choose_spec (by rfl)
    have hm : moment a (center (meetZ z) freq) q = a (Residues.test q z) := by
      refine a.congr fun x => prod_congr rfl fun p _ => ?_
      simp only [center,hit,meetZ,bit]
      by_cases hp : red p x = red p z <;> simp [hp]
    rw [ite_eq_left h,err,he,mul_zero,sub_zero,hm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (abs_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [err,moment,coeff]

theorem paid (h : Channel F D r) (ha : Ready F D L) (hb : B ≤ L) (hB : Sieve.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n) :
    let a := law F D r T L m
    a (fun x => bit (safe (meetZ z) (band B L) x)) ≤
      a (fun _ => 1) * V freq (band B L) * (1027/1000) + exp m * exp n * loss L 1750 := by
  let a := law F D r T L m
  let y := a (fun _ => 1)
  have hy : 0 ≤ y := a.nonneg _ fun _ => zero_le_one
  have hl : 1 ≤ L := by linarith [hB.big]
  have hu := hB.switched (M:=L) (by linarith) Subset.rfl hy le_rfl a (meetZ z)
  let U := (cut ell (band B L) (393/100*L)).filter Finset.Nonempty
  have hsub (s) (hs : s ∈ U) := (mem_cut.mp (mem_filter.mp hs).1).1
  have hh (s) (hs : s ∈ U) : ell (md s) ≤ 393/100*L := by
    rw [md_log ((primes_band B L).sub (hsub s hs))]
    exact (mem_cut.mp (mem_filter.mp hs).1).2
  have he := switched h ha hb hB.bridge hc hz hj ht hm hm' hn hx hsub
    (fun _ hs => (mem_filter.mp hs).2) hh
  have hc' := (center_sum a z (band B L) (393/100*L)).trans he
  have hv := switched_dim.regular hB.low L
  have hc₁ := (cap_center (a:=a) (m:=meetZ z) (y:=y) (t:=393/100*L) hv (weights_nn B L)).trans
    (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hc₂ := hc₁.trans (hB.pay switched_dim hl (by positivity) 1750)
  rw [Control,screened] at hu
  change a _ ≤ y * _ * _ + _
  linarith
end Channel

end Disc47
