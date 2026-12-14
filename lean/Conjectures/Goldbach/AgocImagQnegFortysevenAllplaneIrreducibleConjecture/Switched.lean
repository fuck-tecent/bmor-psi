import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.LowPairs

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Switched.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues

namespace Channel

def Ready (F D : Idl) (L : ℝ) : Prop :=
  HReady F (F*D) L ∧ LowReady D L

theorem ready (F D : Idl) : ∀ᶠ L in atTop, Ready F D L :=
  (hready _ _).and (low_ready _)

variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem upper (h : Channel F D r) (ha : Ready F D L) (_hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n)
    (hs : ∀ s ∈ U, s ⊆ band B L) (hh : High U L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1799 := by
  have hL := ha.1.1
  have gp : Grouped (band B L) (band L m) (m/2) := by
    refine ⟨fun _ hp => (band_rough hp).1,fun _ hp => avoid_of_rough (band_rough hp),?_⟩
    intro p hp
    rw [sq,← exp_add,add_halves]
    exact (ell_le (band_rough hp).1).mp (mem_band.mp hp).2.2
  have gj : Grouped (band B L) T (n/2) := by
    refine ⟨fun _ h => (hj _ h).1,fun _ h => avoid_of_rough (hj _ h),?_⟩
    intro j h
    rw [sq,← exp_add,add_halves]
    exact ht j h
  have hw (p) (hp : p ∈ band L m) : 0 ≤ ell p ∧ ell p ≤ 10*L :=
    ⟨ell_nonneg (band_rough hp).1, (mem_band.mp hp).2.2.trans hm'⟩
  have hf := (hc.sub (dvd_mul_right F D)).absent (Subset.rfl : band B L ⊆ band B L)
  have hh' := high_all ha.1 hB h.full h.fixed hf hz hh hs r gp gj hw
    (by linarith) (by linarith) (by linarith)
  rwa [sq,sq,← exp_add,← exp_add (n/2),add_halves,add_halves] at hh'

theorem switched (h : Channel F D r) (ha : Ready F D L) (hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n)
    (hs : ∀ s ∈ U, s ⊆ band B L)
    (he : ∀ s ∈ U, s.Nonempty)
    (htop : ∀ s ∈ U, ell (md s) ≤ 393/100*L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1798 := by
  let small (s : Finset Idl) := ell (md s) ≤ threshold L
  have hsub := filter_subset small U
  have hsub' := filter_subset (fun s => ¬ small s) U
  have lo := low_all h ha.2 hb hB hc hz hj ht hm (fun s e => hs s (hsub e))
    (fun s e => he s (hsub e)) (fun s e => (mem_filter.mp e).2)
  have hh : High (U.filter fun s => ¬ small s) L :=
    ⟨fun s e => (primes_band B L).sub (hs s (hsub' e)),
      fun s e => (lt_of_not_ge (mem_filter.mp e).2).le,
      fun s e => htop s (hsub' e),
      fun s e p hp => hB.1.trans (mem_band.mp (hs s (hsub' e) hp)).2.1.le⟩
  have hi := upper h ha hb hB hc hz hj ht hm hm' hn hx (fun s e => hs s (hsub' e)) hh
  rw [← sum_filter_add_sum_filter_not U small]
  exact (add_le_add lo hi).trans (loss_pair (by linarith [ha.1.1]) (by positivity) 1798)

def law (F D : Idl) (r : R) (T : Finset Idl) (L m : ℝ) : Weight R where
  val := {
    toFun := pairs (F*D) r F (band L m) T ell
    map_add' := by
      intro f g
      have eq (p : Prop) [Decidable p] (a b : ℝ) :
          (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
        split <;> simp
      simp only [pairs,inClass,Pi.add_apply,eq,sum_add_distrib,mul_add]
    map_smul' := by
      intro c f
      simp only [pairs,inClass,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← mul_ite_zero,
        ← Finset.mul_sum]
      rw [Finset.mul_sum _ _ c]
      exact sum_congr rfl fun _ _ => mul_left_comm .. }
  pos := by
    intro f hf
    exact sum_nonneg fun p hp => mul_nonneg (ell_nonneg (band_rough hp).1)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact hf _;exact le_rfl)

end Channel
end Disc47
