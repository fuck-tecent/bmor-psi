import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Cancellation

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Low.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues

def Below (B : ℝ) (I : Idl) := ∀ p : Idl, Prime p → p ∣ I → ell p ≤ B

variable {I J F D : Idl} {r z : R} {B L m y : ℝ} {s : Finset Idl}

theorem Below.sub (hi : Below B I) (h : J ∣ I) : Below B J :=
  fun p hp hd => hi p hp (hd.trans h)

theorem Below.absent (hi : Below B I) (h : s ⊆ band B L) : Avoid s I :=
  fun p hp hd => (mem_band.mp (h hp)).2.1.not_ge (hi p (mem_band.mp (h hp)).1 hd)

theorem Below.coprime (hi : Below B I) (hj : Rough L J) (hl : B ≤ L) : IsCoprime J I :=
  coprime_test hj.1 fun p hp h₁ h₂ => (hj.2 p hp h₁).not_ge ((hi p hp h₂).trans hl)

theorem avoid_coprime (hi : I ≠ 0) (hs : Primes s) (hh : Avoid s I) :
    IsCoprime I (md s) :=
  coprime_test hi fun p hp hd he => hh p ((hs.mem hp).mp he) hd

theorem band_rough {p : Idl} (hp : p ∈ band L m) : Rough L p := by
  obtain ⟨hq,h,_⟩ := mem_band.mp hp
  refine ⟨hq.ne_zero,fun q ht hd => ?_⟩
  rwa [associated_iff_eq.mp ((ht.dvd_prime_iff_associated hq).mp hd)]

namespace Channel

def LowReady (D : Idl) (L : ℝ) :=
  1000 ≤ L ∧ mass D ≤ L ∧ Accurate L 4000000 1000001 ∧
    ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ L*t

theorem low_ready (D : Idl) : ∀ᶠ L in atTop, LowReady D L := by
  obtain ⟨C,hc,hh⟩ := ball_count
  filter_upwards [eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (mass D),
    accurate 4000000 (by norm_num : (0:ℝ) ≤ 1000001),eventually_ge_atTop C] with L h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,fun t ht => (hh t ht).trans (mul_le_mul_of_nonneg_right h₄ ht)⟩

theorem tiny (h : Channel F D r) (ha : LowReady D L) (hb : B ≤ L)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : Rough L J) (hm : L ≤ m) (hs : s ⊆ band B L) (hn : s.Nonempty)
    (ht : ell (md s) ≤ threshold L) :
    |centre F D r z J L m s| ≤ exp (threshold L) * (exp m * loss L 4000000) := by
  have hp := (primes_band B L).sub hs
  have hq := (ell_le hp.nz).mp ht
  have h₁ : Avoid s J := fun q hq => avoid_of_rough hj q (hs hq)
  have h₂ : IsCoprime J (D * md s) :=
    ((hc.sub (dvd_mul_left D F)).coprime hj hb).mul_right (avoid_coprime hj.1 hp h₁)
  have h₃ : mass (D*md s) ≤ exp (1000001 * log L) := by
    have hL : 0 < L := by linarith [ha.1]
    rw [mass_mul]
    refine (mul_le_mul ha.2.1 hq (mass_pos hp.nz).le hL.le).trans_eq ?_
    conv_lhs => lhs; rw [← exp_log hL]
    rw [← exp_add,threshold]
    congr 1;ring
  have h₄ : ∀ p ∈ band L m, Avoid s p :=
    fun p he q hq => avoid_of_rough (band_rough he) q (hs hq)
  exact (cancellation h hp hn (avoid_coprime h.full hp (hc.absent hs))
    ((hc.sub (dvd_mul_right ..)).absent hs) h₂ hj.1 h₁ h₄ (hz.sub hs) ha.2.2.1 h₃ hm).trans
    (mul_le_mul_of_nonneg_right hq (mul_nonneg (exp_pos _).le (loss_pos _ _).le))

theorem decomposed (F D : Idl) (r z : R) (T : Finset Idl) (L m : ℝ) (s : Finset Idl) :
    pairs (F*D) r F (band L m) T ell (Residues.test s z) =
      ∑ j ∈ T, centre F D r z j L m s := by
  simp only [pairs,centre,Finset.mul_sum]
  rw [sum_comm]

end Channel
end Disc47
