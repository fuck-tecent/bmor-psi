import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Factor

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Supports.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Residues Real

def Avoid (s : Finset Idl) (I : Idl) := ∀ p ∈ s, ¬ p ∣ I

variable {s : Finset Idl} {I J : Idl} {a : R}

theorem Avoid.mul (hs : Primes s) (hi : Avoid s I) (hj : Avoid s J) : Avoid s (I*J) :=
  fun p hp he => ((hs p hp).dvd_or_dvd he).elim (hi p hp) (hj p hp)

theorem Avoid.good (hi : Avoid s (prin a)) : Good s a :=
  fun p hp he => hi p hp ((red_iff_dvd _ _).mp he)

theorem Avoid.of_dvd (hi : Avoid s I) (h : J ∣ I) : Avoid s J :=
  fun p hp hd => hi p hp (hd.trans h)

theorem Avoid.of_small (hi : I ≠ 0) (h : ∀ p ∈ s, ell I < ell p) : Avoid s I :=
  fun p hp hd => (h p hp).not_ge (ell_mono hd hi)

theorem good_avoid (h : Good s a) : Avoid s (prin a) :=
  fun p hp hd => h p hp ((red_iff_dvd _ _).mpr hd)

theorem avoid_of_rough {B L : ℝ} (hi : Rough L I) : Avoid (band B L) I :=
  fun p hp hd => (hi.2 p (mem_band.mp hp).1 hd).not_ge (mem_band.mp hp).2.2

theorem primes_band (B L : ℝ) : Primes (band B L) := fun _ h => (mem_band.mp h).1

structure Grouped (s P : Finset Idl) (m : ℝ) : Prop where
  nz : ∀ p ∈ P, p ≠ 0
  avoid : ∀ p ∈ P, Avoid s p
  size : ∀ p ∈ P, mass p ≤ (exp m)^2

namespace Grouped
variable {P Q : Finset Idl} {m D : ℝ}

theorem sub (h : Grouped s P m) (he : Q ⊆ P) : Grouped s Q m :=
  ⟨fun p hp => h.nz p (he hp),fun p hp => h.avoid p (he hp),fun p hp => h.size p (he hp)⟩

theorem count (h : Grouped s P m) (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) :
    (P.card:ℝ) ≤ D * (exp m)^2 := by
  refine le_trans ?_ (hb _ (sq_nonneg _))
  exact Nat.cast_le.mpr (card_le_card (fun p hp =>
      (mem_ball (sq_nonneg _)).mpr ⟨h.nz p hp,h.size p hp⟩))

end Grouped

namespace Bridge

variable {C : Cl} (E : Bridge C) {P T : Finset Idl} {H F : Idl}
    {x y L D : ℝ} {p : Idl} {w : Idl → ℝ} {r : R}

theorem left_good (hs : Primes s) (hc : Good s E.c) (hp : Grouped s P x) :
    ∀ p ∈ E.usable P, Good s (E.left p) := by
  intro p h
  have hd : E.I ∣ prin E.c := ⟨_,E.relation.symm⟩
  have hm := Avoid.mul hs (hp.avoid p (mem_filter.mp h).1) ((good_avoid hc).of_dvd hd)
  rw [← E.left_eq (mem_filter.mp h).2] at hm
  exact hm.good

theorem right_good (hs : Primes s) (hc : Good s E.c) (hf : Avoid s F) (hj : Grouped s T y) :
    ∀ j ∈ T, ∀ a ∈ E.right F j, Good s a := by
  intro j h a ha
  have hd : E.D ∣ prin E.c := ⟨_,by rw [← E.relation,mul_comm]⟩
  have hm := Avoid.mul hs (Avoid.mul hs hf (hj.avoid _ h)) ((good_avoid hc).of_dvd hd)
  rw [← mem_gens.mp ha] at hm
  exact hm.good

theorem left_short (u : O ⧸ E.modH H) (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : 2*mass E.I ≤ (2*D)^2)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L)
    (hx : 0 ≤ x) (hp : Grouped s P x) (hw : ∀ i ∈ P, 0 ≤ w i ∧ w i ≤ 10*L) :
    Short (E.A P H u) w E.left (exp x) (width L) := by
  have hs : E.A P H u ⊆ E.usable P := filter_subset _ _
  have ht : E.A P H u ⊆ P := hs.trans (filter_subset _ _)
  apply Short.of_pointwise (C:=2*D) (h:=10*L) (by linarith) (one_le_exp hx) (by linarith) hu
  · refine ((hp.sub ht).count hb).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · exact fun i h => hw i (ht h)
  · intro i h
    apply coords_bound _ (mul_nonneg (by linarith) (exp_pos _).le)
    rw [E.left_eq (mem_filter.mp (hs h)).2, mass_mul, mul_pow, mul_comm (mass i),← mul_assoc]
    exact mul_le_mul hi (hp.size i (ht h)) (mass_pos (hp.nz i (ht h))).le (sq_nonneg _)
  · exact (E.left_inj P).mono hs

theorem right_short (u : O ⧸ E.modH H) (r : R) (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : 2*(mass F * mass E.D) ≤ (2*D)^2) (hF : F ≠ 0)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L)
    (hy : 0 ≤ y) (hj : Grouped s T y) :
    Short (E.B F T H r u) (fun _ => 1) snd (exp y) (width L) := by
  have hs : E.B F T H r u ⊆ T.sigma (E.right F) := filter_subset _ _
  apply Short.of_pointwise (C:=2*D) (h:=10*L) (by linarith) (one_le_exp hy) (by linarith) hu
  · have he : (E.B F T H r u).card ≤ T.card * 2 := by
      refine (card_le_card hs).trans ?_
      rw [card_sigma]
      simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=T)
        (fun j _ => show (E.right F j).card ≤ 2 from gens_card _)
    refine (Nat.cast_le (α:=ℝ)).mpr he |>.trans ?_
    push_cast
    linarith [hj.count hb]
  · exact fun _ _ => ⟨zero_le_one, by linarith⟩
  · intro i h
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp (hs h)
    apply coords_bound _ (mul_nonneg (by linarith) (exp_pos _).le)
    rw [snd,mem_gens.mp h₂, mass_mul, mass_mul, mul_pow, mul_right_comm (mass F),← mul_assoc]
    exact mul_le_mul hi (hj.size i.1 h₁) (mass_pos (hj.nz _ h₁)).le (sq_nonneg _)
  · exact (E.right_inj hF T).mono hs

end Bridge
end Disc47
