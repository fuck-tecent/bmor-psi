import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.HighPairs

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.AllClasses.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues

namespace Bridge

def Enough (F : Idl) (L : ℝ) : Prop :=
  ∀ C : Cl, ∃ D : ℝ, 1 ≤ D ∧ (∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) ∧
    2*mass (bridge C).I ≤ (2*D)^2 ∧ 2*(mass F * mass (bridge C).D) ≤ (2*D)^2 ∧
    8*(2*D)^2*(10*L)^2 ≤ width L ∧ D ≤ width L

theorem enough (F : Idl) : ∀ᶠ L in atTop, Enough F L := by
  unfold Enough
  apply eventually_all.mpr
  intro C
  obtain ⟨D,hD,hb,hi,ht⟩ := (bridge C).constants F
  filter_upwards [room hD] with L h
  exact ⟨D,hD,hb,hi,ht,h.2⟩

def mult (H : Idl) := ∑ C : Cl, mass ((bridge C).modH H)

def Base (B : ℝ) := 100000 ≤ B ∧ ∀ C : Cl, ell (prin (bridge C).c) ≤ B

theorem base : ∀ᶠ B : ℝ in atTop, Base B := by
  unfold Base
  exact (eventually_ge_atTop _).and (eventually_all.mpr fun C => eventually_ge_atTop _)

theorem Base.good {B : ℝ} (h : Base B) (L : ℝ) (C : Cl) : Good (band B L) (bridge C).c :=
  (Avoid.of_small (prin_nz (bridge C).ne)
    (fun _ hp => (h.2 C).trans_lt (mem_band.mp hp).2.1)).good

end Bridge

variable {P J : Finset Idl} {F H : Idl} {z r : R}
    {B L x y : ℝ} {U : Finset (Finset Idl)} {w : Idl → ℝ}

theorem class_split (H : Idl) (r : R) (F : Idl) (P J : Finset Idl)
    (w : Idl → ℝ) (f : R → ℝ) :
    pairs H r F P J w f =
      ∑ C : Cl, pairs H r F P (J.filter fun j => cl (F*j) = C) w f := by
  unfold pairs
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  exact congrArg (w p * ·) (sum_fiberwise_of_maps_to
    (fun j _ => mem_univ (cl (F*j))) _).symm

def HReady (F H : Idl) (L : ℝ) := 1000 ≤ L ∧ Bridge.Enough F L ∧ Bridge.mult H ≤ L

theorem hready (F H : Idl) : ∀ᶠ L in atTop, HReady F H L :=
  (eventually_ge_atTop _).and ((Bridge.enough F).and (eventually_ge_atTop _))

theorem high_all (h : HReady F H L) (hB : Bridge.Base B) (hH : H ≠ 0) (hF : F ≠ 0)
    (hf : Avoid (band B L) F) (hz : Good (band B L) z)
    (hh : High U L) (he : ∀ t ∈ U, t ⊆ band B L) (r : R)
    (hp : Grouped (band B L) P x) (hj : Grouped (band B L) J y)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 10*L)
    (hx : L/3 ≤ x) (hy : L/3 ≤ y) (hm : 395/100*L ≤ x+y) :
    (∑ t ∈ U, toll t * |pairs H r F P J w (Residues.test t z)|) ≤
      (exp x)^2 * (exp y)^2 * loss L 1799 := by
  let f (t : Finset Idl) (C : Cl) :=
    pairs H r F P (J.filter fun j => cl (F*j) = C) w (Residues.test t z)
  have h₁ (C : Cl) (_ : C ∈ univ) : (∑ t ∈ U, toll t * |f t C|) ≤
      mass ((bridge C).modH H) * (exp x^2 * exp y^2 * loss L 1800) := by
    obtain ⟨D,hd,hb,hi,ht,hu,hd'⟩ := h.2.1 C
    exact (bridge C).class_sum r hH hF (primes_band B L) (hB.good L C) hf hz
      hh he hp (hj.sub (filter_subset _ _)) (fun _ he => (mem_filter.mp he).2)
      hw hx hy hm hd h.1 hb hi ht hu hd'
  simp_rw [class_split H r F P J w]
  refine (sum_triangle U univ toll f (fun t _ => toll_nonneg t)).trans ((sum_le_sum h₁).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right h.2.2 (by have := loss_pos L 1800; positivity)).trans_eq ?_
  rw [mul_comm L,mul_assoc _ (loss L 1800),loss_rule L 1799 (by linarith [h.1])]

end Disc47
