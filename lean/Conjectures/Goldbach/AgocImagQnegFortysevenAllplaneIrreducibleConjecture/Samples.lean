import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Pattern

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Samples.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


open Sieve

def strip (D : Finset R) (H : Idl) (r : R) (B L : ℝ) (m : Idl → R → Prop) :=
  (zone D H (red H r)).filter (safe m (band B L))

def solo (H : Idl) (r : R) (B L : ℝ) := strip (disk (radius L)) H r B L divides
def duo (H : Idl) (r z : R) (B L : ℝ) := strip (disk (outer L)) H r B L (mark z)

def mainTerm (H : Idl) (B L : ℝ) :=
  expectation (disk (middle L)) H * V invN (band B L)

def jointTerm (H : Idl) (B L : ℝ) := mainTerm H B L * V freq (band B L)

theorem joint_eq (H : Idl) (B L : ℝ) :
    jointTerm H B L = expectation (disk (middle L)) H * factor B L := by
  rw [jointTerm,mainTerm,mul_assoc,v_ident _ (primes_band B L),factor]

theorem main_pos (hi : H ≠ 0) (hb : 2 ≤ B) (L : ℝ) : 0 < mainTerm H B L :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨_,zero_disk _⟩)) (invN_pos hi))
    (half_dim.regular hb L).V_pos

theorem joint_pos (hi : H ≠ 0) (hb : 2 ≤ B) (L : ℝ) : 0 < jointTerm H B L :=
  mul_pos (main_pos hi hb L) (switched_dim.regular hb L).V_pos

theorem mem_solo : a ∈ solo H r B L ↔
    a ∈ disk (radius L) ∧ red H a = red H r ∧ Avoid (band B L) (prin a) := by
  simp only [solo,strip,mem_filter,zone,safe,divides,Avoid,red_iff_dvd,and_assoc]

theorem safe_mark (z a : R) (s : Finset Idl) :
    safe (mark z) s a ↔ Avoid s (prin a) ∧ Avoid s (prin (z-a)) := by
  simp only [safe,Avoid,mark_iff,not_or,forall_and]

theorem mem_duo : a ∈ duo H r z B L ↔ a ∈ disk (outer L) ∧
    red H a = red H r ∧ Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) := by
  rw [duo,strip,mem_filter,mem_zone,safe_mark,and_assoc]

def checkPoint (H : Idl) (r : R) (B L : ℝ) (m : Idl → R → Prop) (a : R) :=
  bit (red H a = red H r ∧ safe m (band B L) a)

theorem check_sum (D : Finset R) (H : Idl) (r : R) (B L : ℝ) (m : Idl → R → Prop) :
    (∑ a ∈ D, checkPoint H r B L m a) =
      survivors (zone D H (red H r)) m (band B L) := by
  rw [survivors,zone,filter_filter,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold checkPoint bit
  by_cases he : red H x = red H r ∧ safe m (band B L) x <;> simp [he]

structure Local (H : Idl) (B L : ℝ) : Prop where
  source : Sieve.Base B
  nz : H ≠ 0
  low : Below B H
  big : 100000 ≤ L
  size : ell H ≤ 1/100*L
  flat : ∀ x, Flat (tile L x) L

theorem local_ok (h : Sieve.Base B) (hi : H ≠ 0) (hc : Below B H) :
    ∀ᶠ L in atTop, Local H B L := by
  filter_upwards [all_flat,eventually_ge_atTop (100000:ℝ),eventually_ge_atTop (100*ell H)]
    with L hL hl hh
  exact ⟨h,hi,hc,hl,by linarith,hL⟩

theorem Local.coprime (h : Local H B L) (p) (hp : p ∈ band B L) : IsCoprime H p :=
  (h.low.coprime (band_rough hp) le_rfl).symm

theorem tile_formula (x : R) (L : ℝ) (H : Idl) :
    expectation (tile L x) H = (widthN L:ℝ)^2 * invN H := by
  rw [expectation,tile_card,Nat.cast_pow]

theorem Local.solo (h : Local H B L) (r : R) :
    ((Disc47.solo H r B L).card:ℝ) ≤ mainTerm H B L * (10005/10000) := by
  let y := invN H * V invN (band B L) * (10005/10000)
  have he := average_upper (checkPoint H r B L divides) (fun _ => bit_nonneg _) h.big (y:=y)
  simp only [check_sum] at he
  have hh : mainTerm H B L * (10005/10000) = ((disk (middle L)).card:ℝ)*y := by
    unfold y mainTerm expectation;ring
  rw [hh]
  apply he
  intro x _
  have hl := (h.flat x).level (k:=1) (f:=invN) (m:=divides)
    (fun p hp => ⟨(mem_band.mp hp).1,simple_branch _,by norm_num⟩) h.nz h.coprime h.size (red H r)
  have hq := lattice_ok h.source half_dim (by linarith [h.big])
    (mul_nonneg (Nat.cast_nonneg _) (invN_nonneg _)) hl h.source.single
  rw [tile_card,Nat.cast_pow] at hq
  unfold y
  linarith

theorem Local.duo (h : Local H B L) (hz : Good (band B L) z) (r : R) :
    jointTerm H B L * (9929/10000) ≤ ((Disc47.duo H r z B L).card:ℝ) := by
  let y := invN H * V g (band B L) * (9929/10000)
  have he := average_lower (checkPoint H r B L (mark z)) (fun _ => bit_nonneg _) h.big (y:=y)
  simp only [check_sum] at he
  have hh : jointTerm H B L * (9929/10000) = ((disk (middle L)).card:ℝ)*y := by
    rw [joint_eq]
    unfold y factor expectation;ring
  rw [hh]
  apply he
  intro x _
  have hl := (h.flat x).level (k:=2) (f:=g) (m:=mark z)
    (fun p hp => ⟨(mem_band.mp hp).1,double_branch (hz p hp),by norm_num [g]⟩)
    h.nz h.coprime h.size (red H r)
  have hq := lattice_ok h.source double_dim (by linarith [h.big])
    (mul_nonneg (Nat.cast_nonneg _) (invN_nonneg _)) hl h.source.joint
  rw [tile_card,Nat.cast_pow] at hq
  unfold y
  linarith

end Disc47
