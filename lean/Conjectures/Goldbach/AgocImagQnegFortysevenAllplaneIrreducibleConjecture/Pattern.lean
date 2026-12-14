import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Tiles

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Pattern.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


variable {D : Finset R} {m : Idl → R → Prop} {f : Idl → ℝ} {k : ℕ}

def mark (z : R) (p : Idl) (a : R) : Prop :=
  red p a = 0 ∨ red p a = red p z

theorem mark_iff (z : R) (p : Idl) (a : R) :
    mark z p a ↔ p ∣ prin a ∨ p ∣ prin (z-a) := by
  rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

def Branches (m : Idl → R → Prop) (k : ℕ) (p : Idl) : Prop :=
  ∀ D : Finset R, ∀ I : Idl, IsCoprime I p → ∀ (r : O ⧸ I) (s : Finset Idl),
    ∃ v : Fin k → O ⧸ (I*p),
      tally (zone D I r) m (insert p s) =
        ∑ j, tally (zone D (I*p) (v j)) m s

theorem simple_branch (p : Idl) : Branches divides 1 p := by
  intro D I hc r s
  obtain ⟨u,hu⟩ := crt hc r 0
  refine ⟨fun _ => u,?_⟩
  rw [Fin.sum_univ_one]
  unfold tally
  congr 2
  ext a
  simp only [mem_filter,zone,hu,allHit,forall_mem_insert,divides,and_assoc]

theorem double_branch (hz : red p z ≠ 0) : Branches (mark z) 2 p := by
  intro D I hc r s
  obtain ⟨u,hu⟩ := crt hc r 0
  obtain ⟨v,hv⟩ := crt hc r (red p z)
  refine ⟨![u,v],?_⟩
  rw [Fin.sum_univ_two]
  change tally _ _ _ = tally (zone D (I*p) u) _ _ + tally (zone D (I*p) v) _ _
  unfold tally
  have hd : Disjoint ((zone D (I*p) u).filter (allHit (mark z) s))
      ((zone D (I*p) v).filter (allHit (mark z) s)) := by
    rw [disjoint_left]
    intro a ha ha'
    have h₁ := ((hu a).mp (mem_zone.mp (mem_filter.mp ha).1).2).2
    have h₂ := ((hv a).mp (mem_zone.mp (mem_filter.mp ha').1).2).2
    exact hz (h₂.symm.trans h₁)
  rw [← Nat.cast_add,← card_union_of_disjoint hd]
  congr 2
  ext a
  simp only [mem_filter,zone,mem_union,hu,hv,allHit,forall_mem_insert,mark]
  tauto

theorem Flat.tally (h : Flat D L)
    (hp : ∀ p ∈ s, Prime p ∧ Branches m k p ∧ f p = k * invN p)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I + wt ell s ≤ 793/100*L) (r : O ⧸ I) :
    |Mine41.tally (zone D I r) m s - expectation D I * coeff f s| ≤
      loss L 53 * expectation D I * coeff f s := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    rw [tally_empty,coeff,prod_empty,mul_one,mul_one]
    exact h hi (by simpa [wt] using hb) r
  | @insert p s hn ih =>
    obtain ⟨hp',hm,hf⟩ := hp p (mem_insert_self _ _)
    obtain ⟨u,he⟩ := hm D I (hc p (mem_insert_self _ _)) r s
    have hs := fun q (hq : q ∈ s) => hp q (mem_insert_of_mem hq)
    have ht : ∀ q ∈ s, IsCoprime (I*p) q := fun q hq =>
      (hc q (mem_insert_of_mem hq)).mul_left
        (coprime_distinct hp' (hs q hq).1 (by rintro rfl;exact hn hq))
    have hu : ell (I*p) + wt ell s ≤ 793/100*L := by
      rw [ell_mul hi hp'.ne_zero,add_assoc]
      rwa [wt,sum_insert hn] at hb
    have ih' := ih hs (mul_ne_zero hi hp'.ne_zero) ht hu
    have key : expectation D I * coeff f (insert p s) =
        k * (expectation D (I*p) * coeff f s) := by
      rw [coeff_insert _ hn,hf,expectation,expectation,invN_mul]
      ring
    rw [he,mul_assoc (loss L 53),key]
    have hl := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s:=univ) (fun j _ => ih' (u j)))
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      nsmul_eq_mul] at hl
    exact hl.trans_eq (by ring)

theorem Flat.level (h : Flat D L)
    (hp : ∀ p ∈ s, Prime p ∧ Branches m k p ∧ f p = k * invN p)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I ≤ 1/100*L) (r : O ⧸ I) :
    Level (zone D I r) m ell f s (expectation D I) (loss L 53) (792/100*L) :=
  fun _ hd hw => h.tally (fun p h => hp p (hd h)) hi (fun p h => hc p (hd h))
    (by linarith) r

end Disc47
