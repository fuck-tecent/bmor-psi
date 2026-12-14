import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Payout
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Atoms

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Representation.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


open UniqueFactorizationMonoid

theorem prime_set (h : Squarefree I) : ∃ q : Finset Idl, Primes q ∧ md q = I := by
  have hd := (squarefree_iff_nodup_normalizedFactors h.ne_zero).mp h
  refine ⟨⟨normalizedFactors I,hd⟩,fun _ hp => prime_of_normalized_factor _ hp,?_⟩
  have he := associated_iff_eq.mp (prod_normalizedFactors h.ne_zero)
  rw [md,prod_eq_multiset_prod]
  simpa using he

theorem unclean (hi : I ≠ 0) (h : ¬ Squarefree I) : ∃ p : Idl, Prime p ∧ p*p ∣ I := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hi] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,irreducible_iff_prime.mp hp,hd⟩

theorem sf_in_lot (hL : 0 < L) (h : Rough L J) (hs : Squarefree J)
    (ht : ell J ≤ 6941/1000*L) : J ∈ lot L := by
  obtain ⟨q,hq,rfl⟩ := prime_set hs
  apply into_lot hL _ ht
  intro p hp
  have hd := (hq.mem (hq _ hp)).mpr hp
  exact mem_band.mpr ⟨hq _ hp,h.2 _ (hq _ hp) hd,
    (ell_mono hd h.1).trans (by linarith)⟩

theorem Rough.sub (h : Rough L I) (hd : J ∣ I) : Rough L J :=
  ⟨ne_zero_of_dvd_ne_zero h.1 hd,fun p hp hx => h.2 p hp (hx.trans hd)⟩

theorem decompose_log (hI : Rough L I) (hF : F ≠ 0)
    (h : prin a = F*I) (ha : a ∈ disk (extent L)) (hp : Prime p) (he : I = p*J) :
    ell p ≤ topLog F J L := by
  have hj := (hI.sub (show J ∣ I by rw [he];exact dvd_mul_left ..)).1
  have hn : prin a ≠ 0 := h.trans_ne (mul_ne_zero hF hI.1)
  have hh := log_le_log (mass_pos hn) ((mem_disk (extent_pos L).le).mp ha)
  change ell (prin a) ≤ _ at hh
  rw [h,ell_mul hF hI.1,he,ell_mul hp.ne_zero hj] at hh
  unfold topLog
  linarith

theorem earns (hL : 100000 ≤ L) (hI : Rough L I) (hs : Squarefree I)
    (hF : F ≠ 0) (hf : Mode u F) (h : prin a = F*I)
    (ha : a ∈ disk (extent L)) (hb : ¬Irreducible a)
    (hp : Prime p) (he : I = p*J) :
    (⟨J,p⟩ : Pick) ∈ occurrences F (batch F L u) a := by
  have hd : J ∣ I := by rw [he];exact dvd_mul_left ..
  have hj := hI.sub hd
  have hx := decompose_log hI hF h ha hp he
  have hh := hI.2 p hp (by rw [he]; exact dvd_mul_right ..)
  have ht : ell J ≤ 6941/1000*L := by
    unfold topLog at hx
    linarith [(log_extent L).2,ell_nonneg hF]
  have hq := sf_in_lot (by linarith) hj (hs.squarefree_of_dvd hd) ht
  have hv : prin a = p*(F*J) := by rw [h,he,mul_left_comm]
  have hr : J ∈ rejected F L u := mem_filter.mpr
    ⟨hq, fun hg => hb (favor_irred hf hp hv hg),hh.le.trans hx⟩
  exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hr,mem_band.mpr
    ⟨hp,hh,hx.trans (top_le_lift hj.1)⟩⟩,hv⟩

theorem earns_total (hL : 100000 ≤ L) (hI : Rough L I) (hs : Squarefree I)
    (hF : F ≠ 0) (hf : Mode u F) (h : prin a = F*I)
    (ha : a ∈ disk (extent L)) (hb : ¬Irreducible a) :
    ell I ≤ totalLog F (batch F L u) a := by
  obtain ⟨q,hq,hq'⟩ := prime_set hs
  conv_lhs => rw [← hq',md_log hq]
  apply sum_le_sum_of_injOn (fun p => (⟨md (q.erase p),p⟩ : Pick))
  · exact fun _ _ _ _ he => congrArg (fun t : Pick => t.2) he
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    apply earns hL hI hs hF hf h ha hb (hq p hp)
    rw [← hq',md,md,mul_prod_erase q (fun x => x) hp]
  · exact fun _ _ => le_rfl
  exact fun _ ht _ => (ell_pos (ticket_prime (mem_filter.mp ht).1)).le

end Disc47
