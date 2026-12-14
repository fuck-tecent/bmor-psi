import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Windows

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Tickets.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


open Channel

abbrev Pick := Σ _ : Idl, Idl
def entry (F : Idl) (t : Pick) := t.2 * (F*t.1)
def tickets (L : ℝ) (T : Finset Idl) (v : Idl → ℝ) :=
  T.sigma (fun J => band L (v J))

def occurrences (F : Idl) (U : Finset Pick) (a : R) :=
  U.filter (fun t => prin a = entry F t)
def totalLog (F : Idl) (U : Finset Pick) (a : R) :=
  ∑ t ∈ occurrences F U a, ell t.2
def income (F D : Idl) (r : R) (U : Finset Pick) (f : R → ℝ) :=
  ∑ t ∈ U, ell t.2 * inClass (F*D) r (entry F t) f

variable {U : Finset Pick} {s : Finset R} {v : Idl → ℝ} {t : Pick}

theorem ticket_prime (h : t ∈ tickets L T v) : Prime t.2 :=
  (mem_band.mp (mem_sigma.mp h).2).1

theorem log_sum (s : Finset R) (F : Idl) (U : Finset Pick) :
    ∑ a ∈ s, totalLog F U a =
      ∑ t ∈ U, ell t.2 * ((s ∩ gens (entry F t)).card:ℝ) := by
  have he (t : Pick) :
      (s.filter (fun a => prin a = entry F t)) = s ∩ gens (entry F t) := by
    ext x
    rw [mem_filter,mem_inter,mem_gens]
  unfold totalLog occurrences
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,he,mul_comm]

theorem income_le (h : ∀ t ∈ U, Prime t.2)
    (hs : ∀ t ∈ U, ∀ a ∈ gens (entry F t), red (F*D) a = red (F*D) r → a ∈ s) :
    income F D r U (fun _ => 1) ≤ ∑ a ∈ s, totalLog F U a := by
  rw [log_sum]
  apply sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (ell_pos (h t ht)).le
  change inClass (F*D) r (entry F t) (fun _ => 1) ≤ _
  rw [inClass,sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun x hx => mem_inter.mpr
    ⟨hs t ht x (mem_filter.mp hx).1 (mem_filter.mp hx).2,(mem_filter.mp hx).1⟩)

theorem le_income (h : ∀ t ∈ U, Prime t.2)
    {f : R → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : ∀ a ∈ s, red (F*D) a = red (F*D) r ∧ f a = 1) :
    (∑ a ∈ s, totalLog F U a) ≤ income F D r U f := by
  rw [log_sum]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (ell_pos (h t ht)).le
  calc
    _ = ∑ _x ∈ s ∩ gens (entry F t), (1:ℝ) := by simp
    _ = ∑ x ∈ s ∩ gens (entry F t), (if red (F*D) x = red (F*D) r then f x else 0) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hr,hx⟩ := hs _ (mem_inter.mp hx).1
      rw [ite_eq_left hr,hx]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ =>
      by split;exact hf _;exact le_rfl

theorem md_dvd {q : Finset Idl} (hq : Primes q) (h : ∀ p ∈ q, p ∣ I) :
    md q ∣ I :=
  Finset.prod_dvd_of_coprime (s:=id)
    (fun _ hp _ hp' hn => coprime_distinct (hq _ hp) (hq _ hp') hn) h

theorem log_total_le (hf : F ≠ 0) (h : ∀ t ∈ U, Prime t.2)
    (hI : prin a ≠ 0) : totalLog F U a ≤ ell (prin a) := by
  have hi : Set.InjOn (fun t : Pick => t.2) (occurrences F U a) := by
    rintro ⟨j,p⟩ hp ⟨k,q⟩ hq (e : p=q)
    subst q
    have he : p*(F*j) = p*(F*k) := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
    have := mul_left_cancel₀ hf (mul_left_cancel₀ (h _ (mem_filter.mp hp).1).ne_zero he)
    subst k
    rfl
  let q := (occurrences F U a).image (fun t : Pick => t.2)
  have hq : Primes q := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact h t (mem_filter.mp ht).1
  have hd : md q ∣ prin a := by
    refine md_dvd hq ?_
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    rw [(mem_filter.mp ht).2]
    exact dvd_mul_right ..
  have hb := ell_mono hd hI
  rw [md_log hq] at hb
  unfold q at hb
  rwa [sum_image hi] at hb

theorem distributed (F D : Idl) (r : R) (T : Finset Idl) (v : Idl → ℝ) (L : ℝ) :
    income F D r (tickets L T v) (fun _ => 1) = ∑ J ∈ T, window F D r J L (v J) := by
  rw [income,tickets,sum_sigma]
  rfl

end Disc47
