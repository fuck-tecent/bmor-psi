import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Removal
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Ledger

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Inventory.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}


theorem Sound.line (h : Sound L) (hn : n ≤ 694) : capital L n ≤ ACost n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn' : n = 0
    · rw [hn',zero_cap h.pos,up_start]
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn') : 0 < (n:ℝ))).mp
    apply (h.recur hn).trans
    rw [reverse_sum]
    exact le_trans (sum_le_sum fun i hi => ih i (by rw [mem_range] at hi;omega)
      (by rw [mem_range] at hi;omega)) (up_step hn)

theorem reserve_eq (L : ℝ) :
    (∑ q ∈ supply L, invN (md q)) = ∑ i ∈ range 695, capital L i := by
  simp only [capital,idxSet]
  rw [sum_fibers]
  simp only [supply,mem_range,show ∀ i : ℕ, i < 695 ↔ i ≤ 694 from fun _ => by omega]

theorem Sound.full (h : Sound L) : (∑ J ∈ lot L, invN J) ≤ 4481/1000 := by
  have hd : Set.InjOn md (supply L) := fun _ hs _ ht =>
    md_inj ((primes_band L (7*L)).sub (mem_supply.mp hs).1) ((primes_band L (7*L)).sub (mem_supply.mp ht).1)
  rw [lot,sum_image hd,reserve_eq]
  exact le_trans (sum_le_sum fun i hi => h.line (by rw [mem_range] at hi;omega)) up_end

theorem bucket_weight (hl : 0 < L) (hs : s ⊆ stock L) :
    (idx (bucket L) s:ℝ) * L ≤ 100 * ell (md s) := by
  rw [idx,Nat.cast_sum,md_log ((primes_band L (7*L)).sub hs),sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := ((bucket_eq hl (mem_band.mp (hs hp)).2.1 _) |>.mp rfl).1
  linarith

theorem into_lot (hl : 0 < L) (hs : s ⊆ stock L)
    (hx : ell (md s) ≤ 6941/1000*L) : md s ∈ lot L := by
  apply mem_image.mpr
  refine ⟨s,mem_supply.mpr ⟨hs,?_⟩,rfl⟩
  have hh : (idx (bucket L) s:ℝ) < 695 :=
    (mul_lt_mul_iff_left₀ hl).mp (by linarith [bucket_weight hl hs])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem one_lot (L : ℝ) : 1 ∈ lot L :=
  mem_image.mpr ⟨∅,mem_supply.mpr (by simp [idx]),by simp [md]⟩

theorem lot_rough (hi : I ∈ lot L) : Rough L I := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  have h := (mem_supply.mp hs).1
  have hp := (primes_band L (7*L)).sub h
  exact ⟨hp.nz,fun p hq hd => (mem_band.mp (h ((hp.mem hq).mp hd))).2.1⟩

theorem lot_large (hi : I ∈ lot L) (hne : I ≠ 1) : L < ell I := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  have h := (mem_supply.mp hs).1
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr
    (show s ≠ ∅ from fun e => hne (by rw [e,md,prod_empty]))
  have hh := (primes_band L (7*L)).sub h
  have he := mem_band.mp (h hp)
  exact he.2.1.trans_le (ell_mono ((hh.mem he.1).mpr hp) hh.nz)

end Sums
end Disc47
