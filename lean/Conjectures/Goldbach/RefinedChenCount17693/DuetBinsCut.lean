import Conjectures.Goldbach.RefinedChenCount17693.DuetBinsEdge
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsSide

/-!
# Dyadic rectangles for pairs of large primes

SPDX-License-Identifier: Apache-2.0
Each coordinate uses the clipped interval from ChenBinsCut.
Each ordered pair belongs to at most one rectangle.
-/
noncomputable section
namespace DuetMass.Bins
open Finset Dyadic2k.P3star
open ChenMass.Bins (Good denom mesh side lower upper mem_side dyadicBins bin_exists eq_bin_of_mem mesh_le)
open scoped Classical

abbrev Index := (ℕ × ℕ) × (ℕ × ℕ)

def grid (k : ℕ) : Finset Index :=
  dyadicBins (mesh k) k ×ˢ dyadicBins (mesh k) k

def start (N : ℕ) := ⌈(N:ℝ)^(42987/100000:ℝ)⌉₊

def cubes (k N : ℕ) (i : Index) :=
  side k i.1 (start N) N ×ˢ side k i.2 (start N) N

def chosen (k N : ℕ) : Finset Index :=
  (grid k).filter fun i => ∃ v ∈ cubes k N i, v ∈ pool N ∧ Middle N (denom k) v

variable {k N : ℕ}

theorem grid_card (k : ℕ) : (grid k).card ≤ 512 * (k+1)^12 := by
  let B := dyadicBins (mesh k) k
  have hB : B.card ≤ (k+1) * (8 * (k+1)^3) := by
    unfold B dyadicBins
    rw [card_product, Nat.card_Ico, card_range]
    exact Nat.mul_le_mul (by omega) (mesh_le k)
  change (B ×ˢ B).card ≤ _
  rw [card_product]
  refine (Nat.mul_le_mul hB hB).trans ?_
  calc
    _ = 64*(k+1)^8 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

theorem covered (h : Good k N) {v : ℕ × ℕ} (hv : v ∈ pool N) (hm : Middle N (denom k) v) :
    ∃ i ∈ chosen k N, v ∈ cubes k N i := by
  obtain ⟨h0,h₁,h₂,hl,hu,_⟩ := mem_filter.mp hv
  simp only [mem_product,mem_Icc] at h0
  have hg := h.grid_min (by norm_num : (1:ℝ)/10000 ≤ 42987/100000)
  obtain ⟨a,ha,ha'⟩ := bin_exists (Nat.cast_le.mp (hg.trans hl)) (h0.1.2.trans_lt h.high)
  obtain ⟨b,hb,hb'⟩ := bin_exists (Nat.cast_le.mp (hg.trans hu)) (h0.2.2.trans_lt h.high)
  have hv' : v ∈ cubes k N (a,b) := by
    exact mem_product.mpr ⟨mem_side.mpr ⟨h₁,ha',Nat.ceil_le.mpr hl,h0.1.2⟩,
      mem_side.mpr ⟨h₂,hb',Nat.ceil_le.mpr hu,h0.2.2⟩⟩
  exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,v,hv',hv,hm⟩,hv'⟩

theorem cubes_disjoint {i j : Index} (hi : i ∈ chosen k N) (hj : j ∈ chosen k N) (hne : i ≠ j) :
    Disjoint (cubes k N i) (cubes k N j) := by
  have hi' := mem_product.mp (mem_filter.mp hi).1
  have hj' := mem_product.mp (mem_filter.mp hj).1
  refine disjoint_left.mpr fun v hv hv' => hne ?_
  simp only [cubes,mem_product,mem_side] at hv hv'
  exact Prod.ext (eq_bin_of_mem hi'.1 hj'.1 hv.1.2.1 hv'.1.2.1)
    (eq_bin_of_mem hi'.2 hj'.2 hv.2.2.1 hv'.2.2.1)

theorem cubes_pool {i : Index} (hi : upper k i.1 N * upper k i.2 N < N) :
    cubes k N i ⊆ pool N := by
  intro v hv
  have hv' := hv
  simp only [cubes,mem_product,mem_side] at hv
  simp only [cubes,mem_product,side,primeInterval,mem_filter,mem_Ioc] at hv'
  have hvN := (Nat.mul_le_mul hv'.1.1.2 hv'.2.1.2).trans_lt hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hv.1.1.two_le,hv.1.2.2.2⟩,
    mem_Icc.mpr ⟨hv.2.1.two_le,hv.2.2.2.2⟩⟩,hv.1.1,hv.2.1,
    Nat.ceil_le.mp hv.1.2.2.1,Nat.ceil_le.mp hv.2.2.2.1,hvN⟩

end DuetMass.Bins
end
