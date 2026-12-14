import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBox
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsScale
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCoverEdge

/-!
# Prime boxes with exact cutoffs

SPDX-License-Identifier: Apache-2.0
The interval convention is that of Goldbach-Proofs,
Dyadic2kLitHighModulusGhClosure/Part007.lean (Apache-2.0).
Clipping only at the exact powers defining the ordered pool preserves
disjointness and ensures the short boxes are still admissible.
-/

noncomputable section
namespace ChenMass.Bins
open Finset Dyadic2k.P3star
open scoped Classical

def lower (k : ℕ) (i : ℕ × ℕ) (l : ℕ) := max (binStart (mesh k) i) l - 1
def upper (k : ℕ) (i : ℕ × ℕ) (u : ℕ) := min (binEnd (mesh k) i) u
def lo (N : ℕ) := ⌈(N:ℝ)^(1/10:ℝ)⌉₊
def mid (N : ℕ) := ⌈(N:ℝ)^(1/3:ℝ)⌉₊
def side (k : ℕ) (i : ℕ × ℕ) (l u : ℕ) := primeInterval (lower k i l) (upper k i u)

def cubes (k N : ℕ) (i : Index) :=
  side k i.1 (lo N) (mid N - 1) ×ˢ
  side k i.2.1 (mid N) N ×ˢ side k i.2.2 (mid N) N

def chosen (k N : ℕ) : Finset Index :=
  (grid k).filter fun i => ∃ v ∈ cubes k N i, v ∈ pool N ∧ Middle N (denom k) v

variable {k N : ℕ}

theorem mem_side {i : ℕ × ℕ} {l u p : ℕ} :
    p ∈ side k i l u ↔ p.Prime ∧ (binStart (mesh k) i ≤ p ∧
      p ≤ binEnd (mesh k) i) ∧ l ≤ p ∧ p ≤ u := by
  simp only [side,primeInterval,mem_filter,mem_Ioc,lower,upper]
  have hb : 0 < binStart (mesh k) i := by unfold binStart; positivity
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hp⟩
    exact ⟨hp,⟨by omega,by omega⟩,by omega,by omega⟩
  · rintro ⟨hp,⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨by omega,by omega⟩,hp⟩

theorem covered (h : Good k N) {v : Triple} (hv : v ∈ pool N) (hm : Middle N (denom k) v) :
    ∃ i ∈ chosen k N, v ∈ cubes k N i := by
  obtain ⟨h0,h₁,h₂,h₃,hl,hu,hb,hc,_⟩ := mem_filter.mp hv
  simp only [mem_product,mem_Icc] at h0
  have hg : 2 ^ mesh k ≤ v.1 :=
    by exact_mod_cast ((h.grid_min (by norm_num : (1:ℝ)/10000 ≤ 1/10)).trans hl)
  have hg' : 2 ^ mesh k ≤ v.2.1 :=
    by exact_mod_cast ((h.grid_min (by norm_num : (1:ℝ)/10000 ≤ 1/3)).trans hb)
  have hg'' : 2 ^ mesh k ≤ v.2.2 :=
    by exact_mod_cast ((h.grid_min (by norm_num : (1:ℝ)/10000 ≤ 1/3)).trans hc)
  obtain ⟨a,ha,ha'⟩ := bin_exists hg (h0.1.2.trans_lt h.high)
  obtain ⟨b,hb',hb''⟩ := bin_exists hg' (h0.2.1.2.trans_lt h.high)
  obtain ⟨c,hc',hc''⟩ := bin_exists hg'' (h0.2.2.2.trans_lt h.high)
  have hmid : v.1 < mid N := Nat.lt_ceil.mpr hu
  have hv' : v ∈ cubes k N (a,b,c) := by
    exact mem_product.mpr ⟨mem_side.mpr ⟨h₁,ha',Nat.ceil_le.mpr hl,by omega⟩,
      mem_product.mpr ⟨mem_side.mpr ⟨h₂,hb'',Nat.ceil_le.mpr hb,h0.2.1.2⟩,
        mem_side.mpr ⟨h₃,hc'',Nat.ceil_le.mpr hc,h0.2.2.2⟩⟩⟩
  exact ⟨(a,b,c), mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb',hc'⟩⟩,
    v,hv',hv,hm⟩,hv'⟩

theorem cubes_disjoint {i j : Index} (hi : i ∈ chosen k N) (hj : j ∈ chosen k N) (hne : i ≠ j) :
    Disjoint (cubes k N i) (cubes k N j) := by
  have hi' := (mem_filter.mp hi).1
  have hj' := (mem_filter.mp hj).1
  simp only [grid,mem_product] at hi' hj'
  refine disjoint_left.mpr fun v hv hv' => hne ?_
  simp only [cubes,mem_product,mem_side] at hv hv'
  exact Prod.ext (eq_bin_of_mem hi'.1 hj'.1 hv.1.2.1 hv'.1.2.1)
    (Prod.ext (eq_bin_of_mem hi'.2.1 hj'.2.1 hv.2.1.2.1 hv'.2.1.2.1)
      (eq_bin_of_mem hi'.2.2 hj'.2.2 hv.2.2.2.1 hv'.2.2.2.1))

theorem cubes_pool (h : Good k N) {i : Index}
    (hi : upper k i.1 (mid N - 1) * upper k i.2.1 N * upper k i.2.2 N < N) :
    cubes k N i ⊆ pool N := by
  intro v hv
  have hv' := hv
  simp only [cubes,mem_product,mem_side] at hv
  simp only [cubes,mem_product,side,primeInterval,mem_filter,mem_Ioc] at hv'
  have hm : 0 < mid N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos h.npos _)
  have hm' : mid N ≤ N := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le h.none.le (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hu : v.1 < mid N := by have := hv.1.2.2.2; omega
  have hvN : value v < N := (Nat.mul_le_mul (Nat.mul_le_mul hv'.1.1.2 hv'.2.1.1.2)
    hv'.2.2.1.2).trans_lt hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hv.1.1.two_le,hu.le.trans hm'⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hv.2.1.1.two_le,hv.2.1.2.2.2⟩,
      mem_Icc.mpr ⟨hv.2.2.1.two_le,hv.2.2.2.2.2⟩⟩⟩, hv.1.1,hv.2.1.1,hv.2.2.1,
    Nat.ceil_le.mp hv.1.2.2.1,Nat.lt_ceil.mp hu,Nat.ceil_le.mp hv.2.1.2.2.1,
    Nat.ceil_le.mp hv.2.2.2.2.1,hvN⟩

end ChenMass.Bins
end
