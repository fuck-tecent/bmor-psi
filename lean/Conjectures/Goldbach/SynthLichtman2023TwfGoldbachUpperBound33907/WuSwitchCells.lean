import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFamily

/-!
SPDX-License-Identifier: Apache-2.0

Coordinates of a tuple with three marked primes. The end cut is
adapted from the ordered dyadic decomposition in Goldbach-Proofs,
RefinedChenCount17693/DuetBinsEdge.lean.
-/
noncomputable section
namespace WuChen.Cells
open Finset
open scoped Classical

variable {j k N : ℕ}

def coords (v : Family j) : Fin (j+3) → ℕ :=
  Fin.cons (n := j+2) (α := fun _ => ℕ) v.1
    (Fin.cons (n := j+1) (α := fun _ => ℕ) v.2.1
      (Fin.cons (n := j) (α := fun _ => ℕ) v.2.2.1 v.2.2.2))

def family (u : Fin (j+3) → ℕ) : Family j :=
  (u 0, Fin.tail u 0, Fin.tail (Fin.tail u) 0, Fin.tail (Fin.tail (Fin.tail u)))

theorem family_coords (v : Family j) : family (coords v) = v := by
  simp only [family,coords,Fin.cons_zero,Fin.tail_cons]

theorem coords_family (u : Fin (j+3) → ℕ) : coords (family u) = u := by
  simp only [family,coords,Fin.cons_self_tail]

theorem coords_injective : Function.Injective (coords (j := j)) :=
  Function.LeftInverse.injective family_coords

theorem family_injective : Function.Injective (family (j := j)) :=
  Function.LeftInverse.injective coords_family

theorem coords_prod (v : Family j) : (∏ i, coords v i) = prod v := by
  simp only [coords,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod,Nat.mul_assoc]

theorem coords_mem {v : Family j} (hv : v ∈ pool j N) :
    ∀ i, (coords v i).Prime ∧ (N:ℝ)^b ≤ coords v i ∧ coords v i < N := by
  obtain ⟨hr,hx,hy,hz,hb,hxy,hyz,_,hw,_⟩ := mem_filter.mp hv
  simp only [mem_product,mem_range,Fintype.mem_piFinset] at hr
  have hby := hb.trans (Nat.cast_le.mpr hxy.le)
  simp only [coords,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨⟨hx,hb,hr.1⟩,⟨hy,hby,hr.2.1⟩,⟨hz,hby.trans (Nat.cast_le.mpr hyz.le),hr.2.2.1⟩,
    fun i => ⟨(hw i).1, hby.trans (Nat.cast_le.mpr (hw i).2.le), hr.2.2.2 i⟩⟩

def Middle (N K : ℕ) (v : Family j) : Prop :=
  N ≤ prod v * K ∧ prod v * K + 2*N ≤ N*K

def Far (k : ℕ) (v : Family j) : Prop :=
  ∀ i l, i ≠ l → coords v i ≤ coords v l →
    coords v i * (1+(k+1)^4) < coords v l * (k+1)^4

end WuChen.Cells
end
