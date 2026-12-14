import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Bridge

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Factor.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Residues

namespace Bridge
variable {C : Cl} (E : Bridge C) {H F : Idl} {s t : Finset Idl}
    {P J : Finset Idl} {z r : R}

abbrev modH (H : Idl) : Idl := prin E.c * H
def A (P : Finset Idl) (H : Idl) (u : O ⧸ E.modH H) :=
  (E.usable P).filter fun p => red (E.modH H) (E.left p) = u

abbrev Index := Σ _ : Idl, R
def snd (i : Index) : R := i.2

def B (F : Idl) (J : Finset Idl) (H : Idl) (r : R) (u : O ⧸ E.modH H) :=
  (J.sigma (E.right F)).filter fun i =>
    u * red (E.modH H) i.2 = red (E.modH H) (E.c*r)

def dual (s : Finset Idl) (z : R) (i : Index) := matchAt s (E.c*z) i.2

theorem mod_ne (hH : H ≠ 0) : E.modH H ≠ 0 := mul_ne_zero (prin_nz E.ne) hH

theorem tidy (hp : ∀ p ∈ P, p ≠ 0) (hj : ∀ j ∈ J, F*j ≠ 0 ∧ cl (F*j) = C)
    (w : Idl → ℝ) (H : Idl) (r : R) (f : R → ℝ) :
    pairs H r F P J w f =
      ∑ p ∈ E.usable P, w p * ∑ j ∈ J, inClass H r (p*(F*j)) f := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp' he
  have he' : ¬hasGen (p*E.I) := fun h => he (mem_filter.mpr ⟨hp',h⟩)
  rw [sum_eq_zero, mul_zero]
  intro j hj'
  exact sum_eq_zero fun a ha => (he' (E.needed (hp p hp') (hj j hj').1 (hj j hj').2 ha)).elim

theorem sigma_eval (w : Idl → ℝ) (H F : Idl) (r z : R) (t s : Finset Idl)
    (J : Finset Idl) {p : Idl} (u : O ⧸ E.modH H) (hu : red (E.modH H) (E.left p) = u) :
    (w p * ∑ j ∈ J, ∑ y ∈ E.right F j,
      if red (prin E.c * H) (E.left p * y) = red (prin E.c * H) (E.c*r)
      then kernel t (matchAt s (E.c*z) y) (E.left p) else 0) =
    w p * ∑ i ∈ E.B F J H r u, (1:ℝ) * kernel t (E.dual s z i) (E.left p) := by
  rw [B,sum_filter,sum_sigma]
  subst u
  simp only [dual,map_mul,one_mul]

theorem factor (hp : ∀ p ∈ P, p ≠ 0)
    (hj : ∀ j ∈ J, F*j ≠ 0 ∧ cl (F*j) = C)
    (hs : Primes s) (hx : ∀ p ∈ E.usable P, Good s (E.left p))
    (hy : ∀ j ∈ J, ∀ y ∈ E.right F j, Good s y) (hc : Good s E.c)
    (ht : t ⊆ s) (w : Idl → ℝ) (r z : R) [Fintype (O ⧸ E.modH H)] :
    pairs H r F P J w (Residues.test t z) =
     ∑ u : O ⧸ E.modH H,
      corr (E.A P H u) (E.B F J H r u) w (fun _ => 1) E.left (E.dual s z) t := by
  rw [E.tidy hp hj]
  have hu : ∀ p ∈ E.usable P, red (E.modH H) (E.left p) ∈ (univ : Finset (O ⧸ E.modH H)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hu]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro p hpu
  obtain ⟨hpp,he⟩ := mem_filter.mp hpu
  refine Eq.trans ?_ (E.sigma_eval w H F r z t s J u he)
  apply congrArg (w p * ·)
  exact sum_congr rfl fun j h => E.swap (hp p (mem_filter.mp hpp).1)
    (mem_filter.mp hpp).2 F j hs (hx p hpp) (hy j h) hc ht H z r

end Bridge

theorem sum_triangle {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (f : ι → κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |∑ j ∈ t, f i j|) ≤ ∑ j ∈ t, ∑ i ∈ s, w i * |f i j| := by
  rw [sum_comm (s:=t)]
  apply sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i hi)

end Disc47
