import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Shift
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.PrimeClasses

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Bridge.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open scoped nonZeroDivisors
open Residues

/-- Sum over all generators in one prescribed lattice class. -/
def inClass (H : Idl) (r : R) (I : Idl) (f : R → ℝ) :=
  ∑ a ∈ gens I, if red H a = red H r then f a else 0

def pairs (H : Idl) (r : R) (F : Idl) (P J : Finset Idl) (w : Idl → ℝ) (f : R → ℝ) :=
  ∑ p ∈ P, w p * ∑ j ∈ J, inClass H r (p*(F*j)) f

/-- A fixed integral representative for each class, with complement. -/
structure Bridge (C : Cl) where
  I : Idl
  D : Idl
  c : R
  ni : I ≠ 0
  nd : D ≠ 0
  cls : cl I = C
  relation : I * D = prin c

theorem bridge_exists (C : Cl) : Nonempty (Bridge C) := by
  obtain ⟨I,hi⟩ := ClassGroup.mk0_surjective C
  have hn := nonZeroDivisors.coe_ne_zero I
  obtain ⟨D,hd,h,_,_⟩ := complement hn
  exact ⟨⟨I,D,I.val.absNorm,hn,hd,(cl_eq hn).trans hi,by rw [prin,map_natCast];exact h⟩⟩

def bridge (C : Cl) : Bridge C := Classical.choice (bridge_exists C)

namespace Bridge

variable {C : Cl} (E : Bridge C) {p j H F : Idl} {s t : Finset Idl}
    {z r a b : R}

def left (p : Idl) := chosen (p*E.I)
def right (F j : Idl) := gens (F*j*E.D)
def usable (P : Finset Idl) := P.filter (fun p => hasGen (p*E.I))

theorem ne : E.c ≠ 0 :=
  ne_of_prin (E.relation ▸ mul_ne_zero E.ni E.nd)

theorem left_eq (h : hasGen (p*E.I)) : prin (E.left p) = p*E.I := chosen_eq h

theorem left_inj (P : Finset Idl) : Set.InjOn E.left (E.usable P) := by
  intro p hp q hq he
  apply mul_right_cancel₀ E.ni
  rw [← E.left_eq (mem_filter.mp hp).2,← E.left_eq (mem_filter.mp hq).2,he]

theorem right_inj (hF : F ≠ 0) (J : Finset Idl) :
    Set.InjOn (fun x : Σ _ : Idl, R => x.2) (J.sigma (E.right F)) := by
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj (he : u=v)
  subst v
  obtain ⟨_,hi⟩ := mem_sigma.mp hi
  obtain ⟨_,hj⟩ := mem_sigma.mp hj
  have h : i=j := mul_left_cancel₀ hF (mul_right_cancel₀ E.nd
    ((mem_gens.mp hi).symm.trans (mem_gens.mp hj)))
  subst j
  rfl

theorem needed (hp : p ≠ 0) (hj : F*j ≠ 0) (h : cl (F*j) = C)
    (ha : a ∈ gens (p*(F*j))) : hasGen (p*E.I) := by
  have ht := cl_mul hp hj
  rw [← mem_gens.mp ha,prin,cl_span,h] at ht
  have hh : cl (p*E.I) = 1 := by rw [cl_mul hp E.ni,E.cls,← ht]
  obtain ⟨b,hb⟩ := (cl_principal (mul_ne_zero hp E.ni)).mp hh
  exact ⟨b,hb.symm⟩

theorem space_cond {c : R} (hc : c ≠ 0) (H : Idl) (a r : R) :
    red H a = red H r ↔ red (prin c * H) (c*a) = red (prin c * H) (c*r) := by
  rw [prin_diff,prin_diff,← mul_sub,prin_mul,mul_dvd_mul_iff_left (prin_nz hc)]

theorem swap (hp : p ≠ 0) (hp' : hasGen (p*E.I)) (F j : Idl)
    (hs : Primes s) (hx : Good s (E.left p))
    (hy : ∀ y ∈ E.right F j, Good s y) (hc : Good s E.c) (ht : t ⊆ s)
    (H : Idl) (z r : R) :
    inClass H r (p*(F*j)) (Residues.test t z) =
      ∑ y ∈ E.right F j, if red (prin E.c * H) (E.left p * y) = red (prin E.c * H) (E.c*r)
        then kernel t (matchAt s (E.c*z) y) (E.left p) else 0 := by
  have h : prin E.c * (p*(F*j)) = prin (E.left p) * (F*j*E.D) := by
    rw [E.left_eq hp',← E.relation]; ring
  have hn : E.left p ≠ 0 := ne_of_prin ((E.left_eq hp').trans_ne (mul_ne_zero hp E.ni))
  apply gens_swap h E.ne hn
  intro a ha b hb he
  rw [space_cond E.ne H,he,test_kernel hs hx (hy b hb) hc ht he.symm]

end Bridge
end Disc47
