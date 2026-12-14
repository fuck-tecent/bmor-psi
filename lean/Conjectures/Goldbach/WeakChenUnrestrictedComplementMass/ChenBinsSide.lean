import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsCut

/-!
# Bounds on one clipped interval

SPDX-License-Identifier: Apache-2.0
The relative error uses the original dyadic width, so shortening the first
or final interval at a real power threshold does not alter the estimate.
-/

noncomputable section
namespace ChenMass.Bins
open Finset Dyadic2k.P3star

structure SideOK (k : ℕ) (a : ℝ) (D X p : ℕ) : Prop where
  lo : 2 ≤ D
  ord : D ≤ X
  hi : X ≤ 2^k
  span : 4*X ≤ 5*D
  size : height k^a ≤ (D:ℝ)
  close : (X:ℝ) ≤ (1+(denom k:ℝ)⁻¹)*p
  top : p ≤ X

variable {k N : ℕ} {a b : ℝ} {i : ℕ × ℕ} {u p : ℕ}

theorem side_ok (h : Good k N) (hi : i ∈ dyadicBins (mesh k) k)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 1/10000 ≤ b-a)
    (hp : p ∈ side k i ⌈(N:ℝ)^b⌉₊ u) :
    SideOK k a (lower k i ⌈(N:ℝ)^b⌉₊) (upper k i u) p := by
  have hj := (mem_Ico.mp (mem_product.mp hi).1).1
  have hs := (mem_side.mp hp).2.1.1
  have hk := mem_Ioc.mp (mem_filter.mp hp).1
  have hm := h.den16_nat.trans (denom_le_mesh k)
  obtain ⟨h₁,_,h₃⟩ := bin_bounds hi
  have hstep : 16 * binStep (mesh k) i ≤ binStart (mesh k) i := by
    refine (Nat.mul_le_mul_right (binStep (mesh k) i) hm).trans ?_
    rw [binStep,← pow_add,Nat.add_sub_of_le hj]
    exact Nat.le_add_right _ _
  refine ⟨?_,hk.1.le.trans hk.2,?_,?_,h.size_lower ha ha' hb ?_,?_,hk.2⟩
  · unfold lower
    omega
  · exact (min_le_left _ _).trans h₃.le
  · unfold upper lower binEnd
    omega
  · refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈(N:ℝ)^b⌉₊ ≤ lower k i ⌈(N:ℝ)^b⌉₊ + 1 by unfold lower; omega)
  · have hu : (upper k i u:ℝ) ≤ (binEnd (mesh k) i:ℝ) :=
      by exact_mod_cast (show upper k i u ≤ binEnd (mesh k) i from min_le_left _ _)
    refine (hu.trans (binEnd_le_mul hj hs)).trans ?_
    have ht : (denom k:ℝ) ≤ (2:ℝ)^mesh k := by exact_mod_cast denom_le_mesh k
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (inv_anti₀ h.dpos ht)) (by positivity)

namespace SideOK
variable {D X : ℕ} (s : SideOK k a D X p)

include s

theorem ratio : (X:ℝ) ≤ 5/4*(D:ℝ) := by
  have hs : 4*(X:ℝ) ≤ 5*(D:ℝ) := by exact_mod_cast s.span
  linarith

theorem p_le : (p:ℝ) ≤ 5/4*(D:ℝ) :=
  (Nat.cast_le.mpr s.top).trans s.ratio

end SideOK
end ChenMass.Bins
end
