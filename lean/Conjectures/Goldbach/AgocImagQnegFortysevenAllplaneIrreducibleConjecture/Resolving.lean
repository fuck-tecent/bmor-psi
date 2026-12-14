import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Ray
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.AllClasses

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Resolving.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Residues
namespace Residues
variable {s : Finset Idl} {p Q H : Idl} {r z a : R}

theorem kernel_zero (_hs : Primes s) (hz : Good s z) (ha : ¬ Good s a) :
    kernel s z a = 0 := by
  unfold Good at ha
  push Not at ha
  obtain ⟨p,hp,he⟩ := ha
  exact prod_eq_zero hp ((centred_based p z (he.trans (map_zero _).symm)).trans
    (centred_zero (hz _ hp)))

theorem kernel_support (hs : Primes s) (hz : Good s z) (ha : kernel s z a ≠ 0) :
    IsUnit (red (md s) a) := product_unit hs (by_contra fun e => ha (kernel_zero hs hz e))

theorem kernel_small (hs : Primes s) (hz : Good s z) (a : R) : |kernel s z a| ≤ 1 := by
  by_cases ha : Good s a
  · rw [kernel,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    have hx : 2 ≤ mass p := by unfold mass;exact_mod_cast (show 2 ≤ _ from prime_norm (hs p hp))
    have hl := freq_pos (hs p hp)
    have hu : freq p ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ mass p - 1)
    rw [centred_at (ha _ hp),abs_le]
    split <;> constructor <;> linarith
  rw [kernel_zero hs hz ha,abs_zero]
  exact zero_le_one

theorem kernel_null (hs : Primes s) (hne : s.Nonempty) (z : R)
    [Fintype (O ⧸ md s)] :
    ∑ u : O ⧸ md s, kernel s z (rep _ u) = 0 := by
  apply mul_left_cancel₀ (invN_pos hs.nz).ne'
  rw [mul_zero,← mean_eq hs.nz]
  unfold kernel
  rw [prod_means hs _ (fun p _ => centred_based p z)]
  obtain ⟨p,h⟩ := hne
  exact prod_eq_zero h (centred_mean (hs p h) z)

theorem join_exists (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) :
    ∃ w : R, ∀ a, red (H*Q) a = red (H*Q) w ↔ red H a = red H r ∧ red Q a = u := by
  obtain ⟨v,h⟩ := crt hc (red H r) u
  obtain ⟨w,hw⟩ := red_surj _ v
  exact ⟨w,by rw [hw];exact h⟩

def merge (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) : R := (join_exists hc r u).choose

theorem merge_iff (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) (a : R) :
    red (H*Q) a = red (H*Q) (merge hc r u) ↔ red H a = red H r ∧ red Q a = u :=
  (join_exists hc r u).choose_spec a

theorem merge_ok (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) :
    red H (merge hc r u) = red H r ∧ red Q (merge hc r u) = u :=
  (merge_iff hc r u _).mp rfl

theorem resolve (hc : IsCoprime H (md s)) (r z : R) (I : Idl)
    [Fintype (O ⧸ md s)] :
    inClass H r I (kernel s z) =
      ∑ u : O ⧸ md s, kernel s z (rep _ u) *
        inClass (H*md s) (merge hc r u) I (fun _ => 1) := by
  unfold inClass
  simp only [Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem (red (md s) a) (mem_univ _)]
  · simp only [merge_iff, and_true, (kernel_based s z (red_rep (md s) (red (md s) a))),
      mul_ite,mul_one,mul_zero]
  · intro u _ hu
    rw [ite_eq_right (fun he => hu ((merge_iff hc r u a).mp he).2.symm),mul_zero]

end Residues
end Disc47
