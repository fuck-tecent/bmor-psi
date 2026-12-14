import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedZeroDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedZeroVar.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Variance of a single residue class

We use the definitions of logtrusoul's Dyadic2kLitHighModulusGhClosure,
Parts 010–012 at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
The Chinese remainder theorem identifies the classes of the restricted
sequence with a subset of the classes modulo the product. Centering the
subset at its own mean can only decrease the sum of squared distances.
-/

noncomputable section
namespace HBFixedSieve
open Finset Goldbach.Dyadic2k.HighModulus

private theorem class_variance_min {s : ℕ} [NeZero s]
    (f : (ZMod s)ˣ → ℂ) (z : ℂ) :
    ablClassVariance f ≤ ∑ u, ‖f u - z‖ ^ 2 := by
  have h (u : (ZMod s)ˣ) : f u - z = (f u - ablClassMean f) + (ablClassMean f - z) :=
    (sub_add_sub_cancel _ _ _).symm
  simp only [h, norm_add_sq_real, sum_add_distrib, ← mul_sum, ← sum_inner,
    abl_sum_sub_classMean, inner_zero_left, mul_zero, add_zero, ablClassVariance]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private theorem class_variance_inj {s t : ℕ} [NeZero s] [NeZero t]
    (f : (ZMod s)ˣ → ℂ) (g : (ZMod t)ˣ → ℂ)
    (e : (ZMod s)ˣ → (ZMod t)ˣ) (hi : Function.Injective e)
    (he : ∀ u, f u = g (e u)) :
    ablClassVariance f ≤ ablClassVariance g := by
  classical
  refine (class_variance_min f (ablClassMean g)).trans ?_
  unfold ablClassVariance
  refine sum_le_sum_of_injOn e hi.injOn (subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
  intro u _
  exact le_of_eq (by rw [he])

theorem hbClassVar_onClass {s j : ℕ} (hs : 0 < s) (hc : Nat.Coprime s 120)
    (hj : j < 120) (hjc : Nat.Coprime j 120) (I : Finset ℕ) (a : ℕ → ℂ) :
    hbClassVar s I (fun n => if n % 120 = j then a n else 0) ≤
      hbClassVar (s * 120) I a := by
  classical
  let e := ZMod.chineseRemainder hc
  have hu (u : (ZMod s)ˣ) : IsUnit (e.symm ((u : ZMod s), (j : ZMod 120))) :=
    IsUnit.map e.symm (Prod.isUnit_iff.mpr ⟨u.isUnit, (ZMod.isUnit_iff_coprime j 120).mpr hjc⟩)
  let ι (u : (ZMod s)ˣ) : (ZMod (s * 120))ˣ := (hu u).unit
  have he (u : (ZMod s)ˣ) :
      e (ι u : ZMod (s * 120)) = ((u : ZMod s), (j : ZMod 120)) := by
    dsimp only [ι]
    rw [IsUnit.unit_spec, e.apply_symm_apply]
  have hinj : Function.Injective ι := by
    intro u v huv
    have h : ((u : ZMod s), (j : ZMod 120)) = ((v : ZMod s), (j : ZMod 120)) := by
      rw [← he, ← he, huv]
    exact Units.ext (congrArg Prod.fst h)
  have hcast (u : (ZMod s)ˣ) (n : ℕ) :
      (n : ZMod (s * 120)) = (ι u : ZMod (s * 120)) ↔
      (n : ZMod s) = (u : ZMod s) ∧ n % 120 = j := by
    rw [← e.injective.eq_iff, map_natCast, he]
    change ((n : ZMod s), (n : ZMod 120)) = ((u : ZMod s), (j : ZMod 120)) ↔ _
    rw [Prod.mk.injEq, ZMod.natCast_eq_natCast_iff n j 120]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hj]
  have hs' : 0 < s * 120 := by positivity
  let _ : NeZero s := ⟨hs.ne'⟩
  let _ : NeZero (s * 120) := ⟨hs'.ne'⟩
  simp only [hbClassVar, dite_eq_left hs, dite_eq_left hs']
  refine class_variance_inj _ _ ι hinj ?_
  intro u
  refine sum_congr rfl fun n _ => ?_
  simp only [hcast, ite_and]

theorem masked_variance_onClass {s j : ℕ} (hs : 0 < s) (hc : Nat.Coprime s 120)
    (hj : j < 120) (hjc : Nat.Coprime j 120) (I : Finset ℕ) (r : ℕ) (F : ℕ → ℝ) :
    hbClassVar s I (hbMasked r (fun n => (onClass j F n : ℂ))) ≤
      hbClassVar (s * 120) I (hbMasked r (fun n => (F n : ℂ))) := by
  refine le_trans (le_of_eq ?_) (hbClassVar_onClass hs hc hj hjc I _)
  apply congrArg (hbClassVar s I)
  funext n
  by_cases hn : n % 120 = j <;> simp [hbMasked, onClass, hn]

end HBFixedSieve
