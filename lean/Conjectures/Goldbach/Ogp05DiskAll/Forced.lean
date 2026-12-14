import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Weight
import Conjectures.Goldbach.Ogp05DiskAll.Attach
import Conjectures.Goldbach.Ogp00ElliottAll.Trace22

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

def reprRes {p : G} (r : GMod p) : G := Classical.choose (gModMk_surjective p r)
theorem mk_repr {p : G} (r : GMod p) : gModMk p (reprRes r) = r :=
  Classical.choose_spec (gModMk_surjective p r)
def liftDigit (p : G) (n : ℕ) : G := reprRes (resDigit p n)
theorem mk_lift (p : G) (n : ℕ) : gModMk p (liftDigit p n) = resDigit p n :=
  mk_repr _

def forcedResidue (B : ℕ) (p : G) (hp : 0 < gnorm p) (hpB : gnorm p ≤ B) (offset : G) :
    Fin B :=
  ⟨resIndex (-gModMk p offset), (resIndex_lt ((gnorm_pos_iff _).mp hp) _).trans_le hpB⟩

lemma forcedResidue_lt (B : ℕ) (p : G) (hp : 0 < gnorm p) (hpB : gnorm p ≤ B) (offset : G) :
    (forcedResidue B p hp hpB offset).val < gnorm p :=
  resIndex_lt ((gnorm_pos_iff _).mp hp) _

lemma divisor_test_iff_forcedResidue (B : ℕ) (p : G) (hp : 0 < gnorm p) (hpB : gnorm p ≤ B)
    (offset : G) (z : Fin B) (hz : z.val < gnorm p) :
    p ∣ liftDigit p z.val + offset ↔ z = forcedResidue B p hp hpB offset := by
  rw [residue_offset_divisibility _ _ _ (mk_lift p z.val)]
  constructor
  · intro h
    exact Fin.ext ((index_digit hz).symm.trans (congrArg resIndex h))
  · rintro rfl
    exact digit_index ((gnorm_pos_iff _).mp hp) _

theorem uniform_divisor_word_average {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (B : ℕ) (p : ι → G) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (label : τ → ι) (offset : τ → G) (R : ℝ) (G₁ : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if (p (label t) : G) ∣ liftDigit (p (label t)) (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (gnorm (p (label t)) : ℝ)⁻¹)) * G₁ z) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * G₁ z) := by
  apply FiniteLaw.average_congr_on_support
  intro z hz
  have hs := (uniformResidueLaw_independent_support B (fun i => gnorm (p i)) hp hpB z).mp hz
  have he (t : τ) := divisor_test_iff_forcedResidue B (p (label t)) (hp _) (hpB _)
    (offset t) (z (label t)) (hs (label t))
  simp only [he]

abbrev ColumnPrimeCoordinate {J : ℕ} (P : Fin J → Finset G) := Σ j, P j

def tupleSlotLabel {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (t : Fin R × Fin J) : ColumnPrimeCoordinate P :=
  ⟨t.2, w t.2 t.1⟩

section MBoundsLitCommonOrigin

open Finset
open scoped Classical

theorem lit_consistency_common_origin {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i)) (hinj : Function.Injective p)
    (hpB : ∀ i, gnorm (p i) ≤ B) (L : Finset τ) (label : τ → ι) (offset : τ → G)
    (base : ι → Fin B)
    (hL : LitConsistent L label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t))) :
    ∃ n : G, ∀ t ∈ L, (p (label t) : G) ∣ n + offset t := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => IsCoprime (p i) (p j)) := by
    intro i j hij
    exact (coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let target (t : τ) := forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t)
  let r (i : ι) : GMod (p i) := resDigit (p i) (litForcedTarget L label target base i).val
  obtain ⟨n, hn⟩ := exists_common_integer_residue p hcop r
  refine ⟨n, ?_⟩
  intro t ht
  apply (residue_offset_divisibility (r (label t)) n (offset t) (hn _)).mpr
  change resDigit (p (label t)) (litForcedTarget L label target base (label t)).val = _
  rw [litForcedTarget_at L label target base hL t ht]
  exact digit_index (hprime _).ne_zero _

end MBoundsLitCommonOrigin
