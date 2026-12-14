import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.PrimeFamily
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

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


def gcode (p z : G) : ZMod (gnorm p) := (resIndex (gModMk p z) : ZMod (gnorm p))

lemma code_digit {p : G} (hp : p ≠ 0) (k : ℕ) :
    (resIndex (resDigit p k) : ZMod (gnorm p)) = k := by
  rw [resDigit, dif_pos hp, resIndex, dif_pos hp, Equiv.apply_symm_apply]
  exact ZMod.natCast_mod _ _

lemma decode_code {p : G} (hp : p ≠ 0) (z : G) :
    resDigit p (gcode p z).val = gModMk p z := by
  rw [gcode, ZMod.val_natCast_of_lt (resIndex_lt hp _), digit_index hp]

lemma gcode_eq_iff {p : G} (hp : p ≠ 0) (z w : G) :
    gcode p z = gcode p w ↔ p ∣ z - w := by
  rw [← gModMk_eq_iff]
  exact ⟨fun h => by rw [← decode_code hp z, ← decode_code hp w, h],
    fun h => by rw [gcode, gcode, h]⟩

def primeAt (P : Finset G) (i : Fin (Fintype.card P)) : G :=
  ((Fintype.equivFin P).symm i).val

def primeResidueModuli (P : Finset G) (i : Fin (Fintype.card P)) : ℕ :=
  gnorm (primeAt P i)

def primeCode (P : Finset G) (n : G) (i : Fin (Fintype.card P)) : ZMod (primeResidueModuli P i) :=
  gcode (primeAt P i) n

def primeLiteralCoordinate (P : Finset G) {n : ℕ}
    (literal : Fin n → P × G) : Fin n → Fin (Fintype.card P) :=
  fun i => (Fintype.equivFin P) (literal i).1

def primeLiteralTest (P : Finset G) {n : ℕ}
    (literal : Fin n → P × G) (i : Fin n)
    (z : ZMod (primeResidueModuli P (primeLiteralCoordinate P literal i))) : Bool :=
  decide (z = primeCode P (-(literal i).2) (primeLiteralCoordinate P literal i))

lemma primeLiteral_integer_input (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {n : ℕ} (literal : Fin n → P × G) (a : G) (i : Fin n) :
    residueCircuitInputs (primeResidueModuli P) (primeLiteralCoordinate P literal)
      (primeLiteralTest P literal) (primeCode P a) i =
      decide ((literal i).1.val ∣ a + (literal i).2) := by
  unfold residueCircuitInputs primeLiteralTest primeCode
  simp only [decide_eq_decide]
  apply (gcode_eq_iff (p := primeAt P (primeLiteralCoordinate P literal i))
    (hp _ ((Fintype.equivFin P).symm _).property).ne_zero a _).trans
  simp only [primeAt, primeLiteralCoordinate, Equiv.symm_apply_apply, sub_neg_eq_add]

lemma primeAt_prime (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p)
    (i : Fin (Fintype.card P)) : IsPrimaryPrime (primeAt P i) :=
  hP _ ((Fintype.equivFin P).symm i).property

lemma primeAt_coprime (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) :
    Pairwise (fun i j => IsCoprime (primeAt P i) (primeAt P j)) := by
  intro i j hij
  apply (coprime_primes (primeAt_prime P hP i) (primeAt_prime P hP j)).mpr
  intro he
  exact hij ((Fintype.equivFin P).symm.injective (Subtype.ext he))

section MBoundsPrimeCoordinates

open Finset
open scoped Classical

local instance canonicalPrime_neZero {h : G} {J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (primeResidueModuli (data.P ∪ data.Q) i) :=
  ⟨Nat.ne_of_gt (data.prime ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).pos⟩

lemma ProhibitedPrimeFamily.residue_average_canonical {h : G} {J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (F : (∀ i, ZMod (primeResidueModuli (data.P ∪ data.Q) i)) → ℝ) :
    (data.residueLaw B hB).average
      (fun x => F (fun i => (x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val)) =
      uniformAverage F := by
  unfold ProhibitedPrimeFamily.residueLaw
  rw [FiniteLaw.independent_average_reindex (Fintype.equivFin ↥(data.P ∪ data.Q)).symm]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact uniformResidue_product_average B (primeResidueModuli (data.P ∪ data.Q))
    (fun i => (data.prime _).pos) (fun i => hB _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property) F

lemma ProhibitedPrimeFamily.canonical_origin {h : G} {J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (x : ↥(data.P ∪ data.Q) → Fin B) :
    primeCode (data.P ∪ data.Q) (data.residueOrigin x) =
      (fun i => ((x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
        ZMod (primeResidueModuli (data.P ∪ data.Q) i))) := by
  funext i
  let p := (Fintype.equivFin ↥(data.P ∪ data.Q)).symm i
  change gcode p.val (data.residueOrigin x) = ((x p).val : ZMod (gnorm p.val))
  rw [gcode, data.residueOrigin_spec x p, code_digit (data.prime p).ne_zero]

end MBoundsPrimeCoordinates
