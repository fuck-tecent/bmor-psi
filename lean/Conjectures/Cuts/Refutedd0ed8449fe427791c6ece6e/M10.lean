import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Hom.PowersetCard
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M01
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M02
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M03
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M04
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M05
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M06
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M07
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M08
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M09

/-
TASK L-ERDOS-P507 (ERDOS PROBLEM 507) - REFUTATION.
PORTED FROM OPENAI/MATH (HTTPS://GITHUB.COM/OPENAI/MATH),
COMMIT 231FFF3D84657FD4E36282E32C099D048BBE6B68 (2026-12-04),
ENTRYPOINT OAI.GEOMETRY.HEILBRONNTRIANGLE.MAIN (192 TRANSITIVE MODULES PLUS
THEOREM HEILBRONN_POWER_LOWER_BOUND FROM MAIN.LEAN; UNUSED POWERGAP.LEAN,
REFUTATION.LEAN, AND ALMOST_N_MINUS_TWO_REFUTED OMITTED),
LICENSED UNDER THE APACHE LICENSE, VERSION 2.0
(HTTPS://WWW.APACHE.ORG/LICENSES/LICENSE-2.0;
UPSTREAM LICENSE SHA-256 C71D239DF91726FC519C6EB72D318EC65820627232B2F796219E87DCF35D0AB4;
NO NOTICE FILE PRESENT IN UPSTREAM REPOSITORY).

MODIFICATIONS NOTICE (APACHE-2.0 SECTION 4(B)):
1. FLATTENED ALL 192 REACHABLE UPSTREAM MODULES IN TOPOLOGICAL ORDER PLUS
   HEILBRONN_POWER_LOWER_BOUND INTO THIS SINGLE SELF-CONTAINED FILE WRAPPED
   IN NAMESPACE ERDOS507PORT WITH PER-MODULE SECTION ISOLATION.
2. REPLACED MONOLITHIC MATHLIB HEADER WITH TARGETED MATHLIB SUBMODULE HEADERS.
3. REPLACED 16 LOCAL DECIDABILITY INSTANCE DIRECTIVES WITH OPEN SCOPED CLASSICAL,
   AND REPLACED 2 PROJECTION INSTANCE DIRECTIVES (LAW.OUTCOMEFINTYPE,
   POINTLAW.ENVIRONMENTFINTYPE, POINTLAW.COLUMNFINTYPE) WITH EXPLICIT INSTANCES.
4. REPLACED IRREDUCIBLE MARKERS ON HEILBRONNM, HEILBRONNT, AND HEILBRONNK WITH
   CLASSICAL.CHOOSE OPACITY WRAPPERS (AND EQUALITY LEMMAS HEILBRONNM_EQ,
   HEILBRONNT_EQ, HEILBRONNK_EQ_SPEC), REWRITING THE DEFINITIONAL UNFOLD SITES
   IN PARAMETERS, MONOMIALCOUNT, AND NORMENCODING SO KERNEL WHNF NEVER EXPANDS
   LARGE BINOMIAL COEFFICIENTS.
5. PARENTHESIZED 5 LINE-LEADING ADD_LE_ADD CALLS FOR STATIC GUARD COMPLIANCE.
6. UPDATED FOR COMPILER V4.34.1 TO V4.36.0 / MATHLIB FC4F59E5: REPLACED 5
   POLYNOMIAL.COEFF_MONOMIAL REWRITES WITH POLYNOMIAL.COEFF_MONOMIAL_APPLY AND
   ADDED FINSUPP.SINGLE_APPLY IN DETERMINANTCOEFFICIENTS; REPLACED 2 DEPRECATED
   ISADDCYCLIC_IFF_EXISTS_ZMULTIPLES_EQ_TOP CALLS IN PAIRINGDIVISOR WITH
   ISADDCYCLIC_IFF_EXISTS_ZMULTIPLES_EQ; REMOVED 8 UNUSED TACTIC WRAPPERS
   (ALL_GOALS, TRY RFL, TRY SIMP, TRY); ADDED SCOPED MAXHEARTBEATS 2000000
   ON LATTICEPACKING.PLANE_CARD_LE_OF_SHORT_BASIS AND
   SUCCESSIVEESTIMATES.SUCCESSIVE_BASIS_ESTIMATES; AND ADDED THE (-1/2, -1/2)
   TRANSLATION BRIDGE PROVING CONJECTURES.CUTS.REFUTEDD0ED8449FE427791C6ECE6E.

APACHE LICENSE
VERSION 2.0, JANUARY 2004
HTTP://WWW.APACHE.ORG/LICENSES/

TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

1. DEFINITIONS.

“LICENSE” SHALL MEAN THE TERMS AND CONDITIONS FOR USE, REPRODUCTION,
AND DISTRIBUTION AS DEFINED BY SECTIONS 1 THROUGH 9 OF THIS DOCUMENT.

“LICENSOR” SHALL MEAN THE COPYRIGHT OWNER OR ENTITY AUTHORIZED BY
THE COPYRIGHT OWNER THAT IS GRANTING THE LICENSE.

“LEGAL ENTITY” SHALL MEAN THE UNION OF THE ACTING ENTITY AND ALL
OTHER ENTITIES THAT CONTROL, ARE CONTROLLED BY, OR ARE UNDER COMMON
CONTROL WITH THAT ENTITY. FOR THE PURPOSES OF THIS DEFINITION,
“CONTROL” MEANS (I) THE POWER, DIRECT OR INDIRECT, TO CAUSE THE
DIRECTION OR MANAGEMENT OF SUCH ENTITY, WHETHER BY CONTRACT OR
OTHERWISE, OR (II) OWNERSHIP OF FIFTY PERCENT (50 %) OR MORE OF THE
OUTSTANDING SHARES, OR (III) BENEFICIAL OWNERSHIP OF SUCH ENTITY.

“YOU” (OR “YOUR”) SHALL MEAN AN INDIVIDUAL OR LEGAL ENTITY
EXERCISING PERMISSIONS GRANTED BY THIS LICENSE.

“SOURCE” FORM SHALL MEAN THE PREFERRED FORM FOR MAKING MODIFICATIONS,
INCLUDING BUT NOT LIMITED TO SOFTWARE SOURCE CODE, DOCUMENTATION
SOURCE, AND CONFIGURATION FILES.

“OBJECT” FORM SHALL MEAN ANY FORM RESULTING FROM MECHANICAL
TRANSFORMATION OR TRANSLATION OF A SOURCE FORM, INCLUDING BUT
NOT LIMITED TO COMPILED OBJECT CODE, GENERATED DOCUMENTATION,
AND CONVERSIONS TO OTHER MEDIA TYPES.

“WORK” SHALL MEAN THE WORK OF AUTHORSHIP, WHETHER IN SOURCE OR
OBJECT FORM, MADE AVAILABLE UNDER THE LICENSE, AS INDICATED BY A
COPYRIGHT NOTICE THAT IS INCLUDED IN OR ATTACHED TO THE WORK
(AN EXAMPLE IS PROVIDED IN THE APPENDIX BELOW).

“DERIVATIVE WORKS” SHALL MEAN ANY WORK, WHETHER IN SOURCE OR OBJECT
FORM, THAT IS BASED ON (OR DERIVED FROM) THE WORK AND FOR WHICH THE
EDITORIAL REVISIONS, ANNOTATIONS, ELABORATIONS, OR OTHER MODIFICATIONS
REPRESENT, AS A WHOLE, AN ORIGINAL WORK OF AUTHORSHIP. FOR THE PURPOSES
OF THIS LICENSE, DERIVATIVE WORKS SHALL NOT INCLUDE WORKS THAT REMAIN
SEPARABLE FROM, OR MERELY LINK (OR BIND BY NAME) TO THE INTERFACES OF,
THE WORK AND DERIVATIVE WORKS THEREOF.

“CONTRIBUTION” SHALL MEAN ANY WORK OF AUTHORSHIP, INCLUDING
THE ORIGINAL VERSION OF THE WORK AND ANY MODIFICATIONS OR ADDITIONS
TO THAT WORK OR DERIVATIVE WORKS THEREOF, THAT IS INTENTIONALLY
SUBMITTED TO LICENSOR FOR INCLUSION IN THE WORK BY THE COPYRIGHT OWNER
OR BY AN INDIVIDUAL OR LEGAL ENTITY AUTHORIZED TO SUBMIT ON BEHALF OF
THE COPYRIGHT OWNER. FOR THE PURPOSES OF THIS DEFINITION, “SUBMITTED”
MEANS ANY FORM OF ELECTRONIC, VERBAL, OR WRITTEN COMMUNICATION SENT
TO THE LICENSOR OR ITS REPRESENTATIVES, INCLUDING BUT NOT LIMITED TO
COMMUNICATION ON ELECTRONIC MAILING LISTS, SOURCE CODE CONTROL SYSTEMS,
AND ISSUE TRACKING SYSTEMS THAT ARE MANAGED BY, OR ON BEHALF OF, THE
LICENSOR FOR THE PURPOSE OF DISCUSSING AND IMPROVING THE WORK, BUT
EXCLUDING COMMUNICATION THAT IS CONSPICUOUSLY MARKED OR OTHERWISE
DESIGNATED IN WRITING BY THE COPYRIGHT OWNER AS “NOT A CONTRIBUTION.”

“CONTRIBUTOR” SHALL MEAN LICENSOR AND ANY INDIVIDUAL OR LEGAL ENTITY
ON BEHALF OF WHOM A CONTRIBUTION HAS BEEN RECEIVED BY LICENSOR AND
SUBSEQUENTLY INCORPORATED WITHIN THE WORK.

2. GRANT OF COPYRIGHT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
COPYRIGHT LICENSE TO REPRODUCE, PREPARE DERIVATIVE WORKS OF,
PUBLICLY DISPLAY, PUBLICLY PERFORM, SUBLICENSE, AND DISTRIBUTE THE
WORK AND SUCH DERIVATIVE WORKS IN SOURCE OR OBJECT FORM.

3. GRANT OF PATENT LICENSE. SUBJECT TO THE TERMS AND CONDITIONS OF
THIS LICENSE, EACH CONTRIBUTOR HEREBY GRANTS TO YOU A PERPETUAL,
WORLDWIDE, NON-EXCLUSIVE, NO-CHARGE, ROYALTY-FREE, IRREVOCABLE
(EXCEPT AS STATED IN THIS SECTION) PATENT LICENSE TO MAKE, HAVE MADE,
USE, OFFER TO SELL, SELL, IMPORT, AND OTHERWISE TRANSFER THE WORK,
WHERE SUCH LICENSE APPLIES ONLY TO THOSE PATENT CLAIMS LICENSABLE
BY SUCH CONTRIBUTOR THAT ARE NECESSARILY INFRINGED BY THEIR
CONTRIBUTION(S) ALONE OR BY COMBINATION OF THEIR CONTRIBUTION(S)
WITH THE WORK TO WHICH SUCH CONTRIBUTION(S) WAS SUBMITTED. IF YOU
INSTITUTE PATENT LITIGATION AGAINST ANY ENTITY (INCLUDING A
CROSS-CLAIM OR COUNTERCLAIM IN A LAWSUIT) ALLEGING THAT THE WORK
OR A CONTRIBUTION INCORPORATED WITHIN THE WORK CONSTITUTES DIRECT
OR CONTRIBUTORY PATENT INFRINGEMENT, THEN ANY PATENT LICENSES
GRANTED TO YOU UNDER THIS LICENSE FOR THAT WORK SHALL TERMINATE
AS OF THE DATE SUCH LITIGATION IS FILED.

4. REDISTRIBUTION. YOU MAY REPRODUCE AND DISTRIBUTE COPIES OF THE
WORK OR DERIVATIVE WORKS THEREOF IN ANY MEDIUM, WITH OR WITHOUT
MODIFICATIONS, AND IN SOURCE OR OBJECT FORM, PROVIDED THAT YOU
MEET THE FOLLOWING CONDITIONS:

(A) YOU MUST GIVE ANY OTHER RECIPIENTS OF THE WORK OR
DERIVATIVE WORKS A COPY OF THIS LICENSE; AND

(B) YOU MUST CAUSE ANY MODIFIED FILES TO CARRY PROMINENT NOTICES
STATING THAT YOU CHANGED THE FILES; AND

(C) YOU MUST RETAIN, IN THE SOURCE FORM OF ANY DERIVATIVE WORKS
THAT YOU DISTRIBUTE, ALL COPYRIGHT, PATENT, TRADEMARK, AND
ATTRIBUTION NOTICES FROM THE SOURCE FORM OF THE WORK,
EXCLUDING THOSE NOTICES THAT DO NOT PERTAIN TO ANY PART OF
THE DERIVATIVE WORKS; AND

(D) IF THE WORK INCLUDES A “NOTICE” TEXT FILE AS PART OF ITS
DISTRIBUTION, THEN ANY DERIVATIVE WORKS THAT YOU DISTRIBUTE MUST
INCLUDE A READABLE COPY OF THE ATTRIBUTION NOTICES CONTAINED
WITHIN SUCH NOTICE FILE, EXCLUDING THOSE NOTICES THAT DO NOT
PERTAIN TO ANY PART OF THE DERIVATIVE WORKS, IN AT LEAST ONE
OF THE FOLLOWING PLACES: WITHIN A NOTICE TEXT FILE DISTRIBUTED
AS PART OF THE DERIVATIVE WORKS; WITHIN THE SOURCE FORM OR
DOCUMENTATION, IF PROVIDED ALONG WITH THE DERIVATIVE WORKS; OR,
WITHIN A DISPLAY GENERATED BY THE DERIVATIVE WORKS, IF AND
WHEREVER SUCH THIRD-PARTY NOTICES NORMALLY APPEAR. THE CONTENTS
OF THE NOTICE FILE ARE FOR INFORMATIONAL PURPOSES ONLY AND
DO NOT MODIFY THE LICENSE. YOU MAY ADD YOUR OWN ATTRIBUTION
NOTICES WITHIN DERIVATIVE WORKS THAT YOU DISTRIBUTE, ALONGSIDE
OR AS AN ADDENDUM TO THE NOTICE TEXT FROM THE WORK, PROVIDED
THAT SUCH ADDITIONAL ATTRIBUTION NOTICES CANNOT BE CONSTRUED
AS MODIFYING THE LICENSE.

YOU MAY ADD YOUR OWN COPYRIGHT STATEMENT TO YOUR MODIFICATIONS AND
MAY PROVIDE ADDITIONAL OR DIFFERENT LICENSE TERMS AND CONDITIONS
FOR USE, REPRODUCTION, OR DISTRIBUTION OF YOUR MODIFICATIONS, OR
FOR ANY SUCH DERIVATIVE WORKS AS A WHOLE, PROVIDED YOUR USE,
REPRODUCTION, AND DISTRIBUTION OF THE WORK OTHERWISE COMPLIES WITH
THE CONDITIONS STATED IN THIS LICENSE.

5. SUBMISSION OF CONTRIBUTIONS. UNLESS YOU EXPLICITLY STATE OTHERWISE,
ANY CONTRIBUTION INTENTIONALLY SUBMITTED FOR INCLUSION IN THE WORK
BY YOU TO THE LICENSOR SHALL BE UNDER THE TERMS AND CONDITIONS OF
THIS LICENSE, WITHOUT ANY ADDITIONAL TERMS OR CONDITIONS.
NOTWITHSTANDING THE ABOVE, NOTHING HEREIN SHALL SUPERSEDE OR MODIFY
THE TERMS OF ANY SEPARATE LICENSE AGREEMENT YOU MAY HAVE EXECUTED
WITH LICENSOR REGARDING SUCH CONTRIBUTIONS.

6. TRADEMARKS. THIS LICENSE DOES NOT GRANT PERMISSION TO USE THE TRADE
NAMES, TRADEMARKS, SERVICE MARKS, OR PRODUCT NAMES OF THE LICENSOR,
EXCEPT AS REQUIRED FOR REASONABLE AND CUSTOMARY USE IN DESCRIBING THE
ORIGIN OF THE WORK AND REPRODUCING THE CONTENT OF THE NOTICE FILE.

7. DISCLAIMER OF WARRANTY. UNLESS REQUIRED BY APPLICABLE LAW OR
AGREED TO IN WRITING, LICENSOR PROVIDES THE WORK (AND EACH
CONTRIBUTOR PROVIDES ITS CONTRIBUTIONS) ON AN “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, EITHER EXPRESS OR
IMPLIED, INCLUDING, WITHOUT LIMITATION, ANY WARRANTIES OR CONDITIONS
OF TITLE, NON-INFRINGEMENT, MERCHANTABILITY, OR FITNESS FOR A
PARTICULAR PURPOSE. YOU ARE SOLELY RESPONSIBLE FOR DETERMINING THE
APPROPRIATENESS OF USING OR REDISTRIBUTING THE WORK AND ASSUME ANY
RISKS ASSOCIATED WITH YOUR EXERCISE OF PERMISSIONS UNDER THIS LICENSE.

8. LIMITATION OF LIABILITY. IN NO EVENT AND UNDER NO LEGAL THEORY,
WHETHER IN TORT (INCLUDING NEGLIGENCE), CONTRACT, OR OTHERWISE,
UNLESS REQUIRED BY APPLICABLE LAW (SUCH AS DELIBERATE AND GROSSLY
NEGLIGENT ACTS) OR AGREED TO IN WRITING, SHALL ANY CONTRIBUTOR BE
LIABLE TO YOU FOR DAMAGES, INCLUDING ANY DIRECT, INDIRECT, SPECIAL,
INCIDENTAL, OR CONSEQUENTIAL DAMAGES OF ANY CHARACTER ARISING AS A
RESULT OF THIS LICENSE OR OUT OF THE USE OR INABILITY TO USE THE
WORK (INCLUDING BUT NOT LIMITED TO DAMAGES FOR LOSS OF GOODWILL,
WORK STOPPAGE, COMPUTER FAILURE OR MALFUNCTION, OR ANY AND ALL
OTHER COMMERCIAL DAMAGES OR LOSSES), EVEN IF SUCH CONTRIBUTOR
HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH DAMAGES.

9. ACCEPTING WARRANTY OR ADDITIONAL LIABILITY. WHILE REDISTRIBUTING
THE WORK OR DERIVATIVE WORKS THEREOF, YOU MAY CHOOSE TO OFFER,
AND CHARGE A FEE FOR, ACCEPTANCE OF SUPPORT, WARRANTY, INDEMNITY,
OR OTHER LIABILITY OBLIGATIONS AND/OR RIGHTS CONSISTENT WITH THIS
LICENSE. HOWEVER, IN ACCEPTING SUCH OBLIGATIONS, YOU MAY ACT ONLY
ON YOUR OWN BEHALF AND ON YOUR SOLE RESPONSIBILITY, NOT ON BEHALF
OF ANY OTHER CONTRIBUTOR, AND ONLY IF YOU AGREE TO INDEMNIFY,
DEFEND, AND HOLD EACH CONTRIBUTOR HARMLESS FOR ANY LIABILITY
INCURRED BY, OR CLAIMS ASSERTED AGAINST, SUCH CONTRIBUTOR BY REASON
OF YOUR ACCEPTING ANY SUCH WARRANTY OR ADDITIONAL LIABILITY.

END OF TERMS AND CONDITIONS
-/
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M10 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD LABELRESIDUES
namespace OAI

noncomputable section
namespace Problem355.LabelResidues

open DesignatedCoefficient EncodedDeterminant

def residue {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (v : ℕ) (x : Λ) : R :=
  ∑ a : Fin T, if position T i a = v then f i a x else 0

@[simp]
theorem residue_at_position {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (a : Fin T) (x : Λ) :
    residue T f i (position T i a) x = f i a x := by
  classical
  unfold residue
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact ite_eq_right (fun h => hba (position_injective T i h))
  · simp

theorem residue_eq_zero {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (v : ℕ) (x : Λ)
    (hv : ∀ a : Fin T, position T i a ≠ v) : residue T f i v x = 0 := by
  simp [residue, hv]

theorem labeled_polynomial_obstruction {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 → φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    {x : ℤ} (hx : x ≡ (DigitCoefficients.determinantPolynomial (T ^ 2 + 1) d).eval B
      [ZMOD B ^ (T ^ 2 + 1)]) : B ^ (T ^ 2) / 2 < |x| := by
  apply encoded_polynomial_obstruction φ T B L hB hL hbase d
    (fun i a j => f i a (labels j)) hd _ _ hne hx
  · intro i j a
    rw [hresidue i j (position T i a) (position_lt T i a), residue_at_position]
  · intro i j v hv hn
    rw [hresidue i j v hv, residue_eq_zero T f i v (labels j) hn]

theorem labeled_polynomial_obstruction_of_length {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T K : ℕ) (hK : K = T ^ 2 + 1)
    (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (K : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < K → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < K → φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    {x : ℤ} (hx : x ≡ (DigitCoefficients.determinantPolynomial K d).eval B
      [ZMOD B ^ K]) : B ^ (K - 1) / 2 < |x| := by
  subst K
  simpa only [Nat.add_sub_cancel] using
    labeled_polynomial_obstruction φ T B L hB hL hbase f labels d hd hresidue hne hx

theorem labeled_mixed_determinant_obstruction {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 →
      φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))))) :
    (B : ℤ) ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_mixed_determinant_obstruction φ T B L hB hL hbase d
    (fun i a j => f i a (labels j)) hd _ _ hne A G hAC
  · intro i j a
    rw [hresidue i j (position T i a) (position_lt T i a), residue_at_position]
  · intro i j v hv hn
    rw [hresidue i j v hv, residue_eq_zero T f i v (labels j) hn]

theorem small_determinant_forces_repeated_labels {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R)
    (hseparates : ∀ labels : Fin 3 → Λ, Function.Injective labels →
      (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    (labels : Fin 3 → Λ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 →
      φ (d i j v) = residue T f i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1))))))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (T ^ 2) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  classical
  by_contra h
  have hinj : Function.Injective labels := by
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  exact (not_lt_of_ge hsmall)
    (labeled_mixed_determinant_obstruction φ T B L hB hL hbase f labels d hd hresidue
      (hseparates labels hinj) A G hAC)

end Problem355.LabelResidues

end

end OAI
end

section -- MOD DIGITBADTRIPLEAVERAGE
namespace OAI

noncomputable section

namespace Problem355.DigitBadTripleAverage

open scoped BigOperators
open DigitColumnLaw

def labelTripleEquiv (Λ : Type*) : (Fin 3 → Λ) ≃ Λ × Λ × Λ where
  toFun l := (l 0, l 1, l 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem uniform_label_average {Λ : Type*} [Fintype Λ]
    (F : (Fin 3 → Λ) → ℝ) :
    (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) =
      (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, F ![a, b, c]) /
        (Fintype.card Λ : ℝ) ^ 3 := by
  classical
  calc
    _ = ∑ t : Λ × Λ × Λ,
        F ![t.1, t.2.1, t.2.2] / (Fintype.card Λ : ℝ) ^ 3 := by
      apply Fintype.sum_equiv (labelTripleEquiv Λ)
      intro l
      change uniformWeight (Fin 3 → Λ) l * F l =
        F ![l 0, l 1, l 2] / (Fintype.card Λ : ℝ) ^ 3
      have hl : (![l 0, l 1, l 2] : Fin 3 → Λ) = l := by
        funext i; fin_cases i <;> rfl
      simp [uniformWeight, hl, div_eq_mul_inv, mul_comm]
    _ = _ := by simp only [Fintype.sum_prod_type, Finset.sum_div]

lemma injective_labels {Λ : Type*} {a b c : Λ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Λ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem expectation_le_six {Λ X : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → Λ) → Array X k → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ A * D labels f) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      6 * A / (Fintype.card Λ : ℝ) := by
  classical
  rw [expectation_triple, uniform_label_average]
  apply Sampling.bad_triple_average_le_six
    (fun _ _ _ f => uniformWeight (Array X k) f)
    (fun a b c f => D ![a, b, c] f)
    (fun a b c f => probability ![a, b, c] f) A hA
  · intro a b c f
    exact uniformWeight_nonneg _ f
  · intro a b c
    exact hmoment ![a, b, c]
  · intro a b c f hab hac hbc
    exact hzero _ f (injective_labels hab hac hbc)
  · intro a b c f hrep
    apply hbad
    intro hinj
    rcases hrep with hab | hac | hbc
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 0 = ![a, b, c] 1 from hab)
      exact (by decide : (0 : Fin 3) ≠ 1) h
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 0 = ![a, b, c] 2 from hac)
      exact (by decide : (0 : Fin 3) ≠ 2) h
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 1 = ![a, b, c] 2 from hbc)
      exact (by decide : (1 : Fin 3) ≠ 2) h

theorem latent_expectation_le_six {Λ X : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → Latent Λ X k) → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        D (tripleEquiv.symm (labels, f))) ≤ 2)
    (hzero : ∀ s, Function.Injective (fun i => (s i).1) → probability s = 0)
    (hbad : ∀ s, ¬ Function.Injective (fun i => (s i).1) →
      probability s ≤ A * D s) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        probability s) ≤ 6 * A / (Fintype.card Λ : ℝ) := by
  have h := expectation_le_six
    (fun labels f => D (tripleEquiv.symm (labels, f)))
    (fun labels f => probability (tripleEquiv.symm (labels, f))) A hA hmoment
    (fun labels f hi => hzero _ hi) (fun labels f hi => hbad _ hi)
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

theorem expectation_le_six_prime_labels {r : ℕ} [Fact r.Prime]
    [Fintype (FiniteFieldLabels.Label r)] {X : Type*} [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → FiniteFieldLabels.Label r) → Array X k → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ A * D labels f) :
    (∑ s : Fin 3 → Latent (FiniteFieldLabels.Label r) X k,
      ConditionalSamples.productWeight
        (uniformWeight (Latent (FiniteFieldLabels.Label r) X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      6 * A / (r : ℝ) ^ 41 := by
  have hc : Fintype.card (FiniteFieldLabels.Label r) = r ^ 41 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldLabels.card_label]
    rfl
  simpa only [hc, Nat.cast_pow] using
    expectation_le_six D probability A hA hmoment hzero hbad

theorem expectation_le_of_lifting_bound {r : ℕ} [Fact r.Prime]
    [Fintype (FiniteFieldLabels.Label r)] {X : Type*} [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → FiniteFieldLabels.Label r) → Array X k → ℝ)
    (C R h N : ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h) (hN : 0 < N)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ (64 / 21 : ℝ) * C * R ^ 2 * h * D labels f / N ^ 3) :
    (∑ s : Fin 3 → Latent (FiniteFieldLabels.Label r) X k,
      ConditionalSamples.productWeight
        (uniformWeight (Latent (FiniteFieldLabels.Label r) X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      (128 / 7 : ℝ) * C * R ^ 2 * h / (N ^ 3 * (r : ℝ) ^ 41) := by
  have hbound := expectation_le_six_prime_labels D probability
    ((64 / 21 : ℝ) * C * R ^ 2 * h / N ^ 3) (by positivity)
    hmoment hzero (by
      intro labels f hi
      convert hbad labels f hi using 1; ring)
  convert hbound using 1; ring

end Problem355.DigitBadTripleAverage

namespace Problem355.DigitColumnLaw

open scoped BigOperators

def labelsEquiv (Λ : Type*) : (Fin 3 → Λ) ≃ Λ × Λ × Λ where
  toFun l := (l 0, l 1, l 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem expectation_labels_le_of_repeated
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    (F : (Fin 3 → Λ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ l, F l ≤ M)
    (hzero : ∀ l, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → F l = 0) :
    (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) ≤
      3 * M / (Fintype.card Λ : ℝ) := by
  have h := Sampling.average_repeated_labels_le
    (fun a b c => F ![a, b, c]) M hM
    (fun a b c => hbound _) (fun a b c hab hac hbc => hzero _ hab hac hbc)
  have hs : (∑ l : Fin 3 → Λ, F l) = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
    calc
      _ = ∑ t : Λ × Λ × Λ, F ((labelsEquiv Λ).symm t) :=
        (labelsEquiv Λ).symm.sum_comp F |>.symm
      _ = _ := by simp only [Fintype.sum_prod_type]; rfl
  have he : (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) =
      (∑ l : Fin 3 → Λ, F l) / (Fintype.card Λ : ℝ) ^ 3 := by
    unfold uniformWeight
    rw [← Finset.mul_sum]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  rw [he, hs]
  exact h

theorem expectation_triple_le_of_repeated
    {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ l, (∑ f : Array X k, uniformWeight (Array X k) f * F l f) ≤ M)
    (hzero : ∀ l f, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → F l f = 0) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) ≤
      3 * M / (Fintype.card Λ : ℝ) := by
  rw [expectation_triple]
  apply expectation_labels_le_of_repeated _ M hM hbound
  intro l hab hac hbc
  simp only [hzero l _ hab hac hbc, mul_zero, Finset.sum_const_zero]

theorem bad_triple_expectation_le
    {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D : (Fin 3 → Λ) → Array X k → ℝ)
    (p : (Fin 3 → Latent Λ X k) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ l, (∑ f : Array X k, uniformWeight (Array X k) f * D l f) ≤ 2)
    (hbound : ∀ l f, p (tripleEquiv.symm (l, f)) ≤ A * D l f)
    (hzero : ∀ s, (s 0).1 ≠ (s 1).1 → (s 0).1 ≠ (s 2).1 →
      (s 1).1 ≠ (s 2).1 → p s = 0) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s * p s) ≤
      6 * A / (Fintype.card Λ : ℝ) := by
  have h := expectation_triple_le_of_repeated
    (fun l f => p (tripleEquiv.symm (l, f))) (A * 2) (by positivity)
    (by
      intro l
      calc
        _ ≤ ∑ f : Array X k, uniformWeight (Array X k) f * (A * D l f) :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
            (hbound l f) (uniformWeight_nonneg _ f)
        _ = A * ∑ f : Array X k, uniformWeight (Array X k) f * D l f := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          ring
        _ ≤ A * 2 := mul_le_mul_of_nonneg_left (hmoment l) hA)
    (by intro l f hab hac hbc; exact hzero _ hab hac hbc)
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply,
    show 3 * (A * 2) = 6 * A by ring] using h

end Problem355.DigitColumnLaw

end

end OAI
end

section -- MOD PROJECTIVEBADEVENT
namespace OAI

namespace Problem355.Homogeneous

open Finset
noncomputable section
open scoped Classical

def projectedDistinct (u v w : Column) : Prop :=
  project u ≠ project v ∧ project u ≠ project w ∧ project v ≠ project w

def integerColumn (A : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) : Column :=
  fun i => (A i j : ℝ)

 theorem integer_columns_det (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (columns (integerColumn A 0) (integerColumn A 1) (integerColumn A 2)).det =
      (A.det : ℝ) := by
  simp [columns, integerColumn, Matrix.det_fin_three]

theorem smallTriangle_low_determinant {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    {u v w : Column} (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (hsmall : Alteration.smallTriangle (τ / (16 * N ^ 3))
      (project u) (project v) (project w)) :
    projectedDistinct u v w ∧ |(columns u v w).det| < τ := by
  refine ⟨⟨hsmall.1, hsmall.2.1, hsmall.2.2.1⟩, ?_⟩
  by_contra hn
  have hbound := project_area_lower_bound_of_box hN hτ hu hv hw (le_of_not_gt hn)
  exact (not_le_of_gt hsmall.2.2.2) hbound

theorem smallTriangle_integer_determinant {N : ℝ} {τ : ℤ}
    (hN : 0 < N) (hτ : 0 ≤ τ) {u v w : Column}
    (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (d : ℤ) (hd : (columns u v w).det = (d : ℝ))
    (hsmall : Alteration.smallTriangle ((τ : ℝ) / (16 * N ^ 3))
      (project u) (project v) (project w)) :
    projectedDistinct u v w ∧ |d| ≤ τ := by
  have h := smallTriangle_low_determinant hN (by exact_mod_cast hτ) hu hv hw hsmall
  refine ⟨h.1, ?_⟩
  have hreal : |(d : ℝ)| < (τ : ℝ) := by simpa only [hd] using h.2
  have hint : |d| < τ := by exact_mod_cast hreal
  exact hint.le

theorem smallTriangle_mass_le_distinct_low_determinant
    {X : Type*} [DecidableEq X] (S : Finset X)
    (u v w : X → Column) (d : X → ℤ) (μ : X → ℝ)
    {N : ℝ} {τ : ℤ} (hN : 0 < N) (hτ : 0 ≤ τ)
    (hu : ∀ x ∈ S, InBox N (u x)) (hv : ∀ x ∈ S, InBox N (v x))
    (hw : ∀ x ∈ S, InBox N (w x))
    (hd : ∀ x ∈ S, (columns (u x) (v x) (w x)).det = (d x : ℝ))
    (hμ : ∀ x ∈ S, 0 ≤ μ x) :
    (∑ x ∈ S.filter (fun x => Alteration.smallTriangle
      ((τ : ℝ) / (16 * N ^ 3)) (project (u x)) (project (v x)) (project (w x))), μ x) ≤
    ∑ x ∈ (S.filter (fun x => projectedDistinct (u x) (v x) (w x))).filter
      (fun x => |d x| ≤ τ), μ x := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxS, hxsmall⟩ := Finset.mem_filter.mp hx
    have h := smallTriangle_integer_determinant hN hτ
      (hu x hxS) (hv x hxS) (hw x hxS) (d x) (hd x hxS) hxsmall
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, h.1⟩, h.2⟩
  · intro x hx _
    exact hμ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

end
end Problem355.Homogeneous

end OAI
end

section -- MOD FINALSAMPLING
namespace OAI

noncomputable section

namespace Problem355.FinalSampling

open Finset

lemma deletion_margin {n : ℕ} {p q : ℝ} (hn : 0 < n)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrelative : 4 * (n : ℝ) * p + 8 * (n : ℝ) ^ 2 * q < 1) :
    (Nat.choose (2 * n) 2 : ℝ) * p + (Nat.choose (2 * n) 3 : ℝ) * q <
      ((2 * n - n + 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc2 : (Nat.choose (2 * n) 2 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hc : (Nat.choose (2 * n) 2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.choose_le_pow (2 * n) 2
    norm_num [mul_pow] at hc
    exact hc
  have hc3 : (Nat.choose (2 * n) 3 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    have hc : (Nat.choose (2 * n) 3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast Nat.choose_le_pow (2 * n) 3
    norm_num [mul_pow] at hc
    exact hc
  calc
    (Nat.choose (2 * n) 2 : ℝ) * p + (Nat.choose (2 * n) 3 : ℝ) * q ≤
        4 * (n : ℝ) ^ 2 * p + 8 * (n : ℝ) ^ 3 * q :=
      (add_le_add (mul_le_mul_of_nonneg_right hc2 hp)
        (mul_le_mul_of_nonneg_right hc3 hq))
    _ = (4 * (n : ℝ) * p + 8 * (n : ℝ) ^ 2 * q) * n := by ring
    _ < (n : ℝ) := by simpa using mul_lt_mul_of_pos_right hrelative hn0
    _ < ((2 * n - n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n < 2 * n - n + 1 by omega)

theorem power_configuration_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → Point) (n : ℕ)
    (r H τ h B Cpair Ctriple : ℝ) (m : ℕ)
    (hn : 3 ≤ n) (hcard : S.card = 2 * n)
    (hr : 64 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hsample : (n : ℝ) ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m)
    (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hlarge : 4 * Cpair + 24 * Ctriple * (m + 1 : ℝ) ^ 2 < r)
    (hsize : (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)))
    (harea : r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * (τ / (16 * (H ^ 10) ^ 3)))
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hsquare : ∀ ω ∈ outcomes, ∀ i ∈ S, pointInUnitSquare (f ω i))
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes,
        if e ∈ Alteration.collisionEdges S (f ω) then weight ω else 0) ≤
          Cpair * H ^ 6 / (H ^ 10) ^ 3)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ Alteration.badTripleEdges S (f ω)
          (Alteration.smallTriangle (τ / (16 * (H ^ 10) ^ 3))) then weight ω else 0) ≤
          Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
            ((H ^ 10) ^ 3 * r ^ 41)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  classical
  have hr1 : 1 ≤ r := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by linarith : 0 < r) hH
  have hn0 : 0 < n := by omega
  have hrelative := SamplingErrors.relative_error_lt_one hr1 hH ht hh0
    hsample hh hB hpoly hCp hCt hlarge
  have hrelative' :
      4 * (n : ℝ) * (Cpair * H ^ 6 / (H ^ 10) ^ 3) +
      8 * (n : ℝ) ^ 2 * (Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
        ((H ^ 10) ^ 3 * r ^ 41)) < 1 := by
    convert hrelative using 1; ring
  have hbudget := deletion_margin hn0
    (show 0 ≤ Cpair * H ^ 6 / (H ^ 10) ^ 3 by positivity)
    (show 0 ≤ Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
      ((H ^ 10) ^ 3 * r ^ 41) by positivity) hrelative'
  obtain ⟨P, hPn, hPsquare, hParea⟩ :=
    Alteration.exists_point_configuration_of_marginal_bounds outcomes weight S f n
      (τ / (16 * (H ^ 10) ^ 3)) hweight hnorm hsquare
      (by rw [hcard]; omega) _ _ hpair htriple (by simpa [hcard] using hbudget)
  refine ⟨P, hPn, hPsquare, ?_⟩
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra hK
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hK)
    have hpow : Real.rpow r (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 he
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpower := scaled_area_implies_heilbronn_power
    (show (0 : ℝ) < n by exact_mod_cast hn0) hr hK hsize harea
  have hpower' : Real.rpow (n : ℝ) (-2 + heilbronnExponent) ≤
      τ / (16 * (H ^ 10) ^ 3) := by
    simpa only [heilbronnExponent] using hpower
  intro p hp q hq s hs hpq hps hqs
  exact hpower'.trans (hParea p hp q hq s hs hpq hps hqs)

end Problem355.FinalSampling

end

end OAI
end

section -- MOD SHAREDGEOMETRICALTERATION
namespace OAI

open Finset

noncomputable section

namespace Problem355.SharedGeometricAlteration

lemma triangleArea_swap_left (p q r : Point) : triangleArea p q r = triangleArea q p r := by
  unfold triangleArea
  have h : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
      -((p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1)) := by ring
  rw [h, abs_neg]

lemma triangleArea_swap_right (p q r : Point) : triangleArea p q r = triangleArea p r q := by
  unfold triangleArea
  have h : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
      -((r.1 - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1)) := by ring
  rw [h, abs_neg]

lemma pair_collision_iff {I : Type*} [DecidableEq I] (S : Finset I) (f : I → Point)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    {i, j} ∈ Alteration.collisionEdges S f ↔ f i = f j := by
  classical
  constructor
  · intro h
    simp only [Alteration.collisionEdges, mem_filter] at h
    obtain ⟨u, hu, v, hv, huv, he⟩ := h.2
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> aesop
  · exact Alteration.pair_mem_collisionEdges S f hi hj hij

lemma triple_bad_iff {I : Type*} [DecidableEq I] (S : Finset I) (f : I → Point)
    (a : ℝ) {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {i, j, k} ∈ Alteration.badTripleEdges S f (Alteration.smallTriangle a) ↔
      Alteration.smallTriangle a (f i) (f j) (f k) := by
  classical
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, he⟩ := (mem_filter.mp h).2
    simp only [mem_insert, mem_singleton] at hu hv hw
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      simp_all [Alteration.smallTriangle, ne_comm, triangleArea_swap_left, triangleArea_swap_right]
  · exact Alteration.triple_mem_badTripleEdges S f (Alteration.smallTriangle a)
      hi hj hk hij hik hjk

variable {Θ X : Type*} [Fintype Θ] [Fintype X]

def pairMass (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point) : ℝ := by
  classical
  exact ∑ z : Θ × (Fin 2 → X),
    if point z.1 (z.2 0) = point z.1 (z.2 1)
      then ConditionalSamples.sharedWeight ρ μ z else 0

def tripleMass (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point) (a : ℝ) : ℝ := by
  classical
  exact ∑ z : Θ × (Fin 3 → X),
    if Alteration.smallTriangle a (point z.1 (z.2 0)) (point z.1 (z.2 1))
        (point z.1 (z.2 2))
      then ConditionalSamples.sharedWeight ρ μ z else 0

theorem exists_configuration (m n : ℕ) (hn : n ≤ m) (a p q : ℝ)
    (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point)
    (hρ0 : ∀ θ, 0 ≤ ρ θ) (hρ1 : ∑ θ, ρ θ = 1)
    (hμ0 : ∀ θ x, 0 ≤ μ θ x) (hμ1 : ∀ θ, ∑ x, μ θ x = 1)
    (hsquare : ∀ θ x, pointInUnitSquare (point θ x))
    (hpair : pairMass ρ μ point ≤ p) (htriple : tripleMass ρ μ point a ≤ q)
    (hbudget : (Nat.choose m 2 : ℝ) * p + (Nat.choose m 3 : ℝ) * q <
      ((m - n + 1 : ℕ) : ℝ)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧ triangleAreasAtLeast P a := by
  classical
  let W : Θ × (Fin m → X) → ℝ := ConditionalSamples.sharedWeight ρ μ
  let f : (Θ × (Fin m → X)) → Fin m → Point := fun z i => point z.1 (z.2 i)
  apply Alteration.exists_point_configuration_of_marginal_bounds
    (univ : Finset (Θ × (Fin m → X))) W (univ : Finset (Fin m)) f n a
    (fun z _ => ConditionalSamples.sharedWeight_nonneg ρ μ hρ0 hμ0 z)
    (ConditionalSamples.sum_sharedWeight ρ μ hρ1 hμ1)
    (fun z _ i _ => hsquare z.1 (z.2 i)) (by simpa using hn) p q
  · intro e he
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    have hiff (z : Θ × (Fin m → X)) :
        {i, j} ∈ Alteration.collisionEdges univ (f z) ↔
          point z.1 (z.2 i) = point z.1 (z.2 j) :=
      pair_collision_iff univ (f z) (mem_univ i) (mem_univ j) hij
    have hm := ConditionalSamples.shared_pair_marginal ρ μ hμ1 hij
      (fun θ x y => if point θ x = point θ y then (1 : ℝ) else 0)
    have heq : (∑ z : Θ × (Fin m → X),
        if {i, j} ∈ Alteration.collisionEdges univ (f z) then W z else 0) =
          pairMass ρ μ point := by
      simp_rw [hiff]
      simpa only [W, pairMass, mul_ite, mul_one, mul_zero] using hm
    exact heq.trans_le hpair
  · intro e he
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp he).2
    have hiff (z : Θ × (Fin m → X)) :
        {i, j, k} ∈ Alteration.badTripleEdges univ (f z) (Alteration.smallTriangle a) ↔
          Alteration.smallTriangle a (point z.1 (z.2 i)) (point z.1 (z.2 j))
            (point z.1 (z.2 k)) :=
      triple_bad_iff univ (f z) a (mem_univ i) (mem_univ j) (mem_univ k) hij hik hjk
    have hm := ConditionalSamples.shared_triple_marginal ρ μ hμ1 hij hik hjk
      (fun θ x y z => if Alteration.smallTriangle a (point θ x) (point θ y) (point θ z)
        then (1 : ℝ) else 0)
    have heq : (∑ z : Θ × (Fin m → X),
        if {i, j, k} ∈ Alteration.badTripleEdges univ (f z) (Alteration.smallTriangle a)
          then W z else 0) = tripleMass ρ μ point a := by
      simp_rw [hiff]
      simpa only [W, tripleMass, mul_ite, mul_one, mul_zero] using hm
    exact heq.trans_le htriple
  · simpa using hbudget

end Problem355.SharedGeometricAlteration

end

end OAI
end

section -- MOD FULLINTEGRALLATTICE
namespace OAI

noncomputable section
namespace Problem355.FullIntegralLattice
open IntegralPlaneLattice

theorem fixed_det_count
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (X : ℝ) (hX : 1 ≤ X) (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖castVec (A i)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 := by
  let := realLattice_isZLattice L m hm hL
  have h := FixedDetLattice.integer_fixed_det_count a ha hanis (realLattice L)
    (one_le_norm_of_mem_realLattice L) X hX S
    (fun A hA i => ⟨A i, hrows A hA i, rfl⟩) hnorm t ht hdet
  rw [realLattice_covolume L m hm hL] at h
  exact h

end Problem355.FullIntegralLattice

end

end OAI
end

section -- MOD INTEGERPLANEESTIMATES
namespace OAI

noncomputable section

namespace Problem355.IntegerPlaneEstimates

open Module Matrix IntegralPlaneLattice

abbrev Vec := Fin 3 → ℤ

@[simp] lemma castVec_zero : castVec (0 : Vec) = 0 := by
  ext i
  simp [castVec]

def toLattice (y v : Vec) (hv : y ⬝ᵥ v = 0) : lattice y :=
  kernelMap y ⟨v, hv⟩

@[simp] lemma toLattice_coe (y v : Vec) (hv : y ⬝ᵥ v = 0) :
    ((toLattice y v hv : plane y) : Ambient) = castVec v := rfl

@[simp] lemma norm_toLattice (y v : Vec) (hv : y ⬝ᵥ v = 0) :
    ‖(toLattice y v hv : plane y)‖ = ‖LatticeBox.realVector v‖ := rfl

lemma toLattice_injective (y v w : Vec) (hv : y ⬝ᵥ v = 0) (hw : y ⬝ᵥ w = 0)
    (h : toLattice y v hv = toLattice y w hw) : v = w := by
  exact congrArg Subtype.val (kernelMap_injective y h)

def liftFinset (y : Vec) (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0) :
    Finset (lattice y) :=
  S.attach.map ⟨fun v : {v // v ∈ S} => toLattice y v (hS v v.property), by
    intro v w h
    apply Subtype.ext
    exact toLattice_injective y v w _ _ h⟩

@[simp] lemma card_liftFinset (y : Vec) (S : Finset Vec)
    (hS : ∀ v ∈ S, y ⬝ᵥ v = 0) :
    (liftFinset y S hS).card = S.card := by simp [liftFinset]

lemma norm_liftFinset_le (y : Vec) (S : Finset Vec)
    (hS : ∀ v ∈ S, y ⬝ᵥ v = 0) (R : ℝ)
    (hR : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R) :
    ∀ a ∈ liftFinset y S hS, ‖(a : plane y)‖ ≤ R := by
  intro a ha
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha
  exact hR v v.property

lemma one_le_norm_of_int_ne_zero (v : Vec) (hv : v ≠ 0) :
    1 ≤ ‖LatticeBox.realVector v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have habs : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
  have hreal : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast habs
  exact hreal.trans (LatticeBox.abs_coord_le_norm v i)

lemma one_le_norm_of_lattice_ne_zero (y : Vec) (v : plane y)
    (hv : v ∈ lattice y) (hne : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨w, hw⟩ := kernelMap_surjective y ⟨v, hv⟩
  have hcast : castVec (w : Vec) = (v : Ambient) :=
    congrArg (fun a : lattice y => ((a : plane y) : Ambient)) hw
  have hwne : (w : Vec) ≠ 0 := by
    intro hzero
    apply hne
    apply Subtype.ext
    rw [← hcast, hzero]
    ext i
    simp [castVec]
  have hn := one_le_norm_of_int_ne_zero w hwne
  change 1 ≤ ‖(v : Ambient)‖
  rw [← hcast]
  exact hn

def successiveBasis (y z : Vec) (hz : y ⬝ᵥ z = 1) : Basis (Fin 2) ℝ (plane y) := by
  letI := isZLattice y z hz
  exact Classical.choose (PlaneCount.exists_successive_plane_basis (lattice y)
    (plane_finrank y z hz))

lemma successiveBasis_spec (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    (∀ i, successiveBasis y z hz i ∈ lattice y) ∧
    (∀ v ∈ lattice y, v ≠ 0 → ‖successiveBasis y z hz 0‖ ≤ ‖v‖) ∧
    (∀ v ∈ lattice y, v ∉ Submodule.span ℝ {successiveBasis y z hz 0} →
      ‖successiveBasis y z hz 1‖ ≤ ‖v‖) := by
  let := isZLattice y z hz
  exact Classical.choose_spec (PlaneCount.exists_successive_plane_basis (lattice y)
    (plane_finrank y z hz))

def first (y z : Vec) (hz : y ⬝ᵥ z = 1) : ℝ := ‖successiveBasis y z hz 0‖
def second (y z : Vec) (hz : y ⬝ᵥ z = 1) : ℝ := ‖successiveBasis y z hz 1‖

lemma one_le_first (y z : Vec) (hz : y ⬝ᵥ z = 1) : 1 ≤ first y z hz :=
  one_le_norm_of_lattice_ne_zero y _ ((successiveBasis_spec y z hz).1 0)
    (by exact (successiveBasis y z hz).ne_zero 0)

lemma first_le_second (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    first y z hz ≤ second y z hz :=
  (successiveBasis_spec y z hz).2.1 _ ((successiveBasis_spec y z hz).1 1)
    ((successiveBasis y z hz).ne_zero 1)

def fromLattice (y : Vec) (v : lattice y) : Vec :=
  ((kernelEquiv y).symm v : integerPlane y)

lemma fromLattice_dot (y : Vec) (v : lattice y) : y ⬝ᵥ fromLattice y v = 0 :=
  ((kernelEquiv y).symm v).property

lemma cast_fromLattice (y : Vec) (v : lattice y) :
    castVec (fromLattice y v) = ((v : plane y) : Ambient) := by
  exact congrArg (fun a : lattice y => ((a : plane y) : Ambient))
    ((kernelEquiv y).apply_symm_apply v)

lemma toLattice_ne_zero (y v : Vec) (hv : y ⬝ᵥ v = 0) (hne : v ≠ 0) :
    (toLattice y v hv : plane y) ≠ 0 := by
  intro h
  apply hne
  have he : toLattice y v hv = toLattice y 0 (by simp) := by
    apply Subtype.ext
    apply Subtype.ext
    simpa only [toLattice_coe, castVec_zero, Submodule.coe_zero] using congrArg Subtype.val h
  exact toLattice_injective y v 0 hv (by simp) he

lemma first_le_norm (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (v : Vec) (hv : y ⬝ᵥ v = 0) (hne : v ≠ 0) :
    first y z hz ≤ ‖LatticeBox.realVector v‖ := by
  have h := (successiveBasis_spec y z hz).2.1
    (toLattice y v hv : plane y) (toLattice y v hv).property
    (toLattice_ne_zero y v hv hne)
  rw [norm_toLattice] at h
  exact h

theorem exists_shortest_integer (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    ∃ v : Vec, v ≠ 0 ∧ y ⬝ᵥ v = 0 ∧
      ‖LatticeBox.realVector v‖ = first y z hz := by
  let a : lattice y := ⟨successiveBasis y z hz 0, (successiveBasis_spec y z hz).1 0⟩
  refine ⟨fromLattice y a, ?_, fromLattice_dot y a, ?_⟩
  · intro hzero
    have hcast := cast_fromLattice y a
    rw [hzero] at hcast
    have hb : successiveBasis y z hz 0 = 0 := by
      apply Subtype.ext
      simpa only [a, castVec_zero, Submodule.coe_zero] using hcast.symm
    exact (successiveBasis y z hz).ne_zero 0 hb
  · change ‖castVec (fromLattice y a)‖ = ‖successiveBasis y z hz 0‖
    rw [cast_fromLattice]
    rfl

theorem product_bounds (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    ZLattice.covolume (lattice y) ≤ first y z hz * second y z hz ∧
    first y z hz * second y z hz ≤ 2 * ZLattice.covolume (lattice y) := by
  let := isZLattice y z hz
  obtain ⟨hb, hf, hs⟩ := successiveBasis_spec y z hz
  exact (PlaneCount.plane_covolume_bounds (lattice y) (successiveBasis y z hz)
    hb hf hs).imp_right And.left

theorem plane_counts (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0)
    (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R) :
    (second y z hz ≤ R →
      (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume (lattice y)) ∧
    (R < second y z hz → (S.card : ℝ) ≤ 1 + 2 * R / first y z hz) := by
  let := isZLattice y z hz
  obtain ⟨hb, hf, hs⟩ := successiveBasis_spec y z hz
  have h := PlaneCount.plane_lattice_count (lattice y) (successiveBasis y z hz)
    hb hf hs (liftFinset y S hS) R hR (norm_liftFinset_le y S hS R hbound)
  constructor
  · intro hlarge
    simpa only [card_liftFinset] using h.1 hlarge
  · intro hsmall
    simpa only [card_liftFinset, first] using (h.2 hsmall).2

theorem count_of_covolume_radius (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0)
    (R : ℝ) (hR : 2 * ZLattice.covolume (lattice y) ≤ R)
    (hbound : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R) :
    (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume (lattice y) := by
  let := isZLattice y z hz
  have h := PlaneRadius.card_le_of_covolume_radius (plane_finrank y z hz)
    (lattice y) (by norm_num : (0 : ℝ) < 1)
    (one_le_norm_of_lattice_ne_zero y) (by simpa using hR)
    (liftFinset y S hS) 0 (by
      intro a ha
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
        norm_liftFinset_le y S hS R hbound a ha)
  simpa only [card_liftFinset] using h

theorem exists_primitive_shortest_integer (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    ∃ v : Vec, v ≠ 0 ∧ y ⬝ᵥ v = 0 ∧
      ‖LatticeBox.realVector v‖ = first y z hz ∧ ∃ w : Vec, v ⬝ᵥ w = 1 := by
  obtain ⟨v, hv, hyv, hnorm⟩ := exists_shortest_integer y z hz
  have hker : Matrix.mulVec (fun _ : Unit => y) v = 0 := by
    funext i
    exact hyv
  obtain ⟨w, hw⟩ := IntegralMinima.shortest_kernel_has_bezout
    (fun _ : Unit => y) v hv hker (by
      intro u hu hku
      change ‖LatticeBox.realVector v‖ ≤ ‖LatticeBox.realVector u‖
      rw [hnorm]
      exact first_le_norm y z hz u (congrFun hku ()) hu)
  exact ⟨v, hv, hyv, hnorm, w, hw⟩

theorem second_le_of_independent (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (w : Fin 2 → Vec) (hw : ∀ i, y ⬝ᵥ w i = 0)
    (hind : LinearIndependent ℝ (fun i => LatticeBox.realVector (w i)))
    (R : ℝ) (hR : ∀ i, ‖LatticeBox.realVector (w i)‖ ≤ R) :
    second y z hz ≤ R := by
  let f : Fin 2 → plane y := fun i => toLattice y (w i) (hw i)
  have hfind : LinearIndependent ℝ f := by
    apply LinearIndependent.of_comp (plane y).subtype
    exact hind
  have hex : ∃ i, f i ∉ Submodule.span ℝ {successiveBasis y z hz 0} := by
    by_contra! hall
    have hle : Submodule.span ℝ (Set.range f) ≤
        Submodule.span ℝ {successiveBasis y z hz 0} := by
      apply Submodule.span_le.mpr
      rintro u ⟨i, rfl⟩
      exact hall i
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hfind,
      finrank_span_singleton ((successiveBasis y z hz).ne_zero 0)] at hd
    norm_num at hd
  obtain ⟨i, hi⟩ := hex
  have hmin := (successiveBasis_spec y z hz).2.2 (f i)
    (toLattice y (w i) (hw i)).property hi
  exact hmin.trans (hR i)

theorem thin_count (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R)
    (hsmall : R < second y z hz) (hone : first y z hz ≤ R) :
    (S.card : ℝ) ≤ 3 * R / first y z hz := by
  have h := (plane_counts y z hz S hS R hR hbound).2 hsmall
  have hp : 0 < first y z hz := lt_of_lt_of_le zero_lt_one (one_le_first y z hz)
  have hr : 1 ≤ R / first y z hz := (le_div_iff₀ hp).mpr (by simpa using hone)
  calc
    (S.card : ℝ) ≤ 1 + 2 * R / first y z hz := h
    _ ≤ 3 * R / first y z hz := by
      simp only [mul_div_assoc]
      linarith

end Problem355.IntegerPlaneEstimates

end

end OAI
end

section -- MOD AUXILIARYINTEGRALSUPPORT
namespace OAI

namespace Problem355.AuxiliarySet

open scoped BigOperators

theorem coordinate_abs_le_of_euclidean_norm_le
    {x : PrimitiveNormal.Vector} {H : ℕ}
    (hx : ‖PrimitiveNormal.toEuclidean x‖ ≤ (H : ℝ)) :
    ∀ i, |x i| ≤ (H : ℤ) := by
  intro i
  have hi := (PiLp.norm_apply_le (PrimitiveNormal.toEuclidean x) i).trans hx
  have hi' : |(x i : ℝ)| ≤ (H : ℝ) := by
    simpa [PrimitiveNormal.toEuclidean, Real.norm_eq_abs] using hi
  exact_mod_cast hi'

theorem cast_mulVec_eq_zero {q : ℕ}
    {A : Matrix (Fin 3) (Fin 3) ℤ} {x : Fin 3 → ℤ}
    (hx : A.mulVec x = 0) :
    (A.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
  funext i
  have hi := congrArg (fun z : ℤ => (z : ZMod q)) (congrFun hx i)
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi

theorem kernel_norm_gt_of_positive_auxiliary_inclusion
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ)
    (a : Θ → Fin 3 → ZMod q)
    (G : Θ → ((Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)))
    (ha : ∀ θ ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a θ 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    [DecidablePred (fun θ =>
      ∀ j, (fun i => (A i j : ZMod q)) ∈ transformed S (a θ) (G θ))]
    (hpositive : 0 < ∑ θ ∈ T,
      if ∀ j, (fun i => (A i j : ZMod q)) ∈ transformed S (a θ) (G θ)
        then μ θ else 0)
    (hAI : AffineIndependent (ZMod q) (fun j => fun i => (A i j : ZMod q)))
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (H : ℝ) < ‖PrimitiveNormal.toEuclidean x‖ := by
  classical
  by_contra hnot
  have hnorm : ‖PrimitiveNormal.toEuclidean x‖ ≤ (H : ℝ) := le_of_not_gt hnot
  have hsupport := matrix_support_of_inclusion_sum_pos hH hHq hS hbox T μ a G ha
    (fun i j => (A i j : ZMod q)) hpositive
  have hno := hsupport.2.2 hAI x (coordinate_abs_le_of_euclidean_norm_le hnorm) hne
  exact hno (cast_mulVec_eq_zero hkernel)

end Problem355.AuxiliarySet

end OAI
end

section -- MOD NORMENCODING
namespace OAI

noncomputable section

namespace Problem355.NormEncoding

open scoped BigOperators
open MvPolynomial

abbrev Coordinate := Fin 3 × Fin heilbronnD

def monomialExponent (i : Fin heilbronnM) : Coordinate →₀ ℕ :=
  (Monomials.heilbronnCoordinateMonomialEquiv.symm i).val

theorem monomialExponent_injective : Function.Injective monomialExponent :=
  Subtype.val_injective.comp Monomials.heilbronnCoordinateMonomialEquiv.symm.injective

variable (p : ℕ) [Fact p.Prime]

theorem monomialExponent_covers (d : (Fin 3 × Coordinate) →₀ ℕ)
    (hd : d ∈ (FiniteFieldLabels.labelNormPolynomial p).support) (j : Fin 3) :
    d.curry j ∈ Set.range monomialExponent := by
  have hdegree : (d.curry j).degree = heilbronnD := by
    rw [PolynomialCoefficients.curry_degree_eq_weight]
    change Finsupp.weight (NormHomogeneity.groupWeight j) d = heilbronnD
    have h := NormHomogeneity.normDeterminantPolynomial_isWeightedHomogeneous
      (FiniteFieldLabels.labelBasis p) j
      (MvPolynomial.mem_support_iff.mp hd)
    simpa only [FiniteFieldLabels.finrank_label] using h
  let m : Monomials.DegreeIndex Coordinate heilbronnD := ⟨d.curry j, hdegree⟩
  refine ⟨Monomials.heilbronnCoordinateMonomialEquiv m, ?_⟩
  simp [monomialExponent, m]

def normCoefficient (i j k : Fin heilbronnM) : ZMod p :=
  PolynomialCoefficients.tensorCoeff (FiniteFieldLabels.labelNormPolynomial p)
    (monomialExponent i) (monomialExponent j) (monomialExponent k)

def monomialValue (i : Fin heilbronnM) (x : FiniteFieldLabels.Label p) : ZMod p :=
  MvPolynomial.eval (FiniteFieldLabels.labelVector p x) (monomial (monomialExponent i) 1)

theorem normCoefficient_swap01 (i j k : Fin heilbronnM) :
    normCoefficient p j i k = -normCoefficient p i j k := by
  apply PolynomialCoefficients.tensorCoeff_swap01
  exact FiniteFieldLabels.swap_labelNormPolynomial p (by decide : (0 : Fin 3) ≠ 1)

theorem normCoefficient_swap12 (i j k : Fin heilbronnM) :
    normCoefficient p i k j = -normCoefficient p i j k := by
  apply PolynomialCoefficients.tensorCoeff_swap12
  exact FiniteFieldLabels.swap_labelNormPolynomial p (by decide : (1 : Fin 3) ≠ 2)

theorem eval_labelNormPolynomial_eq_sum (x y z : FiniteFieldLabels.Label p) :
    MvPolynomial.eval (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)
      (FiniteFieldLabels.labelNormPolynomial p) =
      ∑ i, ∑ j, ∑ k, normCoefficient p i j k * monomialValue p i x *
        monomialValue p j y * monomialValue p k z := by
  simpa [normCoefficient, PolynomialCoefficients.tensorCoeff, monomialValue] using
    PolynomialCoefficients.eval_three_group_expansion
      (FiniteFieldLabels.labelNormPolynomial p) monomialExponent monomialExponent_injective
      (monomialExponent_covers p)
      (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)

theorem two_ne_zero (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)

private theorem eq_zero_of_eq_neg {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (a : R) (ha : a = -a) : a = 0 := by
  have h : (2 : R) * a = 0 := by linear_combination ha
  exact (mul_eq_zero.mp h).resolve_left h2

theorem normCoefficient_diag01 (hp : 2 < p) (i k : Fin heilbronnM) :
    normCoefficient p i i k = 0 :=
  eq_zero_of_eq_neg (two_ne_zero p hp) _ (normCoefficient_swap01 p i i k)

theorem normCoefficient_diag12 (hp : 2 < p) (i j : Fin heilbronnM) :
    normCoefficient p i j j = 0 :=
  eq_zero_of_eq_neg (two_ne_zero p hp) _ (normCoefficient_swap12 p i j j)

theorem normCoefficient_diag02 (hp : 2 < p) (i j : Fin heilbronnM) :
    normCoefficient p i j i = 0 := by
  rw [normCoefficient_swap01, normCoefficient_diag12 p hp, neg_zero]

def determinantIndexEquiv :
    Fin (Nat.choose (Fintype.card (Fin heilbronnM)) 3) ≃ Fin heilbronnT :=
  finCongr (by rw [Fintype.card_fin, heilbronnT_eq])

def normRowFunctions (i : Fin 3) (a : Fin heilbronnT)
    (x : FiniteFieldLabels.Label p) : ZMod p :=
  NormDecomposition.decompositionRows (normCoefficient p) (monomialValue p)
    (determinantIndexEquiv.symm a) i x

private theorem matrix_of_label_values {R X : Type*} (f : Fin 3 → X → R) (x y z : X) :
    (fun i j => f i (![x, y, z] j)) =
      !![f 0 x, f 0 y, f 0 z; f 1 x, f 1 y, f 1 z; f 2 x, f 2 y, f 2 z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sum_normRowFunctions_eq_eval (hp : 2 < p) (x y z : FiniteFieldLabels.Label p) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => normRowFunctions p i a (![x, y, z] j))) =
      MvPolynomial.eval (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)
        (FiniteFieldLabels.labelNormPolynomial p) := by
  have h := NormDecomposition.alternating_sum_eq_sum_determinants
    (normCoefficient p) (monomialValue p)
    (normCoefficient_diag01 p hp) (normCoefficient_diag02 p hp)
    (normCoefficient_diag12 p hp) (normCoefficient_swap01 p)
    (normCoefficient_swap12 p) x y z
  rw [← eval_labelNormPolynomial_eq_sum p x y z] at h
  rw [h]
  simp_rw [normRowFunctions, matrix_of_label_values]
  apply Fintype.sum_equiv determinantIndexEquiv.symm
  intro a
  rfl

theorem sum_normRowFunctions_ne_zero (hp : 2 < p)
    {x y z : FiniteFieldLabels.Label p} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => normRowFunctions p i a (![x, y, z] j))) ≠ 0 := by
  rw [sum_normRowFunctions_eq_eval p hp]
  exact FiniteFieldLabels.eval_labelNormPolynomial_ne_zero p hxy hxz hyz

theorem exists_norm_summands (hp : 2 < p) :
    ∃ f : Fin 3 → Fin heilbronnT → FiniteFieldLabels.Label p → ZMod p,
      ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
        (∑ a : Fin heilbronnT, Matrix.det (fun i j => f i a (![x, y, z] j))) ≠ 0 := by
  exact ⟨normRowFunctions p, fun _ _ _ hxy hxz hyz =>
    sum_normRowFunctions_ne_zero p hp hxy hxz hyz⟩

end Problem355.NormEncoding

end

end OAI
end

section -- MOD SMALLDETERMINANTWEIGHT
namespace OAI

noncomputable section

namespace Problem355.SmallDeterminantWeight

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {t : ℤ}
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hdvd : (q : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hle := Int.le_abs_of_dvd ht hdvd
  omega

theorem det_map_ne_zero {q : ℕ} (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  have hd := (Int.castRingHom (ZMod q)).map_det A
  change (A.det : ZMod q) = (A.map (Int.castRingHom (ZMod q))).det at hd
  rw [← hd]
  exact intCast_ne_zero_of_abs_lt hdet hsmall

theorem affineIndependent_columns {q : ℕ} [Fact q.Prime]
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact (Matrix.linearIndependent_cols_of_det_ne_zero
    (det_map_ne_zero A hdet hsmall)).affineIndependent

theorem weight_le_eight {q : ℕ} [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AuxiliaryWeights.affineInclusionWeight S T (fun j i => (A i j : ZMod q)) ≤ 8 :=
  AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hsize _
    (affineIndependent_columns A hdet hsmall)

theorem sum_weight_le_eight_mul_card {q : ℕ} [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (F : Finset (Matrix (Fin 3) (Fin 3) ℤ)) (t : ℤ)
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ))
    (hdet : ∀ A ∈ F, A.det = t) :
    (∑ A ∈ F, AuxiliaryWeights.affineInclusionWeight S T
      (fun j i => (A i j : ZMod q))) ≤ 8 * (F.card : ℝ) := by
  calc
    (∑ A ∈ F, AuxiliaryWeights.affineInclusionWeight S T
      (fun j i => (A i j : ZMod q))) ≤ ∑ _A ∈ F, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro A hA
      exact weight_le_eight S hS T hT hsize A
        (by simpa only [hdet A hA] using ht)
        (by simpa only [hdet A hA] using hsmall)
    _ = 8 * (F.card : ℝ) := by simp [mul_comm]

abbrev Space (q : ℕ) := Fin 3 → ZMod q
abbrev AffineGroup (q : ℕ) := Space q ≃ᵃ[ZMod q] Space q

variable (q : ℕ) [Fact q.Prime] [Fintype (AffineGroup q)]

theorem normalized_affine_weight_le_eight
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : M.det ≠ 0)
    (hsmall : |M.det| < (q : ℤ))
    (S : Finset (Space q)) (hS : S.Nonempty)
    (G : Finset (AffineGroup q)) (hG : G.Nonempty)
    (hsize : Fintype.card (AffineGroup q) ≤ 2 * G.card) :
    ((q : ℝ) ^ 3 / S.card) ^ 3 *
      (((G.filter (fun e => ∀ j, e.symm (fun i => (M i j : ZMod q)) ∈ S)).card : ℝ) /
        G.card) ≤ 8 := by
  classical
  let p : AuxiliaryWeights.AffineFamily (ZMod q) (Space q) (Fin 3) :=
    ⟨fun j i => (M i j : ZMod q),
      SmallDeterminantReduction.reduction_columns_affineIndependent q M hdet hsmall⟩
  simpa only [ZMod.card, p] using
    AuxiliaryWeights.affine_triple_weight_le_eight p S hS G hG hsize

theorem sum_normalized_affine_weight_le
    (T : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hdet : ∀ M ∈ T, M.det ≠ 0 ∧ |M.det| < (q : ℤ))
    (S : Finset (Space q)) (hS : S.Nonempty)
    (G : Finset (AffineGroup q)) (hG : G.Nonempty)
    (hsize : Fintype.card (AffineGroup q) ≤ 2 * G.card) :
    (∑ M ∈ T, ((q : ℝ) ^ 3 / S.card) ^ 3 *
      (((G.filter (fun e => ∀ j, e.symm (fun i => (M i j : ZMod q)) ∈ S)).card : ℝ) /
        G.card)) ≤ 8 * T.card := by
  classical
  calc
    _ ≤ ∑ _M ∈ T, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro M hM
      exact normalized_affine_weight_le_eight q M (hdet M hM).1 (hdet M hM).2
        S hS G hG hsize
    _ = 8 * T.card := by simp [mul_comm]

end Problem355.SmallDeterminantWeight

end

end OAI
end

section -- MOD CONDITIONALBADTRIPLEBOUND
namespace OAI

noncomputable section

namespace Problem355.ConditionalBadTripleBound

open OrbitSampling IntegerSampling LiftingProbability

def orbitTransposeEquiv (h : ℕ) (C : Fin 3 → Fin 3 → ZMod h) :
    MulAction.orbit (MainGroup h) C ≃ Section04Orbit.slOrbit (Matrix.transpose C) where
  toFun A := ⟨Matrix.transpose A.val, by
    obtain ⟨G, hG⟩ := A.property
    exact ⟨G, by rw [← hG, sl_action_transpose]⟩⟩
  invFun A := ⟨Matrix.transpose A.val, by
    obtain ⟨G, hG⟩ := A.property
    refine ⟨G, ?_⟩
    have ht := (sl_action_transpose h G C).trans hG
    exact funext fun i => funext fun j => congrFun (congrFun ht j) i⟩
  left_inv A := by apply Subtype.ext; exact Matrix.transpose_transpose _
  right_inv A := by apply Subtype.ext; exact Matrix.transpose_transpose _

theorem card_sampling_orbit (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) :
    (orbitFinset (MainGroup h) C).card =
      Nat.card (Section04Orbit.slOrbit (Matrix.transpose C)) := by
  rw [card_orbitFinset]
  exact Nat.card_congr (orbitTransposeEquiv h C)

theorem sampling_orbit_lower_bound {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k)
    (C : Fin 3 → Fin 3 → ZMod (p ^ k))
    (d : PrimePowerData p k (Matrix.transpose C)) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        ((orbitFinset (MainGroup (p ^ k)) C).card : ℝ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [card_sampling_orbit]
  exact d.orbit_lower_bound hp hk

theorem integral_det_residue (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → Box (L * (h * q)) 3 shift)
    (hx : (fun i => residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ((integralMatrix x).det : ZMod h) = (Matrix.transpose C).det := by
  obtain ⟨G, hG⟩ := integralMatrix_reduction_of_mem_orbit h q L shift C x hx
  apply OrbitRowLattice.det_cast_eq_of_reduction_mem_slOrbit h (Matrix.transpose C)
    (integralMatrix x)
  exact ⟨G, hG.symm⟩

theorem conditional_small_mass_le {Ω : Type*} [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod (p ^ k))
    (d : PrimePowerData p k (Matrix.transpose C))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset (Fin 3 → Box (L * (p ^ k * q)) 3 shift))
    {τ : ℤ} (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x =>
        (fun i => residue (p ^ k) (x i)) ∈ orbitFinset (MainGroup (p ^ k)) C)).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ d.b : ℕ) : ℝ) ^ 2 * ((p ^ d.e : ℕ) : ℝ) ^ 2)) :
    (∑ x ∈ S.filter (fun x => |(integralMatrix x).det| ≤ τ),
      liftedMass (fun x i => residue (p ^ k) (x i))
        (fun x i => residue q (x i)) (orbitFinset (MainGroup (p ^ k)) C)
        w V s (L ^ 9) x) ≤
      (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) * ((p ^ d.b : ℕ) : ℝ) /
        ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact lifted_small_event_le (D := ((p ^ d.b : ℕ) : ℝ))
    (E := ((p ^ d.e : ℕ) : ℝ))
    (fun x i => residue (p ^ k) (x i)) (fun x i => residue q (x i))
    (fun x => (integralMatrix x).det)
    (orbitFinset (MainGroup (p ^ k)) C) (orbitFinset_nonempty C) w V
    s (p ^ k) q L hs (pow_pos hp.pos _) hq hL hw S hwidth
    (Matrix.transpose C).det
    (fun x _ hxo => integral_det_residue (p ^ k) q L shift C x hxo)
    (by exact_mod_cast pow_pos hp.pos d.b)
    (by exact_mod_cast pow_pos hp.pos d.e)
    (by norm_num) hK (sampling_orbit_lower_bound hp hk C d) hcount

end Problem355.ConditionalBadTripleBound

end

end OAI
end

section -- MOD SMITHDIGITMOMENT
namespace OAI

namespace Problem355.PrimePowerData

open scoped BigOperators

noncomputable def ofArray {X : Type*} {B k : ℕ}
    (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (f : Fin 3 → Fin 3 → Fin k → X) :
    PrimePowerData B k (ConditionalMatrix.arrayMatrix digit f k) :=
  ofUnit hB (ConditionalMatrix.encoded_isUnit hB hk hk
    (fun v => digit 0 0 v (f 0 0 v)) (fun v => hpos 0 0 v (f 0 0 v)))

theorem array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (d : ∀ f : Fin 3 → Fin 3 → Fin k → X,
      PrimePowerData B k (ConditionalMatrix.arrayMatrix digit f k))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (B : ℝ) ^ (d f).b) ≤ 2 := by
  exact ConditionalMatrix.array_moment_le_two_of_diagonal hB hk digit hinj hpos
    (fun f => (d f).b) (fun f => (d f).e) (fun f => (d f).b_le_e)
    (fun f => (d f).e_le_k) (fun f => (d f).left) (fun f => (d f).right)
    (fun f => (d f).diagonalization) hsmall

theorem chosen_array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (B : ℝ) ^ (ofArray hB hk digit hpos f).b) ≤ 2 :=
  array_moment_le_two hB hk digit hinj hpos (ofArray hB hk digit hpos) hsmall

theorem collision_moment_le_six_div {Λ X : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Λ → Λ → Λ → Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a b c i l v, Function.Injective (digit a b c i l v))
    (hpos : ∀ a b c i l v x, 0 < (digit a b c i l v x).val)
    (d : ∀ a b c : Λ, ∀ f : Fin 3 → Fin 3 → Fin k → X,
      PrimePowerData B k (ConditionalMatrix.arrayMatrix (digit a b c) f k))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, ∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (if a = b ∨ a = c ∨ b = c then (B : ℝ) ^ (d a b c f).b else 0)) /
          (Fintype.card Λ : ℝ) ^ 3 ≤ 6 / (Fintype.card Λ : ℝ) := by
  apply ConditionalMatrix.collision_moment_le_six_div hB hk digit hinj hpos
    (fun a b c f => (d a b c f).b) (fun a b c f => (d a b c f).b_le_k) _ hsmall
  intro a b c j _ hj f hf
  have h := ((d a b c f).minors_vanish_iff hB hj).mpr hf
  rwa [ConditionalMatrix.arrayMatrix_map hj] at h

end Problem355.PrimePowerData

end OAI
end

section -- MOD ZEROEQUALMATRICES
namespace OAI

noncomputable section

namespace Problem355.ZeroEqualAdditional

open IntegralPlaneLattice

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℤ) (hE : IsUnit (E : ZMod q)) (hL : ∀ v, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hz : ∀ x ∈ S, dotProduct x (z x) = 1)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : (Fin 3 → ℤ) → Finset (Fin 3 → Fin 3 → ℤ))
    (weight : (Fin 3 → Fin 3 → ℤ) → ℝ)
    (R X I h W : ℝ) (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x)
    (hrow : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, ‖castVec (a k)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)])
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight a ≤ W) :
    ∑ x ∈ S, ∑ a ∈ A x, weight a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q : ℝ) ^ 3 * I ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight a) hshell hg hpairing
  intro x hx
  have hc := EqualCoordinatePacking.matrices_card_le q x (z x) (hz x hx)
    L E hE hL i j hij (hspan x hx) (A x) X hX
    (hrow x hx) (hcoord x hx) (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight a ≤ ∑ _a ∈ A x, W := Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        ((q : ℝ) * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI
end

section -- MOD ZEROAFFINESHELL
namespace OAI

namespace Problem355.ZeroAffineShell

open scoped BigOperators Matrix
open PairingDivisor PrimitiveNormal

theorem pairing_moment_euclidean_shell
    (S : Finset (Fin 3 → ℤ)) (L : AddSubgroup (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L) :
    ∑ x ∈ S, (pairingDivisor L x : ℝ) ^ 3 ≤
      1024 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  have hbox : ∀ x ∈ S, ∀ i, -((2 * R : ℕ) : ℤ) ≤ x i ∧
      x i ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx i
    have hcoord : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp i‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hbound : |(x i : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hcoord.trans (hnorm x hx).le
    have hz : |x i| ≤ ((2 * R : ℕ) : ℤ) := by exact_mod_cast hbound
    exact abs_le.mp hz
  have hm := LatticeMoment.pairing_divisor_moment_of_diagonal_form
    S L C B (2 * R) b e k hB hR hek P Q hC hbox
    (fun x hx => (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx))
    hcontain hrows
  convert hm using 1
  push_cast
  ring

private lemma row_cubic_constant (W N J : ℝ) :
    W * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 =
      (W * (144 * Real.pi) ^ 3 * N ^ 6) / J ^ 3 := by
  ring

theorem weighted_spanning_triples_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume L ^ 3 := by
  have hc := LatticePacking.plane_spanning_triples_card_le hdim L T (4 * N)
    (by positivity) hshort hpair
  generalize hJ : ZLattice.covolume L MeasureTheory.volume = J at hc ⊢
  calc
    (∑ a ∈ T, W a) ≤ ∑ _a ∈ T, W₀ := Finset.sum_le_sum hW
    _ = W₀ * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ W₀ * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW₀
    _ = _ := row_cubic_constant W₀ N (J)

theorem weighted_lattice_fibre_le
    (x z : Fin 3 → ℤ) (hz : dotProduct x z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (T : Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) ^ 3 := by
  let := IntegralPlaneLattice.latticeIn_isZLattice x z hz L
    (E : ℤ) (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  exact weighted_spanning_triples_le (IntegralPlaneLattice.plane_finrank x z hz)
    (IntegralPlaneLattice.latticeIn x L) T W N W₀ hN hW₀ hW hshort hpair

theorem canonical_pairing_covolume
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) =
      (L.toAddSubgroup.index : ℝ) * ‖toEuclidean x‖ /
        (pairingDivisor L.toAddSubgroup x : ℝ) := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hg := (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz E hE hcontain).1
  obtain ⟨u, hu, hval⟩ := exists_pairing_eq_divisor L.toAddSubgroup x
  have hc := IntegralPlaneLattice.latticeIn_covolume x z hz L (E : ℤ)
    (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    (pairingDivisor L.toAddSubgroup x : ℤ) (by exact_mod_cast hg)
    (fun v => pairingDivisor_dvd_pairing L.toAddSubgroup x v v.property)
    ⟨u, hu⟩ hval
  simpa only [Int.cast_natCast, IntegralPlaneLattice.castVec,
    PrimitiveNormal.toEuclidean] using hc

theorem weighted_lattice_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (T : ∀ x : Fin 3 → ℤ, Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : ∀ x : Fin 3 → ℤ, (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ W₀)
    (hshort : ∀ x ∈ S, ∀ a ∈ T x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ T x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)])
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  have hE : (B ^ e : ℕ) > 0 := pow_pos hB.pos _
  apply ZeroShell.affine_shell_sum_le S
    (fun x => ∑ a ∈ T x, W x a)
    (fun x => (pairingDivisor L.toAddSubgroup x : ℝ))
    (fun x => ‖toEuclidean x‖)
    (fun x => ZLattice.covolume (IntegralPlaneLattice.latticeIn x L))
    (R : ℝ) ((B : ℝ) ^ (b + e))
    (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) 1024
    (by exact_mod_cast hRpos) (by positivity) (by positivity)
  · intro x hx
    obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
    exact_mod_cast (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
      (B ^ e) hE hcontain).1
  · exact fun x hx => (hnorm x hx).1
  · intro x hx
    rw [canonical_pairing_covolume x (hprimitive x hx) L (B ^ e) hE hcontain,
      hindex, Nat.cast_pow]
  · intro x hx
    obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
    exact weighted_lattice_fibre_le x z hz L (B ^ e) hE hcontain
      (T x) (W x) N W₀ hN hW₀ (hW x hx) (hshort x hx) (hpair x hx)
  · exact pairing_moment_euclidean_shell S L.toAddSubgroup C B R b e k
      hB hR hek P Q hC (fun x hx => (hnorm x hx).2) hprimitive hcontain hrows

theorem weighted_lattice_shell_le_of_short_exclusion
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (T : ∀ x : Fin 3 → ℤ, Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : ∀ x : Fin 3 → ℤ, (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ W₀)
    (hshort : ∀ x ∈ S, ∀ a ∈ T x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ T x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)])
    (hexclude : ∀ x ∈ S, ∀ a ∈ T x, 0 < W x a →
      ((B : ℝ) ^ k) ^ 2 < ‖toEuclidean x‖)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  by_cases hR : B ^ e ≤ 2 * R
  · exact weighted_lattice_shell_le S L C B R b e k hB hRpos hR hek
      P Q hC hnorm hprimitive hcontain hrows T W N W₀ hN hW₀
      hW hshort hpair hindex
  · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.one_le
    have hpow1 : (1 : ℝ) ≤ (B : ℝ) ^ k := one_le_pow₀ hB1
    have hEH : (B : ℝ) ^ e ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 hek
    have hsmall : (2 : ℝ) * (R : ℝ) < (B : ℝ) ^ e := by
      exact_mod_cast (Nat.lt_of_not_ge hR)
    have hwzero : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ 0 := by
      intro x hx a ha
      apply le_of_not_gt
      intro hw
      have hs := (hnorm x hx).2
      have hl := hexclude x hx a ha hw
      nlinarith
    calc
      (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤ 0 :=
        Finset.sum_nonpos (fun x hx => Finset.sum_nonpos (hwzero x hx))
      _ ≤ _ := by positivity

end Problem355.ZeroAffineShell

end OAI
end

end Erdos507Port
