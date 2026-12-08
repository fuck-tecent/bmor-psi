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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M01 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD ALLOWEDSHIFTS
namespace OAI

noncomputable section

namespace Problem355.Auxiliary

open Finset

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def badShifts (M S : Finset F) : Finset F :=
  M.biUnion fun m => S.image fun x => m⁻¹ * x

def allowedShifts (M S : Finset F) : Finset F :=
  univ \ badShifts M S

omit [Fintype F] in
lemma mem_badShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ badShifts M S ↔ ∃ m ∈ M, m * a ∈ S := by
  simp only [badShifts, mem_biUnion, mem_image]
  constructor
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨m, hm, by simpa only [mul_inv_cancel_left₀ (hM m hm)] using hx⟩
  · rintro ⟨m, hm, hma⟩
    exact ⟨m, hm, m * a, hma, inv_mul_cancel_left₀ (hM m hm) a⟩

lemma mem_allowedShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ allowedShifts M S ↔ ∀ m ∈ M, m * a ∉ S := by
  simp [allowedShifts, mem_badShifts_iff M S hM a]

omit [Fintype F] in
lemma card_badShifts_le (M S : Finset F) :
    (badShifts M S).card ≤ M.card * S.card := by
  exact card_biUnion_le_card_mul M _ S.card fun _ _ => card_image_le

lemma card_le_allowedShifts_add (M S : Finset F) :
    Fintype.card F ≤ (allowedShifts M S).card + M.card * S.card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (badShifts M S))
  rw [card_univ] at h
  calc
    Fintype.card F = (allowedShifts M S).card + (badShifts M S).card := h.symm
    _ ≤ _ := Nat.add_le_add_left (card_badShifts_le M S) _

end FiniteField

def integerWindow (q R : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc (-(R : ℤ)) (R : ℤ)).image fun z : ℤ => (z : ZMod q)

lemma card_integerWindow_le (q R : ℕ) :
    (integerWindow q R).card ≤ 2 * R + 1 := by
  classical
  calc
    (integerWindow q R).card ≤ (Icc (-(R : ℤ)) (R : ℤ)).card := by
      unfold integerWindow
      exact card_image_le
    _ = 2 * R + 1 := by rw [Int.card_Icc]; omega

lemma intCast_mem_integerWindow (q R : ℕ) (z : ℤ)
    (hz : |z| ≤ (R : ℤ)) : (z : ZMod q) ∈ integerWindow q R := by
  classical
  unfold integerWindow
  apply mem_image.mpr
  exact ⟨z, mem_Icc.mpr (abs_le.mp hz), rfl⟩

def positiveMultipliers (q H : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc 1 (3 * H)).image fun m : ℕ => (m : ZMod q)

lemma card_positiveMultipliers_le (q H : ℕ) :
    (positiveMultipliers q H).card ≤ 3 * H := by
  classical
  calc
    (positiveMultipliers q H).card ≤ (Icc 1 (3 * H)).card := by
      unfold positiveMultipliers
      exact card_image_le
    _ = 3 * H := by simp

lemma positiveMultipliers_ne_zero (q H : ℕ) (hq : 3 * H < q) :
    ∀ m ∈ positiveMultipliers q H, m ≠ 0 := by
  classical
  intro m hm
  unfold positiveMultipliers at hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  intro hz
  exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hn).1
    (lt_of_le_of_lt (mem_Icc.mp hn).2 hq) ((ZMod.natCast_eq_zero_iff n q).mp hz)

lemma card_allowed_auxiliary_shifts (q H w : ℕ) [Fact q.Prime] :
    q ≤ (allowedShifts (positiveMultipliers q H) (integerWindow q (3 * H * w))).card +
      3 * H * (6 * H * w + 1) := by
  classical
  have h := card_le_allowedShifts_add (positiveMultipliers q H)
    (integerWindow q (3 * H * w))
  rw [ZMod.card] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    (positiveMultipliers q H).card * (integerWindow q (3 * H * w)).card
        ≤ (3 * H) * (2 * (3 * H * w) + 1) :=
      Nat.mul_le_mul (card_positiveMultipliers_le q H)
        (card_integerWindow_le q (3 * H * w))
    _ = _ := by ring

lemma auxiliary_bad_count_lt_half (q H w : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q) :
    2 * (3 * H * (6 * H * w + 1)) < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  have hprod : 0 ≤ H ^ 2 * w := Nat.zero_le _
  nlinarith

lemma auxiliary_multiplier_range (q H : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) : 3 * H < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  nlinarith

lemma auxiliary_allowed_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q < 2 * (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by
  have hc := card_allowed_auxiliary_shifts q H w
  have hb := auxiliary_bad_count_lt_half q H w hH hq hw
  omega

lemma exists_auxiliary_allowed_shift (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉ integerWindow q (3 * H * w) := by
  classical
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hp : 0 < (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hp
  refine ⟨a, ?_⟩
  have ha' := (mem_allowedShifts_iff _ _
    (positiveMultipliers_ne_zero q H (auxiliary_multiplier_range q H hH hq)) a).mp ha
  intro m hm1 hmH
  apply ha'
  unfold positiveMultipliers
  exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmH⟩, rfl⟩

lemma neg_mem_integerWindow {q R : ℕ} {a : ZMod q}
    (ha : a ∈ integerWindow q R) : -a ∈ integerWindow q R := by
  classical
  unfold integerWindow at *
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨-z, ?_, by simp⟩
  apply mem_Icc.mpr
  have hz' := abs_le.mpr (mem_Icc.mp hz)
  exact abs_le.mp (by simpa only [abs_neg] using hz')

lemma int_mul_not_mem_integerWindow (q H R : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q R)
    (m : ℤ) (hm0 : m ≠ 0) (hm : |m| ≤ (3 * H : ℕ)) :
    (m : ZMod q) * a ∉ integerWindow q R := by
  have hn0 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
  have hnH : m.natAbs ≤ 3 * H := by
    have h : (m.natAbs : ℤ) ≤ (3 * H : ℕ) := by
      simpa only [Int.natCast_natAbs] using hm
    exact_mod_cast h
  have hne := ha m.natAbs hn0 hnH
  by_cases hnonneg : 0 ≤ m
  · have heq : (m.natAbs : ZMod q) = (m : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) (Int.natAbs_of_nonneg hnonneg)
      simpa using h
    simpa only [heq] using hne
  · have heq : (m.natAbs : ZMod q) = -(m : ZMod q) := by
      have h : (m.natAbs : ℤ) = -m := by
        rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnonneg)]
      have h' := congrArg (fun z : ℤ => (z : ZMod q)) h
      simpa using h'
    intro hmem
    apply hne
    rw [heq, neg_mul]
    exact neg_mem_integerWindow hmem

lemma abs_sum_three_le (f : Fin 3 → ℤ) (B : ℤ)
    (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 3 * B := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, B := sum_le_sum fun i _ => hf i
    _ = 3 * B := by simp

lemma shifted_scalar_short_relation_ne_zero (q H w : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q (3 * H * w))
    (x v : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0) :
    (∑ i, (x i : ZMod q) * (a + (v i : ZMod q))) ≠ 0 := by
  intro hrel
  have hm : |∑ i, x i| ≤ (3 * H : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_sum_three_le x (H : ℤ) hx
  have hforbid := int_mul_not_mem_integerWindow q H (3 * H * w) a ha
    (∑ i, x i) hsum hm
  have hb : |∑ i, x i * v i| ≤ (3 * H * w : ℕ) := by
    have hb' := abs_sum_three_le (fun i => x i * v i) ((H : ℤ) * w) (by
      intro i
      rw [abs_mul, abs_of_nonneg (hv i).1]
      exact mul_le_mul (hx i) (hv i).2 (hv i).1 (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb'
  have heq : ((∑ i, x i : ℤ) : ZMod q) * a =
      ((-(∑ i, x i * v i) : ℤ) : ZMod q) := by
    push_cast
    rw [eq_neg_iff_add_eq_zero]
    simpa only [sum_mul, mul_add, sum_add_distrib] using hrel
  apply hforbid
  rw [heq]
  apply intCast_mem_integerWindow
  simpa only [abs_neg] using hb

lemma exists_auxiliary_allowed_shift_div (q H : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉
        integerWindow q (3 * H * (q / (1000 * H ^ 2))) := by
  exact exists_auxiliary_allowed_shift q H _ hH hq (Nat.mul_div_le _ _)

lemma shifted_vector_short_relation_ne_zero (q H w : ℕ)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ integerWindow q (3 * H * w))
    (x : Fin 3 → ℤ) (v : Fin 3 → Fin 3 → ℤ)
    (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i 0 ∧ v i 0 ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (∑ i, (x i : ZMod q) • G (a + fun j => (v i j : ZMod q))) ≠ 0 := by
  intro hrel
  have hrel' : (∑ i, (x i : ZMod q) • (a + fun j => (v i j : ZMod q))) = 0 := by
    apply G.injective
    simpa only [map_sum, map_smul, map_zero] using hrel
  have hzero := congrFun hrel' 0
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hzero
  exact shifted_scalar_short_relation_ne_zero q H w (a 0) ha x (fun i => v i 0)
    hx hv hsum hzero

section VectorShifts

variable {F : Type*} [Fintype F] [DecidableEq F]

def vectorShifts (S : Finset F) : Finset (Fin 3 → F) :=
  (S.product (univ.product univ)).image fun p : F × F × F => ![p.1, p.2.1, p.2.2]

lemma mem_vectorShifts_iff (S : Finset F) (a : Fin 3 → F) :
    a ∈ vectorShifts S ↔ a 0 ∈ S := by
  unfold vectorShifts
  constructor
  · rintro h
    obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := mem_image.mp h
    exact (mem_product.mp hxyz).1
  · intro ha
    refine mem_image.mpr ⟨(a 0, a 1, a 2), by simp [ha], ?_⟩
    funext i
    fin_cases i <;> rfl

lemma card_vectorShifts (S : Finset F) :
    (vectorShifts S).card = S.card * Fintype.card F ^ 2 := by
  unfold vectorShifts
  rw [card_image_of_injective]
  · simp [pow_two]
  · intro p r h
    apply Prod.ext
    · simpa using congrFun h (0 : Fin 3)
    · apply Prod.ext
      · simpa using congrFun h (1 : Fin 3)
      · simpa using congrFun h (2 : Fin 3)

end VectorShifts

lemma auxiliary_allowed_vector_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q ^ 3 < 2 * (vectorShifts (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w)))).card := by
  rw [card_vectorShifts, ZMod.card]
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have h := Nat.mul_lt_mul_of_pos_right hc (pow_pos hqpos 2)
  nlinarith

end Problem355.Auxiliary

end

end OAI
end

section -- MOD ANISOTROPICDYADIC
namespace OAI

noncomputable section

open scoped BigOperators

namespace Problem355.Anisotropic

theorem card_dyadic_indices_le (S : Finset ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ i ∈ S, (2 : ℝ) ^ i ≤ R) :
    (S.card : ℝ) ≤ Real.log (2 * R) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hquot : 0 ≤ Real.log R / Real.log 2 := div_nonneg hlogR hlog2.le
  have hi (i : ℕ) (hi : i ∈ S) : i ≤ ⌊Real.log R / Real.log 2⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hlog2).mpr
    calc
      (i : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ i) := (Real.log_pow 2 i).symm
      _ ≤ Real.log R := Real.log_le_log (by positivity) (hS i hi)
  have hs : S ⊆ Finset.range (⌊Real.log R / Real.log 2⌋₊ + 1) := by
    intro i hmem
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hi i hmem))
  have hc : (S.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := by
    exact_mod_cast (show S.card ≤ ⌊Real.log R / Real.log 2⌋₊ + 1 by
      simpa using Finset.card_le_card hs)
  calc
    (S.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := hc
    _ ≤ Real.log R / Real.log 2 + 1 := by
      linarith [Nat.floor_le hquot]
    _ = Real.log (2 * R) / Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0)]
      field_simp
      ring

theorem card_dyadic_pairs_le (S : Finset (ℕ × ℕ)) {R T : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, (2 : ℝ) ^ p.1 ≤ R ∧ (2 : ℝ) ^ p.2 ≤ T) :
    (S.card : ℝ) ≤
      (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  have hfst : ∀ i ∈ S.image Prod.fst, (2 : ℝ) ^ i ≤ R := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hS p hp).1
  have hsnd : ∀ i ∈ S.image Prod.snd, (2 : ℝ) ^ i ≤ T := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hS p hp).2
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hc : (S.card : ℝ) ≤
      ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by
    exact_mod_cast (show S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card by
      simpa using Finset.card_le_card hsub)
  exact hc.trans (mul_le_mul (card_dyadic_indices_le _ hR hfst)
    (card_dyadic_indices_le _ hT hsnd) (by positivity)
    ((Nat.cast_nonneg _).trans (card_dyadic_indices_le _ hR hfst)))

theorem sum_le_of_dyadic_fibers {α : Type*} [DecidableEq α]
    (S : Finset α) (index : α → ℕ × ℕ) (weight : α → ℝ)
    {R T A : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hindex : ∀ x ∈ S, (2 : ℝ) ^ (index x).1 ≤ R ∧
      (2 : ℝ) ^ (index x).2 ≤ T)
    (hgroup : ∀ p ∈ S.image index,
      ∑ x ∈ S with index x = p, weight x ≤ A) :
    ∑ x ∈ S, weight x ≤
      A * (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  have hscales : ∀ p ∈ S.image index,
      (2 : ℝ) ^ p.1 ≤ R ∧ (2 : ℝ) ^ p.2 ≤ T := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hindex x hx
  calc
    ∑ x ∈ S, weight x = ∑ p ∈ S.image index,
        ∑ x ∈ S with index x = p, weight x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem index hx) weight
    _ ≤ ∑ _p ∈ S.image index, A := Finset.sum_le_sum hgroup
    _ = A * ((S.image index).card : ℝ) := by simp [mul_comm]
    _ ≤ A * ((Real.log (2 * R) / Real.log 2) *
        (Real.log (2 * T) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (card_dyadic_pairs_le _ hR hT hscales) hA
    _ = _ := by ring

theorem thin_group_numeric {U Z R₁ R₂ R₃ C : ℝ}
    (hU : 0 < U) (hZ : 0 < Z) (hR : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC : 0 ≤ C) :
    C * U ^ 4 * Z ^ 2 * (R₁ ^ 2 / (U * Z)) *
        (R₂ ^ 2 / (U * Z)) * (R₃ / U) ≤ C * (R₁ * R₂ * R₃) ^ 2 := by
  have heq : C * U ^ 4 * Z ^ 2 * (R₁ ^ 2 / (U * Z)) *
      (R₂ ^ 2 / (U * Z)) * (R₃ / U) = C * R₁ ^ 2 * R₂ ^ 2 * R₃ * U := by
    field_simp
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hUR
    (show 0 ≤ C * R₁ ^ 2 * R₂ ^ 2 * R₃ by positivity)
  nlinarith

theorem thin_normal_group_numeric {U Y R₁ R₂ R₃ C : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hR : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC : 0 ≤ C) :
    C * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
        (R₂ ^ 2 / Y) * (R₃ / U) ≤ C * (R₁ * R₂ * R₃) ^ 2 := by
  have heq : C * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
      (R₂ ^ 2 / Y) * (R₃ / U) = C * R₁ ^ 2 * R₂ ^ 2 * R₃ * U := by
    field_simp
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hUR
    (show 0 ≤ C * R₁ ^ 2 * R₂ ^ 2 * R₃ by positivity)
  nlinarith

theorem dyadic_log_product_le {R₁ R₂ R₃ : ℝ}
    (h₂ : 1 ≤ R₂) (h₃ : 1 ≤ R₃) (h₂₁ : R₂ ≤ R₁) (h₃₁ : R₃ ≤ R₁) :
    (Real.log (2 * R₃) / Real.log 2) *
      (Real.log (2 * (R₂ * R₃)) / Real.log 2) ≤
        2 * (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  have h₁ : 1 ≤ R₁ := h₂.trans h₂₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ Real.log (2 * R₁) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    exact Real.log_nonneg (by linarith)
  have hleft : Real.log (2 * R₃) / Real.log 2 ≤
      Real.log (2 * R₁) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    exact Real.log_le_log (by linarith) (by linarith)
  have hmul : R₂ * R₃ ≤ R₁ * R₁ :=
    mul_le_mul h₂₁ h₃₁ (by linarith) (by linarith)
  have hright : Real.log (2 * (R₂ * R₃)) / Real.log 2 ≤
      2 * (Real.log (2 * R₁) / Real.log 2) := by
    have hp : 0 < 2 * (R₂ * R₃) := by positivity
    have hr : Real.log (2 * (R₂ * R₃)) ≤ 2 * Real.log (2 * R₁) := by
      calc
        Real.log (2 * (R₂ * R₃)) ≤ Real.log ((2 * R₁) ^ 2) :=
          Real.log_le_log hp (by nlinarith [sq_nonneg R₁])
        _ = _ := by rw [Real.log_pow]; norm_num
    have := div_le_div_of_nonneg_right hr hlog2.le
    simpa [mul_div_assoc] using this
  have hright0 : 0 ≤ Real.log (2 * (R₂ * R₃)) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    apply Real.log_nonneg
    nlinarith
  have hprod := mul_le_mul hleft hright hright0 hL
  nlinarith

theorem sum_le_of_dyadic_shell_estimates {α : Type*} [DecidableEq α]
    (S : Finset α) (u v weight : α → ℝ) {R T A : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hweight : ∀ x ∈ S, 0 ≤ weight x)
    (hvalue : ∀ x ∈ S, 1 ≤ u x ∧ u x ≤ R ∧ 1 ≤ v x ∧ v x ≤ T)
    (hshell : ∀ i j : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ v x ∧ v x < 2 ^ (j + 1)), weight x ≤ A) :
    ∑ x ∈ S, weight x ≤
      A * (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  classical
  have hex : ∀ x : α, ∃ p : ℕ × ℕ, x ∈ S →
      (2 : ℝ) ^ p.1 ≤ u x ∧ u x < 2 ^ (p.1 + 1) ∧
      (2 : ℝ) ^ p.2 ≤ v x ∧ v x < 2 ^ (p.2 + 1) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near (hvalue x hx).1 (by norm_num : (1 : ℝ) < 2)
      obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (hvalue x hx).2.2.1 (by norm_num : (1 : ℝ) < 2)
      exact ⟨(i,j), fun _ => ⟨hi, hi', hj, hj'⟩⟩
    · exact ⟨(0,0), fun h => (hx h).elim⟩
  choose index hindex using hex
  apply sum_le_of_dyadic_fibers S index weight hR hT hA
  · intro x hx
    exact ⟨(hindex x hx).1.trans (hvalue x hx).2.1,
      (hindex x hx).2.2.1.trans (hvalue x hx).2.2.2⟩
  · intro p hp
    have hsub : (S.filter fun x => index x = p) ⊆
        (S.filter fun x => (2 : ℝ) ^ p.1 ≤ u x ∧ u x < 2 ^ (p.1 + 1) ∧
          (2 : ℝ) ^ p.2 ≤ v x ∧ v x < 2 ^ (p.2 + 1)) := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨hxS, ?_⟩
      simpa [hxp] using hindex x hxS
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hweight x (Finset.mem_filter.mp hx).1)).trans (hshell p.1 p.2)

theorem sum_le_of_single_dyadic_shell_estimates {α : Type*} [DecidableEq α]
    (S : Finset α) (u weight : α → ℝ) {R A : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hweight : ∀ x ∈ S, 0 ≤ weight x)
    (hvalue : ∀ x ∈ S, 1 ≤ u x ∧ u x ≤ R)
    (hshell : ∀ i : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1)), weight x ≤ A) :
    ∑ x ∈ S, weight x ≤ A * (Real.log (2 * R) / Real.log 2) := by
  have h := sum_le_of_dyadic_shell_estimates S u (fun _ => 1) weight
    hR (by norm_num : (1 : ℝ) ≤ 1) hA hweight
    (fun x hx => ⟨(hvalue x hx).1, (hvalue x hx).2, le_rfl, le_rfl⟩)
  have hs : ∀ i j : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ 1 ∧ (1 : ℝ) < 2 ^ (j + 1)), weight x ≤ A := by
    intro i j
    apply le_trans _ (hshell i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hxS, hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.1⟩
    · intro x hx _
      exact hweight x (Finset.mem_filter.mp hx).1
  simpa [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))] using h hs

end Problem355.Anisotropic

end

end OAI
end

section -- MOD DELETION
namespace OAI

namespace Problem355.Alteration

theorem exists_large_subset_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ T.card + F.card ∧
      ∀ B ∈ F, ¬ B ⊆ T := by
  classical
  let chooseVertex (B : {B // B ∈ F}) : α := (hne B.1 B.2).choose
  have chooseVertex_mem (B : {B // B ∈ F}) : chooseVertex B ∈ B.1 :=
    (hne B.1 B.2).choose_spec
  let D : Finset α := F.attach.image chooseVertex
  have hD : D.card ≤ F.card := by
    calc
      D.card ≤ F.attach.card := Finset.card_image_le
      _ = F.card := Finset.card_attach
  refine ⟨S \ D, Finset.sdiff_subset, ?_, ?_⟩
  · exact (Finset.card_le_card_sdiff_add_card (s := S) (t := D)).trans (Nat.add_le_add_left hD _)
  · intro B hB hBT
    let b : {B // B ∈ F} := ⟨B, hB⟩
    have hbD : chooseVertex b ∈ D := Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hBT (chooseVertex_mem b))).2 hbD

theorem exists_large_subset_avoiding_sub {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ S.card - F.card ≤ T.card ∧
      ∀ B ∈ F, ¬ B ⊆ T := by
  obtain ⟨T, hTS, hcard, havoid⟩ := exists_large_subset_avoiding S F hne
  exact ⟨T, hTS, by omega, havoid⟩

theorem exists_subset_card_eq_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty)
    (n : ℕ) (hbudget : n + F.card ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = n ∧ ∀ B ∈ F, ¬ B ⊆ T := by
  obtain ⟨U, hUS, hcard, havoid⟩ := exists_large_subset_avoiding S F hne
  have hnU : n ≤ U.card := by omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hnU
  exact ⟨T, hTU.trans hUS, hTcard, fun B hB hBT => havoid B hB (hBT.trans hTU)⟩

end Problem355.Alteration

end OAI
end

section -- MOD DIGITENCODING
namespace OAI

namespace Problem355.DigitEncoding

theorem matched_indices {T a b c : ℕ} (ha : a < T) (hc : c < T)
    (h : a + T * b = (T + 1) * c) : a = c ∧ b = c := by
  have h' : a + T * b = c + T * c := by nlinarith
  have hmod := congrArg (fun x : ℕ => x % T) h'
  have hac : a = c := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using hmod
  subst a
  constructor
  · rfl
  · have hT : 0 < T := Nat.zero_lt_of_lt hc
    nlinarith

theorem no_small_congruent {h τ s t : ℤ} (hs : τ < |s|)
    (hcenter : 2 * |s| < h) (hcong : t ≡ s [ZMOD h]) : τ < |t| := by
  by_contra ht
  have ht' : |t| ≤ τ := le_of_not_gt ht
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hcong
  by_cases hm0 : m = 0
  · simp only [hm0, mul_zero, add_zero] at hm
    subst s
    omega
  · have hmabs : 1 ≤ |m| := by
      have := abs_pos.mpr hm0
      omega
    have hh : 0 < h := lt_of_le_of_lt (by positivity : 0 ≤ 2 * |s|) hcenter
    have hprod : h ≤ |h * m| := by
      rw [abs_mul, abs_of_pos hh]
      nlinarith
    have htri : |s - t| ≤ |s| + |t| := abs_sub s t
    have heq : s - t = h * m := by omega
    rw [heq] at htri
    omega

end Problem355.DigitEncoding

end OAI
end

section -- MOD DIVISORMOMENT
namespace OAI

open scoped BigOperators

namespace Problem355.DivisorMoment

theorem weighted_power_moment_le_geom_sum
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hB : 0 ≤ B)
    (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j) :
    (∑ ω, p ω * B ^ b ω) ≤
      ∑ j ∈ Finset.range (k + 1), (B * ρ) ^ j := by
  classical
  calc
    (∑ ω, p ω * B ^ b ω) ≤
        ∑ ω, p ω * (∑ j ∈ Finset.range (k + 1),
          if j ≤ b ω then B ^ j else 0) := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      have hsingle := Finset.single_le_sum
        (s := Finset.range (k + 1))
        (f := fun j => if j ≤ b ω then B ^ j else 0)
        (fun j _ => by split_ifs <;> positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb ω)))
      simpa using hsingle
    _ = ∑ j ∈ Finset.range (k + 1),
        B ^ j * (∑ ω, if j ≤ b ω then p ω else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (k + 1), B ^ j * ρ ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (htail j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (pow_nonneg hB j)
    _ = ∑ j ∈ Finset.range (k + 1), (B * ρ) ^ j := by
      simp_rw [mul_pow]

theorem weighted_power_moment_le_inv
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ < 1) :
    (∑ ω, p ω * B ^ b ω) ≤ 1 / (1 - B * ρ) := by
  apply (weighted_power_moment_le_geom_sum p b B ρ k hp hB hb htail).trans
  simpa using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1)
      (mul_nonneg hB hρ) hsmall)

theorem normalized_power_moment_le_inv
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : ∑ ω, p ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ < 1) :
    (∑ ω, p ω * B ^ b ω) ≤ 1 / (1 - B * ρ) := by
  apply weighted_power_moment_le_inv p b B ρ k hp hB hρ hb _ hsmall
  intro j hj
  rcases j with _ | j
  · simp [hmass]
  · exact htail (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj

theorem normalized_power_moment_le_two
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : ∑ ω, p ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ ≤ 1 / 2) :
    (∑ ω, p ω * B ^ b ω) ≤ 2 := by
  have heta : B * ρ < 1 := lt_of_le_of_lt hsmall (by norm_num)
  apply (normalized_power_moment_le_inv p b B ρ k hp hmass hB hρ hb
    htail heta).trans
  apply (div_le_iff₀ (sub_pos.mpr heta)).mpr
  nlinarith

theorem exceptional_weighted_moment_le
    {Λ : Type*} [Fintype Λ] (q M : Λ → ℝ) (E : Λ → Prop)
    [DecidablePred E] (C δ : ℝ)
    (hq : ∀ ℓ, 0 ≤ q ℓ) (hC : 0 ≤ C) (hM : ∀ ℓ, M ℓ ≤ C)
    (hE : (∑ ℓ, if E ℓ then q ℓ else 0) ≤ δ) :
    (∑ ℓ, if E ℓ then q ℓ * M ℓ else 0) ≤ C * δ := by
  calc
    (∑ ℓ, if E ℓ then q ℓ * M ℓ else 0) ≤
        ∑ ℓ, if E ℓ then q ℓ * C else 0 := by
      apply Finset.sum_le_sum
      intro ℓ _
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hM ℓ) (hq ℓ)
      · exact le_rfl
    _ = C * (∑ ℓ, if E ℓ then q ℓ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      split_ifs <;> simp [mul_comm]
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hE hC

theorem exceptional_divisor_moment_le
    {Λ Ω : Type*} [Fintype Λ] [Fintype Ω]
    (q : Λ → ℝ) (p : Λ → Ω → ℝ) (b : Λ → Ω → ℕ)
    (E : Λ → Prop) [DecidablePred E] (B ρ δ : ℝ) (k : ℕ)
    (hq : ∀ ℓ, 0 ≤ q ℓ) (hp : ∀ ℓ ω, 0 ≤ p ℓ ω)
    (hmass : ∀ ℓ, ∑ ω, p ℓ ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ℓ ω, b ℓ ω ≤ k)
    (htail : ∀ ℓ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ℓ ω then p ℓ ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ ≤ 1 / 2)
    (hE : (∑ ℓ, if E ℓ then q ℓ else 0) ≤ δ) :
    (∑ ℓ, if E ℓ then q ℓ * (∑ ω, p ℓ ω * B ^ b ℓ ω) else 0)
      ≤ 2 * δ := by
  apply exceptional_weighted_moment_le q
    (fun ℓ => ∑ ω, p ℓ ω * B ^ b ℓ ω) E 2 δ hq (by norm_num) _ hE
  intro ℓ
  exact normalized_power_moment_le_two (p ℓ) (b ℓ) B ρ k
    (hp ℓ) (hmass ℓ) hB hρ (hb ℓ) (htail ℓ) hsmall

end Problem355.DivisorMoment

end OAI
end

section -- MOD FINALSCALING
namespace OAI

noncomputable section

namespace Problem355

theorem scaled_area_implies_power_bound
    {n r a A : ℝ} (hn : 0 < n) (hr : 64 ≤ r) (hA : 0 < A)
    (hnA : n ≤ Real.rpow r A) (harea : r ^ 2 / 64 ≤ n ^ 2 * a) :
    Real.rpow n (-2 + 1 / A) ≤ a := by
  simp only [Real.rpow_eq_pow] at hnA ⊢
  have hr0 : 0 ≤ r := by linarith
  have hroot : n ^ (1 / A) ≤ r := by
    have h := Real.rpow_le_rpow (le_of_lt hn) hnA (le_of_lt (one_div_pos.mpr hA))
    rw [← Real.rpow_mul hr0, mul_one_div_cancel (ne_of_gt hA), Real.rpow_one] at h
    exact h
  have hrsq : r ≤ r ^ 2 / 64 := by nlinarith
  rw [show -2 + 1 / A = 1 / A - 2 by ring,
    Real.rpow_sub hn, Real.rpow_two]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  calc
    n ^ (1 / A) ≤ r := hroot
    _ ≤ r ^ 2 / 64 := hrsq
    _ ≤ n ^ 2 * a := harea
    _ = a * n ^ 2 := mul_comm _ _

theorem scaled_area_implies_heilbronn_power
    {n r a K : ℝ} (hn : 0 < n) (hr : 64 ≤ r) (hK : 0 < K)
    (hnK : n ≤ Real.rpow r (100000 * K))
    (harea : r ^ 2 / 64 ≤ n ^ 2 * a) :
    Real.rpow n (-2 + 1 / (100000 * K)) ≤ a := by
  apply scaled_area_implies_power_bound hn hr (mul_pos (by norm_num) hK) hnK harea

theorem sample_size_scaled_area
    {n r N τ a : ℝ} (hr : 0 ≤ r) (hN : 0 < N) (hτ : 0 < τ)
    (hsample : r * Real.sqrt (N ^ 3 / τ) / 2 ≤ n)
    (harea : τ / (16 * N ^ 3) ≤ a) :
    r ^ 2 / 64 ≤ n ^ 2 * a := by
  have hsize : 0 ≤ r * Real.sqrt (N ^ 3 / τ) / 2 := by positivity
  have hsq : (r * Real.sqrt (N ^ 3 / τ) / 2) ^ 2 ≤ n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsample) (add_nonneg hsize (hsize.trans hsample))]
  have hscale : 0 ≤ τ / (16 * N ^ 3) := by positivity
  calc
    r ^ 2 / 64 = (r * Real.sqrt (N ^ 3 / τ) / 2) ^ 2 *
        (τ / (16 * N ^ 3)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N ^ 3 / τ)]
      field_simp
      ring
    _ ≤ n ^ 2 * (τ / (16 * N ^ 3)) := mul_le_mul_of_nonneg_right hsq hscale
    _ ≤ n ^ 2 * a := mul_le_mul_of_nonneg_left harea (sq_nonneg n)

end Problem355

end

end OAI
end

section -- MOD LATTICEPACKING
namespace OAI

open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal

namespace Problem355.LatticePacking

theorem card_mul_measure_le {G E : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableSpace E] [AddAction G E]
    [MeasurableVAdd G E] (μ : Measure E) [VAddInvariantMeasure G E μ]
    {F T : Set E} (hF : IsAddFundamentalDomain G F μ)
    (A : Finset G) (hAT : ∀ a ∈ A, a +ᵥ F ⊆ T) :
    (A.card : ℝ≥0∞) * μ F ≤ μ T := by
  calc
    (A.card : ℝ≥0∞) * μ F = ∑ a ∈ A, μ (a +ᵥ F) := by
      simp [measure_vadd, nsmul_eq_mul]
    _ = μ (⋃ a ∈ A, a +ᵥ F) := by
      symm
      exact measure_biUnion_finset₀
        (fun a _ b _ hab => hF.aedisjoint hab)
        (fun a _ => hF.nullMeasurableSet.vadd a)
    _ ≤ μ T := measure_mono (iUnion_subset fun a => iUnion_subset (hAT a))

theorem card_mul_measure_le_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (L : AddSubgroup E) {F : Set E} (hF : IsAddFundamentalDomain L F μ)
    (A : Finset L) (c : E) (R D : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hFD : F ⊆ Metric.closedBall 0 D) :
    (A.card : ℝ≥0∞) * μ F ≤ μ (Metric.closedBall c (R + D)) := by
  apply card_mul_measure_le μ hF A
  intro a ha y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have ha' : ‖(a : E) - c‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hA a ha
  have hx' : ‖x‖ ≤ D := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hFD hx
  change dist ((a : E) + x) c ≤ R + D
  rw [dist_eq_norm, show (a : E) + x - c = ((a : E) - c) + x by abel]
  exact (norm_add_le _ _).trans (add_le_add ha' hx')

theorem fundamentalDomain_subset_closedBall {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E) :
    ZSpan.fundamentalDomain b ⊆ Metric.closedBall 0 (∑ i, ‖b i‖) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := congrArg norm (b.sum_repr x).symm
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hx i).2.le

theorem card_mul_measure_le_basis {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (μ : Measure E) [IsAddHaarMeasure μ]
    (b : Module.Basis ι ℝ E)
    (A : Finset (Submodule.span ℤ (Set.range b))) (c : E) (R : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R) :
    (A.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≤
      μ (Metric.closedBall c (R + ∑ i, ‖b i‖)) := by
  exact card_mul_measure_le_closedBall μ
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (ZSpan.isAddFundamentalDomain' b μ) A c R _ hA
    (fundamentalDomain_subset_closedBall b)

theorem plane_card_mul_area_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin 2) ℝ E)
    (A : Finset (Submodule.span ℤ (Set.range b)))
    (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hb : ∀ i, ‖b i‖ ≤ R) :
    (A.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤
      9 * Real.pi * R ^ 2 := by
  have hFD : ZSpan.fundamentalDomain b ⊆ Metric.closedBall 0 (2 * R) := by
    refine (fundamentalDomain_subset_closedBall b).trans (Metric.closedBall_subset_closedBall ?_)
    simpa [Fin.sum_univ_two, two_mul] using add_le_add (hb 0) (hb 1)
  have h := card_mul_measure_le_closedBall volume
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (ZSpan.isAddFundamentalDomain' b volume) A c R (2 * R) hA hFD
  have hdim : Module.finrank ℝ E = 2 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hvol : volume (Metric.closedBall c (R + 2 * R)) =
      ENNReal.ofReal (R + 2 * R) ^ 2 * ENNReal.ofReal Real.pi := by
    simpa [hdim] using InnerProductSpace.volume_closedBall_of_dim_even
      (k := 1) (by simpa using hdim) c (R + 2 * R)
  rw [hvol] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ R + 2 * R),
    ENNReal.toReal_ofReal Real.pi_pos.le] at h'
  change (A.card : ℝ) * (volume (ZSpan.fundamentalDomain b)).toReal ≤ _
  nlinarith [h']

theorem card_le_relIndex_mul {E : Type*} [NormedAddCommGroup E]
    (H L : AddSubgroup E) [Finite (L ⧸ H.addSubgroupOf L)]
    (A : Finset L) (c : E) (R C : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hH : ∀ (B : Finset H) (d : E),
      (∀ b ∈ B, (b : E) ∈ Metric.closedBall d R) → (B.card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ (H.relIndex L : ℝ) * C := by
  classical
  let Q := L ⧸ H.addSubgroupOf L
  let : Fintype Q := Fintype.ofFinite Q
  let f : L → Q := QuotientAddGroup.mk
  have hfiber (q : Q) : ((A.filter fun a => f a = q).card : ℝ) ≤ C := by
    let S := A.filter fun a => f a = q
    have hmem (a : L) (ha : a ∈ S) : (a - q.out : L) ∈ H.addSubgroupOf L := by
      apply QuotientAddGroup.eq_iff_sub_mem.mp
      exact (Finset.mem_filter.mp ha).2.trans (Quotient.out_eq q).symm
    let shift : {a // a ∈ S} → H := fun a =>
      ⟨(a.1 : E) - (q.out : E), hmem a.1 a.2⟩
    have hinj : Function.Injective shift := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      simpa only [shift, sub_left_inj] using (congrArg Subtype.val hab)
    let B := S.attach.image shift
    have hcard : B.card = S.card :=
      (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
    rw [← hcard]
    apply hH B (c - (q.out : E))
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    change dist ((a.1 : E) - (q.out : E)) (c - (q.out : E)) ≤ R
    simpa only [dist_sub_right, Metric.mem_closedBall] using hA a.1 (Finset.mem_filter.mp a.2).1
  have hdecomp : A.card = ∑ q : Q, (A.filter fun a => f a = q).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    (A.card : ℝ) = ∑ q : Q, ((A.filter fun a => f a = q).card : ℝ) := by
      rw [hdecomp, Nat.cast_sum]
    _ ≤ ∑ _q : Q, C := Finset.sum_le_sum (fun q _ => hfiber q)
    _ = (H.relIndex L : ℝ) * C := by
      simp [AddSubgroup.relIndex, AddSubgroup.index, Q, Nat.card_eq_fintype_card,
        nsmul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem plane_card_le_of_short_basis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E)
    (hbL : ∀ i, b i ∈ L)
    (A : Finset L) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hb : ∀ i, ‖b i‖ ≤ R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  let H := Submodule.span ℤ (Set.range b)
  have hHL : H ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hbL i
  have hHpos : 0 < ZLattice.covolume H := ZLattice.covolume_pos H volume
  have hLpos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' H L hHL
  have hindex : H.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hratio
    exact (ne_of_gt (div_pos hHpos hLpos)) hratio
  let : Finite (L.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf L.toAddSubgroup) :=
    AddSubgroup.index_ne_zero_iff_finite.mp hindex
  have hbound : (A.card : ℝ) ≤
      (H.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        (9 * Real.pi * R ^ 2 / ZLattice.covolume H) := by
    apply card_le_relIndex_mul H.toAddSubgroup L.toAddSubgroup A c R _ hA
    intro B d hB
    apply (le_div_iff₀ hHpos).mpr
    have h := plane_card_mul_area_le b B d R hR hB hb
    have hvol : ZLattice.covolume H = volume.real (ZSpan.fundamentalDomain b) :=
      ZLattice.covolume_eq_measure_fundamentalDomain H volume
        (ZSpan.isAddFundamentalDomain b volume)
    rwa [hvol]
  exact calc
    (A.card : ℝ) ≤ (H.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        (9 * Real.pi * R ^ 2 / ZLattice.covolume H) := hbound
    _ = 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
      rw [← hratio]
      field_simp

theorem plane_card_le_of_short_independent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin 2 → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L)
    (A : Finset L) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hvn : ∀ i, ‖v i‖ ≤ R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simpa using hdim.symm)
  apply plane_card_le_of_short_basis L b (by simpa [b] using hvL) A c R hR hA
  simpa [b] using hvn

theorem card_tuples_le_pow {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Finset (Fin m → α)) (C : ℝ)
    (hA : ∀ i, ((A.image (fun a => a i)).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ C ^ m := by
  classical
  let B : Fin m → Finset α := fun i => A.image (fun a => a i)
  have hsub : A ⊆ Fintype.piFinset B := by
    intro a ha
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hcard : A.card ≤ ∏ i, (B i).card := by
    simpa only [Fintype.card_piFinset] using Finset.card_le_card hsub
  exact calc
    (A.card : ℝ) ≤ ∏ i, ((B i).card : ℝ) := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hcard
    _ ≤ ∏ _i : Fin m, C :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hA i)
    _ = C ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem plane_spanning_triples_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨i, j, hij⟩ := hpair a ha
    let v : Fin 2 → E := ![(a i : E), (a j : E)]
    have hvL : ∀ k, v k ∈ L := by
      intro k
      fin_cases k <;> exact Subtype.coe_prop _
    have hvn : ∀ k, ‖v k‖ ≤ R := by
      intro k
      fin_cases k
      · exact hA a ha i
      · exact hA a ha j
    let B : Fin 3 → Finset L := fun k => A.image (fun t => t k)
    have hB (k : Fin 3) : ((B k).card : ℝ) ≤
        9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
      apply plane_card_le_of_short_independent hdim L v hij hvL (B k) 0 R hR _ hvn
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hA t ht k
    exact card_tuples_le_pow A _ hB
  · have hzero : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst A
    simp only [Finset.card_empty, Nat.cast_zero]
    exact pow_nonneg (div_nonneg (by positivity) (ZLattice.covolume_pos L volume).le) 3

theorem affine_plane_card_le {P E : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : P →ₗᵢ[ℝ] E) (hdim : Module.finrank ℝ P = 2)
    (L : Submodule ℤ P) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin 2 → P) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L)
    (A : Finset E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hvn : ∀ i, ‖v i‖ ≤ R)
    (hdiff : ∀ a ∈ A, ∀ b ∈ A, ∃ u : L, e (u : P) = a - b) :
    (A.card : ℝ) ≤ 36 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  classical
  rcases A.eq_empty_or_nonempty with hzero | ⟨a0, ha0⟩
  · subst A
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by positivity) (ZLattice.covolume_pos L volume).le
  choose u hu using fun a : {a // a ∈ A} => hdiff a.1 a.2 a0 ha0
  have hinj : Function.Injective u := by
    intro a b hab
    have h := congrArg (fun w : L => e (w : P)) hab
    rw [hu a, hu b] at h
    exact Subtype.ext (sub_left_inj.mp h)
  let B : Finset L := A.attach.image u
  have hcard : B.card = A.card :=
    (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
  have hB : ∀ b ∈ B, (b : P) ∈ Metric.closedBall 0 (2 * R) := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, ← e.norm_map (u a : P), hu a]
    exact (norm_sub_le _ _).trans (by linarith [hA a.1 a.2, hA a0 ha0])
  have hvn' : ∀ i, ‖v i‖ ≤ 2 * R := fun i => (hvn i).trans (by linarith)
  have hbound := plane_card_le_of_short_independent hdim L v hv hvL B 0 (2 * R)
    (by positivity) hB hvn'
  exact calc
    (A.card : ℝ) = (B.card : ℝ) := by rw [hcard]
    _ ≤ 9 * Real.pi * (2 * R) ^ 2 / ZLattice.covolume L := hbound
    _ = 36 * Real.pi * R ^ 2 / ZLattice.covolume L := by ring

theorem kernel_fiber_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hdim : Module.finrank ℝ f.ker = 2)
    [DiscreteTopology (ZLattice.comap ℝ Λ f.ker.subtype)]
    [IsZLattice ℝ (ZLattice.comap ℝ Λ f.ker.subtype)]
    (v : Fin 2 → f.ker) (hv : LinearIndependent ℝ v)
    (hvΛ : ∀ i, (v i : E) ∈ Λ)
    (A : Finset E) (R c : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hvn : ∀ i, ‖v i‖ ≤ R)
    (hΛ : ∀ a ∈ A, a ∈ Λ) (hf : ∀ a ∈ A, f a = c) :
    (A.card : ℝ) ≤ 36 * Real.pi * R ^ 2 /
      ZLattice.covolume (ZLattice.comap ℝ Λ f.ker.subtype) := by
  apply affine_plane_card_le f.ker.subtypeₗᵢ hdim
    (ZLattice.comap ℝ Λ f.ker.subtype) v hv hvΛ A R hR hA hvn
  intro a ha b hb
  have hab : a - b ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, hf a ha, hf b hb, sub_self]
  exact ⟨⟨⟨a - b, hab⟩, Λ.sub_mem (hΛ a ha) (hΛ b hb)⟩, rfl⟩

end Problem355.LatticePacking

end OAI
end

section -- MOD LATTICERESIDUES
namespace OAI

namespace Problem355.LatticeResidues

open Finset

theorem eq_of_ediv_eq_of_emod_eq {a b q : ℤ}
    (hdiv : a / q = b / q) (hmod : a % q = b % q) : a = b := by
  calc
    a = a / q * q + a % q := (Int.ediv_mul_add_emod a q).symm
    _ = b / q * q + b % q := by rw [hdiv, hmod]
    _ = b := Int.ediv_mul_add_emod b q

theorem card_residue_interval_le (S : Finset ℤ) (lo hi q r : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi ∧ x % q = r) :
    S.card ≤ (hi / q - lo / q + 1).toNat := by
  have hinj : Set.InjOn (fun x : ℤ => x / q) S := by
    intro a ha b hb hab
    exact eq_of_ediv_eq_of_emod_eq hab ((hS a ha).2.2.trans (hS b hb).2.2.symm)
  have hsub : S.image (fun x : ℤ => x / q) ⊆ Icc (lo / q) (hi / q) := by
    intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    exact mem_Icc.mpr ⟨Int.ediv_le_ediv hq (hS a ha).1,
      Int.ediv_le_ediv hq (hS a ha).2.1⟩
  calc
    S.card = (S.image (fun x : ℤ => x / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc (lo / q) (hi / q)).card := card_le_card hsub
    _ = (hi / q - lo / q + 1).toNat := by
      rw [Int.card_Icc]
      congr 1
      omega

theorem card_residue_box_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℤ)) (lo hi r : ι → ℤ) (q : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ hi i ∧ x i % q = r i) :
    S.card ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
  classical
  let T : ι → Finset ℤ := fun i => (Icc (lo i) (hi i)).filter (fun x => x % q = r i)
  have hsub : S ⊆ Fintype.piFinset T := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS x hx i).1, (hS x hx i).2.1⟩,
      (hS x hx i).2.2⟩
  calc
    S.card ≤ (Fintype.piFinset T).card := card_le_card hsub
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
      apply prod_le_prod
      intro i _
      apply card_residue_interval_le (T i) (lo i) (hi i) q (r i) hq
      intro x hx
      rcases mem_filter.mp hx with ⟨hbox, hmod⟩
      exact ⟨(mem_Icc.mp hbox).1, (mem_Icc.mp hbox).2, hmod⟩

theorem card_residue_cube_le (d : ℕ) (S : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (r : Fin d → ℤ) (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi ∧ x i % q = r i) :
    S.card ≤ (hi / q - lo / q + 1).toNat ^ d := by
  simpa using card_residue_box_le S (fun _ => lo) (fun _ => hi) r q hq hS

theorem card_residue_classes_cube_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (hi / q - lo / q + 1).toNat ^ d := by
  classical
  calc
    S.card = ∑ r ∈ A, (S.filter (fun x => (fun i => x i % q) = r)).card :=
      card_eq_sum_card_fiberwise hres
    _ ≤ ∑ _r ∈ A, (hi / q - lo / q + 1).toNat ^ d := by
      apply sum_le_sum
      intro r _hr
      apply card_residue_cube_le d _ lo hi q r hq
      intro x hx i
      rcases mem_filter.mp hx with ⟨hxS, hxres⟩
      exact ⟨(hbox x hxS i).1, (hbox x hxS i).2, congrFun hxres i⟩
    _ = A.card * (hi / q - lo / q + 1).toNat ^ d := by simp

theorem symmetric_quotient_bound (R q : ℤ) (_hR : 0 ≤ R) (hq : 0 < q) :
    (R / q - (-R) / q + 1).toNat ≤ (2 * (R / q) + 2).toNat := by
  apply Int.toNat_le_toNat
  rw [Int.neg_ediv]
  have hsign : q.sign = 1 := Int.sign_eq_one_of_pos hq
  rw [hsign]
  split_ifs <;> omega

theorem card_symmetric_residue_classes_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (R q : ℤ) (hR : 0 ≤ R) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, -R ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (2 * (R / q) + 2).toNat ^ d := by
  exact (card_residue_classes_cube_le d S A (-R) R q hq hbox hres).trans
    (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left (symmetric_quotient_bound R q hR hq) d))

theorem card_symmetric_residue_classes_mul_pow_le (d : ℕ)
    (S A : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ d ≤ A.card * (4 * R) ^ d := by
  have hs : S.card ≤ A.card * (2 * (R / q) + 2) ^ d := by
    have h := card_symmetric_residue_classes_le d S A (R : ℤ) (q : ℤ)
      (by positivity) (by exact_mod_cast hq) hbox hres
    rw [← Int.natCast_ediv, ← Nat.cast_ofNat, ← Nat.cast_mul,
      ← Nat.cast_ofNat, ← Nat.cast_add, Int.toNat_natCast] at h
    exact h
  have hscale : (2 * (R / q) + 2) * q ≤ 4 * R := by
    have hfloor : R / q * q ≤ R := Nat.div_mul_le_self R q
    nlinarith
  calc
    S.card * q ^ d ≤ (A.card * (2 * (R / q) + 2) ^ d) * q ^ d :=
      Nat.mul_le_mul_right (q ^ d) hs
    _ = A.card * ((2 * (R / q) + 2) * q) ^ d := by rw [mul_pow]; ring
    _ ≤ A.card * (4 * R) ^ d :=
      Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left hscale d)

theorem card_thin_residue_classes_mul_sq_le
    (S A : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hA : A.card ≤ q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  have h := card_symmetric_residue_classes_mul_pow_le 3 S A R q hq hqR hbox hres
  have h' : (S.card * q ^ 2) * q ≤ ((4 * R) ^ 3) * q := by
    calc
      (S.card * q ^ 2) * q = S.card * q ^ 3 := by ring
      _ ≤ A.card * (4 * R) ^ 3 := h
      _ ≤ q * (4 * R) ^ 3 := Nat.mul_le_mul_right _ hA
      _ = ((4 * R) ^ 3) * q := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h' hq

theorem card_modular_line_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (delta : Fin 3 → ZMod q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hline : ∀ x ∈ S, ∃ a : ZMod q, ∀ i, (x i : ZMod q) = a * delta i) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let A : Finset (Fin 3 → ℤ) :=
    univ.image (fun a : ZMod q => fun i => ((a * delta i).val : ℤ))
  apply card_thin_residue_classes_mul_sq_le S A R q hq hqR
  · calc
      A.card ≤ (univ : Finset (ZMod q)).card := card_image_le
      _ = q := by simp
  · exact hbox
  · intro x hx
    obtain ⟨a, ha⟩ := hline x hx
    apply mem_image.mpr
    refine ⟨a, mem_univ _, ?_⟩
    funext i
    rw [← ha i, ZMod.val_intCast]

end Problem355.LatticeResidues

end OAI
end

section -- MOD LATTICESHELL
namespace OAI

namespace Problem355.LatticeShell

open Finset

theorem sum_powers_le_twice_last (B : ℝ) (hB : 2 ≤ B)
    (f : ℕ → ℕ) (hf : ∀ j, f j + 1 ≤ f (j + 1)) (e : ℕ) :
    ∑ j ∈ range (e + 1), B ^ f j ≤ 2 * B ^ f e := by
  have hB0 : 0 ≤ B := by linarith
  induction e with
  | zero =>
    simp only [zero_add, sum_range_one]
    linarith [pow_nonneg hB0 (f 0)]
  | succ e ih =>
    rw [sum_range_succ]
    have hstep : 2 * B ^ f e ≤ B ^ f (e + 1) := by
      calc
        2 * B ^ f e ≤ B * B ^ f e :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hB0 _)
        _ = B ^ (f e + 1) := by rw [pow_succ]; ring
        _ ≤ B ^ f (e + 1) := pow_le_pow_right₀ (by linarith) (hf e)
    linarith

theorem sum_divisor_exponents_le (B : ℝ) (hB : 2 ≤ B)
    (b e : ℕ) (hbe : b ≤ e) :
    ∑ j ∈ range (e + 1), B ^ (2 * j - (j - b)) ≤ 2 * B ^ (b + e) := by
  have hstep : ∀ j : ℕ,
      (2 * j - (j - b)) + 1 ≤ 2 * (j + 1) - (j + 1 - b) := by
    intro j
    omega
  have hlast : 2 * e - (e - b) = b + e := by omega
  simpa only [hlast] using
    sum_powers_le_twice_last B hB (fun j => 2 * j - (j - b)) hstep e

theorem card_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ s, ∀ i, x i % q = r i) :
    s.card ≤ (hi / q + 1 - lo / q).toNat ^ d := by
  classical
  let F : ↥s → (Fin d → ↥(Icc (lo / q) (hi / q))) := fun x i =>
    ⟨x.val i / q, mem_Icc.mpr
      ⟨Int.ediv_le_ediv hq (hbox x.val x.property i).1,
       Int.ediv_le_ediv hq (hbox x.val x.property i).2⟩⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hdiv : x.val i / q = y.val i / q :=
      congrArg Subtype.val (congrFun hxy i)
    calc
      x.val i = x.val i % q + q * (x.val i / q) :=
        (Int.emod_add_mul_ediv _ _).symm
      _ = y.val i % q + q * (y.val i / q) := by
        rw [hdiv, hres x.val x.property i, hres y.val y.property i]
      _ = y.val i := Int.emod_add_mul_ediv _ _
  have hc := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Int.card_Icc] using hc

theorem symmetric_quotient_length_le (R q : ℕ) (hq : 0 < q) :
    ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ≤ 2 * (R / q) + 2 := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  apply Int.toNat_le.mpr
  rw [Int.neg_ediv]
  have hs : (q : ℤ).sign = 1 := Int.sign_eq_one_of_pos hqz
  rw [hs]
  push_cast
  rw [← Int.natCast_ediv]
  split_ifs <;> omega

theorem card_symmetric_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (R q : ℕ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, x i % (q : ℤ) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  calc
    s.card ≤ ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ^ d :=
      card_box_residue_le s (-(R : ℤ)) R q (by exact_mod_cast hq) r hbox hres
    _ ≤ (2 * (R / q) + 2) ^ d :=
      Nat.pow_le_pow_left (symmetric_quotient_length_le R q hq) d

theorem card_symmetric_box_zmod_residue_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (r : Fin d → ZMod q)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, (x i : ZMod q) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  let : NeZero q := ⟨by omega⟩
  apply card_symmetric_box_residue_le s R q hq (fun i => ((r i).val : ℤ)) hbox
  intro x hx i
  rw [← ZMod.val_intCast, hres x hx i]

theorem card_symmetric_box_residues_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    s.card ≤ (2 * (R / q) + 2) ^ d * T.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hres
  intro r hr
  apply card_symmetric_box_zmod_residue_le _ R q hq r
  · intro x hx i
    exact hbox x (mem_filter.mp hx).1 i
  · intro x hx i
    exact congrFun (mem_filter.mp hx).2 i

theorem card_symmetric_box_residues_le_real {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 1 ≤ (R : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hq0).mpr
    simpa using (show (q : ℝ) ≤ R by exact_mod_cast hqR)
  have hdiv : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hfactor : ((2 * (R / q) + 2 : ℕ) : ℝ) ≤ 4 * (R : ℝ) / (q : ℝ) := by
    push_cast
    rw [mul_div_assoc]
    linarith
  have hcount : (s.card : ℝ) ≤
      ((2 * (R / q) + 2 : ℕ) : ℝ) ^ d * (T.card : ℝ) := by
    exact_mod_cast card_symmetric_box_residues_le s R q hq T hbox hres
  exact hcount.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hfactor d) (by positivity))

theorem card_symmetric_box_of_residue_density_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q)) (D : ℝ) (hD : 0 < D)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T)
    (hT : (T.card : ℝ) ≤ (q : ℝ) ^ d / D) :
    (s.card : ℝ) ≤ 4 ^ d * (R : ℝ) ^ d / D := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) :=
      card_symmetric_box_residues_le_real s R q hq hqR T hbox hres
    _ ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * ((q : ℝ) ^ d / D) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 4 ^ d * (R : ℝ) ^ d / D := by
      rw [div_pow, mul_pow]
      field_simp

end Problem355.LatticeShell

end OAI
end

section -- MOD ORBITCARDINALITY
namespace OAI

namespace Problem355.OrbitCardinality

variable {G U X : Type*} [Group G] [Group U] [MulAction G X]

theorem relIndex_mul_index_comm (H N : Subgroup G) :
    H.relIndex N * N.index = H.index * N.relIndex H := by
  calc
    H.relIndex N * N.index = (H ⊓ N).index := by
      rw [← Subgroup.inf_relIndex_right H N]
      exact Subgroup.relIndex_mul_index inf_le_right
    _ = N.relIndex H * H.index := by
      rw [← Subgroup.inf_relIndex_left H N]
      exact (Subgroup.relIndex_mul_index inf_le_left).symm
    _ = H.index * N.relIndex H := Nat.mul_comm _ _

theorem stabilizer_subgroup (N : Subgroup G) (x : X) :
    (MulAction.stabilizer G x).subgroupOf N = MulAction.stabilizer N x := by
  ext g
  rfl

theorem kernel_orbit_card_mul_card (f : G →* U) (hf : Function.Surjective f) (x : X) :
    Nat.card (MulAction.orbit f.ker x) * Nat.card U =
      Nat.card (MulAction.orbit G x) * Nat.card ((MulAction.stabilizer G x).map f) := by
  have h := relIndex_mul_index_comm (MulAction.stabilizer G x) f.ker
  rw [Subgroup.relIndex, stabilizer_subgroup, MulAction.index_stabilizer,
    Subgroup.index_ker, f.range_eq_top_of_surjective hf,
    Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup U) ≃* U).toEquiv,
    MulAction.index_stabilizer, Subgroup.relIndex_ker] at h
  exact h

def orbitFiberEquivStabilizer (x : X) (g : G) :
    {a : G // a • x = g • x} ≃ MulAction.stabilizer G x where
  toFun a := ⟨g⁻¹ * a.1, by
    change (g⁻¹ * a.1) • x = x
    rw [mul_smul, a.2, inv_smul_smul]⟩
  invFun a := ⟨g * a.1, by
    rw [mul_smul, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    simp
  right_inv a := by
    apply Subtype.ext
    simp

theorem card_orbit_fiber (x y : X) (hy : y ∈ MulAction.orbit G x) :
    Nat.card {g : G // g • x = y} = Nat.card (MulAction.stabilizer G x) := by
  obtain ⟨g, rfl⟩ := hy
  exact Nat.card_congr (orbitFiberEquivStabilizer x g)

theorem orbit_card_mul_stabilizer_card (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
      Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)

theorem orbit_bound_of_cardinal_estimates
    {o small total stab image u h D E c : ℝ}
    (ho : 0 ≤ o) (hu : 0 < u) (hh : 0 < h) (hD : 0 < D) (hE : 0 < E)
    (horbit : o * stab = total) (hkernel : small * u = o * image)
    (htotal : c * h ^ 9 ≤ total) (hstab : stab ≤ D ^ 3 * E ^ 3)
    (himage : E * u ≤ h * image) :
    c * h ^ 8 / (D ^ 3 * E ^ 2) ≤ small := by
  have hmul : (c * h ^ 8) * (h * E * u) ≤
      (small * (D ^ 3 * E ^ 2)) * (h * E * u) := by
    calc
      (c * h ^ 8) * (h * E * u) = c * h ^ 9 * (E * u) := by ring
      _ ≤ total * (E * u) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = o * stab * (E * u) := by rw [horbit]
      _ ≤ o * (D ^ 3 * E ^ 3) * (E * u) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hstab ho
        · positivity
      _ ≤ o * (D ^ 3 * E ^ 3) * (h * image) :=
        mul_le_mul_of_nonneg_left himage (by positivity)
      _ = (o * image) * (D ^ 3 * E ^ 3) * h := by ring
      _ = (small * u) * (D ^ 3 * E ^ 3) * h := by rw [hkernel]
      _ = (small * (D ^ 3 * E ^ 2)) * (h * E * u) := by ring
  apply (div_le_iff₀ (show 0 < D ^ 3 * E ^ 2 by positivity)).2
  exact le_of_mul_le_mul_right hmul (by positivity)

theorem kernel_orbit_bound [Finite G] [Finite U]
    (f : G →* U) (hf : Function.Surjective f) (x : X)
    {h D E c : ℝ} (hh : 0 < h) (hD : 0 < D) (hE : 0 < E)
    (htotal : c * h ^ 9 ≤ (Nat.card G : ℝ))
    (hstab : (Nat.card (MulAction.stabilizer G x) : ℝ) ≤ D ^ 3 * E ^ 3)
    (himage : E * (Nat.card U : ℝ) ≤
      h * (Nat.card ((MulAction.stabilizer G x).map f) : ℝ)) :
    c * h ^ 8 / (D ^ 3 * E ^ 2) ≤ (Nat.card (MulAction.orbit f.ker x) : ℝ) := by
  have hu : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos (α := U)
  have horbit : (Nat.card (MulAction.orbit G x) : ℝ) *
      Nat.card (MulAction.stabilizer G x) = Nat.card G := by
    exact_mod_cast orbit_card_mul_stabilizer_card (G := G) x
  have hkernel : (Nat.card (MulAction.orbit f.ker x) : ℝ) * Nat.card U =
      (Nat.card (MulAction.orbit G x) : ℝ) *
        Nat.card ((MulAction.stabilizer G x).map f) := by
    exact_mod_cast kernel_orbit_card_mul_card f hf x
  exact orbit_bound_of_cardinal_estimates (Nat.cast_nonneg _) hu hh hD hE
    horbit hkernel htotal hstab himage

end Problem355.OrbitCardinality

end OAI
end

section -- MOD PAIRINGDIVISOR
namespace OAI

namespace Problem355.PairingDivisor

variable {ι : Type*} [Fintype ι]

def dotHom (x : ι → ℤ) : (ι → ℤ) →+ ℤ :=
  (dotProductBilin ℤ ℤ x).toAddMonoidHom

@[simp] theorem dotHom_apply (x v : ι → ℤ) : dotHom x v = dotProduct x v := rfl

theorem exists_pairing_divisor
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    ∃ g : ℕ, 0 < g ∧ g ∣ E ∧
      L.map (dotHom x) = AddSubgroup.zmultiples (g : ℤ) ∧
      (∀ v ∈ L, (g : ℤ) ∣ dotProduct x v) ∧
      ∃ u ∈ L, dotProduct x u = (g : ℤ) := by
  have hEimage : (E : ℤ) ∈ L.map (dotHom x) := by
    apply AddSubgroup.mem_map.mpr
    refine ⟨E • z, hcontain z, ?_⟩
    change dotProduct x (E • z) = (E : ℤ)
    rw [dotProduct_smul, hprimitive]
    simp
  obtain ⟨a, ha⟩ :=
    (L.map (dotHom x)).isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  have ha0 : a ≠ 0 := by
    intro hz
    have hbad := hEimage
    rw [← ha, hz] at hbad
    have heq : (E : ℤ) = 0 := by simpa using hbad
    exact (Nat.ne_of_gt hE) (by exact_mod_cast heq)
  have hmap : L.map (dotHom x) = AddSubgroup.zmultiples (a.natAbs : ℤ) :=
    ((Int.zmultiples_natAbs a).trans ha).symm
  have hdivE : (a.natAbs : ℤ) ∣ (E : ℤ) := by
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact hEimage
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, by exact_mod_cast hdivE, hmap, ?_, ?_⟩
  · intro v hv
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩
  · have hgmem : (a.natAbs : ℤ) ∈ L.map (dotHom x) := by
      rw [hmap]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨u, hu, heq⟩ := AddSubgroup.mem_map.mp hgmem
    exact ⟨u, hu, heq⟩

theorem integer_subgroup_eq_zmultiples_index (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  have hindex : H.index = a.natAbs := by rw [← ha, Int.index_zmultiples]
  rw [hindex, Int.zmultiples_natAbs]
  exact ha.symm

noncomputable def pairingDivisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) : ℕ :=
  (L.map (dotHom x)).index

theorem pairing_image (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    L.map (dotHom x) = AddSubgroup.zmultiples (pairingDivisor L x : ℤ) :=
  integer_subgroup_eq_zmultiples_index _

theorem pairingDivisor_dvd_pairing (L : AddSubgroup (ι → ℤ)) (x v : ι → ℤ)
    (hv : v ∈ L) : (pairingDivisor L x : ℤ) ∣ dotProduct x v := by
  apply Int.mem_zmultiples_iff.mp
  rw [← pairing_image]
  exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩

theorem exists_pairing_eq_divisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    ∃ u ∈ L, dotProduct x u = (pairingDivisor L x : ℤ) := by
  have hgmem : (pairingDivisor L x : ℤ) ∈ L.map (dotHom x) := by
    rw [pairing_image]
    exact AddSubgroup.mem_zmultiples _
  exact AddSubgroup.mem_map.mp hgmem

theorem dvd_pairingDivisor_iff (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) (d : ℕ) :
    d ∣ pairingDivisor L x ↔ ∀ v ∈ L, (d : ℤ) ∣ dotProduct x v := by
  constructor
  · intro hd v hv
    have hdInt : (d : ℤ) ∣ (pairingDivisor L x : ℤ) := by exact_mod_cast hd
    exact hdInt.trans (pairingDivisor_dvd_pairing L x v hv)
  · intro hd
    obtain ⟨u, hu, heq⟩ := exists_pairing_eq_divisor L x
    have h := hd u hu
    rw [heq] at h
    exact_mod_cast h

theorem pairingDivisor_pos_and_dvd
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    0 < pairingDivisor L x ∧ pairingDivisor L x ∣ E := by
  obtain ⟨g, hg, hdiv, himage, _, _⟩ :=
    exists_pairing_divisor L x z hprimitive E hE hcontain
  have heq : pairingDivisor L x = g := by
    unfold pairingDivisor
    rw [himage, Int.index_zmultiples, Int.natAbs_natCast]
  exact heq.symm ▸ ⟨hg, hdiv⟩

end Problem355.PairingDivisor

end OAI
end

section -- MOD PRIMEPARAMETERS
namespace OAI

noncomputable section

namespace Problem355.PrimeParameters

theorem exists_base_prime (k r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 := by
  obtain ⟨B, hB, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (100 * k ^ 2 * r ^ 30) (by positivity)
  refine ⟨B, hB, hlo, ?_⟩
  nlinarith only [hhi]

theorem exists_base_prime_le_pow (k r : ℕ) (hk : 0 < k)
    (hr : 200 * k ^ 2 ≤ r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 ∧ B ≤ r ^ 31 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨B, hB, hlo, hhi⟩ := exists_base_prime k r hk hr0
  refine ⟨B, hB, hlo, hhi, hhi.trans ?_⟩
  calc
    200 * k ^ 2 * r ^ 30 ≤ r * r ^ 30 := Nat.mul_le_mul_right _ hr
    _ = r ^ 31 := by ring

theorem exists_auxiliary_prime (h : ℕ) (hh : 2 ≤ h) :
    ∃ q : ℕ, q.Prime ∧ h ^ 100 < q ∧ q ≤ 2 * h ^ 100 ∧
      q ≤ h ^ 101 ∧ h.Coprime q := by
  have hh0 : 0 < h := by omega
  obtain ⟨q, hq, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (h ^ 100) (by positivity)
  have hhpow : h ≤ h ^ 100 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < h) (by norm_num : 1 ≤ 100))
  refine ⟨q, hq, hlo, hhi, ?_, ?_⟩
  · calc
      q ≤ 2 * h ^ 100 := hhi
      _ ≤ h * h ^ 100 := Nat.mul_le_mul_right _ hh
      _ = h ^ 101 := by ring
  · exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh0 (hhpow.trans_lt hlo))).symm

theorem auxiliary_prime_large (h q : ℕ) (hh : 2 ≤ h) (hq : h ^ 100 < q) :
    2000 * (h ^ 2) ^ 2 ≤ q := by
  have hpow : 2000 ≤ h ^ 96 := by
    calc
      2000 ≤ 2 ^ 96 := by norm_num
      _ ≤ h ^ 96 := Nat.pow_le_pow_left hh 96
  have hprod : 2000 * h ^ 4 ≤ h ^ 96 * h ^ 4 :=
    Nat.mul_le_mul_right _ hpow
  have heq : h ^ 96 * h ^ 4 = h ^ 100 := by ring
  have heq' : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [heq']
  exact (hprod.trans_eq heq).trans hq.le

theorem exists_prime_parameters (k r : ℕ) (hk : 0 < k)
    (hr : 200 * k ^ 2 ≤ r) :
    ∃ B q : ℕ, B.Prime ∧ q.Prime ∧
      100 * k ^ 2 * r ^ 30 < B ∧ B ≤ 200 * k ^ 2 * r ^ 30 ∧
      B ≤ r ^ 31 ∧ (B ^ k) ^ 100 < q ∧ q ≤ 2 * (B ^ k) ^ 100 ∧
      q ≤ (B ^ k) ^ 101 ∧ (B ^ k).Coprime q ∧
      2000 * ((B ^ k) ^ 2) ^ 2 ≤ q := by
  obtain ⟨B, hB, hlo, hhi, hpoly⟩ := exists_base_prime_le_pow k r hk hr
  have hBk : 2 ≤ B ^ k := by
    calc
      2 ≤ B := hB.two_le
      _ ≤ B ^ k := by
        simpa using Nat.pow_le_pow_right hB.pos hk
  obtain ⟨q, hq, hqlo, hqhi, hqpoly, hcop⟩ := exists_auxiliary_prime (B ^ k) hBk
  exact ⟨B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop,
    auxiliary_prime_large (B ^ k) q hBk hqlo⟩

theorem digit_moment_parameter_le_half (k r B : ℕ) (hk : 0 < k)
    (hr : 400 * k ^ 2 ≤ r) (hB : B ≤ 200 * k ^ 2 * r ^ 30) :
    (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hrpos
  have hc : (400 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) ^ 6 := by
    calc
      (400 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
      _ ≤ (r : ℝ) ^ 6 := by
        simpa using pow_le_pow_right₀ hr1 (by norm_num : 1 ≤ 6)
  have hb : (B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by exact_mod_cast hB
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (r : ℝ) ^ 30)
  have heq : (r : ℝ) ^ 6 * (r : ℝ) ^ 30 = (r : ℝ) ^ 36 := by ring
  rw [heq] at hm
  have hid : (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 =
      (B : ℝ) / (r : ℝ) ^ 36 := by
    field_simp
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < (r : ℝ) ^ 36)).2
  nlinarith only [hb, hm]

theorem exists_base_for_sampling (k r : ℕ) (hk : 0 < k)
    (hr : 400 * k ^ 2 ≤ r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 ∧ B ≤ r ^ 31 ∧ r ^ 10 < B ∧
      (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr' : 200 * k ^ 2 ≤ r := by nlinarith only [hr]
  obtain ⟨B, hB, hlo, hhi, hpoly⟩ := exists_base_prime_le_pow k r hk hr'
  refine ⟨B, hB, hlo, hhi, hpoly, ?_, digit_moment_parameter_le_half k r B hk hr hhi⟩
  apply lt_of_le_of_lt _ hlo
  calc
    r ^ 10 ≤ r ^ 30 := Nat.pow_le_pow_right hrpos (by norm_num)
    _ ≤ 100 * k ^ 2 * r ^ 30 := by
      have hc : 1 ≤ 100 * k ^ 2 := by
        have hpos : 0 < 100 * k ^ 2 := by positivity
        omega
      simpa using Nat.mul_le_mul_right (r ^ 30) hc

theorem exists_odd_prime_sequence :
    ∃ r : ℕ → ℕ, Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j := by
  choose r hr using fun j : ℕ => Nat.exists_infinite_primes (max j 3)
  refine ⟨r, ?_, ?_⟩
  · exact Filter.tendsto_atTop_mono (fun j => (Nat.le_max_left j 3).trans (hr j).1)
      Filter.tendsto_id
  · intro j
    have hthree : 3 ≤ r j := (Nat.le_max_right j 3).trans (hr j).1
    exact ⟨(hr j).2, (hr j).2.odd_of_ne_two (by omega),
      (Nat.le_max_left j 3).trans (hr j).1⟩

end Problem355.PrimeParameters

end

end OAI
end

section -- MOD TRANSLATEAVERAGE
namespace OAI

open scoped BigOperators

namespace Problem355.TranslateAverage

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in

theorem image_inter_card (S B : Finset G) (a : G) :
    ((S.image (a + ·)) ∩ B).card = (S.filter (fun x => a + x ∈ B)).card := by
  have hset : (S.image (a + ·)) ∩ B =
      (S.filter (fun x => a + x ∈ B)).image (a + ·) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hB⟩
      exact ⟨y, ⟨hy, hB⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hB⟩
  rw [hset, Finset.card_image_of_injective]
  exact (Equiv.addLeft a).injective

theorem sum_image_inter_card (S B : Finset G) :
    ∑ a : G, ((S.image (a + ·)) ∩ B).card = S.card * B.card := by
  simp_rw [image_inter_card, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hin : ∀ x : G, (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) = B.card := by
    intro x
    calc
      (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) =
          ∑ a : G, if a ∈ B then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => if a ∈ B then (1 : ℕ) else 0)
      _ = B.card := by simp
  simp_rw [hin]
  simp

theorem exists_large_image_inter (S B : Finset G) :
    ∃ a : G, S.card * B.card ≤ Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
  have hsum : (∑ _a : G, S.card * B.card) ≤
      ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
    calc
      (∑ _a : G, S.card * B.card) = Fintype.card G * (S.card * B.card) := by simp
      _ = Fintype.card G * (∑ a : G, ((S.image (a + ·)) ∩ B).card) := by
        rw [sum_image_inter_card]
      _ ≤ ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
        rw [Finset.mul_sum]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨a, ha⟩

theorem exists_large_image_inter_real (S B : Finset G) :
    ∃ a : G, (S.card : ℝ) * B.card / Fintype.card G ≤
      (((S.image (a + ·)) ∩ B).card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter S B
  refine ⟨a, (div_le_iff₀ ?_).2 ?_⟩
  · exact_mod_cast Fintype.card_pos
  · have h : (S.card : ℝ) * B.card ≤
        (Fintype.card G : ℝ) * ((S.image (a + ·)) ∩ B).card := by
      exact_mod_cast ha
    simpa only [mul_comm] using h

theorem exists_subset_image_inter (S B : Finset G) :
    ∃ (a : G) (T : Finset G), T ⊆ B ∧ T ⊆ S.image (a + ·) ∧
      (S.card : ℝ) * B.card / Fintype.card G ≤ (T.card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter_real S B
  exact ⟨a, (S.image (a + ·)) ∩ B, Finset.inter_subset_right,
    Finset.inter_subset_left, ha⟩

end Problem355.TranslateAverage

end OAI
end

section -- MOD UNIFORMACTION
namespace OAI

namespace Problem355.UniformAction

open scoped BigOperators

section Action

variable {G X : Type*} [Group G] [Fintype G] [finiteAction : Fintype X] [DecidableEq X]
  [MulAction G X] [MulAction.IsPretransitive G X]

theorem transporter_card_eq {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X] (x y z : X) :
    Fintype.card {g : G // g • x = y} =
      Fintype.card {g : G // g • x = z} := by
  classical
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G y z
  apply Fintype.card_congr
  exact
    { toFun := fun g => ⟨h * g.1, by rw [mul_smul, g.2, hh]⟩
      invFun := fun g => ⟨h⁻¹ * g.1, by
        rw [mul_smul, g.2, ← hh, inv_smul_smul]⟩
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }

theorem card_smul_mem (x : X) (S : Finset X) :
    (Finset.univ.filter (fun g : G => g • x ∈ S)).card * Fintype.card X =
      Fintype.card G * S.card := by
  classical
  let c := (Finset.univ.filter (fun g : G => g • x = x)).card
  have hc (y : X) :
      (Finset.univ.filter (fun g : G => g • x = y)).card = c := by
    simpa only [Fintype.card_subtype] using transporter_card_eq (G := G) x y x
  have hs := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) S (fun g => g • x)
  simp_rw [hc] at hs
  simp only [Finset.sum_const, smul_eq_mul] at hs
  have ht := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) (Finset.univ : Finset X) (fun g => g • x)
  simp_rw [hc] at ht
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Finset.mem_univ, Finset.filter_true] at ht
  rw [← hs, ← ht]
  ring

theorem smul_probability (x : X) (S : Finset X) :
    ((Finset.univ.filter (fun g : G => g • x ∈ S)).card : ℝ) /
        Fintype.card G = (S.card : ℝ) / Fintype.card X := by
  classical
  let : Nonempty X := ⟨x⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hX : (Fintype.card X : ℝ) ≠ 0 := by positivity
  apply (div_eq_div_iff hG hX).2
  exact_mod_cast (card_smul_mem (G := G) x S).trans (Nat.mul_comm _ _)

end Action

section Conditioning

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem conditional_density_le (A E : Finset Ω) (hA : A.Nonempty)
    (K : ℝ) (hsize : (Fintype.card Ω : ℝ) ≤ K * A.card) :
    ((A ∩ E).card : ℝ) / A.card ≤
      K * ((E.card : ℝ) / Fintype.card Ω) := by
  let : Nonempty Ω := ⟨hA.choose⟩
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hNp : (0 : ℝ) < Fintype.card Ω := by positivity
  have hi : ((A ∩ E).card : ℝ) ≤ E.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : A ∩ E ⊆ E)
  have h1 := mul_le_mul_of_nonneg_right hi hNp.le
  have h2 := mul_le_mul_of_nonneg_left hsize (show (0 : ℝ) ≤ E.card by positivity)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hAp hNp).2
  nlinarith

theorem conditional_density_le_two (A E : Finset Ω) (hA : A.Nonempty)
    (hsize : Fintype.card Ω ≤ 2 * A.card) :
    ((A ∩ E).card : ℝ) / A.card ≤
      2 * ((E.card : ℝ) / Fintype.card Ω) := by
  apply conditional_density_le A E hA 2
  exact_mod_cast hsize

end Conditioning

variable {G X : Type*} [Group G] [Fintype G] [Fintype X]
  [DecidableEq G] [DecidableEq X] [MulAction G X]
  [MulAction.IsPretransitive G X]

theorem restricted_smul_probability (x : X) (S : Finset X) (A : Finset G)
    (hA : A.Nonempty) (hsize : Fintype.card G ≤ 2 * A.card) :
    ((A.filter (fun g => g • x ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have h := conditional_density_le_two A
    (Finset.univ.filter (fun g : G => g • x ∈ S)) hA hsize
  simpa only [Finset.inter_filter, Finset.inter_univ, smul_probability] using h

open scoped Pointwise in

theorem restricted_inv_smul_probability (x : X) (S : Finset X) (A : Finset G)
    (hA : A.Nonempty) (hsize : Fintype.card G ≤ 2 * A.card) :
    ((A.filter (fun g => g⁻¹ • x ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have hAi : A⁻¹.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a⁻¹, Finset.inv_mem_inv ha⟩
  have h := restricted_smul_probability x S A⁻¹ hAi (by simpa using hsize)
  have hc : (A⁻¹.filter (fun g => g • x ∈ S)).card =
      (A.filter (fun g => g⁻¹ • x ∈ S)).card := by
    rw [← Finset.card_inv (A.filter (fun g => g⁻¹ • x ∈ S))]
    congr 1
    ext g
    simp
  simpa only [hc, Finset.card_inv] using h

end Problem355.UniformAction

end OAI
end

section -- MOD ZEROMOMENTSUM
namespace OAI

noncomputable section

open scoped BigOperators

namespace Problem355.ZeroMoment

theorem geometric_sum_le {B : ℝ} (hB : 2 ≤ B) (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), B ^ j ≤ 2 * B ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp : 0 ≤ B ^ e := pow_nonneg (by linarith) _
      nlinarith

theorem diagonal_sum_le {B : ℝ} (hB : 2 ≤ B) (b e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) ≤
      2 * B ^ (b + e) := by
  have hB1 : 1 ≤ B := by linarith
  calc
    ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) ≤
        ∑ j ∈ Finset.range (e + 1), B ^ (b + j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_right₀ hB1 (by omega)
    _ = B ^ b * ∑ j ∈ Finset.range (e + 1), B ^ j := by
      simp_rw [pow_add]
      rw [Finset.mul_sum]
    _ ≤ B ^ b * (2 * B ^ e) :=
      mul_le_mul_of_nonneg_left (geometric_sum_le hB e) (by positivity)
    _ = 2 * B ^ (b + e) := by rw [pow_add]; ring

theorem cubic_moment_of_tail {α : Type*} [DecidableEq α]
    (S : Finset α) (v : α → ℕ) {B A : ℝ} (b e : ℕ)
    (hB : 2 ≤ B) (hA : 0 ≤ A)
    (hv : ∀ x ∈ S, v x ≤ e)
    (htail : ∀ j ≤ e,
      ((S.filter fun x => j ≤ v x).card : ℝ) ≤ A / B ^ (j + (j - b))) :
    ∑ x ∈ S, B ^ (3 * v x) ≤ 2 * A * B ^ (b + e) := by
  have hB0 : 0 < B := by linarith
  have hterm (x : α) (hx : x ∈ S) :
      B ^ (3 * v x) ≤ ∑ j ∈ Finset.range (e + 1),
        if j ≤ v x then B ^ (3 * j) else 0 := by
    have hmem : v x ∈ Finset.range (e + 1) := by
      simpa using Nat.lt_succ_of_le (hv x hx)
    simpa using Finset.single_le_sum
      (f := fun j => if j ≤ v x then B ^ (3 * j) else 0)
      (fun j hj => by split_ifs <;> positivity) hmem
  calc
    ∑ x ∈ S, B ^ (3 * v x) ≤
        ∑ x ∈ S, ∑ j ∈ Finset.range (e + 1),
          if j ≤ v x then B ^ (3 * j) else 0 :=
      Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (e + 1),
        B ^ (3 * j) * ((S.filter fun x => j ≤ v x).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (e + 1),
        B ^ (3 * j) * (A / B ^ (j + (j - b))) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left (htail j (by simpa using hj))
      positivity
    _ = A * ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have he : 3 * j - (j + (j - b)) = 2 * j - (j - b) := by omega
      rw [← he, pow_sub₀ B hB0.ne' (by omega)]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ A * (2 * B ^ (b + e)) :=
      mul_le_mul_of_nonneg_left (diagonal_sum_le hB b e) hA
    _ = 2 * A * B ^ (b + e) := by ring

end Problem355.ZeroMoment

end

end OAI
end

end Erdos507Port
