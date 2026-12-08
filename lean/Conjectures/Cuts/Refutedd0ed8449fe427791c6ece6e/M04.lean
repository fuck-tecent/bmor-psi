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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M04 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD DEFINITIONS
namespace OAI

noncomputable section

namespace Problem355

abbrev Point := ℝ × ℝ

def triangleArea (p q r : Point) : ℝ :=
  abs ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) / 2

def pointInUnitSquare (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

def pointsInUnitSquare (P : Finset Point) : Prop := by
  classical
  exact ∀ p, p ∈ P → pointInUnitSquare p

def triangleAreasAtLeast (P : Finset Point) (a : ℝ) : Prop := by
  classical
  exact ∀ p, p ∈ P → ∀ q, q ∈ P → ∀ r, r ∈ P →
    p ≠ q → p ≠ r → q ≠ r → a ≤ triangleArea p q r

def hasTriangleAreaAtMost (P : Finset Point) (a : ℝ) : Prop := by
  classical
  exact ∃ p, p ∈ P ∧ ∃ q, q ∈ P ∧ ∃ r, r ∈ P ∧
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ triangleArea p q r ≤ a

def heilbronnD : ℕ := 41

def heilbronnM : ℕ :=
  Classical.choose
    (⟨Nat.choose (4 * heilbronnD - 1) heilbronnD, rfl⟩ :
      ∃ m : ℕ, m = Nat.choose (4 * heilbronnD - 1) heilbronnD)

lemma heilbronnM_eq : heilbronnM = Nat.choose (4 * heilbronnD - 1) heilbronnD :=
  Classical.choose_spec
    (⟨Nat.choose (4 * heilbronnD - 1) heilbronnD, rfl⟩ :
      ∃ m : ℕ, m = Nat.choose (4 * heilbronnD - 1) heilbronnD)

def heilbronnT : ℕ :=
  Classical.choose
    (⟨Nat.choose heilbronnM 3, rfl⟩ :
      ∃ t : ℕ, t = Nat.choose heilbronnM 3)

lemma heilbronnT_eq : heilbronnT = Nat.choose heilbronnM 3 :=
  Classical.choose_spec
    (⟨Nat.choose heilbronnM 3, rfl⟩ :
      ∃ t : ℕ, t = Nat.choose heilbronnM 3)

def heilbronnK : ℕ :=
  Classical.choose
    (⟨heilbronnT ^ 2 + 1, rfl⟩ :
      ∃ k : ℕ, k = heilbronnT ^ 2 + 1)

lemma heilbronnK_eq_spec : heilbronnK = heilbronnT ^ 2 + 1 :=
  Classical.choose_spec
    (⟨heilbronnT ^ 2 + 1, rfl⟩ :
      ∃ k : ℕ, k = heilbronnT ^ 2 + 1)

def heilbronnExponent : ℝ :=
  1 / (100000 * (heilbronnK : ℝ))

def eventualAlmostUpperBound (epsilon : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 3 ≤ n →
    ∀ P : Finset Point, P.card = n → pointsInUnitSquare P →
      hasTriangleAreaAtMost P
        (C * Real.rpow (n : ℝ) (-2 + epsilon))

end Problem355

end

end OAI
end

section -- MOD DETERMINANTRESIDUE
namespace OAI

namespace Problem355.DeterminantResidue

lemma small_eq_of_modEq {h τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : a ≡ b [ZMOD h]) : a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hdist : |b - a| < h := by
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hab) hdist
  omega

lemma small_eq_of_zmod_eq {h : ℕ} {τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : (a : ZMod h) = b) : a = b :=
  small_eq_of_modEq hwidth ha hb ((ZMod.intCast_eq_intCast_iff a b h).mp hab)

lemma small_residue_subsingleton {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) : Set.Subsingleton {a : ℤ | |a| ≤ τ ∧ (a : ZMod h) = c} := by
  intro a ha b hb
  exact small_eq_of_zmod_eq hwidth ha.1 hb.1 (ha.2.trans hb.2.symm)

lemma small_filter_eq_fiber {α : Type*} [DecidableEq α] (s : Finset α)
    (d : α → ℤ) {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) (hres : ∀ x ∈ s, (d x : ZMod h) = c)
    {a : α} (ha : a ∈ s) (hasmall : |d a| ≤ τ) :
    s.filter (fun x => |d x| ≤ τ) = s.filter (fun x => d x = d a) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hsmall⟩
    exact ⟨hx, small_eq_of_zmod_eq hwidth hsmall hasmall
      ((hres x hx).trans (hres a ha).symm)⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, heq ▸ hasmall⟩

lemma sum_small_le_of_fiber_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (d : α → ℤ) (w : α → ℝ) {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ s, (d x : ZMod h) = c) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ → ∑ x ∈ s.filter (fun x => d x = t), w x ≤ B) :
    ∑ x ∈ s.filter (fun x => |d x| ≤ τ), w x ≤ B := by
  by_cases hempty : (s.filter (fun x => |d x| ≤ τ)).Nonempty
  · obtain ⟨a, ha⟩ := hempty
    have hamem := (Finset.mem_filter.mp ha).1
    have hasmall := (Finset.mem_filter.mp ha).2
    rw [small_filter_eq_fiber s d hwidth c hres hamem hasmall]
    exact hfiber (d a) hasmall
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
    simpa using hB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cast_det (h : ℕ) (A : Matrix ι ι ℤ) :
    (A.det : ZMod h) = (A.map (Int.castRingHom (ZMod h))).det := by
  exact (Int.castRingHom (ZMod h)).map_det A

lemma det_residue_of_specialLinear {h : ℕ} (A : Matrix ι ι ℤ)
    (C : Matrix ι ι (ZMod h)) (G : Matrix.SpecialLinearGroup ι (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C) :
    (A.det : ZMod h) = C.det := by
  rw [cast_det h A, hA, Matrix.det_mul, G.prop, one_mul]

lemma small_determinants_eq_of_same_orbit {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (A B : Matrix ι ι ℤ)
    (C : Matrix ι ι (ZMod h))
    (G H : Matrix.SpecialLinearGroup ι (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C)
    (hB : B.map (Int.castRingHom (ZMod h)) = (H : Matrix ι ι (ZMod h)) * C)
    (ha : |A.det| ≤ τ) (hb : |B.det| ≤ τ) : A.det = B.det :=
  small_eq_of_zmod_eq hwidth ha hb
    ((det_residue_of_specialLinear A C G hA).trans
      (det_residue_of_specialLinear B C H hB).symm)

lemma cast_det_ne_zero_of_abs_lt {q : ℕ} (A : Matrix ι ι ℤ)
    (hne : A.det ≠ 0) (hsmall : |A.det| < q) : (A.det : ZMod q) ≠ 0 := by
  intro hz
  exact hne (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det q).mp hz) hsmall)

lemma affineIndependent_cols_mod_of_small_nonzero_det {q : ℕ} [Fact q.Prime]
    (A : Matrix ι ι ℤ) (hne : A.det ≠ 0) (hsmall : |A.det| < q) :
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col := by
  apply LinearIndependent.affineIndependent
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← cast_det q A]
  exact cast_det_ne_zero_of_abs_lt A hne hsmall

lemma sum_small_determinants_le {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (s : Finset (Matrix ι ι ℤ)) (C : Matrix ι ι (ZMod h))
    (horbit : ∀ A ∈ s, ∃ G : Matrix.SpecialLinearGroup ι (ZMod h),
      A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C)
    (w : Matrix ι ι ℤ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ →
      ∑ A ∈ s.filter (fun A => A.det = t), w A ≤ B) :
    ∑ A ∈ s.filter (fun A => |A.det| ≤ τ), w A ≤ B := by
  apply sum_small_le_of_fiber_bound s Matrix.det w hwidth C.det _ hB hfiber
  intro A hA
  obtain ⟨G, hG⟩ := horbit A hA
  exact det_residue_of_specialLinear A C G hG

lemma sum_nonzero_det_weights_le {q : ℕ} [Fact q.Prime]
    (s : Finset (Matrix ι ι ℤ)) {t : ℤ} (ht : t ≠ 0) (htq : |t| < q)
    (hdet : ∀ A ∈ s, A.det = t) (w : Matrix ι ι ℤ → ℝ)
    {K M : ℝ} (hK : 0 ≤ K) (hcard : (s.card : ℝ) ≤ M)
    (hw : ∀ A ∈ s,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → w A ≤ K) :
    ∑ A ∈ s, w A ≤ M * K := by
  calc
    ∑ A ∈ s, w A ≤ ∑ _A ∈ s, K := by
      apply Finset.sum_le_sum
      intro A hA
      apply hw A hA
      apply affineIndependent_cols_mod_of_small_nonzero_det A
      · simpa [hdet A hA] using ht
      · simpa [hdet A hA] using htq
    _ = (s.card : ℝ) * K := by simp
    _ ≤ M * K := mul_le_mul_of_nonneg_right hcard hK

end Problem355.DeterminantResidue

end OAI
end

section -- MOD DIAGONALSTABILIZER
namespace OAI

noncomputable section

namespace Problem355.DiagonalStabilizer

open Matrix

variable {R : Type*} [CommRing R]

def diagonal3 (D E : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, D, E]

abbrev Ann (a : R) := {x : R // x * a = 0}

abbrev FixingMatrices (D E : R) :=
  {A : Matrix (Fin 3) (Fin 3) R // A * diagonal3 D E = diagonal3 D E}

lemma fixing_entry {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    A.val i j * ![1, D, E] j = if i = j then ![1, D, E] j else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j) A.property
  by_cases hij : i = j
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h

lemma fixing_first_column {D E : R} (A : FixingMatrices D E) (i : Fin 3) :
    A.val i 0 = if i = 0 then 1 else 0 := by
  simpa using fixing_entry A i 0

lemma fixing_other_column {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    (A.val i j - if i = j then 1 else 0) * ![1, D, E] j = 0 := by
  have h := fixing_entry A i j
  by_cases hij : i = j
  · simpa [hij, sub_mul] using sub_eq_zero.mpr h
  · simpa [hij] using h

def encode {D E : R} (A : FixingMatrices D E) :
    (Fin 3 → Ann D) × (Fin 3 → Ann E) :=
  (fun i => ⟨A.val i 1 - if i = 1 then 1 else 0,
      by simpa using fixing_other_column A i 1⟩,
   fun i => ⟨A.val i 2 - if i = 2 then 1 else 0,
      by simpa using fixing_other_column A i 2⟩)

lemma encode_injective {D E : R} : Function.Injective (encode (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases j
  · change A.val i 0 = A'.val i 0
    exact (fixing_first_column A i).trans (fixing_first_column A' i).symm
  · change A.val i 1 = A'.val i 1
    have hv := congrArg (fun z => ((Prod.fst z) i).val) h
    simpa only [encode, sub_left_inj] using hv
  · change A.val i 2 = A'.val i 2
    have hv := congrArg (fun z => ((Prod.snd z) i).val) h
    simpa only [encode, sub_left_inj] using hv

theorem card_fixingMatrices_le [Finite R] (D E : R) :
    Nat.card (FixingMatrices D E) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective (encode (D := D) (E := E)) encode_injective

abbrev FixingUnits (C : Matrix (Fin 3) (Fin 3) R) :=
  {A : Matrix.GeneralLinearGroup (Fin 3) R // (A.val : Matrix (Fin 3) (Fin 3) R) * C = C}

def forgetUnits {D E : R} (A : FixingUnits (diagonal3 D E)) : FixingMatrices D E :=
  ⟨A.val.val, A.property⟩

lemma forgetUnits_injective {D E : R} :
    Function.Injective (forgetUnits (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

theorem card_fixingUnits_diagonal_le [Finite R] (D E : R) :
    Nat.card (FixingUnits (diagonal3 D E)) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective forgetUnits forgetUnits_injective).trans
    (card_fixingMatrices_le D E)

def conjugateFixing {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R))
    (A : FixingUnits C) : FixingUnits D := by
  refine ⟨P⁻¹ * A.val * P, ?_⟩
  have h := A.property
  simp only [hC] at h
  have h' : (A.val.val * P.val * D) * Q.val = (P.val * D) * Q.val := by
    simpa only [Matrix.mul_assoc] using h
  have h'' : A.val.val * P.val * D = P.val * D := Q.isUnit.mul_right_cancel h'
  apply P.isUnit.mul_left_cancel
  simpa only [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, one_mul] using h''

lemma conjugateFixing_injective {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R)) :
    Function.Injective (conjugateFixing P Q hC) := by
  intro A A' h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change P⁻¹ * A.val * P = P⁻¹ * A'.val * P at h'
  exact mul_left_cancel (mul_right_cancel h')

theorem card_fixingUnits_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (FixingUnits C) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective (conjugateFixing P Q hC)
    (conjugateFixing_injective P Q hC)).trans (card_fixingUnits_diagonal_le D E)

theorem card_stabilizer_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R) C) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  change Nat.card (FixingUnits C) ≤ _
  exact card_fixingUnits_of_diagonal_form_le C D E P Q hC

end Problem355.DiagonalStabilizer

end

end OAI
end

section -- MOD DIGITOBSTRUCTION
namespace OAI

namespace Problem355.DigitEncoding

open Finset

theorem no_small_representative {h τ s x : ℤ}
    (hh : 0 < h) (hτ : 2 * τ < h)
    (hs : 2 * |s| < h) (hsτ : τ < |s|)
    (hx : x ≡ s [ZMOD h]) : τ < |x| := by
  by_contra hn
  have hxτ : |x| ≤ τ := le_of_not_gt hn
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hx
  by_cases hm0 : m = 0
  · subst m
    simp only [mul_zero, sub_eq_zero] at hm
    subst s
    omega
  · have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
    have htri : |s - x| ≤ |s| + |x| := abs_sub s x
    rw [hm, abs_mul, abs_of_pos hh] at htri
    have hsmall : 2 * |x| < h :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxτ (by omega)) hτ
    nlinarith only [hsmall, hs, htri, hm1, hh]

theorem partial_sum_bound (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k, 50 * |E i| ≤ 3 * (B - 1)) :
    50 * |∑ i ∈ range k, E i * B ^ i| ≤ 3 * (B ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => hE i (Nat.lt_succ_of_lt hi))
    have hk := hE k (Nat.lt_succ_self k)
    have hpow : 0 ≤ B ^ k := pow_nonneg (by omega) k
    have htri := abs_add_le (∑ i ∈ range k, E i * B ^ i) (E k * B ^ k)
    rw [abs_mul, abs_of_nonneg hpow] at htri
    rw [sum_range_succ, pow_succ]
    nlinarith

theorem distinguished_digit_bound (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k, 50 * |E i| ≤ 3 * (B - 1))
    (hk : E k ≠ 0) :
    47 * B ^ k + 3 ≤ 50 * |∑ i ∈ range (k + 1), E i * B ^ i| := by
  have hprev := partial_sum_bound B hB E k hE
  have hpow : 0 ≤ B ^ k := pow_nonneg (by omega) k
  have hk1 : 1 ≤ |E k| := Int.one_le_abs hk
  have htri := abs_sub (∑ i ∈ range (k + 1), E i * B ^ i)
    (∑ i ∈ range k, E i * B ^ i)
  rw [sum_range_succ, add_sub_cancel_left, abs_mul, abs_of_nonneg hpow] at htri
  rw [sum_range_succ]
  nlinarith

theorem digit_obstruction (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k + 1, 50 * |E i| ≤ 3 * (B - 1))
    (hk : E k ≠ 0) {x : ℤ}
    (hx : x ≡ ∑ i ∈ range (k + 1), E i * B ^ i [ZMOD B ^ (k + 1)]) :
    B ^ k / 2 < |x| := by
  have hfull := partial_sum_bound B hB E (k + 1) hE
  have hlead := distinguished_digit_bound B hB E k
    (fun i hi => hE i (Nat.lt_succ_of_lt hi)) hk
  have hp : 0 < B ^ k := pow_pos (by omega) k
  have hh : 0 < B ^ (k + 1) := pow_pos (by omega) (k + 1)
  have hdiv : 2 * (B ^ k / 2) ≤ B ^ k := by omega
  have hsmall : 2 * (B ^ k / 2) < B ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  apply no_small_representative hh hsmall _ _ hx
  · nlinarith
  · nlinarith

theorem small_residue_forces_zero (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k + 1, 50 * |E i| ≤ 3 * (B - 1))
    {x : ℤ} (hx : x ≡ ∑ i ∈ range (k + 1), E i * B ^ i [ZMOD B ^ (k + 1)])
    (hxsmall : |x| ≤ B ^ k / 2) : E k = 0 := by
  by_contra hk
  exact (not_lt_of_ge hxsmall) (digit_obstruction B hB E k hE hk hx)

theorem sum_modEq_prefix (B : ℤ) (E : ℕ → ℤ) (k m : ℕ) (hkm : k ≤ m) :
    (∑ i ∈ range m, E i * B ^ i) ≡
      (∑ i ∈ range k, E i * B ^ i) [ZMOD B ^ k] := by
  induction m, hkm using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ m hkm ih =>
    rw [sum_range_succ]
    have hdvd : B ^ k ∣ E m * B ^ m :=
      dvd_mul_of_dvd_right (pow_dvd_pow B hkm) _
    simpa using ih.add hdvd.modEq_zero_int

theorem polynomial_eval_modEq_prefix (p : Polynomial ℤ) (B : ℤ) (k : ℕ) :
    p.eval B ≡ (∑ i ∈ range k, p.coeff i * B ^ i) [ZMOD B ^ k] := by
  rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) k)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  exact sum_modEq_prefix B p.coeff k _ (le_max_right _ _)

theorem polynomial_obstruction (p : Polynomial ℤ) (B : ℤ) (hB : 2 ≤ B)
    (k : ℕ) (hE : ∀ i ≤ k, 50 * |p.coeff i| ≤ 3 * (B - 1))
    (hk : p.coeff k ≠ 0) {x : ℤ}
    (hx : x ≡ p.eval B [ZMOD B ^ (k + 1)]) : B ^ k / 2 < |x| := by
  exact digit_obstruction B hB p.coeff k
    (fun i hi => hE i (Nat.lt_succ_iff.mp hi)) hk
    (hx.trans (polynomial_eval_modEq_prefix p B (k + 1)))

theorem coefficient_bound_normalized {B L k e : ℤ}
    (hbase : 100 * k ^ 2 * L ^ 3 < B)
    (he : |e| ≤ 6 * k ^ 2 * L ^ 3) :
    50 * |e| ≤ 3 * (B - 1) := by
  have hbase' : 100 * k ^ 2 * L ^ 3 ≤ B - 1 := by omega
  nlinarith

theorem determinant_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℤ} {h : ℤ}
    (hAC : ∀ i j, A i j ≡ C i j [ZMOD h]) :
    A.det ≡ C.det [ZMOD h] := by
  simp only [Matrix.det_apply']
  apply Int.ModEq.sum
  intro σ _
  apply (Int.ModEq.refl _).mul
  exact Int.ModEq.prod (fun i _ => hAC (σ i) i)

theorem determinant_obstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι (Polynomial ℤ)) (B : ℤ) (hB : 2 ≤ B) (k : ℕ)
    (hcoeff : ∀ i ≤ k, 50 * |C.det.coeff i| ≤ 3 * (B - 1))
    (hk : C.det.coeff k ≠ 0) (A : Matrix ι ι ℤ)
    (hAC : ∀ i j, A i j ≡ (C i j).eval B [ZMOD B ^ (k + 1)]) :
    B ^ k / 2 < |A.det| := by
  apply polynomial_obstruction C.det B hB k hcoeff hk
  have heval := (Polynomial.evalRingHom B).map_det C
  change C.det.eval B = (C.map (Polynomial.eval B)).det at heval
  rw [heval]
  exact determinant_modEq hAC

theorem determinant_modEq_of_specialLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℕ) (G : Matrix.SpecialLinearGroup ι (ZMod h))
    (A C : Matrix ι ι ℤ)
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      (G : Matrix ι ι (ZMod h)) * C.map (Int.castRingHom (ZMod h))) :
    A.det ≡ C.det [ZMOD h] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_det, Int.cast_det]
  change (A.map (Int.castRingHom (ZMod h))).det =
    (C.map (Int.castRingHom (ZMod h))).det
  rw [hAC, Matrix.det_mul, G.det_coe, one_mul]

end Problem355.DigitEncoding

end OAI
end

section -- MOD INTEGRALPLANELATTICE
namespace OAI

noncomputable section

namespace Problem355.IntegralPlaneLattice

open Module Matrix

abbrev Ambient := EuclideanSpace ℝ (Fin 3)

def stdBasis : Basis (Fin 3) ℝ Ambient := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def standardLattice : Submodule ℤ Ambient := Submodule.span ℤ (Set.range stdBasis)

instance : DiscreteTopology standardLattice := by
  unfold standardLattice
  infer_instance

def castVec (x : Fin 3 → ℤ) : Ambient := WithLp.toLp 2 (fun i => (x i : ℝ))

@[simp] lemma castVec_apply (x : Fin 3 → ℤ) (i : Fin 3) : castVec x i = (x i : ℝ) := rfl

lemma stdBasis_repr (v : Ambient) (i : Fin 3) : stdBasis.repr v i = v i := rfl

lemma mem_standardLattice (v : Ambient) :
    v ∈ standardLattice ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = v i := by
  change v ∈ Submodule.span ℤ (Set.range stdBasis) ↔ _
  rw [stdBasis.mem_span_iff_repr_mem ℤ v]
  simp [stdBasis_repr]

lemma castVec_mem (x : Fin 3 → ℤ) : castVec x ∈ standardLattice :=
  (mem_standardLattice _).mpr (fun i => ⟨x i, rfl⟩)

def realDot (x : Fin 3 → ℤ) : Ambient →ₗ[ℝ] ℝ where
  toFun v := ∑ i, (x i : ℝ) * v i
  map_add' v w := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' t v := by simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma realDot_apply (x : Fin 3 → ℤ) (v : Ambient) :
    realDot x v = ∑ i, (x i : ℝ) * v i := rfl

@[simp] lemma realDot_castVec (x z : Fin 3 → ℤ) :
    realDot x (castVec z) = (x ⬝ᵥ z : ℤ) := by
  simp [realDot, castVec, dotProduct]

def plane (x : Fin 3 → ℤ) : Submodule ℝ Ambient := (realDot x).ker

def lattice (x : Fin 3 → ℤ) : Submodule ℤ (plane x) :=
  standardLattice.comap ((plane x).subtype.restrictScalars ℤ)

instance lattice_discrete (x : Fin 3 → ℤ) : DiscreteTopology (lattice x) := by
  let : DiscreteTopology (standardLattice : Set Ambient) :=
    inferInstanceAs (DiscreteTopology standardLattice)
  exact DiscreteTopology.preimage_of_continuous_injective (standardLattice : Set Ambient)
    (LinearMap.continuous_of_finiteDimensional (plane x).subtype) (Submodule.injective_subtype _)

lemma realDot_stdBasis (x : Fin 3 → ℤ) (i : Fin 3) : realDot x (stdBasis i) = (x i : ℝ) := by
  simp [realDot, stdBasis, EuclideanSpace.basisFun_apply]

def projection (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : Ambient →ₗ[ℝ] plane x :=
  (LinearMap.id - (realDot x).smulRight (castVec z)).codRestrict (plane x) (by
    intro v
    change realDot x (v - realDot x v • castVec z) = 0
    rw [map_sub, map_smul, realDot_castVec, hz]
    simp)

lemma projection_apply (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (v : Ambient) :
    (projection x z hz v : Ambient) = v - realDot x v • castVec z := rfl

lemma projection_on_plane (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (v : plane x) :
    projection x z hz v = v := by
  apply Subtype.ext
  change (v : Ambient) - realDot x v • castVec z = v
  have hv : realDot x v = 0 := v.property
  simp [hv]

lemma projection_basis_mem (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (i : Fin 3) :
    projection x z hz (stdBasis i) ∈ lattice x := by
  change stdBasis i - realDot x (stdBasis i) • castVec z ∈ standardLattice
  rw [realDot_stdBasis]
  apply standardLattice.sub_mem
  · exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Int.cast_smul_eq_zsmul ℝ]
    exact standardLattice.smul_mem _ (castVec_mem z)

lemma lattice_spans (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    Submodule.span ℝ (lattice x : Set (plane x)) = ⊤ := by
  apply top_unique
  intro v hv
  rw [← projection_on_plane x z hz v, ← stdBasis.sum_repr (v : Ambient), map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (projection_basis_mem x z hz i))

lemma isZLattice (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : IsZLattice ℝ (lattice x) :=
  ⟨lattice_spans x z hz⟩

lemma plane_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    finrank ℝ (plane x) = 2 := by
  have hn : realDot x ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (castVec z)
    change realDot x (castVec z) = 0 at he
    rw [realDot_castVec, hz] at he
    norm_num at he
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change finrank ℝ (plane x) + 1 = finrank ℝ Ambient at h
  norm_num [Ambient] at h
  omega

lemma lattice_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    finrank ℤ (lattice x) = 2 := by
  let := isZLattice x z hz
  rw [ZLattice.rank ℝ (lattice x), plane_finrank x z hz]

def basis (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : Basis (Fin 2) ℤ (lattice x) := by
  letI := isZLattice x z hz
  exact (Module.finBasis ℤ (lattice x)).reindex (finCongr (lattice_finrank x z hz))

def integerDot (x : Fin 3 → ℤ) : (Fin 3 → ℤ) →ₗ[ℤ] ℤ where
  toFun v := x ⬝ᵥ v
  map_add' v w := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' t v := by simp [dotProduct, Finset.mul_sum, mul_left_comm]

def integerPlane (x : Fin 3 → ℤ) : Submodule ℤ (Fin 3 → ℤ) := (integerDot x).ker

def kernelMap (x : Fin 3 → ℤ) : integerPlane x →ₗ[ℤ] lattice x where
  toFun v := ⟨⟨castVec v, by
    change realDot x (castVec v) = 0
    rw [realDot_castVec]
    have hv : x ⬝ᵥ (v : Fin 3 → ℤ) = 0 := v.property
    exact_mod_cast hv⟩, castVec_mem v⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]
  map_smul' t v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]

lemma kernelMap_injective (x : Fin 3 → ℤ) : Function.Injective (kernelMap x) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : lattice x => ((w : plane x) : Ambient) i) h
  change (u.val i : ℝ) = (v.val i : ℝ) at he
  exact_mod_cast he

lemma kernelMap_surjective (x : Fin 3 → ℤ) : Function.Surjective (kernelMap x) := by
  intro y
  have hy : ((y : plane x) : Ambient) ∈ standardLattice := y.property
  choose z hz using (mem_standardLattice _).mp hy
  have he : castVec z = ((y : plane x) : Ambient) := by
    ext i
    exact hz i
  have hzker : z ∈ integerPlane x := by
    have hyker : realDot x ((y : plane x) : Ambient) = 0 := (y : plane x).property
    rw [← he, realDot_castVec] at hyker
    change x ⬝ᵥ z = 0
    exact_mod_cast hyker
  refine ⟨⟨z, hzker⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

def kernelEquiv (x : Fin 3 → ℤ) : integerPlane x ≃ₗ[ℤ] lattice x :=
  LinearEquiv.ofBijective (kernelMap x) ⟨kernelMap_injective x, kernelMap_surjective x⟩

def integerBasis (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    Basis (Fin 2) ℤ (integerPlane x) := (basis x z hz).map (kernelEquiv x).symm

def castLinear : (Fin 3 → ℤ) →ₗ[ℤ] Ambient where
  toFun := castVec
  map_add' v w := by ext i; simp [castVec]
  map_smul' t v := by ext i; simp [castVec]

def realLattice (L : Submodule ℤ (Fin 3 → ℤ)) : Submodule ℤ Ambient := L.map castLinear

lemma realLattice_le_standard (L : Submodule ℤ (Fin 3 → ℤ)) :
    realLattice L ≤ standardLattice := by
  rintro y ⟨v, hv, rfl⟩
  exact castVec_mem v

instance realLattice_discrete (L : Submodule ℤ (Fin 3 → ℤ)) :
    DiscreteTopology (realLattice L) := by
  exact DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology standardLattice))
    (realLattice_le_standard L)

def latticeIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Submodule ℤ (plane x) := (realLattice L).comap ((plane x).subtype.restrictScalars ℤ)

instance latticeIn_discrete (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    DiscreteTopology (latticeIn x L) := by
  let : DiscreteTopology (realLattice L : Set Ambient) :=
    inferInstanceAs (DiscreteTopology (realLattice L))
  exact DiscreteTopology.preimage_of_continuous_injective (realLattice L : Set Ambient)
    (LinearMap.continuous_of_finiteDimensional (plane x).subtype) (Submodule.injective_subtype _)

lemma latticeIn_spans (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Submodule.span ℝ (latticeIn x L : Set (plane x)) = ⊤ := by
  apply top_unique
  rw [← lattice_spans x z hz]
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨u, hu⟩ := kernelMap_surjective x ⟨v, hv⟩
  have hm : E • v ∈ latticeIn x L := by
    change (E • (v : Ambient)) ∈ realLattice L
    refine ⟨E • u.val, hL u.val, ?_⟩
    rw [map_smul]
    have he := congrArg (fun w : lattice x => ((w : plane x) : Ambient)) hu
    change castVec u.val = (v : Ambient) at he
    exact congrArg (fun a : Ambient => E • a) he
  have hs : (E : ℝ) • v ∈ Submodule.span ℝ (latticeIn x L : Set (plane x)) := by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.subset_span hm
  exact (Submodule.smul_mem_iff _ (by exact_mod_cast hE : (E : ℝ) ≠ 0)).mp hs

lemma latticeIn_isZLattice (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : IsZLattice ℝ (latticeIn x L) :=
  ⟨latticeIn_spans x z hz L E hE hL⟩

lemma latticeIn_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : finrank ℤ (latticeIn x L) = 2 := by
  let := latticeIn_isZLattice x z hz L E hE hL
  rw [ZLattice.rank ℝ (latticeIn x L), plane_finrank x z hz]

def basisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : Basis (Fin 2) ℤ (latticeIn x L) := by
  letI := latticeIn_isZLattice x z hz L E hE hL
  exact (Module.finBasis ℤ (latticeIn x L)).reindex
    (finCongr (latticeIn_finrank x z hz L E hE hL))

def integerPlaneIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Submodule ℤ (Fin 3 → ℤ) := L ⊓ integerPlane x

def kernelMapIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    integerPlaneIn x L →ₗ[ℤ] latticeIn x L where
  toFun v := ⟨⟨castVec v, by
    change realDot x (castVec v) = 0
    rw [realDot_castVec]
    have hv : x ⬝ᵥ (v : Fin 3 → ℤ) = 0 := v.property.2
    exact_mod_cast hv⟩, ⟨v.val, v.property.1, rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]
  map_smul' t v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]

lemma kernelMapIn_injective (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Function.Injective (kernelMapIn x L) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : latticeIn x L => ((w : plane x) : Ambient) i) h
  change (u.val i : ℝ) = (v.val i : ℝ) at he
  exact_mod_cast he

lemma kernelMapIn_surjective (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Function.Surjective (kernelMapIn x L) := by
  intro y
  obtain ⟨v, hv, he⟩ := y.property
  have hvker : v ∈ integerPlane x := by
    have hyker : realDot x ((y : plane x) : Ambient) = 0 := (y : plane x).property
    change castVec v = ((y : plane x) : Ambient) at he
    rw [← he, realDot_castVec] at hyker
    change x ⬝ᵥ v = 0
    exact_mod_cast hyker
  refine ⟨⟨v, hv, hvker⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

def kernelEquivIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    integerPlaneIn x L ≃ₗ[ℤ] latticeIn x L :=
  LinearEquiv.ofBijective (kernelMapIn x L)
    ⟨kernelMapIn_injective x L, kernelMapIn_surjective x L⟩

def integerBasisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Basis (Fin 2) ℤ (integerPlaneIn x L) :=
  (basisIn x z hz L E hE hL).map (kernelEquivIn x L).symm

lemma cast_integerBasisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) (i : Fin 2) :
    castVec (integerBasisIn x z hz L E hE hL i : Fin 3 → ℤ) =
      ((basisIn x z hz L E hE hL i : plane x) : Ambient) := by
  exact congrArg (fun w : latticeIn x L => ((w : plane x) : Ambient))
    ((kernelEquivIn x L).apply_symm_apply (basisIn x z hz L E hE hL i))

end Problem355.IntegralPlaneLattice

end

end OAI
end

section -- MOD LATTICEBOX
namespace OAI

noncomputable section

namespace Problem355.LatticeBox

open Finset

def box (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)

@[simp] theorem mem_box {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ box d N ↔ ∀ i, |v i| ≤ (N : ℤ) := by
  simp [box, abs_le]

@[simp] theorem card_box (d N : ℕ) :
    (box d N).card = (2 * N + 1) ^ d := by
  simp [box, Int.card_Icc]
  congr 1
  omega

theorem card_le_of_coord_bound {d N : ℕ} (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |v i| ≤ (N : ℤ)) :
    S.card ≤ (2 * N + 1) ^ d := by
  rw [← card_box]
  exact Finset.card_le_card (fun v hv => mem_box.mpr (hS v hv))

theorem int_abs_le_floor {a : ℤ} {R : ℝ} (h : |(a : ℝ)| ≤ R) :
    |a| ≤ (⌊R⌋₊ : ℤ) := by
  have hcast : (a.natAbs : ℝ) = |(a : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs a)
  have hn : a.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (hcast ▸ h)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

theorem card_le_of_real_coord_bound {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 1) ^ d := by
  have hcount := card_le_of_coord_bound S
    (fun v hv i => int_abs_le_floor (hS v hv i))
  calc
    (S.card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcount
    _ = (2 * (⌊R⌋₊ : ℝ) + 1) ^ d := by norm_cast
    _ ≤ (2 * R + 1) ^ d := by
      gcongr
      exact Nat.floor_le hR

theorem card_le_twentyseven_mul_cube {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ 27 * R ^ 3 := by
  calc
    (S.card : ℝ) ≤ (2 * R + 1) ^ 3 :=
      card_le_of_real_coord_bound (by linarith) S hS
    _ ≤ (3 * R) ^ 3 := by gcongr; linarith
    _ = 27 * R ^ 3 := by ring

theorem card_le_onehundredtwentyfive_mul_cube {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ 2 * R) :
    (S.card : ℝ) ≤ 125 * R ^ 3 := by
  calc
    (S.card : ℝ) ≤ (2 * (2 * R) + 1) ^ 3 :=
      card_le_of_real_coord_bound (by linarith) S hS
    _ ≤ (5 * R) ^ 3 := by gcongr; linarith
    _ = 125 * R ^ 3 := by ring

def realVector {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

theorem abs_coord_le_norm {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    |(v i : ℝ)| ≤ ‖realVector v‖ := by
  simpa [realVector, Real.norm_eq_abs] using PiLp.norm_apply_le (realVector v) i

theorem card_le_of_norm_bound {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ‖realVector v‖ ≤ R) :
    (S.card : ℝ) ≤ 27 * R ^ 3 :=
  card_le_twentyseven_mul_cube hR S
    (fun v hv i => (abs_coord_le_norm v i).trans (hS v hv))

theorem card_le_of_norm_bound_twice {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ‖realVector v‖ ≤ 2 * R) :
    (S.card : ℝ) ≤ 125 * R ^ 3 :=
  card_le_onehundredtwentyfive_mul_cube hR S
    (fun v hv i => (abs_coord_le_norm v i).trans (hS v hv))

end Problem355.LatticeBox

end

end OAI
end

section -- MOD LATTICELOWERPRODUCT
namespace OAI

noncomputable section

open MeasureTheory Module Submodule
open scoped BigOperators

namespace Problem355.LatticeLowerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}

theorem volumeReal_fundamentalDomain_orthonormal (o : OrthonormalBasis (Fin n) ℝ E) :
    volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  rw [measureReal_def,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
  change (volume (parallelepiped o)).toReal = 1
  rw [o.volume_parallelepiped]
  simp

theorem covolume_span_basis_le_prod_norm (b : Basis (Fin n) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ≤ ∏ i, ‖b i‖ := by
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 :=
    volumeReal_fundamentalDomain_orthonormal o
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume o.toBasis, hvol, mul_one]
  change |(InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis.det b| ≤ _
  rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  calc
    |@inner ℝ E _ (o i) (b i)| ≤ ‖o i‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    _ = ‖b i‖ := by rw [o.norm_eq_one]; ring

theorem covolume_mono_reverse (L₁ L₂ : Submodule ℤ E)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (hL : L₁ ≤ L₂) :
    ZLattice.covolume L₂ ≤ ZLattice.covolume L₁ := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ hL
  have hpos : 0 < (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    rw [← hratio]
    exact div_pos (ZLattice.covolume_pos L₁) (ZLattice.covolume_pos L₂)
  have hnat : 1 ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
    have : 0 < L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by exact_mod_cast hpos
    omega
  have hone : (1 : ℝ) ≤ ZLattice.covolume L₁ / ZLattice.covolume L₂ := by
    rw [hratio]
    exact_mod_cast hnat
  have hh := (le_div_iff₀ (ZLattice.covolume_pos L₂)).mp hone
  simpa only [one_mul] using hh

theorem covolume_le_prod_norm (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ZLattice.covolume L ≤ ∏ i, ‖b i‖ := by
  have hspan : Submodule.span ℤ (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact (covolume_mono_reverse _ _ hspan).trans (covolume_span_basis_le_prod_norm b)

theorem relIndex_span_basis_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
      (∏ i, ‖b i‖) / ZLattice.covolume L := by
  have hspan : Submodule.span ℤ (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ hspan]
  exact div_le_div_of_nonneg_right (covolume_span_basis_le_prod_norm b)
    (ZLattice.covolume_pos L).le

end Problem355.LatticeLowerProduct

end

end OAI
end

section -- MOD LIFTINGPROBABILITY
namespace OAI

noncomputable section

open scoped BigOperators

namespace Problem355.LiftingProbability

theorem sum_comp_of_constant_fibres {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (M : ℕ)
    (hf : ∀ y, (Finset.univ.filter (fun x => f x = y)).card = M)
    (p : Y → ℝ) :
    (∑ x, p (f x)) = (M : ℝ) * ∑ y, p y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => p (f x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    (∑ x ∈ Finset.univ.filter (fun x => f x = y), p (f x)) =
        ∑ _x ∈ Finset.univ.filter (fun x => f x = y), p y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = (M : ℝ) * p y := by simp [hf]

theorem sum_uniform_lift {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (M : ℕ) (hM : 0 < M)
    (hf : ∀ y, (Finset.univ.filter (fun x => f x = y)).card = M)
    (p : Y → ℝ) (hp : ∑ y, p y = 1) :
    (∑ x, p (f x) / (M : ℝ)) = 1 := by
  classical
  rw [← Finset.sum_div, sum_comp_of_constant_fibres f M hf p, hp, mul_one]
  exact div_self (by exact_mod_cast Nat.ne_of_gt hM)

abbrev TripleIn {B : Type*} (V : Finset B) (b : Fin 3 → B) : Prop :=
  ∀ i, b i ∈ V

theorem card_triples {B : Type*} [Fintype B] [DecidableEq B] (V : Finset B) :
    (Finset.univ.filter (TripleIn V)).card = V.card ^ 3 := by
  classical
  calc
    (Finset.univ.filter (TripleIn V)).card = Fintype.card {b : Fin 3 → B // TripleIn V b} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin 3 → V) := by
      exact Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin 3 => B) (p := fun _ b => b ∈ V))
    _ = V.card ^ 3 := by simp

def inclusionMass {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (b : Fin 3 → B) : ℝ := by
  classical
  exact ∑ ω, if TripleIn (V ω) b then w ω else 0

 theorem inclusionMass_nonneg {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ inclusionMass w V b := by
  classical
  unfold inclusionMass
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp_all

theorem sum_inclusionMass {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ b : Fin 3 → B, inclusionMass w V b) = (s : ℝ) ^ 3 := by
  classical
  simp only [inclusionMass]
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ b : Fin 3 → B, if TripleIn (V ω) b then w ω else 0) =
        ∑ ω, (s : ℝ) ^ 3 * w ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [← Finset.sum_filter]
      simp [card_triples, hV]
    _ = (s : ℝ) ^ 3 := by rw [← Finset.mul_sum, hw, mul_one]

def mainMass {A : Type*} (O : Finset A) (a : A) : ℝ := by
  classical
  exact if a ∈ O then 1 / (O.card : ℝ) else 0

theorem mainMass_nonneg {A : Type*} (O : Finset A) (a : A) : 0 ≤ mainMass O a := by
  classical
  unfold mainMass
  split_ifs <;> positivity

theorem sum_mainMass {A : Type*} [Fintype A] (O : Finset A) (hO : O.Nonempty) :
    (∑ a, mainMass O a) = 1 := by
  classical
  unfold mainMass
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hc : (O.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hO
  exact mul_one_div_cancel hc

def auxiliaryMass {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (b : Fin 3 → B) : ℝ :=
  inclusionMass w V b / (s : ℝ) ^ 3

theorem auxiliaryMass_nonneg {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryMass w V s b :=
  div_nonneg (inclusionMass_nonneg w V hw b) (pow_nonneg (Nat.cast_nonneg _) _)

theorem sum_auxiliaryMass {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (hs : 0 < s)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ b : Fin 3 → B, auxiliaryMass w V s b) = 1 := by
  classical
  unfold auxiliaryMass
  rw [← Finset.sum_div, sum_inclusionMass w V s hV hw]
  exact div_self (pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hs))

def residueMass {A Ω B : Type*} [Fintype Ω]
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ)
    (r : A × (Fin 3 → B)) : ℝ :=
  mainMass O r.1 * auxiliaryMass w V s r.2

theorem sum_residueMass {A Ω B : Type*} [Fintype A] [Fintype Ω] [Fintype B]
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s : ℕ) (hs : 0 < s) (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ r, residueMass O w V s r) = 1 := by
  classical
  simp only [residueMass, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_auxiliaryMass w V s hs hV hw, mul_one]
  exact sum_mainMass O hO

def liftedMass {X A Ω B : Type*} [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s M : ℕ) (x : X) : ℝ :=
  residueMass O w V s (f x, g x) / (M : ℝ)

theorem liftedMass_nonneg {X A Ω B : Type*} [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s M : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (x : X) :
    0 ≤ liftedMass f g O w V s M x :=
  div_nonneg (mul_nonneg (mainMass_nonneg O (f x))
    (auxiliaryMass_nonneg w V s hw (g x))) (Nat.cast_nonneg _)

theorem sum_liftedMass {X A Ω B : Type*} [Fintype X] [Fintype A] [Fintype Ω]
    [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (hs : 0 < s) (hM : 0 < M)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1)
    (hf : ∀ r : A × (Fin 3 → B),
      (Finset.univ.filter (fun x => (f x, g x) = r)).card = M) :
    (∑ x, liftedMass f g O w V s M x) = 1 := by
  classical
  exact sum_uniform_lift (fun x => (f x, g x)) M hM hf
    (residueMass O w V s) (sum_residueMass O hO w V s hs hV hw)

def auxiliaryWeight {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B) (b : Fin 3 → B) : ℝ :=
  (((q : ℝ) ^ 3) / (s : ℝ)) ^ 3 * inclusionMass w V b

theorem lifting_normalization (h q L s o : ℝ) (z : ℝ)
    (hh : h ≠ 0) (hq : q ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0) (ho : o ≠ 0) :
    (1 / o) * (z / s ^ 3) / L ^ 9 =
      h ^ 9 / ((L * (h * q)) ^ 9 * o) * ((q ^ 3 / s) ^ 3 * z) := by
  field_simp

theorem liftedMass_eq_weight {X A Ω B : Type*} [Fintype Ω] [DecidableEq A]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (x : X) :
    liftedMass f g O w V s (L ^ 9) x =
      if f x ∈ O then
        (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * (O.card : ℝ)) *
          auxiliaryWeight q s w V (g x)
      else 0 := by
  classical
  unfold liftedMass residueMass mainMass auxiliaryMass auxiliaryWeight
  split_ifs with hx
  · simp only [Nat.cast_pow, Nat.cast_mul]
    apply lifting_normalization
    · exact_mod_cast Nat.ne_of_gt hh
    · exact_mod_cast Nat.ne_of_gt hq
    · exact_mod_cast Nat.ne_of_gt hL
    · exact_mod_cast Nat.ne_of_gt hs
    · exact_mod_cast Finset.card_ne_zero.mpr hO
  · simp

theorem exact_lifting_identity {X A Ω B : Type*} [Fintype Ω] [DecidableEq A]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (E : Finset X) :
    (∑ x ∈ E, liftedMass f g O w V s (L ^ 9) x) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * (O.card : ℝ)) *
        ∑ x ∈ E.filter (fun x => f x ∈ O), auxiliaryWeight q s w V (g x) := by
  classical
  simp_rw [liftedMass_eq_weight f g O hO w V s h q L hs hh hq hL]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

def conditionalColumnMass {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ) (x : X) : ℝ := by
  classical
  exact if f x = a ∧ g x ∈ V then 1 / ((s : ℝ) * (L : ℝ) ^ 3) else 0

theorem conditionalColumnMass_nonneg {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ) (x : X) :
    0 ≤ conditionalColumnMass f g a V s L x := by
  classical
  unfold conditionalColumnMass
  split_ifs <;> positivity

theorem sum_conditionalColumnMass {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ)
    (hs : 0 < s) (hL : 0 < L) (hV : V.card = s)
    (hf : ∀ r : A × B, (Finset.univ.filter (fun x => (f x, g x) = r)).card = L ^ 3) :
    (∑ x, conditionalColumnMass f g a V s L x) = 1 := by
  classical
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  let p : A × B → ℝ := fun r => (if r.1 = a then 1 else 0) * mainMass V r.2
  have hp : (∑ r, p r) = 1 := by
    dsimp [p]
    rw [Fintype.sum_prod_type]
    change (∑ x : A, ∑ y : B, ((if x = a then 1 else 0) : ℝ) * mainMass V y) = 1
    simp_rw [← Finset.mul_sum]
    simp_rw [sum_mainMass V hVne]
    simp only [mul_one]
    simp
  have hnormal := sum_uniform_lift (fun x => (f x, g x)) (L ^ 3)
    (pow_pos hL _) hf p hp
  calc
    (∑ x, conditionalColumnMass f g a V s L x) =
        ∑ x, p (f x, g x) / ((L ^ 3 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [p]
      by_cases hfa : f x = a <;> by_cases hgv : g x ∈ V <;>
        simp [conditionalColumnMass, mainMass, hfa, hgv, hV, div_eq_mul_inv, mul_inv_rev,
          mul_comm]
    _ = 1 := hnormal

theorem product_conditionalColumnMass {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : Fin 3 → A) (V : Finset B) (s L : ℕ)
    (x : Fin 3 → X) :
    (∏ i, conditionalColumnMass f g (a i) V s L (x i)) =
      if (fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i)) then
        1 / ((s : ℝ) ^ 3 * (L : ℝ) ^ 9) else 0 := by
  classical
  have hp : (∀ i, f (x i) = a i ∧ g (x i) ∈ V) ↔
      (fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i)) := by
    simp only [TripleIn, funext_iff, forall_and]
  by_cases hall : ∀ i, f (x i) = a i ∧ g (x i) ∈ V
  · calc
      (∏ i, conditionalColumnMass f g (a i) V s L (x i)) =
          ∏ _i : Fin 3, (1 : ℝ) / ((s : ℝ) * (L : ℝ) ^ 3) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [conditionalColumnMass, hall i]
      _ = _ := by simp [hp.mp hall, mul_pow, ← pow_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hz : conditionalColumnMass f g (a i) V s L (x i) = 0 := by
      simp [conditionalColumnMass, hi]
    have hzero : (∏ i, conditionalColumnMass f g (a i) V s L (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hnot : ¬ ((fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i))) :=
      fun h => hall (hp.mpr h)
    rw [hzero]
    simp [hnot]

theorem sum_independent_indicators {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (ρ : Θ → ℝ) (w : Ω → ℝ) (P : Θ → Prop) (Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (K : ℝ) :
    (∑ θ, ρ θ * ∑ ω, w ω * (if P θ ∧ Q ω then K else 0)) =
      (∑ θ, if P θ then ρ θ else 0) * (∑ ω, if Q ω then w ω else 0) * K := by
  classical
  calc
    (∑ θ, ρ θ * ∑ ω, w ω * (if P θ ∧ Q ω then K else 0)) =
        ∑ θ, (if P θ then ρ θ else 0) * ((∑ ω, if Q ω then w ω else 0) * K) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      by_cases hP : P θ
      · simp only [hP, true_and, ite_true]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω hω
        by_cases hQ : Q ω <;> simp [hQ]
      · simp [hP]
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

def pushforwardMass {Θ A : Type*} [Fintype Θ]
    (ρ : Θ → ℝ) (F : Θ → A) (a : A) : ℝ := by
  classical
  exact ∑ θ, if a = F θ then ρ θ else 0

theorem averaged_columns_eq_liftedMass
    {X A B Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (f : X → A) (g : X → B) (F : Θ → (Fin 3 → A))
    (ρ : Θ → ℝ) (w : Ω → ℝ) (V : Ω → Finset B)
    (O : Finset (Fin 3 → A)) (s L : ℕ)
    (hpush : ∀ a, pushforwardMass ρ F a = mainMass O a)
    (x : Fin 3 → X) :
    (∑ θ, ρ θ * ∑ ω, w ω *
      ∏ i, conditionalColumnMass f g (F θ i) (V ω) s L (x i)) =
      liftedMass (fun x i => f (x i)) (fun x i => g (x i))
        O w V s (L ^ 9) x := by
  classical
  simp_rw [product_conditionalColumnMass]
  rw [sum_independent_indicators]
  have hmain : (∑ θ, if (fun i => f (x i)) = F θ then ρ θ else 0) =
      mainMass O (fun i => f (x i)) := by
    calc
      (∑ θ, if (fun i => f (x i)) = F θ then ρ θ else 0) =
          pushforwardMass ρ F (fun i => f (x i)) := by
        unfold pushforwardMass
        apply Finset.sum_congr rfl
        intro θ hθ
        by_cases h : (fun i => f (x i)) = F θ <;> simp [h]
      _ = _ := hpush _
  rw [hmain]
  unfold liftedMass residueMass auxiliaryMass inclusionMass
  simp only [Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end Problem355.LiftingProbability

end

end OAI
end

section -- MOD NORMDECOMPOSITION
namespace OAI

namespace Problem355.NormDecomposition

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]

private theorem sum_swap_first (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f j i k) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]

private theorem sum_swap_last (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f i k j) = ∑ i, ∑ j, ∑ k, f i j k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem sum_rotate (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f j i k :=
      sum_swap_last (fun i j k => f j i k)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_swap_first f

private theorem sum_rotate' (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i k j :=
      sum_swap_first (fun i j k => f i k j)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_swap_last f

private theorem sum_reverse (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f j k i :=
      sum_swap_last (fun i j k => f j k i)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_rotate' f

variable [LinearOrder ι]

def increasingSum (f : ι → ι → ι → R) : R :=
  ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0

omit [Fintype ι] in
private theorem partition_pointwise (f : ι → ι → ι → R)
    (h12 : ∀ i k, f i i k = 0) (h13 : ∀ i j, f i j i = 0)
    (h23 : ∀ i j, f i j j = 0) (i j k : ι) :
    f i j k =
      (if i < j ∧ j < k then f i j k else 0) +
      (if i < k ∧ k < j then f i j k else 0) +
      (if j < i ∧ i < k then f i j k else 0) +
      (if j < k ∧ k < i then f i j k else 0) +
      (if k < i ∧ i < j then f i j k else 0) +
      (if k < j ∧ j < i then f i j k else 0) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · simp only [hij, hjk, lt_trans hij hjk, and_self, ite_true,
        not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt (lt_trans hij hjk),
        false_and, and_false, ite_false, add_zero]
    · subst k
      simp [h23]
    · rcases lt_trichotomy i k with hik | hik | hik
      · simp [hij, hjk, hik, not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt hik]
      · subst k
        simp [h13]
      · simp [hij, hjk, hik, not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt hik]
  · subst j
    simp [h12]
  · rcases lt_trichotomy i k with hik | hik | hik
    · simp [hij, hik, lt_trans hij hik, not_lt_of_gt hij, not_lt_of_gt hik,
        not_lt_of_gt (lt_trans hij hik)]
    · subst k
      simp [h13]
    · rcases lt_trichotomy j k with hjk | hjk | hjk
      · simp [hij, hik, hjk, not_lt_of_gt hij, not_lt_of_gt hik, not_lt_of_gt hjk]
      · subst k
        simp [h23]
      · simp [hij, hik, hjk, not_lt_of_gt hij, not_lt_of_gt hik, not_lt_of_gt hjk]

theorem sum_eq_six_increasing (f : ι → ι → ι → R)
    (h12 : ∀ i k, f i i k = 0) (h13 : ∀ i j, f i j i = 0)
    (h23 : ∀ i j, f i j j = 0) :
    (∑ i, ∑ j, ∑ k, f i j k) =
      increasingSum f + increasingSum (fun i j k => f i k j) +
      increasingSum (fun i j k => f j i k) +
      increasingSum (fun i j k => f k i j) +
      increasingSum (fun i j k => f j k i) +
      increasingSum (fun i j k => f k j i) := by
  have h132 : increasingSum (fun i j k => f i k j) =
      ∑ i, ∑ j, ∑ k, if i < k ∧ k < j then f i j k else 0 :=
    sum_swap_last (fun i j k => if i < k ∧ k < j then f i j k else 0)
  have h213 : increasingSum (fun i j k => f j i k) =
      ∑ i, ∑ j, ∑ k, if j < i ∧ i < k then f i j k else 0 :=
    sum_swap_first (fun i j k => if j < i ∧ i < k then f i j k else 0)
  have h312 : increasingSum (fun i j k => f k i j) =
      ∑ i, ∑ j, ∑ k, if j < k ∧ k < i then f i j k else 0 :=
    sum_rotate (fun i j k => if j < k ∧ k < i then f i j k else 0)
  have h231 : increasingSum (fun i j k => f j k i) =
      ∑ i, ∑ j, ∑ k, if k < i ∧ i < j then f i j k else 0 :=
    sum_rotate' (fun i j k => if k < i ∧ i < j then f i j k else 0)
  have h321 : increasingSum (fun i j k => f k j i) =
      ∑ i, ∑ j, ∑ k, if k < j ∧ j < i then f i j k else 0 :=
    sum_reverse (fun i j k => if k < j ∧ j < i then f i j k else 0)
  rw [h132, h213, h312, h231, h321]
  unfold increasingSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact partition_pointwise f h12 h13 h23 i j k

theorem alternating_triple_sum (c : ι → ι → ι → R)
    (h12 : ∀ i k, c i i k = 0) (h13 : ∀ i j, c i j i = 0)
    (h23 : ∀ i j, c i j j = 0)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k)
    (x y z : ι → R) :
    (∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k) =
      increasingSum (fun i j k => c i j k *
        Matrix.det !![x i, y i, z i; x j, y j, z j; x k, y k, z k]) := by
  rw [sum_eq_six_increasing
    (fun i j k => c i j k * x i * y j * z k)
    (by intro i k; simp [h12])
    (by intro i j; simp [h13])
    (by intro i j; simp [h23])]
  unfold increasingSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i < j ∧ j < k
  · simp [h, Matrix.det_fin_three]
    have h132 := hs23 i j k
    have h213 := hs12 i j k
    have h312 : c k i j = c i j k := by rw [hs12, h132, neg_neg]
    have h231 : c j k i = c i j k := by rw [hs23, h213, neg_neg]
    have h321 : c k j i = -c i j k := by rw [hs12, h231]
    rw [h132, h213, h312, h231, h321]
    ring
  · simp [h]

theorem alternating_triple_sum_of_two_ne_zero [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (c : ι → ι → ι → R)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k)
    (x y z : ι → R) :
    (∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k) =
      increasingSum (fun i j k => c i j k *
        Matrix.det !![x i, y i, z i; x j, y j, z j; x k, y k, z k]) := by
  have hz (a : R) (ha : a = -a) : a = 0 := by
    have hh : (2 : R) * a = 0 := by linear_combination ha
    exact (mul_eq_zero.mp hh).resolve_left h2
  have h12 : ∀ i k, c i i k = 0 := fun i k => hz _ (hs12 i i k)
  have h23 : ∀ i j, c i j j = 0 := fun i j => hz _ (hs23 i j j)
  have h13 : ∀ i j, c i j i = 0 := by
    intro i j
    rw [hs12, h23, neg_zero]
  exact alternating_triple_sum c h12 h13 h23 hs12 hs23 x y z

end Problem355.NormDecomposition

end OAI
end

section -- MOD NORMFOUNDATION
namespace OAI

noncomputable section

namespace Problem355.NormFoundation

open Matrix

def momentColumn {K : Type*} [CommRing K] (x : K) : Fin 3 → K :=
  ![1, x, x ^ 2]

def momentMatrix {K : Type*} [CommRing K] (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 1, 1; x, y, z; x ^ 2, y ^ 2, z ^ 2]

theorem det_momentMatrix {K : Type*} [CommRing K] (x y z : K) :
    (momentMatrix x y z).det = (y - x) * (z - x) * (z - y) := by
  rw [Matrix.det_fin_three]
  simp [momentMatrix]
  ring

theorem det_momentMatrix_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (momentMatrix x y z).det ≠ 0 := by
  rw [det_momentMatrix]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy.symm)
    (sub_ne_zero.mpr hxz.symm)) (sub_ne_zero.mpr hyz.symm)

theorem norm_det_momentMatrix_ne_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Algebra.norm F (momentMatrix x y z).det ≠ 0 := by
  exact Algebra.norm_ne_zero_iff.mpr (det_momentMatrix_ne_zero hxy hxz hyz)

theorem norm_det_momentMatrix_eq_prod {F K : Type*} [Field F] [Field K]
    [Finite K] [Algebra F K] (x y z : K) :
    algebraMap F K (Algebra.norm F (momentMatrix x y z).det) =
      ∏ j ∈ Finset.range (Module.finrank F K),
        ((y - x) * (z - x) * (z - y)) ^ (Nat.card F ^ j) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, det_momentMatrix]

end Problem355.NormFoundation

end

end OAI
end

section -- MOD PLANEREDUCTION
namespace OAI

namespace Problem355.PlaneReduction

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

lemma intCast_sum_mul (q : ℕ) (x y : ι → ℤ) :
    ((∑ i, x i * y i : ℤ) : ZMod q) =
      ∑ i, (x i : ZMod q) * (y i : ZMod q) := by
  simp

theorem lift_orthogonal (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  classical
  choose a ha using fun i => ZMod.intCast_surjective (v i)
  let t : ℤ := ∑ i, x i * a i
  have ht : (t : ZMod q) = 0 := by
    simpa [t, ha] using hv
  refine ⟨fun i => a i - t * z i, ?_, ?_⟩
  · calc
      (∑ i, x i * (a i - t * z i)) =
          (∑ i, x i * a i) - t * (∑ i, x i * z i) := by
            simp only [mul_sub, Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hz]; simp [t]
  · intro i
    simp [ht, ha]

theorem lift_orthogonal_scaled (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, ((E * w i : ℤ) : ZMod q) = v i := by
  obtain ⟨u, hu⟩ := hE
  let v' : ι → ZMod q := fun i => (↑(u⁻¹) : ZMod q) * v i
  have hv' : ∑ i, (x i : ZMod q) * v' i = 0 := by
    calc
      (∑ i, (x i : ZMod q) * v' i) =
          (↑(u⁻¹) : ZMod q) * ∑ i, (x i : ZMod q) * v i := by
            simp only [v', Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hv, mul_zero]
  obtain ⟨w, hw, hred⟩ := lift_orthogonal q x z hz v' hv'
  refine ⟨w, hw, ?_⟩
  intro i
  rw [Int.cast_mul, hred, ← hu]
  simp [v', ← mul_assoc]

theorem lift_orthogonal_mem (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (Λ : Submodule ℤ (ι → ℤ))
    (hΛ : ∀ w : ι → ℤ, E • w ∈ Λ) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, w ∈ Λ ∧ (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  obtain ⟨w, hw, hred⟩ := lift_orthogonal_scaled q x z hz E hE v hv
  refine ⟨E • w, hΛ w, ?_, ?_⟩
  · change (∑ i, x i * (E * w i)) = 0
    calc
      (∑ i, x i * (E * w i)) = E * ∑ i, x i * w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hw, mul_zero]
  · exact hred

theorem normal_reduction_ne_zero (q : ℕ) [Nontrivial (ZMod q)]
    (x z : ι → ℤ) (hz : ∑ i, x i * z i = 1) :
    (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hx
  have hcast : (∑ i, (x i : ZMod q) * (z i : ZMod q)) = 1 := by
    simpa using congrArg (fun a : ℤ => (a : ZMod q)) hz
  have hxi : ∀ i, (x i : ZMod q) = 0 := fun i => congrFun hx i
  simp [hxi] at hcast

theorem annihilator_of_split_kernel {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ v : ι → R, x ⬝ᵥ v = 0 → δ ⬝ᵥ v = 0) :
    δ = (δ ⬝ᵥ z) • x := by
  apply dotProduct_eq
  intro v
  have hker : x ⬝ᵥ (v - (x ⬝ᵥ v) • z) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, hz]
  have hd := hδ _ hker
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hd
  rw [smul_dotProduct, smul_eq_mul]
  exact (sub_eq_zero.mp hd).trans (mul_comm _ _)

theorem exists_in_kernel_not_annihilated_of_split {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ a : R, δ ≠ a • x) :
    ∃ v : ι → R, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  by_contra! h
  exact hδ _ (annihilator_of_split_kernel x z δ hz h)

theorem exists_in_kernel_not_annihilated {F : Type*} [Field F]
    (x δ : ι → F) (hx : x ≠ 0) (hδ : ∀ a : F, δ ≠ a • x) :
    ∃ v : ι → F, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply exists_in_kernel_not_annihilated_of_split x
    (Pi.single i (x i)⁻¹) δ _ hδ
  simp [dotProduct_single, hi]

end Problem355.PlaneReduction

end OAI
end

section -- MOD PRIMEPOWERGL
namespace OAI

namespace Problem355.PrimePowerGL

open Matrix

theorem map_GL_surjective {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n) f) := by
  classical
  intro A
  choose B hB using fun i j => hf (A i j)
  have hmap : Matrix.map (Matrix.of B) f = (A : Matrix n n S) := by
    ext i j
    exact hB i j
  have hdet : IsUnit (Matrix.det (Matrix.of B)) := hu _ (by
    rw [RingHom.map_det]
    change IsUnit (Matrix.det (Matrix.map (Matrix.of B) f))
    rw [hmap]
    exact A.det.isUnit)
  let U : GL n R := Matrix.GeneralLinearGroup.mk'' (Matrix.of B) hdet
  refine ⟨U, ?_⟩
  apply Units.ext
  exact hmap

theorem prime_power_reflects_units (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) :
    IsUnit (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p) x) ↔
      IsUnit x := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp0⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]
  rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hk]

theorem prime_power_GL_surjective (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n)
      (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p))) := by
  apply map_GL_surjective
  · exact ZMod.castHom_surjective _
  · intro x hx
    exact (prime_power_reflects_units p k hp hk x).mp hx

noncomputable def fiberEquivKer {R S : Type*} [AddGroup R] [AddGroup S]
    (f : R →+ S) (hf : Function.Surjective f) (y : S) :
    {x : R // f x = y} ≃ f.ker := by
  classical
  let r := Classical.choose (hf y)
  have hr : f r = y := Classical.choose_spec (hf y)
  refine
    { toFun := fun x => ⟨x.1 - r, ?_⟩
      invFun := fun x => ⟨x.1 + r, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change f (x.1 - r) = 0
    simp [map_sub, x.2, hr]
  · have hx : f x.1 = 0 := x.2
    simp [map_add, hx, hr]
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

noncomputable def unitsEquivSigmaFiber {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Rˣ ≃ Σ y : Sˣ, {x : R // f x = (y : S)} where
  toFun x := ⟨Units.map f.toMonoidHom x, ⟨x, rfl⟩⟩
  invFun x := (hu x.2.1 (by rw [x.2.2]; exact x.1.isUnit)).unit
  left_inv x := by apply Units.ext; simp
  right_inv x := by
    rcases x with ⟨y, x, hx⟩
    apply Sigma.ext
    · apply Units.ext
      simp [hx]
    · apply (Subtype.heq_iff_coe_eq (fun z => by simp [hx])).mpr
      simp

theorem card_units_of_surjective {R S : Type*} [Ring R] [Ring S]
    [Fintype R] [Fintype S] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Nat.card Rˣ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
  classical
  let : Fintype Sˣ := Fintype.ofFinite _
  calc
    Nat.card Rˣ = ∑ y : Sˣ, Nat.card {x : R // f x = (y : S)} := by
      rw [Nat.card_congr (unitsEquivSigmaFiber f hu), Nat.card_sigma]
    _ = ∑ _ : Sˣ, Nat.card f.toAddMonoidHom.ker := by
      apply Finset.sum_congr rfl
      intro y hy
      exact Nat.card_congr (fiberEquivKer f.toAddMonoidHom hf y)
    _ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
      simp [Nat.card_eq_fintype_card]

noncomputable def matrixKernelEquiv {R S n : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq n] (f : R →+* S) :
    (f.mapMatrix (m := n)).toAddMonoidHom.ker ≃
      (n → n → f.toAddMonoidHom.ker) where
  toFun A i j := ⟨A.1 i j, by
    have hA : f.mapMatrix A.1 = 0 := A.2
    exact congrFun (congrFun hA i) j⟩
  invFun A := ⟨fun i j => (A i j).1, by
    ext i j
    exact (A i j).2⟩
  left_inv A := by rfl
  right_inv A := by rfl

theorem card_matrix_kernel {R S n : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq n] (f : R →+* S) :
    Nat.card (f.mapMatrix (m := n)).toAddMonoidHom.ker =
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n * Fintype.card n) := by
  rw [Nat.card_congr (matrixKernelEquiv f), Nat.card_fun, Nat.card_fun,
    ← pow_mul, Nat.card_eq_fintype_card (α := n)]

theorem card_GL_of_surjective {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] [Fintype n] [DecidableEq n] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Nat.card (GL n R) = Nat.card (GL n S) *
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n * Fintype.card n) := by
  have hfM : Function.Surjective (f.mapMatrix (m := n)) := by
    intro A
    choose B hB using fun i j => hf (A i j)
    exact ⟨B, by ext i j; exact hB i j⟩
  have huM : ∀ A : Matrix n n R, IsUnit (f.mapMatrix A) → IsUnit A := by
    intro A hA
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    apply hu
    rwa [RingHom.map_det]
  change Nat.card (Matrix n n R)ˣ = _
  rw [card_units_of_surjective (f.mapMatrix) hfM huM, card_matrix_kernel]

theorem card_prime_power_kernel (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk))
      (ZMod p)).toAddMonoidHom.ker = p ^ (k - 1) := by
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  have hf : Function.Surjective f := ZMod.castHom_surjective _
  have hrange : f.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr hf
  have h := f.toAddMonoidHom.ker.card_mul_index
  rw [AddSubgroup.index_ker, hrange] at h
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h
  simp only [Nat.card_zmod] at h
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  calc
    Nat.card f.toAddMonoidHom.ker * p = p ^ k := h
    _ = p ^ (k - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega

theorem card_GL_prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (ZMod (p ^ k))) =
      Nat.card (GL n (ZMod p)) * p ^ ((k - 1) * (Fintype.card n * Fintype.card n)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  rw [card_GL_of_surjective f (ZMod.castHom_surjective _) (fun x hx =>
    (prime_power_reflects_units p k hp hk x).mp hx)]
  rw [card_prime_power_kernel p k hp hk, ← pow_mul]

theorem card_GL_three_field (F : Type*) [Field F] [Fintype F] :
    Nat.card (GL (Fin 3) F) =
      (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 3 - Fintype.card F) *
        (Fintype.card F ^ 3 - Fintype.card F ^ 2) := by
  simp [Matrix.card_GL_field, Fin.prod_univ_succ, mul_assoc]

theorem card_GL_three_field_lower (F : Type*) [Field F] [Fintype F] :
    (21 / 64 : ℝ) * (Fintype.card F : ℝ) ^ 9 ≤
      (Nat.card (GL (Fin 3) F) : ℝ) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have h1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq0
  have hq3 : q ≤ q ^ 3 := Nat.le_pow (by norm_num)
  have hq23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq0 (by norm_num)
  rw [card_GL_three_field]
  change (21 / 64 : ℝ) * (q : ℝ) ^ 9 ≤
    (((q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) : ℕ) : ℝ)
  push_cast [Nat.cast_sub h1, Nat.cast_sub hq3, Nat.cast_sub hq23]
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hpow2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hpow3 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by
    nlinarith [mul_le_mul hpow2 hqr (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)]
  have ha : (7 / 8 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - 1 := by nlinarith
  have hb : (3 / 4 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - q := by
    nlinarith [mul_le_mul_of_nonneg_right hpow2 hqnonneg]
  have hc : (1 / 2 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - (q : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hqr (sq_nonneg (q : ℝ))]
  calc
    (21 / 64 : ℝ) * (q : ℝ) ^ 9 =
      ((7 / 8 : ℝ) * (q : ℝ) ^ 3) * ((3 / 4 : ℝ) * (q : ℝ) ^ 3) *
        ((1 / 2 : ℝ) * (q : ℝ) ^ 3) := by ring
    _ ≤ ((q : ℝ) ^ 3 - 1) * ((q : ℝ) ^ 3 - q) *
        ((q : ℝ) ^ 3 - (q : ℝ) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul ha hb (by positivity) (by linarith [ha])
      · exact hc
      · positivity
      · exact mul_nonneg (by linarith [ha]) (by linarith [hb])

theorem card_GL_three_prime_power_lower (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 9 ≤
      (Nat.card (GL (Fin 3) (ZMod (p ^ k))) : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfield := card_GL_three_field_lower (ZMod p)
  simp only [ZMod.card] at hfield
  rw [card_GL_prime_power p k hp hk (Fin 3)]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  norm_num only [show 3 * 3 = 9 by norm_num]
  have hpow : ((p : ℝ) ^ k) ^ 9 =
      (p : ℝ) ^ 9 * (p : ℝ) ^ ((k - 1) * 9) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfield (by positivity)

end Problem355.PrimePowerGL

end OAI
end

section -- MOD PRIMITIVEVECTOR
namespace OAI

namespace Problem355.PrimitiveVector

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem exists_factorization (x : ι → ℤ) (hx : x ≠ 0) :
    ∃ (g : ℤ) (y z : ι → ℤ),
      0 < g ∧ (∀ i, x i = g * y i) ∧ (∑ i, y i * z i = 1) ∧
      (∀ i, |y i| ≤ |x i|) ∧ (∀ i, y i = 0 ↔ x i = 0) := by
  classical
  have hxi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hxi
  let g : ℤ := Finset.univ.gcd x
  have hg_nonneg : 0 ≤ g :=
    Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hg_ne : g ≠ 0 := by
    intro hg
    exact hi ((Finset.gcd_eq_zero_iff.mp hg) i (Finset.mem_univ i))
  have hg_pos : 0 < g := lt_of_le_of_ne hg_nonneg (Ne.symm hg_ne)
  obtain ⟨y, hxy, hy⟩ := Finset.extract_gcd x
    (show (Finset.univ : Finset ι).Nonempty from ⟨i, Finset.mem_univ i⟩)
  have hfactor : ∀ i, x i = g * y i := fun i => hxy i (Finset.mem_univ i)
  obtain ⟨z, hz⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset ι) y
  have hbezout : ∑ i, y i * z i = 1 := by
    simpa only [hy] using hz.symm
  refine ⟨g, y, z, hg_pos, hfactor, hbezout, ?_, ?_⟩
  · intro j
    rw [hfactor j, abs_mul, abs_of_pos hg_pos]
    have hg_one : 1 ≤ g := hg_pos
    nlinarith [abs_nonneg (y j)]
  · intro j
    rw [hfactor j]
    simp [hg_ne]

theorem dot_eq_zero_of_factor {g : ℤ} (hg : g ≠ 0)
    {x y : ι → ℤ} (hxy : ∀ i, x i = g * y i)
    (a : ι → ℤ) (ha : ∑ i, a i * x i = 0) :
    ∑ i, a i * y i = 0 := by
  have hmul : g * (∑ i, a i * y i) = 0 := by
    calc
      _ = ∑ i, a i * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hxy i]
        ring
      _ = 0 := ha
  exact (mul_eq_zero.mp hmul).resolve_left hg

theorem exists_factorization_mem_ker {κ : Type*}
    (A : Matrix κ ι ℤ) (x : ι → ℤ) (hx : x ≠ 0)
    (hAx : A.mulVec x = 0) :
    ∃ (g : ℤ) (y z : ι → ℤ),
      0 < g ∧ (∀ i, x i = g * y i) ∧ (∑ i, y i * z i = 1) ∧
      (∀ i, |y i| ≤ |x i|) ∧ (∀ i, y i = 0 ↔ x i = 0) ∧
      A.mulVec y = 0 := by
  obtain ⟨g, y, z, hg, hxy, hyz, hbound, hzero⟩ := exists_factorization x hx
  refine ⟨g, y, z, hg, hxy, hyz, hbound, hzero, ?_⟩
  funext k
  apply dot_eq_zero_of_factor hg.ne' hxy (A k)
  exact congrFun hAx k

end Problem355.PrimitiveVector

end OAI
end

section -- MOD SHORTRELATIONS
namespace OAI

namespace Problem355.ShortRelations

open scoped BigOperators

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {x : ℤ}
    (hx : x ≠ 0) (hbound : |x| < (q : ℤ)) : (x : ZMod q) ≠ 0 := by
  intro hcast
  exact hx (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).1 hcast) hbound)

theorem sum_smul_ne_zero_of_sum_eq_zero
    {ι V : Type*} [Fintype ι] {q : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| < (q : ℤ)) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  intro hrel
  have hsum' : ∑ i, (x i : ZMod q) = 0 := by
    simpa only [Int.cast_sum, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ZMod q)) hsum
  have hz : ∀ i, (x i : ZMod q) = 0 := by
    intro i
    exact hp.eq_zero_of_sum_eq_zero hsum' hrel i (Finset.mem_univ i)
  apply hne
  funext i
  exact Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) q).1 (hz i)) (hshort i)

theorem sum_smul_ne_zero_of_bounded_coefficients
    {ι V : Type*} [Fintype ι] {q H : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  apply sum_smul_ne_zero_of_sum_eq_zero hp hsum ?_ hne
  intro i
  exact lt_of_le_of_lt (hshort i) (by exact_mod_cast hHq)

theorem mulVec_ne_zero_of_sum_eq_zero
    {m ι : Type*} [Fintype ι] {q : ℕ}
    {A : Matrix m ι (ZMod q)}
    (hA : AffineIndependent (ZMod q) (fun j => fun i => A i j))
    {x : ι → ℤ} (hsum : ∑ j, x j = 0)
    (hshort : ∀ j, |x j| < (q : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun j => (x j : ZMod q)) ≠ 0 := by
  have h := sum_smul_ne_zero_of_sum_eq_zero hA hsum hshort hne
  convert h using 1
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Problem355.ShortRelations

end OAI
end

section -- MOD SUCCESSIVEVECTORS
namespace OAI

namespace Problem355.SuccessiveVectors

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem exists_shortest_with_property (L : Submodule ℤ E) [DiscreteTopology L]
    (P : E → Prop) (hP : ∃ v ∈ L, P v) :
    ∃ v ∈ L, P v ∧ ∀ w ∈ L, P w → ‖v‖ ≤ ‖w‖ := by
  classical
  obtain ⟨x, hxL, hxP⟩ := hP
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hf : (Metric.closedBall (0 : E) ‖x‖ ∩ (L : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))
  let S : Set E := {v | v ∈ L ∧ P v ∧ ‖v‖ ≤ ‖x‖}
  have hSfin : S.Finite := hf.subset (by
    intro v hv
    exact ⟨by simpa using hv.2.2, hv.1⟩)
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S norm hSfin ⟨x, hxL, hxP, le_rfl⟩
  refine ⟨v, hv.1, hv.2.1, ?_⟩
  intro w hwL hwP
  by_cases hw : ‖w‖ ≤ ‖x‖
  · exact hmin w ⟨hwL, hwP, hw⟩
  · exact hv.2.2.trans (le_of_not_ge hw)

variable [NormedSpace ℝ E]

theorem exists_shortest_outside (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (W : Submodule ℝ E) (hW : W ≠ ⊤) :
    ∃ v ∈ L, v ∉ W ∧ 0 < ‖v‖ ∧
      ∀ w ∈ L, w ∉ W → ‖v‖ ≤ ‖w‖ := by
  have hex : ∃ v ∈ L, v ∉ W := by
    by_contra h
    have hle : Submodule.span ℝ (L : Set E) ≤ W := by
      apply Submodule.span_le.mpr
      intro v hv
      by_contra hvW
      exact h ⟨v, hv, hvW⟩
    rw [IsZLattice.span_top] at hle
    exact hW (top_le_iff.mp hle)
  obtain ⟨v, hvL, hvW, hmin⟩ := exists_shortest_with_property L (fun v => v ∉ W) hex
  refine ⟨v, hvL, hvW, norm_pos_iff.mpr ?_, hmin⟩
  intro hv0
  exact hvW (hv0 ▸ W.zero_mem)

def earlier {n : ℕ} (v : Fin n → E) (i : Fin n) : Set E :=
  v '' {j | j < i}

omit [NormedAddCommGroup E] [ProperSpace E] [NormedSpace ℝ E] in
lemma earlier_snoc_castSucc {n : ℕ} (v : Fin n → E) (x : E) (i : Fin n) :
    earlier (Fin.snoc v x) i.castSucc = earlier v i := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    revert hj
    refine Fin.lastCases ?_ (fun k hj => ?_) j
    · intro hj
      exact (not_lt_of_ge (Fin.le_last _) hj).elim
    · exact ⟨k, hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.castSucc, hj, by simp⟩

omit [NormedAddCommGroup E] [ProperSpace E] [NormedSpace ℝ E] in
lemma earlier_snoc_last {n : ℕ} (v : Fin n → E) (x : E) :
    earlier (Fin.snoc v x) (Fin.last n) = Set.range v := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    revert hj
    refine Fin.lastCases ?_ (fun k _ => ?_) j
    · intro hj
      simp at hj
    · exact ⟨k, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp⟩

structure IsSuccessive (L : Submodule ℤ E) {n : ℕ} (v : Fin n → E) : Prop where
  mem_lattice : ∀ i, v i ∈ L
  independent : LinearIndependent ℝ v
  minimal : ∀ i, ∀ w ∈ L, w ∉ Submodule.span ℝ (earlier v i) → ‖v i‖ ≤ ‖w‖

theorem exists_successive (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [FiniteDimensional ℝ E] (n : ℕ)
    (hn : n ≤ Module.finrank ℝ E) :
    ∃ v : Fin n → E, IsSuccessive L v := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    exact ⟨by intro i; exact i.elim0, linearIndependent_empty_type, by intro i; exact i.elim0⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hn)
    have hW : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
      intro htop
      have hdim := finrank_span_eq_card hv.independent
      rw [htop] at hdim
      have hdim' : Module.finrank ℝ E = n := by simpa using hdim
      omega
    obtain ⟨x, hxL, hxW, _, hxmin⟩ := exists_shortest_outside L _ hW
    refine ⟨Fin.snoc v x, ?_⟩
    refine ⟨?_, linearIndependent_finSnoc.mpr ⟨hv.independent, hxW⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxL
      · simpa using hv.mem_lattice j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [earlier_snoc_last, Fin.snoc_last] using hxmin
      · simpa only [earlier_snoc_castSucc, Fin.snoc_castSucc] using hv.minimal j

theorem exists_successive_basis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [FiniteDimensional ℝ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, IsSuccessive L b := by
  obtain ⟨v, hv⟩ := exists_successive L (Module.finrank ℝ E) le_rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp), ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv

omit [ProperSpace E] in

theorem IsSuccessive.monotone_norm {L : Submodule ℤ E} {n : ℕ} {v : Fin n → E}
    (hv : IsSuccessive L v) : Monotone (fun i => ‖v i‖) := by
  intro i j hij
  apply hv.minimal i (v j) (hv.mem_lattice j)
  exact hv.independent.notMem_span_image (not_lt_of_ge hij)

omit [ProperSpace E] in

theorem IsSuccessive.norm_pos {L : Submodule ℤ E} {n : ℕ} {v : Fin n → E}
    (hv : IsSuccessive L v) (i : Fin n) : 0 < ‖v i‖ :=
  norm_pos_iff.mpr (hv.independent.ne_zero i)

end Problem355.SuccessiveVectors

end OAI
end

end Erdos507Port
