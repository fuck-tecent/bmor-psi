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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M03 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD AUXILIARYCAP
namespace OAI

namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F]

def quad (η x y : F) : F := x ^ 2 - η * y ^ 2

theorem quad_eq_zero_iff {η : F} (hη : ¬ IsSquare η) (x y : F) :
    quad η x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      apply hη
      refine ⟨x / y, ?_⟩
      have hxy : x ^ 2 = η * y ^ 2 := sub_eq_zero.mp h
      have heq : η = (x / y) ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hy)]
        exact hxy.symm
      simpa [pow_two] using heq
    refine ⟨?_, hy⟩
    simpa [quad, hy] using h
  · rintro ⟨rfl, rfl⟩
    simp [quad]

def graph (η : F) : Set (Fin 3 → F) :=
  {p | p 2 = quad η (p 0) (p 1)}

def linePoint (p q : Fin 3 → F) (t : F) : Fin 3 → F :=
  fun i => p i + t * (q i - p i)

theorem linePoint_mem_graph_iff {η : F} (hη : ¬ IsSquare η)
    {p q : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hpq : p ≠ q) (t : F) :
    linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro ht
    have hqdiff : quad η (q 0 - p 0) (q 1 - p 1) ≠ 0 := by
      intro hzero
      obtain ⟨hx, hy⟩ := (quad_eq_zero_iff hη _ _).mp hzero
      have hx' : p 0 = q 0 := (sub_eq_zero.mp hx).symm
      have hy' : p 1 = q 1 := (sub_eq_zero.mp hy).symm
      apply hpq
      funext i
      fin_cases i
      · exact hx'
      · exact hy'
      · exact hp.trans ((congrArg₂ (quad η) hx' hy').trans hq.symm)
    have hprod : t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) = 0 := by
      calc
        t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) =
            quad η (linePoint p q t 0) (linePoint p q t 1) -
              linePoint p q t 2 := by
                change p 2 = quad η (p 0) (p 1) at hp
                change q 2 = quad η (q 0) (q 1) at hq
                dsimp [linePoint]
                rw [hp, hq]
                dsimp [quad]
                ring
        _ = 0 := sub_eq_zero.mpr ht.symm
    rcases (mul_eq_zero.mp hprod).resolve_right hqdiff with h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · simpa [graph, linePoint] using hp
    · simpa [graph, linePoint] using hq

theorem linePoint_eq_lineMap (p q : Fin 3 → F) (t : F) :
    linePoint p q t = AffineMap.lineMap p q t := by
  ext i
  simp [linePoint, AffineMap.lineMap_apply, add_comm]

theorem not_collinear_graph {η : F} (hη : ¬ IsSquare η)
    {p q r : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hr : r ∈ graph η) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F)) := by
  intro hcol
  have hrline := hcol.mem_affineSpan_of_mem_of_ne
    (by simp : p ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : q ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : r ∈ ({p, q, r} : Set (Fin 3 → F))) hpq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrline
  have htgraph : linePoint p q t ∈ graph η := by
    rw [linePoint_eq_lineMap, ht]
    exact hr
  rcases (linePoint_mem_graph_iff hη hp hq hpq t).mp htgraph with ht0 | ht1
  · subst t
    exact hpr (by simpa using ht)
  · subst t
    exact hqr (by simpa using ht)

def graphEquiv (η : F) : (F × F) ≃ graph η where
  toFun xy := ⟨![xy.1, xy.2, quad η xy.1 xy.2], by simp [graph]⟩
  invFun p := (p.val 0, p.val 1)
  left_inv xy := by simp
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact p.property.symm

theorem card_graph [Fintype F] (η : F) :
    Nat.card (graph η) = Fintype.card F ^ 2 := by
  rw [Nat.card_congr (graphEquiv η).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, pow_two]

def IsCap (S : Set (Fin 3 → F)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F))

theorem IsCap.mono {S T : Set (Fin 3 → F)} (hS : IsCap S) (hTS : T ⊆ S) :
    IsCap T := by
  intro p hp q hq r hr hpq hpr hqr
  exact hS p (hTS hp) q (hTS hq) r (hTS hr) hpq hpr hqr

theorem IsCap.image {S : Set (Fin 3 → F)} (hS : IsCap S)
    (f : (Fin 3 → F) →ᵃ[F] (Fin 3 → F)) (hf : Function.Injective f) :
    IsCap (f '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
  have hcol := hS p hp q hq r hr
    (fun h => hpq (congrArg f h)) (fun h => hpr (congrArg f h))
    (fun h => hqr (congrArg f h))
  have hai := (affineIndependent_iff_not_collinear_set).mpr hcol
  have himage := hai.map' f hf
  apply (affineIndependent_iff_not_collinear_set).mp
  convert himage using 1
  funext i
  fin_cases i <;> rfl

theorem IsCap.translate {S : Set (Fin 3 → F)} (hS : IsCap S) (a : Fin 3 → F) :
    IsCap ((fun p => a + p) '' S) := by
  exact hS.image (AffineEquiv.constVAdd F (Fin 3 → F) a).toAffineMap
    (AffineEquiv.constVAdd F (Fin 3 → F) a).injective

theorem isCap_graph {η : F} (hη : ¬ IsSquare η) : IsCap (graph η) := by
  intro p hp q hq r hr hpq hpr hqr
  exact not_collinear_graph hη hp hq hr hpq hpr hqr

noncomputable def graphFinset [Fintype F] (η : F) : Finset (Fin 3 → F) :=
  (Set.toFinite (graph η)).toFinset

@[simp] theorem mem_graphFinset [Fintype F] (η : F) (p : Fin 3 → F) :
    p ∈ graphFinset η ↔ p ∈ graph η := by
  simp [graphFinset]

@[simp] theorem card_graphFinset [Fintype F] (η : F) :
    (graphFinset η).card = Fintype.card F ^ 2 := by
  rw [graphFinset, ← Set.ncard_eq_toFinset_card]
  exact card_graph η

theorem exists_finset_cap [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ S : Finset (Fin 3 → F), S.card = Fintype.card F ^ 2 ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  refine ⟨graphFinset η, card_graphFinset η, ?_⟩
  simpa [graphFinset] using isCap_graph hη

theorem exists_graph_cap [Finite F] (hF : ringChar F ≠ 2) :
    ∃ η : F, ∀ p ∈ graph η, ∀ q ∈ graph η, p ≠ q →
      ∀ t : F, linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  exact ⟨η, fun _ hp _ hq hpq t => linePoint_mem_graph_iff hη hp hq hpq t⟩

end Problem355.AuxiliaryCap

end OAI
end

section -- MOD DETERMINANTCOEFFICIENTS
namespace OAI

namespace Problem355.DigitCoefficients
noncomputable section
open scoped BigOperators
open Polynomial

def digitPolynomial (k : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range k, monomial i (a i)

lemma coeff_digitPolynomial (k u : ℕ) (a : ℕ → ℤ) :
    (digitPolynomial k a).coeff u = if u < k then a u else 0 := by
  classical
  simp [digitPolynomial, Polynomial.coeff_monomial, Finsupp.single_apply]

lemma abs_coeff_digitPolynomial_le (k : ℕ) (a : ℕ → ℤ) (L : ℤ)
    (hL : 0 ≤ L) (ha : ∀ i < k, |a i| ≤ L) (u : ℕ) :
    |(digitPolynomial k a).coeff u| ≤ L := by
  rw [coeff_digitPolynomial]
  split_ifs with h
  · exact ha u h
  · simpa using hL

lemma abs_coeff_digitPolynomial_mul_le (k : ℕ) (a : ℕ → ℤ)
    (q : ℤ[X]) (L M : ℤ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ha : ∀ i < k, |a i| ≤ L) (hq : ∀ i, |q.coeff i| ≤ M) (u : ℕ) :
    |(digitPolynomial k a * q).coeff u| ≤ (k : ℤ) * L * M := by
  classical
  unfold digitPolynomial
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  calc
    |∑ i ∈ Finset.range k, ((monomial i (a i)) * q).coeff u| ≤
        ∑ i ∈ Finset.range k, |((monomial i (a i)) * q).coeff u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, L * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with h
      · rw [abs_mul]
        exact mul_le_mul (ha i (Finset.mem_range.mp hi)) (hq (u-i))
          (abs_nonneg _) hL
      · simp only [mul_zero, abs_zero]
        exact mul_nonneg hL hM
    _ = (k : ℤ) * L * M := by simp; ring

lemma abs_coeff_triple_digitPolynomial_le (k : ℕ) (a b c : ℕ → ℤ)
    (L : ℤ) (hL : 0 ≤ L)
    (ha : ∀ i < k, |a i| ≤ L) (hb : ∀ i < k, |b i| ≤ L)
    (hc : ∀ i < k, |c i| ≤ L) (u : ℕ) :
    |(digitPolynomial k a * digitPolynomial k b * digitPolynomial k c).coeff u|
      ≤ (k : ℤ)^2 * L^3 := by
  rw [mul_assoc]
  have hbc : ∀ i, |(digitPolynomial k b * digitPolynomial k c).coeff i|
      ≤ (k : ℤ) * L * L :=
    abs_coeff_digitPolynomial_mul_le k b (digitPolynomial k c) L L hL hL hb
      (abs_coeff_digitPolynomial_le k c L hL hc)
  have h := abs_coeff_digitPolynomial_mul_le k a
    (digitPolynomial k b * digitPolynomial k c) L ((k : ℤ) * L * L)
    hL (by positivity) ha hbc u
  convert h using 1; ring

def determinantPolynomial (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) : ℤ[X] :=
  Matrix.det (Matrix.of (fun i j => digitPolynomial k (d i j)))

theorem abs_coeff_determinantPolynomial_le (k : ℕ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (L : ℤ) (hL : 0 ≤ L)
    (hd : ∀ i j v, v < k → |d i j v| ≤ L) (u : ℕ) :
    |(determinantPolynomial k d).coeff u| ≤ 6 * (k : ℤ)^2 * L^3 := by
  have ht (i j m n s t : Fin 3) := abs_le.mp
    (abs_coeff_triple_digitPolynomial_le k (d i j) (d m n) (d s t)
      L hL (hd i j) (hd m n) (hd s t) u)
  have h₁ := ht 0 0 1 1 2 2
  have h₂ := ht 0 0 1 2 2 1
  have h₃ := ht 0 1 1 0 2 2
  have h₄ := ht 0 1 1 2 2 0
  have h₅ := ht 0 2 1 0 2 1
  have h₆ := ht 0 2 1 1 2 0
  unfold determinantPolynomial
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  apply abs_le.mpr
  constructor <;> nlinarith

lemma eval_digitPolynomial (k : ℕ) (a : ℕ → ℤ) (B : ℤ) :
    (digitPolynomial k a).eval B = ∑ i ∈ Finset.range k, a i * B^i := by
  simp [digitPolynomial, Polynomial.eval_finsetSum]

lemma eval_determinantPolynomial (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) (B : ℤ) :
    (determinantPolynomial k d).eval B =
      Matrix.det (Matrix.of (fun i j => ∑ v ∈ Finset.range k, d i j v * B^v)) := by
  simp only [determinantPolynomial, Matrix.det_fin_three, Matrix.of_apply, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, eval_digitPolynomial]

lemma det_monomial_rows {R : Type*} [CommRing R]
    (v : Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.of (fun i j => monomial (v i) (A i j))) =
      monomial (v 0 + v 1 + v 2) A.det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Polynomial.monomial_mul_monomial, map_add, map_sub]

lemma determinantPolynomial_eq_sum (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    determinantPolynomial k d =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range k),
        monomial (v 0 + v 1 + v 2) (Matrix.det (Matrix.of (fun i j => d i j (v i)))) := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin 3) (R := ℤ[X])).toMultilinearMap.map_sum_finset
    (fun i v j => monomial v (d i j v)) (fun _ => Finset.range k)
  change Matrix.det (Matrix.of (fun i => ∑ v ∈ Finset.range k, fun j => monomial v (d i j v))) = _ at h
  have hrows : (fun i => ∑ v ∈ Finset.range k, fun j => monomial v (d i j v)) =
      (fun i j => digitPolynomial k (d i j)) := by
    funext i j
    simp only [Finset.sum_apply, digitPolynomial]
  rw [hrows] at h
  change determinantPolynomial k d = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro v hv
  exact det_monomial_rows v (fun i j => d i j (v i))

lemma coeff_determinantPolynomial_eq_sum (k u : ℕ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    (determinantPolynomial k d).coeff u =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range k),
        if v 0 + v 1 + v 2 = u then Matrix.det (Matrix.of (fun i j => d i j (v i))) else 0 := by
  rw [determinantPolynomial_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]

lemma coeff_det_sum_monomial {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (pos : Fin 3 → α → ℕ) (d : Fin 3 → Fin 3 → α → R) (u : ℕ) :
    (Matrix.det (Matrix.of (fun i j => ∑ a ∈ s, monomial (pos i a) (d i j a)))).coeff u =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => s),
        if pos 0 (v 0) + pos 1 (v 1) + pos 2 (v 2) = u
        then Matrix.det (Matrix.of (fun i j => d i j (v i))) else 0 := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin 3) (R := R[X])).toMultilinearMap.map_sum_finset
    (fun i a j => monomial (pos i a) (d i j a)) (fun _ => s)
  change Matrix.det (Matrix.of (fun i => ∑ a ∈ s, fun j => monomial (pos i a) (d i j a))) = _ at h
  have hrows : (fun i => ∑ a ∈ s, fun j => monomial (pos i a) (d i j a)) =
      (fun i j => ∑ a ∈ s, monomial (pos i a) (d i j a)) := by
    funext i j
    simp only [Finset.sum_apply]
  rw [hrows] at h
  rw [h, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro v hv
  change (Matrix.det (Matrix.of (fun i j => monomial (pos i (v i)) (d i j (v i))))).coeff u = _
  have hdet := det_monomial_rows (fun i => pos i (v i))
    (Matrix.of (fun i j => d i j (v i)))
  simp only [Matrix.of_apply] at hdet
  rw [hdet]
  simp only [Polynomial.coeff_monomial_apply]

end
end Problem355.DigitCoefficients

end OAI
end

section -- MOD GCDPAIRCOUNT
namespace OAI

namespace Problem355.GcdPairCount

open Finset

lemma sum_dvd_indicator (M d c : ℕ) :
    (∑ s ∈ Ioc 0 M, if d ∣ s then c else 0) = (M / d) * c := by
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]

lemma common_divisor_square_sum (M d : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
      if d ∣ s ∧ d ∣ t then d ^ 2 else 0) = (d * (M / d)) ^ 2 := by
  simp_rw [ite_and]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [sum_dvd_indicator]
  ring

theorem sum_gcd_sq_le_cube (M : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2) ≤ M ^ 3 := by
  have hpoint (s : ℕ) (hs : s ∈ Ioc 0 M) (t : ℕ) (ht : t ∈ Ioc 0 M) :
      (Nat.gcd s t) ^ 2 ≤ ∑ d ∈ Ioc 0 M,
        if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
    have hs' := Finset.mem_Ioc.mp hs
    have hg : Nat.gcd s t ∈ Ioc 0 M := by
      exact Finset.mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left t hs'.1,
        (Nat.gcd_le_left t hs'.1).trans hs'.2⟩
    have h := Finset.single_le_sum
      (f := fun d => if d ∣ s ∧ d ∣ t then d ^ 2 else 0)
      (fun _ _ => Nat.zero_le _) hg
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using h
  calc
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2)
        ≤ ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M,
            if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hpoint s hs t ht
    _ = ∑ s ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, (d * (M / d)) ^ 2 := by
      exact Finset.sum_congr rfl fun d hd => common_divisor_square_sum M d
    _ ≤ ∑ d ∈ Ioc 0 M, M ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.mul_div_le M d) 2
    _ = M ^ 3 := by simp [pow_succ, Nat.mul_comm]

end Problem355.GcdPairCount

end OAI
end

section -- MOD INDEPENDENTTUPLECARD
namespace OAI

open scoped BigOperators

namespace Problem355.IndependentTupleCard

variable (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]

theorem affineIndependent_fin_iff {n : ℕ} (p : Fin (n+1) → V) :
    AffineIndependent K p ↔
      LinearIndependent K (fun i : Fin n => p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub K p 0]
  simpa [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_zero] using
    (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n+1)))
      (f := fun i : {x : Fin (n+1) // x ≠ 0} => p i -ᵥ p 0)).symm

def affineTupleEquiv (n : ℕ) :
    {p : Fin (n+1) → V // AffineIndependent K p} ≃
      V × {v : Fin n → V // LinearIndependent K v} where
  toFun p := (p.val 0, ⟨fun i => p.val i.succ - p.val 0,
    (affineIndependent_fin_iff K V p.val).mp p.property⟩)
  invFun xv := ⟨Fin.cons xv.1 (fun i => xv.2.val i + xv.1), by
    apply (affineIndependent_fin_iff K V _).mpr
    simpa using xv.2.property⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv xv := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      simp

variable [Fintype K] [Finite V]

theorem card_affineIndependent {n : ℕ} (hn : n ≤ Module.finrank K V) :
    Nat.card {p : Fin (n+1) → V // AffineIndependent K p} =
      Nat.card V * ∏ i : Fin n,
        (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ i.val) := by
  rw [Nat.card_congr (affineTupleEquiv K V n), Nat.card_prod, card_linearIndependent hn]

theorem card_independent_pairs :
    Nat.card {p : Fin 2 → (Fin 3 → K) // LinearIndependent K p} =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) := by
  have hn : 2 ≤ Module.finrank K (Fin 3 → K) := by simp
  rw [card_linearIndependent hn]
  simp [Fin.prod_univ_two]

theorem card_affineIndependent_triples :
    Nat.card {p : Fin 3 → (Fin 3 → K) // AffineIndependent K p} =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) *
        (Fintype.card K ^ 3 - Fintype.card K) := by
  have hn : 2 ≤ Module.finrank K (Fin 3 → K) := by simp
  rw [card_affineIndependent K (Fin 3 → K) hn]
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_two, mul_assoc]

end Problem355.IndependentTupleCard

end OAI
end

section -- MOD LATTICESPLIT
namespace OAI

namespace Problem355.LatticeSplit
open Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def kernelProdEquiv (f : M →ₗ[R] R) (u : M) (hu : f u = 1) :
    M ≃ₗ[R] (LinearMap.ker f) × R where
  toFun x := (⟨x - f x • u, by simp [LinearMap.mem_ker, hu]⟩, f x)
  invFun p := (p.1 : M) + p.2 • u
  left_inv x := sub_add_cancel x (f x • u)
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, t⟩
    have hw' : f w = 0 := hw
    ext <;> simp [hw', hu]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - f (x + y) • u = (x - f x • u) + (y - f y • u)
      simp only [map_add, add_smul]
      abel
    · exact f.map_add x y
  map_smul' a x := by
    ext <;> simp [smul_sub, smul_smul]

@[simp] theorem kernelProdEquiv_snd (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (x : M) : (kernelProdEquiv f u hu x).2 = f x := rfl

@[simp] theorem kernelProdEquiv_fst_coe (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (x : M) : ((kernelProdEquiv f u hu x).1 : M) = x - f x • u := rfl

@[simp] theorem kernelProdEquiv_symm_apply (f : M →ₗ[R] R) (u : M)
    (hu : f u = 1) (p : LinearMap.ker f × R) :
    (kernelProdEquiv f u hu).symm p = (p.1 : M) + p.2 • u := rfl

theorem existsUnique_kernel_component (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (x : M) : ∃! w : LinearMap.ker f, x = (w : M) + f x • u := by
  refine ⟨(kernelProdEquiv f u hu x).1, ?_, ?_⟩
  · simp
  · intro w hw
    apply Subtype.ext
    change (w : M) = x - f x • u
    exact eq_sub_iff_add_eq.mpr hw.symm

noncomputable def extendKernelBasis {ι : Type*} (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (b : Basis ι R (LinearMap.ker f)) : Basis (ι ⊕ Unit) R M :=
  (b.prod (Basis.singleton Unit R)).map (kernelProdEquiv f u hu).symm

@[simp] theorem extendKernelBasis_inl {ι : Type*} (f : M →ₗ[R] R)
    (u : M) (hu : f u = 1) (b : Basis ι R (LinearMap.ker f)) (i : ι) :
    extendKernelBasis f u hu b (Sum.inl i) = (b i : M) := by
  simp [extendKernelBasis]

@[simp] theorem extendKernelBasis_inr {ι : Type*} (f : M →ₗ[R] R)
    (u : M) (hu : f u = 1) (b : Basis ι R (LinearMap.ker f)) (i : Unit) :
    extendKernelBasis f u hu b (Sum.inr i) = u := by
  simp [extendKernelBasis]

@[simp] theorem extendKernelBasis_repr_inr {ι : Type*} (f : M →ₗ[R] R)
    (u : M) (hu : f u = 1) (b : Basis ι R (LinearMap.ker f))
    (x : M) (i : Unit) :
    (extendKernelBasis f u hu b).repr x (Sum.inr i) = f x := by
  simp [extendKernelBasis]

def restrictedKernelEquiv (L : Submodule R M) (f : M →ₗ[R] R) :
    LinearMap.ker (f.comp L.subtype) ≃ₗ[R] ↥(L ⊓ LinearMap.ker f) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictedKernelEquiv_apply_coe
    (L : Submodule R M) (f : M →ₗ[R] R)
    (x : LinearMap.ker (f.comp L.subtype)) :
    (restrictedKernelEquiv L f x : M) = x.1 := rfl

variable {A : Type*} [AddCommGroup A]

def divideIntFunctional (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hdiv : ∀ x, g ∣ f x) :
    A →ₗ[ℤ] ℤ where
  toFun x := f x / g
  map_add' x y := by
    simp only [map_add]
    exact Int.add_ediv_of_dvd_left (hdiv x)
  map_smul' a x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact Int.mul_ediv_assoc a (hdiv x)

@[simp] theorem divideIntFunctional_apply (f : A →ₗ[ℤ] ℤ) (g : ℤ)
    (hdiv : ∀ x, g ∣ f x) (x : A) :
    divideIntFunctional f g hdiv x = f x / g := rfl

theorem ker_divideIntFunctional (f : A →ₗ[ℤ] ℤ) (g : ℤ)
    (hdiv : ∀ x, g ∣ f x) :
    LinearMap.ker (divideIntFunctional f g hdiv) = LinearMap.ker f := by
  ext x
  simp only [LinearMap.mem_ker, divideIntFunctional_apply]
  constructor
  · intro hx
    have h := Int.ediv_mul_cancel (hdiv x)
    rw [hx, zero_mul] at h
    exact h.symm
  · intro hx
    simp [hx]

def integerKernelProdEquiv (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0)
    (hdiv : ∀ x, g ∣ f x) (u : A) (hu : f u = g) :
    A ≃ₗ[ℤ] (LinearMap.ker f) × ℤ where
  toFun x := (⟨x - (f x / g) • u, by
    simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hu]
    exact sub_eq_zero.mpr (Int.ediv_mul_cancel (hdiv x)).symm⟩, f x / g)
  invFun p := (p.1 : A) + p.2 • u
  left_inv x := sub_add_cancel x ((f x / g) • u)
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, t⟩
    have hw' : f w = 0 := hw
    have ht : f (w + t • u) / g = t := by
      simp only [map_add, map_smul, hw', hu, smul_eq_mul, zero_add]
      rw [mul_comm, Int.mul_ediv_cancel_left _ hg]
    apply Prod.ext
    · apply Subtype.ext
      change w + t • u - (f (w + t • u) / g) • u = w
      rw [ht]
      abel
    · exact ht
  map_add' x y := by
    have h := (divideIntFunctional f g hdiv).map_add x y
    change (f (x + y) / g) = (f x / g) + (f y / g) at h
    apply Prod.ext
    · apply Subtype.ext
      change x + y - (f (x + y) / g) • u =
        (x - (f x / g) • u) + (y - (f y / g) • u)
      rw [h, add_smul]
      abel
    · exact h
  map_smul' a x := by
    have h := (divideIntFunctional f g hdiv).map_smul a x
    change (f (a • x) / g) = a * (f x / g) at h
    apply Prod.ext
    · apply Subtype.ext
      change a • x - (f (a • x) / g) • u = a • (x - (f x / g) • u)
      rw [h, smul_sub, smul_smul]
    · exact h

@[simp] theorem integerKernelProdEquiv_snd
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (x : A) :
    (integerKernelProdEquiv f g hg hdiv u hu x).2 = f x / g := rfl

@[simp] theorem integerKernelProdEquiv_fst_coe
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (x : A) :
    ((integerKernelProdEquiv f g hg hdiv u hu x).1 : A) = x - (f x / g) • u := rfl

@[simp] theorem integerKernelProdEquiv_symm_apply
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (p : LinearMap.ker f × ℤ) :
    (integerKernelProdEquiv f g hg hdiv u hu).symm p = (p.1 : A) + p.2 • u := rfl

noncomputable def extendIntegerKernelBasis {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f)) :
    Basis (ι ⊕ Unit) ℤ A :=
  (b.prod (Basis.singleton Unit ℤ)).map (integerKernelProdEquiv f g hg hdiv u hu).symm

@[simp] theorem extendIntegerKernelBasis_inl {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f)) (i : ι) :
    extendIntegerKernelBasis f g hg hdiv u hu b (Sum.inl i) = (b i : A) := by
  simp [extendIntegerKernelBasis]

@[simp] theorem extendIntegerKernelBasis_inr {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f)) (i : Unit) :
    extendIntegerKernelBasis f g hg hdiv u hu b (Sum.inr i) = u := by
  simp [extendIntegerKernelBasis]

@[simp] theorem extendIntegerKernelBasis_repr_inr {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f))
    (x : A) (i : Unit) :
    (extendIntegerKernelBasis f g hg hdiv u hu b).repr x (Sum.inr i) = f x / g := by
  simp [extendIntegerKernelBasis]

theorem exists_positive_image_generator (f : A →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ (∀ x, g ∣ f x) ∧ ∃ u : A, f u = g := by
  let g := Submodule.IsPrincipal.generator (LinearMap.range f)
  have hdiv : ∀ x, g ∣ f x := fun x =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd (LinearMap.range f)).mp ⟨x, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, f u = g := Submodule.IsPrincipal.generator_mem (LinearMap.range f)
  have hg : g ≠ 0 := by
    intro hg
    apply hf
    ext x
    have h := hdiv x
    simpa [hg] using h
  by_cases hpos : 0 < g
  · exact ⟨g, hpos, hdiv, u, hu⟩
  · refine ⟨-g, by omega, ?_, -u, ?_⟩
    · intro x
      simpa only [neg_dvd] using hdiv x
    · simp [hu]

theorem finrank_kernel_add_one [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) :
    Module.finrank ℤ (LinearMap.ker f) + 1 = Module.finrank ℤ A := by
  have h := (integerKernelProdEquiv f g hg hdiv u hu).finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_self] using h.symm

noncomputable def integerKernelBasisFin [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (n : ℕ) (hdim : Module.finrank ℤ A = n + 1) :
    Basis (Fin n) ℤ (LinearMap.ker f) := by
  apply Module.finBasisOfFinrankEq
  have h := finrank_kernel_add_one f g hg hdiv u hu
  omega

theorem finrank_kernel_add_one_of_ne_zero [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    Module.finrank ℤ (LinearMap.ker f) + 1 = Module.finrank ℤ A := by
  obtain ⟨g, hg, hdiv, u, hu⟩ := exists_positive_image_generator f hf
  exact finrank_kernel_add_one f g (ne_of_gt hg) hdiv u hu

theorem exists_plane_kernel_basis (f : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    Nonempty (Basis (Fin 2) ℤ (LinearMap.ker f)) := by
  obtain ⟨g, hg, hdiv, u, hu⟩ := exists_positive_image_generator f hf
  exact ⟨integerKernelBasisFin f g (ne_of_gt hg) hdiv u hu 2 (by simp)⟩

theorem finrank_eq_of_scalar_containment [Module.Free ℤ A] [Module.Finite ℤ A]
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L) :
    Module.finrank ℤ L = Module.finrank ℤ A := by
  let j : A →ₗ[ℤ] L := (LinearMap.lsmul ℤ A E).codRestrict L hEL
  have hj : Function.Injective j := by
    intro x y h
    apply LinearMap.lsmul_injective hE
    exact congrArg Subtype.val h
  exact le_antisymm L.finrank_le (LinearMap.finrank_le_finrank_of_injective hj)

theorem index_ne_zero_of_scalar_containment [Module.Free ℤ A] [Module.Finite ℤ A]
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L) :
    L.toAddSubgroup.index ≠ 0 := by
  let := L.finiteQuotientOfFreeOfRankEq (finrank_eq_of_scalar_containment L E hE hEL)
  change Nat.card (A ⧸ L) ≠ 0
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

theorem exists_restricted_image_generator
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L)
    (f : A →ₗ[ℤ] ℤ) (z : A) (hz : f z = 1) :
    ∃ g : ℤ, 0 < g ∧ g ∣ E ∧ (∀ v : L, g ∣ f v) ∧ ∃ u : L, f u = g := by
  let fr : L →ₗ[ℤ] ℤ := f.comp L.subtype
  let w : L := ⟨E • z, hEL z⟩
  have hw : fr w = E := by
    change f (E • z) = E
    simp [hz]
  have hf : fr ≠ 0 := by
    intro h
    apply hE
    simpa only [hw, LinearMap.zero_apply] using LinearMap.congr_fun h w
  obtain ⟨g, hg, hdiv, u, hu⟩ := exists_positive_image_generator fr hf
  refine ⟨g, hg, ?_, hdiv, u, hu⟩
  simpa only [hw] using hdiv w

theorem exists_restricted_kernel_basis [Module.Free ℤ A] [Module.Finite ℤ A]
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L)
    (f : A →ₗ[ℤ] ℤ) (z : A) (hz : f z = 1)
    (n : ℕ) (hdim : Module.finrank ℤ A = n + 1) :
    Nonempty (Basis (Fin n) ℤ (LinearMap.ker (f.comp L.subtype))) := by
  obtain ⟨g, hg, _, hdiv, u, hu⟩ := exists_restricted_image_generator L E hE hEL f z hz
  exact ⟨integerKernelBasisFin (f.comp L.subtype) g (ne_of_gt hg) hdiv u hu n
    ((finrank_eq_of_scalar_containment L E hE hEL).trans hdim)⟩

end Problem355.LatticeSplit

end OAI
end

section -- MOD PIVOTASSEMBLY
namespace OAI

namespace Problem355.PivotAssembly

open Matrix

variable {R : Type*} [CommRing R]

theorem exists_unit_pivot_reduction
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∃ a b c d : R, P * C * Q = !![1, 0, 0; 0, a, b; 0, c, d] := by
  obtain ⟨u, hu⟩ := h
  let v : R := ↑u⁻¹
  have huv : C 0 0 * v = 1 := by simp [v, ← hu]
  have hvu : v * C 0 0 = 1 := by simp [v, ← hu]
  have hvux (x : R) : v * (C 0 0 * x) = x := by rw [← mul_assoc, hvu, one_mul]
  let P : Matrix (Fin 3) (Fin 3) R :=
    !![v, 0, 0; -(C 1 0 * v), 1, 0; -(C 2 0 * v), 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) R :=
    !![1, -(v * C 0 1), -(v * C 0 2); 0, 1, 0; 0, 0, 1]
  refine ⟨P, Q, ?_, ?_,
    C 1 1 - C 1 0 * v * C 0 1,
    C 1 2 - C 1 0 * v * C 0 2,
    C 2 1 - C 2 0 * v * C 0 1,
    C 2 2 - C 2 0 * v * C 0 2, ?_⟩
  · simp [P, v, Matrix.det_fin_three]
  · simp [Q, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, add_mul,
        mul_assoc, hvu] <;> ring_nf <;>
      simp [pow_two, mul_assoc, hvux] <;> ring

def embedTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1]

theorem embedTwo_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (A * B) = embedTwo A * embedTwo B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedTwo, Matrix.mul_apply, Fin.sum_univ_succ]

theorem det_embedTwo (A : Matrix (Fin 2) (Fin 2) R) :
    (embedTwo A).det = A.det := by
  simp [embedTwo, Matrix.det_fin_three, Matrix.det_fin_two]

theorem embedTwo_diagonal (a b : R) :
    embedTwo (Matrix.diagonal ![a, b]) = Matrix.diagonal ![1, a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedTwo, Matrix.diagonal]

theorem exists_diagonal_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
        rel a b ∧ P * C * Q = Matrix.diagonal ![1, a, b] := by
  obtain ⟨P, Q, hP, hQ, a, b, c, d, hblock⟩ := exists_unit_pivot_reduction C h
  let A : Matrix (Fin 2) (Fin 2) R := !![a, b; c, d]
  obtain ⟨P', Q', hP', hQ', x, y, hxy, heq⟩ := hdiag A
  refine ⟨embedTwo P' * P, Q * embedTwo Q', ?_, ?_, x, y, hxy, ?_⟩
  · rw [Matrix.det_mul, det_embedTwo]
    exact hP'.mul hP
  · rw [Matrix.det_mul, det_embedTwo]
    exact hQ.mul hQ'
  · calc
      (embedTwo P' * P) * C * (Q * embedTwo Q') =
          embedTwo P' * (P * C * Q) * embedTwo Q' := by noncomm_ring
      _ = embedTwo P' * embedTwo A * embedTwo Q' := by rw [hblock]; rfl
      _ = embedTwo (P' * A * Q') := by rw [embedTwo_mul, embedTwo_mul]
      _ = Matrix.diagonal ![1, x, y] := by rw [heq, embedTwo_diagonal]

theorem factorization_of_reduction {n : Type*} [Fintype n] [DecidableEq n]
    (C D P Q : Matrix n n R) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : P * C * Q = D) :
    ∃ U V : Matrix.GeneralLinearGroup n R,
      C = (U : Matrix n n R) * D * (V : Matrix n n R) := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  obtain ⟨v, rfl⟩ := (Matrix.isUnit_iff_isUnit_det Q).2 hQ
  refine ⟨u⁻¹, v⁻¹, ?_⟩
  rw [← h]
  calc
    C = ((↑u⁻¹ : Matrix n n R) * ↑u) * C * (↑v * ↑v⁻¹) := by simp
    _ = ↑u⁻¹ * (↑u * C * ↑v) * ↑v⁻¹ := by noncomm_ring

theorem exists_factorization_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  obtain ⟨P, Q, hP, hQ, a, b, hab, heq⟩ :=
    exists_diagonal_of_two_by_two rel hdiag C h
  obtain ⟨U, V, hUV⟩ := factorization_of_reduction C _ P Q hP hQ heq
  exact ⟨U, V, a, b, hab, hUV⟩

theorem exists_factorization_of_two_by_two_units (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) R, ∃ a b : R,
        rel a b ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
          Matrix.diagonal ![a, b] * (Q : Matrix (Fin 2) (Fin 2) R))
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  apply exists_factorization_of_two_by_two rel ?_ C h
  intro A
  obtain ⟨P, Q, a, b, hab, heq⟩ := hdiag A
  refine ⟨↑P⁻¹, ↑Q⁻¹, Matrix.isUnits_det_units P⁻¹,
    Matrix.isUnits_det_units Q⁻¹, a, b, hab, ?_⟩
  rw [heq]
  simp [← Matrix.mul_assoc]

end Problem355.PivotAssembly

end OAI
end

section -- MOD PLANELINES
namespace OAI

noncomputable section

namespace Problem355.PlaneLines

open scoped LinearAlgebra.Projectivization

variable {K V A : Type*} [Field K] [Finite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup A]

omit [FiniteDimensional K V] in

theorem card_lines (hV : Module.finrank K V = 2) :
    Nat.card (ℙ K V) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K V hV

theorem line_index (hV : Module.finrank K V = 2) (p : ℙ K V) :
    p.submodule.toAddSubgroup.index = Nat.card K := by
  have hp : Nat.card p.submodule = Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := K), p.finrank_submodule, pow_one]
  have hcardV : Nat.card V = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hV]
  have hindex := p.submodule.toAddSubgroup.card_mul_index
  change Nat.card p.submodule * p.submodule.toAddSubgroup.index = Nat.card V at hindex
  rw [hp, hcardV, pow_two] at hindex
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hindex

theorem line_preimage_index (hV : Module.finrank K V = 2)
    (f : A →+ V) (hf : Function.Surjective f) (p : ℙ K V) :
    (p.submodule.toAddSubgroup.comap f).index = Nat.card K := by
  rw [AddSubgroup.index_comap_of_surjective _ hf]
  exact line_index hV p

omit [Finite K] in

theorem exists_line_containing (hV : Module.finrank K V = 2)
    (W : Submodule K V) (hW : Module.finrank K W ≤ 1) :
    ∃ p : ℙ K V, W ≤ p.submodule := by
  by_cases hzero : Module.finrank K W = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
    obtain ⟨p⟩ : Nonempty (ℙ K V) := inferInstance
    exact ⟨p, by rw [Submodule.finrank_eq_zero.mp hzero]; exact bot_le⟩
  · have hone : Module.finrank K W = 1 := by omega
    exact ⟨Projectivization.mk'' W hone, by simp⟩

omit [Finite K] in

theorem exists_line_containing_rows {κ : Type*} (hV : Module.finrank K V = 2)
    (rows : κ → V)
    (hrows : Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1) :
    ∃ p : ℙ K V, ∀ i, rows i ∈ p.submodule := by
  obtain ⟨p, hp⟩ := exists_line_containing hV (Submodule.span K (Set.range rows)) hrows
  exact ⟨p, fun i => hp (Submodule.subset_span (Set.mem_range_self i))⟩

def normalMap (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K := dotProductBilin K K x

omit [Finite K] in

theorem normalMap_surjective (x : Fin 3 → K) (hx : x ≠ 0) :
    Function.Surjective (normalMap x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  intro a
  refine ⟨Pi.single i (a / x i), ?_⟩
  change dotProduct x (Pi.single i (a / x i)) = a
  rw [dotProduct_single]
  field_simp

omit [Finite K] in

theorem normal_plane_finrank (x : Fin 3 → K) (hx : x ≠ 0) :
    Module.finrank K (normalMap x).ker = 2 := by
  have h := (normalMap x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (normalMap_surjective x hx),
    finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  norm_num at h
  omega

theorem card_normal_plane_lines (x : Fin 3 → K) (hx : x ≠ 0) :
    Nat.card (ℙ K (normalMap x).ker) = Nat.card K + 1 :=
  card_lines (normal_plane_finrank x hx)

def lineRows {κ : Type*} (s : Finset (κ → V)) (p : ℙ K V) : Finset (κ → V) := by
  classical
  exact s.filter fun rows => ∀ i, rows i ∈ p.submodule

theorem card_rows_le_lines_mul [Finite V] {κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset (κ → V)) (B : ℕ)
    (hrows : ∀ rows ∈ s,
      Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1)
    (hcount : ∀ p : ℙ K V,
      (lineRows s p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let parts : ℙ K V → Finset (κ → V) :=
    fun p => lineRows s p
  have hcover : s ⊆ Finset.univ.biUnion parts := by
    intro rows hrow
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV rows (hrows rows hrow)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      change rows ∈ lineRows s p
      simp only [lineRows, Finset.mem_filter]
      exact ⟨hrow, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion parts).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ parts B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

def lineFiber {α κ : Type*} (s : Finset α) (rows : α → κ → V)
    (p : ℙ K V) : Finset α := by
  classical
  exact s.filter fun a => ∀ i, rows a i ∈ p.submodule

theorem card_family_le_lines_mul [Finite V] {α κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset α) (rows : α → κ → V) (B : ℕ)
    (hrank : ∀ a ∈ s,
      Module.finrank K (Submodule.span K (Set.range (rows a))) ≤ 1)
    (hcount : ∀ p : ℙ K V, (lineFiber (K := K) s rows p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  have hcover : s ⊆ Finset.univ.biUnion (lineFiber (K := K) s rows) := by
    intro a ha
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV (rows a) (hrank a ha)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      simp only [lineFiber, Finset.mem_filter]
      exact ⟨ha, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion (lineFiber (K := K) s rows)).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ _ B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

end Problem355.PlaneLines

end

end OAI
end

section -- MOD POLYNOMIALCOEFFICIENTS
namespace OAI

noncomputable section

namespace Problem355.PolynomialCoefficients

open MvPolynomial

variable {σ R : Type*}

def combine (a b c : σ →₀ ℕ) : (Fin 3 × σ) →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm ![a, b, c]).uncurry

@[simp] lemma combine_apply_zero (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (0, i) = a i := rfl

@[simp] lemma combine_apply_one (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (1, i) = b i := rfl

@[simp] lemma combine_apply_two (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (2, i) = c i := rfl

lemma combine_injective : Function.Injective
    (fun t : (σ →₀ ℕ) × (σ →₀ ℕ) × (σ →₀ ℕ) => combine t.1 t.2.1 t.2.2) := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have ha : a = a' := by
    ext i
    exact congrArg (fun d => d (0, i)) h
  have hb : b = b' := by
    ext i
    exact congrArg (fun d => d (1, i)) h
  have hc : c = c' := by
    ext i
    exact congrArg (fun d => d (2, i)) h
  simp only [Prod.mk.injEq]
  exact ⟨ha, hb, hc⟩

def groupSwap (i j : Fin 3) : Equiv.Perm (Fin 3 × σ) :=
  Equiv.prodCongr (Equiv.swap i j) (Equiv.refl σ)

@[simp] lemma combine_map_swap01 (a b c : σ →₀ ℕ) :
    (combine a b c).mapDomain (groupSwap (σ := σ) 0 1) = combine b a c := by
  ext ⟨i, s⟩
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp [groupSwap, combine, Finsupp.uncurry_apply, Equiv.swap_apply_def]

@[simp] lemma combine_map_swap12 (a b c : σ →₀ ℕ) :
    (combine a b c).mapDomain (groupSwap (σ := σ) 1 2) = combine a c b := by
  ext ⟨i, s⟩
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp [groupSwap, combine, Finsupp.uncurry_apply, Equiv.swap_apply_def]

lemma combine_curry (d : (Fin 3 × σ) →₀ ℕ) :
    combine (d.curry 0) (d.curry 1) (d.curry 2) = d := by
  ext ⟨i, s⟩
  fin_cases i <;> rfl

lemma combine_index_injective {ι : Type*} (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) : Function.Injective
      (fun t : ι × ι × ι => combine (e t.1) (e t.2.1) (e t.2.2)) := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h' : (e a, e b, e c) = (e a', e b', e c') :=
    @combine_injective σ (e a, e b, e c) (e a', e b', e c') h
  simp only [Prod.mk.injEq] at h' ⊢
  exact ⟨he h'.1, he h'.2.1, he h'.2.2⟩

lemma curry_degree_eq_weight [Fintype σ] (d : (Fin 3 × σ) →₀ ℕ) (j : Fin 3) :
    (d.curry j).degree =
      Finsupp.weight (fun v : Fin 3 × σ => if v.1 = j then (1 : ℕ) else 0) d := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by intro i; simp), Fintype.sum_prod_type]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

section Expansion

variable [CommSemiring R]

lemma expansion_of_support {ι : Type*} [Fintype ι]
    (P : MvPolynomial σ R) (e : ι → σ →₀ ℕ) (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, d ∈ Set.range e) :
    P = ∑ i, monomial (e i) (P.coeff (e i)) := by
  classical
  calc
    P = ∑ d ∈ P.support, monomial d (P.coeff d) := P.as_sum
    _ = ∑ d ∈ Finset.univ.image e, monomial d (P.coeff d) := by
      apply Finset.sum_subset
      · intro d hd
        obtain ⟨i, rfl⟩ := hP d hd
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · intro d _ hd
        simp [MvPolynomial.notMem_support_iff.mp hd]
    _ = _ := Finset.sum_image (fun i _ j _ hij => he hij)

lemma three_group_expansion {ι : Type*} [Fintype ι]
    (P : MvPolynomial (Fin 3 × σ) R) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, ∀ j : Fin 3, d.curry j ∈ Set.range e) :
    P = ∑ a, ∑ b, ∑ c,
      monomial (combine (e a) (e b) (e c))
        (P.coeff (combine (e a) (e b) (e c))) := by
  classical
  have hsupport : ∀ d ∈ P.support, d ∈ Set.range
      (fun t : ι × ι × ι => combine (e t.1) (e t.2.1) (e t.2.2)) := by
    intro d hd
    obtain ⟨a, ha⟩ := hP d hd 0
    obtain ⟨b, hb⟩ := hP d hd 1
    obtain ⟨c, hc⟩ := hP d hd 2
    refine ⟨(a, b, c), ?_⟩
    simp only [ha, hb, hc]
    exact combine_curry d
  simpa only [Fintype.sum_prod_type] using
    expansion_of_support P _ (combine_index_injective e he) hsupport

lemma three_group_expansion_of_degree {ι : Type*} [Fintype ι] (d : ℕ)
    (P : MvPolynomial (Fin 3 × σ) R)
    (e : ι ≃ {a : σ →₀ ℕ // a.degree = d})
    (hP : ∀ a ∈ P.support, ∀ j : Fin 3, (a.curry j).degree = d) :
    P = ∑ a, ∑ b, ∑ c,
      monomial (combine (e a).val (e b).val (e c).val)
        (P.coeff (combine (e a).val (e b).val (e c).val)) := by
  apply three_group_expansion P (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)
  intro a ha j
  obtain ⟨i, hi⟩ := e.surjective ⟨a.curry j, hP a ha j⟩
  exact ⟨i, congrArg Subtype.val hi⟩

def inGroup (j : Fin 3) (a : σ →₀ ℕ) : (Fin 3 × σ) →₀ ℕ :=
  a.mapDomain (fun s => (j, s))

@[simp] lemma inGroup_apply_same (j : Fin 3) (a : σ →₀ ℕ) (s : σ) :
    inGroup j a (j, s) = a s :=
  Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.mk.inj h).2) _ _

lemma inGroup_apply_ne (i j : Fin 3) (hij : i ≠ j) (a : σ →₀ ℕ) (s : σ) :
    inGroup i a (j, s) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨t, ht⟩
  exact hij (Prod.mk.inj ht).1

lemma combine_eq_add (a b c : σ →₀ ℕ) :
    combine a b c = inGroup 0 a + inGroup 1 b + inGroup 2 c := by
  ext ⟨i, s⟩
  fin_cases i <;>
    simp [inGroup_apply_ne, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

def groupMonomial (j : Fin 3) (a : σ →₀ ℕ) : MvPolynomial (Fin 3 × σ) R :=
  rename (fun s => (j, s)) (monomial a 1)

lemma groupMonomial_eq (j : Fin 3) (a : σ →₀ ℕ) :
    groupMonomial (R := R) j a = monomial (inGroup j a) 1 := by
  rw [groupMonomial, rename_monomial, inGroup]

lemma monomial_combine (a b c : σ →₀ ℕ) (r : R) :
    monomial (combine a b c) r =
      C r * groupMonomial 0 a * groupMonomial 1 b * groupMonomial 2 c := by
  rw [combine_eq_add]
  simp only [groupMonomial_eq, C_mul_monomial, monomial_mul_monomial, mul_one]

lemma eval_monomial_combine (a b c : σ →₀ ℕ) (r : R)
    (x : Fin 3 × σ → R) :
    eval x (monomial (combine a b c) r) =
      r * eval (fun s => x (0, s)) (monomial a 1) *
        eval (fun s => x (1, s)) (monomial b 1) *
        eval (fun s => x (2, s)) (monomial c 1) := by
  rw [monomial_combine]
  simp [groupMonomial, eval_rename, Function.comp_def]

lemma eval_three_group_expansion {ι : Type*} [Fintype ι]
    (P : MvPolynomial (Fin 3 × σ) R) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, ∀ j : Fin 3, d.curry j ∈ Set.range e)
    (x : Fin 3 × σ → R) :
    eval x P = ∑ a, ∑ b, ∑ c,
      P.coeff (combine (e a) (e b) (e c)) *
        eval (fun s => x (0, s)) (monomial (e a) 1) *
        eval (fun s => x (1, s)) (monomial (e b) 1) *
        eval (fun s => x (2, s)) (monomial (e c) 1) := by
  conv_lhs => rw [three_group_expansion P e he hP]
  simp only [map_sum, eval_monomial_combine]

end Expansion

variable [CommRing R]

lemma coeff_mapDomain_eq_neg (e : Equiv.Perm σ) (P : MvPolynomial σ R)
    (hP : rename e P = -P) (d : σ →₀ ℕ) :
    P.coeff (d.mapDomain e) = -P.coeff d := by
  have h := coeff_rename_mapDomain e e.injective P d
  rw [hP, coeff_neg] at h
  exact neg_eq_iff_eq_neg.mp h

def tensorCoeff (P : MvPolynomial (Fin 3 × σ) R) (a b c : σ →₀ ℕ) : R :=
  P.coeff (combine a b c)

lemma tensorCoeff_swap01 (P : MvPolynomial (Fin 3 × σ) R)
    (hP : rename (groupSwap (σ := σ) 0 1) P = -P) (a b c : σ →₀ ℕ) :
    tensorCoeff P b a c = -tensorCoeff P a b c := by
  simpa [tensorCoeff] using
    coeff_mapDomain_eq_neg (groupSwap 0 1) P hP (combine a b c)

lemma tensorCoeff_swap12 (P : MvPolynomial (Fin 3 × σ) R)
    (hP : rename (groupSwap (σ := σ) 1 2) P = -P) (a b c : σ →₀ ℕ) :
    tensorCoeff P a c b = -tensorCoeff P a b c := by
  simpa [tensorCoeff] using
    coeff_mapDomain_eq_neg (groupSwap 1 2) P hP (combine a b c)

end Problem355.PolynomialCoefficients

end

end OAI
end

section -- MOD PRIMEPOWERFACTORS
namespace OAI

namespace Problem355.PrimePowerFactors

theorem exists_pow_mul_unit {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x : ZMod (p ^ k)) :
    ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) := by
  obtain ⟨d, hd, v, hv, hx⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨u, rfl⟩ := hv
  exact ⟨e, he, u, by simpa [Nat.cast_pow, mul_comm] using hx⟩

theorem exists_least_power_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x i = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) ∧
      ∀ j, (p : ZMod (p ^ k)) ^ e ∣ x j := by
  classical
  choose e he u hu using fun i => exists_pow_mul_unit hp k (x i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨i, e i, he i, u i, hu i, ?_⟩
  intro j
  rw [hu j]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hmin j (Finset.mem_univ j))) _

theorem exists_dvd_all {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∀ j, x i ∣ x j := by
  obtain ⟨i, e, he, u, hu, hdiv⟩ := exists_least_power_factor hp k x
  refine ⟨i, fun j => ?_⟩
  rw [hu]
  obtain ⟨z, hz⟩ := hdiv j
  refine ⟨(↑(u⁻¹) : ZMod (p ^ k)) * z, ?_⟩
  simpa [mul_assoc] using hz

theorem pow_dvd_pow_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e) ↔ b ≤ e := by
  constructor
  · intro hd
    by_contra hbe
    have heb : e + 1 ≤ b := by omega
    have hek : e + 1 ≤ k := heb.trans hb
    let f : ZMod (p ^ k) →+* ZMod (p ^ (e + 1)) :=
      ZMod.castHom (pow_dvd_pow p hek) (ZMod (p ^ (e + 1)))
    have hzero : (p : ZMod (p ^ (e + 1))) ^ b = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p heb
    obtain ⟨z, hz⟩ := hd
    have hcast := congrArg f hz
    have hsmallzero : (p : ZMod (p ^ (e + 1))) ^ e = 0 := by
      simpa only [map_pow, map_natCast, map_mul, hzero, zero_mul] using hcast
    have hnat : p ^ (e + 1) ∣ p ^ e := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_pow] using hsmallzero
    have hbad := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnat
    omega
  · exact fun hbe => pow_dvd_pow _ hbe

theorem pow_dvd_pow_mul_unit_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) (u : (ZMod (p ^ k))ˣ) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e * ↑u) ↔ b ≤ e := by
  rw [← pow_dvd_pow_iff hp hb]
  constructor
  · intro hd
    simpa [mul_assoc] using dvd_mul_of_dvd_left hd (↑(u⁻¹) : ZMod (p ^ k))
  · exact fun hd => dvd_mul_of_dvd_left hd _

theorem exists_ordered_factors {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x y : ZMod (p ^ k)) (hxy : x ∣ y) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ u v : (ZMod (p ^ k))ˣ,
        x = (p : ZMod (p ^ k)) ^ b * ↑u ∧
        y = (p : ZMod (p ^ k)) ^ e * ↑v := by
  obtain ⟨b, hb, u, hx⟩ := exists_pow_mul_unit hp k x
  obtain ⟨e, he, v, hy⟩ := exists_pow_mul_unit hp k y
  refine ⟨b, e, ?_, he, u, v, hx, hy⟩
  apply (pow_dvd_pow_mul_unit_iff hp hb v).mp
  rw [← hy]
  apply dvd_trans ?_ hxy
  rw [hx]
  exact dvd_mul_right _ _

end Problem355.PrimePowerFactors

end OAI
end

section -- MOD PRIMITIVELINE
namespace OAI

noncomputable section

namespace Problem355.PrimitiveLine

theorem integral_scalar_of_bezout {ι : Type*} [Fintype ι]
    (x z w : ι → ℤ) (hx : (∑ i, x i * z i) = 1)
    (r : ℝ) (hw : ∀ i, (w i : ℝ) = r * (x i : ℝ)) :
    ∃ a : ℤ, (a : ℝ) = r ∧ ∀ i, w i = a * x i := by
  let a : ℤ := ∑ i, w i * z i
  have ha : (a : ℝ) = r := by
    dsimp [a]
    push_cast
    simp_rw [hw, mul_assoc]
    rw [← Finset.mul_sum]
    have hxR : (∑ i, (x i : ℝ) * (z i : ℝ)) = 1 := by exact_mod_cast hx
    rw [hxR, mul_one]
  refine ⟨a, ha, fun i => ?_⟩
  have hwi : (w i : ℝ) = ((a * x i : ℤ) : ℝ) := by
    push_cast
    rw [ha]
    exact hw i
  exact_mod_cast hwi

theorem card_integral_multiples_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) (R : ℝ) (hR : 0 ≤ R) (S : Finset E)
    (hline : ∀ p ∈ S, ∃ z : ℤ, p = (z : ℝ) • v)
    (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  classical
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let T : ℝ := R / ‖v‖
  let Q : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋
  have hT : 0 ≤ T := div_nonneg hR hvnorm.le
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simpa using hT)
  have hsubset : S ⊆ Q.image (fun z : ℤ => (z : ℝ) • v) := by
    intro p hp
    obtain ⟨z, hz⟩ := hline p hp
    have hzabs : |(z : ℝ)| ≤ T := by
      apply (le_div_iff₀ hvnorm).mpr
      simpa only [hz, norm_smul, Real.norm_eq_abs] using hball p hp
    have hzu : z ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hzabs)
    have hzl : -z ≤ ⌊T⌋ := Int.le_floor.mpr (by
      simpa only [Int.cast_neg] using (neg_le_abs (z : ℝ)).trans hzabs)
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, hz.symm⟩
    change z ∈ Finset.Icc (-⌊T⌋) ⌊T⌋
    simp only [Finset.mem_Icc]
    omega
  have hcard : S.card ≤ Q.card :=
    (Finset.card_le_card hsubset).trans Finset.card_image_le
  have hnat : 0 ≤ ⌊T⌋ + 1 - (-⌊T⌋) := by omega
  calc
    (S.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard
    _ = 2 * (⌊T⌋ : ℝ) + 1 := by
      dsimp [Q]
      rw [Int.card_Icc]
      have heq := Int.toNat_of_nonneg hnat
      have heqR : (((⌊T⌋ + 1 - (-⌊T⌋)).toNat : ℕ) : ℝ) =
          ((⌊T⌋ + 1 - (-⌊T⌋) : ℤ) : ℝ) := by exact_mod_cast heq
      rw [heqR]
      push_cast
      ring
    _ ≤ 1 + 2 * T := by linarith [Int.floor_le T]
    _ = 1 + 2 * R / ‖v‖ := by dsimp [T]; ring

theorem integer_multiple_of_shortest {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) {v w : E} (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (hwL : w ∈ L) (hline : ∃ r : ℝ, w = r • v) :
    ∃ z : ℤ, w = (z : ℝ) • v := by
  obtain ⟨r, hr⟩ := hline
  let u : E := (r - (⌊r⌋ : ℝ)) • v
  have humem : u ∈ L := by
    change (r - (⌊r⌋ : ℝ)) • v ∈ L
    rw [sub_smul, ← hr, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hwL (L.zsmul_mem hvL _)
  have hnonneg : 0 ≤ r - (⌊r⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le r)
  have hlt : r - (⌊r⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one r]
  have hunorm : ‖u‖ < ‖v‖ := by
    change ‖(r - (⌊r⌋ : ℝ)) • v‖ < ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    nlinarith [norm_pos_iff.mpr hv]
  have hu : u = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hshort u humem hne)) hunorm
  refine ⟨⌊r⌋, sub_eq_zero.mp ?_⟩
  calc
    w - (⌊r⌋ : ℝ) • v = u := by rw [hr, ← sub_smul]
    _ = 0 := hu

theorem card_lattice_line_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (v : E) (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (R : ℝ) (hR : 0 ≤ R) (S : Finset E)
    (hmem : ∀ p ∈ S, p ∈ L)
    (hline : ∀ p ∈ S, ∃ r : ℝ, p = r • v)
    (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  apply card_integral_multiples_le v hv R hR S _ hball
  intro p hp
  exact integer_multiple_of_shortest L hv hvL hshort (hmem p hp) (hline p hp)

theorem card_short_lattice_vectors_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (v : E) (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (lambda₂ : ℝ)
    (hsecond : ∀ p ∈ L, ‖p‖ < lambda₂ → ∃ r : ℝ, p = r • v)
    (R : ℝ) (hR : 0 ≤ R) (hRsecond : R < lambda₂) (S : Finset E)
    (hmem : ∀ p ∈ S, p ∈ L) (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  apply card_lattice_line_le L v hv hvL hshort R hR S hmem _ hball
  intro p hp
  exact hsecond p (hmem p hp) ((hball p hp).trans_lt hRsecond)

end Problem355.PrimitiveLine

end

end OAI
end

section -- MOD PRIMITIVENORMAL
namespace OAI

namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix

abbrev Vector := Fin 3 → ℤ

def coordGcd (v : Vector) : ℕ :=
  Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2)

def IsPrimitive (v : Vector) : Prop := coordGcd v = 1

lemma coordGcd_eq_zero_iff (v : Vector) : coordGcd v = 0 ↔ v = 0 := by
  rw [coordGcd, Int.gcd_eq_zero_iff]
  constructor
  · rintro ⟨h01, h2⟩
    have h01' : Int.gcd (v 0) (v 1) = 0 := by exact_mod_cast h01
    obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp h01'
    ext i
    fin_cases i <;> simp_all
  · intro h
    subst v
    simp

lemma coordGcd_dvd (v : Vector) (i : Fin 3) : (coordGcd v : ℤ) ∣ v i := by
  have h01 := Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  have h2 := Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  fin_cases i
  · exact dvd_trans h01 (Int.gcd_dvd_left _ _)
  · exact dvd_trans h01 (Int.gcd_dvd_right _ _)
  · exact h2

lemma exists_dot_eq_coordGcd (v : Vector) :
    ∃ z : Vector, v ⬝ᵥ z = (coordGcd v : ℤ) := by
  let d : ℤ := Int.gcd (v 0) (v 1)
  refine ⟨![Int.gcdA (v 0) (v 1) * Int.gcdA d (v 2),
    Int.gcdB (v 0) (v 1) * Int.gcdA d (v 2), Int.gcdB d (v 2)], ?_⟩
  have h01 := Int.gcd_eq_gcd_ab (v 0) (v 1)
  have h2 := Int.gcd_eq_gcd_ab d (v 2)
  simp only [vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  change _ = (Int.gcd d (v 2) : ℤ)
  rw [h2]
  change _ = (Int.gcd (v 0) (v 1) : ℤ) * _ + _
  rw [h01]
  ring

lemma isPrimitive_iff_exists_dot_eq_one (v : Vector) :
    IsPrimitive v ↔ ∃ z : Vector, v ⬝ᵥ z = 1 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_dot_eq_coordGcd v
    change coordGcd v = 1 at h
    exact ⟨z, by simpa [h] using hz⟩
  · rintro ⟨z, hz⟩
    have hd : (coordGcd v : ℤ) ∣ v ⬝ᵥ z := by
      rw [vec3_dotProduct]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (coordGcd_dvd v 0) _)
        (dvd_mul_of_dvd_left (coordGcd_dvd v 1) _))
        (dvd_mul_of_dvd_left (coordGcd_dvd v 2) _)
    rw [hz] at hd
    have hd' : coordGcd v ∣ 1 := by exact_mod_cast hd
    exact Nat.dvd_one.mp hd'

lemma IsPrimitive.ne_zero {v : Vector} (h : IsPrimitive v) : v ≠ 0 := by
  intro hv
  have hg := (coordGcd_eq_zero_iff v).mpr hv
  unfold IsPrimitive at h
  omega

theorem exists_primitive_factor (v : Vector) (hv : v ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ w : Vector, IsPrimitive w ∧ v = g • w := by
  let g : ℤ := coordGcd v
  have hg : 0 < g := by
    have : coordGcd v ≠ 0 := by simpa [coordGcd_eq_zero_iff] using hv
    change (0 : ℤ) < (coordGcd v : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero this
  let w : Vector := fun i => v i / g
  have hscale : v = g • w := by
    ext i
    exact (Int.mul_ediv_cancel' (coordGcd_dvd v i)).symm
  obtain ⟨z, hz⟩ := exists_dot_eq_coordGcd v
  have hw : w ⬝ᵥ z = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hg)
    calc
      g * (w ⬝ᵥ z) = (g • w) ⬝ᵥ z := by rw [smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ z := by rw [← hscale]
      _ = g := hz
      _ = g * 1 := by ring
  exact ⟨g, hg, w, (isPrimitive_iff_exists_dot_eq_one w).mpr ⟨z, hw⟩, hscale⟩

lemma coordinate_abs_le_of_factor {v w : Vector} {g : ℤ}
    (hg : 0 < g) (hscale : v = g • w) (i : Fin 3) : |w i| ≤ |v i| := by
  have hg1 : 1 ≤ g := hg
  rw [hscale, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hg]
  nlinarith [abs_nonneg (w i)]

theorem exists_primitive_normal (u v : Vector) (huv : u ⨯₃ v ≠ 0) :
    ∃ w : Vector, IsPrimitive w ∧ w ≠ 0 ∧ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 ∧
      (∀ z : Vector, Matrix.det ![u, v, z] = 0 ↔ z ⬝ᵥ w = 0) ∧
      (∀ i : Fin 3, |w i| ≤ |(u ⨯₃ v) i|) := by
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (u ⨯₃ v) huv
  have hdot (z : Vector) : z ⬝ᵥ u ⨯₃ v = 0 ↔ z ⬝ᵥ w = 0 := by
    rw [hscale, dotProduct_smul, smul_eq_mul, mul_eq_zero]
    simp [ne_of_gt hg]
  refine ⟨w, hw, hw.ne_zero, (hdot u).mp (dot_self_cross u v),
    (hdot v).mp (dot_cross_self u v), ?_, ?_⟩
  · intro z
    rw [← triple_product_eq_det, ← triple_product_permutation z u v]
    exact hdot z
  · exact coordinate_abs_le_of_factor hg hscale

def rowNormals (A : Matrix (Fin 3) (Fin 3) ℤ) : Fin 3 → Vector :=
  ![A 1 ⨯₃ A 2, A 2 ⨯₃ A 0, A 0 ⨯₃ A 1]

lemma mulVec_rowNormals (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    (A *ᵥ rowNormals A i) j = if j = i then A.det else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rowNormals, mulVec, vecHead, vecTail, cross_apply, det_fin_three] <;> ring

lemma exists_rowNormal_ne_zero (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : (fun j => A j 0) ⨯₃ (fun j => A j 1) ≠ 0) :
    ∃ i : Fin 3, rowNormals A i ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  ext i
  fin_cases i
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 0) 2
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 1) 2
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 2) 2

lemma coefficients_zero_of_cross_ne_zero (u v : Vector) (h : u ⨯₃ v ≠ 0)
    (a b : ℤ) (hab : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have ha : a • (u ⨯₃ v) = 0 := by
    calc
      a • (u ⨯₃ v) = (a • u + b • v) ⨯₃ v := by
        ext i
        fin_cases i <;> simp [cross_apply, Pi.smul_apply] <;> ring
      _ = 0 := by rw [hab]; simp
  have hb : b • (u ⨯₃ v) = 0 := by
    calc
      b • (u ⨯₃ v) = u ⨯₃ (a • u + b • v) := by
        ext i
        fin_cases i <;> simp [cross_apply, Pi.smul_apply] <;> ring
      _ = 0 := by rw [hab]; simp
  exact ⟨(smul_eq_zero.mp ha).resolve_right h, (smul_eq_zero.mp hb).resolve_right h⟩

lemma kernel_coordinates_ne_zero (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpair : ∀ i j : Fin 3, i ≠ j → Aᵀ i ⨯₃ Aᵀ j ≠ 0)
    (w : Vector) (hw : w ≠ 0) (hk : A *ᵥ w = 0) :
    ∀ i : Fin 3, w i ≠ 0 := by
  have hrow (j : Fin 3) : A j 0 * w 0 + A j 1 * w 1 + A j 2 * w 2 = 0 := by
    simpa only [mulVec, vec3_dotProduct, Pi.zero_apply] using congrFun hk j
  intro i hi
  fin_cases i
  · change w 0 = 0 at hi
    have hrel : w 1 • Aᵀ 1 + w 2 • Aᵀ 2 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h1, h2⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 1 2 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h1, h2]
  · change w 1 = 0 at hi
    have hrel : w 0 • Aᵀ 0 + w 2 • Aᵀ 2 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h0, h2⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 0 2 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h0, h2]
  · change w 2 = 0 at hi
    have hrel : w 0 • Aᵀ 0 + w 1 • Aᵀ 1 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h0, h1⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 0 1 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h0, h1]

lemma abs_minor_le (a b c d X : ℤ) (hX : 0 ≤ X)
    (ha : |a| ≤ X) (hb : |b| ≤ X) (hc : |c| ≤ X) (hd : |d| ≤ X) :
    |a * b - c * d| ≤ 2 * X ^ 2 := by
  calc
    |a * b - c * d| ≤ |a * b| + |c * d| := by simpa using abs_sub_le (a * b) 0 (c * d)
    _ = |a| * |b| + |c| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ X * X + X * X := add_le_add
      (mul_le_mul ha hb (abs_nonneg _) hX)
      (mul_le_mul hc hd (abs_nonneg _) hX)
    _ = 2 * X ^ 2 := by ring

lemma cross_coordinate_bound (u v : Vector) (X : ℤ) (hX : 0 ≤ X)
    (hu : ∀ i, |u i| ≤ X) (hv : ∀ i, |v i| ≤ X) (i : Fin 3) :
    |(u ⨯₃ v) i| ≤ 2 * X ^ 2 := by
  fin_cases i <;> simp only [cross_apply] <;>
    apply abs_minor_le _ _ _ _ X hX <;> first | apply hu | apply hv

theorem exists_primitive_right_null (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0)
    (hpair : ∀ i j : Fin 3, i ≠ j → Aᵀ i ⨯₃ Aᵀ j ≠ 0)
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  obtain ⟨i, hi⟩ := exists_rowNormal_ne_zero A (hpair 0 1 (by decide))
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (rowNormals A i) hi
  have hk : A *ᵥ w = 0 := by
    ext j
    have hj : A j ⬝ᵥ rowNormals A i = 0 := by
      simpa [hdet, mulVec] using mulVec_rowNormals A i j
    rw [hscale, dotProduct_smul, smul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (ne_of_gt hg)
  refine ⟨w, hw, hk, kernel_coordinates_ne_zero A hpair w hw.ne_zero hk, ?_⟩
  intro j
  apply le_trans (coordinate_abs_le_of_factor hg hscale j)
  fin_cases i <;> simp only [rowNormals] <;>
    apply cross_coordinate_bound _ _ X hX <;> apply hbound

theorem primitive_eq_or_eq_neg_of_cross_eq_zero (u v : Vector)
    (hu : IsPrimitive u) (hv : IsPrimitive v) (hcross : u ⨯₃ v = 0) :
    v = u ∨ v = -u := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one u).mp hu
  have hz' : z ⬝ᵥ u = 1 := by rwa [dotProduct_comm]
  have hrel : v = (z ⬝ᵥ v) • u := by
    have h := cross_cross_eq_smul_sub_smul' z u v
    rw [hcross] at h
    have h' : (z ⬝ᵥ v) • u = v := by
      simpa [hz, hz', sub_eq_zero] using h.symm
    exact h'.symm
  obtain ⟨t, ht⟩ := (isPrimitive_iff_exists_dot_eq_one v).mp hv
  have hunit : IsUnit (z ⬝ᵥ v) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨u ⬝ᵥ t, ?_⟩
    rw [hrel, smul_dotProduct, smul_eq_mul] at ht
    exact ht
  rcases Int.isUnit_iff.mp hunit with h | h
  · left
    simpa [h] using hrel
  · right
    simpa [h] using hrel

lemma cross_ne_zero_of_projective_ne (u v : Vector)
    (hu : u 2 ≠ 0) (hv : v 2 ≠ 0)
    (hproj : ((u 0 : ℝ) / u 2, (u 1 : ℝ) / u 2) ≠
      ((v 0 : ℝ) / v 2, (v 1 : ℝ) / v 2)) : u ⨯₃ v ≠ 0 := by
  intro hc
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    simpa [cross_apply] using congrFun hc 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    simpa [cross_apply] using congrFun hc 1
  have huR : (u 2 : ℝ) ≠ 0 := by exact_mod_cast hu
  have hvR : (v 2 : ℝ) ≠ 0 := by exact_mod_cast hv
  apply hproj
  apply Prod.ext
  · apply (div_eq_div_iff huR hvR).mpr
    have h1R : (u 2 : ℝ) * v 0 - (u 0 : ℝ) * v 2 = 0 := by exact_mod_cast h1
    nlinarith
  · apply (div_eq_div_iff huR hvR).mpr
    have h0R : (u 1 : ℝ) * v 2 - (u 2 : ℝ) * v 1 = 0 := by exact_mod_cast h0
    nlinarith

theorem exists_primitive_right_null_of_projections (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  apply exists_primitive_right_null A hdet _ X hX hbound
  intro i j hij
  exact cross_ne_zero_of_projective_ne _ _ (hheight i) (hheight j) (hproj i j hij)

def toEuclidean (v : Vector) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

lemma norm_le_three_mul_of_coordinate_bound (v : Vector) (R : ℝ)
    (hR : 0 ≤ R) (h : ∀ i, |(v i : ℝ)| ≤ R) : ‖toEuclidean v‖ ≤ 3 * R := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h0 := sq_le_sq₀ (abs_nonneg (v 0 : ℝ)) hR |>.mpr (h 0)
  have h1 := sq_le_sq₀ (abs_nonneg (v 1 : ℝ)) hR |>.mpr (h 1)
  have h2 := sq_le_sq₀ (abs_nonneg (v 2 : ℝ)) hR |>.mpr (h 2)
  simp only [sq_abs] at h0 h1 h2
  simp [toEuclidean, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg R]

theorem exists_bounded_primitive_right_null (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ ‖toEuclidean w‖ ≤ 6 * (X : ℝ) ^ 2 := by
  obtain ⟨w, hw, hk, hn, hb⟩ :=
    exists_primitive_right_null_of_projections A hdet hheight hproj X hX hbound
  refine ⟨w, hw, hk, hn, ?_⟩
  have h := norm_le_three_mul_of_coordinate_bound w (2 * (X : ℝ) ^ 2)
    (by positivity) (fun i => by exact_mod_cast hb i)
  nlinarith

lemma one_le_norm_of_ne_zero (v : Vector) (hv : v ≠ 0) : 1 ≤ ‖toEuclidean v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hi1 : (1 : ℤ) ≤ |v i| := abs_pos.mpr hi
  calc
    (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast hi1
    _ = ‖(toEuclidean v).ofLp i‖ := by simp [toEuclidean]
    _ ≤ ‖toEuclidean v‖ := PiLp.norm_apply_le _ _

lemma modulus_le_norm_of_coordinate_zero (q : ℕ) (x : Vector) (k : Fin 3)
    (hk : x k ≠ 0) (hmod : (x k : ZMod q) = 0) :
    (q : ℝ) ≤ ‖toEuclidean x‖ := by
  have hd : (q : ℤ) ∣ x k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hab : (q : ℤ) ≤ |x k| :=
    Int.le_of_dvd (abs_pos.mpr hk) ((dvd_abs _ _).mpr hd)
  calc
    (q : ℝ) ≤ |(x k : ℝ)| := by exact_mod_cast hab
    _ = ‖(toEuclidean x).ofLp k‖ := by simp [toEuclidean]
    _ ≤ ‖toEuclidean x‖ := PiLp.norm_apply_le _ _

theorem modulus_le_norm_of_reduction_in_difference_line (q : ℕ) (x : Vector)
    (hx : ∀ k, x k ≠ 0) (i j : Fin 3)
    (hline : ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • (Pi.single i 1 - Pi.single j 1)) :
    (q : ℝ) ≤ ‖toEuclidean x‖ := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a, ha⟩ := hline
  apply modulus_le_norm_of_coordinate_zero q x k (hx k)
  have hk := congrFun ha k
  simpa [Pi.single_apply, hki, hkj] using hk

lemma half_modulus_lt_shell_radius (q : ℕ) (x : Vector)
    (hx : ∀ k, x k ≠ 0) (i j : Fin 3)
    (hline : ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • (Pi.single i 1 - Pi.single j 1))
    (R : ℝ) (hR : ‖toEuclidean x‖ < 2 * R) : (q : ℝ) / 2 < R := by
  have h := modulus_le_norm_of_reduction_in_difference_line q x hx i j hline
  linarith

end Problem355.PrimitiveNormal

end OAI
end

section -- MOD RANKONEMINORS
namespace OAI

namespace Problem355.UnitPivot

variable {R : Type*} [CommRing R]
variable {m n : Type*}

def MinorsVanish (A : Matrix m n R) : Prop :=
  ∀ i k j l, A i j * A k l = A i l * A k j

theorem entry_eq_of_pivot_minor (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) (i : m) (j : n)
    (hminor : A p q * A i j = A i q * A p j) :
    A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  calc
    A i j = (↑(u⁻¹) : R) * ((u : R) * A i j) := by simp
    _ = (↑(u⁻¹) : R) * (A i q * A p j) := by rw [← hp, hminor]
    _ = A i q * (↑(u⁻¹) : R) * A p j := by ring

theorem minorsVanish_iff_pivot (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔ ∀ i j, A p q * A i j = A i q * A p j := by
  constructor
  · intro h i j
    simpa [mul_comm] using h p i q j
  · intro h i k j l
    rw [entry_eq_of_pivot_minor A p q u hp i j (h i j),
      entry_eq_of_pivot_minor A p q u hp k l (h k l),
      entry_eq_of_pivot_minor A p q u hp i l (h i l),
      entry_eq_of_pivot_minor A p q u hp k j (h k j)]
    ring

theorem minorsVanish_iff_entries (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔
      ∀ i j, A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  constructor
  · intro h i j
    exact entry_eq_of_pivot_minor A p q u hp i j
      ((minorsVanish_iff_pivot A p q u hp).mp h i j)
  · intro h i k j l
    rw [h i j, h k l, h i l, h k j]
    ring

theorem eq_of_pivot_row_column (A C : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R))
    (hA : MinorsVanish A) (hC : MinorsVanish C)
    (hrow : ∀ j, A p j = C p j) (hcol : ∀ i, A i q = C i q) :
    A = C := by
  have hpC : C p q = (u : R) := (hrow q).symm.trans hp
  ext i j
  rw [(minorsVanish_iff_entries A p q u hp).mp hA i j,
    (minorsVanish_iff_entries C p q u hpC).mp hC i j,
    hcol i, hrow j]

end Problem355.UnitPivot

end OAI
end

section -- MOD REPEATEDLABELS
namespace OAI

namespace Problem355.Sampling

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_repeated_labels_le (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) ≤ 3 * (Fintype.card α : ℝ) ^ 2 * M := by
  have hpoint (a b c : α) : f a b c ≤
      (if a = b then M else 0) + (if a = c then M else 0) +
        (if b = c then M else 0) := by
    have hf := hbound a b c
    by_cases hab : a = b
    · simp only [ite_eq_left hab]
      split_ifs <;> linarith
    by_cases hac : a = c
    · simp only [ite_eq_right hab, ite_eq_left hac, zero_add]
      split_ifs <;> linarith
    by_cases hbc : b = c
    · simp only [ite_eq_right hab, ite_eq_right hac, ite_eq_left hbc, zero_add]
      exact hf
    simp only [ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc, add_zero,
      hzero a b c hab hac hbc, le_refl]
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        ∑ a : α, ∑ b : α, ∑ c : α,
          ((if a = b then M else 0) + (if a = c then M else 0) +
            (if b = c then M else 0)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.sum_le_sum fun c hc => hpoint a b c
    _ = 3 * (Fintype.card α : ℝ) ^ 2 * M := by
      simp only [Finset.sum_add_distrib]
      simp
      ring

theorem average_repeated_labels_le [Nonempty α]
    (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) / (Fintype.card α : ℝ) ^ 3 ≤
      3 * M / (Fintype.card α : ℝ) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        3 * (Fintype.card α : ℝ) ^ 2 * M :=
      sum_repeated_labels_le f M hM hbound hzero
    _ = 3 * M / (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 3 := by
      field_simp

theorem card_repeated_labels_le :
    (Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card ≤
        3 * Fintype.card α ^ 2 := by
  have h := sum_repeated_labels_le
    (fun a b c : α => if a = b ∨ a = c ∨ b = c then (1 : ℝ) else 0)
    1 (by norm_num)
    (by intro a b c; split_ifs <;> norm_num)
    (by intro a b c hab hac hbc; simp [hab, hac, hbc])
  have hid : ((Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) =
      ∑ a : α, ∑ b : α, ∑ c : α,
        if a = b ∨ a = c ∨ b = c then (1 : ℝ) else 0 := by
    rw [← Finset.sum_boole]
    simp only [Fintype.sum_prod_type]
  rw [← hid] at h
  norm_num only [mul_one] at h
  exact_mod_cast h

theorem repeated_labels_probability_le [Nonempty α] :
    ((Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) /
        (Fintype.card α : ℝ) ^ 3 ≤ 3 / (Fintype.card α : ℝ) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    ((Finset.univ.filter fun t : α × α × α =>
        t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) ≤
        3 * (Fintype.card α : ℝ) ^ 2 := by
      exact_mod_cast (card_repeated_labels_le (α := α))
    _ = 3 / (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 3 := by
      field_simp

theorem conditional_collision_moment_le [Nonempty α]
    {Ω : Type*} [Fintype Ω]
    (weight D : α → α → α → Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ M) :
    (∑ a, ∑ b, ∑ c, ∑ ω,
      weight a b c ω *
        (if a = b ∨ a = c ∨ b = c then D a b c ω else 0)) /
          (Fintype.card α : ℝ) ^ 3 ≤ 3 * M / (Fintype.card α : ℝ) := by
  apply average_repeated_labels_le _ M hM
  · intro a b c
    by_cases h : a = b ∨ a = c ∨ b = c
    · simpa only [ite_eq_left h] using hmoment a b c
    · simpa only [ite_eq_right h, mul_zero, Finset.sum_const_zero] using hM
  · intro a b c hab hac hbc
    simp [hab, hac, hbc]

end Problem355.Sampling

end OAI
end

section -- MOD SMALLDETERMINANTREDUCTION
namespace OAI

namespace Problem355.SmallDeterminantReduction

theorem cast_ne_zero_of_abs_lt (q : ℕ) (t : ℤ) (ht : t ≠ 0)
    (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hdabs : (q : ℤ) ∣ |t| := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨|z|, ?_⟩
    rw [hz, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
  have hle : (q : ℤ) ≤ |t| := Int.le_of_dvd (abs_pos.mpr ht) hdabs
  omega

theorem reduction_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  change ((Int.castRingHom (ZMod q)).mapMatrix A).det ≠ 0
  rw [← (Int.castRingHom (ZMod q)).map_det]
  exact cast_ne_zero_of_abs_lt q A.det hdet hsmall

theorem reduction_columns_linearIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) [Fact q.Prime] (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    LinearIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact Matrix.linearIndependent_cols_of_det_ne_zero
    (reduction_det_ne_zero q A hdet hsmall)

theorem reduction_columns_affineIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) [Fact q.Prime] (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) :=
  (reduction_columns_linearIndependent q A hdet hsmall).affineIndependent

end Problem355.SmallDeterminantReduction

end OAI
end

section -- MOD ZMODANNIHILATOR
namespace OAI

namespace Problem355

theorem zmod_card_mul_eq_zero (m d : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // (d : ZMod m) * x = 0} = Nat.gcd m d := by
  simpa only [Nat.card_zmod, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
    nsmul_eq_mul] using IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) d

theorem zmod_card_mul_eq_zero_of_dvd (m d : ℕ) [NeZero m] (hd : d ∣ m) :
    Nat.card {x : ZMod m // (d : ZMod m) * x = 0} = d := by
  rw [zmod_card_mul_eq_zero, Nat.gcd_eq_right hd]

theorem zmod_card_pow_mul_eq_zero (B k e : ℕ) [NeZero B] (he : e ≤ k) :
    Nat.card {x : ZMod (B ^ k) // (B ^ e : ZMod (B ^ k)) * x = 0} = B ^ e := by
  simpa only [Nat.cast_pow] using
    zmod_card_mul_eq_zero_of_dvd (B ^ k) (B ^ e) (pow_dvd_pow B he)

def matrixFixedDiagonalEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (d : ι → R) :
    {A : Matrix ι ι R // A * Matrix.diagonal d = Matrix.diagonal d} ≃
      (ι → (j : ι) → {x : R // x * d j = 0}) where
  toFun A i j := ⟨(A.1 - 1) i j, by
    have hzero : (A.1 - 1) * Matrix.diagonal d = 0 := by
      rw [Matrix.sub_mul, A.2, Matrix.one_mul, sub_self]
    simpa only [Matrix.mul_diagonal, Matrix.zero_apply] using
      congrArg (fun M : Matrix ι ι R => M i j) hzero⟩
  invFun f := ⟨(Matrix.of (fun i j => (f i j).1)) + 1, by
    have hzero : (Matrix.of (fun i j => (f i j).1)) * Matrix.diagonal d = 0 := by
      ext i j
      simpa only [Matrix.mul_diagonal, Matrix.zero_apply, Matrix.of_apply] using (f i j).2
    rw [Matrix.add_mul, hzero, Matrix.one_mul, zero_add]⟩
  left_inv A := by
    apply Subtype.ext
    exact sub_add_cancel A.1 1
  right_inv f := by
    funext i j
    apply Subtype.ext
    change ((Matrix.of (fun i j => (f i j).1)) + 1 - 1) i j = (f i j).1
    rw [add_sub_cancel_right]
    rfl

theorem card_matrix_fixed_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) [NeZero m] (d : ι → ℕ) :
    Nat.card {A : Matrix ι ι (ZMod m) //
      A * Matrix.diagonal (fun j => (d j : ZMod m)) =
        Matrix.diagonal (fun j => (d j : ZMod m))} =
      (∏ j, Nat.gcd m (d j)) ^ Fintype.card ι := by
  rw [Nat.card_congr (matrixFixedDiagonalEquiv (fun j => (d j : ZMod m)))]
  rw [Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simpa only [mul_comm] using zmod_card_mul_eq_zero m (d j)

theorem card_matrix_fixed_diagonal_three (m D E : ℕ) [NeZero m]
    (hD : D ∣ m) (hE : E ∣ m) :
    Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod m) //
      A * Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] =
        Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)]} = D ^ 3 * E ^ 3 := by
  have hv : (fun j : Fin 3 => (![1, D, E] j : ZMod m)) =
      ![1, (D : ZMod m), (E : ZMod m)] := by
    funext j
    fin_cases j <;> simp
  have hc := card_matrix_fixed_diagonal (ι := Fin 3) m ![1, D, E]
  rw [hv] at hc
  simpa [Fin.prod_univ_succ, Nat.gcd_eq_right hD, Nat.gcd_eq_right hE,
    mul_pow] using hc

theorem card_unit_matrix_fixed_diagonal_three_le (m D E : ℕ) [NeZero m]
    (hD : D ∣ m) (hE : E ∣ m) :
    Nat.card {A : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ //
      (A : Matrix (Fin 3) (Fin 3) (ZMod m)) *
          Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] =
        Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)]} ≤ D ^ 3 * E ^ 3 := by
  rw [← card_matrix_fixed_diagonal_three m D E hD hE]
  apply Nat.card_le_card_of_injective (fun A => ⟨(A.1 : Matrix _ _ _), A.2⟩)
  intro A B h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

end Problem355

end OAI
end

end Erdos507Port
