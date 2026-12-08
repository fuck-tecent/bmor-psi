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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M05 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD DESIGNATEDCOEFFICIENT
namespace OAI

noncomputable section

namespace Problem355.DesignatedCoefficient

open Polynomial

def position (T : ℕ) (i : Fin 3) (a : Fin T) : ℕ :=
  ![a.val, T * a.val, T ^ 2 - (T + 1) * a.val] i

theorem position_sum_matching (T : ℕ) (v : Fin 3 → Fin T) :
    position T 0 (v 0) + position T 1 (v 1) + position T 2 (v 2) = T ^ 2 ↔
      v 0 = v 1 ∧ v 1 = v 2 := by
  have hle : (T + 1) * (v 2).val ≤ T ^ 2 := by
    have hv : (v 2).val + 1 ≤ T := (v 2).isLt
    have hh := Nat.mul_le_mul_left (T + 1) hv
    nlinarith
  have hsub := Nat.sub_add_cancel hle
  change (v 0).val + T * (v 1).val + (T ^ 2 - (T + 1) * (v 2).val) = T ^ 2 ↔
    v 0 = v 1 ∧ v 1 = v 2
  constructor
  · intro h
    have hm := DigitEncoding.matched_indices (v 0).isLt (v 2).isLt
      (show (v 0).val + T * (v 1).val = (T + 1) * (v 2).val by omega)
    exact ⟨Fin.ext (hm.1.trans hm.2.symm), Fin.ext hm.2⟩
  · rintro ⟨h01, h12⟩
    have hv0 : (v 0).val = (v 2).val := congrArg Fin.val (h01.trans h12)
    have hv1 : (v 1).val = (v 2).val := congrArg Fin.val h12
    rw [hv0, hv1]
    nlinarith

theorem sum_diagonal {R : Type*} [AddCommMonoid R] (T : ℕ)
    (F : (Fin 3 → Fin T) → R) :
    (∑ v : Fin 3 → Fin T, if v 0 = v 1 ∧ v 1 = v 2 then F v else 0) =
      ∑ a : Fin T, F (fun _ => a) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => fun _ : Fin 3 => a)
  · intro a ha
    simp
  · intro a ha b hb hab
    exact congrFun hab 0
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, h01, h12⟩
    refine ⟨v 0, Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i <;> simp_all
  · intro a ha
    rfl

theorem det_monomial_rows {R : Type*} [CommRing R]
    (v : Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.of (fun i j => monomial (v i) (A i j))) =
      monomial (v 0 + v 1 + v 2) A.det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Polynomial.monomial_mul_monomial, map_add, map_sub]

def polynomialMatrix {R : Type*} [CommRing R] (T : ℕ)
    (f : Fin 3 → Fin T → Fin 3 → R) : Matrix (Fin 3) (Fin 3) R[X] :=
  fun i j => ∑ a : Fin T, monomial (position T i a) (f i a j)

theorem designated_coefficient {R : Type*} [CommRing R] (T : ℕ)
    (f : Fin 3 → Fin T → Fin 3 → R) :
    (Matrix.det (polynomialMatrix T f)).coeff (T ^ 2) =
      ∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j)) := by
  classical
  have hm := (Matrix.detRowAlternating (n := Fin 3) (R := R[X])).toMultilinearMap.map_sum_finset
    (fun i (a : Fin T) j => monomial (position T i a) (f i a j))
    (fun _ => Finset.univ)
  change Matrix.det (Matrix.of (fun i => ∑ a : Fin T, fun j =>
    monomial (position T i a) (f i a j))) = _ at hm
  have hrows : (fun i => ∑ a : Fin T, fun j =>
      monomial (position T i a) (f i a j)) = polynomialMatrix T f := by
    funext i j
    simp only [Finset.sum_apply, polynomialMatrix]
  rw [hrows, Fintype.piFinset_univ] at hm
  change (polynomialMatrix T f).det = _ at hm
  rw [hm, Polynomial.finsetSum_coeff]
  change (∑ v : Fin 3 → Fin T,
    (Matrix.det (Matrix.of (fun i j => monomial (position T i (v i)) (f i (v i) j)))).coeff
      (T ^ 2)) = _
  calc
    _ = ∑ v : Fin 3 → Fin T,
        if v 0 = v 1 ∧ v 1 = v 2 then Matrix.det (Matrix.of (fun i j => f i (v i) j)) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hdet := det_monomial_rows (fun i => position T i (v i))
        (Matrix.of (fun i j => f i (v i) j))
      simp only [Matrix.of_apply] at hdet
      rw [hdet, Polynomial.coeff_monomial_apply]
      by_cases h : v 0 = v 1 ∧ v 1 = v 2
      · have hp := (position_sum_matching T v).mpr h
        rw [ite_eq_left hp, ite_eq_left h]
      · have hp : ¬ (position T 0 (v 0) + position T 1 (v 1) +
            position T 2 (v 2) = T ^ 2) := fun hp => h ((position_sum_matching T v).mp hp)
        rw [ite_eq_right hp, ite_eq_right h]
    _ = _ := sum_diagonal T (fun v => Matrix.det (Matrix.of (fun i j => f i (v i) j)))

theorem map_designated_coefficient {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hmap : ∀ i j, (P i j).map φ = polynomialMatrix T f i j) :
    φ (P.det.coeff (T ^ 2)) = ∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j)) := by
  have hm : P.det.map φ = Matrix.det (Matrix.of (fun i j => (P i j).map φ)) :=
    (Polynomial.mapRingHom φ).map_det P
  have hmatrix : (fun i j => (P i j).map φ) = polynomialMatrix T f := by
    funext i j
    exact hmap i j
  rw [hmatrix] at hm
  rw [← Polynomial.coeff_map, hm]
  exact designated_coefficient T f

theorem designated_coefficient_ne_zero {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hmap : ∀ i j, (P i j).map φ = polynomialMatrix T f i j)
    (hne : (∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j))) ≠ 0) :
    P.det.coeff (T ^ 2) ≠ 0 := by
  intro hz
  apply hne
  rw [← map_designated_coefficient φ T P f hmap, hz, map_zero]

end Problem355.DesignatedCoefficient

end

end OAI
end

section -- MOD FINALSCALINGBRIDGE
namespace OAI

noncomputable section

namespace Problem355

theorem triangleAreasAtLeast_of_scaled
    {P : Finset Point} {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr : 64 ≤ r)
    (hsize : (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)))
    (harea : ∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
      p ≠ q → p ≠ s → q ≠ s →
        r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s) :
    triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra h
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hp : Real.rpow r (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  intro p hp q hq s hs hpq hps hqs
  exact scaled_area_implies_heilbronn_power hn0 hr hK hsize
    (harea p hp q hq s hs hpq hps hqs)

theorem heilbronn_power_lower_bound_of_scaled_configurations
    (hconfig : ∀ m : ℕ, ∃ n : ℕ, ∃ P : Finset Point, ∃ r : ℝ,
      m ≤ n ∧ 3 ≤ n ∧ P.card = n ∧ pointsInUnitSquare P ∧
      64 ≤ r ∧ (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
        p ≠ q → p ≠ s → q ≠ s →
          r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s)) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨n₀, P₀, r₀, _, hn₀, _, _, hr₀, hsize₀, _⟩ := hconfig 0
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra h
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hp : Real.rpow r₀ (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
    have hn' : (3 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  refine ⟨one_div_pos.mpr (mul_pos (by norm_num) hK), ?_⟩
  choose n P r hlarge hthree hcard hsquare hr hsize harea using hconfig
  refine ⟨n, P, Filter.tendsto_atTop_mono hlarge Filter.tendsto_id, ?_⟩
  intro j
  refine ⟨hthree j, hcard j, hsquare j, ?_⟩
  exact triangleAreasAtLeast_of_scaled (hthree j) (hr j) (hsize j) (harea j)

theorem heilbronn_power_lower_bound_of_floor_configurations
    (r N τ : ℕ → ℝ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hscale : ∀ᶠ j in Filter.atTop, 0 < N j ∧ 0 < τ j ∧ τ j ≤ (N j) ^ 3)
    (hsize : ∀ᶠ j in Filter.atTop,
      (⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊ : ℝ) ≤
        Real.rpow (r j) (100000 * (heilbronnK : ℝ)))
    (hconfig : ∀ᶠ j in Filter.atTop, ∃ P : Finset Point,
      P.card = ⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊ ∧
      pointsInUnitSquare P ∧ triangleAreasAtLeast P (τ j / (16 * (N j) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  have ha : Filter.Tendsto (fun j => r j * Real.sqrt ((N j) ^ 3 / τ j))
      Filter.atTop Filter.atTop := tendsto_real_sample_atTop hr (hscale.mono fun _ hj => hj.2)
  obtain ⟨hn, hfloor⟩ := floor_sample_properties ha
  apply heilbronn_power_lower_bound_of_scaled_configurations
  intro m
  have hevent := (hn.eventually_ge_atTop m).and
    (hfloor.and ((hr.eventually_ge_atTop 64).and (hscale.and (hsize.and hconfig))))
  obtain ⟨j, hm, ⟨hthree, hhalf⟩, hr64, ⟨hN, hτ, hτN⟩, hbound, P, hcard,
      hsquare, harea⟩ := hevent.exists
  refine ⟨⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊, P, r j,
    hm, hthree, hcard, hsquare, hr64, hbound, ?_⟩
  intro p hp q hq s hs hpq hps hqs
  exact sample_size_scaled_area (by linarith) hN hτ hhalf
    (harea p hp q hq s hs hpq hps hqs)

end Problem355

end

end OAI
end

section -- MOD DETERMINANTFIBERS
namespace OAI

namespace Problem355.DeterminantFibers

open scoped Matrix
open LatticeBox

@[simp] theorem realVector_sub {d : ℕ} (u v : Fin d → ℤ) :
    realVector (u - v) = realVector u - realVector v := by
  ext i
  simp [realVector]

theorem exists_translate_into_plane {d : ℕ} (S : Finset (Fin d → ℤ))
    (y : Fin d → ℤ) (c : ℤ) (R : ℝ)
    (hS : S.Nonempty)
    (hdot : ∀ u ∈ S, u ⬝ᵥ y = c)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R) :
    ∃ T : Finset (Fin d → ℤ), ∃ center : EuclideanSpace ℝ (Fin d),
      T.card = S.card ∧
      ∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R := by
  classical
  obtain ⟨u₀, hu₀⟩ := hS
  refine ⟨S.image (fun u => u - u₀), -realVector u₀, ?_, ?_⟩
  · exact Finset.card_image_of_injective _ (fun u v h => sub_left_injective h)
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    constructor
    · rw [sub_dotProduct, hdot u hu, hdot u₀ hu₀, sub_self]
    · simpa using hnorm u hu

theorem card_dot_fiber_le {d : ℕ} (S : Finset (Fin d → ℤ))
    (y : Fin d → ℤ) (c : ℤ) (R B : ℝ) (hB : 0 ≤ B)
    (hdot : ∀ u ∈ S, u ⬝ᵥ y = c)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R)
    (hplane : ∀ T : Finset (Fin d → ℤ), ∀ center : EuclideanSpace ℝ (Fin d),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R) →
      (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hB
  · obtain ⟨T, center, hcard, hT⟩ := exists_translate_into_plane S y c R hS hdot hnorm
    simpa only [hcard] using hplane T center hT

theorem dot_eq_of_fixed_triple_product
    (u u₀ v w y : Fin 3 → ℤ) (a : ℤ) (ha : a ≠ 0)
    (hcross : v ⨯₃ w = a • y)
    (hdet : u ⬝ᵥ (v ⨯₃ w) = u₀ ⬝ᵥ (v ⨯₃ w)) :
    u ⬝ᵥ y = u₀ ⬝ᵥ y := by
  rw [hcross, dotProduct_smul, dotProduct_smul] at hdet
  exact mul_left_cancel₀ ha hdet

theorem card_determinant_fiber_le
    (S : Finset (Fin 3 → ℤ)) (v w y : Fin 3 → ℤ) (a t : ℤ)
    (ha : a ≠ 0) (hcross : v ⨯₃ w = a • y)
    (R B : ℝ) (hB : 0 ≤ B)
    (hdet : ∀ u ∈ S, u ⬝ᵥ (v ⨯₃ w) = t)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R)
    (hplane : ∀ T : Finset (Fin 3 → ℤ), ∀ center : EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R) →
      (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hB
  · obtain ⟨u₀, hu₀⟩ := hS
    apply card_dot_fiber_le S y (u₀ ⬝ᵥ y) R B hB _ hnorm hplane
    intro u hu
    exact dot_eq_of_fixed_triple_product u u₀ v w y a ha hcross
      ((hdet u hu).trans (hdet u₀ hu₀).symm)

end Problem355.DeterminantFibers

end OAI
end

section -- MOD LATTICERECIPROCAL
namespace OAI

noncomputable section

namespace Problem355.LatticeBox

open Finset

theorem one_le_norm_realVector {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    1 ≤ ‖realVector v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    simpa using not_exists.mp h i
  have ha : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
  have har : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast ha
  exact har.trans (abs_coord_le_norm v i)

theorem reciprocal_cube_shell_le {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, R ≤ ‖realVector v‖ ∧ ‖realVector v‖ ≤ 2 * R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcount := card_le_of_norm_bound_twice hR S (fun v hv => (hS v hv).2)
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ ∑ _v ∈ S, 1 / R ^ 3 := by
      apply Finset.sum_le_sum
      intro v hv
      apply one_div_le_one_div_of_le (pow_pos hRpos 3)
      exact pow_le_pow_left₀ hRpos.le (hS v hv).1 3
    _ = (S.card : ℝ) / R ^ 3 := by simp [div_eq_mul_inv]
    _ ≤ 125 := (div_le_iff₀ (pow_pos hRpos 3)).mpr hcount

theorem reciprocal_cube_sum_lt_pow_le (m : ℕ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, 1 ≤ ‖realVector v‖ ∧ ‖realVector v‖ < (2 : ℝ) ^ m) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
  induction m generalizing S with
  | zero =>
      have hempty : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have h := hS v hv
        simpa using not_lt_of_ge h.1 h.2
      simp [hempty]
  | succ m ih =>
      let A := S.filter (fun v => ‖realVector v‖ < (2 : ℝ) ^ m)
      let B := S.filter (fun v => ¬ ‖realVector v‖ < (2 : ℝ) ^ m)
      have hA : ∑ v ∈ A, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
        apply ih
        intro v hv
        exact ⟨(hS v (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩
      have hB : ∑ v ∈ B, 1 / ‖realVector v‖ ^ 3 ≤ 125 := by
        apply reciprocal_cube_shell_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
        refine ⟨le_of_not_gt hvB, ?_⟩
        have hh := (hS v hvS).2.le
        simpa [pow_succ, mul_comm] using hh
      have hsplit : (∑ v ∈ A, 1 / ‖realVector v‖ ^ 3) +
          (∑ v ∈ B, 1 / ‖realVector v‖ ^ 3) =
          ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 := by
        exact Finset.sum_filter_add_sum_filter_not S _ _
      rw [← hsplit]
      push_cast
      linarith

theorem reciprocal_cube_sum_le_logb {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖realVector v‖ ≤ R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤
      125 * (Real.logb 2 R + 1) := by
  let m := ⌊Real.logb 2 R⌋₊ + 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlog : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hpow : R < (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) hRpos).mp
    simpa [m] using Nat.lt_floor_add_one (Real.logb 2 R)
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
      apply reciprocal_cube_sum_lt_pow_le
      intro v hv
      exact ⟨one_le_norm_realVector (hS v hv).1, (hS v hv).2.trans_lt hpow⟩
    _ ≤ 125 * (Real.logb 2 R + 1) := by
      have hfloor := Nat.floor_le hlog
      dsimp [m]
      push_cast
      nlinarith

theorem reciprocal_cube_sum_le_log {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖realVector v‖ ≤ R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤
      (125 / Real.log 2) * Real.log (2 * R) := by
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (Real.logb 2 R + 1) :=
      reciprocal_cube_sum_le_logb hR S hS
    _ = (125 / Real.log 2) * Real.log (2 * R) := by
      rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0), Real.logb]
      field_simp
      ring

end Problem355.LatticeBox

end

end OAI
end

section -- MOD NORMPOLYNOMIAL
namespace OAI

noncomputable section

namespace Problem355.NormPolynomial

open scoped BigOperators

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K]

def galoisProduct (P : MvPolynomial V K) : MvPolynomial V K :=
  ∏ σ : K ≃ₐ[F] K, MvPolynomial.map σ.toRingHom P

omit [FiniteDimensional F K] in

theorem eval_conjugate (P : MvPolynomial V K) (x : V → F) (σ : K ≃ₐ[F] K) :
    MvPolynomial.eval (algebraMap F K ∘ x) (MvPolynomial.map σ.toRingHom P) =
      σ (MvPolynomial.eval (algebraMap F K ∘ x) P) := by
  simpa [Function.comp_def] using
    (MvPolynomial.map_eval σ.toRingHom (algebraMap F K ∘ x) P).symm

theorem eval_galoisProduct [IsGalois F K] (P : MvPolynomial V K) (x : V → F) :
    MvPolynomial.eval (algebraMap F K ∘ x) (galoisProduct (F := F) P) =
      algebraMap F K (Algebra.norm F (MvPolynomial.eval (algebraMap F K ∘ x) P)) := by
  rw [galoisProduct, map_prod, Algebra.norm_eq_prod_automorphisms]
  exact Finset.prod_congr rfl (fun σ _ => eval_conjugate P x σ)

theorem map_galoisProduct (P : MvPolynomial V K) (τ : K ≃ₐ[F] K) :
    MvPolynomial.map τ.toRingHom (galoisProduct (F := F) P) =
      galoisProduct (F := F) P := by
  classical
  rw [galoisProduct, map_prod]
  change (∏ σ : K ≃ₐ[F] K, MvPolynomial.map τ.toRingHom
    (MvPolynomial.map σ.toRingHom P)) = _
  simp_rw [MvPolynomial.map_map]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

theorem coeff_galoisProduct_mem_range [IsGalois F K]
    (P : MvPolynomial V K) (m : V →₀ ℕ) :
    (galoisProduct (F := F) P).coeff m ∈ Set.range (algebraMap F K) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  have h := congrArg (fun polynomial : MvPolynomial V K => polynomial.coeff m) (map_galoisProduct P τ)
  simpa [MvPolynomial.coeff_map] using h

theorem exists_map_of_coeff_mem_range {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial V S)
    (h : ∀ m, P.coeff m ∈ Set.range f) :
    ∃ Q : MvPolynomial V R, MvPolynomial.map f Q = P := by
  classical
  choose c hc using h
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (c m), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial, hc]
  exact MvPolynomial.support_sum_monomial_coeff P

theorem exists_normPolynomial [IsGalois F K] (P : MvPolynomial V K) :
    ∃ Q : MvPolynomial V F,
      MvPolynomial.map (algebraMap F K) Q = galoisProduct (F := F) P :=
  exists_map_of_coeff_mem_range _ _ (coeff_galoisProduct_mem_range P)

def normPolynomial [IsGalois F K] (P : MvPolynomial V K) : MvPolynomial V F :=
  Classical.choose (exists_normPolynomial P)

@[simp] theorem map_normPolynomial [IsGalois F K] (P : MvPolynomial V K) :
    MvPolynomial.map (algebraMap F K) (normPolynomial (F := F) P) =
      galoisProduct (F := F) P :=
  Classical.choose_spec (exists_normPolynomial P)

theorem eval_normPolynomial [IsGalois F K] (P : MvPolynomial V K) (x : V → F) :
    MvPolynomial.eval x (normPolynomial (F := F) P) =
      Algebra.norm F (MvPolynomial.eval (algebraMap F K ∘ x) P) := by
  apply (algebraMap F K).injective
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, map_normPolynomial,
    eval_galoisProduct]

theorem rename_galoisProduct_of_odd [IsGalois F K]
    (hodd : Odd (Module.finrank F K)) (P : MvPolynomial V K) (f : V → V)
    (hP : MvPolynomial.rename f P = -P) :
    MvPolynomial.rename f (galoisProduct (F := F) P) =
      -galoisProduct (F := F) P := by
  classical
  rw [galoisProduct, map_prod]
  simp_rw [← MvPolynomial.map_rename, hP, map_neg]
  rw [Finset.prod_neg]
  have hcard : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank F K
  simp only [Finset.card_univ, hcard, hodd.neg_one_pow, neg_one_mul]

theorem rename_normPolynomial_of_odd [IsGalois F K]
    (hodd : Odd (Module.finrank F K)) (P : MvPolynomial V K) (f : V → V)
    (hP : MvPolynomial.rename f P = -P) :
    MvPolynomial.rename f (normPolynomial (F := F) P) =
      -normPolynomial (F := F) P := by
  apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [MvPolynomial.map_rename, map_normPolynomial, map_neg, map_normPolynomial]
  exact rename_galoisProduct_of_odd hodd P f hP

end Problem355.NormPolynomial

end

end OAI
end

section -- MOD NORMALGROUPCOUNT
namespace OAI

noncomputable section

namespace Problem355.LatticeBox

open Finset

theorem card_le_sum_card_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (r : α → β → Prop) [DecidableRel r]
    (hcover : ∀ a ∈ S, ∃ b ∈ T, r a b) :
    S.card ≤ ∑ b ∈ T, (S.filter (fun a => r a b)).card := by
  calc
    S.card ≤ (T.biUnion (fun b => S.filter (fun a => r a b))).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨b, hb, hab⟩ := hcover a ha
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    _ ≤ ∑ b ∈ T, (S.filter (fun a => r a b)).card := Finset.card_biUnion_le

theorem normal_group_card_le {U Z C : ℝ} (hU : 1 ≤ U) (hC : 0 ≤ C)
    (P : (Fin 3 → ℤ) → Prop) (S : Finset (Fin 3 → ℤ))
    (hcover : ∀ y ∈ S, ∃ z : Fin 3 → ℤ,
      P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U ∧ dotProduct z y = 0)
    (hplane : ∀ z, P z → U ≤ ‖realVector z‖ → ‖realVector z‖ ≤ 2 * U →
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤ C * U * Z ^ 2) :
    (S.card : ℝ) ≤ 125 * C * U ^ 4 * Z ^ 2 := by
  classical
  let T := (box 3 ⌊2 * U⌋₊).filter (fun z =>
    P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U)
  have hT : ∀ z ∈ T, P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hTcard : (T.card : ℝ) ≤ 125 * U ^ 3 :=
    card_le_of_norm_bound_twice hU T (fun z hz => (hT z hz).2.2)
  have hcoverT : ∀ y ∈ S, ∃ z ∈ T, dotProduct z y = 0 := by
    intro y hy
    obtain ⟨z, hzP, hzU, hz2U, hzy⟩ := hcover y hy
    refine ⟨z, Finset.mem_filter.mpr ⟨?_, hzP, hzU, hz2U⟩, hzy⟩
    apply mem_box.mpr
    intro i
    exact int_abs_le_floor ((abs_coord_le_norm z i).trans hz2U)
  have hnat := card_le_sum_card_cover S T (fun y z => dotProduct z y = 0) hcoverT
  have hreal : (S.card : ℝ) ≤
      ∑ z ∈ T, ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    (S.card : ℝ) ≤ ∑ z ∈ T, ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) := hreal
    _ ≤ ∑ _z ∈ T, C * U * Z ^ 2 := by
      apply Finset.sum_le_sum
      intro z hz
      exact hplane z (hT z hz).1 (hT z hz).2.1 (hT z hz).2.2
    _ = (T.card : ℝ) * (C * U * Z ^ 2) := by simp
    _ ≤ (125 * U ^ 3) * (C * U * Z ^ 2) := by
      apply mul_le_mul_of_nonneg_right hTcard
      positivity
    _ = 125 * C * U ^ 4 * Z ^ 2 := by ring

theorem normal_group_card_le_of_plane_estimate {U Z C : ℝ}
    (hU : 1 ≤ U) (hC : 0 ≤ C)
    (P : (Fin 3 → ℤ) → Prop) (S : Finset (Fin 3 → ℤ))
    (hcover : ∀ y ∈ S, ∃ z : Fin 3 → ℤ,
      P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U ∧ dotProduct z y = 0)
    (hplane : ∀ z, P z → U ≤ ‖realVector z‖ → ‖realVector z‖ ≤ 2 * U →
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤
        C * (4 * U * Z) ^ 2 / ‖realVector z‖) :
    (S.card : ℝ) ≤ 2000 * C * U ^ 4 * Z ^ 2 := by
  have hUpos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hbound : (S.card : ℝ) ≤ 125 * (16 * C) * U ^ 4 * Z ^ 2 := by
    apply normal_group_card_le hU (by positivity) P S hcover
    intro z hzP hzU hz2U
    calc
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤
          C * (4 * U * Z) ^ 2 / ‖realVector z‖ := hplane z hzP hzU hz2U
      _ ≤ C * (4 * U * Z) ^ 2 / U :=
        div_le_div_of_nonneg_left (by positivity) hUpos hzU
      _ = (16 * C) * U * Z ^ 2 := by field_simp; ring
  nlinarith [hbound]

end Problem355.LatticeBox

end

end OAI
end

section -- MOD INTEGRALPLANEDETERMINANT
namespace OAI

noncomputable section

namespace Problem355.Lattice

open Module
open scoped Matrix

theorem abs_det_kernel_basis_extension
    (L : Submodule ℤ (Fin 3 → ℤ)) (f : L →ₗ[ℤ] ℤ)
    (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : L) (hu : f u = g) (b : Basis (Fin 2) ℤ (LinearMap.ker f)) :
    |Matrix.det ![(fun j => (((b 0 : L) : Fin 3 → ℤ) j : ℝ)),
      (fun j => (((b 1 : L) : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((u : Fin 3 → ℤ) j : ℝ))]| = (L.toAddSubgroup.index : ℝ) := by
  simpa only [LatticeSplit.extendIntegerKernelBasis_inl,
    LatticeSplit.extendIntegerKernelBasis_inr] using
    abs_det_sum_basis_eq_index L
      (LatticeSplit.extendIntegerKernelBasis f g hg hdiv u hu b)

theorem abs_det_sum_basis_eq_one
    (b : Basis (Fin 2 ⊕ Unit) ℤ (Fin 3 → ℤ)) :
    |Matrix.det ![(fun j => (b (Sum.inl 0) j : ℝ)),
      (fun j => (b (Sum.inl 1) j : ℝ)),
      (fun j => (b (Sum.inr ()) j : ℝ))]| = 1 := by
  let bt : Basis (Fin 2 ⊕ Unit) ℤ (⊤ : Submodule ℤ (Fin 3 → ℤ)) :=
    b.map Submodule.topEquiv.symm
  simpa [bt] using abs_det_sum_basis_eq_index (⊤ : Submodule ℤ (Fin 3 → ℤ)) bt

theorem abs_det_primitive_kernel_basis_extension
    (f : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) (u : Fin 3 → ℤ) (hu : f u = 1)
    (b : Basis (Fin 2) ℤ (LinearMap.ker f)) :
    |Matrix.det ![(fun j => ((b 0 : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((b 1 : Fin 3 → ℤ) j : ℝ)), (fun j => (u j : ℝ))]| = 1 := by
  simpa only [LatticeSplit.extendKernelBasis_inl,
    LatticeSplit.extendKernelBasis_inr] using
    abs_det_sum_basis_eq_one (LatticeSplit.extendKernelBasis f u hu b)

end Problem355.Lattice

end

end OAI
end

section -- MOD EQUALCOORDINATEPLANE
namespace OAI

noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

def coordinateDifference (i j : ι) : ι → K := by
  classical
  exact Pi.single i 1 - Pi.single j 1

@[simp] theorem coordinateDifference_dot (i j : ι) (v : ι → K) :
    dotProduct (coordinateDifference i j) v = v i - v j := by
  classical
  simp only [coordinateDifference, sub_dotProduct, single_dotProduct, one_mul]

omit [Fintype ι] in
theorem coordinateDifference_ne_zero {i j : ι} (hij : i ≠ j) :
    (coordinateDifference i j : ι → K) ≠ 0 := by
  classical
  intro h
  have hi := congrFun h i
  simp [coordinateDifference, hij] at hi

omit [Fintype ι] in

theorem not_exists_smul_swap (x d : ι → K) (hd : d ≠ 0)
    (hx : ¬ ∃ a : K, x = a • d) : ¬ ∃ a : K, d = a • x := by
  rintro ⟨a, ha⟩
  have hapos : a ≠ 0 := by
    intro hz
    apply hd
    simpa [hz] using ha
  apply hx
  refine ⟨a⁻¹, ?_⟩
  rw [ha, smul_smul, inv_mul_cancel₀ hapos, one_smul]

def equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ)) (i j : ι) :
    AddSubgroup L :=
  ((modularDotHom q (coordinateDifference i j)).comp L.subtype).ker

@[simp] theorem mem_equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ))
    (i j : ι) (v : L) :
    v ∈ equalCoordinateSubgroup q L i j ↔
      (((v : ι → ℤ) i : ℤ) : ZMod q) = (((v : ι → ℤ) j : ℤ) : ZMod q) := by
  change dotProduct (coordinateDifference i j)
    (fun a => (((v : ι → ℤ) a : ℤ) : ZMod q)) = 0 ↔ _
  rw [coordinateDifference_dot, sub_eq_zero]

theorem equalCoordinateSubgroup_index (q : ℕ) [Fact q.Prime]
    (x : ι → ZMod q) (hx : x ≠ 0) (i j : ι) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, x = a • coordinateDifference i j)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ a, ((w : ι → ℤ) a : ZMod q) = v a) :
    (equalCoordinateSubgroup q L i j).index = q := by
  exact modular_equation_index q x (coordinateDifference i j) hx
    (not_exists_smul_swap x (coordinateDifference i j)
      (coordinateDifference_ne_zero hij) hspan) L hL

end Problem355.PlaneFunctional

end

end OAI
end

section -- MOD PLANEROWTRANSPORT
namespace OAI

noncomputable section

namespace Problem355.PlaneRowTransport

open Matrix IntegralPlaneLattice

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

abbrev PlaneMatrices (x : Fin 3 → ℤ) := {A : IntMatrix // A *ᵥ x = 0}

def rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) : lattice x :=
  ⟨⟨castVec (A.val i), by
    change realDot x (castVec (A.val i)) = 0
    rw [realDot_castVec]
    have hi : A.val i ⬝ᵥ x = 0 := congrFun A.property i
    rw [dotProduct_comm] at hi
    exact_mod_cast hi⟩, castVec_mem _⟩

@[simp] theorem rows_coordinate (x : Fin 3 → ℤ) (A : PlaneMatrices x)
    (i j : Fin 3) : (((rows x A i : lattice x) : plane x) : Ambient) j =
      (A.val i j : ℝ) := rfl

theorem rows_injective (x : Fin 3 → ℤ) : Function.Injective (rows x) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hc := congrArg (fun f : Fin 3 → lattice x =>
    (((f i : lattice x) : plane x) : Ambient) j) h
  change (A.val i j : ℝ) = (B.val i j : ℝ) at hc
  exact_mod_cast hc

theorem linearIndependent_of_minor_ne_zero (u v : Ambient) (s t : Fin 3)
    (hminor : u s * v t - u t * v s ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hv
    have hv' : v = 0 := hv
    apply hminor
    simp [hv']
  · intro a ha
    have ha' : a • v = u := ha
    have hs := congrArg (fun w : Ambient => w s) ha'
    have ht := congrArg (fun w : Ambient => w t) ha'
    change a * v s = u s at hs
    change a * v t = u t at ht
    apply hminor
    rw [← hs, ← ht]
    ring

theorem rows_pair_linearIndependent_of_minor
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rows x A i : plane x), (rows x A j : plane x)] := by
  have hm : castVec (A.val i) s * castVec (A.val j) t -
      castVec (A.val i) t * castVec (A.val j) s ≠ 0 := by
    simp only [castVec_apply]
    exact_mod_cast hminor
  apply LinearIndependent.of_comp (plane x).subtype
  convert linearIndependent_of_minor_ne_zero (castVec (A.val i))
    (castVec (A.val j)) s t hm using 1
  ext a
  fin_cases a <;> rfl

theorem rows_span_eq_top_of_minor
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  have hlin := rows_pair_linearIndependent_of_minor x A i j s t hminor
  have hspan := hlin.span_eq_top_of_card_eq_finrank
    (by simpa using (plane_finrank x z hz).symm)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  rintro v ⟨a, rfl⟩
  fin_cases a
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

@[simp] theorem norm_rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) :
    ‖rows x A i‖ = ‖castVec (A.val i)‖ := rfl

theorem norm_rows_le_of_coordinate_bounds
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ j, |(A.val i j : ℝ)| ≤ R) :
    ‖rows x A i‖ ≤ Real.sqrt 3 * R := by
  rw [norm_rows]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ j, ‖(castVec (A.val i)).ofLp j‖ ^ 2 ≤ ∑ _j : Fin 3, R ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ (norm_nonneg _) hR).mpr
      simpa only [Real.norm_eq_abs, castVec, WithLp.ofLp_toLp] using hA j
    _ = 3 * R ^ 2 := by simp

theorem card_rows_image (x : Fin 3 → ℤ) (S : Finset (PlaneMatrices x)) :
    (S.image (rows x)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rows_injective x)

def projectedColumn (A : IntMatrix) (j : Fin 3) : ℝ × ℝ :=
  ((A 0 j : ℝ) / (A 2 j : ℝ), (A 1 j : ℝ) / (A 2 j : ℝ))

theorem exists_minor_of_projected_columns_ne
    (A : IntMatrix) (s t : Fin 3)
    (hs : A 2 s ≠ 0) (ht : A 2 t ≠ 0)
    (hne : projectedColumn A s ≠ projectedColumn A t) :
    ∃ i : Fin 3, i ≠ 2 ∧ A i s * A 2 t - A i t * A 2 s ≠ 0 := by
  by_contra h
  push Not at h
  have h₀ := sub_eq_zero.mp (h 0 (by decide))
  have h₁ := sub_eq_zero.mp (h 1 (by decide))
  have hsR : (A 2 s : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (A 2 t : ℝ) ≠ 0 := by exact_mod_cast ht
  apply hne
  apply Prod.ext
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₀
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₁

theorem rows_span_eq_top_of_projected_columns_ne
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : projectedColumn A.val s ≠ projectedColumn A.val t) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  obtain ⟨i, _, hi⟩ := exists_minor_of_projected_columns_ne A.val s t hs ht hne
  exact rows_span_eq_top_of_minor x z hz A i 2 s t hi

theorem norm_rows_le_four_mul
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rows x A i‖ ≤ 4 * N := by
  have hrow := norm_rows_le_of_coordinate_bounds x A i (by positivity) hA
  have hsqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hm := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2 * N by positivity)
  exact hrow.trans (by nlinarith)

abbrev MatricesIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :=
  {A : PlaneMatrices x // ∀ i, (rows x A i : plane x) ∈ Γ}

def rowsIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) : Γ :=
  ⟨(rows x A.val i : plane x), A.property i⟩

@[simp] theorem rowsIn_coe (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) :
    (rowsIn x Γ A i : plane x) = (rows x A.val i : plane x) := rfl

theorem rowsIn_injective (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :
    Function.Injective (rowsIn x Γ) := by
  intro A B h
  apply Subtype.ext
  apply rows_injective x
  funext i
  apply Subtype.ext
  exact congrArg (fun f : Fin 3 → Γ => (f i : plane x)) h

theorem card_rowsIn_image (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (S : Finset (MatricesIn x Γ)) :
    (S.image (rowsIn x Γ)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rowsIn_injective x Γ)

end Problem355.PlaneRowTransport

end

end OAI
end

section -- MOD CROSSNORMAL
namespace OAI

namespace Problem355.CrossNormal

open Matrix
open scoped Matrix
open PrimitiveNormal

lemma toEuclidean_zsmul (g : ℤ) (w : Vector) :
    toEuclidean (g • w) = (g : ℝ) • toEuclidean w := by
  ext i
  simp [PrimitiveNormal.toEuclidean, Pi.smul_apply, smul_eq_mul]

theorem norm_cross_le (u v : Vector) :
    ‖toEuclidean (u ⨯₃ v)‖ ≤ ‖toEuclidean u‖ * ‖toEuclidean v‖ := by
  let d : ℝ := ∑ i : Fin 3, (u i : ℝ) * (v i : ℝ)
  have hlagrange : ‖toEuclidean (u ⨯₃ v)‖ ^ 2 + d ^ 2 =
      ‖toEuclidean u‖ ^ 2 * ‖toEuclidean v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    simp [PrimitiveNormal.toEuclidean, d, Fin.sum_univ_three, cross_apply]
    ring
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    ‖toEuclidean (u ⨯₃ v)‖ ^ 2 ≤
        ‖toEuclidean u‖ ^ 2 * ‖toEuclidean v‖ ^ 2 := by nlinarith [sq_nonneg d]
    _ = (‖toEuclidean u‖ * ‖toEuclidean v‖) ^ 2 := by ring

theorem norm_le_of_positive_factor {v w : Vector} {g : ℤ}
    (hg : 0 < g) (hscale : v = g • w) : ‖toEuclidean w‖ ≤ ‖toEuclidean v‖ := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [hscale, toEuclidean_zsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hgR]
  nlinarith [norm_nonneg (toEuclidean w)]

theorem determinant_eq_factor_dot {u v w : Vector} {g : ℤ}
    (hscale : u ⨯₃ v = g • w) (x : Vector) :
    Matrix.det ![x, u, v] = g * (x ⬝ᵥ w) := by
  rw [← triple_product_eq_det, hscale, dotProduct_smul, smul_eq_mul]

theorem determinant_eq_iff_difference_dot_zero {u v w : Vector} {g : ℤ}
    (hg : g ≠ 0) (hscale : u ⨯₃ v = g • w) (x z : Vector) :
    Matrix.det ![x, u, v] = Matrix.det ![z, u, v] ↔ (x - z) ⬝ᵥ w = 0 := by
  rw [determinant_eq_factor_dot hscale, determinant_eq_factor_dot hscale,
    sub_dotProduct, sub_eq_zero]
  constructor
  · exact mul_left_cancel₀ hg
  · intro h
    rw [h]

theorem exists_bounded_primitive_cross_factor (u v : Vector) (huv : u ⨯₃ v ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ w : Vector, IsPrimitive w ∧ u ⨯₃ v = g • w ∧
      u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 ∧
      ‖toEuclidean w‖ ≤ ‖toEuclidean u‖ * ‖toEuclidean v‖ ∧
      (∀ x z : Vector, Matrix.det ![x, u, v] = Matrix.det ![z, u, v] ↔
        (x - z) ⬝ᵥ w = 0) := by
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (u ⨯₃ v) huv
  have horth (x : Vector) (hx : x ⬝ᵥ u ⨯₃ v = 0) : x ⬝ᵥ w = 0 := by
    rw [hscale, dotProduct_smul, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt hg)
  refine ⟨g, hg, w, hw, hscale, horth u (dot_self_cross u v),
    horth v (dot_cross_self u v), ?_, ?_⟩
  · exact (norm_le_of_positive_factor hg hscale).trans (norm_cross_le u v)
  · exact determinant_eq_iff_difference_dot_zero (ne_of_gt hg) hscale

end Problem355.CrossNormal

end OAI
end

section -- MOD PROPORTIONALPAIRS
namespace OAI

open Finset

noncomputable section

namespace Problem355.ProportionalPairs

theorem proportional_parameter (a b x y : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hx : x < a) (hxy : a * y = b * x) :
    ∃ k < Nat.gcd a b,
      x = (a / Nat.gcd a b) * k ∧ y = (b / Nat.gcd a b) * k := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbg : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hap : 0 < a / g := by nlinarith
  have hxy' : (a / g) * y = (b / g) * x := by
    apply Nat.mul_left_cancel hg
    simpa only [← mul_assoc, hag, hbg] using hxy
  have hd : a / g ∣ x :=
    (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      ⟨y, hxy'.symm⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, hk, ?_⟩
  · nlinarith
  · apply Nat.mul_left_cancel hap
    rw [hxy', hk]
    ring

theorem card_coordinate_pairs_le_gcd (N a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hNa : N ≤ a) :
    ((range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1).card ≤
      Nat.gcd a b := by
  let S := (range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1
  let g := Nat.gcd a b
  let f : ℕ × ℕ → ℕ := fun p => p.1 / (a / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hap : 0 < a / g := by nlinarith
  have hparam (p : ℕ × ℕ) (hp : p ∈ S) :
      ∃ k < g, p.1 = (a / g) * k ∧ p.2 = (b / g) * k := by
    have hp' := mem_filter.mp hp
    have hxp := mem_range.mp (mem_product.mp hp'.1).1
    exact proportional_parameter a b p.1 p.2 ha hb (lt_of_lt_of_le hxp hNa) hp'.2
  have hf (p : ℕ × ℕ) (hp : p ∈ S) : f p < g := by
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    simpa only [f, hx, Nat.mul_div_right _ hap] using hk
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    obtain ⟨l, hl, qx, qy⟩ := hparam q hq
    have hkl : k = l := by
      simpa only [f, hx, qx, Nat.mul_div_right _ hap] using hpq
    apply Prod.ext <;> simp_all
  simpa only [card_range] using
    (Finset.card_le_card_of_injOn f (fun p hp => mem_range.mpr (hf p hp)) hinj)

theorem sum_gcd_sq_le_cube_of_subset (M : ℕ) (H : Finset ℕ)
    (hH : H ⊆ Ico 1 (M + 1)) :
    (∑ a ∈ H, ∑ b ∈ H, Nat.gcd a b ^ 2) ≤ M ^ 3 := by
  calc
    _ ≤ ∑ a ∈ H, ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 := by
      exact sum_le_sum fun a _ => sum_le_sum_of_subset hH
    _ ≤ ∑ a ∈ Ico 1 (M + 1), ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 :=
      sum_le_sum_of_subset hH
    _ ≤ M ^ 3 := by
      have heq : Ico 1 (M + 1) = Ioc 0 M := by
        ext a
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [heq]
      exact GcdPairCount.sum_gcd_sq_le_cube M

def coordinatePairs (N a b : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => a * p.2 = b * p.1

def proportionalPairParameters (N : ℕ) : Finset (Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Ico N (2 * N)).sigma fun a =>
    (Ico N (2 * N)).sigma fun b => coordinatePairs N a b ×ˢ coordinatePairs N a b

theorem card_proportionalPairParameters_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairParameters N).card ≤ 8 * N ^ 3 := by
  have hH : Ico N (2 * N) ⊆ Ico 1 (2 * N + 1) := by
    intro a ha
    simp only [mem_Ico] at ha ⊢
    omega
  calc
    _ = ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N),
        (coordinatePairs N a b).card ^ 2 := by
      simp only [proportionalPairParameters, card_sigma, card_product, pow_two]
    _ ≤ ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N), Nat.gcd a b ^ 2 := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply Nat.pow_le_pow_left
      exact card_coordinate_pairs_le_gcd N a b
        (lt_of_lt_of_le hN (mem_Ico.mp ha).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hb).1) (mem_Ico.mp ha).1
    _ ≤ (2 * N) ^ 3 := sum_gcd_sq_le_cube_of_subset (2 * N) _ hH
    _ = 8 * N ^ 3 := by ring

abbrev NatColumn := (ℕ × ℕ) × ℕ

def columnBox (N : ℕ) : Finset NatColumn :=
  (range N ×ˢ range N) ×ˢ Ico N (2 * N)

def Proportional (u v : NatColumn) : Prop :=
  u.2 * v.1.1 = v.2 * u.1.1 ∧ u.2 * v.1.2 = v.2 * u.1.2

instance (u v : NatColumn) : Decidable (Proportional u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

def proportionalPairs (N : ℕ) : Finset (NatColumn × NatColumn) :=
  (columnBox N ×ˢ columnBox N).filter fun p => Proportional p.1 p.2

theorem card_proportionalPairs_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairs N).card ≤ 8 * N ^ 3 := by
  let f : NatColumn × NatColumn → Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ) :=
    fun p => ⟨p.1.2, p.2.2, (p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2)⟩
  have hf : Set.MapsTo f ↑(proportionalPairs N) ↑(proportionalPairParameters N) := by
    intro p hp
    change p ∈ proportionalPairs N at hp
    change f p ∈ proportionalPairParameters N
    have hfilter := Finset.mem_filter.mp hp
    have hpairs := Finset.mem_product.mp hfilter.1
    have hleft := Finset.mem_product.mp hpairs.1
    have hright := Finset.mem_product.mp hpairs.2
    have hleftCoords := Finset.mem_product.mp hleft.1
    have hrightCoords := Finset.mem_product.mp hright.1
    simp only [f, proportionalPairParameters, mem_sigma, mem_product,
      coordinatePairs, mem_filter]
    exact ⟨hleft.2, hright.2,
      ⟨⟨hleftCoords.1, hrightCoords.1⟩, hfilter.2.1⟩,
      ⟨⟨hleftCoords.2, hrightCoords.2⟩, hfilter.2.2⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨px, py⟩, pz⟩, ⟨⟨qx, qy⟩, qz⟩⟩
      ⟨⟨⟨rx, ry⟩, rz⟩, ⟨⟨sx, sy⟩, sz⟩⟩ h
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h ⊢
    tauto
  exact (card_le_card_of_injOn f hf hinj.injOn).trans
    (card_proportionalPairParameters_le N hN)

def project (u : NatColumn) : ℝ × ℝ :=
  ((u.1.1 : ℝ) / u.2, (u.1.2 : ℝ) / u.2)

theorem project_eq_iff_proportional (u v : NatColumn) (hu : 0 < u.2) (hv : 0 < v.2) :
    project u = project v ↔ Proportional u v := by
  have hu' : (u.2 : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [project, Prod.mk.injEq, div_eq_div_iff hu' hv', Proportional]
  constructor
  · rintro ⟨hx, hy⟩
    norm_cast at hx hy
    constructor <;> nlinarith
  · rintro ⟨hx, hy⟩
    constructor
    · exact_mod_cast (show u.1.1 * v.2 = v.1.1 * u.2 by nlinarith)
    · exact_mod_cast (show u.1.2 * v.2 = v.1.2 * u.2 by nlinarith)

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N) :
    ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2).card ≤
      8 * N ^ 3 := by
  classical
  have heq : ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2) =
      proportionalPairs N := by
    ext p
    simp only [mem_filter, proportionalPairs]
    constructor
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mp he⟩
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mpr he⟩
  rw [heq]
  exact card_proportionalPairs_le N hN

theorem card_equal_projection_pairs_le_of_subset (N : ℕ) (hN : 0 < N)
    (U V : Finset NatColumn) (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  exact (card_le_card (filter_subset_filter _ (product_subset_product hU hV))).trans
    (card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset NatColumn)
    (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le_of_subset N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

end Problem355.ProportionalPairs

end

end OAI
end

section -- MOD BADTRIPLEAVERAGE
namespace OAI

namespace Problem355.Sampling

open Finset

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Ω]

theorem bad_triple_average_le
    (weight D probability : α → α → α → Ω → ℝ)
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ M)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * D a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
        (Fintype.card α : ℝ) ^ 3 ≤ 3 * A * M / (Fintype.card α : ℝ) := by
  have hbound (a b c : α) :
      (∑ ω, weight a b c ω * probability a b c ω) ≤ A * M := by
    by_cases hrep : a = b ∨ a = c ∨ b = c
    · calc
        (∑ ω, weight a b c ω * probability a b c ω) ≤
            ∑ ω, weight a b c ω * (A * D a b c ω) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hbad a b c ω hrep) (hweight a b c ω)
        _ = A * (∑ ω, weight a b c ω * D a b c ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          ring
        _ ≤ A * M := mul_le_mul_of_nonneg_left (hmoment a b c) hA
    · have hab : a ≠ b := fun h => hrep (Or.inl h)
      have hac : a ≠ c := fun h => hrep (Or.inr (Or.inl h))
      have hbc : b ≠ c := fun h => hrep (Or.inr (Or.inr h))
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hA hM
  have h := average_repeated_labels_le
    (fun a b c => ∑ ω, weight a b c ω * probability a b c ω)
    (A * M) (mul_nonneg hA hM) hbound (by
      intro a b c hab hac hbc
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero])
  simpa only [mul_assoc] using h

theorem bad_triple_average_le_six
    (weight D probability : α → α → α → Ω → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ 2)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * D a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
        (Fintype.card α : ℝ) ^ 3 ≤ 6 * A / (Fintype.card α : ℝ) := by
  have h := bad_triple_average_le weight D probability A 2 hA (by norm_num)
    hweight hmoment hzero hbad
  convert h using 1
  ring

theorem lifting_weighted_count_bound
    {h N D E orbit c₀ C L mass : ℝ}
    (hh : 0 < h) (hN : 0 < N) (hD : 0 < D) (hE : 0 < E)
    (ho : 0 < orbit) (hc₀ : 0 < c₀)
    (hmass : 0 ≤ mass)
    (horbit : c₀ * h ^ 8 / (D ^ 3 * E ^ 2) ≤ orbit)
    (hcount : mass ≤ C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :
    h ^ 9 / (N ^ 9 * orbit) * mass ≤
      (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
  have hinv : 1 / orbit ≤ (D ^ 3 * E ^ 2) / (c₀ * h ^ 8) := by
    apply (div_le_div_iff₀ ho (by positivity)).2
    have hl := (div_le_iff₀ (by positivity : 0 < D ^ 3 * E ^ 2)).1 horbit
    simpa only [one_mul, mul_one, mul_comm] using hl
  calc
    h ^ 9 / (N ^ 9 * orbit) * mass = (h ^ 9 / N ^ 9) * (1 / orbit) * mass := by
      ring
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) * mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by positivity)) hmass
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) *
        (C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
      field_simp

theorem bad_triple_average_of_lifting_bounds
    (weight D E orbit mass probability : α → α → α → Ω → ℝ)
    {h N c₀ C L : ℝ} (hh : 0 < h) (hN : 0 < N) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hD : ∀ a b c ω, 0 < D a b c ω)
    (hE : ∀ a b c ω, 0 < E a b c ω)
    (ho : ∀ a b c ω, 0 < orbit a b c ω)
    (hmass : ∀ a b c ω, 0 ≤ mass a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ 2)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (horbit : ∀ a b c ω, c₀ * h ^ 8 /
      ((D a b c ω) ^ 3 * (E a b c ω) ^ 2) ≤ orbit a b c ω)
    (hcount : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      mass a b c ω ≤ C * L ^ 2 * N ^ 6 /
        ((D a b c ω) ^ 2 * (E a b c ω) ^ 2))
    (hlift : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ h ^ 9 / (N ^ 9 * orbit a b c ω) * mass a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
      (Fintype.card α : ℝ) ^ 3 ≤
        6 * (C / c₀) * L ^ 2 * h / (N ^ 3 * (Fintype.card α : ℝ)) := by
  have h := bad_triple_average_le_six weight D probability
    ((C / c₀) * L ^ 2 * h / N ^ 3) (by positivity)
    hweight hmoment hzero (by
      intro a b c ω hrep
      calc
        probability a b c ω ≤
            h ^ 9 / (N ^ 9 * orbit a b c ω) * mass a b c ω :=
          hlift a b c ω hrep
        _ ≤ (C / c₀) * L ^ 2 * h * D a b c ω / N ^ 3 :=
          lifting_weighted_count_bound hh hN (hD a b c ω) (hE a b c ω)
            (ho a b c ω) hc₀ (hmass a b c ω) (horbit a b c ω) (hcount a b c ω hrep)
        _ = ((C / c₀) * L ^ 2 * h / N ^ 3) * D a b c ω := by ring)
  convert h using 1
  ring

end Problem355.Sampling

end OAI
end

section -- MOD SAMPLEDELETION
namespace OAI

namespace Problem355.Alteration

noncomputable def collisionEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β) :
    Finset (Finset ι) := by
  classical
  exact (S.powersetCard 2).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧ f i = f j)

noncomputable def badTripleEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) : Finset (Finset ι) := by
  classical
  exact (S.powersetCard 3).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, ∃ k ∈ e,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ bad (f i) (f j) (f k))

theorem pair_mem_collisionEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hf : f i = f j) :
    {i, j} ∈ collisionEdges S f := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hij⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj
  · exact ⟨i, by simp, j, by simp, hij, hf⟩

theorem triple_mem_badTripleEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) {i j k : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hbad : bad (f i) (f j) (f k)) :
    {i, j, k} ∈ badTripleEdges S f bad := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,
    Finset.card_triple_eq_three_iff.mpr ⟨hij, hik, hjk⟩⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk)
  · exact ⟨i, by simp, j, by simp, k, by simp, hij, hik, hjk, hbad⟩

theorem collisionEdges_card_le {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β) :
    (collisionEdges S f).card ≤ Nat.choose S.card 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 2 S)

theorem badTripleEdges_card_le {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) :
    (badTripleEdges S f bad).card ≤ Nat.choose S.card 3 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 3 S)

theorem exists_sample_subset_avoiding {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) (n : ℕ)
    (hbudget : n + (collisionEdges S f).card + (badTripleEdges S f bad).card ≤ S.card) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧ Set.InjOn f (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f i) (f j) (f k) := by
  classical
  let F := collisionEdges S f ∪ badTripleEdges S f bad
  have hne : ∀ e ∈ F, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · have hc : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
    · have hc : e.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
  have hFcard : F.card ≤ (collisionEdges S f).card + (badTripleEdges S f bad).card :=
    Finset.card_union_le _ _
  obtain ⟨T, hTS, hcard, havoid⟩ :=
    exists_subset_card_eq_avoiding S F hne n (by omega)
  refine ⟨T, hTS, hcard, ?_, ?_⟩
  · intro i hi j hj hf
    change i ∈ T at hi
    change j ∈ T at hj
    by_contra hij
    have he : {i, j} ∈ F := Finset.mem_union_left _
      (pair_mem_collisionEdges S f (hTS hi) (hTS hj) hij hf)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj)
  · intro i hi j hj k hk hij hik hjk hbad
    have he : {i, j, k} ∈ F := Finset.mem_union_right _
      (triple_mem_badTripleEdges S f bad (hTS hi) (hTS hj) (hTS hk) hij hik hjk hbad)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk))

end Problem355.Alteration

end OAI
end

section -- MOD SHORTESTINTEGRALVECTOR
namespace OAI

namespace Problem355.IntegralMinima

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def toEuclidean (x : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

def normSq (x : ι → ℤ) : ℕ := ∑ i, (x i).natAbs ^ 2

lemma norm_sq_eq (x : ι → ℤ) :
    ‖toEuclidean x‖ ^ 2 = (normSq x : ℝ) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [toEuclidean, PiLp.toLp_apply, normSq, Nat.cast_sum, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  have habs : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (x i))
  rw [habs, sq_abs]

lemma norm_le_norm_iff (x y : ι → ℤ) :
    ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ ↔ normSq x ≤ normSq y := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  exact Nat.cast_le

theorem exists_shortest (S : Set (ι → ℤ)) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ := by
  classical
  have hex : ∃ n : ℕ, ∃ x ∈ S, normSq x = n := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨normSq x, x, hx, rfl⟩
  obtain ⟨x, hx, hn⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun y hy => (norm_le_norm_iff x y).mpr ?_⟩
  rw [hn]
  exact Nat.find_min' hex ⟨y, hy, rfl⟩

theorem one_le_norm {x : ι → ℤ} (hx : x ≠ 0) :
    1 ≤ ‖toEuclidean x‖ := by
  classical
  have hxi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hxi
  have hi_pos : 0 < (x i).natAbs := Int.natAbs_pos.mpr hi
  have hsq : 1 ≤ (x i).natAbs ^ 2 := Nat.pow_pos hi_pos
  have hsum : (x i).natAbs ^ 2 ≤ normSq x := by
    exact Finset.single_le_sum (f := fun j => (x j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnormSq : (1 : ℝ) ≤ normSq x := by exact_mod_cast hsq.trans hsum
  have hnorm := norm_sq_eq x
  nlinarith [norm_nonneg (toEuclidean x)]

theorem exists_shortest_outside (S : Set (ι → ℤ))
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (h : ∃ x ∈ S, toEuclidean x ∉ W) :
    ∃ x ∈ S, toEuclidean x ∉ W ∧ 1 ≤ ‖toEuclidean x‖ ∧
      ∀ y ∈ S, toEuclidean y ∉ W → ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ := by
  obtain ⟨x, hx, hmin⟩ := exists_shortest
    {x ∈ S | toEuclidean x ∉ W} h
  have hne : x ≠ 0 := by
    intro hzero
    apply hx.2
    have hz : toEuclidean x = 0 := by
      ext i
      simp [toEuclidean, hzero]
    rw [hz]
    exact W.zero_mem
  exact ⟨x, hx.1, hx.2, one_le_norm hne, fun y hy hW => hmin y ⟨hy, hW⟩⟩

theorem exists_shortest_outside_of_independent
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Set (ι → ℤ)) (f : α → ι → ℤ)
    (hfmem : ∀ i, f i ∈ S)
    (hfind : LinearIndependent ℝ (fun i => toEuclidean (f i)))
    (w : β → EuclideanSpace ℝ ι)
    (hcard : Fintype.card β < Fintype.card α)
    (R : ℝ) (hR : ∀ i, ‖toEuclidean (f i)‖ ≤ R) :
    ∃ x ∈ S, toEuclidean x ∉ Submodule.span ℝ (Set.range w) ∧
      1 ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ R ∧
      ∀ y ∈ S, toEuclidean y ∉ Submodule.span ℝ (Set.range w) →
        ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ := by
  classical
  have hex : ∃ i, toEuclidean (f i) ∉ Submodule.span ℝ (Set.range w) := by
    by_contra! hall
    have hs : Submodule.span ℝ (Set.range (fun i => toEuclidean (f i))) ≤
        Submodule.span ℝ (Set.range w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hall i
    have hd : Fintype.card α ≤ Fintype.card β := calc
      _ = Module.finrank ℝ (Submodule.span ℝ
          (Set.range (fun i => toEuclidean (f i)))) :=
        (finrank_span_eq_card hfind).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range w)) :=
        Submodule.finrank_mono hs
      _ ≤ Fintype.card β := finrank_range_le_card w
    exact (not_le_of_gt hcard) hd
  obtain ⟨i, hi⟩ := hex
  obtain ⟨x, hx, hxout, hxone, hxmin⟩ := exists_shortest_outside S
    (Submodule.span ℝ (Set.range w)) ⟨f i, hfmem i, hi⟩
  exact ⟨x, hx, hxout, hxone, (hxmin (f i) (hfmem i) hi).trans (hR i), hxmin⟩

theorem shortest_kernel_has_bezout {κ : Type*}
    (A : Matrix κ ι ℤ) (x : ι → ℤ) (hx : x ≠ 0)
    (hAx : A.mulVec x = 0)
    (hmin : ∀ y : ι → ℤ, y ≠ 0 → A.mulVec y = 0 →
      ‖toEuclidean x‖ ≤ ‖toEuclidean y‖) :
    ∃ z : ι → ℤ, ∑ i, x i * z i = 1 := by
  obtain ⟨g, y, z, hg, hxy, hyz, _, hzero, hAy⟩ :=
    PrimitiveVector.exists_factorization_mem_ker A x hx hAx
  have hyne : y ≠ 0 := by
    intro hy
    apply hx
    funext i
    rw [hxy i]
    simp [hy]
  have heq : toEuclidean x = (g : ℝ) • toEuclidean y := by
    ext i
    simp only [toEuclidean, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hxy i, Int.cast_mul]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hnorm := hmin y hyne hAy
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hgR] at hnorm
  have hypos : 0 < ‖toEuclidean y‖ := lt_of_lt_of_le zero_lt_one (one_le_norm hyne)
  have hgleR : (g : ℝ) ≤ 1 := by nlinarith
  have hgle : g ≤ 1 := by exact_mod_cast hgleR
  have hgone : g = 1 := by omega
  refine ⟨z, ?_⟩
  simpa only [hxy, hgone, one_mul] using hyz

end Problem355.IntegralMinima

end OAI
end

section -- MOD SPECIALNORMALS
namespace OAI

namespace Problem355.SpecialNormals

variable {ι : Type*} [DecidableEq ι]

theorem outside_coordinate_zero {R : Type*} [CommRing R]
    (v : ι → R) (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hv : v ∈ Submodule.span R {Pi.single i (1 : R) - Pi.single j 1}) :
    v k = 0 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  have hk := congrFun ha k
  simpa [hki, hkj, Ne.symm hki, Ne.symm hkj] using hk.symm

theorem outside_coordinate_dvd (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (q : ℤ) ∣ x k := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x k) q).mp
    (outside_coordinate_zero _ i j k hki hkj hx)

theorem modulus_le_outside_natAbs (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    q ≤ (x k).natAbs := by
  simpa using Int.natAbs_le_of_dvd_ne_zero
    (outside_coordinate_dvd q x i j k hki hkj hx) hxk

theorem half_modulus_lt_shell (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (R : ℝ) (hR : ((x k).natAbs : ℝ) < 2 * R) :
    (q : ℝ) / 2 < R := by
  have hq : (q : ℝ) ≤ (x k).natAbs := by
    exact_mod_cast modulus_le_outside_natAbs q x i j k hki hkj hxk hx
  linarith

theorem card_difference_line {q : ℕ} [Fact q.Prime]
    {i j : ι} (hij : i ≠ j) :
    Nat.card (Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)}) = q := by
  have hd : (Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp [hij] at hi
  rw [← Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton (ZMod q)
    (ι → ZMod q) _ hd).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem card_le_modulus_mul_fiber_bound [Fintype ι]
    {q : ℕ} [Fact q.Prime] {i j : ι} (hij : i ≠ j)
    (S : Finset (ι → ℤ)) (M : ℕ)
    (hS : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (hbound : ∀ y : ι → ZMod q,
      (S.filter fun x => (fun t => (x t : ZMod q)) = y).card ≤ M) :
    S.card ≤ q * M := by
  classical
  let L : Set (ι → ZMod q) :=
    ↑(Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)})
  have hcard : L.toFinset.card = q := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact card_difference_line hij
  by_contra hn
  have hlt : L.toFinset.card * M < S.card := by
    rw [hcard]
    exact lt_of_not_ge hn
  obtain ⟨y, hy, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := L.toFinset) (f := fun x => fun t => (x t : ZMod q))
      (fun x hx => Set.mem_toFinset.mpr (hS x hx)) hlt
  exact (not_lt_of_ge (hbound y)) hlarge

theorem card_exceptional_normals_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · simp [hS]
  have hheight : (x k).natAbs ≤ R := by
    have h := abs_le.mpr (hbox x hx k)
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hqR : q ≤ R :=
    (modulus_le_outside_natAbs q x i j k hki hkj (hnonzero x hx) (hline x hx)).trans hheight
  apply LatticeResidues.card_modular_line_mul_sq_le S R q hq hqR
    (Pi.single i 1 - Pi.single j 1) hbox
  intro y hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline y hy)
  refine ⟨a, fun t => ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun ha t).symm

theorem card_exceptional_normals_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (S.card : ℝ) ≤ 64 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  apply (le_div_iff₀ (sq_pos_of_pos hqpos)).mpr
  have h := card_exceptional_normals_mul_sq_le S R q hq i j k hki hkj hbox hnonzero hline
  have hreal : (S.card : ℝ) * (q : ℝ) ^ 2 ≤ (4 * (R : ℝ)) ^ 3 := by
    exact_mod_cast h
  nlinarith

end Problem355.SpecialNormals

end OAI
end

section -- MOD AUXILIARYWEIGHTS
namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

open scoped Classical

section Families

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

theorem card_families_mem_le (Q : (ι → V) → Prop) (S : Finset V) :
    Fintype.card {p : {v : ι → V // Q v} // ∀ i, p.1 i ∈ S} ≤
      S.card ^ Fintype.card ι := by
  let f : {p : {v : ι → V // Q v} // ∀ i, p.1 i ∈ S} → (ι → S) :=
    fun p i => ⟨p.1.1 i, p.2 i⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hpq i)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fun, Fintype.card_coe] using h

end Families

section Affine

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev AffineFamily (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {p : ι → V // AffineIndependent K p}

theorem affine_family_probability_le [Fintype V] [Fintype ι] [Nonempty ι]
    [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]
    (p : AffineFamily K V ι) (S : Finset V) (A : Finset (V ≃ᵃ[K] V))
    (hA : A.Nonempty) (hsize : Fintype.card (V ≃ᵃ[K] V) ≤ 2 * A.card) :
    ((A.filter (fun e => ∀ i, e (p.1 i) ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
  classical
  let T : Finset (AffineFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.restricted_smul_probability p T A hA hsize
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (AffineIndependent K) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    ((A.filter (fun e => ∀ i, e (p.1 i) ∈ S)).card : ℝ) / A.card ≤
        2 * ((T.card : ℝ) / Fintype.card (AffineFamily K V ι)) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.affineTuple_smul_apply] using h
    _ ≤ 2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
      rw [Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hTr (by positivity)) (by norm_num)

end Affine

section AffineInverse

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem affine_family_inverse_probability_le [Fintype V] [Fintype ι] [Nonempty ι]
    [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]
    (p : AffineFamily K V ι) (S : Finset V) (A : Finset (V ≃ᵃ[K] V))
    (hA : A.Nonempty) (hsize : Fintype.card (V ≃ᵃ[K] V) ≤ 2 * A.card) :
    ((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
  classical
  let T : Finset (AffineFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.restricted_inv_smul_probability p T A hA hsize
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (AffineIndependent K) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    _ ≤ 2 * ((T.card : ℝ) / Fintype.card (AffineFamily K V ι)) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.affineTuple_smul_apply, AffineEquiv.inv_def] using h
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hTr (by positivity)) (by norm_num)

end AffineInverse

section Linear

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev LinearFamily (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {p : ι → V // LinearIndependent K p}

theorem linear_family_probability_le [Fintype V] [Fintype ι]
    [DecidableEq V] [Fintype (V ≃ₗ[K] V)]
    (p : LinearFamily K V ι) (S : Finset V) :
    ((Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S)).card : ℝ) /
        Fintype.card (V ≃ₗ[K] V) ≤
      (S.card : ℝ) ^ Fintype.card ι / Nat.card (LinearFamily K V ι) := by
  classical
  let T : Finset (LinearFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.smul_probability (G := V ≃ₗ[K] V) p T
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (fun p : ι → V => LinearIndependent K p) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    _ = (T.card : ℝ) / Fintype.card (LinearFamily K V ι) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.linearTuple_smul_apply] using h
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card]
      exact div_le_div_of_nonneg_right hTr (by positivity)

open scoped Pointwise in
theorem linear_family_inverse_probability_le [Fintype V] [Fintype ι]
    [DecidableEq V] [Fintype (V ≃ₗ[K] V)]
    (p : LinearFamily K V ι) (S : Finset V) :
    ((Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
        Fintype.card (V ≃ₗ[K] V) ≤
      (S.card : ℝ) ^ Fintype.card ι / Nat.card (LinearFamily K V ι) := by
  classical
  have hc :
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e.symm (p.1 i) ∈ S)).card =
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S)).card := by
    rw [← Finset.card_inv
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S))]
    congr 1
    ext e
    simp
  rw [hc]
  exact linear_family_probability_le p S

end Linear

section Normalization

theorem cubic_space_denominators {q : ℝ} (hq : 2 ≤ q) :
    0 < q ^ 3 - 1 ∧ 0 < q ^ 3 - q ∧
      q ^ 3 ≤ 2 * (q ^ 3 - 1) ∧
      (q ^ 3) ^ 2 ≤ 4 * ((q ^ 3 - 1) * (q ^ 3 - q)) ∧
      (q ^ 3) ^ 3 ≤ 4 * (q ^ 3 * ((q ^ 3 - 1) * (q ^ 3 - q))) := by
  have hq0 : 0 ≤ q := by linarith
  have hsq : 4 ≤ q ^ 2 := by nlinarith [sq_nonneg (q - 2)]
  have hcub : 4 * q ≤ q ^ 3 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hsq)]
  have hQ : 0 ≤ q ^ 3 := by positivity
  have h1 : q ^ 3 ≤ 2 * (q ^ 3 - 1) := by nlinarith
  have h2 : q ^ 3 ≤ 2 * (q ^ 3 - q) := by nlinarith
  have hp : (q ^ 3) ^ 2 ≤ 4 * ((q ^ 3 - 1) * (q ^ 3 - q)) := by
    have h := mul_le_mul h1 h2 hQ (by nlinarith : 0 ≤ 2 * (q ^ 3 - 1))
    nlinarith
  refine ⟨by nlinarith, by nlinarith, h1, hp, ?_⟩
  have h := mul_le_mul_of_nonneg_left hp hQ
  nlinarith

theorem affine_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ 2 * s ^ 3 / D) (hden : Q ^ 3 ≤ C * D) :
    (Q / s) ^ 3 * p ≤ 2 * C := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s ^ 3 / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * Q ^ 3 / D := by field_simp
    _ ≤ 2 * C := by
      apply (div_le_iff₀ hD).2
      nlinarith

theorem pair_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ s ^ 2 / D) (hden : Q ^ 2 ≤ C * D) :
    (Q / s) ^ 3 * p ≤ C * (Q / s) := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (s ^ 2 / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Q / s) * (Q ^ 2 / D) := by field_simp
    _ ≤ (Q / s) * C := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hD).2 hden) (by positivity)
    _ = C * (Q / s) := mul_comm _ _

theorem singleton_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ s / D) (hden : Q ≤ C * D) :
    (Q / s) ^ 3 * p ≤ C * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (s / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Q / s) ^ 2 * (Q / D) := by field_simp
    _ ≤ (Q / s) ^ 2 * C := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hD).2 hden) (by positivity)
    _ = C * (Q / s) ^ 2 := mul_comm _ _

theorem affine_weight_le_eight {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 3 /
      (q ^ 3 * ((q ^ 3 - 1) * (q ^ 3 - q)))) :
    (q ^ 3 / s) ^ 3 * p ≤ 8 := by
  obtain ⟨h1, h2, -, -, hden⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  convert (affine_weight_le (by positivity) hs (by positivity) hp hden) using 1 ; norm_num

theorem pair_weight_le_four {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ s ^ 2 / ((q ^ 3 - 1) * (q ^ 3 - q))) :
    (q ^ 3 / s) ^ 3 * p ≤ 4 * (q ^ 3 / s) := by
  obtain ⟨h1, h2, -, hden, -⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  exact pair_weight_le (by positivity) hs (by positivity) hp hden

theorem singleton_weight_le_two {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ s / (q ^ 3 - 1)) :
    (q ^ 3 / s) ^ 3 * p ≤ 2 * (q ^ 3 / s) ^ 2 := by
  obtain ⟨h1, -, hden, -, -⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  exact singleton_weight_le (by positivity) hs h1 hp hden

end Normalization

section FiniteFieldWeights

variable {K : Type*} [Field K] [Fintype K]

theorem affine_triple_weight_le_eight
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (p : AffineFamily K (Fin 3 → K) (Fin 3))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤ 8 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hcard :
      (Nat.card (AffineFamily K (Fin 3 → K) (Fin 3)) : ℝ) =
        (Fintype.card K : ℝ) ^ 3 *
          (((Fintype.card K : ℝ) ^ 3 - 1) *
            ((Fintype.card K : ℝ) ^ 3 - Fintype.card K)) := by
    change (Nat.card {p : Fin 3 → (Fin 3 → K) // AffineIndependent K p} : ℝ) = _
    rw [IndependentTupleCard.card_affineIndependent_triples K]
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hqpow,
      Nat.cast_pow, Nat.cast_one, mul_assoc]
  simp only [Fintype.card_fin, hcard] at hp
  apply affine_weight_le_eight (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem linear_pair_weight_le_four
    [Fintype ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))]
    (p : LinearFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((Finset.univ.filter (fun e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) =>
        ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
          Fintype.card ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := linear_family_inverse_probability_le p S
  have hcard :
      (Nat.card (LinearFamily K (Fin 3 → K) (Fin 2)) : ℝ) =
        ((Fintype.card K : ℝ) ^ 3 - 1) *
          ((Fintype.card K : ℝ) ^ 3 - Fintype.card K) := by
    change (Nat.card {p : Fin 2 → (Fin 3 → K) // LinearIndependent K p} : ℝ) = _
    rw [IndependentTupleCard.card_independent_pairs K]
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hqpow,
      Nat.cast_pow, Nat.cast_one]
  simp only [Fintype.card_fin, hcard] at hp
  apply pair_weight_le_four (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 ; ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem nonzero_vector_weight_le_two
    [Fintype ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))]
    (x : Fin 3 → K) (hx : x ≠ 0)
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((Finset.univ.filter (fun e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) =>
        e.symm x ∈ S)).card : ℝ) /
          Fintype.card ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : LinearFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, linearIndependent_unique_iff.mpr hx⟩
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h1 : 1 ≤ Fintype.card K ^ 3 :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hp := linear_family_inverse_probability_le p S
  have hcard :
      (Nat.card (LinearFamily K (Fin 3 → K) (Fin 1)) : ℝ) =
        (Fintype.card K : ℝ) ^ 3 - 1 := by
    change (Nat.card {p : Fin 1 → (Fin 3 → K) // LinearIndependent K p} : ℝ) = _
    rw [card_linearIndependent (by simp)]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fin.prod_univ_one, Fin.val_zero, pow_zero, Nat.cast_sub h1,
      Nat.cast_pow, Nat.cast_one]
  simp only [Fintype.card_fin, hcard, pow_one] at hp
  apply singleton_weight_le_two (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 ; ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteFieldWeights

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype V] [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]

def affineMapsWithInputShift (A : Finset V) : Finset (V ≃ᵃ[K] V) :=
  Finset.univ.filter (fun e => (AffineTripleOrbit.inputShiftEquiv e).2 ∈ A)

theorem affineMapsWithInputShift_halfDensity (A : Finset V)
    (hA : Fintype.card V ≤ 2 * A.card) :
    Fintype.card (V ≃ᵃ[K] V) ≤ 2 * (affineMapsWithInputShift (K := K) A).card := by
  classical
  have h := AffineTripleOrbit.card_affineEquiv_le_two_restricted (F := K)
    (A : Set V) (by simpa [Nat.card_eq_fintype_card] using hA)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.mem_coe, affineMapsWithInputShift] using h

theorem affineMapsWithInputShift_nonempty (A : Finset V)
    (hA : Fintype.card V ≤ 2 * A.card) :
    (affineMapsWithInputShift (K := K) A).Nonempty := by
  have h := affineMapsWithInputShift_halfDensity (K := K) A hA
  have hp : 0 < Fintype.card (V ≃ᵃ[K] V) := Fintype.card_pos
  apply Finset.card_pos.mp
  omega

theorem allowed_shift_affine_weight_le_eight
    {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (p : AffineFamily F (Fin 3 → F) (Fin 3))
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (A : Finset (Fin 3 → F))
    (hA : Fintype.card F ^ 3 ≤ 2 * A.card) :
    ((Fintype.card F : ℝ) ^ 3 / S.card) ^ 3 *
      ((((affineMapsWithInputShift (K := F) A).filter
        (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
          (affineMapsWithInputShift (K := F) A).card) ≤ 8 := by
  have hA' : Fintype.card (Fin 3 → F) ≤ 2 * A.card := by simpa using hA
  exact affine_triple_weight_le_eight p S hS (affineMapsWithInputShift A)
    (affineMapsWithInputShift_nonempty A hA')
    (affineMapsWithInputShift_halfDensity A hA')

end Problem355.AuxiliaryWeights

end

end OAI
end

section -- MOD WEIGHTEDZEROPARTITION
namespace OAI

noncomputable section

namespace Problem355.WeightedZeroPartition

open scoped BigOperators
open scoped Classical

def columnPair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

def EqualPair {F : Type*} (v : Fin 3 → (Fin 3 → F)) (p : Fin 3) : Prop :=
  v (columnPair p).1 = v (columnPair p).2

theorem affine_or_equalPair_of_cap {F : Type*} [Field F]
    (v : Fin 3 → (Fin 3 → F)) (T : Set (Fin 3 → F))
    (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p := by
  by_cases h01 : v 0 = v 1
  · exact Or.inr ⟨0, h01⟩
  by_cases h02 : v 0 = v 2
  · exact Or.inr ⟨1, h02⟩
  by_cases h12 : v 1 = v 2
  · exact Or.inr ⟨2, h12⟩
  left
  have h := (affineIndependent_iff_not_collinear_set).mpr
    (hT (v 0) (hv 0) (v 1) (hv 1) (v 2) (hv 2) h01 h02 h12)
  convert h using 1
  funext i
  fin_cases i <;> rfl

theorem sum_le_four_case_sums {α : Type*}
    (S : Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a → affine a ∨ ∃ p, equalPair p a) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter affine, W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => equalPair p a ∧ ¬ exceptional p), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ ¬ lowRank a), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ lowRank a), W a)) := by
  classical
  have hpoint (a : α) (ha : a ∈ S) :
      W a ≤ (if affine a then W a else 0) +
        ∑ p : Fin 3, if equalPair p a then W a else 0 := by
    have hnonneg (p : Fin 3) : 0 ≤ if equalPair p a then W a else 0 := by
      split_ifs <;> first | exact hW a ha | rfl
    by_cases hw : 0 < W a
    · rcases hsupport a ha hw with haf | ⟨p, hp⟩
      · simp only [ite_eq_left haf]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hnonneg p)
      · have hs := Finset.single_le_sum
          (s := Finset.univ) (f := fun p => if equalPair p a then W a else 0)
          (fun p _ => hnonneg p) (Finset.mem_univ p)
        have hs' : W a ≤ ∑ p : Fin 3, if equalPair p a then W a else 0 := by
          simpa only [ite_eq_left hp] using hs
        exact hs'.trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    · have hz : W a = 0 := le_antisymm (not_lt.mp hw) (hW a ha)
      simp [hz]
  have hsplit (p : Fin 3) (a : α) :
      (if equalPair p a then W a else 0) =
        (if equalPair p a ∧ ¬ exceptional p then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ ¬ lowRank a then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ lowRank a then W a else 0) := by
    by_cases he : equalPair p a <;> by_cases hx : exceptional p <;>
      by_cases hl : lowRank a <;> simp [he, hx, hl]
  calc
    (∑ a ∈ S, W a) ≤ ∑ a ∈ S,
        ((if affine a then W a else 0) +
          ∑ p : Fin 3, if equalPair p a then W a else 0) :=
      Finset.sum_le_sum hpoint
    _ = _ := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]

theorem shell_sum_le_of_four_case_bounds {α β : Type*}
    (X : Finset β) (S : β → Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : β → Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      affine a ∨ ∃ p, equalPair p a)
    (Caff Cadd Chigh Clow : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) ≤ Caff)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ ¬ exceptional x p), W a) ≤ Cadd)
    (hhigh : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) ≤ Chigh)
    (hlow : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a) ≤ Clow) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Chigh + Clow) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter affine, W a) +
          ∑ p : Fin 3,
            ((∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_four_case_sums (S x) W affine equalPair (exceptional x) lowRank
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Chigh + Clow) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (add_le_add (hadd p) (hhigh p)) (hlow p)
    _ = Caff + 3 * (Cadd + Chigh + Clow) := by simp; ring

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

def residueColumns (q : ℕ) (A : IntMatrix) : Fin 3 → (Fin 3 → ZMod q) :=
  fun j i => (A i j : ZMod q)

def Exceptional (q : ℕ) (x : Fin 3 → ℤ) (p : Fin 3) : Prop :=
  (fun i => (x i : ZMod q)) ∈ Submodule.span (ZMod q)
    {Pi.single (columnPair p).1 (1 : ZMod q) - Pi.single (columnPair p).2 1}

def LowRowRank (q : ℕ) [Fact q.Prime] (A : IntMatrix) : Prop :=
  Module.finrank (ZMod q)
    (Submodule.span (ZMod q) (Set.range (A.map fun z : ℤ => (z : ZMod q)))) ≤ 1

theorem matrix_sum_le_four_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ ¬ LowRowRank q A), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ LowRowRank q A), W A)) := by
  apply sum_le_four_case_sums S W
    (fun A => AffineIndependent (ZMod q) (residueColumns q A))
    (fun p A => EqualPair (residueColumns q A) p)
    (Exceptional q x) (LowRowRank q) hW
  intro A hA hpos
  obtain ⟨T, hT, hcols⟩ := hcap A hA hpos
  exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols

end Problem355.WeightedZeroPartition

end

end OAI
end

section -- MOD STABILIZERCONJUGATION
namespace OAI

namespace Problem355

def unitLeftStabilizerEquiv {M : Type*} [Monoid M] (P Q : Mˣ) (D : M) :
    {A : Mˣ // (A : M) * D = D} ≃
      {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
        (P : M) * D * (Q : M)} :=
  (MulAut.conj P).toEquiv.subtypeEquiv fun A => by
    change (A : M) * D = D ↔
      ((P : M) * (A : M) * ((P⁻¹ : Mˣ) : M)) *
        ((P : M) * D * (Q : M)) = (P : M) * D * (Q : M)
    constructor
    · intro h
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using
        congrArg (fun x : M => (P : M) * x * (Q : M)) h
    · intro h
      have hh := congrArg (fun x : M => ((P⁻¹ : Mˣ) : M) * x * ((Q⁻¹ : Mˣ) : M)) h
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, one_mul, mul_one] using hh

theorem card_unit_left_stabilizer_eq {M : Type*} [Monoid M]
    (P Q : Mˣ) (D : M) :
    Nat.card {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
      (P : M) * D * (Q : M)} =
      Nat.card {A : Mˣ // (A : M) * D = D} :=
  (Nat.card_congr (unitLeftStabilizerEquiv P Q D)).symm

theorem unitLeftStabilizerEquiv_map {M G : Type*} [Monoid M] [CommGroup G]
    (P Q : Mˣ) (D : M) (φ : Mˣ →* G)
    (A : {A : Mˣ // (A : M) * D = D}) :
    φ (unitLeftStabilizerEquiv P Q D A).1 = φ A.1 := by
  change φ (P * A.1 * P⁻¹) = φ A.1
  simp [mul_assoc]

theorem range_unit_left_stabilizer_eq {M G : Type*} [Monoid M] [CommGroup G]
    (P Q : Mˣ) (D : M) (φ : Mˣ →* G) :
    Set.range (fun A : {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
      (P : M) * D * (Q : M)} => φ A.1) =
      Set.range (fun A : {A : Mˣ // (A : M) * D = D} => φ A.1) := by
  ext y
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨B, rfl⟩ := (unitLeftStabilizerEquiv P Q D).surjective A
    exact ⟨B, (unitLeftStabilizerEquiv_map P Q D φ B).symm.trans hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨unitLeftStabilizerEquiv P Q D A,
      (unitLeftStabilizerEquiv_map P Q D φ A).trans hA⟩

theorem card_unit_matrix_stabilizer_le_of_diagonalization
    (m D E : ℕ) [NeZero m] (hD : D ∣ m) (hE : E ∣ m)
    (C : Matrix (Fin 3) (Fin 3) (ZMod m))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] * (Q : Matrix _ _ _)) :
    Nat.card {A : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ //
      (A : Matrix (Fin 3) (Fin 3) (ZMod m)) * C = C} ≤ D ^ 3 * E ^ 3 := by
  subst C
  rw [card_unit_left_stabilizer_eq]
  exact card_unit_matrix_fixed_diagonal_three_le m D E hD hE

end Problem355

end OAI
end

section -- MOD LATTICEMOMENT
namespace OAI

namespace Problem355.LatticeMoment

open Finset

theorem cubic_moment_of_residue_counts
    (S : Finset (Fin 3 → ℤ)) (v : (Fin 3 → ℤ) → ℕ)
    (B R b e : ℕ) (hB : 2 ≤ B) (hR : B ^ e ≤ R)
    (T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hv : ∀ x ∈ S, v x ≤ e)
    (hres : ∀ j ≤ e, ∀ x ∈ S, j ≤ v x →
      (fun i => (x i : ZMod (B ^ j))) ∈ T j)
    (hT : ∀ j ≤ e, ((T j).card : ℝ) ≤
      (B : ℝ) ^ (3 * j) / (B : ℝ) ^ (j + (j - b))) :
    ∑ x ∈ S, (B : ℝ) ^ (3 * v x) ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  have hB0 : 0 < B := by omega
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have htail : ∀ j ≤ e,
      ((S.filter fun x => j ≤ v x).card : ℝ) ≤
        (64 * (R : ℝ) ^ 3) / (B : ℝ) ^ (j + (j - b)) := by
    intro j hj
    have hq : 0 < B ^ j := pow_pos hB0 _
    have hqR : B ^ j ≤ R :=
      (Nat.pow_le_pow_right (by omega : 1 ≤ B) hj).trans hR
    have hdensity : ((T j).card : ℝ) ≤
        ((B ^ j : ℕ) : ℝ) ^ 3 / (B : ℝ) ^ (j + (j - b)) := by
      simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm j 3] using hT j hj
    have hc := LatticeShell.card_symmetric_box_of_residue_density_le
      (S.filter fun x => j ≤ v x) R (B ^ j) hq hqR (T j)
      ((B : ℝ) ^ (j + (j - b))) (by positivity)
      (fun x hx i => hbox x (mem_filter.mp hx).1 i)
      (fun x hx => hres j hj x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      hdensity
    norm_num only [show (4 : ℝ) ^ 3 = 64 by norm_num] at hc
    exact hc
  calc
    ∑ x ∈ S, (B : ℝ) ^ (3 * v x) ≤
        2 * (64 * (R : ℝ) ^ 3) * (B : ℝ) ^ (b + e) :=
      ZeroMoment.cubic_moment_of_tail S v b e hBR (by positivity) hv htail
    _ = 128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by ring

theorem cubic_divisor_moment_of_residue_counts
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (B R b e : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R)
    (T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hres : ∀ j ≤ e, ∀ x ∈ S, B ^ j ∣ g x →
      (fun i => (x i : ZMod (B ^ j))) ∈ T j)
    (hT : ∀ j ≤ e, ((T j).card : ℝ) ≤
      (B : ℝ) ^ (3 * j) / (B : ℝ) ^ (j + (j - b))) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  have hex : ∀ x : Fin 3 → ℤ, ∃ a ≤ e, x ∈ S → g x = B ^ a := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, ha, hga⟩ := (Nat.dvd_prime_pow hB).mp (hg x hx)
      exact ⟨a, ha, fun _ => hga⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hx h).elim⟩
  choose v hv hgv using hex
  have hm := cubic_moment_of_residue_counts S v B R b e hB.two_le hR T hbox
    (fun x _ => hv x) (fun j hj x hx hjv => hres j hj x hx (by
      rw [hgv x hx]
      exact Nat.pow_dvd_pow B hjv)) hT
  calc
    ∑ x ∈ S, (g x : ℝ) ^ 3 = ∑ x ∈ S, (B : ℝ) ^ (3 * v x) := by
      apply sum_congr rfl
      intro x hx
      rw [hgv x hx, Nat.cast_pow, ← pow_mul, Nat.mul_comm (v x) 3]
    _ ≤ 128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := hm

end Problem355.LatticeMoment

end OAI
end

end Erdos507Port
