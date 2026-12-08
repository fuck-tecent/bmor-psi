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
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M12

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
-- APACHE-2.0 SEC. 4(B) NOTICE: SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- BRIDGE HELPERS

private noncomputable def shiftToDisk (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 - (1 / 2 : ℝ), p.2 - (1 / 2 : ℝ)]

private lemma shiftToDisk_apply_zero (p : ℝ × ℝ) :
    shiftToDisk p 0 = p.1 - (1 / 2 : ℝ) := rfl

private lemma shiftToDisk_apply_one (p : ℝ × ℝ) :
    shiftToDisk p 1 = p.2 - (1 / 2 : ℝ) := rfl

private lemma shiftToDisk_injective : Function.Injective shiftToDisk := by
  intro p q h
  have h0 : p.1 - (1 / 2 : ℝ) = q.1 - (1 / 2 : ℝ) := congrArg (fun v => v 0) h
  have h1 : p.2 - (1 / 2 : ℝ) = q.2 - (1 / 2 : ℝ) := congrArg (fun v => v 1) h
  exact Prod.ext (by linarith) (by linarith)

private lemma shiftToDisk_mem_closedBall {p : ℝ × ℝ}
    (hp : OAI.Problem355.pointInUnitSquare p) :
    shiftToDisk p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖shiftToDisk p‖ ^ 2 =
      (p.1 - (1 / 2 : ℝ)) ^ 2 + (p.2 - (1 / 2 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  rcases hp with ⟨hp10, hp11, hp20, hp21⟩
  have h1 : (p.1 - (1 / 2 : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : (p.2 - (1 / 2 : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hnorm_sq : ‖shiftToDisk p‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (shiftToDisk p)]

private lemma area_shiftToDisk (p q r : ℝ × ℝ) :
    |(shiftToDisk q 0 - shiftToDisk p 0) * (shiftToDisk r 1 - shiftToDisk p 1) -
      (shiftToDisk q 1 - shiftToDisk p 1) * (shiftToDisk r 0 - shiftToDisk p 0)| / 2 =
    OAI.Problem355.triangleArea p q r := by
  unfold OAI.Problem355.triangleArea
  rw [shiftToDisk_apply_zero, shiftToDisk_apply_zero, shiftToDisk_apply_zero,
      shiftToDisk_apply_one, shiftToDisk_apply_one, shiftToDisk_apply_one]
  ring_nf

private lemma exists_inj_triple_of_three_le_card {α : Type*} {S : Finset α}
    (hS : 3 ≤ S.card) :
    ∃ f : Fin 3 → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  have hcard : Fintype.card T = 3 := by simpa using hTcard
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).1, ?_, fun i => hTS (e i).2⟩
  intro i j hij
  exact e.injective (Subtype.ext hij)

private lemma coord_abs_le_one_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin 2) :
    |x i| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hle
  exact hle.trans hx

private lemma area_le_four_of_mem_closedBall {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hq : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hr : r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |(q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)| / 2 ≤ 4 := by
  have hp0 := abs_le.mp (coord_abs_le_one_of_mem_closedBall hp 0)
  have hp1 := abs_le.mp (coord_abs_le_one_of_mem_closedBall hp 1)
  have hq0 := abs_le.mp (coord_abs_le_one_of_mem_closedBall hq 0)
  have hq1 := abs_le.mp (coord_abs_le_one_of_mem_closedBall hq 1)
  have hr0 := abs_le.mp (coord_abs_le_one_of_mem_closedBall hr 0)
  have hr1 := abs_le.mp (coord_abs_le_one_of_mem_closedBall hr 1)
  have hdet : |(q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)| ≤ 8 := by
    have h1 : |q 0 - p 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |r 1 - p 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |q 1 - p 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : |r 0 - p 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)|
        ≤ |(q 0 - p 0) * (r 1 - p 1)| + |(q 1 - p 1) * (r 0 - p 0)| := abs_sub _ _
      _ = |q 0 - p 0| * |r 1 - p 1| + |q 1 - p 1| * |r 0 - p 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ 2 * 2 + 2 * 2 := by
          nlinarith [abs_nonneg (q 0 - p 0), abs_nonneg (r 1 - p 1),
            abs_nonneg (q 1 - p 1), abs_nonneg (r 0 - p 0)]
      _ = 8 := by norm_num
  linarith

private lemma det_eq_zero_of_collinear {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hcol : Collinear ℝ S) {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hS⟩
  rcases hS p hp with ⟨tp, rfl⟩
  rcases hS q hq with ⟨tq, rfl⟩
  rcases hS r hr with ⟨tr, rfl⟩
  change ((tq * v 0 + p₀ 0) - (tp * v 0 + p₀ 0)) * ((tr * v 1 + p₀ 1) - (tp * v 1 + p₀ 1)) -
    ((tq * v 1 + p₀ 1) - (tp * v 1 + p₀ 1)) * ((tr * v 0 + p₀ 0) - (tp * v 0 + p₀ 0)) = 0
  ring

end

end Erdos507Port

theorem Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e : ¬ ((
letI := Classical.propDecidable;
let area (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)| / 2;
let minTriangleArea (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
    (∀ i, p i ∈ S) ∧ a = area (p 0) (p 1) (p 2) };
let α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset (EuclideanSpace ℝ (Fin 2)) |
    S.card = n ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 ∧
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) });
∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, α n ≤ C * Real.log (n : ℝ) / (n : ℝ) ^ 2
)) := by
  classical
  rintro ⟨C, hC_pos, h_ev⟩
  obtain ⟨hη_pos, n, P, hn_top, hP⟩ :=
    Erdos507Port.OAI.Problem355.heilbronn_power_lower_bound
  set η : ℝ := Erdos507Port.OAI.Problem355.heilbronnExponent
  have hlo := isLittleO_log_rpow_atTop hη_pos
  have hc_pos : (0 : ℝ) < (2 * C)⁻¹ := by positivity
  have hlog_ev : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (2 * C)⁻¹ * ‖x ^ η‖ :=
    hlo.bound hc_pos
  have hn_real : Filter.Tendsto (fun j => (n j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hboth : ∀ᶠ j : ℕ in Filter.atTop,
      (sSup ((fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
        sInf { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
          (∀ i, p i ∈ S) ∧ a = |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
            (p 1 1 - p 0 1) * (p 2 0 - p 0 0)| / 2 }) ''
        { S : Finset (EuclideanSpace ℝ (Fin 2)) |
          S.card = n j ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 ∧
          ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) }) ≤
        C * Real.log (n j : ℝ) / (n j : ℝ) ^ 2) ∧
      ‖Real.log (n j : ℝ)‖ ≤ (2 * C)⁻¹ * ‖(n j : ℝ) ^ η‖ :=
    (hn_top.eventually h_ev).and (hn_real.eventually hlog_ev)
  obtain ⟨j, hα_le, hlog_le⟩ := hboth.exists
  rcases hP j with ⟨hn3, hPcard, hPsq, hParea⟩
  set x : ℝ := (n j : ℝ)
  have hx_ge : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn3
  have hx_pos : (0 : ℝ) < x := by linarith
  set lb : ℝ := x ^ (-2 + η)
  have hlb_pos : 0 < lb := Real.rpow_pos_of_pos hx_pos (-2 + η)
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := (P j).image Erdos507Port.shiftToDisk
  have hScard : S.card = n j := by
    rw [Finset.card_image_of_injective _ Erdos507Port.shiftToDisk_injective, hPcard]
  have hSball : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨p, hp, rfl⟩
    exact Erdos507Port.shiftToDisk_mem_closedBall (hPsq p hp)
  have htriple_lb : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Function.Injective f → (∀ i, f i ∈ S) →
      lb ≤ |(f 1 0 - f 0 0) * (f 2 1 - f 0 1) -
        (f 1 1 - f 0 1) * (f 2 0 - f 0 0)| / 2 := by
    intro f hfinj hfS
    choose g hgP hgf using fun i => Finset.mem_image.mp (hfS i)
    have hginj : Function.Injective g := by
      intro a b hab
      apply hfinj
      rw [← hgf a, ← hgf b, hab]
    rw [← hgf 0, ← hgf 1, ← hgf 2, Erdos507Port.area_shiftToDisk]
    exact hParea (g 0) (hgP 0) (g 1) (hgP 1) (g 2) (hgP 2)
      (hginj.ne (by decide)) (hginj.ne (by decide)) (hginj.ne (by decide))
  obtain ⟨f0, hf0_inj, hf0_mem⟩ :=
    Erdos507Port.exists_inj_triple_of_three_le_card (hScard.symm ▸ hn3)
  have hSnoncol : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have hdet := Erdos507Port.det_eq_zero_of_collinear hcol
      (Finset.mem_coe.mpr (hf0_mem 0))
      (Finset.mem_coe.mpr (hf0_mem 1))
      (Finset.mem_coe.mpr (hf0_mem 2))
    have hge := htriple_lb f0 hf0_inj hf0_mem
    rw [hdet, abs_zero, zero_div] at hge
    linarith
  have hmin_ge : lb ≤ sInf { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      a = |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
        (p 1 1 - p 0 1) * (p 2 0 - p 0 0)| / 2 } := by
    apply le_csInf
    · exact ⟨_, f0, hf0_inj, hf0_mem, rfl⟩
    · rintro a ⟨f, hfinj, hfS, rfl⟩
      exact htriple_lb f hfinj hfS
  have hbdd : BddAbove ((fun T : Finset (EuclideanSpace ℝ (Fin 2)) =>
      sInf { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
        (∀ i, p i ∈ T) ∧ a = |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
          (p 1 1 - p 0 1) * (p 2 0 - p 0 0)| / 2 }) ''
      { T : Finset (EuclideanSpace ℝ (Fin 2)) |
        T.card = n j ∧ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 ∧
        ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) }) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨T, ⟨hTcard, hTball, _⟩, rfl⟩
    obtain ⟨f, hfinj, hfT⟩ :=
      Erdos507Port.exists_inj_triple_of_three_le_card (hTcard.symm ▸ hn3)
    have hbb : BddBelow { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2),
        Function.Injective p ∧ (∀ i, p i ∈ T) ∧
        a = |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
          (p 1 1 - p 0 1) * (p 2 0 - p 0 0)| / 2 } := by
      refine ⟨0, ?_⟩
      rintro a ⟨p, _, _, rfl⟩
      positivity
    have hinf_le := csInf_le hbb ⟨f, hfinj, hfT, rfl⟩
    exact hinf_le.trans (Erdos507Port.area_le_four_of_mem_closedBall
      (hTball (Finset.mem_coe.mpr (hfT 0)))
      (hTball (Finset.mem_coe.mpr (hfT 1)))
      (hTball (Finset.mem_coe.mpr (hfT 2))))
  have hSmem : sInf { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      a = |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
        (p 1 1 - p 0 1) * (p 2 0 - p 0 0)| / 2 } ∈
      (fun T : Finset (EuclideanSpace ℝ (Fin 2)) =>
        sInf { a : ℝ | ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
          (∀ i, p i ∈ T) ∧ a = |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
            (p 1 1 - p 0 1) * (p 2 0 - p 0 0)| / 2 }) ''
        { T : Finset (EuclideanSpace ℝ (Fin 2)) |
          T.card = n j ∧ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 ∧
          ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) } :=
    ⟨S, ⟨hScard, hSball, hSnoncol⟩, rfl⟩
  have hlb_le_rhs : lb ≤ C * Real.log x / x ^ 2 :=
    hmin_ge.trans ((le_csSup hbdd hSmem).trans hα_le)
  have hx2_pos : (0 : ℝ) < x ^ 2 := by positivity
  have hmul : lb * x ^ 2 ≤ C * Real.log x := (le_div_iff₀ hx2_pos).mp hlb_le_rhs
  have hpow_eq : lb * x ^ 2 = x ^ η := by
    change x ^ (-2 + η) * x ^ 2 = x ^ η
    rw [← Real.rpow_two x, ← Real.rpow_add hx_pos]
    congr 1; ring
  rw [hpow_eq] at hmul
  have hpow_pos : (0 : ℝ) < x ^ η := Real.rpow_pos_of_pos hx_pos η
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpow_pos] at hlog_le
  have hlog_upper : Real.log x ≤ (2 * C)⁻¹ * x ^ η :=
    (le_abs_self _).trans hlog_le
  have hClog : C * Real.log x ≤ (1 / 2 : ℝ) * x ^ η := by
    have h1 : C * Real.log x ≤ C * ((2 * C)⁻¹ * x ^ η) :=
      mul_le_mul_of_nonneg_left hlog_upper hC_pos.le
    have h2 : C * ((2 * C)⁻¹ * x ^ η) = (1 / 2 : ℝ) * x ^ η := by
      field_simp
    linarith
  linarith
