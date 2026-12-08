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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M07 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD NORMDETERMINANT
namespace OAI

noncomputable section

namespace Problem355.NormDeterminant

open Matrix
open scoped BigOperators

abbrev Variables (ι : Type*) := Fin 3 × Fin 3 × ι

variable {ι K : Type*} [Fintype ι] [Field K]

def coordinateForm (β : ι → K) (j i : Fin 3) : MvPolynomial (Variables ι) K :=
  ∑ ν, MvPolynomial.C (β ν) * MvPolynomial.X (j, i, ν)

def determinantPolynomial (β : ι → K) : MvPolynomial (Variables ι) K :=
  Matrix.det (Matrix.of (fun i j => coordinateForm β j i))

def groupRename (e : Equiv.Perm (Fin 3)) (v : Variables ι) : Variables ι :=
  (e v.1, v.2)

@[simp] theorem rename_coordinateForm (β : ι → K) (e : Equiv.Perm (Fin 3))
    (j i : Fin 3) :
    MvPolynomial.rename (groupRename (ι := ι) e) (coordinateForm β j i) =
      coordinateForm β (e j) i := by
  simp [coordinateForm, groupRename]

theorem rename_determinantPolynomial (β : ι → K) (e : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename (groupRename (ι := ι) e) (determinantPolynomial β) =
      Equiv.Perm.sign e * determinantPolynomial β := by
  rw [determinantPolynomial, AlgHom.map_det]
  change Matrix.det (Matrix.of (fun i j =>
    MvPolynomial.rename (groupRename (ι := ι) e) (coordinateForm β j i))) = _
  simp_rw [rename_coordinateForm]
  exact Matrix.det_permute' e (Matrix.of (fun i j => coordinateForm β j i))

theorem swap_determinantPolynomial (β : ι → K) {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (groupRename (ι := ι) (Equiv.swap a b))
      (determinantPolynomial β) = -determinantPolynomial β := by
  rw [rename_determinantPolynomial, Equiv.Perm.sign_swap hab]
  simp

theorem eval_determinantPolynomial (β : ι → K) (x : Variables ι → K) :
    MvPolynomial.eval x (determinantPolynomial β) =
      Matrix.det (Matrix.of (fun i j => ∑ ν, β ν * x (j, i, ν))) := by
  rw [determinantPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [coordinateForm, RingHom.mapMatrix_apply]

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]

def normDeterminantPolynomial (β : ι → K) : MvPolynomial (Variables ι) F :=
  NormPolynomial.normPolynomial (F := F) (determinantPolynomial β)

theorem swap_normDeterminantPolynomial (β : ι → K)
    (hodd : Odd (Module.finrank F K)) {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (groupRename (ι := ι) (Equiv.swap a b))
      (normDeterminantPolynomial (F := F) β) =
        -normDeterminantPolynomial (F := F) β :=
  NormPolynomial.rename_normPolynomial_of_odd hodd _ _
    (swap_determinantPolynomial β hab)

def matrixCoordinates (b : Module.Basis ι F K) (A : Matrix (Fin 3) (Fin 3) K)
    (v : Variables ι) : F :=
  b.repr (A v.2.1 v.1) v.2.2

omit [FiniteDimensional F K] [IsGalois F K] in

theorem eval_determinantPolynomial_matrixCoordinates (b : Module.Basis ι F K)
    (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial.eval (algebraMap F K ∘ matrixCoordinates b A)
      (determinantPolynomial b) = A.det := by
  rw [eval_determinantPolynomial]
  congr 1
  ext i j
  simpa [matrixCoordinates, Function.comp_def, Algebra.smul_def, mul_comm] using
    b.sum_repr (A i j)

theorem eval_normDeterminantPolynomial_matrixCoordinates (b : Module.Basis ι F K)
    (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial.eval (matrixCoordinates b A)
      (normDeterminantPolynomial (F := F) b) = Algebra.norm F A.det := by
  rw [normDeterminantPolynomial, NormPolynomial.eval_normPolynomial,
    eval_determinantPolynomial_matrixCoordinates]

theorem eval_normDeterminantPolynomial_ne_zero (b : Module.Basis ι F K)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (matrixCoordinates b (NormFoundation.momentMatrix x y z))
      (normDeterminantPolynomial (F := F) b) ≠ 0 := by
  rw [eval_normDeterminantPolynomial_matrixCoordinates]
  exact NormFoundation.norm_det_momentMatrix_ne_zero hxy hxz hyz

def labelCoordinates (b : Module.Basis ι F K) (x : K) (v : Fin 3 × ι) : F :=
  b.repr (NormFoundation.momentColumn x v.1) v.2

def labelTriple (b : Module.Basis ι F K) (x y z : K) (v : Variables ι) : F :=
  labelCoordinates b (![x, y, z] v.1) v.2

omit [Fintype ι] [FiniteDimensional F K] [IsGalois F K] in
theorem labelTriple_eq_matrixCoordinates (b : Module.Basis ι F K) (x y z : K) :
    labelTriple b x y z = matrixCoordinates b (NormFoundation.momentMatrix x y z) := by
  funext v
  rcases v with ⟨j, i, ν⟩
  fin_cases j <;> fin_cases i <;>
    simp [labelTriple, labelCoordinates, matrixCoordinates,
      NormFoundation.momentColumn, NormFoundation.momentMatrix]

theorem eval_normDeterminantPolynomial_labels_ne_zero (b : Module.Basis ι F K)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (labelTriple b x y z)
      (normDeterminantPolynomial (F := F) b) ≠ 0 := by
  rw [labelTriple_eq_matrixCoordinates]
  exact eval_normDeterminantPolynomial_ne_zero b hxy hxz hyz

end Problem355.NormDeterminant

end

end OAI
end

section -- MOD NORMALFIBERCOUNT
namespace OAI

namespace Problem355.NormalFiberCount

theorem card_le_sum_fiber_bounds {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β) (bound : β → ℝ)
    (hf : ∀ x ∈ S, f x ∈ Y)
    (hbound : ∀ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) ≤ bound y) :
    (S.card : ℝ) ≤ ∑ y ∈ Y, bound y := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise hf
  calc
    (S.card : ℝ) = ∑ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := Finset.sum_le_sum hbound

theorem card_le_card_mul_fiber_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β) (bound : ℝ)
    (hf : ∀ x ∈ S, f x ∈ Y)
    (hbound : ∀ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) ≤ bound) :
    (S.card : ℝ) ≤ (Y.card : ℝ) * bound := by
  simpa using card_le_sum_fiber_bounds S Y f (fun _ => bound) hf hbound

theorem card_triples_le_mul {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) (Y : Finset β) (Z : Finset γ)
    (B₁ B₂ B₃ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hY : (Y.card : ℝ) ≤ B₂) (hZ : (Z.card : ℝ) ≤ B₃)
    (hproj : ∀ x ∈ S, x.2.1 ∈ Y ∧ x.2.2 ∈ Z)
    (hfirst : ∀ y ∈ Y, ∀ z ∈ Z,
      ((S.filter (fun x => x.2 = (y, z))).card : ℝ) ≤ B₁) :
    (S.card : ℝ) ≤ B₁ * B₂ * B₃ := by
  have hcount := card_le_card_mul_fiber_bound S (Y.product Z)
    (fun x => x.2) B₁ (fun x hx => Finset.mem_product.mpr (hproj x hx))
    (fun yz hyz => hfirst yz.1 (Finset.mem_product.mp hyz).1
      yz.2 (Finset.mem_product.mp hyz).2)
  have hprod : ((Y.product Z).card : ℝ) = (Y.card : ℝ) * (Z.card : ℝ) := by
    exact_mod_cast Finset.card_product Y Z
  have hcount' : (S.card : ℝ) ≤ (Y.card : ℝ) * (Z.card : ℝ) * B₁ := by
    rwa [hprod] at hcount
  calc
    (S.card : ℝ) ≤ (Y.card : ℝ) * (Z.card : ℝ) * B₁ := hcount'
    _ ≤ B₂ * B₃ * B₁ := by
      apply mul_le_mul_of_nonneg_right _ hB₁
      exact mul_le_mul hY hZ (Nat.cast_nonneg _) hB₂
    _ = B₁ * B₂ * B₃ := by ring

theorem count_le_log_of_normal_fibers {α : Type*}
    (S : Finset α) (Y : Finset (Fin 3 → ℤ)) (normal : α → Fin 3 → ℤ)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hnormal : ∀ x ∈ S, normal x ∈ Y)
    (hY : ∀ y ∈ Y, y ≠ 0 ∧ ‖LatticeBox.realVector y‖ ≤ R)
    (hfiber : ∀ y ∈ Y,
      ((S.filter (fun x => normal x = y)).card : ℝ) ≤
        C / ‖LatticeBox.realVector y‖ ^ 3) :
    (S.card : ℝ) ≤ C * ((125 / Real.log 2) * Real.log (2 * R)) := by
  calc
    (S.card : ℝ) ≤ ∑ y ∈ Y, C / ‖LatticeBox.realVector y‖ ^ 3 :=
      card_le_sum_fiber_bounds S Y normal _ hnormal hfiber
    _ = C * ∑ y ∈ Y, 1 / ‖LatticeBox.realVector y‖ ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (LatticeBox.reciprocal_cube_sum_le_log hR Y hY) hC

theorem count_shortest_shell {α : Type*}
    (S : Finset α) (Y : Finset (Fin 3 → ℤ)) (normal : α → Fin 3 → ℤ)
    (C₀ C₁ R₁ R₂ R₃ U Z : ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hR₃ : 0 ≤ R₃)
    (hU : 0 < U) (hZ : 0 < Z) (hUR : U ≤ R₃)
    (hnormal : ∀ x ∈ S, normal x ∈ Y)
    (hY : (Y.card : ℝ) ≤ C₀ * U ^ 4 * Z ^ 2)
    (hfiber : ∀ y ∈ Y,
      ((S.filter (fun x => normal x = y)).card : ℝ) ≤
        C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :
    (S.card : ℝ) ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by
  have hB : 0 ≤ C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2) := by positivity
  calc
    (S.card : ℝ) ≤ (Y.card : ℝ) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :=
      card_le_card_mul_fiber_bound S Y normal _ hnormal hfiber
    _ ≤ (C₀ * U ^ 4 * Z ^ 2) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :=
      mul_le_mul_of_nonneg_right hY hB
    _ = (C₀ * C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃) * U := by
      field_simp
    _ ≤ (C₀ * C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃) * R₃ :=
      mul_le_mul_of_nonneg_left hUR (by positivity)
    _ = C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by ring

end Problem355.NormalFiberCount

end OAI
end

section -- MOD EXACTPLANECOVOLUME
namespace OAI

noncomputable section

namespace Problem355.IntegralPlaneLattice

open Module
open scoped BigOperators Matrix

theorem lattice_covolume_of_equiv
    (y z : Fin 3 → ℤ) (hyz : ∑ i, y i * z i = 1)
    (e : integerPlane y ≃ₗ[ℤ] lattice y)
    (he : ∀ v, (((e v : lattice y) : plane y) :
      EuclideanSpace ℝ (Fin 3)) = castVec (v : Fin 3 → ℤ)) :
    ZLattice.covolume (lattice y) = ‖castVec y‖ := by
  let := isZLattice y z hyz
  let f : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := integerDot y
  have hfz : f z = 1 := hyz
  have hf : f ≠ 0 := by
    intro h
    have hh := hfz
    rw [h] at hh
    norm_num at hh
  let bZ : Basis (Fin 2) ℤ f.ker :=
    Classical.choice (LatticeSplit.exists_plane_kernel_basis f hf)
  let b : Basis (Fin 2) ℤ (lattice y) := bZ.map e
  let emb := (plane y).subtypeₗᵢ
  have hb (i : Fin 2) : emb (b i) = castVec (bZ i : Fin 3 → ℤ) := by
    exact he (bZ i)
  have hdet : |Matrix.det ![(emb (b 0)).ofLp, (emb (b 1)).ofLp,
      (castVec z).ofLp]| = 1 := by
    rw [hb 0, hb 1]
    exact Lattice.abs_det_primitive_kernel_basis_extension f z hfz bZ
  have hzero (i : Fin 2) : (emb (b i)).ofLp ⬝ᵥ (castVec y).ofLp = 0 := by
    rw [dotProduct_comm]
    exact (b i : plane y).property
  have hheight : (castVec y).ofLp ⬝ᵥ (castVec z).ofLp = (1 : ℝ) := by
    change (∑ i, (y i : ℝ) * (z i : ℝ)) = 1
    exact_mod_cast hyz
  have h := Lattice.covolume_eq_index_mul_norm_div
    (lattice y) b emb (castVec z).ofLp (castVec y).ofLp
    1 1 (hzero 0) (hzero 1) hdet hheight (by norm_num)
  simpa only [one_mul, div_one, WithLp.toLp_ofLp] using h

theorem lattice_covolume (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1) :
    ZLattice.covolume (lattice y) = ‖castVec y‖ := by
  apply lattice_covolume_of_equiv y z hyz (kernelEquiv y)
  intro v
  rfl

theorem latticeIn_covolume
    (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (g : ℤ) (hg : 0 < g)
    (hdiv : ∀ v : L, g ∣ y ⬝ᵥ (v : Fin 3 → ℤ))
    (u : L) (hu : y ⬝ᵥ (u : Fin 3 → ℤ) = g) :
    ZLattice.covolume (latticeIn y L) =
      (L.toAddSubgroup.index : ℝ) * ‖castVec y‖ / (g : ℝ) := by
  let := latticeIn_isZLattice y z hyz L E hE hL
  let f := (integerDot y).comp L.subtype
  let e : f.ker ≃ₗ[ℤ] latticeIn y L :=
    (LatticeSplit.restrictedKernelEquiv L (integerDot y)).trans (kernelEquivIn y L)
  let bZ : Basis (Fin 2) ℤ f.ker :=
    (integerBasisIn y z hyz L E hE hL).map
      (LatticeSplit.restrictedKernelEquiv L (integerDot y)).symm
  let b : Basis (Fin 2) ℤ (latticeIn y L) := bZ.map e
  let emb := (plane y).subtypeₗᵢ
  have hb (i : Fin 2) : emb (b i) = castVec ((bZ i : L) : Fin 3 → ℤ) := by
    rfl
  have hdet : |Matrix.det ![(emb (b 0)).ofLp, (emb (b 1)).ofLp,
      (castVec (u : Fin 3 → ℤ)).ofLp]| = (L.toAddSubgroup.index : ℝ) := by
    rw [hb 0, hb 1]
    exact Lattice.abs_det_kernel_basis_extension L f g (ne_of_gt hg) hdiv u hu bZ
  have hzero (i : Fin 2) : (emb (b i)).ofLp ⬝ᵥ (castVec y).ofLp = 0 := by
    rw [dotProduct_comm]
    exact (b i : plane y).property
  have hheight : (castVec y).ofLp ⬝ᵥ (castVec (u : Fin 3 → ℤ)).ofLp = (g : ℝ) := by
    change (∑ i, (y i : ℝ) * ((u : Fin 3 → ℤ) i : ℝ)) = (g : ℝ)
    exact_mod_cast hu
  have h := Lattice.covolume_eq_index_mul_norm_div
    (latticeIn y L) b emb (castVec (u : Fin 3 → ℤ)).ofLp (castVec y).ofLp
    (L.toAddSubgroup.index : ℝ) (g : ℝ) (hzero 0) (hzero 1) hdet hheight
    (by exact_mod_cast hg)
  simpa only [WithLp.toLp_ofLp] using h

theorem exists_generator_covolume
    (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ∃ g : ℤ, 0 < g ∧ g ∣ E ∧
      (∀ v : L, g ∣ y ⬝ᵥ (v : Fin 3 → ℤ)) ∧
      (∃ u : L, y ⬝ᵥ (u : Fin 3 → ℤ) = g) ∧
      ZLattice.covolume (latticeIn y L) =
        (L.toAddSubgroup.index : ℝ) * ‖castVec y‖ / (g : ℝ) := by
  let f := (integerDot y).comp L.subtype
  have hf : f ≠ 0 := by
    intro hf
    have he := LinearMap.congr_fun hf (⟨E • z, hL z⟩ : L)
    change integerDot y (E • z) = 0 at he
    rw [map_smul] at he
    change E * (y ⬝ᵥ z) = 0 at he
    rw [hyz, mul_one] at he
    exact hE he
  obtain ⟨g, hg, hdiv, u, hu⟩ := LatticeSplit.exists_positive_image_generator f hf
  have hgd : g ∣ E := by
    have h := hdiv (⟨E • z, hL z⟩ : L)
    change g ∣ integerDot y (E • z) at h
    rw [map_smul] at h
    change g ∣ E * (y ⬝ᵥ z) at h
    simpa only [hyz, mul_one] using h
  exact ⟨g, hg, hgd, hdiv, ⟨u, hu⟩,
    latticeIn_covolume y z hyz L E hE hL g hg hdiv u hu⟩

theorem latticeIn_covolume_of_index_ne_zero
    (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (hindex : L.toAddSubgroup.index ≠ 0)
    (g : ℤ) (hg : 0 < g)
    (hdiv : ∀ v : L, g ∣ y ⬝ᵥ (v : Fin 3 → ℤ))
    (u : L) (hu : y ⬝ᵥ (u : Fin 3 → ℤ) = g) :
    ZLattice.covolume (latticeIn y L) =
      (L.toAddSubgroup.index : ℝ) * ‖castVec y‖ / (g : ℝ) := by
  apply latticeIn_covolume y z hyz L (L.toAddSubgroup.index : ℤ)
    (by exact_mod_cast hindex) _ g hg hdiv u hu
  intro v
  simpa using L.toAddSubgroup.nsmul_index_mem v

end Problem355.IntegralPlaneLattice

end

end OAI
end

section -- MOD INTEGRALPLANEREDUCTION
namespace OAI

noncomputable section
namespace Problem355.IntegralPlaneReduction

abbrev Vector := Fin 3 → ℤ

def integralNormal (x : Vector) : Vector →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ x

def integralPlane (Λ : Submodule ℤ Vector) (x : Vector) : Submodule ℤ Vector :=
  Λ ⊓ (integralNormal x).ker

def reducedNormal (q : ℕ) (x : Vector) : Fin 3 → ZMod q := fun i => (x i : ZMod q)

@[simp] theorem mem_integralPlane (Λ : Submodule ℤ Vector) (x v : Vector) :
    v ∈ integralPlane Λ x ↔ v ∈ Λ ∧ dotProduct x v = 0 := Iff.rfl

def reductionHom (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector) :
    integralPlane Λ x →+ (PlaneLines.normalMap (reducedNormal q x)).ker where
  toFun v := ⟨fun i => ((v : Vector) i : ZMod q), by
    change dotProduct (reducedNormal q x) (fun i => ((v : Vector) i : ZMod q)) = 0
    have h := congrArg (fun z : ℤ => (z : ZMod q)) v.property.2
    simpa [integralNormal, reducedNormal, dotProduct] using h⟩
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp] theorem reductionHom_apply (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (v : integralPlane Λ x) (i : Fin 3) :
    ((reductionHom q Λ x v : (PlaneLines.normalMap (reducedNormal q x)).ker) :
      Fin 3 → ZMod q) i = ((v : Vector) i : ZMod q) := rfl

theorem reductionHom_surjective (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) :
    Function.Surjective (reductionHom q Λ x) := by
  intro v
  obtain ⟨w, hwΛ, hwx, hwred⟩ := PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ
    (v : Fin 3 → ZMod q) v.property
  refine ⟨⟨w, hwΛ, hwx⟩, ?_⟩
  apply Subtype.ext
  exact funext hwred

theorem reducedNormal_ne_zero (q : ℕ) [Nontrivial (ZMod q)] (x z : Vector)
    (hz : dotProduct x z = 1) : reducedNormal q x ≠ 0 :=
  PlaneReduction.normal_reduction_ne_zero q x z hz

open scoped LinearAlgebra.Projectivization

def lineLattice (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    AddSubgroup (integralPlane Λ x) :=
  p.submodule.toAddSubgroup.comap (reductionHom q Λ x)

theorem lineLattice_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    (lineLattice q Λ x p).index = q := by
  have h := PlaneLines.line_preimage_index
    (PlaneLines.normal_plane_finrank (reducedNormal q x) (reducedNormal_ne_zero q x z hz))
    (reductionHom q Λ x) (reductionHom_surjective q Λ x z hz E hE hΛ) p
  simpa [lineLattice, Nat.card_eq_fintype_card, ZMod.card] using h

theorem card_lines (q : ℕ) [Fact q.Prime] (x z : Vector) (hz : dotProduct x z = 1) :
    Nat.card (ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) = q + 1 := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    PlaneLines.card_normal_plane_lines (reducedNormal q x) (reducedNormal_ne_zero q x z hz)

theorem equalCoordinate_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector)
    (x z : Vector) (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q,
      reducedNormal q x = a • PlaneFunctional.coordinateDifference i j) :
    (PlaneFunctional.equalCoordinateSubgroup q (integralPlane Λ x).toAddSubgroup i j).index = q := by
  apply PlaneFunctional.equalCoordinateSubgroup_index q (reducedNormal q x)
    (reducedNormal_ne_zero q x z hz) i j hij hspan
  intro v hv
  obtain ⟨w, hwΛ, hwx, hwred⟩ :=
    PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ v hv
  exact ⟨⟨w, hwΛ, hwx⟩, hwred⟩

end Problem355.IntegralPlaneReduction

end

end OAI
end

section -- MOD PARAMETERSEQUENCE
namespace OAI

noncomputable section

namespace Problem355.Parameters

structure PrimeParameterData (k r : ℕ) where
  two_le_k : 2 ≤ k
  large_r : 200 * k ^ 2 ≤ r
  large_for_moment : 400 * k ^ 2 ≤ r
  B : ℕ
  q : ℕ
  base_prime : B.Prime
  auxiliary_prime : q.Prime
  base_lower : 100 * k ^ 2 * r ^ 30 < B
  base_upper : B ≤ 200 * k ^ 2 * r ^ 30
  base_polynomial : B ≤ r ^ 31
  auxiliary_lower : (B ^ k) ^ 100 < q
  auxiliary_upper : q ≤ 2 * (B ^ k) ^ 100
  auxiliary_polynomial : q ≤ (B ^ k) ^ 101
  coprime : (B ^ k).Coprime q
  auxiliary_large : 2000 * ((B ^ k) ^ 2) ^ 2 ≤ q

lemma exists_primeParameterData {k r : ℕ} (hk : 2 ≤ k)
    (hr : 400 * k ^ 2 ≤ r) : Nonempty (PrimeParameterData k r) := by
  have hr' : 200 * k ^ 2 ≤ r := by nlinarith only [hr]
  obtain ⟨B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop, hlarge⟩ :=
    PrimeParameters.exists_prime_parameters k r (by omega) hr'
  exact ⟨⟨hk, hr', hr, B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop, hlarge⟩⟩

namespace PrimeParameterData

variable {k r : ℕ} (P : PrimeParameterData k r)

def h : ℕ := P.B ^ k
def M : ℕ := P.h * P.q
def N : ℕ := P.M ^ 10
def tau : ℕ := threshold P.B k

include P in
lemma r_pos : 0 < r := by
  have hk := P.two_le_k
  have hp : 0 < 200 * k ^ 2 := by positivity
  exact lt_of_lt_of_le hp P.large_r

lemma base_ge_three : 3 ≤ P.B := by
  have hk : 0 < k := by have := P.two_le_k; omega
  have hr := P.r_pos
  have hp : 1 ≤ k ^ 2 * r ^ 30 := Nat.succ_le_of_lt (by positivity)
  have hc : 100 ≤ 100 * k ^ 2 * r ^ 30 := by
    calc
      100 = 100 * 1 := by norm_num
      _ ≤ 100 * (k ^ 2 * r ^ 30) := Nat.mul_le_mul_left 100 hp
      _ = 100 * k ^ 2 * r ^ 30 := by ring
  have := P.base_lower
  omega

lemma base_le_h : P.B ≤ P.h := by
  unfold h
  simpa using (Nat.pow_le_pow_right P.base_prime.pos (show 1 ≤ k by have := P.two_le_k; omega))

lemma h_ge_three : 3 ≤ P.h := P.base_ge_three.trans P.base_le_h

lemma h_le_M : P.h ≤ P.M := by
  unfold M
  exact Nat.le_mul_of_pos_right _ P.auxiliary_prime.pos

lemma r_le_M : r ≤ P.M := by
  have hr := P.r_pos
  have hk : 0 < k := by have := P.two_le_k; omega
  have hc : 1 ≤ 100 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hpow : r ≤ r ^ 30 := by
    simpa using Nat.pow_le_pow_right hr (by norm_num : 1 ≤ 30)
  calc
    r ≤ r ^ 30 := hpow
    _ ≤ 100 * k ^ 2 * r ^ 30 := Nat.le_mul_of_pos_left _ hc
    _ ≤ P.B := P.base_lower.le
    _ ≤ P.h := P.base_le_h
    _ ≤ P.M := P.h_le_M

lemma M_pos : 0 < P.M := lt_of_lt_of_le P.r_pos P.r_le_M

lemma M_le_N : P.M ≤ P.N := by
  unfold N
  simpa using Nat.pow_le_pow_right P.M_pos (by norm_num : 1 ≤ 10)

lemma N_pos : 0 < P.N := lt_of_lt_of_le P.M_pos P.M_le_N

lemma tau_pos : 0 < P.tau := threshold_pos P.base_ge_three P.two_le_k

lemma twice_tau_lt_h : 2 * P.tau < P.h :=
  twice_threshold_lt_power P.base_ge_three P.two_le_k

lemma tau_lt_h : P.tau < P.h := by
  have h := P.twice_tau_lt_h
  omega

lemma tau_le_cube : P.tau ≤ P.N ^ 3 := by
  calc
    P.tau ≤ P.h := P.tau_lt_h.le
    _ ≤ P.M := P.h_le_M
    _ ≤ P.N := P.M_le_N
    _ ≤ P.N ^ 3 := by
      simpa using Nat.pow_le_pow_right P.N_pos (by norm_num : 1 ≤ 3)

lemma box_polynomial : P.N ≤ r ^ (31620 * k) :=
  box_polynomial_bound P.base_polynomial P.auxiliary_polynomial

lemma ratio_polynomial : (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (r : ℝ) ^ 31 := by
  have hb : (P.B : ℝ) ≤ (r : ℝ) ^ 31 := by exact_mod_cast P.base_polynomial
  calc
    (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (P.B : ℝ) := ratio_bound P.base_ge_three P.two_le_k
    _ ≤ 3 * (r : ℝ) ^ 31 := mul_le_mul_of_nonneg_left hb (by norm_num)

lemma ratio_degree_thirty :
    (P.h : ℝ) / (P.tau : ℝ) ≤ 600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
  have hb : (P.B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
    exact_mod_cast P.base_upper
  calc
    (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (P.B : ℝ) := ratio_bound P.base_ge_three P.two_le_k
    _ ≤ 3 * (200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by ring

lemma modulus_degree_thirty :
    (P.h : ℝ) ≤ (600 * (k : ℝ) ^ 2) * (P.tau : ℝ) * (r : ℝ) ^ 30 := by
  have ht : (0 : ℝ) < (P.tau : ℝ) := by exact_mod_cast P.tau_pos
  have hh := (div_le_iff₀ ht).mp P.ratio_degree_thirty
  calc
    (P.h : ℝ) ≤ (600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) * (P.tau : ℝ) := hh
    _ = (600 * (k : ℝ) ^ 2) * (P.tau : ℝ) * (r : ℝ) ^ 30 := by ring

lemma base_lower_original : 100 * k ^ 2 * (r ^ 10) ^ 3 < P.B := by
  convert P.base_lower using 1; ring

lemma tau_lt_q : P.tau < P.q := by
  calc
    P.tau < P.h := P.tau_lt_h
    _ ≤ P.h ^ 100 := by
      simpa using Nat.pow_le_pow_right (by have := P.h_ge_three; omega : 0 < P.h)
        (by norm_num : 1 ≤ 100)
    _ < P.q := P.auxiliary_lower

lemma alphabet_lt_base : r ^ 10 < P.B := by
  have hk : 0 < k := by have := P.two_le_k; omega
  have hc : 1 ≤ 100 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc
    r ^ 10 ≤ r ^ 30 := Nat.pow_le_pow_right P.r_pos (by norm_num)
    _ ≤ 100 * k ^ 2 * r ^ 30 := Nat.le_mul_of_pos_left _ hc
    _ < P.B := P.base_lower

lemma digit_moment_bound :
    (P.B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 :=
  PrimeParameters.digit_moment_parameter_le_half k r P.B
    (by have := P.two_le_k; omega) P.large_for_moment P.base_upper

lemma real_bounds :
    (1 : ℝ) ≤ (P.N : ℝ) ∧ (1 : ℝ) ≤ (P.tau : ℝ) ∧
      (P.tau : ℝ) ≤ (P.N : ℝ) ^ 3 ∧ (r : ℝ) ≤ (P.M : ℝ) ∧
      (P.N : ℝ) ≤ (r : ℝ) ^ (31620 * k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast P.N_pos
  · exact_mod_cast P.tau_pos
  · exact_mod_cast P.tau_le_cube
  · exact_mod_cast P.r_le_M
  · exact_mod_cast P.box_polynomial

end PrimeParameterData

lemma exists_parameter_sequence {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ → ℕ, ∃ _P : (j : ℕ) → PrimeParameterData k (r j),
      Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j := by
  classical
  obtain ⟨r0, hr0, hprime⟩ := PrimeParameters.exists_odd_prime_sequence
  let r : ℕ → ℕ := fun j => r0 (j + 400 * k ^ 2)
  have hj (j : ℕ) : j ≤ r j := by
    exact (Nat.le_add_right j (400 * k ^ 2)).trans (hprime (j + 400 * k ^ 2)).2.2
  have hlarge (j : ℕ) : 400 * k ^ 2 ≤ r j := by
    exact (Nat.le_add_left (400 * k ^ 2) j).trans (hprime (j + 400 * k ^ 2)).2.2
  let P : (j : ℕ) → PrimeParameterData k (r j) :=
    fun j => Classical.choice (exists_primeParameterData hk (hlarge j))
  refine ⟨r, P, Filter.tendsto_atTop_mono hj Filter.tendsto_id, ?_⟩
  intro j
  exact ⟨(hprime (j + 400 * k ^ 2)).1, (hprime (j + 400 * k ^ 2)).2.1, hj j⟩

lemma exists_heilbronn_parameter_sequence :
    ∃ r : ℕ → ℕ, ∃ _P : (j : ℕ) → PrimeParameterData heilbronnK (r j),
      Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j :=
  exists_parameter_sequence (k := heilbronnK) heilbronnK_ge_two

end Problem355.Parameters

end

end OAI
end

section -- MOD LIFTCOLLISIONS
namespace OAI

open Finset

noncomputable section

namespace Problem355.LiftCollisions

abbrev Column := Fin 3 → ℤ

def InBox (N : ℕ) (u : Column) : Prop :=
  0 ≤ u 0 ∧ u 0 < N ∧ 0 ≤ u 1 ∧ u 1 < N ∧ (N : ℤ) ≤ u 2 ∧ u 2 < 2 * N

def natColumn (u : Column) : ProportionalPairs.NatColumn :=
  (((u 0).toNat, (u 1).toNat), (u 2).toNat)

def intColumn (u : ProportionalPairs.NatColumn) : Column :=
  ![(u.1.1 : ℤ), (u.1.2 : ℤ), (u.2 : ℤ)]

lemma nonneg_of_inBox {N : ℕ} {u : Column} (hu : InBox N u) : ∀ i, 0 ≤ u i := by
  intro i
  fin_cases i <;> dsimp <;> simp only [InBox] at hu <;> omega

lemma intColumn_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    intColumn (natColumn u) = u := by
  funext i
  fin_cases i <;> simp [intColumn, natColumn, Int.toNat_of_nonneg (hu _)]

lemma natColumn_mem_box {N : ℕ} {u : Column} (hu : InBox N u) :
    natColumn u ∈ ProportionalPairs.columnBox N := by
  simp only [natColumn, ProportionalPairs.columnBox, mem_product, mem_range, mem_Ico]
  simp only [InBox] at hu
  omega

def project (u : Column) : ℝ × ℝ :=
  ((u 0 : ℝ) / (u 2 : ℝ), (u 1 : ℝ) / (u 2 : ℝ))

lemma project_intColumn (u : ProportionalPairs.NatColumn) :
    project (intColumn u) = ProportionalPairs.project u := by
  simp [project, intColumn, ProportionalPairs.project]

lemma project_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    ProportionalPairs.project (natColumn u) = project u := by
  rw [← project_intColumn, intColumn_natColumn hu]

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N)
    (U V : Finset Column) (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  let f : Column × Column → ProportionalPairs.NatColumn × ProportionalPairs.NatColumn :=
    fun p => (natColumn p.1, natColumn p.2)
  let T := ((ProportionalPairs.columnBox N ×ˢ ProportionalPairs.columnBox N).filter
    fun p => ProportionalPairs.project p.1 = ProportionalPairs.project p.2)
  let S := ((U ×ˢ V).filter fun p => project p.1 = project p.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro p hp
    change p ∈ S at hp
    change f p ∈ T
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hbu := hU p.1 hu
    have hbv := hV p.2 hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨natColumn_mem_box hbu, natColumn_mem_box hbv⟩,
      by simpa only [f, project_natColumn (nonneg_of_inBox hbu),
        project_natColumn (nonneg_of_inBox hbv)] using he⟩
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    change p ∈ S at hp
    change q ∈ S at hq
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have hq' := mem_product.mp (mem_filter.mp hq).1
    have h1 := congrArg (fun z => intColumn z.1) hpq
    have h2 := congrArg (fun z => intColumn z.2) hpq
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hU _ hp'.1)),
      intColumn_natColumn (nonneg_of_inBox (hU _ hq'.1))] at h1
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hV _ hp'.2)),
      intColumn_natColumn (nonneg_of_inBox (hV _ hq'.2))] at h2
    exact Prod.ext h1 h2
  exact (card_le_card_of_injOn f hf hi).trans
    (ProportionalPairs.card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset Column)
    (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le N hNpos U V hU hV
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

def samplingShift (N : ℕ) : Fin 3 → ℤ := ![0, 0, (N : ℤ)]

def lifts (h q L : ℕ) (a b : Fin 3 → ℕ) : Finset Column :=
  CRT.integerColumnLifts h q L 3 a b (samplingShift (L * (h * q)))

lemma lifts_inBox (h q L : ℕ) (a b : Fin 3 → ℕ) (u : Column)
    (hu : u ∈ lifts h q L a b) : InBox (L * (h * q)) u := by
  have hv := (CRT.mem_integerColumnLifts_iff h q L 3 a b
    (samplingShift (L * (h * q))) u).mp hu
  have h0 := (hv 0).1
  have h1 := (hv 1).1
  have h2 := (hv 2).1
  simp [samplingShift] at h0 h1 h2
  dsimp [InBox]
  omega

lemma card_lifts (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hc : h.Coprime q)
    (a b : Fin 3 → ℕ) (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    (lifts h q L a b).card = L ^ 3 := by
  apply CRT.card_integerColumnLifts h q L 3 hh hq hc a b ha hb
  · intro i
    fin_cases i <;> simp [samplingShift, Int.mul_emod]
  · intro i
    fin_cases i <;> simp [samplingShift, Int.mul_emod]

theorem crt_uniform_collision_fraction_le (h q L : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hc : h.Coprime q)
    (a₁ b₁ a₂ b₂ : Fin 3 → ℕ)
    (ha₁ : ∀ i, a₁ i < h) (hb₁ : ∀ i, b₁ i < q)
    (ha₂ : ∀ i, a₂ i < h) (hb₂ : ∀ i, b₂ i < q) :
    (((lifts h q L a₁ b₁ ×ˢ lifts h q L a₂ b₂).filter
      fun p => project p.1 = project p.2).card : ℝ) /
        (((lifts h q L a₁ b₁).card : ℝ) * ((lifts h q L a₂ b₂).card : ℝ)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  apply uniform_collision_fraction_le _ (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
  · exact lifts_inBox h q L a₁ b₁
  · exact lifts_inBox h q L a₂ b₂
  · exact card_lifts h q L hh hq hc a₁ b₁ ha₁ hb₁
  · exact card_lifts h q L hh hq hc a₂ b₂ ha₂ hb₂

end Problem355.LiftCollisions

end

end OAI
end

section -- MOD CONDITIONALMATRIX
namespace OAI

namespace Problem355.ConditionalMatrix

open scoped BigOperators

abbrev Header (X : Type*) (k : ℕ) :=
  (Fin 3 → Fin k → X) × (Fin 2 → Fin k → X)

abbrev Draw (X : Type*) (k : ℕ) :=
  Header X k × ((Fin 2 × Fin 2) → Fin k → X)

def picked {X : Type*} {k : ℕ} (z : Draw X k) (a c : Fin 3) (v : Fin k) : X :=
  Fin.cases (z.1.1 c v)
    (fun i => Fin.cases (z.1.2 i v) (fun l => z.2 (i, l) v) c) a

def drawEquiv {X : Type*} {k : ℕ} : Draw X k ≃ (Fin 3 → Fin 3 → Fin k → X) where
  toFun z := picked z
  invFun f := ((fun c v => f 0 c v, fun i v => f i.succ 0 v),
    fun i v => f i.1.succ i.2.succ v)
  left_inv z := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · funext i v
      rfl
  right_inv f := by
    funext a c v
    refine Fin.cases ?_ (fun i => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) c <;> rfl

def entryValue {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (z : Draw X k) (a c : Fin 3) : ℕ :=
  ∑ v : Fin k, (digit a c v (picked z a c v)).val * B ^ v.val

def residueMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (z : Draw X k) (j : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)) :=
  fun a c => (entryValue digit z a c : ZMod (B ^ j))

def arrayMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (f : Fin 3 → Fin 3 → Fin k → X) (j : ℕ) :
    Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)) :=
  fun a c => ((∑ v : Fin k, (digit a c v (f a c v)).val * B ^ v.val : ℕ) : ZMod (B ^ j))

lemma residueMatrix_eq_arrayMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B) (z : Draw X k) (j : ℕ) :
    residueMatrix digit z j = arrayMatrix digit (drawEquiv z) j := rfl

theorem encoded_isUnit {B k j : ℕ} (hB : B.Prime) (hk : 0 < k) (hj : 0 < j)
    (d : Fin k → Fin B) (hpos : ∀ v, 0 < (d v).val) :
    IsUnit (((∑ v : Fin k, (d v).val * B ^ v.val : ℕ)) : ZMod (B ^ j)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hB hj).mpr
  intro hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  cases k with
  | zero => omega
  | succ k =>
    rw [← Digits.ofDigits_ofFn_eq_sum, Nat.ofDigits_mod_eq_head!, List.ofFn_succ] at hm
    have heq : (d 0).val % B = 0 := by simpa using hm
    rw [Nat.mod_eq_of_lt (d 0).isLt] at heq
    exact (Nat.ne_of_gt (hpos 0)) heq

theorem moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b : Draw X k → ℕ) (hb : ∀ z, b z ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ z, j ≤ b z →
      UnitPivot.MinorsVanish (residueMatrix digit z j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ z : Draw X k, (1 / (Fintype.card (Draw X k) : ℝ)) * (B : ℝ) ^ b z) ≤ 2 := by
  classical
  apply ConditionalDigits.conditional_divisor_moment_le_two hB.one_lt
    (fun i v x => digit i.1.succ i.2.succ v x)
    (fun i v => hinj i.1.succ i.2.succ v) b hb
  · intro j hjpos hj
    let row : Header X k → Fin 3 → ℕ :=
      fun a c => ∑ v : Fin k, (digit 0 c v (a.1 c v)).val * B ^ v.val
    let col : Header X k → Fin 2 → ℕ :=
      fun a i => ∑ v : Fin k, (digit i.succ 0 v (a.2 i v)).val * B ^ v.val
    have hunit (a : Header X k) : IsUnit ((row a 0 : ℕ) : ZMod (B ^ j)) :=
      encoded_isUnit hB hk hjpos (fun v => digit 0 0 v (a.1 0 v))
        (fun v => hpos 0 0 v (a.1 0 v))
    let pivot : Header X k → (ZMod (B ^ j))ˣ := fun a => (hunit a).unit
    refine ⟨pivot, fun a i =>
      (col a i.1 : ZMod (B ^ j)) * (row a i.2.succ : ZMod (B ^ j)), ?_⟩
    intro z hz i
    have hpivot : (pivot z.1 : ZMod (B ^ j)) = (row z.1 0 : ZMod (B ^ j)) :=
      (hunit z.1).unit_spec
    rw [hpivot]
    have h := hminor j hjpos hj z hz 0 i.1.succ 0 i.2.succ
    change (row z.1 0 : ZMod (B ^ j)) *
        ((∑ v : Fin k, (digit i.1.succ i.2.succ v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
      (row z.1 i.2.succ : ZMod (B ^ j)) * (col z.1 i.1 : ZMod (B ^ j)) at h
    exact h.trans (mul_comm _ _)
  · simpa using hsmall

theorem array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b : (Fin 3 → Fin 3 → Fin k → X) → ℕ) (hb : ∀ f, b f ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ f, j ≤ b f →
      UnitPivot.MinorsVanish (arrayMatrix digit f j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f) ≤ 2 := by
  have h := moment_le_two hB hk digit hinj hpos (fun z => b (drawEquiv z))
    (fun z => hb (drawEquiv z))
    (fun j hj hk z hz => hminor j hj hk (drawEquiv z) hz) hsmall
  have hcard := Fintype.card_congr (drawEquiv (X := X) (k := k))
  rw [hcard] at h
  have hsum := (drawEquiv (X := X) (k := k)).sum_comp
    (fun f => (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f)
  rw [← hsum]
  exact h

noncomputable def prescribedDigit {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r)
    (a c : Fin 3) (v : Fin k) (x : Fin m) : Fin B :=
  ⟨(DigitUnits.digitFiberEquiv (residue a c v) m x).val,
    lt_of_le_of_lt (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).2.1 hbound⟩

lemma prescribedDigit_injective {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) :
    Function.Injective (prescribedDigit hbound residue a c v) := by
  intro x y hxy
  apply (DigitUnits.digitFiberEquiv (residue a c v) m).injective
  apply Subtype.ext
  exact congrArg Fin.val hxy

lemma prescribedDigit_positive {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) (x : Fin m) :
    0 < (prescribedDigit hbound residue a c v x).val :=
  (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).1

lemma prescribedDigit_residue {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) (x : Fin m) :
    ((prescribedDigit hbound residue a c v x).val : ZMod r) = residue a c v :=
  (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).2.2

theorem prescribed_moment_le_two {r m B k : ℕ} [NeZero r] [NeZero m]
    (hB : B.Prime) (hk : 0 < k) (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r)
    (b : Draw (Fin m) k → ℕ) (hb : ∀ z, b z ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ z, j ≤ b z →
      UnitPivot.MinorsVanish (residueMatrix (prescribedDigit hbound residue) z j))
    (hsmall : (B : ℝ) * (1 / (m : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ z : Draw (Fin m) k, (1 / (Fintype.card (Draw (Fin m) k) : ℝ)) *
      (B : ℝ) ^ b z) ≤ 2 := by
  exact moment_le_two hB hk (prescribedDigit hbound residue)
    (prescribedDigit_injective hbound residue) (prescribedDigit_positive hbound residue)
    b hb hminor (by simpa using hsmall)

end Problem355.ConditionalMatrix

end OAI
end

section -- MOD SUCCESSIVEESTIMATES
namespace OAI

noncomputable section

open Module Submodule
open scoped BigOperators

namespace Problem355.SuccessiveEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem monotone_norm_of_minimizing_basis (L : Submodule ℤ E)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L)
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (b '' Set.Iio j) →
      ‖b j‖ ≤ ‖x‖) : Monotone (fun i => ‖b i‖) := by
  intro i j hij
  apply hmin i (b j) (hb j)
  rw [b.self_mem_span_image]
  exact not_lt_of_ge hij

set_option maxHeartbeats 2000000 in
theorem successive_basis_estimates (hn : 0 < n) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L)
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (b '' Set.Iio j) →
      ‖b j‖ ≤ ‖x‖) :
    ZLattice.covolume L ≤ ∏ i, ‖b i‖ ∧
      (∏ i, ‖b i‖) ≤ Real.sqrt n ^ n * ZLattice.covolume L ∧
      ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
        Real.sqrt n ^ n := by
  have hpositive : ∀ i, 0 < ‖b i‖ := fun i => norm_pos_iff.mpr (b.ne_zero i)
  have hupper := SuccessiveBox.successive_norm_product_le hn
    (Module.finrank_eq_card_basis b) L b hpositive
    (monotone_norm_of_minimizing_basis L b hb hmin) hmin
  refine ⟨LatticeLowerProduct.covolume_le_prod_norm L b hb, hupper, ?_⟩
  calc
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
        (∏ i, ‖b i‖) / ZLattice.covolume L :=
      LatticeLowerProduct.relIndex_span_basis_le L b hb
    _ ≤ Real.sqrt n ^ n := (div_le_iff₀ (ZLattice.covolume_pos L)).mpr hupper

theorem exists_successive_basis_estimates (hdim : 0 < Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (Module.finrank ℝ E)) ℝ E,
      SuccessiveVectors.IsSuccessive L b ∧
      ZLattice.covolume L ≤ ∏ i, ‖b i‖ ∧
      (∏ i, ‖b i‖) ≤ Real.sqrt (Module.finrank ℝ E) ^ Module.finrank ℝ E *
        ZLattice.covolume L ∧
      ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
        Real.sqrt (Module.finrank ℝ E) ^ Module.finrank ℝ E := by
  obtain ⟨b, hb⟩ := SuccessiveVectors.exists_successive_basis L
  refine ⟨b, hb, ?_⟩
  exact successive_basis_estimates hdim L b hb.mem_lattice hb.minimal

theorem relIndex_le_five (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 3) ℝ E) (hb : ∀ i, b i ∈ L)
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (b '' Set.Iio j) →
      ‖b j‖ ≤ ‖x‖) :
    (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup ≤ 5 := by
  have hbound := (successive_basis_estimates (by norm_num : 0 < 3) L b hb hmin).2.2
  have hsqrt : Real.sqrt (3 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hcub : Real.sqrt (3 : ℝ) ^ 3 < 6 := by
    calc
      Real.sqrt (3 : ℝ) ^ 3 = 3 * Real.sqrt (3 : ℝ) := by
        rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ < 6 := by linarith
  have hlt : ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) < 6 :=
    hbound.trans_lt hcub
  have hint : (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup < 6 := by
    exact_mod_cast hlt
  omega

end Problem355.SuccessiveEstimates

end

end OAI
end

section -- MOD SUCCESSIVEMINIMA
namespace OAI

namespace Problem355.SuccessiveMinima

open Module
open scoped BigOperators

theorem exists_basis_product_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 0 < finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      SuccessiveVectors.IsSuccessive L b ∧
      (∏ i, ‖b i‖) ≤ Real.sqrt (finrank ℝ E) ^ finrank ℝ E * ZLattice.covolume L := by
  obtain ⟨b, hb⟩ := SuccessiveVectors.exists_successive_basis L
  refine ⟨b, hb, ?_⟩
  apply SuccessiveBox.successive_norm_product_le hn (by simp) L b
    hb.norm_pos hb.monotone_norm
  intro j x hx hxspan
  exact hb.minimal j x hx hxspan

theorem product_bound_of_successive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : SuccessiveVectors.IsSuccessive L b) :
    (∏ i, ‖b i‖) ≤ Real.sqrt n ^ n * ZLattice.covolume L := by
  apply SuccessiveBox.successive_norm_product_le hn
    (finrank_eq_card_basis b) L b hb.norm_pos hb.monotone_norm
  intro j x hx hxspan
  exact hb.minimal j x hx hxspan

end Problem355.SuccessiveMinima

end OAI
end

section -- MOD AUXILIARYSET
namespace OAI

namespace Problem355.AuxiliarySet

open scoped BigOperators

variable {F : Type*} [Field F]

theorem affineIndependent_of_mem_cap
    {S : Set (Fin 3 → F)} (hS : AuxiliaryCap.IsCap S)
    {p : Fin 3 → (Fin 3 → F)} (hp : ∀ i, p i ∈ S)
    (hinj : Function.Injective p) : AffineIndependent F p := by
  have hcol := hS (p 0) (hp 0) (p 1) (hp 1) (p 2) (hp 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have h := affineIndependent_iff_not_collinear_set.mpr hcol
  convert h using 1
  funext i
  fin_cases i <;> rfl

noncomputable def transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : Finset (Fin 3 → F) := by
  classical
  exact S.image (fun v => G (a + v))

@[simp] theorem mem_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → F) :
    u ∈ transformed S a G ↔ ∃ v ∈ S, G (a + v) = u := by
  classical
  simp [transformed]

@[simp] theorem card_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (transformed S a G).card = S.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro v hv w hw heq
  exact add_left_cancel (G.injective heq)

theorem isCap_transformed {S : Finset (Fin 3 → F)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → F)))
    (a : Fin 3 → F) (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → F)) := by
  have h := (hS.translate a).image G.toAffineEquiv.toAffineMap G.injective
  convert h using 1
  ext v
  simp only [Finset.mem_coe, mem_transformed, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨a + w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem zero_not_mem_transformed {S : Finset (Fin 3 → F)} {a : Fin 3 → F}
    (ha : ∀ v ∈ S, a + v ≠ 0)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (0 : Fin 3 → F) ∉ transformed S a G := by
  rintro h
  obtain ⟨v, hv, hzero⟩ := (mem_transformed S a G 0).mp h
  exact ha v hv (G.map_eq_zero_iff.mp hzero)

theorem short_sum_zero_relation_excluded
    {q H : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (a : Fin 3 → ZMod q)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  exact ShortRelations.sum_smul_ne_zero_of_bounded_coefficients
    (affineIndependent_of_mem_cap (isCap_transformed hS a G) hp hinj)
    hsum hshort hHq hne

theorem short_nonzero_sum_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i ≠ 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  choose v hv heq using fun i => (mem_transformed S a G (p i)).mp (hp i)
  let z : Fin 3 → Fin 3 → ℤ := fun i j => (v i j).val
  have hz : ∀ i, (fun j => (z i j : ZMod q)) = v i := by
    intro i
    funext j
    simp [z]
  have hb : ∀ i, 0 ≤ z i 0 ∧ z i 0 ≤ (w : ℤ) := by
    intro i
    constructor
    · exact Int.natCast_nonneg _
    · dsimp [z]
      exact_mod_cast (hbox (v i) (hv i)).le
  have h := Auxiliary.shifted_vector_short_relation_ne_zero q H w a ha x z
    hshort hb hsum G
  simpa only [hz, heq] using h

theorem zero_not_mem_of_allowed
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (0 : Fin 3 → ZMod q) ∉ transformed S a G := by
  intro hzero
  have h := short_nonzero_sum_relation_excluded hbox a ha G
    (p := fun _ => 0) (fun _ => hzero) (x := ![1, 0, 0])
    (by norm_num [Fin.sum_univ_succ])
    (by
      intro i
      fin_cases i
      · simpa using (show (1 : ℤ) ≤ H by exact_mod_cast hH)
      · simp
      · simp)
  exact h (by simp)

theorem short_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hshort : ∀ i, |x i| ≤ (H : ℤ))
    (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  by_cases hsum : ∑ i, x i = 0
  · exact short_sum_zero_relation_excluded hS a G hp hinj hsum hshort hHq hne
  · exact short_nonzero_sum_relation_excluded hbox a ha G hp hsum hshort

theorem transformed_properties
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (transformed S a G).card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ transformed S a G ∧
      AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ transformed S a G) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  refine ⟨card_transformed S a G, zero_not_mem_of_allowed hH hbox a ha G,
    isCap_transformed hS a G, ?_⟩
  intro p hp hinj x hx hne
  exact short_relation_excluded hS hbox a ha G hp hinj hx hHq hne

theorem exists_set_excluding_short_relations
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w) :
    ∃ V : Finset (Fin 3 → ZMod q), V.card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := Auxiliary.exists_auxiliary_allowed_shift q H w hH hq hw
  let a : Fin 3 → ZMod q := ![a₀, 0, 0]
  let G := LinearEquiv.refl (ZMod q) (Fin 3 → ZMod q)
  refine ⟨transformed S a G, transformed_properties hH ?_ hS hbox a ?_ G⟩
  · have h := Auxiliary.auxiliary_multiplier_range q H hH hq
    omega
  · simpa only [a, Matrix.cons_val_zero] using ha₀

theorem le_twice_mul_div {q d : ℕ} (hd : 0 < d) (hdq : d ≤ q) :
    q ≤ 2 * d * (q / d) := by
  have hquot : 1 ≤ q / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdq)
  have hrem := Nat.mod_lt q hd
  have hsplit := Nat.mod_add_div q d
  have hprod : d ≤ d * (q / d) := by
    simpa using Nat.mul_le_mul_left d hquot
  nlinarith

theorem exists_large_auxiliary_set
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * V.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  let w := q / (1000 * H ^ 2)
  have hHsq : 1 ≤ H ^ 2 := by nlinarith
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hq2 : q ≠ 2 := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  obtain ⟨V, hcard, hzero, hVcap, hrel⟩ :=
    exists_set_excluding_short_relations hH hq hw hcap (fun v hv => hbox v hv 0)
  refine ⟨V, ?_, hzero, hVcap, hrel⟩
  rw [hcard]
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
  have hmul : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
    calc
      q * q ^ 2 = q ^ 3 := by ring
      _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
      _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
      _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
      _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Fact.out : q.Prime).pos

theorem exists_large_auxiliary_set_real
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      (q : ℝ) ^ 2 / (2000 ^ 3 * (H : ℝ) ^ 6) ≤ V.card ∧ V.Nonempty ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨V, hsize, hzero, hcap, hrel⟩ := exists_large_auxiliary_set hH hq
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsizeR : (q : ℝ) ^ 2 ≤ (2000 ^ 3 * (H : ℝ) ^ 6) * V.card := by
    exact_mod_cast hsize
  have hVpos : 0 < V.card := by
    by_contra hnot
    have hv : V.card = 0 := by omega
    have hqp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hv, mul_zero] at hsize
    omega
  refine ⟨V, ?_, Finset.card_pos.mp hVpos, hzero, hcap, hrel⟩
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsizeR)

end Problem355.AuxiliarySet

end OAI
end

section -- MOD ZERONORMALDYADIC
namespace OAI

namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

theorem weighted_count_le_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := by
  classical
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hR : (1 : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by nlinarith
  have hagg := Anisotropic.sum_le_of_single_dyadic_shell_estimates
    (normalBox X) (fun w => ‖toEuclidean w‖)
    (fun w => ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A)
    hR hK
    (fun w _ => Finset.sum_nonneg (fun A hA => hW A (Finset.mem_filter.mp hA).1))
    (fun w hw => normalBox_norm_bounds hw) hshell
  have hcover := weighted_count_le_sum_normal_fibers S W hW hdet hheight hproj
    X (by omega) hbound
  simpa only [show (2 : ℝ) * (6 * (X : ℝ) ^ 2) = 12 * (X : ℝ) ^ 2 by ring] using
    hcover.trans hagg

lemma normal_range_log_le {X : ℝ} (hX : 1 ≤ X) :
    Real.log (12 * X ^ 2) / Real.log 2 ≤
      4 * (Real.log (2 * X) / Real.log 2) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < 12 * X ^ 2 := by positivity
  have hsq : 1 ≤ X ^ 2 := by nlinarith
  have hfour : 12 * X ^ 2 ≤ (2 * X) ^ 4 := by
    nlinarith [sq_nonneg (X ^ 2 - 1)]
  have hlog := Real.log_le_log hpos hfour
  rw [Real.log_pow] at hlog
  have hquot := div_le_div_of_nonneg_right hlog hlog2.le
  simpa [mul_div_assoc] using hquot

theorem weighted_count_le_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ 4 * K * (Real.log (2 * (X : ℝ)) / Real.log 2) := by
  have h := weighted_count_le_of_normal_shell_bound S W hW hdet hheight hproj
    X hX hbound hK hshell
  have hxR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hmul := mul_le_mul_of_nonneg_left (normal_range_log_le hxR) hK
  calc
    _ ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := h
    _ ≤ K * (4 * (Real.log (2 * (X : ℝ)) / Real.log 2)) := hmul
    _ = _ := by ring

end Problem355.PrimitiveNormal

end OAI
end

end Erdos507Port
