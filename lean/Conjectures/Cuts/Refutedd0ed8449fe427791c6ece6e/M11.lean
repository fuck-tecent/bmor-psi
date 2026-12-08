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
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M05
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M06
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M07
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M08
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M09
import Conjectures.Cuts.Refutedd0ed8449fe427791c6ece6e.M10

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
-- APACHE-2.0 SEC. 4(B) NOTICE: HELPER MODULE M11 OF 12 - SPLIT INTO 13 FILES <= 128 KIB FOR LIVE POLICY V3.2 MULTI-FILE REFUTE.

namespace Erdos507Port

section -- MOD INTEGERMATRIXEVENTS
namespace OAI

noncomputable section

namespace Problem355.IntegerMatrixEvents
open scoped Classical

open Finset Matrix
open IntegerSampling OrbitSampling

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

theorem integralMatrix_injective {N : ℕ} {shift : Fin 3 → ℤ} :
    Function.Injective (@integralMatrix N shift) := by
  intro x y h
  funext j i
  apply Subtype.ext
  exact congrFun (congrFun h i) j

def InBox (N : ℕ) (shift : Fin 3 → ℤ) (A : IntMatrix) : Prop :=
  ∀ i j, shift i ≤ A i j ∧ A i j < shift i + N

def integralMatrixEquiv (N : ℕ) (shift : Fin 3 → ℤ) :
    (Fin 3 → Box N 3 shift) ≃ {A : IntMatrix // InBox N shift A} where
  toFun x := ⟨integralMatrix x, fun i j => (x j i).property⟩
  invFun A := fun j i => ⟨A.val i j, A.property i j⟩
  left_inv _ := rfl
  right_inv _ := rfl

def matrices (N : ℕ) (shift : Fin 3 → ℤ) : Finset IntMatrix := by
  classical
  exact Finset.univ.image (@integralMatrix N shift)

@[simp] theorem mem_matrices {N : ℕ} {shift : Fin 3 → ℤ} {A : IntMatrix} :
    A ∈ matrices N shift ↔ InBox N shift A := by
  classical
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact fun i j => (x j i).property
  · intro h
    exact Finset.mem_image.mpr
      ⟨(integralMatrixEquiv N shift).symm ⟨A, h⟩, Finset.mem_univ _, rfl⟩

@[simp] theorem integralMatrix_residue {N : ℕ} {shift : Fin 3 → ℤ}
    (m : ℕ) (x : Fin 3 → Box N 3 shift) :
    (integralMatrix x).map (Int.cast : ℤ → ZMod m) =
      Matrix.transpose (fun j => residue m (x j)) := rfl

@[simp] theorem integralMatrix_project {N : ℕ}
    (x : Fin 3 → Box N 3 (samplingShift N)) (j : Fin 3) :
    Homogeneous.project (Homogeneous.integerColumn (integralMatrix x) j) =
      IntegerSampling.project (x j) := rfl

theorem sum_image_integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (S : Finset (Fin 3 → Box N 3 shift)) (W : IntMatrix → ℝ) :
    (∑ x ∈ S, W (integralMatrix x)) =
      ∑ A ∈ S.image integralMatrix, W A := by
  classical
  rw [Finset.sum_image]
  exact fun x _ y _ h => integralMatrix_injective h

theorem image_matrix_event {N : ℕ} {shift : Fin 3 → ℤ}
    (P : IntMatrix → Prop) :
    ((Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x))).image integralMatrix =
      (matrices N shift).filter P := by
  classical
  ext A
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    matrices]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩

theorem sum_matrix_event {N : ℕ} {shift : Fin 3 → ℤ}
    (P : IntMatrix → Prop) (W : IntMatrix → ℝ) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x)), W (integralMatrix x)) =
      ∑ A ∈ (matrices N shift).filter P, W A := by
  classical
  rw [sum_image_integralMatrix, image_matrix_event]

def matrixWeight {Ω : Type*} [Fintype Ω] (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) (A : IntMatrix) : ℝ :=
  LiftingProbability.auxiliaryWeight q s w V
    (fun j i => (A i j : ZMod q))

@[simp] theorem matrixWeight_integralMatrix {Ω : Type*} [Fintype Ω]
    {N : ℕ} {shift : Fin 3 → ℤ} (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (x : Fin 3 → Box N 3 shift) :
    matrixWeight q s w V (integralMatrix x) =
      LiftingProbability.auxiliaryWeight q s w V
        (fun j => residue q (x j)) := rfl

theorem sum_auxiliaryWeight_event {Ω : Type*} [Fintype Ω]
    {N : ℕ} {shift : Fin 3 → ℤ} (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (P : IntMatrix → Prop) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x)),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ (matrices N shift).filter P, matrixWeight q s w V A := by
  exact sum_matrix_event P (matrixWeight q s w V)

theorem sampling_coord_bounds {N : ℕ} {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (i j : Fin 3) :
    0 ≤ A i j ∧ A i j < 2 * (N : ℤ) := by
  have h := (mem_matrices.mp hA) i j
  have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  fin_cases i <;> norm_num [samplingShift] at h ⊢ <;> omega

theorem sampling_coord_abs_le {N : ℕ} {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (i j : Fin 3) :
    |(A i j : ℝ)| ≤ 2 * (N : ℝ) := by
  obtain ⟨hzero, hupper⟩ := sampling_coord_bounds hA i j
  have h : |A i j| ≤ 2 * (N : ℤ) := by
    rw [abs_of_nonneg hzero]
    exact hupper.le
  exact_mod_cast h

theorem sampling_height_pos {N : ℕ} (hN : 0 < N) {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (j : Fin 3) : 0 < A 2 j := by
  have h := (mem_matrices.mp hA) 2 j
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  exact hNz.trans_le h.1

end Problem355.IntegerMatrixEvents

end

end OAI
end

section -- MOD INTEGERSHAREDCOLLISIONS
namespace OAI

noncomputable section

namespace Problem355.IntegerSamplingPairs

theorem pairMass_eq_average {Θ X : Type*} [Fintype Θ] [Fintype X]
    (rho : Θ → ℝ) (mu : Θ → X → ℝ) (point : Θ → X → Point) :
    SharedGeometricAlteration.pairMass rho mu point =
      ∑ θ, rho θ * ∑ x : Fin 2 → X, (∏ i, mu θ (x i)) *
        (if point θ (x 0) = point θ (x 1) then 1 else 0) := by
  classical
  simp only [SharedGeometricAlteration.pairMass, Fintype.sum_prod_type,
    ConditionalSamples.sharedWeight, ConditionalSamples.productWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ hθ
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

theorem shared_box_pairMass_le {Θ : Type*} [Fintype Θ]
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (rho : Θ → ℝ)
    (mu : Θ → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hrho0 : ∀ θ, 0 ≤ rho θ) (hrho : ∑ θ, rho θ = 1)
    (hmu0 : ∀ θ x, 0 ≤ mu θ x)
    (hmu : ∀ θ x, mu θ x ≤ 1 / (L : ℝ) ^ 3) :
    SharedGeometricAlteration.pairMass rho mu (fun _ => IntegerSampling.project) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  rw [pairMass_eq_average]
  calc
    _ ≤ ∑ θ, rho θ * (8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro θ hθ
      apply mul_le_mul_of_nonneg_left _ (hrho0 θ)
      exact box_finTwo_collision_le N Q L hQ hL hN (mu θ) (hmu0 θ) (hmu θ)
    _ = _ := by rw [← Finset.sum_mul, hrho, one_mul]

theorem shared_mixture_columnLaw_pairMass_le {Θ I : Type*}
    [Fintype Θ] [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (rho : Θ → ℝ) (hrho0 : ∀ θ, 0 ≤ rho θ) (hrho : ∑ θ, rho θ = 1)
    (w : Θ → I → ℝ) (hw0 : ∀ θ i, 0 ≤ w θ i) (hw : ∀ θ, ∑ i, w θ i = 1)
    (a : Θ → I → Fin 3 → ZMod h)
    (V : Θ → I → Finset (Fin 3 → ZMod q))
    (s : Θ → I → ℕ) (hs : ∀ θ i, 0 < s θ i) :
    SharedGeometricAlteration.pairMass rho
      (fun θ x => ∑ i, w θ i * IntegerSampling.columnLaw h q L
        (IntegerSampling.samplingShift (L * (h * q))) (a θ i) (V θ i) (s θ i) x)
      (fun _ => IntegerSampling.project) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  apply shared_box_pairMass_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) rho _ hrho0 hrho
  · intro θ x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 θ i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a θ i) (V θ i) (s θ i) x))
  · intro θ
    apply mixture_mass_le (w θ) _ _ (hw0 θ) (hw θ)
    intro i x
    exact conditionalColumnMass_le _ _ (a θ i) (V θ i) (s θ i) L (hs θ i) x

end Problem355.IntegerSamplingPairs

end

end OAI
end

section -- MOD PARAMETERSAMPLING
namespace OAI

noncomputable section

namespace Problem355.ParameterSampling

open Parameters Parameters.PrimeParameterData

structure PointLaw where
  Environment : Type
  Column : Type
  environmentFintype : Fintype Environment
  columnFintype : Fintype Column
  rho : Environment → ℝ
  mu : Environment → Column → ℝ
  point : Environment → Column → Point
  rho_nonneg : ∀ θ, 0 ≤ rho θ
  rho_sum : @Finset.sum Environment ℝ _ Finset.univ rho = 1
  mu_nonneg : ∀ θ x, 0 ≤ mu θ x
  mu_sum : ∀ θ, @Finset.sum Column ℝ _ Finset.univ (mu θ) = 1
  in_square : ∀ θ x, pointInUnitSquare (point θ x)

instance instPointLawEnvironmentFintype (L : PointLaw) :
    Fintype L.Environment := L.environmentFintype

instance instPointLawColumnFintype (L : PointLaw) :
    Fintype L.Column := L.columnFintype

def PointLaw.pairProbability (L : PointLaw) : ℝ :=
  SharedGeometricAlteration.pairMass L.rho L.mu L.point

def PointLaw.tripleProbability (L : PointLaw) (a : ℝ) : ℝ :=
  SharedGeometricAlteration.tripleMass L.rho L.mu L.point a

lemma r_le_sampleCard {k r : ℕ} (D : PrimeParameterData k r) : r ≤ D.sampleCard := by
  have ht : (0 : ℝ) < D.tau := by exact_mod_cast D.tau_pos
  have hratio : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / D.tau :=
    (le_div_iff₀ ht).2 (by simpa using D.real_bounds.2.2.1)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / D.tau) := by
    simpa using Real.sqrt_le_sqrt hratio
  apply Nat.le_floor
  simpa using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg r)

lemma relative_error_lt_one {k r : ℕ} (D : PrimeParameterData k r)
    {Cp Ct : ℝ} (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hlarge : 4 * Cp + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r) :
    4 * (D.sampleCard : ℝ) * (Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3) +
      8 * (D.sampleCard : ℝ) ^ 2 *
        (Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
          ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) < 1 := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast D.r_pos
  have hM : (r : ℝ) ≤ D.M := by exact_mod_cast D.r_le_M
  have ht : (1 : ℝ) ≤ D.tau := D.real_bounds.2.1
  have hN : (D.N : ℝ) = (D.M : ℝ) ^ 10 := by simp only [N, Nat.cast_pow]
  have hs : (D.sampleCard : ℝ) ^ 2 * D.tau ≤ (r : ℝ) ^ 2 * ((D.M : ℝ) ^ 10) ^ 3 := by
    rw [← hN]
    exact sample_floor_square_bound (Nat.cast_nonneg r) (Nat.cast_nonneg D.N)
      (by exact_mod_cast D.tau_pos)
  have hh : (D.h : ℝ) ≤ 3 * (D.B : ℝ) * D.tau := by
    exact_mod_cast power_le_three_base_threshold D.base_ge_three D.two_le_k
  have hb : (D.B : ℝ) ≤ (r : ℝ) ^ 31 := by exact_mod_cast D.base_polynomial
  have hp : (D.M : ℝ) ^ 10 ≤ (r : ℝ) ^ (31620 * k) := by
    rw [← hN]
    exact D.real_bounds.2.2.2.2
  have hl : 4 * Cp + 24 * Ct * ((31620 * k : ℕ) + 1 : ℝ) ^ 2 < r := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlarge
  have he := SamplingErrors.relative_error_lt_one hr hM ht (Nat.cast_nonneg D.h)
    hs hh hb hp hCp hCt hl
  rw [← hN] at he
  convert he using 1; ring

theorem configuration_of_law {k r : ℕ} (D : PrimeParameterData k r)
    (L : PointLaw) {Cp Ct : ℝ} (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hlarge : 4 * Cp + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r)
    (hpair : L.pairProbability ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3)
    (htriple : L.tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h / ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3)) := by
  have hn : 0 < D.sampleCard := D.r_pos.trans_le (r_le_sampleCard D)
  have hbudget := FinalSampling.deletion_margin hn
    (show 0 ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 by positivity)
    (show 0 ≤ Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
      ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) by positivity)
    (relative_error_lt_one D hCp hCt hlarge)
  exact SharedGeometricAlteration.exists_configuration (2 * D.sampleCard) D.sampleCard
    (by omega) _ _ _ L.rho L.mu L.point L.rho_nonneg L.rho_sum L.mu_nonneg L.mu_sum
    L.in_square hpair htriple hbudget

theorem heilbronn_power_lower_bound_of_point_laws
    (Cp Ct : ℝ) (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hconstruction : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ L : PointLaw,
        L.pairProbability ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 ∧
        L.tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
          Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
            ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨r0, hc⟩ := hconstruction
  obtain ⟨r1, hr1⟩ := exists_nat_gt
    (4 * Cp + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2)
  apply heilbronn_power_lower_bound_of_large_prime_configurations
  refine ⟨max r0 r1, ?_⟩
  intro r hr hp ho D
  obtain ⟨L, hpair, htriple⟩ := hc r ((le_max_left _ _).trans hr) hp ho D
  have hlarge : 4 * Cp + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2 < r :=
    hr1.trans_le (by exact_mod_cast (le_max_right r0 r1).trans hr)
  exact configuration_of_law D L hCp hCt hlarge hpair htriple

end Problem355.ParameterSampling

end

end OAI
end

section -- MOD INTEGERPOINTLAW
namespace OAI

noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling

def ofMixture {Θ D : Type} [Fintype Θ] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Θ → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ θ, (V θ).card = s) : PointLaw where
  Environment := Θ
  Column := Box (L * (h * q)) 3 (samplingShift (L * (h * q)))
  environmentFintype := inferInstance
  columnFintype := inferInstance
  rho := rho
  mu := fun θ => mixtureWeight p (fun d => columnLaw h q L
    (samplingShift (L * (h * q))) (a θ d) (V θ) s)
  point := fun _ x => project x
  rho_nonneg := hrho
  rho_sum := hsum
  mu_nonneg := fun θ x => mixtureWeight_nonneg p _ hp
    (fun d x => columnLaw_nonneg h q L _ (a θ d) (V θ) s x) x
  mu_sum := fun θ => sum_mixtureWeight p _ hpsum
    (fun d => sum_columnLaw h q L hc hL _ (a θ d) (V θ) s hs (hV θ))
  in_square := fun _ x => project_in_unitSquare
    (mul_pos hL (mul_pos (NeZero.pos h) (NeZero.pos q))) x

def ofIndependentEnvironments {Θ Ω D : Type}
    [Fintype Θ] [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (w : Ω → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw :=
  ofMixture h q L s hc hL hs (fun z : Θ × Ω => rho z.1 * w z.2) p
    (fun z d => a z.1 d) (fun z => V z.2)
    (fun z => mul_nonneg (hrho z.1) (hw z.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hwsum, mul_one]
      exact hsum)
    hp hpsum (fun z => hV z.2)

def ofSpecialLinear {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw := by
  classical
  let G := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)
  apply ofIndependentEnvironments h q L s hc hL hs
    (fun _ : G => 1 / (Nat.card G : ℝ)) w p (fun g d => g • c d) V
  · intro g
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    exact mul_one_div_cancel (by positivity)
  · exact hw
  · exact hwsum
  · exact hp
  · exact hpsum
  · exact hV

end Problem355.IntegerPointLaw

end

end OAI
end

section -- MOD INTEGERPOINTLAWTRIPLES
namespace OAI

noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling
open Finset
open scoped Classical

theorem shared_mixture_expectation {Θ D X : Type*}
    [Fintype Θ] [Fintype D] [Fintype X]
    (rho : Θ → ℝ) (p : D → ℝ) (nu : Θ → D → X → ℝ)
    (F : (Fin 3 → X) → ℝ) :
    (∑ θ, rho θ * ∑ x : Fin 3 → X,
      productWeight (mixtureWeight p (nu θ)) x * F x) =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x : Fin 3 → X, (∑ θ, rho θ * ∏ i, nu θ (d i) (x i)) * F x := by
  simp_rw [expectation_productWeight_mixture, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  ring

theorem ofSpecialLinear_expectation {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s)
    (F : (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))) → ℝ) :
    let law := ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV
    (∑ z : law.Environment × (Fin 3 → law.Column),
      sharedWeight law.rho law.mu z * F z.2) =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x, LiftingProbability.liftedMass
        (fun x i => residue h (x i)) (fun x i => residue q (x i))
        (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
        w V s (L ^ 9) x * F x := by
  classical
  dsimp only
  change (∑ z : (OrbitSampling.MainGroup h × Ω) ×
      (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))),
    ((1 / (Nat.card (OrbitSampling.MainGroup h) : ℝ)) * w z.1.2) *
      productWeight (mixtureWeight p (fun d => columnLaw h q L
        (samplingShift (L * (h * q))) (z.1.1 • c d) (V z.1.2) s)) z.2 * F z.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc]
  conv_lhs =>
    arg 2
    ext θ
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  rw [shared_mixture_expectation]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [Fintype.sum_prod_type]
  simpa only [Finset.mul_sum, mul_assoc, Pi.smul_apply] using
    (OrbitSampling.sl_averaged_columns_eq_liftedMass h q L
      (samplingShift (L * (h * q))) (fun i => c (d i)) w V s x)

def triangleEvent {N : ℕ} (a : ℝ)
    (x : Fin 3 → Box N 3 (samplingShift N)) : Prop :=
  Alteration.smallTriangle a (project (x 0)) (project (x 1)) (project (x 2))

def badDeterminantEvent {N : ℕ} (τ : ℤ)
    (x : Fin 3 → Box N 3 (samplingShift N)) : Prop :=
  project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
    project (x 1) ≠ project (x 2) ∧ |(OrbitSampling.integralMatrix x).det| ≤ τ

theorem column_inBox {N : ℕ} (x : Box N 3 (samplingShift N)) :
    Homogeneous.InBox (N : ℝ) (fun i => ((x i).val : ℝ)) := by
  have hx : 0 ≤ (x 0).val ∧ (x 0).val < (N : ℤ) := by
    simpa [samplingShift] using (x 0).property
  have hy : 0 ≤ (x 1).val ∧ (x 1).val < (N : ℤ) := by
    simpa [samplingShift] using (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N :=
    (x 2).property
  unfold Homogeneous.InBox
  dsimp only
  refine ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2,
    by exact_mod_cast hy.1, by exact_mod_cast hy.2,
    by exact_mod_cast hz.1, ?_⟩
  have hh : ((x 2).val : ℝ) < (N : ℝ) + N := by exact_mod_cast hz.2
  linarith

theorem triangleEvent_implies_badDeterminantEvent {N : ℕ} (hN : 0 < N)
    {τ : ℤ} (hτ : 0 ≤ τ) (x : Fin 3 → Box N 3 (samplingShift N))
    (hx : triangleEvent ((τ : ℝ) / (16 * (N : ℝ) ^ 3)) x) :
    badDeterminantEvent τ x := by
  have hcol (j : Fin 3) : Homogeneous.InBox (N : ℝ)
      (Homogeneous.integerColumn (OrbitSampling.integralMatrix x) j) :=
    column_inBox (x j)
  have he := Homogeneous.smallTriangle_integer_determinant
    (by exact_mod_cast hN) hτ (hcol 0) (hcol 1) (hcol 2)
    (OrbitSampling.integralMatrix x).det
    (Homogeneous.integer_columns_det (OrbitSampling.integralMatrix x)) hx
  exact ⟨he.1.1, he.1.2.1, he.1.2.2, he.2⟩

theorem ofSpecialLinear_tripleProbability_eq {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) (a : ℝ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability a =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x ∈ (Finset.univ : Finset (Fin 3 → Box (L * (h * q)) 3
        (samplingShift (L * (h * q))))).filter (triangleEvent a), LiftingProbability.liftedMass
        (fun x i => residue h (x i)) (fun x i => residue q (x i))
        (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
        w V s (L ^ 9) x := by
  classical
  have he := ofSpecialLinear_expectation h q L s hc hL hs w p c V
    hw hwsum hp hpsum hV (fun x => if triangleEvent a x then 1 else 0)
  unfold PointLaw.tripleProbability SharedGeometricAlteration.tripleMass
  change (∑ z : (OrbitSampling.MainGroup h × Ω) ×
      (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))),
    if triangleEvent a z.2 then
      sharedWeight (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).rho
        (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).mu z
    else 0) = _
  simp only [ofSpecialLinear, ofIndependentEnvironments, ofMixture,
    Finset.sum_filter, mul_ite, mul_one, mul_zero] at he ⊢
  convert he using 1
  congr 1

theorem ofSpecialLinear_tripleProbability_le_badDeterminant {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) {τ : ℤ} (hτ : 0 ≤ τ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (h * q) : ℕ) : ℝ) ^ 3)) ≤
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x ∈ (Finset.univ : Finset (Fin 3 → Box (L * (h * q)) 3
        (samplingShift (L * (h * q))))).filter (badDeterminantEvent τ),
        LiftingProbability.liftedMass
          (fun x i => residue h (x i)) (fun x i => residue q (x i))
          (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
          w V s (L ^ 9) x := by
  classical
  rw [ofSpecialLinear_tripleProbability_eq]
  apply Finset.sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg p hp d)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    exact triangleEvent_implies_badDeterminantEvent
      (mul_pos hL (mul_pos (NeZero.pos h) (NeZero.pos q))) hτ x
      (Finset.mem_filter.mp hx).2
  · intro x _ _
    exact LiftingProbability.liftedMass_nonneg _ _ _ w V s (L ^ 9) hw x

end Problem355.IntegerPointLaw

end

end OAI
end

section -- MOD ANISOTROPICPLANEDATA
namespace OAI

noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal IntegerPlaneEstimates

lemma independent_realVector_of_cross_ne_zero (u v : IntVector)
    (huv : u ⨯₃ v ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 2 => LatticeBox.realVector (![u, v] i)) := by
  let uR : Fin 3 → ℝ := fun i => (u i : ℝ)
  let vR : Fin 3 → ℝ := fun i => (v i : ℝ)
  have hcross : uR ⨯₃ vR ≠ 0 := by
    intro h
    apply huv
    ext i
    have hi := congrFun h i
    fin_cases i <;>
      simp [cross_apply, uR, vR] at hi ⊢ <;> exact_mod_cast hi
  have hind := crossProduct_ne_zero_iff_linearIndependent.mp hcross
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  convert hind using 1
  funext i
  fin_cases i <;> rfl

lemma second_le_normal_length (y z : IntVector) (hz : y ⬝ᵥ z = 1)
    (hy : y ≠ 0) : second y z hz ≤ length y := by
  obtain ⟨u, v, hu, hv, hind, hnu, hnv⟩ :=
    ShortKernelVectors.exists_short_kernel_pair y hy
  apply second_le_of_independent y z hz ![u, v]
  · intro i
    fin_cases i
    · exact hu
    · exact hv
  · convert hind using 1
    funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact hnu
    · exact hnv

theorem exists_planeData (y : IntVector) (hy : IsPrimitive y) :
    Nonempty (PlaneData y) := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one y).mp hy
  refine ⟨{
    first := first y z hz
    second := second y z hz
    one_le_first := one_le_first y z hz
    first_le_second := first_le_second y z hz
    second_le_length := second_le_normal_length y z hz hy.ne_zero
    first_le := ?_
    second_le := ?_
    shortest := ?_
    large_count := ?_
    small_count := ?_
  }⟩
  · intro v hv hne
    exact first_le_norm y z hz v (by simpa only [dotProduct_comm] using hv) hne
  · intro u v hu hv huv
    apply second_le_of_independent y z hz ![u, v]
    · intro i
      fin_cases i
      · change y ⬝ᵥ u = 0
        simpa only [dotProduct_comm] using hu
      · change y ⬝ᵥ v = 0
        simpa only [dotProduct_comm] using hv
    · exact independent_realVector_of_cross_ne_zero u v huv
    · intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  · obtain ⟨v, _, hv, he, hw⟩ := exists_primitive_shortest_integer y z hz
    exact ⟨v, (isPrimitive_iff_exists_dot_eq_one v).mpr hw,
      by simpa only [dotProduct_comm] using hv, he⟩
  · intro S R hR hS
    have hR0 : 0 ≤ R := by
      have h1 := one_le_first y z hz
      have h2 := first_le_second y z hz
      linarith
    have hc := (plane_counts y z hz S
      (fun v hv => by simpa only [dotProduct_comm] using (hS v hv).1)
      R hR0 (fun v hv => (hS v hv).2)).1 hR
    rw [IntegralPlaneLattice.lattice_covolume y z hz] at hc
    exact hc
  · intro S R hfirst hsecond hS
    have hR0 : 0 ≤ R := by linarith [one_le_first y z hz]
    exact thin_count y z hz S
      (fun v hv => by simpa only [dotProduct_comm] using (hS v hv).1)
      R hR0 (fun v hv => (hS v hv).2) hsecond hfirst

end Problem355.Anisotropic

end

end OAI
end

section -- MOD INTEGERNORMALGROUPS
namespace OAI

noncomputable section

namespace Problem355.Anisotropic

open Matrix PrimitiveNormal

theorem normal_group_card_le_of_data
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      (∀ w : IntVector, w ⬝ᵥ y = 0 → w ≠ 0 → U ≤ length w) ∧
      ∃ w : IntVector, w ⬝ᵥ y = 0 ∧ w ≠ 0 ∧ length w ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 := by
  classical
  let P : IntVector → Prop := fun z => IsPrimitive z ∧ length z ≤ 2 * Y
  have hcover : ∀ y ∈ S, ∃ z : IntVector,
      P z ∧ U ≤ length z ∧ length z ≤ 2 * U ∧ z ⬝ᵥ y = 0 := by
    intro y hy
    obtain ⟨hyp, hyl, hlow, w, hwy, hw0, hwU⟩ := hS y hy
    let d := Classical.choice (hplanes y hyp)
    obtain ⟨z, hzp, hzy, hzlen⟩ := d.shortest
    have hzY : length z ≤ 2 * Y := by
      rw [hzlen]
      exact d.first_le_second.trans (d.second_le_length.trans hyl)
    have hzU : length z ≤ 2 * U := by
      rw [hzlen]
      exact (d.first_le w hwy hw0).trans hwU
    exact ⟨z, ⟨hzp, hzY⟩, hlow z hzy hzp.ne_zero, hzU, hzy⟩
  have hplane : ∀ z, P z → U ≤ length z → length z ≤ 2 * U →
      ((S.filter (fun y => z ⬝ᵥ y = 0)).card : ℝ) ≤
        (9 * Real.pi) * (4 * Y) ^ 2 / length z := by
    intro z hz _ _
    let d := Classical.choice (hplanes z hz.1)
    apply d.large_count _ (4 * Y)
    · exact d.second_le_length.trans (hz.2.trans (by linarith))
    · intro y hy
      obtain ⟨hyS, hzy⟩ := Finset.mem_filter.mp hy
      exact ⟨by simpa only [dotProduct_comm] using hzy,
        (hS y hyS).2.1.trans (by linarith)⟩
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have h := LatticeBox.normal_group_card_le (Z := Y / U) hU
    (show 0 ≤ 144 * Real.pi by positivity) P S hcover (by
      intro z hz hzU hz2U
      calc
        ((S.filter (fun y => z ⬝ᵥ y = 0)).card : ℝ) ≤
            (9 * Real.pi) * (4 * Y) ^ 2 / length z := hplane z hz hzU hz2U
        _ ≤ (9 * Real.pi) * (4 * Y) ^ 2 / U :=
          div_le_div_of_nonneg_left (by positivity) hU0 hzU
        _ = (144 * Real.pi) * U * (Y / U) ^ 2 := by field_simp; ring)
  have heq : 125 * (144 * Real.pi) * U ^ 4 * (Y / U) ^ 2 =
      18000 * Real.pi * U ^ 2 * Y ^ 2 := by field_simp; ring
  simpa only [heq] using h

theorem normal_shell_card_le
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      ∃ d : PlaneData y, U ≤ d.first ∧ d.first ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 := by
  apply normal_group_card_le_of_data hplanes hU hY S
  intro y hy
  obtain ⟨hyp, hyl, d, hUd, hdU⟩ := hS y hy
  refine ⟨hyp, hyl, fun w hw hw0 => hUd.trans (d.first_le w hw hw0), ?_⟩
  obtain ⟨z, hzp, hzy, hzlen⟩ := d.shortest
  exact ⟨z, hzy, hzp.ne_zero, hzlen.le.trans hdU⟩

theorem normal_group_card_le_unconditional
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      (∀ w : IntVector, w ⬝ᵥ y = 0 → w ≠ 0 → U ≤ length w) ∧
      ∃ w : IntVector, w ⬝ᵥ y = 0 ∧ w ≠ 0 ∧ length w ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 :=
  normal_group_card_le_of_data exists_planeData hU hY S hS

theorem normal_shell_card_le_unconditional
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      ∃ d : PlaneData y, U ≤ d.first ∧ d.first ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 :=
  normal_shell_card_le exists_planeData hU hY S hS

end Problem355.Anisotropic

end

end OAI
end

section -- MOD MAINRESIDUESYSTEM
namespace OAI

noncomputable section
namespace Problem355.MainResidueSystem

open FiniteFieldLabels

variable (p : ℕ) [Fact p.Prime]

def prescribedResidue (i : Fin 3) (v : ℕ) (x : Label p) : ZMod p :=
  LabelResidues.residue heilbronnT (NormEncoding.normRowFunctions p) i v x

theorem norm_rows_separate (hp : 2 < p) (labels : Fin 3 → Label p)
    (hinj : Function.Injective labels) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => NormEncoding.normRowFunctions p i a (labels j))) ≠ 0 := by
  have h01 : labels 0 ≠ labels 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h)
  have h02 : labels 0 ≠ labels 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hinj h)
  have h12 : labels 1 ≠ labels 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h)
  have hlabels : (![labels 0, labels 1, labels 2] : Fin 3 → Label p) = labels := by
    funext i
    fin_cases i <;> rfl
  simpa only [hlabels] using NormEncoding.sum_normRowFunctions_ne_zero p hp h01 h02 h12

theorem small_det_forces_repeated_labels (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → Label p) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) = prescribedResidue p i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ℕ) (hh : h = B ^ heilbronnK)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod h))
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod h)) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod h))))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  classical
  by_contra hn
  have hinj : Function.Injective labels := by
    intro i j hij
    by_contra hne
    exact hn ⟨i, j, hne, hij⟩
  have hmod := DigitEncoding.determinant_modEq_of_specialLinear h G A
    (fun i j => ∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v) hAC
  have hpoly : A.det ≡ (DigitCoefficients.determinantPolynomial heilbronnK d).eval
      (B : ℤ) [ZMOD (B : ℤ) ^ heilbronnK] := by
    suffices ∀ (length modulus : ℕ), modulus = B ^ length →
        A.det ≡ Matrix.det (fun i j => ∑ v ∈ Finset.range length,
          d i j v * (B : ℤ) ^ v) [ZMOD modulus] →
        A.det ≡ (DigitCoefficients.determinantPolynomial length d).eval
          (B : ℤ) [ZMOD (B : ℤ) ^ length] from this heilbronnK h hh hmod
    intro length modulus hmodulus hdet
    rw [DigitCoefficients.eval_determinantPolynomial]
    change A.det ≡ Matrix.det (fun i j => ∑ v ∈ Finset.range length,
      d i j v * (B : ℤ) ^ v) [ZMOD (B : ℤ) ^ length]
    simpa only [hmodulus, Nat.cast_pow] using hdet
  have hout := LabelResidues.labeled_polynomial_obstruction_of_length
    (Int.castRingHom (ZMod p)) heilbronnT heilbronnK heilbronnK_eq (B : ℤ) L (by exact_mod_cast hB) hL hbase
    (NormEncoding.normRowFunctions p) labels d hd hresidue
    (norm_rows_separate p hp labels hinj) hpoly
  apply (not_lt_of_ge hsmall)
  exact hout

def finiteResidue (i : Fin 3) (v : Fin heilbronnK) (x : Label p) : ZMod p :=
  prescribedResidue p i v.val x

end Problem355.MainResidueSystem

end

end OAI
end

section -- MOD MAINDIGITOBSTRUCTION
namespace OAI

noncomputable section

namespace Problem355.MainDigitObstruction

open FiniteFieldLabels Parameters

def extendDigits {k : ℕ} (d : Fin k → ℕ) (v : ℕ) : ℤ :=
  if hv : v < k then d ⟨v, hv⟩ else 0

lemma extendDigits_at {k : ℕ} (d : Fin k → ℕ) (v : Fin k) :
    extendDigits d v.val = (d v : ℤ) := by
  simp only [extendDigits, dite_eq_left v.isLt]

lemma sum_extendDigits {B k : ℕ} (d : Fin k → ℕ) :
    (∑ v ∈ Finset.range k, extendDigits d v * (B : ℤ) ^ v) =
      ((∑ v : Fin k, d v * B ^ v.val : ℕ) : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [extendDigits_at, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

theorem finite_small_det_forces_repeated_labels
    {r : ℕ} [Fact r.Prime] (hr : 2 < r)
    (D : PrimeParameterData heilbronnK r)
    (h : ℕ) (hh : h = D.h)
    (labels : Fin 3 → Label r)
    (d : Fin 3 → Fin 3 → Fin heilbronnK → ℕ)
    (hd : ∀ i j v, d i j v ≤ r ^ 10)
    (hresidue : ∀ i j v, (d i j v : ZMod r) =
      MainResidueSystem.finiteResidue r i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod h))
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      G.val * (Matrix.of (fun i j =>
        ((∑ v : Fin heilbronnK, d i j v * D.B ^ v.val : ℕ) : ZMod h)) :
          Matrix (Fin 3) (Fin 3) (ZMod h)))
    (hsmall : |A.det| ≤ (D.tau : ℤ)) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  let ds : Fin 3 → Fin 3 → ℕ → ℤ := fun i j => extendDigits (d i j)
  refine MainResidueSystem.small_det_forces_repeated_labels r hr D.B
    (r ^ 10 : ℕ) (by have := D.base_ge_three; omega) (by positivity)
    (by exact_mod_cast D.base_lower_original) labels ds ?_ ?_ A h hh G ?_ ?_
  · intro i j v hv
    change |extendDigits (d i j) v| ≤ ((r ^ 10 : ℕ) : ℤ)
    rw [show extendDigits (d i j) v = (d i j ⟨v, hv⟩ : ℤ) by
      simp only [extendDigits, dite_eq_left hv]]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hd i j ⟨v, hv⟩
  · intro i j v hv
    change ((extendDigits (d i j) v : ℤ) : ZMod r) = _
    simpa only [extendDigits, dite_eq_left hv, Int.cast_natCast,
      MainResidueSystem.finiteResidue] using hresidue i j ⟨v, hv⟩
  · have hmatrix :
        Matrix.map (fun i j => ∑ v ∈ Finset.range heilbronnK,
          ds i j v * (D.B : ℤ) ^ v) (Int.castRingHom (ZMod h)) =
          Matrix.of (fun i j =>
            ((∑ v : Fin heilbronnK, d i j v * D.B ^ v.val : ℕ) : ZMod h)) := by
      ext i j
      change (((∑ v ∈ Finset.range heilbronnK,
        extendDigits (d i j) v * (D.B : ℤ) ^ v) : ℤ) : ZMod h) = _
      rw [sum_extendDigits]
      simp only [Int.cast_natCast, Matrix.of_apply]
    rw [hmatrix]
    exact hAC
  · simpa only [PrimeParameterData.tau, threshold, Int.natCast_div,
      Nat.cast_pow, Nat.cast_ofNat] using hsmall

end Problem355.MainDigitObstruction

end

end OAI
end

section -- MOD MAINORBITOBSTRUCTION
namespace OAI

noncomputable section

namespace Problem355.MainOrbitObstruction

open OrbitSampling

def columnResidue (h : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    Fin 3 → Fin 3 → ZMod h := fun j i => (A i j : ZMod h)

lemma reduction_of_mem_orbit (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, A.map (Int.castRingHom (ZMod h)) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hA
  refine ⟨G, ?_⟩
  change Matrix.transpose (columnResidue h A) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

def encodedColumns (h B : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    Fin 3 → Fin 3 → ZMod h :=
  fun j i => ((∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v : ℤ) : ZMod h)

variable (p : ℕ) [Fact p.Prime]

theorem small_det_forces_repeated_labels_of_mem_orbit (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) (encodedColumns h B d))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  obtain ⟨G, hG⟩ := reduction_of_mem_orbit h (encodedColumns h B d) A hA
  exact MainResidueSystem.small_det_forces_repeated_labels p hp B L hB hL hbase
    labels d hd hresidue A h hh G hG hsmall

theorem det_abs_gt_of_injective_labels (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p) (hinj : Function.Injective labels)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) (encodedColumns h B d)) :
    (B : ℤ) ^ (heilbronnK - 1) / 2 < |A.det| := by
  by_contra hn
  obtain ⟨i, j, hij, heq⟩ := small_det_forces_repeated_labels_of_mem_orbit p hp
    B L hB hL hbase labels d hd hresidue h hh A hA (le_of_not_gt hn)
  exact hij (hinj heq)

theorem lifted_small_event_eq_zero_of_injective_labels
    {X Ω Y : Type*} [DecidableEq X] [Fintype Ω]
    (hp : 2 < p) (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p) (hinj : Function.Injective labels)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : X → Matrix (Fin 3) (Fin 3) ℤ) (g : X → Fin 3 → Y)
    (w : Ω → ℝ) (V : Ω → Finset Y) (s M : ℕ) (S : Finset X)
    (τ : ℤ) (hτ : τ ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    (∑ x ∈ S.filter (fun x => |(A x).det| ≤ τ),
      LiftingProbability.liftedMass (fun x => columnResidue h (A x)) g
        (orbitFinset (MainGroup h) (encodedColumns h B d)) w V s M x) = 0 := by
  apply LiftingProbability.lifted_small_event_eq_zero
  intro x _ hx
  exact hτ.trans_lt (det_abs_gt_of_injective_labels p hp B L hB hL hbase
    labels hinj d hd hresidue h hh (A x) hx)

end Problem355.MainOrbitObstruction

end

end OAI
end

section -- MOD AUXILIARYSAMPLINGSUPPORT
namespace OAI

noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators
open LiftingProbability

namespace Law

variable {q H : ℕ} [Fact q.Prime]

theorem exists_outcome_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    ∃ ω : L.Outcome, ∀ i, p i ∈ L.sets ω := by
  classical
  have hinc : 0 < inclusionMass L.weight L.sets p := by
    by_contra hn
    have hn' : inclusionMass L.weight L.sets p ≤ 0 := le_of_not_gt hn
    have hbad : auxiliaryWeight q L.size L.weight L.sets p ≤ 0 := by
      unfold auxiliaryWeight
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    exact (not_le_of_gt hpositive) hbad
  by_contra hn
  have hnone : ∀ ω : L.Outcome, ¬ (∀ i, p i ∈ L.sets ω) := by
    intro ω hω
    exact hn ⟨ω, hω⟩
  have hz : inclusionMass L.weight L.sets p = 0 := by
    unfold inclusionMass
    apply Finset.sum_eq_zero
    intro ω hω
    exact ite_eq_right (hnone ω)
  exact (ne_of_gt hinc) hz

theorem support_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    (∀ i, p i ≠ 0) ∧
      (AffineIndependent (ZMod q) p ∨ ∃ i j, i ≠ j ∧ p i = p j) ∧
      (AffineIndependent (ZMod q) p → ∀ x : Fin 3 → ℤ,
        (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0) := by
  classical
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact L.zero_not_mem ω (hi ▸ hω i)
  · by_cases hinj : Function.Injective p
    · exact Or.inl (AuxiliarySet.affineIndependent_of_mem_cap (L.isCap ω) hω hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      exact ⟨i, j, hne, heq⟩
  · intro hAI x hx hne
    exact L.short_relation ω p hω hAI.injective x hx hne

theorem matrix_short_kernel_excluded (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets A.col)
    (hAI : AffineIndependent (ZMod q) A.col)
    (x : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hrel
  have hno := (L.support_of_weight_pos A.col hpositive).2.2 hAI x hx hne
  apply hno
  funext i
  have hi := congrFun hrel i
  simpa [Matrix.mulVec, Matrix.col, dotProduct, Finset.sum_apply, mul_comm] using hi

theorem kernel_norm_gt_of_weight_pos (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    (hAI : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (H : ℝ) < ‖PrimitiveNormal.toEuclidean x‖ := by
  by_contra hn
  have hx := AuxiliarySet.coordinate_abs_le_of_euclidean_norm_le (le_of_not_gt hn)
  have hno := L.matrix_short_kernel_excluded (A.map (Int.castRingHom (ZMod q)))
    hpositive hAI x hx hne
  exact hno (AuxiliarySet.cast_mulVec_eq_zero hkernel)

theorem kernel_norm_gt_main_square {h : ℕ} (L : Law q (h ^ 2))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    (hAI : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (h : ℝ) ^ 2 < ‖PrimitiveNormal.toEuclidean x‖ := by
  simpa only [Nat.cast_pow] using L.kernel_norm_gt_of_weight_pos A hpositive hAI hne hkernel

end Law
end Problem355.AuxiliarySampling

end

end OAI
end

section -- MOD AUXILIARYZEROWEIGHTS
namespace OAI

noncomputable section

namespace Problem355.AuxiliarySampling.Law

open scoped BigOperators
open LiftingProbability

variable {q h : ℕ} [Fact q.Prime]

theorem density_ratio_le_main_square (L : Law q (h ^ 2)) :
    (q : ℝ) ^ 3 / L.size ≤ 2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12 := by
  have hs : (q : ℝ) ^ 2 ≤ 2000 ^ 3 * ((h : ℝ) ^ 2) ^ 6 * L.size := by
    exact_mod_cast L.size_lower
  have hsize : (0 : ℝ) < L.size := by exact_mod_cast L.size_pos
  apply (div_le_iff₀ hsize).mpr
  calc
    (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    _ ≤ (q : ℝ) * (2000 ^ 3 * ((h : ℝ) ^ 2) ^ 6 * L.size) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q)
    _ = _ := by ring

theorem weight_le_two_main_square (L : Law q (h ^ 2))
    (p : Fin 3 → Fin 3 → ZMod q) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (2 * 2000 ^ 6) * (q : ℝ) ^ 2 * (h : ℝ) ^ 24 := by
  calc
    _ ≤ 2 * ((q : ℝ) ^ 3 / L.size) ^ 2 := L.weight_le_two p
    _ ≤ 2 * (2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12) ^ 2 := by
      gcongr
      exact L.density_ratio_le_main_square
    _ = _ := by ring

theorem weight_le_four_main_square (L : Law q (h ^ 2))
    (p : Fin 3 → Fin 3 → ZMod q) (hne : ∃ i j, p i ≠ p j) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (4 * 2000 ^ 3) * (q : ℝ) * (h : ℝ) ^ 12 := by
  obtain ⟨i, j, hij⟩ := hne
  calc
    _ ≤ 4 * ((q : ℝ) ^ 3 / L.size) := L.weight_le_four p i j hij
    _ ≤ 4 * (2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12) :=
      mul_le_mul_of_nonneg_left L.density_ratio_le_main_square (by norm_num)
    _ = _ := by ring

theorem affine_or_equalPair_of_weight_pos {H : ℕ} (L : Law q H)
    (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    AffineIndependent (ZMod q) p ∨
      ∃ i : Fin 3, WeightedZeroPartition.EqualPair p i := by
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  exact WeightedZeroPartition.affine_or_equalPair_of_cap p (L.sets ω)
    (L.isCap ω) hω

end Problem355.AuxiliarySampling.Law

end

end OAI
end

section -- MOD INTEGERMATRIXFIBERS
namespace OAI

noncomputable section
namespace Problem355.IntegerMatrixEvents
open Finset Matrix IntegerSampling OrbitSampling
open scoped Classical

def fixedDetProperty (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) (A : IntMatrix) : Prop :=
  Homogeneous.projectedDistinct (Homogeneous.integerColumn A 0)
      (Homogeneous.integerColumn A 1) (Homogeneous.integerColumn A 2) ∧
    (fun j i => (A i j : ZMod h)) ∈ orbitFinset (MainGroup h) C ∧ A.det = t

def fixedDetEvent (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) : Finset IntMatrix :=
  (matrices N (samplingShift N)).filter (fixedDetProperty h C t)

theorem sum_fixedDet_event {Ω : Type*} [Fintype Ω]
    (N h q s : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => fixedDetProperty h C t (integralMatrix x)),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ fixedDetEvent N h C t, matrixWeight q s w V A := by
  exact sum_auxiliaryWeight_event q s w V (fixedDetProperty h C t)
theorem fixedDetProperty_integralMatrix {N h : ℕ} [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (x : Fin 3 → Box N 3 (samplingShift N)) :
    fixedDetProperty h C t (integralMatrix x) ↔
      Homogeneous.projectedDistinct (Homogeneous.integerColumn (integralMatrix x) 0)
        (Homogeneous.integerColumn (integralMatrix x) 1)
        (Homogeneous.integerColumn (integralMatrix x) 2) ∧
      (fun j => residue h (x j)) ∈ orbitFinset (MainGroup h) C ∧
      (integralMatrix x).det = t := by
  rfl

theorem fixedDetProperty_reduction {h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : fixedDetProperty h C t A) :
    A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit (Matrix.transpose C) := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hA.2.1
  refine ⟨G, ?_⟩
  change G.val * Matrix.transpose C = A.map (Int.castRingHom (ZMod h))
  rw [← sl_action_transpose]
  exact congrArg Matrix.transpose hG

theorem fixedDetEvent_rows {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h (Matrix.transpose C) := by
  exact OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit
    h (Matrix.transpose C) A (fixedDetProperty_reduction (Finset.mem_filter.mp hA).2) i

theorem fixedDetEvent_det {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) : A.det = t :=
  (Finset.mem_filter.mp hA).2.2.2

theorem fixedDetEvent_coord {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i j : Fin 3) :
    |(A i j : ℝ)| ≤ 2 * (N : ℝ) :=
  sampling_coord_abs_le (Finset.mem_filter.mp hA).1 i j

theorem fixedDetEvent_height {N h : ℕ} [NeZero h] (hN : 0 < N)
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (j : Fin 3) : A 2 j ≠ 0 :=
  (sampling_height_pos hN (Finset.mem_filter.mp hA).1 j).ne'

theorem fixedDetEvent_projections {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i j : Fin 3) (hij : i ≠ j) :
    Homogeneous.project (Homogeneous.integerColumn A i) ≠
      Homogeneous.project (Homogeneous.integerColumn A j) := by
  obtain ⟨h01, h02, h12⟩ := (Finset.mem_filter.mp hA).2.1
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h01.symm
  · exact False.elim (hij rfl)
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact False.elim (hij rfl)

theorem sum_fixedDet_nested_event {Ω : Type*} [Fintype Ω]
    (N h q s : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (((Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => project (x 0) ≠ project (x 1) ∧
        project (x 0) ≠ project (x 2) ∧ project (x 1) ≠ project (x 2))).filter
      (fun x => (fun j => residue h (x j)) ∈ orbitFinset (MainGroup h) C)).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ fixedDetEvent N h C t, matrixWeight q s w V A := by
  rw [← sum_fixedDet_event N h q s C t w V]
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      fixedDetProperty_integralMatrix, Homogeneous.projectedDistinct,
      integralMatrix_project]
    tauto
  · intro x hx
    rfl

end Problem355.IntegerMatrixEvents

end

end OAI
end

section -- MOD AVERAGEDBADTRIPLEBOUND
namespace OAI

noncomputable section

namespace Problem355.ConditionalBadTripleBound

open OrbitSampling IntegerSampling LiftingProbability DigitColumnLaw

def smallMass {Ω : Type*} [Fintype Ω]
    (h q L s : ℕ) [NeZero h] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (S : Finset (Fin 3 → Box (L * (h * q)) 3 shift)) (τ : ℤ) : ℝ := by
  classical
  exact ∑ x ∈ S.filter (fun x => |(integralMatrix x).det| ≤ τ),
    liftedMass (fun x i => residue h (x i)) (fun x i => residue q (x i))
      (orbitFinset (MainGroup h) C) w V s (L ^ 9) x

theorem averaged_small_mass_le
    {Λ X Ω : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype X] [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (shift : Fin 3 → ℤ)
    (c : Latent Λ X k → Fin 3 → ZMod (p ^ k))
    (d : (z : Fin 3 → Latent Λ X k) →
      PrimePowerData p k (Matrix.transpose (fun j => c (z j))))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset (Fin 3 → Box (L * (p ^ k * q)) 3 shift))
    {τ : ℤ} (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hmoment : ∀ labels : Fin 3 → Λ,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2)
    (hseparate : ∀ z : Fin 3 → Latent Λ X k,
      (z 0).1 ≠ (z 1).1 → (z 0).1 ≠ (z 2).1 → (z 1).1 ≠ (z 2).1 →
      ∀ x ∈ S, (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)) →
          τ < |(integralMatrix x).det|)
    (hcount : ∀ z : Fin 3 → Latent Λ X k, ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ (d z).b : ℕ) : ℝ) ^ 2 * ((p ^ (d z).e : ℕ) : ℝ) ^ 2)) :
    (∑ z : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) z *
        smallMass (p ^ k) q L s shift (fun j => c (z j)) w V S τ) ≤
      6 * (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
        (((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 * (Fintype.card Λ : ℝ)) := by
  classical
  let A : ℝ := (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
    ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h := bad_triple_expectation_le
    (fun labels f => ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ))
    (fun z => smallMass (p ^ k) q L s shift (fun j => c (z j)) w V S τ)
    A hA hmoment (by
      intro labels f
      have hb := conditional_small_mass_le hp hk q L s hq hL hs shift
        (fun j => c ((tripleEquiv.symm (labels, f)) j))
        (d (tripleEquiv.symm (labels, f))) w V hw S hwidth hK
        (hcount (tripleEquiv.symm (labels, f)))
      unfold smallMass
      convert hb using 1; dsimp [A]; ring)
    (by
      intro z h01 h02 h12
      unfold smallMass
      exact lifted_small_event_eq_zero
        (fun x i => residue (p ^ k) (x i)) (fun x i => residue q (x i))
        (fun x => (integralMatrix x).det)
        (orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))
        w V s (L ^ 9) S τ (hseparate z h01 h02 h12))
  convert h using 1; dsimp [A]; ring

end Problem355.ConditionalBadTripleBound

end

end OAI
end

section -- MOD MAINDIGITLAW
namespace OAI

noncomputable section

namespace Problem355.MainDigitLaw

open Parameters FiniteFieldLabels
open scoped BigOperators

variable {r : ℕ} [Fact r.Prime]

abbrev Sample (r : ℕ) := Fin (r ^ 9)
abbrev Latent (r : ℕ) [Fact r.Prime] :=
  DigitColumnLaw.Latent (Label r) (Sample r) heilbronnK
abbrev Array (r : ℕ) := DigitColumnLaw.Array (Sample r) heilbronnK

variable (D : PrimeParameterData heilbronnK r)

omit [Fact r.Prime] in
lemma alphabet_bound : r * r ^ 9 < D.B := by
  convert D.alphabet_lt_base using 1
  ring

def digit (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : Fin D.B :=
  ConditionalMatrix.prescribedDigit (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

lemma digit_injective (label : Label r) (a : Fin 3) (v : Fin heilbronnK) :
    Function.Injective (digit D label a v) :=
  ConditionalMatrix.prescribedDigit_injective (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v

lemma digit_positive (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : 0 < (digit D label a v x).val :=
  ConditionalMatrix.prescribedDigit_positive (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

lemma digit_le (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : (digit D label a v x).val ≤ r ^ 10 := by
  have hb := (DigitUnits.digitFiberEquiv_bounds
    (MainResidueSystem.finiteResidue r a v label) (r ^ 9) x).2.1
  change (digit D label a v x).val ≤ r * r ^ 9 at hb
  convert hb using 1
  ring

lemma digit_residue (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) :
    ((digit D label a v x).val : ZMod r) =
      MainResidueSystem.finiteResidue r a v label :=
  ConditionalMatrix.prescribedDigit_residue (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

def column (x : Latent r) : Fin 3 → ZMod (D.B ^ heilbronnK) :=
  @DigitColumnLaw.residueColumn (Label r) (Sample r) D.B heilbronnK (digit D) x

def arrayDigit (labels : Fin 3 → Label r) :
    Fin 3 → Fin 3 → Fin heilbronnK → Sample r → Fin D.B :=
  fun a c v x => digit D (labels c) a v x

def matrix (labels : Fin 3 → Label r) (f : Array r) :
    Matrix (Fin 3) (Fin 3) (ZMod (D.B ^ heilbronnK)) :=
  @ConditionalMatrix.arrayMatrix (Sample r) D.B heilbronnK
    (arrayDigit D labels) f heilbronnK

lemma column_matrix (s : Fin 3 → Latent r) :
    (fun a c => column D (s c) a) =
      matrix D (DigitColumnLaw.tripleEquiv s).1 (DigitColumnLaw.tripleEquiv s).2 := rfl

def smith (labels : Fin 3 → Label r) (f : Array r) :
    PrimePowerData D.B heilbronnK (matrix D labels f) :=
  PrimePowerData.ofArray (X := Sample r) (B := D.B) (k := heilbronnK)
    D.base_prime heilbronnK_pos (arrayDigit D labels)
    (fun a c v x => digit_positive D (labels c) a v x) f

omit [Fact r.Prime] in
lemma moment_parameter :
    (D.B : ℝ) * (1 / (Fintype.card (Sample r) : ℝ)) ^ 4 ≤ 1 / 2 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
  have hid : (r : ℝ) / (r : ℝ) ^ 10 = 1 / (r : ℝ) ^ 9 := by
    field_simp
  simpa only [Sample, Fintype.card_fin, Nat.cast_pow, hid] using D.digit_moment_bound

theorem conditional_moment (labels : Fin 3 → Label r) :
    (∑ f : Array r, DigitColumnLaw.uniformWeight (Array r) f *
      (D.B : ℝ) ^ (smith D labels f).b) ≤ 2 := by
  let : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  exact PrimePowerData.array_moment_le_two (X := Sample r) (B := D.B) (k := heilbronnK)
    D.base_prime heilbronnK_pos
    (arrayDigit D labels) (fun a c v => digit_injective D (labels c) a v)
    (fun a c v x => digit_positive D (labels c) a v x)
    (smith D labels) (moment_parameter D)

theorem triple_moment [Fintype (Label r)] :
    (∑ s : Fin 3 → Latent r,
      ConditionalSamples.productWeight (DigitColumnLaw.uniformWeight (Latent r)) s *
        (D.B : ℝ) ^ (smith D (DigitColumnLaw.tripleEquiv s).1
          (DigitColumnLaw.tripleEquiv s).2).b) ≤ 2 :=
  DigitColumnLaw.expectation_triple_le _ 2 (conditional_moment D)

end Problem355.MainDigitLaw

end

end OAI
end

section -- MOD MATRIXAFFINESHELL
namespace OAI

noncomputable section

namespace Problem355.MatrixAffineShell

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : IntMatrix) (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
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
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ W₀)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  let T := fun x => rowFamily x L (F x) (hF x)
  let V := fun x u => W x ((rowsEquiv x L).symm u).val
  have h := ZeroAffineShell.weighted_lattice_shell_le S L C B R b e k
    hB hRpos hR hek P Q hC hnorm hprimitive hcontain hrows T V N W₀
    hN hW₀
    (fun x hx u hu => hW x hx _ ((mem_rowFamily x L (F x) (hF x) u).mp hu))
    (fun x hx => rowFamily_norm_le_four_mul x L (F x) (hF x) hN (hcoord x hx))
    (fun x hx => rowFamily_independent_of_projections x L (F x) (hF x) (hproj x hx))
    hindex
  have heq : (∑ x ∈ S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_rowFamily x L (F x) (hF x) (W x)
  rw [heq] at h
  exact h

theorem weighted_matrix_shell_le_of_short_exclusion
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : IntMatrix) (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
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
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ W₀)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hexclude : ∀ x ∈ S, ∀ A ∈ F x, 0 < W x A →
      ((B : ℝ) ^ k) ^ 2 < ‖toEuclidean x‖)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  let T := fun x => rowFamily x L (F x) (hF x)
  let V := fun x u => W x ((rowsEquiv x L).symm u).val
  have h := ZeroAffineShell.weighted_lattice_shell_le_of_short_exclusion S L C B R b e k
    hB hRpos hek P Q hC hnorm hprimitive hcontain hrows T V N W₀
    hN hW₀
    (fun x hx u hu => hW x hx _ ((mem_rowFamily x L (F x) (hF x) u).mp hu))
    (fun x hx => rowFamily_norm_le_four_mul x L (F x) (hF x) hN (hcoord x hx))
    (fun x hx => rowFamily_independent_of_projections x L (F x) (hF x) (hproj x hx))
    (fun x hx u hu hpos => hexclude x hx _
      ((mem_rowFamily x L (F x) (hF x) u).mp hu) hpos)
    hindex
  have heq : (∑ x ∈ S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_rowFamily x L (F x) (hF x) (W x)
  rw [heq] at h
  exact h

end Problem355.MatrixAffineShell

end

end OAI
end

section -- MOD MATRIXSPECIALRANKTWO
namespace OAI

noncomputable section

namespace Problem355.MatrixSpecialRankTwo

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal IntegralPlaneLattice PairingDivisor

theorem canonical_covolume_cube_lower
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E I : ℕ)
    (hE : 0 < E) (hI : 0 < I)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (R h : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖)
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2) :
    (I : ℝ) ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  obtain ⟨hgpos, hgdvd⟩ := pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
    E hE hcontain
  have hgE : (pairingDivisor L.toAddSubgroup x : ℝ) ≤ E := by
    exact_mod_cast Nat.le_of_dvd hE hgdvd
  have hg3 : (pairingDivisor L.toAddSubgroup x : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hgE 3).trans hcube
  apply SpecialRankTwo.covolume_cube_lower (by exact_mod_cast hI) hR hnorm
    (by exact_mod_cast hgpos) _ hg3
  rw [ZeroAffineShell.canonical_pairing_covolume x hx L E hE hcontain, hindex]

theorem canonical_covolume_cube_lower_of_bounds
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E h : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hEindex : E ≤ L.toAddSubgroup.index) (hEh : E ≤ h)
    (R : ℝ) (hR : 0 ≤ R) (hr : R ≤ ‖toEuclidean x‖) :
    (L.toAddSubgroup.index : ℝ) ^ 2 * R ^ 3 ≤
      (h : ℝ) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  apply canonical_covolume_cube_lower x hx L E L.toAddSubgroup.index hE
    (hE.trans_le hEindex) hcontain rfl R h hR hr
  have hEI : (E : ℝ) ≤ L.toAddSubgroup.index := by exact_mod_cast hEindex
  have hEhR : (E : ℝ) ≤ h := by exact_mod_cast hEh
  calc
    (E : ℝ) ^ 3 = (E : ℝ) * (E : ℝ) ^ 2 := by ring
    _ ≤ (L.toAddSubgroup.index : ℝ) * (h : ℝ) ^ 2 := by gcongr

theorem prime_power_cube_bound (B b e k : ℕ) (hB : 1 ≤ B) (hek : e ≤ k) :
    ((B ^ e : ℕ) : ℝ) ^ 3 ≤ ((B ^ (b + e) : ℕ) : ℝ) *
      (((B ^ k : ℕ) : ℝ)) ^ 2 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hexp : e * 3 ≤ b + e + k * 2 := by omega
  have hp := pow_le_pow_right₀ hBR hexp
  push_cast
  simpa only [← pow_mul, ← pow_add] using hp

theorem canonical_covolume_cube_lower_prime_power
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (B b e k : ℕ)
    (hB : 0 < B) (hek : e ≤ k)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hindex : L.toAddSubgroup.index = B ^ (b + e))
    (R : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖) :
    ((B : ℝ) ^ (b + e)) ^ 2 * R ^ 3 ≤
      ((B : ℝ) ^ k) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  have h := canonical_covolume_cube_lower x hx L (B ^ e) (B ^ (b + e))
    (pow_pos hB _) (pow_pos hB _) hcontain hindex R (B ^ k : ℕ) hR hnorm
    (prime_power_cube_bound B b e k hB hek)
  simpa only [Nat.cast_pow] using h

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (E I R q : ℕ) (hE : 0 < E) (hI : 0 < I) (hR : 0 < R) (hq : 0 < q)
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ a, A a ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N h Cw : ℝ) (hN : 0 ≤ N) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ Cw * (q : ℝ) * h ^ 12)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ a b, |(A a b : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / (I : ℝ) ^ 2 := by
  classical
  have hz : ∀ x : S, ∃ z : Fin 3 → ℤ, dotProduct (x : Fin 3 → ℤ) z = 1 :=
    fun x => (isPrimitive_iff_exists_dot_eq_one x.val).mp (hprimitive x.val x.property)
  choose z hz using hz
  let : ∀ x : S, IsZLattice ℝ (latticeIn x.val L) := fun x =>
    latticeIn_isZLattice x.val (z x) (hz x) L (E : ℤ)
      (by exact_mod_cast Nat.ne_of_gt hE)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  let T := fun x : S => rowFamily x.val L (F x.val) (hF x.val)
  let V := fun (x : S) u => W x.val ((rowsEquiv x.val L).symm u).val
  have hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx t
    have hc : |(x t : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp t‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hb : |(x t : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hc.trans (hnorm x hx).2.le
    exact abs_le.mp (show |x t| ≤ ((2 * R : ℕ) : ℤ) by exact_mod_cast hb)
  have hbound := SpecialRankTwo.special_rank_two_shell_subtype S
    (fun x => plane x.val) (fun x => latticeIn x.val L) T V
    R q hR hq i j k hki hkj hbox hnonzero hline N I h Cw hN
    (by exact_mod_cast hI) hCw hparam
    (fun x => plane_finrank x.val (z x) (hz x))
    (fun x => rowFamily_norm_le_four_mul x.val L (F x.val) (hF x.val)
      hN (hcoord x.val x.property))
    (fun x => rowFamily_independent_of_projections x.val L (F x.val) (hF x.val)
      (hproj x.val x.property))
    (fun x u hu => hW x.val x.property _
      ((mem_rowFamily x.val L (F x.val) (hF x.val) u).mp hu))
    (fun x => canonical_covolume_cube_lower x.val (hprimitive x.val x.property)
      L E I hE hI hcontain hindex R h (Nat.cast_nonneg R)
      (hnorm x.val x.property).1 hcube)
  have heq : (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    calc
      (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x : S, ∑ A ∈ F x.val, W x.val A := by
        apply Finset.sum_congr rfl
        intro x hx
        exact sum_rowFamily x.val L (F x.val) (hF x.val) (W x.val)
      _ = _ := Finset.sum_attach S (fun x => ∑ A ∈ F x, W x A)
  rw [heq] at hbound
  exact hbound

end Problem355.MatrixSpecialRankTwo

end

end OAI
end

section -- MOD PRIMEPOWERROWDATA
namespace OAI

noncomputable section

namespace Problem355.PrimePowerRowData

open Matrix PrimitiveNormal PairingDivisor

def integerLift {h : ℕ} (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  C.map (fun z => (z.val : ℤ))

@[simp] theorem integerLift_reduction {h : ℕ} [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    (integerLift C).map (Int.castRingHom (ZMod h)) = C := by
  ext i j
  simp [integerLift]

abbrev rowModule {h : ℕ} (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Submodule ℤ (Fin 3 → ℤ) :=
  (RowLattice.integerRowLattice h C).toIntSubmodule

variable {B k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))}

theorem integerLift_row_mem (hB : B.Prime) (i : Fin 3) :
    integerLift C i ∈ rowModule C := by
  let : NeZero B := ⟨hB.ne_zero⟩
  exact RowLattice.row_mem_integerRowLattice_of_reduction_eq (B ^ k)
    (integerLift C) C 1 (by simpa only [Matrix.one_mul] using integerLift_reduction C) i

theorem integerLift_diagonalization (d : PrimePowerData B k C) (hB : B.Prime) :
    (integerLift C).map (Int.castRingHom (ZMod (B ^ k))) =
      (d.left : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ d.b, (B : ZMod (B ^ k)) ^ d.e] *
          (d.right : Matrix _ _ _) := by
  let : NeZero B := ⟨hB.ne_zero⟩
  rw [integerLift_reduction]
  simpa only [Nat.cast_pow] using d.diagonalization

theorem rowModule_index (d : PrimePowerData B k C) (hB : B.Prime) :
    (rowModule C).toAddSubgroup.index = B ^ (d.b + d.e) := by
  change (RowLattice.integerRowLattice (B ^ k) C).index = _
  rw [d.row_lattice_index hB.ne_zero, pow_add]

theorem larger_divisor_nsmul_mem (d : PrimePowerData B k C) (v : Fin 3 → ℤ) :
    (B ^ d.e) • v ∈ rowModule C :=
  d.multiple_mem_row_lattice v

theorem larger_divisor_zsmul_mem (d : PrimePowerData B k C) (v : Fin 3 → ℤ) :
    ((B ^ d.e : ℕ) : ℤ) • v ∈ rowModule C := by
  simpa only [Nat.cast_smul_eq_nsmul] using larger_divisor_nsmul_mem d v

theorem larger_divisor_isUnit (d : PrimePowerData B k C) {q : ℕ}
    (hcop : (B ^ k).Coprime q) :
    IsUnit (((B ^ d.e : ℕ) : ℤ) : ZMod q) := by
  have he : (B ^ d.e).Coprime q :=
    hcop.of_dvd_left (Nat.pow_dvd_pow B d.e_le_k)
  simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime (B ^ d.e) q).mpr he

theorem pairing_pos_and_dvd (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    0 < pairingDivisor (rowModule C).toAddSubgroup x ∧
      pairingDivisor (rowModule C).toAddSubgroup x ∣ B ^ d.e := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  exact pairingDivisor_pos_and_dvd (rowModule C).toAddSubgroup x z hz
    (B ^ d.e) (pow_pos hB.pos _) (larger_divisor_nsmul_mem d)

theorem pairing_cube_le (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    (pairingDivisor (rowModule C).toAddSubgroup x : ℝ) ^ 3 ≤
      ((B : ℝ) ^ (d.b + d.e)) * ((B : ℝ) ^ k) ^ 2 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have h := LatticeMoment.pairing_divisor_cube_div_index_le
    (rowModule C).toAddSubgroup x z B d.b d.e k hB.pos d.e_le_k hz
    (larger_divisor_nsmul_mem d)
  have hpos : 0 < (B : ℝ) ^ d.b * (B : ℝ) ^ d.e := by
    have : (0 : ℝ) < B := by exact_mod_cast hB.pos
    positivity
  have hd := (div_le_iff₀ hpos).mp h
  simpa only [pow_add, mul_comm] using hd

theorem plane_covolume (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x (rowModule C)) =
      ((B : ℝ) ^ (d.b + d.e)) * ‖toEuclidean x‖ /
        (pairingDivisor (rowModule C).toAddSubgroup x : ℝ) := by
  rw [ZeroAffineShell.canonical_pairing_covolume x hx (rowModule C)
    (B ^ d.e) (pow_pos hB.pos _) (larger_divisor_nsmul_mem d),
    rowModule_index d hB]
  push_cast
  rfl

theorem orbit_rows_mem (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod (B ^ k))) ∈ Section04Orbit.slOrbit C)
    (i : Fin 3) : A i ∈ rowModule C :=
  OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit (B ^ k) C A hA i

end Problem355.PrimePowerRowData

end

end OAI
end

section -- MOD ROWLATTICEEQUALSHELL
namespace OAI

noncomputable section

namespace Problem355.RowLatticeEqualShell

open Matrix IntegralPlaneLattice PrimitiveNormal PairingDivisor
open scoped BigOperators

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℕ) (hE : 0 < E) (hEq : IsUnit (E : ZMod q))
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : (Fin 3 → ℤ) → Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hF : ∀ x ∈ S, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ k, A k ∈ L)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (R N I h W₀ : ℝ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hI : 0 < I) (hW₀ : 0 ≤ W₀)
    (hindex : (L.toAddSubgroup.index : ℝ) = I)
    (hEbound : (E : ℝ) ^ 3 ≤ I * h ^ 2)
    (hshell : ∀ x ∈ S, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, (A k i : ZMod q) = (A k j : ZMod q))
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ k l, |(A k l : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W A ≤ W₀) :
    (∑ x ∈ S, ∑ A ∈ F x, W A) ≤
      125 * (144 * Real.pi) ^ 3 * W₀ * N ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := by
  classical
  let z : (Fin 3 → ℤ) → Fin 3 → ℤ := fun x =>
    if hx : IsPrimitive x then
      Classical.choose ((isPrimitive_iff_exists_dot_eq_one x).mp hx)
    else 0
  have hz : ∀ x ∈ S, dotProduct x (z x) = 1 := by
    intro x hx
    dsimp [z]
    rw [dite_eq_left (hprimitive x hx)]
    exact Classical.choose_spec ((isPrimitive_iff_exists_dot_eq_one x).mp
      (hprimitive x hx))
  let g : (Fin 3 → ℤ) → ℝ := fun x => (pairingDivisor L.toAddSubgroup x : ℝ)
  have hgdata (x : Fin 3 → ℤ) (hx : x ∈ S) :
      0 < pairingDivisor L.toAddSubgroup x ∧ pairingDivisor L.toAddSubgroup x ∣ E :=
    pairingDivisor_pos_and_dvd L.toAddSubgroup x (z x) (hz x hx) E hE hcontain
  have hg : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    exact_mod_cast (hgdata x hx).1
  have hg3 : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2 := by
    intro x hx
    have hle : g x ≤ (E : ℝ) := by
      dsimp [g]
      exact_mod_cast Nat.le_of_dvd hE (hgdata x hx).2
    exact (pow_le_pow_left₀ (hg x hx).le hle 3).trans hEbound
  have hcov : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x := by
    intro x hx
    have hc := ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx)
      L E hE hcontain
    rw [hindex] at hc
    exact hc
  have hrow : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, A k ∈ integerPlaneIn x L := by
    intro x hx A hA k
    refine ⟨(hF x hx A hA).2 k, ?_⟩
    change x ⬝ᵥ A k = 0
    rw [dotProduct_comm]
    exact congrFun (hF x hx A hA).1 k
  have hnorm : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, ‖castVec (A k)‖ ≤ 4 * N := by
    intro x hx A hA k
    exact PlaneRowTransport.norm_rows_le_four_mul x
      ⟨A, (hF x hx A hA).1⟩ k hN (hcoord x hx A hA k)
  have hpair : ∀ x ∈ S, ∀ A ∈ F x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (A k), castVec (A l)] := by
    intro x hx A hA
    obtain ⟨s, t, hs, ht, hne⟩ := hproj x hx A hA
    obtain ⟨k, _, hk⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
      A s t hs ht hne
    refine ⟨k, 2, PlaneRowTransport.linearIndependent_of_minor_ne_zero
      (castVec (A k)) (castVec (A 2)) s t ?_⟩
    simp only [castVec_apply]
    exact_mod_cast hk
  have hb := ZeroEqualAdditional.weighted_matrix_shell_bound q L (E : ℤ)
    (by simpa using hEq) (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    i j hij S z hz hspan F W R (4 * N) I h W₀ hR (by positivity) hI hW₀
    g hshell hg hg3 hcov hrow hequal hnorm hpair hW
  calc
    _ ≤ 125 * W₀ * (9 * Real.pi) ^ 3 * (4 * N) ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := hb
    _ = _ := by ring

end Problem355.RowLatticeEqualShell

end

end OAI
end

section -- MOD ZERODETERMINANTCOUNT
namespace OAI

noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal
open scoped Matrix BigOperators
open scoped Classical

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ
abbrev IntVector := Fin 3 → ℤ

structure RowData where
  B : ℕ
  b : ℕ
  e : ℕ
  k : ℕ
  prime : B.Prime
  e_le_k : e ≤ k
  L : Submodule ℤ IntVector
  C : IntMatrix
  P : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ
  Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ
  diagonal : C.map (Int.castRingHom (ZMod (B ^ k))) =
    (P : Matrix _ _ _) * Matrix.diagonal
      ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
      (Q : Matrix _ _ _)
  contains : ∀ v : IntVector, (B ^ e) • v ∈ L
  rows : ∀ i, C i ∈ L
  index_eq : L.toAddSubgroup.index = B ^ (b + e)

def RowData.h (D : RowData) : ℝ := (D.B : ℝ) ^ D.k
def RowData.I (D : RowData) : ℕ := D.B ^ (D.b + D.e)
def RowData.E (D : RowData) : ℕ := D.B ^ D.e

lemma RowData.h_one (D : RowData) : 1 ≤ D.h := one_le_pow₀ (by exact_mod_cast D.prime.one_le)
lemma RowData.I_pos (D : RowData) : 0 < D.I := pow_pos D.prime.pos _
lemma RowData.E_pos (D : RowData) : 0 < D.E := pow_pos D.prime.pos _
lemma RowData.cube (D : RowData) : (D.E : ℝ) ^ 3 ≤ (D.I : ℝ) * D.h ^ 2 := by
  simpa only [RowData.E, RowData.I, RowData.h, Nat.cast_pow] using
    MatrixSpecialRankTwo.prime_power_cube_bound D.B D.b D.e D.k D.prime.one_le D.e_le_k

def planeConstant : ℝ := (144 * Real.pi) ^ 3
lemma planeConstant_nonneg : 0 ≤ planeConstant := by unfold planeConstant; positivity

theorem affine_shell_le (D : RowData) (q R : ℕ)
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca : ℝ) (hN : 0 ≤ N) (hCa : 0 ≤ Ca)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
  classical
  let F' := fun x => (F x).filter (fun A =>
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
  have hb := MatrixAffineShell.weighted_matrix_shell_le_of_short_exclusion
    T D.L D.C D.B R D.b D.e D.k D.prime hR D.e_le_k D.P D.Q D.diagonal
    hnorm hprimitive D.contains D.rows F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1)
    (fun _ A => W A) N Ca hN hCa
    (fun x hx A hA => hweight x hx A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2)
    (fun x hx A hA => hcoord x hx A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x hx A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA hw => hexclude x hx A (Finset.mem_filter.mp hA).1
      (Finset.mem_filter.mp hA).2 hw) D.index_eq
  convert hb using 1 ; simp only [RowData.I, Nat.cast_pow, planeConstant] ; ring

theorem additional_shell_le (D : RowData) (q : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (i j : Fin 3) (hij : i ≠ j) (T : Finset IntVector)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hspan : ∀ x ∈ T, ¬ ∃ a : ZMod q, (fun s => (x s : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x ∈ T, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (R N Cg : ℝ) (hR : 1 ≤ R)
    (hN : 0 ≤ N) (hCg : 0 ≤ Cg)
    (hnorm : ∀ x ∈ T, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ T, ∀ A ∈ F x, ∀ s, (A s i : ZMod q) = (A s j : ZMod q))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  have hb := RowLatticeEqualShell.weighted_matrix_shell_bound q D.L D.E D.E_pos
    hEq D.contains i j hij T hprimitive hspan F hF W R N D.I D.h
    (Cg * (q : ℝ) ^ 2 * D.h ^ 24) hR hN hI (by positivity)
    (by rw [D.index_eq]; rfl) D.cube hnorm hequal hcoord hproj hweight
  have hratio : D.h ^ 26 / (q : ℝ) ≤ 1 := (div_le_one hq).mpr hparam
  calc
    _ ≤ 125 * (144 * Real.pi) ^ 3 * (Cg * (q : ℝ) ^ 2 * D.h ^ 24) *
        N ^ 6 * D.h ^ 2 / ((q : ℝ) ^ 3 * (D.I : ℝ) ^ 2) := hb
    _ = (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) *
        (D.h ^ 26 / (q : ℝ)) := by
      unfold planeConstant
      field_simp
    _ ≤ (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by unfold planeConstant; positivity)
    _ = _ := mul_one _

theorem special_shell_le (D : RowData) (q R : ℕ) (hq : 0 < q) (hR : 0 < R)
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ T, x k ≠ 0)
    (hline : ∀ x ∈ T, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Cd : ℝ) (hN : 0 ≤ N) (hCd : 0 ≤ Cd)
    (hparam : D.h ^ 14 ≤ (q : ℝ))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cd * (q : ℝ) * D.h ^ 12) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2 := by
  exact MatrixSpecialRankTwo.weighted_matrix_shell_le T D.L D.E D.I R q
    D.E_pos D.I_pos hR hq hprimitive D.contains D.index_eq hnorm
    i j k hki hkj hnonzero hline F hF (fun _ A => W A) N D.h Cd hN hCd
    hparam D.cube hweight hcoord hproj

end Problem355.ZeroDeterminantCount

end

end OAI
end

end Erdos507Port
